//! Unified Region Lattice (`'program > 'module > 'actor > 'region > 'self > 'a`) and
//! `Owned` vs `'program` Classification (`blaze-ty::region_lattice`).
//!
//! Unifies every lifetime domain in Blaze into one strict, cycle-checked partial order rooted at
//! [`RegionTier::Program`]:
//!
//! ```text
//!   'program ('static)          -- immortal process lifetime (top element)
//!       │
//!   'module(m)                  -- loaded dylib / plugin / JIT CodeRecord lifetime
//!       │
//!   'actor(a)                   -- isolated ix actor / TenantMemorySlice lifetime
//!       │
//!   'region(r)                  -- lexical `region r = Arena::new();` bump scope
//!       │
//!   'self(struct, owner_field)  -- movable self-referential struct backing-owner lifetime
//!       │
//!   'a (local)                  -- ordinary lexical stack borrow
//! ```
//!
//! Key soundness invariants:
//! - **Strict sibling isolation:** `Module(m1)` never outlives `Module(m2)` (`m1 != m2`);
//!   `Actor(a1)` never outlives `Actor(a2)` (`a1 != a2`); `Module(m)` never outlives `Program`
//!   (statically preventing dylib/JIT references from escaping into process globals).
//! - **`T: Owned` vs `'program`:** [`OwnedCheck`] cleanly separates *contains zero borrows*
//!   ([`OwnershipClass::Owned`]) from *borrows immortal `'program` data*
//!   ([`OwnershipClass::ProgramBorrowed`]) and *borrows scoped data*
//!   ([`OwnershipClass::ScopedBorrowed`]), resolving Rust's overloaded `T: 'static`.
//! - **100% Rule-4 compatibility:** `'static` maps directly to [`RegionTier::Program`], while
//!   [`RegionName::check_blaze_2026_11`] diagnoses ambiguous `'static` bounds in
//!   `edition = "blaze-2026.11"`.

#![forbid(unsafe_code)]
#![blaze::sans_io]

use core::fmt;

use blaze_own::Alloc;

use blaze_own::cap::Vec;
use crate::ids::{Region, Ty, ix};
use crate::memo::Memo;
use crate::region_ty::{LexicalRegionId, MAX_WALK_DEPTH, MAX_WALK_STEPS, WalkLimit, walk_regions};
use crate::tys::Tys;

/// Maximum ancestor chain length accepted during registration in [`RegionLattice`] (Rule 18 bounded progress).
pub const MAX_LATTICE_DEPTH: usize = 64;

/// Unique identifier for a loaded module / dylib / plugin / JIT `CodeRecord` scope (`'module`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ModuleScopeId(pub u32);

impl ModuleScopeId {
    /// Constructs a [`ModuleScopeId`] from its numeric id.
    #[inline]
    pub const fn new(id: u32) -> Self {
        Self(id)
    }

    /// Raw numeric identifier.
    #[inline]
    pub const fn index(self) -> u32 {
        self.0
    }
}

impl fmt::Display for ModuleScopeId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "'module#{}", self.0)
    }
}

/// Unique identifier for an isolated `ix` actor / `TenantMemorySlice` scope (`'actor`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ActorScopeId(pub u32);

impl ActorScopeId {
    /// Constructs an [`ActorScopeId`] from its numeric id.
    #[inline]
    pub const fn new(id: u32) -> Self {
        Self(id)
    }

    /// Raw numeric identifier.
    #[inline]
    pub const fn index(self) -> u32 {
        self.0
    }
}

impl fmt::Display for ActorScopeId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "'actor#{}", self.0)
    }
}

/// Immediate enclosing parent of a [`RegionTier::LexicalRegion`], [`RegionTier::SelfOwner`], or
/// [`RegionTier::Local`] node in the unified region lattice.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum ParentRegion {
    /// Directly enclosed by the immortal `'program` root.
    Program,
    /// Enclosed by a loaded `'module` scope.
    Module(ModuleScopeId),
    /// Enclosed by an isolated `'actor` scope.
    Actor(ActorScopeId),
    /// Nested inside an outer lexical `region` scope.
    Lexical(LexicalRegionId),
    /// Tied to a self-referential struct's backing owner field (`'self`).
    SelfOwner { struct_id: u32, owner_field: u16 },
    /// Nested inside an outer local stack borrow `'a`.
    Local(u32),
}

impl ParentRegion {
    /// Hierarchical tier rank (`0` = outermost `'program`, `5` = innermost local stack borrow).
    #[inline]
    pub const fn tier_rank(self) -> u8 {
        match self {
            ParentRegion::Program => 0,
            ParentRegion::Module(_) => 1,
            ParentRegion::Actor(_) => 2,
            ParentRegion::Lexical(_) => 3,
            ParentRegion::SelfOwner { .. } => 4,
            ParentRegion::Local(_) => 5,
        }
    }
}

/// One node in Blaze's unified six-tier region lattice:
/// `'program > 'module > 'actor > 'region > 'self > 'a`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum RegionTier {
    /// True immortal process lifetime; Rust's `'static` maps here for 100% Rule-4 compatibility.
    Program,
    /// Loaded dylib / plugin / JIT `CodeRecord` lifetime.
    Module(ModuleScopeId),
    /// Isolated `ix` actor / `TenantMemorySlice` lifetime.
    Actor(ActorScopeId),
    /// Lexical `region r = Arena::new();` bump-allocator scope.
    LexicalRegion { id: LexicalRegionId, parent: ParentRegion },
    /// Lifetime tied to a self-referential struct's backing owner field (`'self`).
    SelfOwner { struct_id: u32, owner_field: u16 },
    /// Normal lexical stack borrow `'a`.
    Local { id: u32, parent: ParentRegion },
}

impl RegionTier {
    /// Hierarchical tier rank (`0` = `'program`, `1` = `'module`, `2` = `'actor`,
    /// `3` = `'region`, `4` = `'self`, `5` = `'a`).
    #[inline]
    pub const fn tier_rank(self) -> u8 {
        match self {
            RegionTier::Program => 0,
            RegionTier::Module(_) => 1,
            RegionTier::Actor(_) => 2,
            RegionTier::LexicalRegion { .. } => 3,
            RegionTier::SelfOwner { .. } => 4,
            RegionTier::Local { .. } => 5,
        }
    }

    /// Canonical short name for diagnostics.
    #[inline]
    pub const fn label(self) -> &'static str {
        match self {
            RegionTier::Program => "'program",
            RegionTier::Module(_) => "'module",
            RegionTier::Actor(_) => "'actor",
            RegionTier::LexicalRegion { .. } => "'region",
            RegionTier::SelfOwner { .. } => "'self",
            RegionTier::Local { .. } => "'local",
        }
    }

    /// Converts this tier into a [`ParentRegion`] handle for child registrations.
    #[inline]
    pub const fn as_parent(self) -> ParentRegion {
        match self {
            RegionTier::Program => ParentRegion::Program,
            RegionTier::Module(m) => ParentRegion::Module(m),
            RegionTier::Actor(a) => ParentRegion::Actor(a),
            RegionTier::LexicalRegion { id, .. } => ParentRegion::Lexical(id),
            RegionTier::SelfOwner { struct_id, owner_field } => {
                ParentRegion::SelfOwner { struct_id, owner_field }
            }
            RegionTier::Local { id, .. } => ParentRegion::Local(id),
        }
    }

    /// Returns `true` iff `self` and `other` identify the exact same region node in the lattice.
    #[inline]
    pub const fn same_identity(self, other: Self) -> bool {
        match self {
            RegionTier::Program => matches!(other, RegionTier::Program),
            RegionTier::Module(a) => match other {
                RegionTier::Module(b) => a.0 == b.0,
                RegionTier::Program
                | RegionTier::Actor(_)
                | RegionTier::LexicalRegion { .. }
                | RegionTier::SelfOwner { .. }
                | RegionTier::Local { .. } => false,
            },
            RegionTier::Actor(a) => match other {
                RegionTier::Actor(b) => a.0 == b.0,
                RegionTier::Program
                | RegionTier::Module(_)
                | RegionTier::LexicalRegion { .. }
                | RegionTier::SelfOwner { .. }
                | RegionTier::Local { .. } => false,
            },
            RegionTier::LexicalRegion { id: a, .. } => match other {
                RegionTier::LexicalRegion { id: b, .. } => a.0 == b.0,
                RegionTier::Program
                | RegionTier::Module(_)
                | RegionTier::Actor(_)
                | RegionTier::SelfOwner { .. }
                | RegionTier::Local { .. } => false,
            },
            RegionTier::SelfOwner { struct_id: s1, owner_field: f1 } => match other {
                RegionTier::SelfOwner { struct_id: s2, owner_field: f2 } => s1 == s2 && f1 == f2,
                RegionTier::Program
                | RegionTier::Module(_)
                | RegionTier::Actor(_)
                | RegionTier::LexicalRegion { .. }
                | RegionTier::Local { .. } => false,
            },
            RegionTier::Local { id: a, .. } => match other {
                RegionTier::Local { id: b, .. } => a == b,
                RegionTier::Program
                | RegionTier::Module(_)
                | RegionTier::Actor(_)
                | RegionTier::LexicalRegion { .. }
                | RegionTier::SelfOwner { .. } => false,
            },
        }
    }
}

impl fmt::Display for RegionTier {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            RegionTier::Program => f.write_str("'program"),
            RegionTier::Module(id) => write!(f, "{id}"),
            RegionTier::Actor(id) => write!(f, "{id}"),
            RegionTier::LexicalRegion { id, .. } => write!(f, "{id}"),
            RegionTier::SelfOwner { struct_id, owner_field } => {
                write!(f, "'self(s{struct_id}.f{owner_field})")
            }
            RegionTier::Local { id, .. } => write!(f, "'local#{id}"),
        }
    }
}

/// Errors produced when building or querying [`RegionLattice`] or walking [`Tys`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum RegionLatticeError {
    /// Attempted to register a scope under a parent that sits at a strictly inner tier rank
    /// (violating `'program > 'module > 'actor > 'region > 'self > 'a`).
    InvalidParentOrder { child_rank: u8, parent_rank: u8 },
    /// Registering this parent link would introduce a cycle in the region hierarchy.
    ParentCycle { region: RegionTier },
    /// Ancestor chain exceeded [`MAX_LATTICE_DEPTH`] (Rule 18).
    DepthLimitExceeded { max_depth: usize },
    /// Type walk exceeded [`MAX_WALK_STEPS`] (Rule 18).
    StepLimitExceeded { max_steps: usize },
}

impl fmt::Display for RegionLatticeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            RegionLatticeError::InvalidParentOrder { child_rank, parent_rank } => write!(
                f,
                "invalid region parent order: child tier rank {child_rank} cannot be enclosed by inner tier rank {parent_rank}"
            ),
            RegionLatticeError::ParentCycle { region } => {
                write!(f, "cyclic parent relationship detected for region {region}")
            }
            RegionLatticeError::DepthLimitExceeded { max_depth } => {
                write!(f, "region walk exceeded max depth of {max_depth}")
            }
            RegionLatticeError::StepLimitExceeded { max_steps } => {
                write!(f, "region type walk exceeded max step budget of {max_steps}")
            }
        }
    }
}

/// Actionable diagnostic emitted when a value at `source` attempts to escape into `target`
/// (`!lattice.outlives(source, target)`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum RegionEscapeDiagnostic {
    /// Attempted to store or return a `'module` reference into `'program` global storage.
    ModuleEscapesToProgram { module: ModuleScopeId },
    /// Attempted to share a `'module` reference across two distinct loaded modules.
    CrossModuleEscape { source: ModuleScopeId, target: ModuleScopeId },
    /// Attempted to share an `'actor` reference across two isolated actors.
    CrossActorEscape { source: ActorScopeId, target: ActorScopeId },
    /// Attempted to escape an `'actor` reference into a longer-lived `'module` or `'program` scope.
    ActorEscapesToOuter { actor: ActorScopeId, target: RegionTier },
    /// Attempted to escape a lexical `'region` allocation outside its scope.
    LexicalRegionEscape { region: LexicalRegionId, target: RegionTier },
    /// Attempted to let a `'self` reference escape its owning struct.
    SelfRefEscapesOwner { struct_id: u32, owner_field: u16, target: RegionTier },
    /// Attempted to let a local stack borrow `'a` escape into a longer-lived target scope.
    LocalBorrowEscape { local_id: u32, target: RegionTier },
}

impl RegionEscapeDiagnostic {
    /// Static actionable diagnostic sentence suitable for `About::Rule` and CLI diagnostics.
    #[inline]
    pub const fn message(self) -> &'static str {
        match self {
            RegionEscapeDiagnostic::ModuleEscapesToProgram { .. } => {
                "cannot store 'module reference into 'program global — module may unload"
            }
            RegionEscapeDiagnostic::CrossModuleEscape { .. } => {
                "cannot pass 'module reference into a different loaded module — source module may unload independently"
            }
            RegionEscapeDiagnostic::CrossActorEscape { .. } => {
                "cannot pass 'actor reference into another actor — each actor owns an isolated TenantMemorySlice"
            }
            RegionEscapeDiagnostic::ActorEscapesToOuter { .. } => {
                "cannot store 'actor reference into longer-lived 'module or 'program scope — actor may terminate"
            }
            RegionEscapeDiagnostic::LexicalRegionEscape { .. } => {
                "cannot let 'region allocation escape its lexical region scope"
            }
            RegionEscapeDiagnostic::SelfRefEscapesOwner { .. } => {
                "cannot let 'self reference escape its owning struct"
            }
            RegionEscapeDiagnostic::LocalBorrowEscape { .. } => {
                "cannot let local borrow escape into a longer-lived region"
            }
        }
    }
}

impl fmt::Display for RegionEscapeDiagnostic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.message())
    }
}

impl ParentRegion {
    // Disjoint tag and payload fields, including both components of self owners.
    fn key(self) -> u64 {
        let payload = match self {
            Self::Program => 0,
            Self::Module(id) => u64::from(id.0),
            Self::Actor(id) => u64::from(id.0),
            Self::Lexical(id) => u64::from(id.0),
            Self::SelfOwner { struct_id, owner_field } => {
                u64::from(struct_id) << 16 | u64::from(owner_field)
            }
            Self::Local(id) => u64::from(id),
        };
        u64::from(self.tier_rank()) << 48 | payload
    }
}

/// Unified partial-order lattice over [`RegionTier`] backed by an explicit caller allocator.
///
/// Tracks parent links for actors, lexical regions, self-referential struct owners, and local
/// borrows, answering [`RegionLattice::outlives`], [`RegionLattice::join`], [`RegionLattice::meet`],
/// and [`RegionLattice::check_outlives`] iteratively with zero recursion and zero ambient heap.
pub struct RegionLattice<'a> {
    rows: Memo<'a>,
    parents: Vec<ParentRegion>,
    alloc: Alloc<'a>,
}

impl Drop for RegionLattice<'_> {
    fn drop(&mut self) {
        with alloc = self.alloc { self.parents.clear_and_free(); }
    }
}

impl<'a> RegionLattice<'a> {
    /// Creates an empty lattice rooted at Program.
    pub fn new_in(alloc: Alloc<'a>) -> Self {
        Self { rows: Memo::new_in(alloc), parents: Vec::new(), alloc }
    }

    fn lookup(&self, child: ParentRegion) -> Option<ParentRegion> {
        self.rows.get(child.key()).map(|row| self.parents[ix(row)])
    }

    fn set_parent(&mut self, child: ParentRegion, parent: ParentRegion) {
        match self.rows.get(child.key()) {
            Some(row) => self.parents[ix(row)] = parent,
            None => {
                let Ok(row) = u32::try_from(self.parents.len()) else { panic!("region parent table exhausted") };
                with alloc = self.alloc { self.parents.push(parent); }
                self.rows.insert(child.key(), row);
            }
        }
    }

    // A negative cycle check requires reaching the root. An exhausted walk
    // proves nothing and must leave the previous link intact.
    fn register(&mut self, child: RegionTier, parent: ParentRegion) -> Result<(), RegionLatticeError> {
        let mut cursor = self.resolve_parent(parent);
        for _ in 0..MAX_LATTICE_DEPTH {
            if cursor.same_identity(child) {
                return Err(RegionLatticeError::ParentCycle { region: child });
            }
            match self.parent_of(cursor) {
                Some(next) => cursor = next,
                None => {
                    self.set_parent(child.as_parent(), parent);
                    return Ok(());
                }
            }
        }
        Err(RegionLatticeError::DepthLimitExceeded { max_depth: MAX_LATTICE_DEPTH })
    }

    /// Registers an actor scope, optionally enclosed by a loaded module `parent_module`.
    ///
    /// If `actor` was already registered, its parent link is updated in place.
    pub fn register_actor(&mut self, actor: ActorScopeId, parent_module: Option<ModuleScopeId>) {
        self.set_parent(ParentRegion::Actor(actor), parent_module.map_or(ParentRegion::Program, ParentRegion::Module));
    }

    /// Registers a lexical `region` scope under `parent`.
    ///
    /// Enforces rank monotonicity (`parent.tier_rank() <= 3`) and acyclicity.
    pub fn register_lexical(
        &mut self,
        id: LexicalRegionId,
        parent: ParentRegion,
    ) -> Result<(), RegionLatticeError> {
        let child_rank = RegionTier::LexicalRegion { id, parent }.tier_rank();
        let parent_rank = parent.tier_rank();
        if parent_rank > child_rank {
            return Err(RegionLatticeError::InvalidParentOrder { child_rank, parent_rank });
        }
        self.register(RegionTier::LexicalRegion { id, parent }, parent)
    }

    /// Registers a self-referential struct's `'self` owner region under its enclosing `parent`.
    ///
    /// Enforces rank monotonicity (`parent.tier_rank() <= 3`, i.e., a `'self` owner lives inside
    /// `'program`, `'module`, `'actor`, or a lexical `'region`, never inside a local borrow).
    pub fn register_self_owner(
        &mut self,
        struct_id: u32,
        owner_field: u16,
        parent: ParentRegion,
    ) -> Result<(), RegionLatticeError> {
        let child_rank = RegionTier::SelfOwner { struct_id, owner_field }.tier_rank();
        let parent_rank = parent.tier_rank();
        if parent_rank >= child_rank {
            return Err(RegionLatticeError::InvalidParentOrder { child_rank, parent_rank });
        }
        self.register(RegionTier::SelfOwner { struct_id, owner_field }, parent)
    }

    /// Registers a local stack borrow `'a` under `parent`, checking acyclicity.
    pub fn register_local(
        &mut self,
        id: u32,
        parent: ParentRegion,
    ) -> Result<(), RegionLatticeError> {
        self.register(RegionTier::Local { id, parent }, parent)
    }

    /// Resolves a parent handle using the registered parent links.
    pub fn resolve_parent(&self, parent: ParentRegion) -> RegionTier {
        match parent {
            ParentRegion::Program => RegionTier::Program,
            ParentRegion::Module(m) => RegionTier::Module(m),
            ParentRegion::Actor(a) => RegionTier::Actor(a),
            ParentRegion::SelfOwner { struct_id, owner_field } => RegionTier::SelfOwner { struct_id, owner_field },
            ParentRegion::Lexical(id) => RegionTier::LexicalRegion {
                id, parent: self.lookup(parent).unwrap_or(ParentRegion::Program),
            },
            ParentRegion::Local(id) => RegionTier::Local {
                id, parent: self.lookup(parent).unwrap_or(ParentRegion::Program),
            },
        }
    }

    /// Returns the immediate parent, or None only for Program.
    pub fn parent_of(&self, region: RegionTier) -> Option<RegionTier> {
        let default = match region {
            RegionTier::Program => return None,
            RegionTier::Local { parent, .. } | RegionTier::LexicalRegion { parent, .. } => parent,
            RegionTier::Module(_) | RegionTier::Actor(_) | RegionTier::SelfOwner { .. } => ParentRegion::Program,
        };
        Some(self.resolve_parent(self.lookup(region.as_parent()).unwrap_or(default)))
    }

    // Reparenting a subtree can deepen its descendants. Every registered edge
    // is acyclic by construction, so walk the complete path even in that case.
    fn ancestors(&self, region: RegionTier) -> impl Iterator<Item = RegionTier> + '_ {
        core::iter::successors(Some(self.canonicalize(region)), move |&node| self.parent_of(node))
    }

    /// Exact partial order (`a: b`, i.e., `a` outlives `b`).
    ///
    /// - `Program` outlives every region.
    /// - Every region outlives itself (reflexive).
    /// - `Module(m1)` never outlives `Module(m2)` for `m1 != m2`, and NEVER outlives `Program`.
    /// - `Actor(a1)` never outlives `Actor(a2)` for `a1 != a2`.
    /// - Strict hierarchy: `Program > Module(m) > Actor(a) > LexicalRegion(r) > SelfOwner(s) > Local`.
    pub fn outlives(&self, a: RegionTier, b: RegionTier) -> bool {
        if a.same_identity(b) {
            return true;
        }
        if matches!(a, RegionTier::Program) {
            return true;
        }
        if matches!(b, RegionTier::Program) {
            return false;
        }
        // Strict rank monotonicity: an inner tier can never outlive a strictly outer tier.
        if a.tier_rank() > b.tier_rank() {
            return false;
        }
        self.ancestors(b).any(|node| node.same_identity(a))
    }

    /// Replaces stale parent hints with the registered link when available.
    pub fn canonicalize(&self, region: RegionTier) -> RegionTier {
        match region {
            RegionTier::LexicalRegion { id, parent } => RegionTier::LexicalRegion {
                id, parent: self.lookup(region.as_parent()).unwrap_or(parent),
            },
            RegionTier::Local { id, parent } => RegionTier::Local {
                id, parent: self.lookup(region.as_parent()).unwrap_or(parent),
            },
            RegionTier::Program | RegionTier::Module(_) | RegionTier::Actor(_)
            | RegionTier::SelfOwner { .. } => region,
        }
    }

    /// Least upper bound. Align depths, then walk both paths in lockstep.
    pub fn join(&self, a: RegionTier, b: RegionTier) -> RegionTier {
        // An unregistered endpoint may carry a parent hint that is absent
        // when reached by ID from the other path. Compare identities before
        // aligning depths, since those paths can disagree above the endpoint.
        if self.outlives(a, b) {
            return self.canonicalize(a);
        }
        if self.outlives(b, a) {
            return self.canonicalize(b);
        }
        let a_len = self.ancestors(a).count();
        let b_len = self.ancestors(b).count();
        let left = self.ancestors(a).skip(a_len.saturating_sub(b_len));
        let right = self.ancestors(b).skip(b_len.saturating_sub(a_len));
        for (x, y) in left.zip(right) {
            if x.same_identity(y) {
                return x;
            }
        }
        unreachable!("every region path ends at Program")
    }

    /// Greatest lower bound (`meet`): the longest region outlived by both `a` and `b`, or `None`
    /// when `a` and `b` are incomparable disjoint scopes (e.g. `Module(1)` vs `Module(2)` or
    /// `Actor(1)` vs `Actor(2)`).
    pub fn meet(&self, a: RegionTier, b: RegionTier) -> Option<RegionTier> {
        let a = self.canonicalize(a);
        let b = self.canonicalize(b);
        if self.outlives(a, b) {
            Some(b)
        } else if self.outlives(b, a) {
            Some(a)
        } else {
            None
        }
    }

    /// Verifies `source` outlives `target` (`source: target`), returning an actionable
    /// [`RegionEscapeDiagnostic`] when the escape must be refused.
    pub fn check_outlives(
        &self,
        source: RegionTier,
        target: RegionTier,
    ) -> Result<(), RegionEscapeDiagnostic> {
        if self.outlives(source, target) {
            return Ok(());
        }
        Err(match source {
            RegionTier::Module(m) => match target {
                RegionTier::Program => RegionEscapeDiagnostic::ModuleEscapesToProgram { module: m },
                RegionTier::Module(dst) => {
                    RegionEscapeDiagnostic::CrossModuleEscape { source: m, target: dst }
                }
                RegionTier::Actor(_)
                | RegionTier::LexicalRegion { .. }
                | RegionTier::SelfOwner { .. }
                | RegionTier::Local { .. } => match self.enclosing_module(target) {
                    Some(target_mod) => {
                        RegionEscapeDiagnostic::CrossModuleEscape { source: m, target: target_mod }
                    }
                    None => RegionEscapeDiagnostic::ModuleEscapesToProgram { module: m },
                },
            },
            RegionTier::Actor(src) => match target {
                RegionTier::Actor(dst) => {
                    RegionEscapeDiagnostic::CrossActorEscape { source: src, target: dst }
                }
                RegionTier::Program | RegionTier::Module(_) => {
                    RegionEscapeDiagnostic::ActorEscapesToOuter { actor: src, target }
                }
                RegionTier::LexicalRegion { .. }
                | RegionTier::SelfOwner { .. }
                | RegionTier::Local { .. } => match self.enclosing_actor(target) {
                    Some(dst) => {
                        RegionEscapeDiagnostic::CrossActorEscape { source: src, target: dst }
                    }
                    None => RegionEscapeDiagnostic::ActorEscapesToOuter { actor: src, target },
                },
            },
            RegionTier::LexicalRegion { id, .. } => {
                RegionEscapeDiagnostic::LexicalRegionEscape { region: id, target }
            }
            RegionTier::SelfOwner { struct_id, owner_field } => {
                RegionEscapeDiagnostic::SelfRefEscapesOwner { struct_id, owner_field, target }
            }
            RegionTier::Local { id, .. } => {
                RegionEscapeDiagnostic::LocalBorrowEscape { local_id: id, target }
            }
            RegionTier::Program => {
                // `outlives(Program, _)` is always `true`, so this arm cannot be reached.
                unreachable!("Program outlives every target")
            }
        })
    }

    /// Walks up from `region` to find its enclosing [`ModuleScopeId`], if any.
    pub fn enclosing_module(&self, region: RegionTier) -> Option<ModuleScopeId> {
        for node in self.ancestors(region) {
            if let RegionTier::Module(m) = node {
                return Some(m);
            }
        }
        None
    }

    /// Walks up from `region` to find its enclosing [`ActorScopeId`], if any.
    pub fn enclosing_actor(&self, region: RegionTier) -> Option<ActorScopeId> {
        for node in self.ancestors(region) {
            if let RegionTier::Actor(a) = node {
                return Some(a);
            }
        }
        None
    }
}

// =================================================================================================
// Part 1B: `OwnedCheck` (`T: Owned` vs `'program` vs Scoped Borrows)
// =================================================================================================

/// Ownership classification separating Rust's overloaded `T: 'static` into three exact classes.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum OwnershipClass {
    /// Contains zero borrowed regions anywhere (`T: Owned`).
    /// Safe to serialize, snapshot, live-migrate across nodes, or return across any boundary.
    Owned,
    /// Borrows exclusively immortal process-wide `'program` / `'static` data (e.g. `&'program str`).
    /// Satisfies legacy `T: 'static`, but does NOT satisfy `T: Owned`.
    ProgramBorrowed,
    /// Borrows from at least one scoped region (`'module`, `'actor`, `'region`, `'self`, or `'a`).
    ///
    /// When `disjoint_peer` is `Some(other)`, the type simultaneously holds borrows from two
    /// incomparable subtrees of the lattice (e.g. `(&'module1 str, &'module2 str)`), so no
    /// single target region is outlived by both.
    ScopedBorrowed { shortest: RegionTier, disjoint_peer: Option<RegionTier> },
}

impl OwnershipClass {
    /// Returns `true` iff `self` satisfies Blaze's strict `T: Owned` bound (zero borrowed regions).
    #[inline]
    pub const fn is_owned(self) -> bool {
        matches!(self, OwnershipClass::Owned)
    }

    /// Returns `true` iff `self` satisfies Rust's legacy `T: 'static` bound (`Owned` or `'program`).
    #[inline]
    pub const fn satisfies_legacy_static(self) -> bool {
        matches!(self, OwnershipClass::Owned | OwnershipClass::ProgramBorrowed)
    }
}

/// Stateless classifier resolving `T: Owned`, `T: 'program`, and scoped region bounds over
/// [`RegionLattice`] and [`Tys`].
pub struct OwnedCheck;

impl OwnedCheck {
    /// Classifies a type's collected region arguments into [`OwnershipClass`].
    pub fn classify_regions(
        lattice: &RegionLattice<'_>,
        regions: &[RegionTier],
    ) -> OwnershipClass {
        regions.iter().fold(OwnershipClass::Owned, |class, &r| Self::include(lattice, class, r))
    }

    fn include(lattice: &RegionLattice<'_>, class: OwnershipClass, r: RegionTier) -> OwnershipClass {
        use OwnershipClass::{Owned, ProgramBorrowed, ScopedBorrowed};
        match class {
            Owned | ProgramBorrowed if r == RegionTier::Program => ProgramBorrowed,
            Owned | ProgramBorrowed => ScopedBorrowed { shortest: r, disjoint_peer: None },
            ScopedBorrowed { .. } if r == RegionTier::Program => class,
            ScopedBorrowed { shortest, disjoint_peer } => match lattice.meet(shortest, r) {
                Some(tighter) => ScopedBorrowed { shortest: tighter, disjoint_peer },
                None => ScopedBorrowed { shortest, disjoint_peer: disjoint_peer.or(Some(r)) },
            },
        }
    }

    /// Returns `true` iff a value with `class` satisfies Blaze's strict `T: Owned` constraint.
    #[inline]
    pub const fn satisfies_owned(class: OwnershipClass) -> bool {
        class.is_owned()
    }

    /// Returns `true` iff a value with `class` outlives `target` under `lattice`.
    ///
    /// Both [`OwnershipClass::Owned`] and [`OwnershipClass::ProgramBorrowed`] outlive every tier;
    /// [`OwnershipClass::ScopedBorrowed`] outlives `target` iff all constituent regions outlive
    /// `target` (which is `false` whenever `disjoint_peer` is `Some`, since incomparable subtrees
    /// in a rooted tree have an empty intersection).
    #[inline]
    pub fn satisfies_outlives(
        lattice: &RegionLattice<'_>,
        class: OwnershipClass,
        target: RegionTier,
    ) -> bool {
        match class {
            OwnershipClass::Owned | OwnershipClass::ProgramBorrowed => true,
            OwnershipClass::ScopedBorrowed { shortest, disjoint_peer } => match disjoint_peer {
                None => lattice.outlives(shortest, target),
                Some(_) => false,
            },
        }
    }

    /// Walks concrete/monomorphized `root` in [`Tys`] iteratively (bounded by [`MAX_WALK_DEPTH`]
    /// and [`MAX_WALK_STEPS`]) and classifies its explicit [`Region`] arguments into
    /// [`OwnershipClass`] via `resolve_region`.
    ///
    /// Note: uninstantiated generic parameters (`TyKind::Param`) and inference variables
    /// (`TyKind::TyVar`) carry no concrete regions here; generic functions must check `T: Owned`
    /// bounds separately via the trait solver.
    pub fn classify_ty(
        tys: &Tys<'_>,
        lattice: &RegionLattice<'_>,
        root: Ty,
        mut resolve_region: impl FnMut(Region) -> RegionTier,
        alloc: Alloc<'_>,
    ) -> Result<OwnershipClass, RegionLatticeError> {
        let mut class = OwnershipClass::Owned;
        walk_regions(tys, root, alloc, |region| {
            class = Self::include(lattice, class, resolve_region(region));
            false
        }).map_err(|error| match error {
            WalkLimit::Depth => RegionLatticeError::DepthLimitExceeded { max_depth: MAX_WALK_DEPTH },
            WalkLimit::Steps => RegionLatticeError::StepLimitExceeded { max_steps: MAX_WALK_STEPS },
        })?;
        Ok(class)
    }
}

// =================================================================================================
// Part 1C: Named Region Parsing & `edition = "blaze-2026.11"` `'static` Diagnostics
// =================================================================================================

/// Concrete surface spelling used for a `'module` lifetime.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ModuleRegionAlias {
    /// Canonical `'module`.
    Module,
    /// Dynamic library alias `'dylib`.
    Dylib,
    /// JIT `CodeRecord` alias `'jit`.
    Jit,
}

/// Concrete surface spelling used for an `'actor` lifetime.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ActorRegionAlias {
    /// Canonical `'actor`.
    Actor,
    /// `TenantMemorySlice` alias `'tenant`.
    Tenant,
}

/// Parsed surface lifetime token recognizing Blaze's unified region names and user lifetimes.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum RegionName<'a> {
    /// `'program` — canonical immortal process lifetime.
    Program,
    /// `'static` — Rust-compatible alias for `'program` (linted when ambiguous in `blaze-2026.11`).
    LegacyStatic,
    /// `'module` / `'dylib` / `'jit` — loaded module / JIT `CodeRecord` lifetime.
    Module { alias: ModuleRegionAlias },
    /// `'actor` / `'tenant` — isolated actor / `TenantMemorySlice` lifetime.
    Actor { alias: ActorRegionAlias },
    /// `'self` — movable self-referential struct backing-owner lifetime.
    SelfRegion,
    /// `'_` — explicitly elided lifetime.
    Elided,
    /// User-declared lexical lifetime (e.g. `'a`, `'tmp`, `'r`), storing the ident without `'`.
    User(&'a str),
}

/// Error returned by [`RegionName::parse`] on malformed lifetime tokens.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum RegionParseError {
    /// Input did not start with a leading `'`.
    MissingTick,
    /// Input was a bare `'` with no identifier.
    EmptyName,
    /// Identifier contained invalid lifetime characters.
    InvalidIdent,
}

impl fmt::Display for RegionParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            RegionParseError::MissingTick => f.write_str("region lifetime must start with `'`"),
            RegionParseError::EmptyName => f.write_str("region lifetime name cannot be empty"),
            RegionParseError::InvalidIdent => {
                f.write_str("region lifetime name must be a valid ASCII identifier")
            }
        }
    }
}

/// Syntactic context in which `'static` appeared, used for `edition = "blaze-2026.11"` diagnostics.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum StaticUsageContext {
    /// Type parameter bound (`T: 'static`), ambiguous between `T: Owned` and `'program`.
    TypeBound,
    /// Trait object lifetime bound (`dyn Trait + 'static`), ambiguous between `Owned` and `'program`.
    TraitObjectBound,
    /// Reference lifetime (`&'static T`), where `'program` or `'module` is explicit.
    ReferenceLifetime,
}

/// Diagnostic emitted by [`RegionName::check_blaze_2026_11`] when `'static` is ambiguous.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum EditionRegionLint {
    /// `T: 'static` or `dyn Trait + 'static` conflates `Owned` with `'program` borrows.
    AmbiguousStaticBound { suggestion: &'static str },
    /// `&'static T` in `blaze-2026.11` should spell `&'program T` (or `&'module T` in plugins).
    PreferProgramLifetime { suggestion: &'static str },
}

impl fmt::Display for EditionRegionLint {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            EditionRegionLint::AmbiguousStaticBound { suggestion }
            | EditionRegionLint::PreferProgramLifetime { suggestion } => f.write_str(suggestion),
        }
    }
}

impl<'a> RegionName<'a> {
    /// Parses a surface lifetime token such as `'program`, `'static`, `'module`, `'dylib`, `'jit`,
    /// `'actor`, `'tenant`, `'self`, `'_`, or a user lifetime `'a`.
    pub fn parse(raw: &'a str) -> Result<Self, RegionParseError> {
        let Some(ident) = raw.strip_prefix('\'') else {
            return Err(RegionParseError::MissingTick);
        };
        if ident.is_empty() {
            return Err(RegionParseError::EmptyName);
        }
        if ident == "_" {
            return Ok(RegionName::Elided);
        }
        let mut bytes = ident.bytes();
        let Some(first) = bytes.next() else {
            return Err(RegionParseError::EmptyName);
        };
        if !(first.is_ascii_alphabetic() || first == b'_') {
            return Err(RegionParseError::InvalidIdent);
        }
        for b in bytes {
            if !(b.is_ascii_alphanumeric() || b == b'_') {
                return Err(RegionParseError::InvalidIdent);
            }
        }
        Ok(match ident {
            "program" => RegionName::Program,
            "static" => RegionName::LegacyStatic,
            "module" => RegionName::Module { alias: ModuleRegionAlias::Module },
            "dylib" => RegionName::Module { alias: ModuleRegionAlias::Dylib },
            "jit" => RegionName::Module { alias: ModuleRegionAlias::Jit },
            "actor" => RegionName::Actor { alias: ActorRegionAlias::Actor },
            "tenant" => RegionName::Actor { alias: ActorRegionAlias::Tenant },
            "self" => RegionName::SelfRegion,
            _ => RegionName::User(ident),
        })
    }

    /// Returns `true` iff this named lifetime maps to [`RegionTier::Program`] (`'program` or `'static`).
    #[inline]
    pub const fn is_program_tier(self) -> bool {
        matches!(self, RegionName::Program | RegionName::LegacyStatic)
    }

    /// Checks whether this region name requires an `edition = "blaze-2026.11"` disambiguation lint.
    ///
    /// In Rust editions (2015–2024), `'static` maps silently to [`RegionTier::Program`] for 100%
    /// Rule-4 compatibility. In `edition = "blaze-2026.11"`, ambiguous `'static` bounds direct
    /// authors to `Owned` vs `'program` / `'module`.
    #[inline]
    pub const fn check_blaze_2026_11(self, ctx: StaticUsageContext) -> Option<EditionRegionLint> {
        match self {
            RegionName::LegacyStatic => match ctx {
                StaticUsageContext::TypeBound | StaticUsageContext::TraitObjectBound => {
                    Some(EditionRegionLint::AmbiguousStaticBound {
                        suggestion: "ambiguous `'static` bound in blaze-2026.11: use `Owned` for values without borrows, or `'program` for immortal process references",
                    })
                }
                StaticUsageContext::ReferenceLifetime => {
                    Some(EditionRegionLint::PreferProgramLifetime {
                        suggestion: "prefer `'program` for process-immortal references (or `'module` for unloadable modules) in blaze-2026.11",
                    })
                }
            },
            RegionName::Program
            | RegionName::Module { .. }
            | RegionName::Actor { .. }
            | RegionName::SelfRegion
            | RegionName::Elided
            | RegionName::User(_) => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::heap;

    use super::{
        ActorRegionAlias, ActorScopeId, EditionRegionLint, ModuleRegionAlias, ModuleScopeId,
        OwnedCheck, OwnershipClass, ParentRegion, RegionEscapeDiagnostic, RegionLattice,
        RegionLatticeError, RegionName, RegionParseError, RegionTier, StaticUsageContext,
    };
    use crate::cx::TyCx;
    use crate::ids::{Mutability, Region, Ty, UintTy};
    use crate::region_ty::LexicalRegionId;

    #[test]
    fn join_preserves_a_forward_referenced_ancestor_with_a_parent_hint() {
        let h = heap();
        let mut lattice = RegionLattice::new_in(h.alloc());
        let parent = RegionTier::Local { id: 1, parent: ParentRegion::Module(ModuleScopeId(3)) };
        assert_eq!(lattice.register_local(2, parent.as_parent()), Ok(()));
        let child = lattice.resolve_parent(ParentRegion::Local(2));
        assert_eq!(lattice.join(parent, child), parent);
        assert_eq!(lattice.join(child, parent), parent);
    }

    #[test]
    fn deep_reparenting_cannot_hide_a_cycle_or_common_ancestor() {
        let h = heap();
        let mut lattice = RegionLattice::new_in(h.alloc());
        // Forward references become a long chain when their parents arrive.
        for i in 0..70 {
            assert_eq!(lattice.register_local(i, ParentRegion::Local(i + 1)), Ok(()));
        }
        assert!(matches!(
            lattice.register_local(70, ParentRegion::Local(0)),
            Err(RegionLatticeError::DepthLimitExceeded { .. })
        ));
        let module = RegionTier::Module(ModuleScopeId(3));
        assert_eq!(lattice.register_local(70, module.as_parent()), Ok(()));
        let leaf = lattice.resolve_parent(ParentRegion::Local(0));
        let ancestor = lattice.resolve_parent(ParentRegion::Local(69));
        assert!(lattice.outlives(ancestor, leaf));
        assert_eq!(lattice.enclosing_module(leaf), Some(ModuleScopeId(3)));
        assert_eq!(lattice.register_local(71, ancestor.as_parent()), Ok(()));
        assert_eq!(lattice.join(leaf, lattice.resolve_parent(ParentRegion::Local(71))), ancestor);
        assert!(matches!(lattice.register_local(69, ParentRegion::Local(68)),
            Err(RegionLatticeError::ParentCycle { .. })));
    }

    #[test]
    fn disjoint_borrows_stay_rejected_after_reparenting() {
        let h = heap();
        let mut lattice = RegionLattice::new_in(h.alloc());
        let actor = ActorScopeId(9);
        let module = ModuleScopeId(4);
        lattice.register_actor(actor, None);
        let class = OwnedCheck::classify_regions(&lattice, &[RegionTier::Module(module), RegionTier::Actor(actor)]);
        lattice.register_actor(actor, Some(module));
        assert!(!OwnedCheck::satisfies_outlives(&lattice, class, RegionTier::Actor(actor)));
    }

    #[test]
    fn ownership_sees_hidden_const_regions_and_bounds_fanout() {
        let h = heap();
        let mut cx = TyCx::new_in(h.alloc());
        let lattice = RegionLattice::new_in(h.alloc());
        let args = cx.tys.mk_list(&[Region::STATIC.arg()]);
        let def = cx.tys.def(blaze_id::ItemKey(blaze_id::ContentId([1; 32])));
        let len = cx.tys.const_unevaluated(def, args);
        let array = cx.tys.array(Ty::BOOL, len);
        assert_eq!(
            OwnedCheck::classify_ty(&cx.tys, &lattice, array, |_| RegionTier::Program, h.alloc()),
            Ok(OwnershipClass::ProgramBorrowed)
        );
        let wide = cx.tys.tuple_of(&[Ty::BOOL; super::MAX_WALK_STEPS + 1]);
        assert!(matches!(
            OwnedCheck::classify_ty(&cx.tys, &lattice, wide, |_| RegionTier::Program, h.alloc()),
            Err(RegionLatticeError::StepLimitExceeded { .. })
        ));
    }

    #[test]
    fn full_hierarchy_transitivity_and_meet_join() {
        let h = heap();
        let mut lattice = RegionLattice::new_in(h.alloc());

        let m1 = ModuleScopeId::new(1);
        let a1 = ActorScopeId::new(10);
        let r_outer = LexicalRegionId::new(100);
        let r_inner = LexicalRegionId::new(101);

        lattice.register_actor(a1, Some(m1));
        assert_eq!(lattice.register_lexical(r_outer, ParentRegion::Actor(a1)), Ok(()));
        assert_eq!(lattice.register_lexical(r_inner, ParentRegion::Lexical(r_outer)), Ok(()));
        assert_eq!(lattice.register_self_owner(7, 0, ParentRegion::Lexical(r_inner)), Ok(()));
        assert_eq!(
            lattice.register_local(1, ParentRegion::SelfOwner { struct_id: 7, owner_field: 0 }),
            Ok(())
        );

        let prog = RegionTier::Program;
        let mod1 = RegionTier::Module(m1);
        let act1 = RegionTier::Actor(a1);
        let reg_o = RegionTier::LexicalRegion { id: r_outer, parent: ParentRegion::Actor(a1) };
        let reg_i =
            RegionTier::LexicalRegion { id: r_inner, parent: ParentRegion::Lexical(r_outer) };
        let self_o = RegionTier::SelfOwner { struct_id: 7, owner_field: 0 };
        let loc1 = RegionTier::Local {
            id: 1,
            parent: ParentRegion::SelfOwner { struct_id: 7, owner_field: 0 },
        };

        let chain = [prog, mod1, act1, reg_o, reg_i, self_o, loc1];
        for (i, &hi) in chain.iter().enumerate() {
            for (j, &lo) in chain.iter().enumerate() {
                if i <= j {
                    assert!(
                        lattice.outlives(hi, lo),
                        "expected {hi} to outlive {lo}"
                    );
                    assert_eq!(lattice.check_outlives(hi, lo), Ok(()));
                    assert_eq!(lattice.join(hi, lo), hi);
                    assert_eq!(lattice.meet(hi, lo), Some(lo));
                } else {
                    assert!(
                        !lattice.outlives(hi, lo),
                        "expected {hi} NOT to outlive {lo}"
                    );
                    assert!(lattice.check_outlives(hi, lo).is_err());
                    assert_eq!(lattice.join(hi, lo), lo);
                    assert_eq!(lattice.meet(hi, lo), Some(hi));
                }
            }
        }
    }

    #[test]
    fn strict_sibling_isolation_and_module_to_program_escape_refused() {
        let h = heap();
        let mut lattice = RegionLattice::new_in(h.alloc());

        let m1 = ModuleScopeId::new(1);
        let m2 = ModuleScopeId::new(2);
        let a1 = ActorScopeId::new(1);
        let a2 = ActorScopeId::new(2);
        let a3 = ActorScopeId::new(3);

        lattice.register_actor(a1, Some(m1));
        lattice.register_actor(a2, Some(m1));
        lattice.register_actor(a3, Some(m2));

        let mod1 = RegionTier::Module(m1);
        let mod2 = RegionTier::Module(m2);
        let act1 = RegionTier::Actor(a1);
        let act2 = RegionTier::Actor(a2);
        let act3 = RegionTier::Actor(a3);

        // Module(m) NEVER outlives Program -> prevents dylib/JIT escape into globals!
        assert!(!lattice.outlives(mod1, RegionTier::Program));
        let err = lattice
            .check_outlives(mod1, RegionTier::Program)
            .expect_err("module must not outlive program");
        assert_eq!(err, RegionEscapeDiagnostic::ModuleEscapesToProgram { module: m1 });
        assert!(err.message().contains("'module"));
        assert!(err.message().contains("'program"));

        // Distinct modules are incomparable siblings.
        assert!(!lattice.outlives(mod1, mod2));
        assert!(!lattice.outlives(mod2, mod1));
        assert_eq!(lattice.meet(mod1, mod2), None);
        assert_eq!(lattice.join(mod1, mod2), RegionTier::Program);
        assert_eq!(
            lattice.check_outlives(mod1, mod2),
            Err(RegionEscapeDiagnostic::CrossModuleEscape { source: m1, target: m2 })
        );

        // Distinct actors in the SAME module are incomparable; join is their shared Module(m1).
        assert!(!lattice.outlives(act1, act2));
        assert!(!lattice.outlives(act2, act1));
        assert_eq!(lattice.meet(act1, act2), None);
        assert_eq!(lattice.join(act1, act2), mod1);
        assert_eq!(
            lattice.check_outlives(act1, act2),
            Err(RegionEscapeDiagnostic::CrossActorEscape { source: a1, target: a2 })
        );

        // Actors in DIFFERENT modules join at Program; m1 does not outlive a3 in m2.
        assert_eq!(lattice.join(act1, act3), RegionTier::Program);
        assert!(!lattice.outlives(mod1, act3));
        assert_eq!(
            lattice.check_outlives(mod1, act3),
            Err(RegionEscapeDiagnostic::CrossModuleEscape { source: m1, target: m2 })
        );

        // Program-rooted actor (no enclosing module): Module(m1) escaping to it reports
        // `ModuleEscapesToProgram`, never a fabricated `ModuleScopeId(0)`.
        let prog_actor = ActorScopeId::new(99);
        lattice.register_actor(prog_actor, None);
        assert_eq!(
            lattice.check_outlives(mod1, RegionTier::Actor(prog_actor)),
            Err(RegionEscapeDiagnostic::ModuleEscapesToProgram { module: m1 })
        );
    }

    #[test]
    fn rejects_invalid_parent_order_and_cycles() {
        let h = heap();
        let mut lattice = RegionLattice::new_in(h.alloc());

        let r1 = LexicalRegionId::new(1);
        let r2 = LexicalRegionId::new(2);
        assert_eq!(lattice.register_lexical(r1, ParentRegion::Program), Ok(()));
        assert_eq!(lattice.register_lexical(r2, ParentRegion::Lexical(r1)), Ok(()));
        // Trying to re-parent r1 under r2 would create a cycle r1 -> r2 -> r1.
        assert_eq!(
            lattice.register_lexical(r1, ParentRegion::Lexical(r2)),
            Err(RegionLatticeError::ParentCycle {
                region: RegionTier::LexicalRegion { id: r1, parent: ParentRegion::Lexical(r2) }
            })
        );
        // Lexical region cannot be parented under a local stack borrow.
        assert_eq!(
            lattice.register_lexical(LexicalRegionId::new(3), ParentRegion::Local(9)),
            Err(RegionLatticeError::InvalidParentOrder { child_rank: 3, parent_rank: 5 })
        );
    }

    #[test]
    fn owned_check_separates_owned_from_program_borrowed_and_scoped() {
        let h = heap();
        let mut lattice = RegionLattice::new_in(h.alloc());
        let m1 = ModuleScopeId::new(1);
        let a1 = ActorScopeId::new(1);
        lattice.register_actor(a1, Some(m1));

        // 1. Zero borrowed regions -> Owned (satisfies both `T: Owned` and legacy `T: 'static`).
        let owned = OwnedCheck::classify_regions(&lattice, &[]);
        assert_eq!(owned, OwnershipClass::Owned);
        assert!(OwnedCheck::satisfies_owned(owned));
        assert!(owned.satisfies_legacy_static());
        assert!(OwnedCheck::satisfies_outlives(&lattice, owned, RegionTier::Program));

        // 2. Immortal `'program` borrow -> ProgramBorrowed (satisfies `'static`, NOT `Owned`!).
        let prog_ref = OwnedCheck::classify_regions(&lattice, &[RegionTier::Program]);
        assert_eq!(prog_ref, OwnershipClass::ProgramBorrowed);
        assert!(!OwnedCheck::satisfies_owned(prog_ref));
        assert!(prog_ref.satisfies_legacy_static());
        assert!(OwnedCheck::satisfies_outlives(&lattice, prog_ref, RegionTier::Program));

        // 3. Mixed `'program` + `'module` + `'actor` -> ScopedBorrowed { shortest: Actor(a1) }.
        let scoped = OwnedCheck::classify_regions(
            &lattice,
            &[RegionTier::Program, RegionTier::Module(m1), RegionTier::Actor(a1)],
        );
        assert_eq!(
            scoped,
            OwnershipClass::ScopedBorrowed {
                shortest: RegionTier::Actor(a1),
                disjoint_peer: None,
            }
        );
        assert!(!OwnedCheck::satisfies_owned(scoped));
        assert!(!scoped.satisfies_legacy_static());
        assert!(OwnedCheck::satisfies_outlives(&lattice, scoped, RegionTier::Actor(a1)));
        assert!(!OwnedCheck::satisfies_outlives(&lattice, scoped, RegionTier::Module(m1)));
        assert!(!OwnedCheck::satisfies_outlives(&lattice, scoped, RegionTier::Program));

        // 3b. Disjoint sibling borrows `(&'module1 str, &'module2 str)` outlive NEITHER module!
        let m2 = ModuleScopeId::new(2);
        let disjoint = OwnedCheck::classify_regions(
            &lattice,
            &[RegionTier::Module(m1), RegionTier::Module(m2)],
        );
        assert_eq!(
            disjoint,
            OwnershipClass::ScopedBorrowed {
                shortest: RegionTier::Module(m1),
                disjoint_peer: Some(RegionTier::Module(m2)),
            }
        );
        assert!(!OwnedCheck::satisfies_outlives(&lattice, disjoint, RegionTier::Module(m1)));
        assert!(!OwnedCheck::satisfies_outlives(&lattice, disjoint, RegionTier::Module(m2)));
        assert!(!OwnedCheck::satisfies_outlives(&lattice, disjoint, RegionTier::Program));

        // 4. Bridge to `Tys`: `u32` -> Owned; `&'static u32` -> ProgramBorrowed; `&'module u32` -> ScopedBorrowed.
        let mut cx = TyCx::new_in(h.alloc());
        let u32_ty = Ty::uint(UintTy::U32);
        let r_prog = Region::STATIC;
        let r_mod = cx.tys.re_early_param(0);
        let ref_prog = cx.tys.reference(r_prog, u32_ty, Mutability::Not);
        let ref_mod = cx.tys.reference(r_mod, u32_ty, Mutability::Not);

        let resolve = |r| {
            if r == r_prog {
                RegionTier::Program
            } else {
                RegionTier::Module(m1)
            }
        };
        assert_eq!(
            OwnedCheck::classify_ty(&cx.tys, &lattice, u32_ty, resolve, h.alloc()),
            Ok(OwnershipClass::Owned)
        );
        assert_eq!(
            OwnedCheck::classify_ty(&cx.tys, &lattice, ref_prog, resolve, h.alloc()),
            Ok(OwnershipClass::ProgramBorrowed)
        );
        assert_eq!(
            OwnedCheck::classify_ty(&cx.tys, &lattice, ref_mod, resolve, h.alloc()),
            Ok(OwnershipClass::ScopedBorrowed {
                shortest: RegionTier::Module(m1),
                disjoint_peer: None,
            })
        );
    }

    #[test]
    fn region_name_parsing_and_blaze_2026_11_static_lint() {
        assert_eq!(RegionName::parse("'program"), Ok(RegionName::Program));
        assert_eq!(RegionName::parse("'static"), Ok(RegionName::LegacyStatic));
        assert_eq!(
            RegionName::parse("'module"),
            Ok(RegionName::Module { alias: ModuleRegionAlias::Module })
        );
        assert_eq!(
            RegionName::parse("'dylib"),
            Ok(RegionName::Module { alias: ModuleRegionAlias::Dylib })
        );
        assert_eq!(
            RegionName::parse("'jit"),
            Ok(RegionName::Module { alias: ModuleRegionAlias::Jit })
        );
        assert_eq!(
            RegionName::parse("'actor"),
            Ok(RegionName::Actor { alias: ActorRegionAlias::Actor })
        );
        assert_eq!(
            RegionName::parse("'tenant"),
            Ok(RegionName::Actor { alias: ActorRegionAlias::Tenant })
        );
        assert_eq!(RegionName::parse("'self"), Ok(RegionName::SelfRegion));
        assert_eq!(RegionName::parse("'_"), Ok(RegionName::Elided));
        assert_eq!(RegionName::parse("'a"), Ok(RegionName::User("a")));
        assert_eq!(RegionName::parse("a"), Err(RegionParseError::MissingTick));
        assert_eq!(RegionName::parse("'"), Err(RegionParseError::EmptyName));
        assert_eq!(RegionName::parse("'1bad"), Err(RegionParseError::InvalidIdent));

        assert!(RegionName::Program.is_program_tier());
        assert!(RegionName::LegacyStatic.is_program_tier());
        assert!(!RegionName::SelfRegion.is_program_tier());

        assert_eq!(RegionName::Program.check_blaze_2026_11(StaticUsageContext::TypeBound), None);
        assert!(matches!(
            RegionName::LegacyStatic.check_blaze_2026_11(StaticUsageContext::TypeBound),
            Some(EditionRegionLint::AmbiguousStaticBound { .. })
        ));
        assert!(matches!(
            RegionName::LegacyStatic.check_blaze_2026_11(StaticUsageContext::ReferenceLifetime),
            Some(EditionRegionLint::PreferProgramLifetime { .. })
        ));
    }
}
