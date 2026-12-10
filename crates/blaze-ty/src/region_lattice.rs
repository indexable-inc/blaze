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

use crate::guarded::GuardedVec;
use crate::ids::{ArgKind, Region, Ty};
use crate::region_ty::{LexicalRegionId, MAX_WALK_DEPTH, MAX_WALK_STEPS};
use crate::tys::{PredKind, TyKind, Tys};

/// Maximum ancestor chain length walked in [`RegionLattice`] (Rule 18 bounded progress).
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

#[derive(Clone, Copy, Debug)]
struct ActorParentEntry {
    actor: ActorScopeId,
    parent_module: Option<ModuleScopeId>,
}

#[derive(Clone, Copy, Debug)]
struct LexicalParentEntry {
    id: LexicalRegionId,
    parent: ParentRegion,
}

#[derive(Clone, Copy, Debug)]
struct SelfOwnerParentEntry {
    struct_id: u32,
    owner_field: u16,
    parent: ParentRegion,
}

#[derive(Clone, Copy, Debug)]
struct LocalParentEntry {
    id: u32,
    parent: ParentRegion,
}

/// Unified partial-order lattice over [`RegionTier`] backed by an explicit caller allocator.
///
/// Tracks parent links for actors, lexical regions, self-referential struct owners, and local
/// borrows, answering [`RegionLattice::outlives`], [`RegionLattice::join`], [`RegionLattice::meet`],
/// and [`RegionLattice::check_outlives`] iteratively with zero recursion and zero ambient heap.
pub struct RegionLattice<'a> {
    actors: GuardedVec<'a, ActorParentEntry>,
    lexical: GuardedVec<'a, LexicalParentEntry>,
    self_owners: GuardedVec<'a, SelfOwnerParentEntry>,
    locals: GuardedVec<'a, LocalParentEntry>,
}

impl<'a> RegionLattice<'a> {
    /// Creates an empty [`RegionLattice`] rooted at [`RegionTier::Program`].
    pub fn new_in(alloc: Alloc<'a>) -> Self {
        Self {
            actors: GuardedVec::new_in(alloc),
            lexical: GuardedVec::new_in(alloc),
            self_owners: GuardedVec::new_in(alloc),
            locals: GuardedVec::new_in(alloc),
        }
    }

    /// Registers an actor scope, optionally enclosed by a loaded module `parent_module`.
    ///
    /// If `actor` was already registered, its parent link is updated in place.
    pub fn register_actor(&mut self, actor: ActorScopeId, parent_module: Option<ModuleScopeId>) {
        for entry in self.actors.as_mut_slice() {
            if entry.actor == actor {
                entry.parent_module = parent_module;
                return;
            }
        }
        self.actors.push(ActorParentEntry { actor, parent_module });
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
        let child_tier = RegionTier::LexicalRegion { id, parent };
        let parent_tier = self.resolve_parent(parent);
        if self.outlives(child_tier, parent_tier) {
            return Err(RegionLatticeError::ParentCycle { region: child_tier });
        }
        for entry in self.lexical.as_mut_slice() {
            if entry.id == id {
                entry.parent = parent;
                return Ok(());
            }
        }
        self.lexical.push(LexicalParentEntry { id, parent });
        Ok(())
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
        for entry in self.self_owners.as_mut_slice() {
            if entry.struct_id == struct_id && entry.owner_field == owner_field {
                entry.parent = parent;
                return Ok(());
            }
        }
        self.self_owners.push(SelfOwnerParentEntry { struct_id, owner_field, parent });
        Ok(())
    }

    /// Registers a local stack borrow `'a` under `parent`, checking acyclicity.
    pub fn register_local(
        &mut self,
        id: u32,
        parent: ParentRegion,
    ) -> Result<(), RegionLatticeError> {
        let child_tier = RegionTier::Local { id, parent };
        let parent_tier = self.resolve_parent(parent);
        if self.outlives(child_tier, parent_tier) {
            return Err(RegionLatticeError::ParentCycle { region: child_tier });
        }
        for entry in self.locals.as_mut_slice() {
            if entry.id == id {
                entry.parent = parent;
                return Ok(());
            }
        }
        self.locals.push(LocalParentEntry { id, parent });
        Ok(())
    }

    /// Resolves a [`ParentRegion`] handle into its canonical [`RegionTier`] using registered links.
    pub fn resolve_parent(&self, parent: ParentRegion) -> RegionTier {
        match parent {
            ParentRegion::Program => RegionTier::Program,
            ParentRegion::Module(m) => RegionTier::Module(m),
            ParentRegion::Actor(a) => RegionTier::Actor(a),
            ParentRegion::Lexical(id) => {
                let p = self
                    .lexical
                    .as_slice()
                    .iter()
                    .find(|e| e.id == id)
                    .map_or(ParentRegion::Program, |e| e.parent);
                RegionTier::LexicalRegion { id, parent: p }
            }
            ParentRegion::SelfOwner { struct_id, owner_field } => {
                RegionTier::SelfOwner { struct_id, owner_field }
            }
            ParentRegion::Local(id) => {
                let p = self
                    .locals
                    .as_slice()
                    .iter()
                    .find(|e| e.id == id)
                    .map_or(ParentRegion::Program, |e| e.parent);
                RegionTier::Local { id, parent: p }
            }
        }
    }

    /// Returns the immediate parent tier of `region`, or `None` for the top root [`RegionTier::Program`].
    pub fn parent_of(&self, region: RegionTier) -> Option<RegionTier> {
        match region {
            RegionTier::Program => None,
            RegionTier::Module(_) => Some(RegionTier::Program),
            RegionTier::Actor(actor) => {
                let parent_mod = self
                    .actors
                    .as_slice()
                    .iter()
                    .find(|e| e.actor == actor)
                    .and_then(|e| e.parent_module);
                match parent_mod {
                    Some(m) => Some(RegionTier::Module(m)),
                    None => Some(RegionTier::Program),
                }
            }
            RegionTier::LexicalRegion { id, parent } => {
                let resolved_parent = self
                    .lexical
                    .as_slice()
                    .iter()
                    .find(|e| e.id == id)
                    .map_or(parent, |e| e.parent);
                Some(self.resolve_parent(resolved_parent))
            }
            RegionTier::SelfOwner { struct_id, owner_field } => {
                let resolved_parent = self
                    .self_owners
                    .as_slice()
                    .iter()
                    .find(|e| e.struct_id == struct_id && e.owner_field == owner_field)
                    .map_or(ParentRegion::Program, |e| e.parent);
                Some(self.resolve_parent(resolved_parent))
            }
            RegionTier::Local { id, parent } => {
                let resolved_parent = self
                    .locals
                    .as_slice()
                    .iter()
                    .find(|e| e.id == id)
                    .map_or(parent, |e| e.parent);
                Some(self.resolve_parent(resolved_parent))
            }
        }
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
        let mut cursor = self.parent_of(b);
        for _ in 0..MAX_LATTICE_DEPTH {
            let Some(cur) = cursor else {
                return false;
            };
            if cur.same_identity(a) {
                return true;
            }
            if cur.tier_rank() < a.tier_rank() {
                return false;
            }
            cursor = self.parent_of(cur);
        }
        false
    }

    /// Returns the canonical [`RegionTier`] for `region`, replacing any stale embedded `parent`
    /// on `LexicalRegion`/`Local` with its registered parent in `self` (when registered).
    pub fn canonicalize(&self, region: RegionTier) -> RegionTier {
        match region {
            RegionTier::LexicalRegion { id, parent } => {
                let p = self
                    .lexical
                    .as_slice()
                    .iter()
                    .find(|e| e.id == id)
                    .map_or(parent, |e| e.parent);
                RegionTier::LexicalRegion { id, parent: p }
            }
            RegionTier::Local { id, parent } => {
                let p = self
                    .locals
                    .as_slice()
                    .iter()
                    .find(|e| e.id == id)
                    .map_or(parent, |e| e.parent);
                RegionTier::Local { id, parent: p }
            }
            RegionTier::Program
            | RegionTier::Module(_)
            | RegionTier::Actor(_)
            | RegionTier::SelfOwner { .. } => region,
        }
    }

    /// Least upper bound (`join` / lowest common ancestor): the shortest region that outlives
    /// both `a` and `b`. Always exists because [`RegionTier::Program`] is the unique top element.
    pub fn join(&self, a: RegionTier, b: RegionTier) -> RegionTier {
        let a = self.canonicalize(a);
        let b = self.canonicalize(b);
        if self.outlives(a, b) {
            return a;
        }
        if self.outlives(b, a) {
            return b;
        }
        let mut chain_a: [Option<RegionTier>; MAX_LATTICE_DEPTH] = [None; MAX_LATTICE_DEPTH];
        let mut len_a: usize = 0;
        let mut cur_a = Some(a);
        while let Some(node) = cur_a {
            if len_a >= MAX_LATTICE_DEPTH {
                break;
            }
            chain_a[len_a] = Some(node);
            len_a += 1;
            cur_a = self.parent_of(node);
        }

        let mut cur_b = Some(b);
        for _ in 0..MAX_LATTICE_DEPTH {
            let Some(node_b) = cur_b else {
                break;
            };
            for slot in &chain_a[..len_a] {
                if let Some(node_a) = *slot
                    && node_a.same_identity(node_b)
                {
                    return self.canonicalize(node_a);
                }
            }
            cur_b = self.parent_of(node_b);
        }
        RegionTier::Program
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
                RegionEscapeDiagnostic::LocalBorrowEscape { local_id: 0, target }
            }
        })
    }

    /// Walks up from `region` to find its enclosing [`ModuleScopeId`], if any.
    pub fn enclosing_module(&self, region: RegionTier) -> Option<ModuleScopeId> {
        let mut cur = Some(region);
        for _ in 0..MAX_LATTICE_DEPTH {
            let node = cur?;
            if let RegionTier::Module(m) = node {
                return Some(m);
            }
            cur = self.parent_of(node);
        }
        None
    }

    /// Walks up from `region` to find its enclosing [`ActorScopeId`], if any.
    pub fn enclosing_actor(&self, region: RegionTier) -> Option<ActorScopeId> {
        let mut cur = Some(region);
        for _ in 0..MAX_LATTICE_DEPTH {
            let node = cur?;
            if let RegionTier::Actor(a) = node {
                return Some(a);
            }
            cur = self.parent_of(node);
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
        if regions.is_empty() {
            return OwnershipClass::Owned;
        }
        let mut shortest_scoped: Option<RegionTier> = None;
        let mut disjoint_peer: Option<RegionTier> = None;
        for &r in regions {
            if matches!(r, RegionTier::Program) {
                continue;
            }
            match shortest_scoped {
                None => shortest_scoped = Some(r),
                Some(prev) => match lattice.meet(prev, r) {
                    Some(tighter) => shortest_scoped = Some(tighter),
                    None => {
                        if disjoint_peer.is_none() {
                            disjoint_peer = Some(r);
                        }
                    }
                },
            }
        }
        match shortest_scoped {
            None => OwnershipClass::ProgramBorrowed,
            Some(shortest) => OwnershipClass::ScopedBorrowed { shortest, disjoint_peer },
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
                Some(peer) => lattice.outlives(shortest, target) && lattice.outlives(peer, target),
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
        let mut stack: GuardedVec<'_, (Ty, usize)> = GuardedVec::with_capacity_in(16, alloc);
        let mut regions: GuardedVec<'_, RegionTier> = GuardedVec::with_capacity_in(8, alloc);
        stack.push((root, 0));
        let mut steps: usize = 0;

        while let Some((ty, depth)) = stack.pop() {
            if depth > MAX_WALK_DEPTH {
                return Err(RegionLatticeError::DepthLimitExceeded { max_depth: MAX_WALK_DEPTH });
            }
            steps += 1;
            if steps > MAX_WALK_STEPS {
                return Err(RegionLatticeError::StepLimitExceeded { max_steps: MAX_WALK_STEPS });
            }
            let next = depth + 1;
            match tys.ty_kind(ty) {
                TyKind::Bool
                | TyKind::Char
                | TyKind::Int(_)
                | TyKind::Uint(_)
                | TyKind::Float(_)
                | TyKind::SubByteInt(_)
                | TyKind::SmallFloat(_)
                | TyKind::Str
                | TyKind::Never
                | TyKind::Foreign(_)
                | TyKind::Param(_)
                | TyKind::Bound(_, _)
                | TyKind::Canonical(_)
                | TyKind::Placeholder(_, _)
                | TyKind::TyVar(_)
                | TyKind::IntVar(_)
                | TyKind::FloatVar(_)
                | TyKind::Error
                | TyKind::NotAType => {}
                TyKind::Ref(region, inner, _) | TyKind::OutRef(region, inner) => {
                    regions.push(resolve_region(region));
                    stack.push((inner, next));
                }
                TyKind::Dynamic(preds, region) => {
                    regions.push(resolve_region(region));
                    for &pred_arg in tys.list(preds).iter().rev() {
                        if let Some(pred_ty) = pred_arg.ty()
                            && let Some(pred) = tys.as_pred(pred_ty)
                        {
                            match tys.pred_kind(pred) {
                                PredKind::ExTrait(_, args) | PredKind::ExProjection(_, args) => {
                                    for &arg in tys.list(args).iter().rev() {
                                        match arg.kind() {
                                            ArgKind::Region(r) => regions.push(resolve_region(r)),
                                            ArgKind::Ty(child) => stack.push((child, next)),
                                            ArgKind::Const(_) => {}
                                        }
                                    }
                                }
                                PredKind::Trait(_, _)
                                | PredKind::NotTrait(_, _)
                                | PredKind::Projection(_, _)
                                | PredKind::RegionOutlives(_, _)
                                | PredKind::TypeOutlives(_, _)
                                | PredKind::WellFormed(_)
                                | PredKind::ConstHasType(_, _)
                                | PredKind::ConstEvaluatable(_)
                                | PredKind::Subtype(_, _)
                                | PredKind::Coerce(_, _)
                                | PredKind::AliasEq(_, _)
                                | PredKind::AliasSub(_, _)
                                | PredKind::DynCompatible(_)
                                | PredKind::NormalizesTo(_, _)
                                | PredKind::ConstEquate(_, _)
                                | PredKind::Ambiguous
                                | PredKind::ExAuto(_)
                                | PredKind::NotAPred => {}
                            }
                        }
                    }
                }
                TyKind::Array(inner, _)
                | TyKind::Slice(inner)
                | TyKind::Pat(inner, _)
                | TyKind::RawPtr(inner, _) => {
                    stack.push((inner, next));
                }
                TyKind::Adt(_, args)
                | TyKind::FnDef(_, args)
                | TyKind::FnPtr(args, _)
                | TyKind::Closure(_, args)
                | TyKind::CoroutineClosure(_, args)
                | TyKind::Coroutine(_, args)
                | TyKind::CoroutineWitness(_, args)
                | TyKind::Tuple(args)
                | TyKind::Record(_, args)
                | TyKind::Union(args)
                | TyKind::Alias { args, .. } => {
                    for &arg in tys.list(args).iter().rev() {
                        match arg.kind() {
                            ArgKind::Region(r) => regions.push(resolve_region(r)),
                            ArgKind::Ty(child) => stack.push((child, next)),
                            ArgKind::Const(_) => {}
                        }
                    }
                }
            }
        }

        Ok(Self::classify_regions(lattice, regions.as_slice()))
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
