//! End-to-end `using` capability resolution, `with` lexical scoping, `region tmp = ...;`,
//! `T in r` region provenance, escape checking, and unique-region inference (`blaze-typeck`).
//!
//! Runs in `Machine::end_sequence` right after `select_all()` when every local binding's type
//! and every callee's instantiated `using` parameter types are settled.
//!
//! - Zero-cost O(1) fast path when the body uses no `using`, `with`, `region`, or `in r`.
//! - Explicit iterative work stack (zero recursion, bounded steps: Rule 18).
//! - Delegates transitive region escape proofs to [`blaze_ty::region_ty::RegionAnalysis`] via
//!   [`crate::rules::region_escape::RegionEnv`].
//! - Records resolved implicit call arguments into `Machine::call_using_args` (zero TLS,
//!   lowered directly to trailing ABI arguments in MIR/LIR/flow) and records local region
//!   ownership into `Machine::local_region_owners` (read by `front2/drop_with.rs`).

use blaze_own::blaze_int::idx;
use blaze_hash::cap::Map as HashMap;
use blaze_own::{DropWith, LinearGuard};
use crate::error::table_alloc;
use blaze_own::Alloc;
use blaze_zir::FnMode;
use blaze_ty::effect_ty::{
    CapClassId, CapClassifier, CapClassifierError, RcapSet, ReachCap, rcap_filter_check,
};
use blaze_ty::mode_ty::{
    ModalKind, Mode, ModeCrossVerdict, can_cross_actor_spawn, can_escape_region,
};
use blaze_ty::region_lattice::{
    ActorScopeId, ModuleScopeId, ParentRegion, RegionEscapeDiagnostic, RegionLattice, RegionName,
    RegionTier,
};
use blaze_ty::region_ty::{LexicalRegionId, RegionAnalysisError, RegionScope, RegionTyId};

use crate::body::{Expr, Pat, Stmt, StructBase};
use crate::columns::{AdjustKind, UsingPassMode};
use crate::diag::{About, At, Diag, DiagCode};
use crate::error::{CheckError, Limit, Malformed, Stop};
use crate::ids::{ExprId, ItemKey, LangItem, Mutbl, Name, PatId, StmtId};
use crate::machine::{Lower, Machine};
use crate::portable::{PNode, PTy};
use crate::rules::region_escape::RegionEnv;
use crate::ty::{Cause, Goal, Ty, TyList, TyView, TypeCtx};
use crate::world::{Adt, AdtKind, Def, FnSig, PClause, TraitDefaults, TraitFlags, TypeAttrs, World};

/// Maximum iterative work-stack steps in one body pass (Rule 18).
const MAX_STEPS: usize = 1 << 16;
/// Maximum structural type comparison depth (Rule 18).
const MAX_TY_DEPTH: usize = 32;
/// Maximum iterative steps when classifying a type's OxCaml [`ModalKind`] (Rule 18).
const MAX_MODAL_STEPS: usize = 256;

/// A missing capability before writeback (`Ty`), in a checked record (`PTy`),
/// or rendered with the caller's name and type printers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UsingMissingWitness<T = PTy, N = Name> {
    pub name: N,
    pub req_ty: T,
}

impl<T> UsingMissingWitness<T> {
    /// Resolve the interned name and instantiated type in their original tables.
    pub fn display<'s>(
        self,
        name_of: impl FnOnce(Name) -> &'s str,
        type_of: impl FnOnce(T) -> &'s str,
    ) -> UsingMissingWitness<&'s str, &'s str> {
        UsingMissingWitness { name: name_of(self.name), req_ty: type_of(self.req_ty) }
    }
}

/// Format the insertion suggestion without allocating a diagnostic string.
pub fn format_add_using_witness(
    name: &str,
    ty_display: &str,
    f: &mut core::fmt::Formatter<'_>,
) -> core::fmt::Result {
    write!(f, "add using {name}: {ty_display}")
}

impl core::fmt::Display for UsingMissingWitness<&str, &str> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        format_add_using_witness(self.name, self.req_ty, f)
    }
}

impl Diag {
    /// Recover the structured suggestion directly from the portable diagnostic.
    pub fn missing_using(&self) -> Option<UsingMissingWitness> {
        if self.code != DiagCode::MissingCapability {
            return None;
        }
        Some(UsingMissingWitness { name: self.name?, req_ty: self.expected? })
    }
}

fn region_expr<T>(column: &[T], expr: ExprId) -> Result<&T, CheckError> {
    column.get(expr.ix()).ok_or(CheckError::Malformed(Malformed::Expr(expr)))
}

/// Reject oversized columns before reserving storage or expanding a worklist.
fn region_capacity(len: usize) -> Result<usize, CheckError> {
    if len > MAX_STEPS {
        return Err(CheckError::Limit(Limit::Steps));
    }
    Ok(len)
}

/// Validates a set of captured `using` / reach capabilities (`rcaps`) against
/// [`CapClassifier::ACTOR_SPAWN_SAFE`] (`except(LocalRegion) ∩ except(ThreadLocal) ∩
/// except(NonPortable)`) at an `actors.spawn` isolation boundary.
#[inline]
pub(crate) const fn check_actor_spawn_rcaps(rcaps: &RcapSet) -> Result<(), CapClassifierError> {
    rcap_filter_check(rcaps, &CapClassifier::ACTOR_SPAWN_SAFE)
}

/// Lifts a closure or value's captured capabilities (`rcaps`) into existential reach capabilities
/// (`container_id*`) for a generic container (`Vec<Box<dyn Fn>>`, iterator, tuple, struct) and
/// validates them against `classifier`.
#[inline]
pub(crate) fn check_container_rcaps(
    rcaps: &RcapSet,
    container_id: u32,
    classifier: &CapClassifier,
) -> Result<RcapSet, CapClassifierError> {
    let lifted = rcaps.lift_through_container(container_id)?;
    rcap_filter_check(&lifted, classifier)?;
    Ok(lifted)
}

/// Built-in unified region lattice names recognized in `T in r` annotations and function
/// signatures (accepting both tick-prefixed `'module` and bare `module` forms).
const BUILTIN_REGION_NAMES: [(Name, &str); 16] = [
    (Name::of("program"), "'program"),
    (Name::of("'program"), "'program"),
    (Name::of("static"), "'static"),
    (Name::of("'static"), "'static"),
    (Name::of("module"), "'module"),
    (Name::of("'module"), "'module"),
    (Name::of("dylib"), "'dylib"),
    (Name::of("'dylib"), "'dylib"),
    (Name::of("jit"), "'jit"),
    (Name::of("'jit"), "'jit"),
    (Name::of("actor"), "'actor"),
    (Name::of("'actor"), "'actor"),
    (Name::of("tenant"), "'tenant"),
    (Name::of("'tenant"), "'tenant"),
    (Name::of("self"), "'self"),
    (Name::of("'self"), "'self"),
];

/// Resolves a built-in unified region name (`'program`, `'static`, `'module`, `'dylib`, `'jit`,
/// `'actor`, `'tenant`, `'self`) into its [`RegionTier`] for the current body.
pub(crate) fn resolve_builtin_region_tier(
    name: Name,
    current_module: ModuleScopeId,
    current_actor: ActorScopeId,
) -> Option<RegionTier> {
    let mut spelling: Option<&str> = None;
    for &(known, token) in &BUILTIN_REGION_NAMES {
        if known == name {
            spelling = Some(token);
            break;
        }
    }
    let parsed = RegionName::parse(spelling?).ok()?;
    match parsed {
        RegionName::Program | RegionName::LegacyStatic => Some(RegionTier::Program),
        RegionName::Module { .. } => Some(RegionTier::Module(current_module)),
        RegionName::Actor { .. } => Some(RegionTier::Actor(current_actor)),
        RegionName::SelfRegion => Some(RegionTier::SelfOwner { struct_id: 0, owner_field: 0 }),
        RegionName::Elided | RegionName::User(_) => None,
    }
}

/// Verifies `value_tier: target_tier` against the unified [`RegionLattice`], returning an
/// actionable [`RegionEscapeDiagnostic`] (e.g., `"cannot store 'module reference into 'program global — module may unload"`).
#[inline]
pub(crate) fn check_lattice_region_outlives(
    lattice: &RegionLattice<'_>,
    value_tier: RegionTier,
    target_tier: RegionTier,
) -> Result<(), RegionEscapeDiagnostic> {
    lattice.check_outlives(value_tier, target_tier)
}

/// Region-tier provenance carried by a local binding, expression, or closure environment.
///
/// Tracks either unconstrained (no lattice tag), a single tightest [`RegionTier`], or a pair of
/// incomparable sibling tiers (e.g. `(&'module1 str, &'module2 str)`) so combining incomparable
/// scopes never drops either constraint.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum TierProvenance {
    Unconstrained,
    Single(RegionTier),
    Disjoint(RegionTier, RegionTier),
}

impl TierProvenance {
    #[inline]
    fn tighten(self, lattice: &RegionLattice<'_>, next: RegionTier) -> Self {
        let next = lattice.canonicalize(next);
        match self {
            TierProvenance::Unconstrained => TierProvenance::Single(next),
            TierProvenance::Single(prev) => match lattice.meet(prev, next) {
                Some(tighter) => TierProvenance::Single(tighter),
                None => TierProvenance::Disjoint(prev, next),
            },
            TierProvenance::Disjoint(a, b) => match lattice.meet(a, next) {
                Some(tighter) => TierProvenance::Disjoint(tighter, b),
                None => match lattice.meet(b, next) {
                    Some(tighter) => TierProvenance::Disjoint(a, tighter),
                    None => TierProvenance::Disjoint(a, b),
                },
            },
        }
    }

    #[inline]
    fn merge(self, lattice: &RegionLattice<'_>, other: Self) -> Self {
        match other {
            TierProvenance::Unconstrained => self,
            TierProvenance::Single(t) => self.tighten(lattice, t),
            TierProvenance::Disjoint(a, b) => self.tighten(lattice, a).tighten(lattice, b),
        }
    }

    #[inline]
    fn check_outlives(
        self,
        lattice: &RegionLattice<'_>,
        target: RegionTier,
    ) -> Result<(), RegionEscapeDiagnostic> {
        match self {
            TierProvenance::Unconstrained => Ok(()),
            TierProvenance::Single(t) => check_lattice_region_outlives(lattice, t, target),
            TierProvenance::Disjoint(a, b) => {
                check_lattice_region_outlives(lattice, a, target)?;
                check_lattice_region_outlives(lattice, b, target)
            }
        }
    }

    #[inline]
    const fn has_self_owner(self) -> bool {
        match self {
            TierProvenance::Unconstrained => false,
            TierProvenance::Single(t) => matches!(t, RegionTier::SelfOwner { .. }),
            TierProvenance::Disjoint(a, b) => {
                matches!(a, RegionTier::SelfOwner { .. }) || matches!(b, RegionTier::SelfOwner { .. })
            }
        }
    }

    #[inline]
    const fn as_target_tier(self) -> Option<RegionTier> {
        match self {
            TierProvenance::Unconstrained | TierProvenance::Disjoint(_, _) => None,
            TierProvenance::Single(t) => Some(t),
        }
    }
}

/// Reserved capability names corresponding to intrinsic soundness traits that MUST remain
/// globally coherent and can never be scoped or overridden via `with` (Rule 1).
const INTRINSIC_CAP_NAMES: [Name; 8] = [
    Name::of("drop"),
    Name::of("copy"),
    Name::of("drop_with"),
    Name::of("send"),
    Name::of("sync"),
    Name::of("sized"),
    Name::of("unpin"),
    Name::of("freeze"),
];

fn is_intrinsic_cap_name(name: Name) -> bool {
    INTRINSIC_CAP_NAMES.contains(&name)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CapOrigin {
    /// Incoming `using` parameter on the enclosing function signature.
    UsingParam,
    /// Explicit lexical `with cap = expr { ... }` scope binding.
    With,
    /// Local `region tmp = ...;` allocator binding.
    Region,
}

#[derive(Clone, Copy, Debug)]
struct ActiveCap {
    pat: PatId,
    name: Name,
    ty: Ty,
    is_mut: bool,
    origin: CapOrigin,
}

/// Classification of a callee `using` parameter for unified capability + scoped behavioral trait
/// instance resolution.
enum ScopedParamKind<'a> {
    /// Ordinary concrete capability (`using alloc: Alloc<'_>`, `using cx: &Cx`, etc.).
    Concrete,
    /// Attempted to scope an intrinsic soundness trait (`Copy`, `Drop`, `DropWith`, `Send`,
    /// `Sync`, `Sized`, `Unpin`, `Freeze`) or `#[blaze::coherent]` trait (Rule 1).
    ForbiddenIntrinsic,
    /// Monomorphized zero-cost generic scoped behavioral trait parameter
    /// (`using ord: O` / `using ord: &O` where `O: OrdStrategy<T>`).
    Generic {
        req_ref_mutbl: Option<Mutbl>,
        req_inner: Ty,
        bounds: crate::zir::Guarded<'a, blaze_own::cap::Vec<(ItemKey, TyList)>>,
    },
    /// Dynamic trait-object scoped behavioral trait parameter (`using ord: &dyn OrdStrategy<T>`).
    Dynamic {
        req_ref_mutbl: Option<Mutbl>,
        bounds: crate::zir::Guarded<'a, blaze_own::cap::Vec<(ItemKey, TyList)>>,
    },
}

#[derive(Clone, Copy, Debug)]
struct ActiveRegion {
    name: Name,
    id: LexicalRegionId,
    pat: PatId,
    is_caller: bool,
}

/// Each scope records the heads it displaced, so leaving a block restores shadowed
/// names and patterns in time proportional to the bindings introduced there.
#[blaze::linear]
struct ActiveRegions {
    stack: blaze_own::cap::Vec<ActiveRegionEntry>,
    names: HashMap<Name, usize>,
    patterns: HashMap<PatId, usize>,
}

impl DropWith<Alloc<'_>> for ActiveRegions {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.stack.drop_with(alloc);
        self.names.drop_with(alloc);
        self.patterns.drop_with(alloc);
    }
}

struct ActiveRegionEntry {
    region: ActiveRegion,
    previous_name: Option<usize>,
    previous_pattern: Option<usize>,
    local: Option<usize>,
}

impl ActiveRegions {
    fn new(capacity: usize) -> Result<Self, CheckError> using alloc: Alloc<'_> {
        let mut regions = LinearGuard::new(Self {
            stack: blaze_own::cap::Vec::new(),
            names: HashMap::new(),
            patterns: HashMap::new(),
        }, |r| r.drop_with(alloc));
        regions.stack.try_reserve(capacity).map_err(table_alloc)?;
        regions.names.try_reserve(capacity).map_err(table_alloc)?;
        regions.patterns.try_reserve(capacity).map_err(table_alloc)?;
        Ok(LinearGuard::dismiss(regions))
    }

    fn push(&mut self, region: ActiveRegion) -> Result<(), CheckError> using alloc: Alloc<'_> {
        let i = self.stack.len();
        self.stack.try_reserve(1).map_err(table_alloc)?;
        self.names.try_reserve(1).map_err(table_alloc)?;
        self.patterns.try_reserve(1).map_err(table_alloc)?;
        let previous_name = self.names.try_insert(region.name, i).map_err(|r| table_alloc(r.why))?;
        let previous_pattern = self.patterns.try_insert(region.pat, i).map_err(|r| table_alloc(r.why))?;
        let local = if region.is_caller {
            previous_pattern.and_then(|prev| self.stack.get(prev)?.local)
        } else {
            Some(i)
        };
        self.stack.try_push(ActiveRegionEntry { region, previous_name, previous_pattern, local })
            .map_err(|r| table_alloc(r.why))
    }

    fn truncate(&mut self, mark: usize) -> Result<(), CheckError> {
        while self.stack.len() > mark {
            let binding = self.stack.pop().ok_or(CheckError::Limit(Limit::Frames))?;
            let region = binding.region;
            if let Some(prev) = binding.previous_name {
                *self.names.get_mut(&region.name).ok_or(CheckError::Limit(Limit::Frames))? = prev;
            } else {
                self.names.remove(&region.name).ok_or(CheckError::Limit(Limit::Frames))?;
            }
            if let Some(prev) = binding.previous_pattern {
                *self.patterns.get_mut(&region.pat).ok_or(CheckError::Limit(Limit::Frames))? = prev;
            } else {
                self.patterns.remove(&region.pat).ok_or(CheckError::Limit(Limit::Frames))?;
            }
        }
        Ok(())
    }

    fn named(&self, name: Name) -> Option<ActiveRegion> {
        Some(self.stack.get(*self.names.get(&name)?)?.region)
    }

    fn by_pat(&self, pat: PatId) -> Option<ActiveRegion> {
        Some(self.stack.get(*self.patterns.get(&pat)?)?.region)
    }

    fn local(&self, pat: PatId) -> Option<ActiveRegion> {
        let &i = self.patterns.get(&pat)?;
        let index = self.stack.get(i)?.local?;
        Some(self.stack.get(index)?.region)
    }
}

#[derive(Clone, Copy, Debug)]
enum Action {
    EnterExpr(ExprId),
    ExitExpr(ExprId),
    EnterStmt(StmtId),
    ExitStmt(StmtId),
    BindPat {
        pat: PatId,
        from_expr: ExprId,
    },
    ExitBlock {
        expr: ExprId,
        ctx_mark: usize,
        reg_mark: usize,
        local_regions_start: usize,
    },
}

/// Structural type equality including region headers outside `TyView` (explicit iterative worklist
/// bounded by `MAX_TY_DEPTH`, zero direct recursion per Rule 18).
fn ty_eq<C: TypeCtx>(cx: &mut C, a: Ty, b: Ty, alloc: Alloc<'_>) -> bool {
    const WORKLIST_CAP: usize = 128;
    fn push_list<C: TypeCtx>(
        tcx: &mut C,
        l1: TyList,
        l2: TyList,
        push_pair: &mut impl FnMut(&mut C, Ty, Ty) -> bool,
    ) -> bool {
        let n = tcx.list_len(l1);
        if n != tcx.list_len(l2) {
            return false;
        }
        for i in 0..n {
            let x = tcx.list_get(l1, i);
            let y = tcx.list_get(l2, i);
            if !push_pair(tcx, x, y) {
                return false;
            }
        }
        true
    }

    let a = cx.shallow_resolve(a);
    let b = cx.shallow_resolve(b);
    if a == b {
        return true;
    }
    let mut seen = blaze_hash::HashSet::new_in(alloc);
    let mut stack = [(a, b, 0usize); WORKLIST_CAP];
    let mut sp = 1usize;
    let mut remaining = MAX_STEPS;

    while sp > 0 {
        sp -= 1;
        let Some(&(a, b, depth)) = stack.get(sp) else {
            return false;
        };
        if depth > MAX_TY_DEPTH {
            return false;
        }
        if !cx.same_region_header(a, b) {
            return false;
        }
        // Deduplicate before reserving a stack slot. A shared tuple may
        // repeat the same child both within a list and across parents.
        let mut push_pair = |tcx: &mut C, x: Ty, y: Ty| {
            if remaining == 0 {
                return false;
            }
            remaining -= 1;
            let x = tcx.shallow_resolve(x);
            let y = tcx.shallow_resolve(y);
            if x == y || !seen.insert((x, y)) {
                return true;
            }
            let Some(slot) = stack.get_mut(sp) else { return false };
            *slot = (x, y, depth + 1);
            sp += 1;
            true
        };
        let vb = cx.view(b);
        let ok = match cx.view(a) {
            TyView::Bool => matches!(vb, TyView::Bool),
            TyView::Char => matches!(vb, TyView::Char),
            TyView::Str => matches!(vb, TyView::Str),
            TyView::Never => matches!(vb, TyView::Never),
            TyView::Int(x) => matches!(vb, TyView::Int(y) if x == y),
            TyView::Uint(x) => matches!(vb, TyView::Uint(y) if x == y),
            TyView::Float(x) => matches!(vb, TyView::Float(y) if x == y),
            TyView::Param(x) => matches!(vb, TyView::Param(y) if x == y),
            TyView::Foreign(k1) => matches!(vb, TyView::Foreign(k2) if k1 == k2),
            TyView::ConstParam(p1) => matches!(vb, TyView::ConstParam(p2) if p1 == p2),
            TyView::ExAuto(k1) => matches!(vb, TyView::ExAuto(k2) if k1 == k2),
            TyView::Ref(m1, t1) => {
                let TyView::Ref(m2, t2) = vb else { return false };
                if m1 != m2 { return false; }
                push_pair(cx, t1, t2)
            }
            TyView::Ptr(m1, t1) => {
                let TyView::Ptr(m2, t2) = vb else { return false };
                if m1 != m2 { return false; }
                push_pair(cx, t1, t2)
            }
            TyView::OutRef(t1) => {
                let TyView::OutRef(t2) = vb else { return false };
                push_pair(cx, t1, t2)
            }
            TyView::Slice(t1) => {
                let TyView::Slice(t2) = vb else { return false };
                push_pair(cx, t1, t2)
            }
            TyView::Array(t1, c1) => {
                let TyView::Array(t2, c2) = vb else { return false };
                push_pair(cx, t1, t2)
                    && push_pair(cx, c1, c2)
            }
            TyView::Pat(b1, l1) => {
                let TyView::Pat(b2, l2) = vb else { return false };
                push_pair(cx, b1, b2)
                    && push_list(cx, l1, l2, &mut push_pair)
            }
            TyView::Adt(k1, l1) => {
                let TyView::Adt(k2, l2) = vb else { return false };
                if k1 != k2 { return false; }
                push_list(cx, l1, l2, &mut push_pair)
            }
            TyView::Opaque(k1, l1) => {
                let TyView::Opaque(k2, l2) = vb else { return false };
                if k1 != k2 { return false; }
                push_list(cx, l1, l2, &mut push_pair)
            }
            TyView::FnDef(k1, l1) => {
                let TyView::FnDef(k2, l2) = vb else { return false };
                if k1 != k2 { return false; }
                push_list(cx, l1, l2, &mut push_pair)
            }
            TyView::ExTrait(k1, l1) => {
                let TyView::ExTrait(k2, l2) = vb else { return false };
                if k1 != k2 { return false; }
                push_list(cx, l1, l2, &mut push_pair)
            }
            TyView::Tuple(l1) => {
                let TyView::Tuple(l2) = vb else { return false };
                push_list(cx, l1, l2, &mut push_pair)
            }
            TyView::Union(l1) => {
                let TyView::Union(l2) = vb else { return false };
                push_list(cx, l1, l2, &mut push_pair)
            }
            TyView::Dynamic(l1) => {
                let TyView::Dynamic(l2) = vb else { return false };
                push_list(cx, l1, l2, &mut push_pair)
            }
            TyView::Record(s1, l1) => {
                let TyView::Record(s2, l2) = vb else { return false };
                if s1 != s2 { return false; }
                push_list(cx, l1, l2, &mut push_pair)
            }
            TyView::FnPtr(l1, h1) => {
                let TyView::FnPtr(l2, h2) = vb else { return false };
                if h1 != h2 { return false; }
                push_list(cx, l1, l2, &mut push_pair)
            }
            TyView::Alias { trait_: t1, name: n1, args: l1 } => {
                let TyView::Alias { trait_: t2, name: n2, args: l2 } = vb else { return false };
                if t1 != t2 || n1 != n2 { return false; }
                push_list(cx, l1, l2, &mut push_pair)
            }
            TyView::ExProj { trait_: t1, name: n1, args_term: l1 } => {
                let TyView::ExProj { trait_: t2, name: n2, args_term: l2 } = vb else { return false };
                if t1 != t2 || n1 != n2 { return false; }
                push_list(cx, l1, l2, &mut push_pair)
            }
            TyView::Closure(e1, s1) => {
                let TyView::Closure(e2, s2) = vb else { return false };
                if e1 != e2 { return false; }
                push_pair(cx, s1, s2)
            }
            TyView::ClosureOf { owner: o1, ordinal: d1, args: l1, sig: s1, kind: k1, upvars: u1 } => {
                let TyView::ClosureOf {
                    owner: o2,
                    ordinal: d2,
                    args: l2,
                    sig: s2,
                    kind: k2,
                    upvars: u2,
                } = vb else { return false };
                if o1 != o2 || d1 != d2 || k1 != k2 { return false; }
                let upvars_ok = match (u1, u2) {
                    (None, None) => true,
                    (Some(a1), Some(a2)) => push_pair(cx, a1, a2),
                    (None, Some(_)) | (Some(_), None) => false,
                };
                upvars_ok
                    && push_pair(cx, s1, s2)
                    && push_list(cx, l1, l2, &mut push_pair)
            }
            TyView::CoroutineOf { owner: o1, ordinal: d1, args: l1, output: out1, interior: int1 } => {
                let TyView::CoroutineOf {
                    owner: o2,
                    ordinal: d2,
                    args: l2,
                    output: out2,
                    interior: int2,
                } = vb else { return false };
                if o1 != o2 || d1 != d2 { return false; }
                push_pair(cx, out1, out2)
                    && push_pair(cx, int1, int2)
                    && push_list(cx, l1, l2, &mut push_pair)
            }
            TyView::Future(e1, out1, int1) => {
                let TyView::Future(e2, out2, int2) = vb else { return false };
                if e1 != e2 { return false; }
                push_pair(cx, out1, out2)
                    && push_pair(cx, int1, int2)
            }
            TyView::ConstValue { ty: t1, bits: b1 } => {
                let TyView::ConstValue { ty: t2, bits: b2 } = vb else { return false };
                if b1 != b2 { return false; }
                push_pair(cx, t1, t2)
            }
            TyView::Infer(v1) => matches!(vb, TyView::Infer(v2) if v1 == v2),
            TyView::ConstInfer(v1) => matches!(vb, TyView::ConstInfer(v2) if v1 == v2),
            TyView::Error => false,
        };
        if !ok {
            return false;
        }
    }
    true
}

/// Checks whether active capability binding `cap` can satisfy a required `using` type `req_ty`,
/// returning the exact zero-TLS passing mode (`CopyLocal`, `Borrow`, or `Reborrow`).
fn match_capability<C: TypeCtx>(
    cx: &mut C,
    cap: ActiveCap,
    req_ty: Ty,
    alloc: Alloc<'_>,
) -> Option<UsingPassMode> {
    let req_ty = cx.shallow_resolve(req_ty);
    let cap_ty = cx.shallow_resolve(cap.ty);

    // 1. Exact type match.
    if ty_eq(cx, cap_ty, req_ty, alloc) {
        // Reborrow `&mut T` so subsequent calls can still use `cap`.
        return Some(if matches!(cx.view(req_ty), TyView::Ref(Mutbl::Mut, _)) {
            UsingPassMode::Reborrow { mutbl: Mutbl::Mut }
        } else {
            UsingPassMode::CopyLocal
        });
    }

    // 2. Reference coercions / borrows from owned or `&mut` capability bindings.
    let TyView::Ref(mutbl, inner_req) = cx.view(req_ty) else { return None };
    match mutbl {
        Mutbl::Not => {
            // `&mut T` -> `&T` reborrow coercion.
            if let TyView::Ref(Mutbl::Mut, inner_cap) = cx.view(cap_ty) {
                if ty_eq(cx, inner_cap, inner_req, alloc) {
                    return Some(UsingPassMode::Reborrow { mutbl: Mutbl::Not });
                }
            }
            // Owned `T` (e.g. `region tmp = Arena::new();`) -> `&T` borrow.
            if ty_eq(cx, cap_ty, inner_req, alloc) {
                return Some(UsingPassMode::Borrow { mutbl: Mutbl::Not });
            }
            None
        }
        Mutbl::Mut => {
            // Owned `mut T` (e.g. `region mut tmp = Arena::new();`) -> `&mut T` borrow.
            if cap.is_mut && ty_eq(cx, cap_ty, inner_req, alloc) {
                return Some(UsingPassMode::Borrow { mutbl: Mutbl::Mut });
            }
            None
        }
    }
}

/// Target receiver provenance for a call or method call, used for:
/// 1. Receiver-owner disambiguation (`a.push(1)` binds `using alloc` directly from `a`'s owning region).
/// 2. Shorter-lived region escape rejection on mutating calls (`&mut self` cannot allocate into or
///    accept a region shorter-lived than the receiver).
#[derive(Clone, Copy, Debug, Default)]
struct CallTarget {
    receiver_owner: Option<PatId>,
    recv_is_mut: bool,
    recv_scope_rid: Option<LexicalRegionId>,
    recv_scope_depth: Option<usize>,
    recv_is_primitive: bool,
}

/// Only a completed analysis can rule out an escape.
fn checked_escape(result: Result<bool, RegionAnalysisError>) -> Result<bool, Stop> {
    result.map_err(|error| CheckError::Limit(Limit::RegionAnalysis(error)).into())
}

/// Scope depth of a lexical region: `0` for caller/function-root scope (outermost),
/// `1 + pos` for a local `region` at index `pos` in `local_region_stack`.
fn region_depth(
    rid: Option<LexicalRegionId>,
    local_region_stack: &[LexicalRegionId],
) -> usize {
    match rid {
        None => 0,
        // Entering a scope always allocates a fresh, increasing region id.
        Some(r) => local_region_stack.binary_search(&r).map_or(0, |pos| pos + 1),
    }
}

/// Peels one reference layer (`&T` / `&mut T`) for primitive checks on a receiver type.
fn peel_ref_ty<C: TypeCtx>(cx: &mut C, ty: Ty) -> Ty {
    let t = cx.shallow_resolve(ty);
    if let TyView::Ref(_, inner) = cx.view(t) { cx.shallow_resolve(inner) } else { t }
}

/// Extracts `(name, is_mut)` from a simple binding pattern `Pat::Bind`.
fn bind_info(pat: Pat) -> Option<(Name, bool)> {
    let Pat::Bind { ann, name, .. } = pat else { return None };
    Some((name, ann.mutable))
}

impl<'a, W: World, C: TypeCtx> Machine<'_, '_, '_, 'a, W, C> {
    fn missing_using_capability(&mut self, call: ExprId, name: Name, req_ty: Ty) {
        let witness = UsingMissingWitness { name, req_ty: self.ty.shallow_resolve(req_ty) };
        self.diag(
            DiagCode::MissingCapability,
            At::Expr(call),
            About::expected_named(witness.req_ty, witness.name),
        );
    }

    /// Implicit arguments have no Expr::Local or Expr::Ref node. Check the same
    /// boundaries here before a capability can become a runtime capture.
    fn check_capability_mode(
        &mut self,
        call: ExprId,
        cap: ActiveCap,
        pass: UsingPassMode,
        mutable: bool,
    ) -> Result<Option<FnMode>, Stop> {
        let mode = self.expr_mode(call);
        if mode == FnMode::Exec && self.ghost_binding(cap.pat) {
            self.diag(DiagCode::ModeRead, At::Expr(call), About::found_named(cap.ty, cap.name));
            return Ok(None);
        }
        if mode != FnMode::Exec && mutable {
            self.diag(DiagCode::ModeMutation, At::Expr(call), About::found_named(cap.ty, cap.name));
            return Ok(None);
        }
        if let UsingPassMode::Convert { fn_key, .. } = pass {
            self.check_item_call(call, fn_key)?;
        }
        Ok(Some(mode))
    }

    /// Records a call or method call whose callee has trailing `using` parameters for
    /// lexical capability resolution in [`Self::check_using_and_regions`].
    pub(crate) fn record_pending_using_call(&mut self, call: ExprId, callee: ItemKey, using_tys: TyList) {
        self.pending_using_calls.insert(call, (callee, using_tys));
    }

    /// Unified post-inference check for `using` capability threading, `with` lexical scopes,
    /// `region tmp = ...;`, `T in r` provenance, and region escape safety.
    pub(crate) fn check_using_and_regions(&mut self) -> Result<(), Stop> {
        let owner_sig = self.reads.fn_sig(self.body.owner)?;
        let explicit_empty_using = owner_sig.is_some_and(|s| s.explicit_empty_using);
        let owner_has_features = owner_sig.is_some_and(|s| {
            !s.using_params.is_empty()
                || s.explicit_empty_using
                || s.return_region.is_some()
                || !s.param_regions.is_empty()
        });

        // Fast path: 0 work and 0 allocations for ordinary Rust bodies.
        if !owner_has_features
            && self.pending_using_calls.is_empty()
            && self.body.region_stmts.is_empty()
            && self.body.with_stmts.is_empty()
            && self.body.with_blocks.is_empty()
            && self.body.pat_regions.is_empty()
            && self.body.expr_regions.is_empty()
        {
            return Ok(());
        }

        let alloc = self.alloc;
        let mut region_env = RegionEnv::new_in(alloc);
        // Keep the last resolution for each expression, including non-constructors.
        let mut constructors = blaze_hash::HashSet::new_in(alloc);
        for &(at, def) in self.defs.iter() {
            if let At::Expr(e) = at {
                if matches!(def, Def::Ctor { .. }) {
                    constructors.insert(e);
                } else {
                    constructors.remove(&e);
                }
            }
        }
        let mut lattice = RegionLattice::new_in(alloc);
        let current_module = ModuleScopeId::new(1);
        let current_actor = ActorScopeId::new(1);
        let spawned_actor = ActorScopeId::new(2);
        lattice.register_actor(current_actor, Some(current_module));
        lattice.register_actor(spawned_actor, Some(current_module));
        lattice.register_self_owner(0, 0, ParentRegion::Actor(current_actor))
            .map_err(|error| CheckError::Limit(Limit::RegionLattice(error)))?;
        let mut required_return_tier: Option<RegionTier> = None;

        let scalar_rty = region_env.analysis.scalar(0);
        let mut next_region_id: u32 = 1;

        let cap_hint = region_capacity(self.body.with_stmts.len()
            .saturating_add(self.body.with_blocks.len())
            .saturating_add(self.body.region_stmts.len())
            .saturating_add(self.body.params.len()))?;
        let mut ctx_bindings = crate::scratch_vec::<ActiveCap>(alloc);
        let mut ctx_frames = crate::scratch_vec::<usize>(alloc);
        with alloc = alloc { ctx_frames.try_push(0) }.map_err(|r| table_alloc(r.why))?;

        let mut active_regions = LinearGuard::new(
            with alloc = alloc { ActiveRegions::new(cap_hint) }?, |r| r.drop_with(alloc),
        );
        let mut local_region_stack = crate::scratch_vec::<LexicalRegionId>(alloc);
        // Base index in `local_region_stack` for the innermost enclosing function/closure body
        // so `return` inside a closure checks only regions declared inside that closure.
        let mut return_region_base = crate::scratch_vec::<usize>(alloc);
        with alloc = alloc { return_region_base.try_push(0) }.map_err(|r| table_alloc(r.why))?;

        let n_pats = region_capacity(self.body.pats.len())?;
        let n_exprs = region_capacity(self.body.exprs.len())?;
        let mut pat_region_ty = crate::scratch_vec::<RegionTyId>(alloc);
        with alloc = alloc { pat_region_ty.try_resize(n_pats, scalar_rty) }.map_err(table_alloc)?;
        let mut pat_owner_region = crate::scratch_vec::<Option<PatId>>(alloc);
        with alloc = alloc { pat_owner_region.try_resize(n_pats, None) }.map_err(table_alloc)?;
        let mut pat_decl_region = crate::scratch_vec::<Option<LexicalRegionId>>(alloc);
        with alloc = alloc { pat_decl_region.try_resize(n_pats, None) }.map_err(table_alloc)?;
        // Lexical closure/async-block nesting depth where each pattern binding was declared
        // (`0` = function root body, `1+` = inside nested closure/async block).
        let mut pat_closure_depth = crate::scratch_vec::<u16>(alloc);
        with alloc = alloc { pat_closure_depth.try_resize(n_pats, 0) }.map_err(table_alloc)?;
        // Per enclosing closure/async block frame (index `k` = closure depth `k + 1`):
        // outer-declared region types and owner pats captured by that closure/async block.
        let mut closure_captures = crate::guard_nested_vec(
            blaze_own::cap::Vec::<blaze_own::cap::Vec<(RegionTyId, Option<PatId>)>>::new(), alloc,
        );
        // Per enclosing closure/async block frame: Capless reach capabilities (`RcapSet`)
        // witnessing outer `using` / local-region capabilities captured by that closure.
        let mut closure_rcaps = crate::scratch_vec::<RcapSet>(alloc);
        // Per enclosing closure/async block frame: unified `RegionLattice` provenance captured
        // from outer `'module` / `'actor` / `'region` / `'self` bindings.
        let mut closure_tiers = crate::scratch_vec::<TierProvenance>(alloc);

        let mut pat_rcaps = crate::scratch_vec::<RcapSet>(alloc);
        with alloc = alloc { pat_rcaps.try_resize(n_pats, RcapSet::EMPTY) }.map_err(table_alloc)?;
        let mut pat_region_tier = crate::scratch_vec::<TierProvenance>(alloc);
        with alloc = alloc { pat_region_tier.try_resize(n_pats, TierProvenance::Unconstrained) }.map_err(table_alloc)?;

        let mut expr_region_ty = crate::scratch_vec::<RegionTyId>(alloc);
        with alloc = alloc { expr_region_ty.try_resize(n_exprs, scalar_rty) }.map_err(table_alloc)?;
        let mut expr_owner_region = crate::scratch_vec::<Option<PatId>>(alloc);
        with alloc = alloc { expr_owner_region.try_resize(n_exprs, None) }.map_err(table_alloc)?;
        let mut expr_rcaps = crate::scratch_vec::<RcapSet>(alloc);
        with alloc = alloc { expr_rcaps.try_resize(n_exprs, RcapSet::EMPTY) }.map_err(table_alloc)?;
        let mut expr_region_tier = crate::scratch_vec::<TierProvenance>(alloc);
        with alloc = alloc { expr_region_tier.try_resize(n_exprs, TierProvenance::Unconstrained) }.map_err(table_alloc)?;

        // Seed caller regions from all function parameters (both explicit and `using`).
        for &p in self.body.params {
            // Validate even non-bindings before signature ordinals select pattern rows.
            if let Some((name, _)) = bind_info(self.body.pat(p)?) {
                let rid = LexicalRegionId::new(next_region_id);
                next_region_id = next_region_id.saturating_add(1);
                region_env.analysis.push_scope(RegionScope::new(rid, None, None))
                    .map_err(|error| CheckError::Limit(Limit::RegionAnalysis(error)))?;
                with alloc = alloc { active_regions.push(ActiveRegion { name, id: rid, pat: p, is_caller: true }) }?;
            }
        }

        // Seed root capability frame from `owner_sig.using_params` and validate signature regions.
        if let Some(sig) = owner_sig {
            region_capacity(sig.using_params.len())?;
            region_capacity(sig.param_regions.len())?;
            let incoming = if explicit_empty_using { &[] } else { sig.using_params };
            for u in incoming {
                if let Some(&pat) = self.body.params.get(idx(u.param_index)) {
                    let local_ty = self.checked_local_ty(pat)?;
                    let ty = self.ty.shallow_resolve(local_ty);
                    with alloc = alloc { ctx_bindings.try_push(ActiveCap {
                        pat,
                        name: u.name,
                        ty,
                        is_mut: matches!(u.mutbl, Mutbl::Mut),
                        origin: CapOrigin::UsingParam,
                    }) }.map_err(|r| table_alloc(r.why))?;
                }
            }
            if let Some(ret_r) = sig.return_region {
                // Check active caller parameters first (consistent with `param_regions` /
                // `pat_regions_of` so `fn alloc(&self) -> Foo in self` binds to `&self`),
                // then fall back to built-in lattice regions (`'program`/`'module`/`'actor`/`'self`).
                let is_caller_param = active_regions.named(ret_r).is_some();
                if !is_caller_param {
                    if let Some(tier) =
                        resolve_builtin_region_tier(ret_r, current_module, current_actor)
                    {
                        required_return_tier = Some(tier);
                    } else {
                        self.diag(
                            DiagCode::UnknownRegion,
                            At::Expr(self.body.root),
                            About::name(ret_r),
                        );
                    }
                }
            }
            for &(p_idx, r_name) in sig.param_regions {
                if let Some(&pat) = self.body.params.get(idx(p_idx)) {
                    if let Some(r) = active_regions.named(r_name) {
                        let rty = region_env.analysis.region_ref(r.id, scalar_rty, None);
                        *pat_region_ty.get_mut(pat.ix()).ok_or(CheckError::Malformed(Malformed::Pat(pat)))? = rty;
                        *pat_owner_region.get_mut(pat.ix()).ok_or(CheckError::Malformed(Malformed::Pat(pat)))? = Some(r.pat);
                        self.local_region_owners.try_push((pat, r.pat)).map_err(|r| table_alloc(r.why))?;
                    } else if let Some(tier) =
                        resolve_builtin_region_tier(r_name, current_module, current_actor)
                    {
                        *pat_region_tier.get_mut(pat.ix()).ok_or(CheckError::Malformed(Malformed::Pat(pat)))? = TierProvenance::Single(tier);
                    } else {
                        self.diag(DiagCode::UnknownRegion, At::Pat(pat), About::name(r_name));
                    }
                }
            }
        }

        // Explicit iterative work stack over the body.
        let mut work = crate::scratch_vec::<Action>(alloc);
        with alloc = alloc { work.try_push(Action::EnterExpr(self.body.root)) }.map_err(|r| table_alloc(r.why))?;
        // Clauses also resolve implicit arguments in parameter scope. They are
        // separate roots, so the body walk alone cannot see these calls.
        for clauses in [self.body.requires, self.body.recommends, self.body.decreases, self.body.ensures] {
            region_capacity(work.len().saturating_add(clauses.len()))?;
            for &clause in clauses.iter().rev() {
                with alloc = alloc { work.try_push(Action::EnterExpr(clause)) }.map_err(|r| table_alloc(r.why))?;
            }
        }
        let mut steps: usize = 0;

        while let Some(action) = work.pop() {
            steps += 1;
            if steps > MAX_STEPS {
                return Err(CheckError::Limit(Limit::Steps).into());
            }
            match action {
                Action::EnterExpr(e) => {
                    // Every child enters before its parent exits. This bounds all
                    // postorder reads of the expression-sized region columns.
                    let expr = self.body.expr(e)?;
                    match expr {
                        Expr::Block { stmts, tail, .. } | Expr::ConstBlock { stmts, tail, .. } => {
                            let ctx_mark = ctx_bindings.len();
                            with alloc = alloc { ctx_frames.try_push(ctx_mark) }.map_err(|r| table_alloc(r.why))?;
                            let reg_mark = active_regions.stack.len();
                            let local_regions_start = local_region_stack.len();
                            with alloc = alloc { work.try_push(Action::ExitBlock {
                                expr: e,
                                ctx_mark,
                                reg_mark,
                                local_regions_start,
                            }) }.map_err(|r| table_alloc(r.why))?;
                            if let Some(t) = tail {
                                with alloc = alloc { work.try_push(Action::EnterExpr(t)) }.map_err(|r| table_alloc(r.why))?;
                            }
                            let slist = self.body.stmt_list(stmts)?;
                            region_capacity(work.len().saturating_add(slist.len()))?;
                            for &s in slist.iter().rev() {
                                with alloc = alloc { work.try_push(Action::EnterStmt(s)) }.map_err(|r| table_alloc(r.why))?;
                            }
                        }
                        Expr::Closure { params, body, .. } => {
                            let ctx_mark = ctx_bindings.len();
                            with alloc = alloc { ctx_frames.try_push(ctx_mark) }.map_err(|r| table_alloc(r.why))?;
                            let reg_mark = active_regions.stack.len();
                            let local_regions_start = local_region_stack.len();
                            with alloc = alloc { return_region_base.try_push(local_regions_start) }.map_err(|r| table_alloc(r.why))?;
                            crate::push_linear(&mut closure_captures, blaze_own::cap::Vec::new(), alloc)?;
                            with alloc = alloc { closure_rcaps.try_push(RcapSet::EMPTY) }.map_err(|r| table_alloc(r.why))?;
                            with alloc = alloc { closure_tiers.try_push(TierProvenance::Unconstrained) }.map_err(|r| table_alloc(r.why))?;
                            let cur_closure_depth =
                                crate::table_index16(closure_captures.len())?;
                            let cur_local_reg = local_region_stack.last().copied();
                            for &p in self.body.pat_list(params)? {
                                self.record_pat_decl_info(
                                    p,
                                    cur_local_reg,
                                    cur_closure_depth,
                                    &mut pat_decl_region,
                                    &mut pat_closure_depth,
                                )?;
                            }
                            with alloc = alloc { work.try_push(Action::ExitBlock {
                                expr: e,
                                ctx_mark,
                                reg_mark,
                                local_regions_start,
                            }) }.map_err(|r| table_alloc(r.why))?;
                            with alloc = alloc { work.try_push(Action::EnterExpr(body)) }.map_err(|r| table_alloc(r.why))?;
                        }
                        Expr::AsyncBlock { body, .. } => {
                            let ctx_mark = ctx_bindings.len();
                            with alloc = alloc { ctx_frames.try_push(ctx_mark) }.map_err(|r| table_alloc(r.why))?;
                            let reg_mark = active_regions.stack.len();
                            let local_regions_start = local_region_stack.len();
                            with alloc = alloc { return_region_base.try_push(local_regions_start) }.map_err(|r| table_alloc(r.why))?;
                            crate::push_linear(&mut closure_captures, blaze_own::cap::Vec::new(), alloc)?;
                            with alloc = alloc { closure_rcaps.try_push(RcapSet::EMPTY) }.map_err(|r| table_alloc(r.why))?;
                            with alloc = alloc { closure_tiers.try_push(TierProvenance::Unconstrained) }.map_err(|r| table_alloc(r.why))?;
                            with alloc = alloc { work.try_push(Action::ExitBlock {
                                expr: e,
                                ctx_mark,
                                reg_mark,
                                local_regions_start,
                            }) }.map_err(|r| table_alloc(r.why))?;
                            with alloc = alloc { work.try_push(Action::EnterExpr(body)) }.map_err(|r| table_alloc(r.why))?;
                        }
                        Expr::Missing | Expr::Lit(..) | Expr::Local(..) | Expr::Path(..) | Expr::Paren(..)
                        | Expr::If { .. } | Expr::Let { .. } | Expr::Match { .. } | Expr::Loop { .. }
                        | Expr::Break { .. } | Expr::Continue { .. } | Expr::Return { .. } | Expr::Become { .. }
                        | Expr::Call { .. } | Expr::MethodCall { .. } | Expr::Field { .. } | Expr::TupleField { .. }
                        | Expr::Unary { .. } | Expr::Binary { .. } | Expr::Assign { .. } | Expr::AssignOp { .. }
                        | Expr::Ref { .. } | Expr::Cast { .. } | Expr::Tuple { .. } | Expr::Array { .. }
                        | Expr::Repeat { .. } | Expr::Struct { .. } | Expr::Record { .. } | Expr::Index { .. }
                        | Expr::FormatArgs { .. } | Expr::Await(..) | Expr::Do(..) | Expr::Defer(..) | Expr::Underscore
                        | Expr::OffsetOf { .. } | Expr::RawRef { .. } | Expr::OutRef { .. } | Expr::Asm { .. } => {
                            with alloc = alloc { work.try_push(Action::ExitExpr(e)) }.map_err(|r| table_alloc(r.why))?;
                            self.push_expr_children(e, expr, &mut work)?;
                        }
                    }
                }
                Action::EnterStmt(s) => {
                    match self.body.stmt(s)? {
                        Stmt::Let { init, else_, .. } => {
                            with alloc = alloc { work.try_push(Action::ExitStmt(s)) }.map_err(|r| table_alloc(r.why))?;
                            if let Some(el) = else_ {
                                with alloc = alloc { work.try_push(Action::EnterExpr(el)) }.map_err(|r| table_alloc(r.why))?;
                            }
                            if let Some(ini) = init {
                                with alloc = alloc { work.try_push(Action::EnterExpr(ini)) }.map_err(|r| table_alloc(r.why))?;
                            }
                        }
                        Stmt::Expr { expr, .. } => {
                            with alloc = alloc { work.try_push(Action::EnterExpr(expr)) }.map_err(|r| table_alloc(r.why))?;
                        }
                        Stmt::Item => {}
                    }
                }
                Action::ExitStmt(s) => {
                    let Stmt::Let { pat, init, .. } = self.body.stmt(s)? else { continue };
                    let cur_local_reg = local_region_stack.last().copied();
                    let cur_closure_depth =
                        crate::table_index16(closure_captures.len())?;
                    self.record_pat_decl_info(
                        pat,
                        cur_local_reg,
                        cur_closure_depth,
                        &mut pat_decl_region,
                        &mut pat_closure_depth,
                    )?;

                    let (init_rty, init_owner, init_rcaps, init_tier) = match init {
                        Some(ini) => (
                            *region_expr(&expr_region_ty, ini)?,
                            *region_expr(&expr_owner_region, ini)?,
                            *region_expr(&expr_rcaps, ini)?,
                            *region_expr(&expr_region_tier, ini)?,
                        ),
                        None => (scalar_rty, None, RcapSet::EMPTY, TierProvenance::Unconstrained),
                    };

                    let is_region = self.body.is_region_stmt(s);
                    let is_with = self.body.is_with_stmt(s);

                    if is_region {
                        if let Some((name, is_mut)) = bind_info(self.body.pat(pat)?) {
                            let rid = LexicalRegionId::new(next_region_id);
                            next_region_id = next_region_id.saturating_add(1);
                            let lattice_parent = local_region_stack
                                .last()
                                .copied()
                                .map_or(ParentRegion::Actor(current_actor), ParentRegion::Lexical);
                            lattice.register_lexical(rid, lattice_parent)
                                .map_err(|error| CheckError::Limit(Limit::RegionLattice(error)))?;
                            region_env.push_region(rid, None)
                                .map_err(|error| CheckError::Limit(Limit::RegionEscape(error)))?;
                            with alloc = alloc { local_region_stack.try_push(rid) }.map_err(|r| table_alloc(r.why))?;
                            with alloc = alloc { active_regions.push(ActiveRegion {
                                name,
                                id: rid,
                                pat,
                                is_caller: false,
                            }) }?;
                            let local_ty = self.checked_local_ty(pat)?;
                            let ty = self.ty.shallow_resolve(local_ty);
                            with alloc = alloc { ctx_bindings.try_push(ActiveCap {
                                pat,
                                name,
                                ty,
                                is_mut,
                                origin: CapOrigin::Region,
                            }) }.map_err(|r| table_alloc(r.why))?;
                        }
                    } else if is_with {
                        if let Some((name, is_mut)) = bind_info(self.body.pat(pat)?) {
                            let local_ty = self.checked_local_ty(pat)?;
                            let ty = self.ty.shallow_resolve(local_ty);
                            // Rule 1: intrinsic soundness traits (`Copy`, `Drop`, `DropWith`,
                            // `Send`, `Sync`, `Sized`, `Unpin`, `Freeze`) and `#[blaze::coherent]`
                            // traits stay globally coherent and can NEVER be scoped via `with`.
                            if is_intrinsic_cap_name(name)
                                || self.dyn_has_intrinsic_or_coherent_trait(ty)?
                            {
                                self.diag(
                                    DiagCode::IntrinsicTraitNotScopable,
                                    At::Pat(pat),
                                    About::found_named(ty, name),
                                );
                            } else {
                                with alloc = alloc { ctx_bindings.try_push(ActiveCap {
                                    pat,
                                    name,
                                    ty,
                                    is_mut,
                                    origin: CapOrigin::With,
                                }) }.map_err(|r| table_alloc(r.why))?;
                                // Preserve the underlying local region when `with alloc = &tmp` binds
                                // a local `region tmp`, so outlives/escape checks see `tmp`'s true
                                // lifetime depth instead of treating it as a caller-lived region.
                                let local_backing = init
                                    .map(|ini| self.peel_local_expr(ini))
                                    .transpose()?
                                    .flatten()
                                    .and_then(|p| active_regions.local(p))
                                    .or_else(|| init_owner.and_then(|p| active_regions.local(p)));
                                if let Some(backed) = local_backing {
                                    with alloc = alloc { active_regions.push(ActiveRegion {
                                        name,
                                        id: backed.id,
                                        pat,
                                        is_caller: false,
                                    }) }?;
                                } else {
                                    // Allow `T in name` to refer to a caller-lived `with name = expr` capability.
                                    let rid = LexicalRegionId::new(next_region_id);
                                    next_region_id = next_region_id.saturating_add(1);
                                    region_env.analysis.push_scope(RegionScope::new(rid, None, None))
                                        .map_err(|error| CheckError::Limit(Limit::RegionAnalysis(error)))?;
                                    with alloc = alloc { active_regions.push(ActiveRegion {
                                        name,
                                        id: rid,
                                        pat,
                                        is_caller: true,
                                    }) }?;
                                }
                            }
                        }
                    }

                    // Explicit `T in r` annotations on this `let` statement (lexical or unified
                    // `'program` / `'module` / `'actor` / `'self` lattice tiers).
                    let explicit_regs = self.body.pat_regions_of(pat);
                    if !explicit_regs.is_empty() {
                        let mut combined_rty = init_rty;
                        let mut first_owner: Option<PatId> = None;
                        let mut combined_tier = init_tier;
                        for &(_, r_name) in explicit_regs {
                            if let Some(r) = active_regions.named(r_name) {
                                combined_rty =
                                    region_env.analysis.region_ref(r.id, combined_rty, None);
                                if first_owner.is_none() {
                                    first_owner = Some(r.pat);
                                }
                                if !r.is_caller {
                                    combined_tier = combined_tier.tighten(
                                        &lattice,
                                        lattice.resolve_parent(ParentRegion::Lexical(r.id)),
                                    );
                                }
                            } else if let Some(tier) =
                                resolve_builtin_region_tier(r_name, current_module, current_actor)
                            {
                                combined_tier = combined_tier.tighten(&lattice, tier);
                            } else {
                                self.diag(
                                    DiagCode::UnknownRegion,
                                    At::Pat(pat),
                                    About::name(r_name),
                                );
                            }
                        }
                        self.propagate_pat_region(
                            pat,
                            combined_rty,
                            first_owner,
                            init_rcaps,
                            combined_tier,
                            scalar_rty,
                            &mut pat_region_ty,
                            &mut pat_owner_region,
                            &mut pat_rcaps,
                            &mut pat_region_tier,
                        )?;
                    } else {
                        self.propagate_pat_region(
                            pat,
                            init_rty,
                            init_owner,
                            init_rcaps,
                            init_tier,
                            scalar_rty,
                            &mut pat_region_ty,
                            &mut pat_owner_region,
                            &mut pat_rcaps,
                            &mut pat_region_tier,
                        )?;
                    }
                }
                Action::BindPat { pat, from_expr } => {
                    let cur_local_reg = local_region_stack.last().copied();
                    let cur_closure_depth =
                        crate::table_index16(closure_captures.len())?;
                    self.record_pat_decl_info(
                        pat,
                        cur_local_reg,
                        cur_closure_depth,
                        &mut pat_decl_region,
                        &mut pat_closure_depth,
                    )?;
                    let src_rty = *region_expr(&expr_region_ty, from_expr)?;
                    let src_owner = *region_expr(&expr_owner_region, from_expr)?;
                    let src_rcaps = *region_expr(&expr_rcaps, from_expr)?;
                    let src_tier = *region_expr(&expr_region_tier, from_expr)?;
                    self.propagate_pat_region(
                        pat,
                        src_rty,
                        src_owner,
                        src_rcaps,
                        src_tier,
                        scalar_rty,
                        &mut pat_region_ty,
                        &mut pat_owner_region,
                        &mut pat_rcaps,
                        &mut pat_region_tier,
                    )?;
                }
                Action::ExitBlock { expr, ctx_mark, reg_mark, local_regions_start } => {
                    let (mut tail_rty, mut tail_owner, tail_rcaps, mut tail_tier, tail_expr, is_closure_like) =
                        match self.body.expr(expr)? {
                            Expr::Block { tail: Some(t), .. }
                            | Expr::ConstBlock { tail: Some(t), .. }
                                if self.body.fn_mode != FnMode::Exec || !self.body.verification_block(expr) => (
                                *region_expr(&expr_region_ty, t)?,
                                *region_expr(&expr_owner_region, t)?,
                                *region_expr(&expr_rcaps, t)?,
                                *region_expr(&expr_region_tier, t)?,
                                Some(t),
                                false,
                            ),
                            Expr::Closure { body: t, .. } | Expr::AsyncBlock { body: t, .. } => (
                                *region_expr(&expr_region_ty, t)?,
                                *region_expr(&expr_owner_region, t)?,
                                *region_expr(&expr_rcaps, t)?,
                                *region_expr(&expr_region_tier, t)?,
                                Some(t),
                                true,
                            ),
                            Expr::Missing | Expr::Lit(..) | Expr::Local(..) | Expr::Path(..) | Expr::Paren(..)
                            | Expr::Block { .. } | Expr::If { .. } | Expr::Let { .. } | Expr::Match { .. }
                            | Expr::Loop { .. } | Expr::Break { .. } | Expr::Continue { .. } | Expr::Return { .. }
                            | Expr::Become { .. } | Expr::Call { .. } | Expr::MethodCall { .. } | Expr::Field { .. }
                            | Expr::TupleField { .. } | Expr::Unary { .. } | Expr::Binary { .. } | Expr::Assign { .. }
                            | Expr::AssignOp { .. } | Expr::Ref { .. } | Expr::Cast { .. } | Expr::Tuple { .. }
                            | Expr::Array { .. } | Expr::Repeat { .. } | Expr::Struct { .. } | Expr::Record { .. }
                            | Expr::Index { .. } | Expr::FormatArgs { .. } | Expr::Await(..) | Expr::Do(..) | Expr::Defer(..)
                            | Expr::Underscore | Expr::OffsetOf { .. } | Expr::RawRef { .. } | Expr::OutRef { .. }
                            | Expr::ConstBlock { .. } | Expr::Asm { .. } => (
                                scalar_rty,
                                None,
                                RcapSet::EMPTY,
                                TierProvenance::Unconstrained,
                                None,
                                false,
                            ),
                        };

                    // OxCaml modal mode crossing at lexical region exit:
                    // POD scalars/tuples/structs (`ModalKind::POD_SCALAR`) automatically cross
                    // `Local -> Global` out of `region tmp`, while opaque handles (`Fd(u32)`,
                    // `SlotId`), `#[blaze::linear]` resources, and region-borrowed values
                    // (`T in tmp`) are rejected with `DiagCode::RegionEscape`.
                    if let Some(t) = tail_expr {
                        let mut emitted_local_escape = false;
                        let locals = local_region_stack.get(local_regions_start..)
                            .ok_or(CheckError::Limit(Limit::Frames))?;
                        for &rid in locals {
                            if checked_escape(region_env.analysis.escapes_scope(tail_rty, rid))? {
                                let verdict = self.region_escape_verdict(self.checked_expr_ty(t)?)?;
                                if verdict.is_rejected() {
                                    self.diag(
                                        DiagCode::RegionEscape,
                                        At::Expr(t),
                                        About::found(self.checked_expr_ty(t)?),
                                    );
                                    emitted_local_escape = true;
                                } else {
                                    tail_rty = scalar_rty;
                                    tail_owner = None;
                                    tail_tier = TierProvenance::Unconstrained;
                                }
                                break;
                            }
                        }
                        // Unified RegionLattice check at function body root return (`'program` >
                        // `'module` > `'actor` > `'region` > `'self` > `'a`).
                        if !emitted_local_escape && expr == self.body.root {
                            let target_tier = match required_return_tier {
                                Some(req) => Some(req),
                                None if tail_tier.has_self_owner() => {
                                    Some(RegionTier::Actor(current_actor))
                                }
                                None => None,
                            };
                            self.check_tier_escape(
                                &lattice, tail_tier, target_tier, t, t,
                            )?;
                        }
                    }

                    // Pop local regions declared in this block in LIFO order.
                    while local_region_stack.len() > local_regions_start {
                        if let Some(rid) = local_region_stack.pop() {
                            region_env.pop_region(rid).map_err(|error| CheckError::Limit(Limit::RegionEscape(error)))?;
                        }
                    }
                    active_regions.truncate(reg_mark)?;
                    ctx_bindings.truncate(ctx_mark);
                    ctx_frames.pop().ok_or(CheckError::Limit(Limit::Frames))?;
                    if is_closure_like {
                        return_region_base.pop().ok_or(CheckError::Limit(Limit::Frames))?;
                        let popped_rcaps = closure_rcaps.pop().ok_or(CheckError::Limit(Limit::Frames))?;
                        let popped_tier =
                            closure_tiers.pop().ok_or(CheckError::Limit(Limit::Frames))?;
                        *expr_rcaps.get_mut(expr.ix()).ok_or(CheckError::Malformed(Malformed::Expr(expr)))? = popped_rcaps;
                        *expr_region_tier.get_mut(expr.ix()).ok_or(CheckError::Malformed(Malformed::Expr(expr)))? = popped_tier;
                        // A closure/async block's environment carries the region provenance of
                        // every outer binding (and outer local `region`) it captures, so returning
                        // or storing the closure past a captured region's scope is rejected as
                        // `RegionEscape`.
                        let caps = crate::zir::Guarded::new(
                            closure_captures.pop().ok_or(CheckError::Limit(Limit::Frames))?, alloc,
                        );
                        if !caps.is_empty() {
                            let mut kids = crate::scratch_vec::<RegionTyId>(alloc);
                            with alloc = alloc { kids.try_reserve_exact(caps.len()) }.map_err(table_alloc)?;
                            let mut first_owner: Option<PatId> = None;
                            for &(crty, cown) in caps.iter() {
                                with alloc = alloc { kids.try_push(crty) }.map_err(|r| table_alloc(r.why))?;
                                if first_owner.is_none() {
                                    first_owner = cown;
                                }
                            }
                            *expr_region_ty.get_mut(expr.ix()).ok_or(CheckError::Malformed(Malformed::Expr(expr)))? =
                                region_env.analysis.struct_ty(None, kids.as_slice());
                            *expr_owner_region.get_mut(expr.ix()).ok_or(CheckError::Malformed(Malformed::Expr(expr)))? = first_owner;
                        } else {
                            *expr_region_ty.get_mut(expr.ix()).ok_or(CheckError::Malformed(Malformed::Expr(expr)))? = scalar_rty;
                            *expr_owner_region.get_mut(expr.ix()).ok_or(CheckError::Malformed(Malformed::Expr(expr)))? = None;
                        }
                    } else {
                        *expr_region_ty.get_mut(expr.ix()).ok_or(CheckError::Malformed(Malformed::Expr(expr)))? = tail_rty;
                        *expr_owner_region.get_mut(expr.ix()).ok_or(CheckError::Malformed(Malformed::Expr(expr)))? = tail_owner;
                        *expr_rcaps.get_mut(expr.ix()).ok_or(CheckError::Malformed(Malformed::Expr(expr)))? = tail_rcaps;
                        *expr_region_tier.get_mut(expr.ix()).ok_or(CheckError::Malformed(Malformed::Expr(expr)))? = tail_tier;
                    }
                }
                Action::ExitExpr(e) => {
                    let expr = self.body.expr(e)?;
                    let (mut rty, mut owner, expr_rcap, mut expr_tier) = match expr {
                        Expr::Local(p) => {
                            // Local references are not pattern children of the expression.
                            self.body.pat(p)?;
                            let loc_rty = *pat_region_ty.get(p.ix()).ok_or(CheckError::Malformed(Malformed::Pat(p)))?;
                            let loc_owner = *pat_owner_region.get(p.ix()).ok_or(CheckError::Malformed(Malformed::Pat(p)))?;
                            let loc_rcap = *pat_rcaps.get(p.ix()).ok_or(CheckError::Malformed(Malformed::Pat(p)))?;
                            let loc_tier = *pat_region_tier.get(p.ix()).ok_or(CheckError::Malformed(Malformed::Pat(p)))?;
                            // If `p` is itself an active local `region` binding, capturing `p`
                            // inside a closure ties the closure to `p`'s region lifetime.
                            let cap_rty_owner = if loc_rty != scalar_rty {
                                Some((loc_rty, loc_owner))
                            } else if let Some(ar) = active_regions.local(p) {
                                Some((
                                    region_env.analysis.region_ref(ar.id, scalar_rty, None),
                                    Some(ar.pat),
                                ))
                            } else {
                                None
                            };
                            if self.expr_mode(e) == FnMode::Exec && !closure_captures.is_empty() {
                                let p_depth = usize::from(*pat_closure_depth.get(p.ix())
                                    .ok_or(CheckError::Malformed(Malformed::Pat(p)))?);
                                steps = region_capacity(steps.saturating_add(closure_captures.len().saturating_sub(p_depth)))?;
                                if let Some((crty, cown)) = cap_rty_owner {
                                    for frame in closure_captures.iter_mut().skip(p_depth) {
                                        with alloc = alloc { frame.try_push((crty, cown)) }.map_err(|r| table_alloc(r.why))?;
                                    }
                                    for rc_frame in closure_rcaps.iter_mut().skip(p_depth) {
                                        rc_frame.insert(ReachCap::direct(CapClassId::LocalRegion))
                                            .map_err(|error| CheckError::Limit(Limit::Capability(error)))?;
                                    }
                                }
                                if !loc_rcap.is_empty() {
                                    for rc_frame in closure_rcaps.iter_mut().skip(p_depth) {
                                        *rc_frame = rc_frame.union(&loc_rcap)
                                            .map_err(|error| CheckError::Limit(Limit::Capability(error)))?;
                                    }
                                }
                                if loc_tier != TierProvenance::Unconstrained {
                                    for tier_frame in closure_tiers.iter_mut().skip(p_depth) {
                                        *tier_frame = tier_frame.merge(&lattice, loc_tier);
                                    }
                                }
                            }
                            (loc_rty, loc_owner, loc_rcap, loc_tier)
                        }
                        Expr::Paren(inner) => (
                            *region_expr(&expr_region_ty, inner)?,
                            *region_expr(&expr_owner_region, inner)?,
                            *region_expr(&expr_rcaps, inner)?,
                            *region_expr(&expr_region_tier, inner)?,
                        ),
                        Expr::Ref { operand: inner, .. } | Expr::RawRef { operand: inner, .. }
                        | Expr::OutRef { operand: inner } => {
                            let irty = *region_expr(&expr_region_ty, inner)?;
                            let iown = *region_expr(&expr_owner_region, inner)?;
                            let irc = *region_expr(&expr_rcaps, inner)?;
                            let itier = *region_expr(&expr_region_tier, inner)?;
                            let backing = if irty == scalar_rty {
                                self.peel_local_expr(inner)?.and_then(|p| active_regions.local(p))
                            } else {
                                None
                            };
                            if let Some(ar) = backing {
                                (
                                    region_env.analysis.region_ref(ar.id, scalar_rty, None),
                                    Some(ar.pat),
                                    RcapSet::single(ReachCap::direct(CapClassId::LocalRegion)),
                                    TierProvenance::Single(
                                        lattice.resolve_parent(ParentRegion::Lexical(ar.id)),
                                    ),
                                )
                            } else {
                                (irty, iown, irc, itier)
                            }
                        }
                        Expr::Cast { operand: inner, .. }
                        | Expr::Unary { operand: inner, .. }
                        | Expr::Field { base: inner, .. }
                        | Expr::TupleField { base: inner, .. }
                        | Expr::Index { base: inner, .. } => {
                            // OxCaml mode crossing: projecting a POD scalar/tuple/struct out of a
                            // region-owned aggregate crosses `Local -> Global` cleanly, whereas
                            // opaque handles (`Fd(u32)`), linear resources, and references preserve
                            // the base's region ownership.
                            if self.can_mode_cross_locality(self.checked_expr_ty(e)?)? {
                                (scalar_rty, None, RcapSet::EMPTY, TierProvenance::Unconstrained)
                            } else {
                                (
                                    *region_expr(&expr_region_ty, inner)?,
                                    *region_expr(&expr_owner_region, inner)?,
                                    *region_expr(&expr_rcaps, inner)?,
                                    *region_expr(&expr_region_tier, inner)?,
                                )
                            }
                        }
                        Expr::Tuple { elems } | Expr::Array { elems } => {
                            let list = self.body.expr_list(elems)?;
                            let mut kids = crate::scratch_vec::<RegionTyId>(alloc);
                            with alloc = alloc { kids.try_reserve_exact(list.len()) }.map_err(table_alloc)?;
                            let mut first_owner = None;
                            let mut combined_rcaps = RcapSet::EMPTY;
                            let mut combined_tier = TierProvenance::Unconstrained;
                            for &k in list {
                                with alloc = alloc { kids.try_push(*region_expr(&expr_region_ty, k)?) }.map_err(|r| table_alloc(r.why))?;
                                if first_owner.is_none() {
                                    first_owner = *region_expr(&expr_owner_region, k)?;
                                }
                                combined_rcaps = combined_rcaps.union(region_expr(&expr_rcaps, k)?)
                                    .map_err(|error| CheckError::Limit(Limit::Capability(error)))?;
                                combined_tier = combined_tier.merge(&lattice, *region_expr(&expr_region_tier, k)?);
                            }
                            let lifted =
                                check_container_rcaps(&combined_rcaps, e.0, &CapClassifier::ALL)
                                    .map_err(|error| CheckError::Limit(Limit::Capability(error)))?;
                            (
                                region_env.analysis.tuple(kids.as_slice()),
                                first_owner,
                                lifted,
                                combined_tier,
                            )
                        }
                        Expr::Repeat { elem, .. } => {
                            let lifted = check_container_rcaps(
                                region_expr(&expr_rcaps, elem)?,
                                e.0,
                                &CapClassifier::ALL,
                            )
                            .map_err(|error| CheckError::Limit(Limit::Capability(error)))?;
                            (
                                region_env.analysis.array(*region_expr(&expr_region_ty, elem)?, 1),
                                *region_expr(&expr_owner_region, elem)?,
                                lifted,
                                *region_expr(&expr_region_tier, elem)?,
                            )
                        }
                        Expr::Struct { fields, base, .. } | Expr::Record { fields, base } => {
                            let finits = self.body.field_init_list(fields)?;
                            let mut kids = crate::scratch_vec::<RegionTyId>(alloc);
                            with alloc = alloc { kids.try_reserve_exact(finits.len() + 1) }.map_err(table_alloc)?;
                            let mut first_owner = None;
                            let mut combined_rcaps = RcapSet::EMPTY;
                            let mut combined_tier = TierProvenance::Unconstrained;
                            for fi in finits {
                                with alloc = alloc { kids.try_push(*region_expr(&expr_region_ty, fi.expr)?) }.map_err(|r| table_alloc(r.why))?;
                                if first_owner.is_none() {
                                    first_owner = *region_expr(&expr_owner_region, fi.expr)?;
                                }
                                combined_rcaps = combined_rcaps.union(region_expr(&expr_rcaps, fi.expr)?)
                                    .map_err(|error| CheckError::Limit(Limit::Capability(error)))?;
                                combined_tier =
                                    combined_tier.merge(&lattice, *region_expr(&expr_region_tier, fi.expr)?);
                            }
                            if let StructBase::Expr(b) = base {
                                with alloc = alloc { kids.try_push(*region_expr(&expr_region_ty, b)?) }.map_err(|r| table_alloc(r.why))?;
                                if first_owner.is_none() {
                                    first_owner = *region_expr(&expr_owner_region, b)?;
                                }
                                combined_rcaps = combined_rcaps.union(region_expr(&expr_rcaps, b)?)
                                    .map_err(|error| CheckError::Limit(Limit::Capability(error)))?;
                                combined_tier =
                                    combined_tier.merge(&lattice, *region_expr(&expr_region_tier, b)?);
                            }
                            let lifted =
                                check_container_rcaps(&combined_rcaps, e.0, &CapClassifier::ALL)
                                    .map_err(|error| CheckError::Limit(Limit::Capability(error)))?;
                            (
                                region_env.analysis.struct_ty(None, kids.as_slice()),
                                first_owner,
                                lifted,
                                combined_tier,
                            )
                        }
                        Expr::If { then, else_, .. } => {
                            let t_rty = *region_expr(&expr_region_ty, then)?;
                            let t_own = *region_expr(&expr_owner_region, then)?;
                            let t_rc = *region_expr(&expr_rcaps, then)?;
                            let t_tier = *region_expr(&expr_region_tier, then)?;
                            if let Some(el) = else_ {
                                let e_rty = *region_expr(&expr_region_ty, el)?;
                                let combined = region_env.analysis.enum_ty(None, &[t_rty, e_rty]);
                                let merged_rc = t_rc.union(region_expr(&expr_rcaps, el)?)
                                    .map_err(|error| CheckError::Limit(Limit::Capability(error)))?;
                                let merged_tier = t_tier.merge(&lattice, *region_expr(&expr_region_tier, el)?);
                                (combined, t_own.or(*region_expr(&expr_owner_region, el)?), merged_rc, merged_tier)
                            } else {
                                (t_rty, t_own, t_rc, t_tier)
                            }
                        }
                        Expr::Match { arms, .. } => {
                            let arm_list = self.body.arm_list(arms)?;
                            let mut kids = crate::scratch_vec::<RegionTyId>(alloc);
                            with alloc = alloc { kids.try_reserve_exact(arm_list.len()) }.map_err(table_alloc)?;
                            let mut first_owner = None;
                            let mut combined_rcaps = RcapSet::EMPTY;
                            let mut combined_tier = TierProvenance::Unconstrained;
                            for arm in arm_list {
                                with alloc = alloc { kids.try_push(*region_expr(&expr_region_ty, arm.body)?) }.map_err(|r| table_alloc(r.why))?;
                                if first_owner.is_none() {
                                    first_owner = *region_expr(&expr_owner_region, arm.body)?;
                                }
                                combined_rcaps = combined_rcaps.union(region_expr(&expr_rcaps, arm.body)?)
                                    .map_err(|error| CheckError::Limit(Limit::Capability(error)))?;
                                combined_tier =
                                    combined_tier.merge(&lattice, *region_expr(&expr_region_tier, arm.body)?);
                            }
                            (
                                region_env.analysis.enum_ty(None, kids.as_slice()),
                                first_owner,
                                combined_rcaps,
                                combined_tier,
                            )
                        }
                        Expr::Call { callee, args } => {
                            let arg_list = self.body.expr_list(args)?;
                            // Free-call receiver semantics follow formal slot zero.
                            let receiver_source = self.param_to_source(e, 0);
                            let target = self.call_target_from_call(
                                arg_list.get(receiver_source).copied(),
                                &expr_owner_region,
                                &pat_decl_region,
                                &active_regions,
                                &local_region_stack,
                            )?;
                            self.resolve_call_capabilities(
                                e,
                                &mut steps,
                                target,
                                explicit_empty_using,
                                &ctx_frames,
                                &ctx_bindings,
                                &active_regions,
                                &local_region_stack,
                                &pat_closure_depth,
                                &mut closure_captures,
                                &mut closure_rcaps,
                                &mut region_env,
                                scalar_rty,
                                alloc,
                            )?;
                            if target.recv_is_mut && arg_list.len() > 1 {
                                self.check_mut_call_arg_regions(
                                    arg_list.iter().enumerate().filter_map(|(i, &arg)| {
                                        (i != receiver_source).then_some(arg)
                                    }),
                                    target,
                                    &expr_region_ty,
                                    &active_regions,
                                    &local_region_stack,
                                    &region_env,
                                )?;
                            }
                            if constructors.contains(&self.unparen(callee)?) {
                                let mut kids = crate::scratch_vec::<RegionTyId>(alloc);
                                with alloc = alloc { kids.try_reserve_exact(arg_list.len()) }.map_err(table_alloc)?;
                                let mut first_owner = None;
                                let mut combined_rcaps = RcapSet::EMPTY;
                                let mut combined_tier = TierProvenance::Unconstrained;
                                for &a in arg_list {
                                    with alloc = alloc { kids.try_push(*region_expr(&expr_region_ty, a)?) }.map_err(|r| table_alloc(r.why))?;
                                    if first_owner.is_none() {
                                        first_owner = *region_expr(&expr_owner_region, a)?;
                                    }
                                    combined_rcaps = combined_rcaps.union(region_expr(&expr_rcaps, a)?)
                                        .map_err(|error| CheckError::Limit(Limit::Capability(error)))?;
                                    combined_tier =
                                        combined_tier.merge(&lattice, *region_expr(&expr_region_tier, a)?);
                                }
                                let lifted =
                                    check_container_rcaps(&combined_rcaps, e.0, &CapClassifier::ALL)
                                        .map_err(|error| CheckError::Limit(Limit::Capability(error)))?;
                                (
                                    region_env.analysis.struct_ty(None, kids.as_slice()),
                                    first_owner,
                                    lifted,
                                    combined_tier,
                                )
                            } else {
                                let (ret_rty, ret_own) = self.propagate_call_return_region(
                                    e,
                                    None,
                                    arg_list,
                                    &expr_region_ty,
                                    &expr_owner_region,
                                    &active_regions,
                                    &mut region_env,
                                    scalar_rty,
                                )?;
                                let ret_tier = if ret_own.is_none() {
                                    self.callee_builtin_return_tier(
                                        e,
                                        current_module,
                                        current_actor,
                                    )?
                                    .map_or(TierProvenance::Unconstrained, TierProvenance::Single)
                                } else {
                                    TierProvenance::Unconstrained
                                };
                                (ret_rty, ret_own, RcapSet::EMPTY, ret_tier)
                            }
                        }
                        Expr::MethodCall { receiver, name, args, .. } => {
                            let target = self.call_target_from_receiver(
                                receiver,
                                &expr_owner_region,
                                &pat_decl_region,
                                &active_regions,
                                &local_region_stack,
                            )?;
                            self.resolve_call_capabilities(
                                e,
                                &mut steps,
                                target,
                                explicit_empty_using,
                                &ctx_frames,
                                &ctx_bindings,
                                &active_regions,
                                &local_region_stack,
                                &pat_closure_depth,
                                &mut closure_captures,
                                &mut closure_rcaps,
                                &mut region_env,
                                scalar_rty,
                                alloc,
                            )?;
                            let arg_list = self.body.expr_list(args)?;
                            if target.recv_is_mut {
                                self.check_mut_call_arg_regions(
                                    arg_list.iter().copied(),
                                    target,
                                    &expr_region_ty,
                                    &active_regions,
                                    &local_region_stack,
                                    &region_env,
                                )?;
                            }
                            // Capless `RcapSet` + `CapClassifier::ACTOR_SPAWN_SAFE` + OxCaml
                            // `can_cross_actor_spawn` + unified `RegionLattice` enforcement at
                            // `actors.spawn(...)` boundaries.
                            if name == Name::of("spawn") {
                                for &arg_e in arg_list {
                                    let rcap_bad =
                                        check_actor_spawn_rcaps(region_expr(&expr_rcaps, arg_e)?).is_err();
                                    let arg_rty = *region_expr(&expr_region_ty, arg_e)?;
                                    // Every active lexical region descends from the first. A single
                                    // transitive escape walk at that boundary covers all of them.
                                    let local_escape = match local_region_stack.first() {
                                        Some(&rid) => checked_escape(
                                            region_env.analysis.escapes_scope(arg_rty, rid),
                                        )?,
                                        None => false,
                                    };
                                    let modal_bad = local_escape && {
                                        let kind =
                                            self.classify_modal_kind(self.checked_expr_ty(arg_e)?)?;
                                        can_cross_actor_spawn(Mode::LOCAL_NONPORTABLE, kind)
                                            .is_rejected()
                                    };
                                    if rcap_bad || modal_bad {
                                        self.diag(
                                            DiagCode::RegionEscape,
                                            At::Expr(arg_e),
                                            About::found(self.checked_expr_ty(arg_e)?),
                                        );
                                    } else if *region_expr(&expr_region_tier, arg_e)?
                                        != TierProvenance::Unconstrained
                                        && !self.can_mode_cross_locality(self.checked_expr_ty(arg_e)?)?
                                    {
                                        if let Err(escape) = region_expr(&expr_region_tier, arg_e)?
                                            .check_outlives(&lattice, RegionTier::Actor(spawned_actor))
                                        {
                                            self.diag(
                                                DiagCode::RegionEscape,
                                                At::Expr(arg_e),
                                                About::Rule {
                                                    rule: "region-lattice",
                                                    says: escape.message(),
                                                },
                                            );
                                        }
                                    }
                                }
                            }
                            let (ret_rty, ret_own) = self.propagate_call_return_region(
                                e,
                                Some(receiver),
                                arg_list,
                                &expr_region_ty,
                                &expr_owner_region,
                                &active_regions,
                                &mut region_env,
                                scalar_rty,
                            )?;
                            let ret_tier = if ret_own.is_none() {
                                self.callee_builtin_return_tier(e, current_module, current_actor)?
                                    .map_or(TierProvenance::Unconstrained, TierProvenance::Single)
                            } else {
                                TierProvenance::Unconstrained
                            };
                            (ret_rty, ret_own, RcapSet::EMPTY, ret_tier)
                        }
                        Expr::Return { value: Some(val) } | Expr::Break { value: Some(val), .. } => {
                            let val_rty = *region_expr(&expr_region_ty, val)?;
                            let is_return = matches!(expr, Expr::Return { .. });
                            let base = if is_return {
                                *return_region_base.last().ok_or(CheckError::Limit(Limit::Frames))?
                            } else {
                                0
                            };
                            let mut emitted_escape = false;
                            let locals = local_region_stack.get(base..)
                                .ok_or(CheckError::Limit(Limit::Frames))?;
                            for &rid in locals {
                                if checked_escape(region_env.analysis.escapes_scope(val_rty, rid))? {
                                    let verdict =
                                        self.region_escape_verdict(self.checked_expr_ty(val)?)?;
                                    if verdict.is_rejected() {
                                        self.diag(
                                            DiagCode::RegionEscape,
                                            At::Expr(val),
                                            About::found(self.checked_expr_ty(val)?),
                                        );
                                        emitted_escape = true;
                                    }
                                    break;
                                }
                            }
                            if !emitted_escape && is_return && return_region_base.len() == 1 {
                                let val_tier = *region_expr(&expr_region_tier, val)?;
                                let target_tier = match required_return_tier {
                                    Some(req) => Some(req),
                                    None if val_tier.has_self_owner() => {
                                        Some(RegionTier::Actor(current_actor))
                                    }
                                    None => None,
                                };
                                self.check_tier_escape(
                                    &lattice, val_tier, target_tier, val, val,
                                )?;
                            }
                            (scalar_rty, None, RcapSet::EMPTY, TierProvenance::Unconstrained)
                        }
                        Expr::Assign { lhs, rhs } => {
                            let rhs_rty = *region_expr(&expr_region_ty, rhs)?;
                            let base = self.region_place_base(lhs)?;
                            let target_scope = if let Expr::Local(p) = base {
                                *pat_decl_region.get(p.ix()).ok_or(CheckError::Malformed(Malformed::Pat(p)))?
                            } else {
                                None
                            };
                            let mut emitted_escape = false;
                            for &rid in local_region_stack.iter() {
                                if checked_escape(
                                    region_env.analysis.escapes_to_target(rhs_rty, rid, target_scope),
                                )? {
                                    let verdict =
                                        self.region_escape_verdict(self.checked_expr_ty(rhs)?)?;
                                    if verdict.is_rejected() {
                                        self.diag(
                                            DiagCode::RegionEscape,
                                            At::Expr(e),
                                            About::found(self.checked_expr_ty(rhs)?),
                                        );
                                        emitted_escape = true;
                                    }
                                    break;
                                }
                            }
                            if !emitted_escape {
                                let rhs_tier = *region_expr(&expr_region_tier, rhs)?;
                                if rhs_tier != TierProvenance::Unconstrained {
                                    let target_tier = self.assign_target_tier(
                                        base,
                                        &pat_region_tier,
                                        rhs_tier,
                                        current_actor,
                                    )?;
                                    self.check_tier_escape(
                                        &lattice, rhs_tier, target_tier, rhs, e,
                                    )?;
                                }
                            }
                            (scalar_rty, None, RcapSet::EMPTY, TierProvenance::Unconstrained)
                        }
                        Expr::Missing
                        | Expr::Lit(_)
                        | Expr::Path(_)
                        | Expr::Block { .. }
                        | Expr::ConstBlock { .. }
                        | Expr::Closure { .. }
                        | Expr::AsyncBlock { .. }
                        | Expr::Let { .. }
                        | Expr::Loop { .. }
                        | Expr::Break { value: None, .. }
                        | Expr::Continue { .. }
                        | Expr::Return { value: None }
                        | Expr::Become { .. }
                        | Expr::Binary { .. }
                        | Expr::AssignOp { .. }
                        | Expr::FormatArgs { .. }
                        | Expr::Await(_)
                        | Expr::Do(_)
                        | Expr::Defer(_)
                        | Expr::Underscore
                        | Expr::OffsetOf { .. }
                        | Expr::Asm { .. } => (scalar_rty, None, RcapSet::EMPTY, TierProvenance::Unconstrained),
                    };

                    // Apply any explicit `T in r` annotations on this expression (e.g. casts).
                    let expr_regs = self.body.expr_regions_of(e);
                    if !expr_regs.is_empty() {
                        for &(_, r_name) in expr_regs {
                            if let Some(r) = active_regions.named(r_name) {
                                rty = region_env.analysis.region_ref(r.id, rty, None);
                                if owner.is_none() {
                                    owner = Some(r.pat);
                                }
                                if !r.is_caller {
                                    expr_tier = expr_tier.tighten(
                                        &lattice,
                                        lattice.resolve_parent(ParentRegion::Lexical(r.id)),
                                    );
                                }
                            } else if let Some(tier) =
                                resolve_builtin_region_tier(r_name, current_module, current_actor)
                            {
                                expr_tier = expr_tier.tighten(&lattice, tier);
                            } else {
                                self.diag(DiagCode::UnknownRegion, At::Expr(e), About::name(r_name));
                            }
                        }
                    }

                    *expr_region_ty.get_mut(e.ix()).ok_or(CheckError::Malformed(Malformed::Expr(e)))? = rty;
                    *expr_owner_region.get_mut(e.ix()).ok_or(CheckError::Malformed(Malformed::Expr(e)))? = owner;
                    *expr_rcaps.get_mut(e.ix()).ok_or(CheckError::Malformed(Malformed::Expr(e)))? = expr_rcap;
                    *expr_region_tier.get_mut(e.ix()).ok_or(CheckError::Malformed(Malformed::Expr(e)))? = expr_tier;
                }
            }
        }

        Ok(())
    }

    /// Whether `ty` (after resolving inference vars) is a plain scalar/unit primitive (`bool`,
    /// `char`, integer, float, `!`, `()`) that cannot hold a region-bound pointer or handle.
    fn is_region_free_primitive(&mut self, ty: Ty) -> bool {
        let Ok(resolved) = self.ty.resolve(ty) else {
            return false;
        };
        let view = self.ty.view(resolved);
        matches!(view, TyView::Bool | TyView::Char | TyView::Int(_) | TyView::Uint(_) | TyView::Float(_) | TyView::Never)
            || matches!(view, TyView::Tuple(l) if self.ty.list_len(l) == 0)
    }

    /// Classifies `ty` into its OxCaml [`ModalKind`] using an explicit iterative worklist bounded
    /// by [`MAX_TY_DEPTH`] and [`MAX_MODAL_STEPS`] (zero recursion, zero heap allocation).
    ///
    /// - Scalars (`u32`, `f64`, `bool`, `char`, `!`), POD tuples/arrays/records, and verified
    ///   `#[blaze::pod]` / transparent `AUTO_COPY_PUB` value structs yield [`ModalKind::POD_SCALAR`],
    ///   enabling automatic `Local -> Global` mode crossing out of `region tmp`.
    /// - Opaque nominal handles (`struct Fd(u32)`, `#[blaze::handle]`, `#[blaze::capability]`,
    ///   references `&T`, closures) yield [`ModalKind::OPAQUE_HANDLE`] (blocking `Locality` and
    ///   `Portability` crossing).
    /// - Immovable / linear resources (`#[blaze::immovable]`) yield [`ModalKind::LINEAR_RESOURCE`].
    fn classify_modal_kind(&mut self, ty: Ty) -> Result<ModalKind, Stop> {
        const STACK_CAP: usize = 64;
        let mut stack = [(ty, 0usize); STACK_CAP];
        let mut sp = 1usize;
        let mut steps = 0usize;
        let mut acc = ModalKind::POD_SCALAR;

        while sp > 0 {
            sp -= 1;
            steps += 1;
            if steps > MAX_MODAL_STEPS {
                return Ok(ModalKind::NON_CROSSING);
            }
            let Some(&(raw_ty, depth)) = stack.get(sp) else {
                return Ok(ModalKind::NON_CROSSING);
            };
            if depth > MAX_TY_DEPTH {
                return Ok(ModalKind::NON_CROSSING);
            }
            let cur = self.ty.resolve(raw_ty)?;
            match self.ty.view(cur) {
                TyView::Bool
                | TyView::Char
                | TyView::Int(_)
                | TyView::Uint(_)
                | TyView::Float(_)
                | TyView::Never
                | TyView::FnDef(_, _)
                | TyView::FnPtr(_, _)
                | TyView::ConstValue { .. }
                | TyView::ConstParam(_)
                | TyView::ConstInfer(_) => {}
                TyView::Tuple(list) | TyView::Record(_, list) | TyView::Union(list) => {
                    let n = self.ty.list_len(list);
                    for i in 0..n {
                        let elem = self.ty.list_get(list, i);
                        if let Some(slot) = stack.get_mut(sp) {
                            *slot = (elem, depth + 1);
                            sp += 1;
                        } else {
                            return Ok(ModalKind::NON_CROSSING);
                        }
                    }
                }
                TyView::Array(elem, _) | TyView::Pat(elem, _) => {
                    if let Some(slot) = stack.get_mut(sp) {
                        *slot = (elem, depth + 1);
                        sp += 1;
                    } else {
                        return Ok(ModalKind::NON_CROSSING);
                    }
                }
                TyView::Ref(_, _)
                | TyView::OutRef(_)
                | TyView::Ptr(_, _)
                | TyView::Slice(_)
                | TyView::Str
                | TyView::Closure(_, _)
                | TyView::ClosureOf { .. }
                | TyView::CoroutineOf { .. }
                | TyView::Future(_, _, _)
                | TyView::Dynamic(_)
                | TyView::ExTrait(_, _)
                | TyView::ExProj { .. }
                | TyView::ExAuto(_)
                | TyView::Foreign(_) => {
                    acc = acc.join(ModalKind::OPAQUE_HANDLE);
                }
                TyView::Adt(adt_key, args) => {
                    let attrs = self.reads.attrs(adt_key)?;
                    if attrs.is_immovable() {
                        return Ok(ModalKind::LINEAR_RESOURCE);
                    }
                    if attrs.is_handle() || attrs.is_capability() || attrs.is_interior_mut() {
                        acc = acc.join(ModalKind::OPAQUE_HANDLE);
                    } else if attrs.is_pod() {
                        let n = self.ty.list_len(args);
                        for i in 0..n {
                            let arg = self.ty.list_get(args, i);
                            if let Some(slot) = stack.get_mut(sp) {
                                *slot = (arg, depth + 1);
                                sp += 1;
                            } else {
                                return Ok(ModalKind::NON_CROSSING);
                            }
                        }
                    } else if (attrs.0 & TypeAttrs::AUTO_COPY_PUB) != 0 {
                        let n = self.ty.list_len(args);
                        for i in 0..n {
                            let arg = self.ty.list_get(args, i);
                            if let Some(slot) = stack.get_mut(sp) {
                                *slot = (arg, depth + 1);
                                sp += 1;
                            } else {
                                return Ok(ModalKind::NON_CROSSING);
                            }
                        }
                        if let Some(def) = self.reads.adt(adt_key)? {
                            let fields_kind = self.classify_adt_fields_modal_kind(def)?;
                            acc = acc.join(fields_kind);
                        } else {
                            acc = acc.join(ModalKind::OPAQUE_HANDLE);
                        }
                    } else {
                        // Nominal/opaque ADT (e.g. `struct Fd(u32)` or `SlotId` without
                        // `#[blaze::pod]` / `AUTO_COPY_PUB`): explicitly blocks locality and
                        // portability crossing.
                        acc = acc.join(ModalKind::OPAQUE_HANDLE);
                    }
                }
                TyView::Param(_)
                | TyView::Alias { .. }
                | TyView::Opaque(_, _)
                | TyView::Infer(_)
                | TyView::Error => {
                    acc = acc.join(ModalKind::NON_CROSSING);
                }
            }
            if acc == ModalKind::LINEAR_RESOURCE {
                return Ok(acc);
            }
        }
        Ok(acc)
    }

    /// Inspects the concrete portable fields of a transparent `AUTO_COPY_PUB` ADT to verify every
    /// field is POD-crossing (`Param`s are checked separately via the instantiated `args`).
    fn classify_adt_fields_modal_kind(&mut self, def: Adt<'_>) -> Result<ModalKind, Stop> {
        let mut acc = ModalKind::POD_SCALAR;
        for field in def.fields {
            let node = def.types.node(field.ty)?;
            match node {
                PNode::Bool
                | PNode::Char
                | PNode::Int(_)
                | PNode::Uint(_)
                | PNode::Float(_)
                | PNode::Never
                | PNode::Param(_)
                | PNode::FnDef(_, _)
                | PNode::FnPtr(_, _)
                | PNode::ConstValue { .. }
                | PNode::ConstParam(_) => {}
                PNode::Adt(inner_key, _) => {
                    let inner_attrs = self.reads.attrs(inner_key)?;
                    if inner_attrs.is_immovable() {
                        return Ok(ModalKind::LINEAR_RESOURCE);
                    }
                    if !inner_attrs.is_pod()
                        || inner_attrs.is_handle()
                        || inner_attrs.is_capability()
                        || inner_attrs.is_interior_mut()
                    {
                        acc = acc.join(ModalKind::OPAQUE_HANDLE);
                    }
                }
                PNode::Tuple(_)
                | PNode::Record(_, _)
                | PNode::Union(_)
                | PNode::Ref(_, _)
                | PNode::OutRef(_)
                | PNode::Ptr(_, _)
                | PNode::Array(_, _)
                | PNode::Slice(_)
                | PNode::Pat(_, _)
                | PNode::Str
                | PNode::Closure { .. }
                | PNode::Future(_, _, _)
                | PNode::Coroutine { .. }
                | PNode::Alias { .. }
                | PNode::Opaque(_, _)
                | PNode::Infer
                | PNode::Error
                | PNode::Dynamic(_)
                | PNode::ExTrait(_, _)
                | PNode::ExProj { .. }
                | PNode::ExAuto(_)
                | PNode::Foreign(_) => {
                    acc = acc.join(ModalKind::OPAQUE_HANDLE);
                }
            }
        }
        Ok(acc)
    }

    fn check_tier_escape(
        &mut self,
        lattice: &RegionLattice<'_>,
        source: TierProvenance,
        target: Option<RegionTier>,
        value: ExprId,
        at: ExprId,
    ) -> Result<(), Stop> {
        let Some(dst) = target else { return Ok(()) };
        if let Err(escape) = source.check_outlives(lattice, dst) {
            if self.region_escape_verdict(self.checked_expr_ty(value)?)?.is_rejected() {
                self.diag(
                    DiagCode::RegionEscape,
                    At::Expr(at),
                    About::Rule { rule: "region-lattice", says: escape.message() },
                );
            }
        }
        Ok(())
    }

    /// Evaluates OxCaml modal mode crossing for returning/escaping a local value of type `ty` out
    /// of a lexical `region tmp` block.
    fn region_escape_verdict(&mut self, ty: Ty) -> Result<ModeCrossVerdict, Stop> {
        let kind = self.classify_modal_kind(ty)?;
        Ok(can_escape_region(Mode::LOCAL_VALUE, kind))
    }

    /// Returns `true` iff `ty` mode-crosses `Locality::Local -> Locality::Global`.
    fn can_mode_cross_locality(&mut self, ty: Ty) -> Result<bool, Stop> {
        Ok(self.region_escape_verdict(ty)?.is_allowed())
    }

    /// Classifies a captured `using` capability type into its Scala 3 [`CapClassId`] for Capless
    /// reach-capability (`RcapSet`) tracking.
    fn classify_using_cap_class(
        &mut self,
        cap_ty: Ty,
        is_local_region: bool,
    ) -> Result<CapClassId, Stop> {
        if is_local_region {
            return Ok(CapClassId::LocalRegion);
        }
        let inner = peel_ref_ty(self.ty, cap_ty);
        let TyView::Adt(adt_key, _) = self.ty.view(inner) else { return Ok(CapClassId::Alloc) };
        let attrs = self.reads.attrs(adt_key)?;
        if attrs.is_immovable() {
            Ok(CapClassId::NonPortable)
        } else if attrs.is_capability() {
            Ok(CapClassId::Root)
        } else {
            Ok(CapClassId::Alloc)
        }
    }

    fn push_expr_children(
        &self,
        _e: ExprId,
        expr: Expr,
        work: &mut blaze_own::cap::Vec<Action>,
    ) -> Result<(), Stop> {
        match expr {
            Expr::Paren(x)
            | Expr::Loop { body: x }
            | Expr::Unary { operand: x, .. }
            | Expr::Ref { operand: x, .. }
            | Expr::RawRef { operand: x, .. }
            | Expr::OutRef { operand: x }
            | Expr::Cast { operand: x, .. }
            | Expr::Field { base: x, .. }
            | Expr::TupleField { base: x, .. }
            | Expr::Await(x)
            | Expr::Do(x)
            | Expr::Defer(x)
            | Expr::Become { value: x } => {
                with alloc = self.alloc { work.try_push(Action::EnterExpr(x)) }.map_err(|r| table_alloc(r.why))?;
            }
            Expr::Let { pat, init } => {
                with alloc = self.alloc { work.try_push(Action::BindPat { pat, from_expr: init }) }.map_err(|r| table_alloc(r.why))?;
                with alloc = self.alloc { work.try_push(Action::EnterExpr(init)) }.map_err(|r| table_alloc(r.why))?;
            }
            Expr::Return { value: Some(x) } | Expr::Break { value: Some(x), .. } => {
                with alloc = self.alloc { work.try_push(Action::EnterExpr(x)) }.map_err(|r| table_alloc(r.why))?;
            }
            Expr::Binary { lhs, rhs, .. }
            | Expr::Assign { lhs, rhs }
            | Expr::AssignOp { lhs, rhs, .. } => {
                with alloc = self.alloc { work.try_push(Action::EnterExpr(rhs)) }.map_err(|r| table_alloc(r.why))?;
                with alloc = self.alloc { work.try_push(Action::EnterExpr(lhs)) }.map_err(|r| table_alloc(r.why))?;
            }
            Expr::Index { base, index } => {
                with alloc = self.alloc { work.try_push(Action::EnterExpr(index)) }.map_err(|r| table_alloc(r.why))?;
                with alloc = self.alloc { work.try_push(Action::EnterExpr(base)) }.map_err(|r| table_alloc(r.why))?;
            }
            Expr::If { cond, then, else_ } => {
                if let Some(el) = else_ {
                    with alloc = self.alloc { work.try_push(Action::EnterExpr(el)) }.map_err(|r| table_alloc(r.why))?;
                }
                with alloc = self.alloc { work.try_push(Action::EnterExpr(then)) }.map_err(|r| table_alloc(r.why))?;
                with alloc = self.alloc { work.try_push(Action::EnterExpr(cond)) }.map_err(|r| table_alloc(r.why))?;
            }
            Expr::Match { scrutinee, arms } => {
                let arm_list = self.body.arm_list(arms)?;
                region_capacity(work.len().saturating_add(arm_list.len()))?;
                for arm in arm_list.iter().rev() {
                    with alloc = self.alloc { work.try_push(Action::EnterExpr(arm.body)) }.map_err(|r| table_alloc(r.why))?;
                    if let Some(g) = arm.guard {
                        with alloc = self.alloc { work.try_push(Action::EnterExpr(g)) }.map_err(|r| table_alloc(r.why))?;
                    }
                    with alloc = self.alloc { work.try_push(Action::BindPat { pat: arm.pat, from_expr: scrutinee }) }.map_err(|r| table_alloc(r.why))?;
                }
                with alloc = self.alloc { work.try_push(Action::EnterExpr(scrutinee)) }.map_err(|r| table_alloc(r.why))?;
            }
            Expr::Call { callee, args } => {
                let arg_list = self.body.expr_list(args)?;
                region_capacity(work.len().saturating_add(arg_list.len()))?;
                for &a in arg_list.iter().rev() {
                    with alloc = self.alloc { work.try_push(Action::EnterExpr(a)) }.map_err(|r| table_alloc(r.why))?;
                }
                with alloc = self.alloc { work.try_push(Action::EnterExpr(callee)) }.map_err(|r| table_alloc(r.why))?;
            }
            Expr::MethodCall { receiver, args, .. } => {
                let arg_list = self.body.expr_list(args)?;
                region_capacity(work.len().saturating_add(arg_list.len()))?;
                for &a in arg_list.iter().rev() {
                    with alloc = self.alloc { work.try_push(Action::EnterExpr(a)) }.map_err(|r| table_alloc(r.why))?;
                }
                with alloc = self.alloc { work.try_push(Action::EnterExpr(receiver)) }.map_err(|r| table_alloc(r.why))?;
            }
            Expr::Tuple { elems } | Expr::Array { elems } => {
                let list = self.body.expr_list(elems)?;
                region_capacity(work.len().saturating_add(list.len()))?;
                for &el in list.iter().rev() {
                    with alloc = self.alloc { work.try_push(Action::EnterExpr(el)) }.map_err(|r| table_alloc(r.why))?;
                }
            }
            Expr::Repeat { elem, count, .. } => {
                if let Some(c) = count {
                    with alloc = self.alloc { work.try_push(Action::EnterExpr(c)) }.map_err(|r| table_alloc(r.why))?;
                }
                with alloc = self.alloc { work.try_push(Action::EnterExpr(elem)) }.map_err(|r| table_alloc(r.why))?;
            }
            Expr::Struct { fields, base, .. } | Expr::Record { fields, base } => {
                if let StructBase::Expr(b) = base {
                    with alloc = self.alloc { work.try_push(Action::EnterExpr(b)) }.map_err(|r| table_alloc(r.why))?;
                }
                let finits = self.body.field_init_list(fields)?;
                region_capacity(work.len().saturating_add(finits.len()))?;
                for fi in finits.iter().rev() {
                    with alloc = self.alloc { work.try_push(Action::EnterExpr(fi.expr)) }.map_err(|r| table_alloc(r.why))?;
                }
            }
            Expr::FormatArgs { args, .. } => {
                let list = self.body.expr_list(args)?;
                region_capacity(work.len().saturating_add(list.len()))?;
                for &a in list.iter().rev() {
                    with alloc = self.alloc { work.try_push(Action::EnterExpr(a)) }.map_err(|r| table_alloc(r.why))?;
                }
            }
            Expr::Asm { operands, .. } => {
                let operands = self.body.asm_operand_list(operands)?;
                region_capacity(work.len().saturating_add(operands.len()))?;
                for operand in operands.iter().rev() {
                    if let Some(out) = operand.out_expr {
                        with alloc = self.alloc { work.try_push(Action::EnterExpr(out)) }.map_err(|r| table_alloc(r.why))?;
                    }
                    with alloc = self.alloc { work.try_push(Action::EnterExpr(operand.expr)) }.map_err(|r| table_alloc(r.why))?;
                }
            }
            Expr::Missing | Expr::Local(_) | Expr::Lit(_) | Expr::Path(_) | Expr::Underscore
            | Expr::Block { .. } | Expr::ConstBlock { .. } | Expr::Closure { .. } | Expr::AsyncBlock { .. }
            | Expr::Return { value: None } | Expr::Break { value: None, .. } | Expr::Continue { .. }
            | Expr::OffsetOf { .. } => {}
        }
        Ok(())
    }

    fn receiver_is_mut(&mut self, receiver: ExprId, receiver_ty: Ty) -> bool {
        let kinds = self.adjust.column::<1>();
        if self
            .adjust
            .rows_rev(receiver)
            .any(|i| matches!(kinds.get(i), Some(AdjustKind::Borrow { mutbl: Mutbl::Mut, .. })))
        {
            return true;
        }
        let ty = self.ty.shallow_resolve(receiver_ty);
        matches!(self.ty.view(ty), TyView::Ref(Mutbl::Mut, _))
    }

    /// A long projection cannot erase the destination's lexical scope or region tier.
    fn region_place_base(&self, mut e: ExprId) -> Result<Expr, Stop> {
        for _ in 0..self.body.exprs.len().min(MAX_STEPS) {
            let expr = self.body.expr(e)?;
            if let Expr::Paren(inner)
                | Expr::Ref { operand: inner, .. }
                | Expr::RawRef { operand: inner, .. }
                | Expr::OutRef { operand: inner }
                | Expr::Field { base: inner, .. }
                | Expr::TupleField { base: inner, .. }
                | Expr::Index { base: inner, .. }
                | Expr::Unary { op: crate::body::UnOp::Deref, operand: inner } = expr
            {
                e = inner;
            } else {
                return Ok(expr);
            }
        }
        Err(CheckError::Limit(Limit::Steps).into())
    }

    fn peel_place_base_pat(&self, e: ExprId) -> Result<Option<PatId>, Stop> {
        if let Expr::Local(p) = self.region_place_base(e)? {
            return Ok(Some(p));
        }
        Ok(None)
    }

    fn build_call_target(
        &mut self,
        receiver_owner: Option<PatId>,
        recv_is_mut: bool,
        recv_base_pat: Option<PatId>,
        recv_inner_ty: Ty,
        pat_decl_region: &[Option<LexicalRegionId>],
        active_regions: &ActiveRegions,
        local_region_stack: &[LexicalRegionId],
    ) -> CallTarget {
        let recv_is_primitive = self.is_region_free_primitive(recv_inner_ty);
        let (recv_scope_rid, recv_scope_depth) = if let Some(owner_pat) = receiver_owner {
            if let Some(ar) = active_regions.by_pat(owner_pat) {
                if ar.is_caller {
                    (None, Some(0))
                } else {
                    (Some(ar.id), Some(region_depth(Some(ar.id), local_region_stack)))
                }
            } else {
                (None, Some(0))
            }
        } else if let Some(base_pat) = recv_base_pat {
            let decl_rid = pat_decl_region.get(base_pat.ix()).copied().flatten();
            (decl_rid, Some(region_depth(decl_rid, local_region_stack)))
        } else {
            (None, None)
        };
        CallTarget {
            receiver_owner,
            recv_is_mut,
            recv_scope_rid,
            recv_scope_depth,
            recv_is_primitive,
        }
    }

    fn call_target_from_receiver(
        &mut self,
        receiver: ExprId,
        expr_owner_region: &[Option<PatId>],
        pat_decl_region: &[Option<LexicalRegionId>],
        active_regions: &ActiveRegions,
        local_region_stack: &[LexicalRegionId],
    ) -> Result<CallTarget, Stop> {
        let receiver_owner = *region_expr(expr_owner_region, receiver)?;
        let receiver_ty = self.checked_expr_ty(receiver)?;
        let recv_is_mut = self.receiver_is_mut(receiver, receiver_ty);
        let recv_base_pat = self.peel_place_base_pat(receiver)?;
        let recv_inner_ty = peel_ref_ty(self.ty, receiver_ty);
        Ok(self.build_call_target(
            receiver_owner,
            recv_is_mut,
            recv_base_pat,
            recv_inner_ty,
            pat_decl_region,
            active_regions,
            local_region_stack,
        ))
    }

    fn call_target_from_call(
        &mut self,
        receiver: Option<ExprId>,
        expr_owner_region: &[Option<PatId>],
        pat_decl_region: &[Option<LexicalRegionId>],
        active_regions: &ActiveRegions,
        local_region_stack: &[LexicalRegionId],
    ) -> Result<CallTarget, Stop> {
        let Some(first) = receiver else {
            return Ok(CallTarget::default());
        };
        let first_ty = self.checked_expr_ty(first)?;
        let first_ty = self.ty.shallow_resolve(first_ty);
        let first_is_mut_ref = matches!(self.ty.view(first_ty), TyView::Ref(Mutbl::Mut, _));
        let receiver_owner = *region_expr(expr_owner_region, first)?;
        if !first_is_mut_ref && receiver_owner.is_none() {
            return Ok(CallTarget::default());
        }
        let recv_base_pat = self.peel_place_base_pat(first)?;
        let recv_inner_ty = peel_ref_ty(self.ty, first_ty);
        Ok(self.build_call_target(
            receiver_owner,
            first_is_mut_ref,
            recv_base_pat,
            recv_inner_ty,
            pat_decl_region,
            active_regions,
            local_region_stack,
        ))
    }

    /// Returns `true` iff `trait_key` (or any transitive supertrait) is an intrinsic soundness
    /// trait (`Copy`, `Drop`, `DropWith`, `Send`, `Sync`, `Sized`, `Unpin`, `Freeze`) or
    /// explicitly marked `#[blaze::coherent]` (Rule 1).
    ///
    /// Note: `Sized` is checked on `trait_key` directly (not on supertraits) so ordinary
    /// behavioral traits declaring `trait MyOrd: Sized` remain scopable.
    fn is_intrinsic_or_coherent_trait(&mut self, trait_key: ItemKey) -> Result<bool, Stop> {
        const NON_SIZED_INTRINSICS: [LangItem; 7] = [
            LangItem::Copy,
            LangItem::Drop,
            LangItem::DropWith,
            LangItem::Send,
            LangItem::Sync,
            LangItem::Unpin,
            LangItem::Freeze,
        ];
        const MAX_SUPERTRAITS: usize = 64;
        if self.lang(LangItem::Sized)? == Some(trait_key) {
            return Ok(true);
        }
        let mut stack = [trait_key; MAX_SUPERTRAITS];
        let mut seen = [trait_key; MAX_SUPERTRAITS];
        let full = CheckError::Limit(Limit::Supertraits);
        let mut sp = 1usize;
        let mut seen_len = 1usize;
        let mut is_root = true;

        while sp > 0 {
            sp -= 1;
            let cur = *stack.get(sp).ok_or(full)?;
            let root_now = is_root;
            is_root = false;
            for li in NON_SIZED_INTRINSICS {
                if self.lang(li)? == Some(cur) {
                    return Ok(true);
                }
            }
            if let Some(def) = self.reads.trait_def(cur)? {
                if def.flags.has(TraitFlags::COHERENT | TraitFlags::DROP_WITH) {
                    return Ok(true);
                }
                if let Some(l) = def.lang {
                    if NON_SIZED_INTRINSICS.contains(&l)
                        || (root_now && l == LangItem::Sized)
                    {
                        return Ok(true);
                    }
                }
                for &clause in def.supertraits {
                    let PClause::Trait { trait_: sup_tr, .. } = clause else { continue };
                    if !seen.get(..seen_len).ok_or(full)?.contains(&sup_tr) {
                        *seen.get_mut(seen_len).ok_or(full)? = sup_tr;
                        seen_len += 1;
                        *stack.get_mut(sp).ok_or(full)? = sup_tr;
                        sp += 1;
                    }
                }
            }
        }
        Ok(false)
    }

    /// Returns `true` iff `ty` (after peeling `&`/`&mut`) is a trait object whose principal or
    /// auto trait is an intrinsic soundness trait or marked `#[blaze::coherent]` (Rule 1).
    fn dyn_has_intrinsic_or_coherent_trait(&mut self, ty: Ty) -> Result<bool, Stop> {
        let inner = peel_ref_ty(self.ty, ty);
        if let TyView::Dynamic(preds) = self.ty.view(inner) {
            let n = self.ty.list_len(preds);
            for i in 0..n {
                if let TyView::ExTrait(tr, _) | TyView::ExAuto(tr) = self.ty.view(self.ty.list_get(preds, i)) {
                    if self.is_intrinsic_or_coherent_trait(tr)? {
                        return Ok(true);
                    }
                }
            }
        }
        Ok(false)
    }

    /// Classifies whether `callee`'s `using` parameter at `param_index` is an ordinary concrete
    /// capability, a forbidden intrinsic/coherent trait, a monomorphized generic scoped behavioral
    /// trait parameter (`O: OrdStrategy<T>`), or a dynamic scoped trait object (`&dyn OrdStrategy<T>`).
    fn classify_scoped_using_param(
        &mut self,
        call: ExprId,
        callee: ItemKey,
        sig: &FnSig<'_>,
        param_index: u32,
        param_name: Name,
        req_ty: Ty,
        alloc: Alloc<'a>,
    ) -> Result<ScopedParamKind<'a>, Stop> {
        let req_ty = self.ty.shallow_resolve(req_ty);
        let (req_ref_mutbl, req_inner) = if let TyView::Ref(m, inner) = self.ty.view(req_ty) {
            (Some(m), self.ty.shallow_resolve(inner))
        } else {
            (None, req_ty)
        };

        // Form B: Trait-object scoped trait parameter (`using ord: &dyn OrdStrategy<T>`).
        if let TyView::Dynamic(ex_preds) = self.ty.view(req_inner) {
            let mut bounds = crate::zir::Guarded::new(blaze_own::cap::Vec::new(), alloc);
            let n = self.ty.list_len(ex_preds);
            for i in 0..n {
                let pred = self.ty.view(self.ty.list_get(ex_preds, i));
                let (tr, args) = if let TyView::ExTrait(tr, args) = pred {
                    (tr, Some(args))
                } else if let TyView::ExAuto(tr) = pred {
                    (tr, None)
                } else {
                    continue;
                };
                if self.is_intrinsic_or_coherent_trait(tr)? {
                    return Ok(ScopedParamKind::ForbiddenIntrinsic);
                }
                let tail = match args {
                    Some(args) => args,
                    None => self.ty.mk_list(&[])?,
                };
                with alloc = alloc { bounds.value_mut().try_push((tr, tail)) }.map_err(|r| table_alloc(r.why))?;
            }
            if !bounds.is_empty() {
                return Ok(ScopedParamKind::Dynamic { req_ref_mutbl, bounds });
            }
        }

        // Form A: Generic scoped trait parameter (`using ord: O` / `using ord: &O` where
        // `O: OrdStrategy<T>` — including `impl Trait` anonymous type parameters).
        // Inspect the callee's uninstantiated signature so we classify accurately even if an
        // earlier `select()` already unified a sole-impl type variable.
        let Some(&sig_input) = sig.inputs.get(idx(param_index)) else {
            return Ok(ScopedParamKind::Concrete);
        };
        let sig_inner = if let PNode::Ref(_, inner) = sig.types.node(sig_input)? { inner } else { sig_input };
        let PNode::Param(gen_idx) = sig.types.node(sig_inner)? else {
            return Ok(ScopedParamKind::Concrete);
        };
        let Some((_, fargs)) = self.last_callee(call) else {
            return Ok(ScopedParamKind::Concrete);
        };
        let preds = self.reads.predicates(callee)?;
        let sized_lang = self.lang(LangItem::Sized)?;
        let mut bounds = crate::zir::Guarded::new(blaze_own::cap::Vec::new(), alloc);
        let mut saw_sized = false;
        for &clause in preds.clauses {
            let PClause::Trait { trait_, args } = clause else { continue };
            let Ok(list) = preds.types.list(args) else { continue };
            let Some(&first) = list.first() else { continue };
            if preds.types.node(first) != Ok(PNode::Param(gen_idx)) {
                continue;
            }
            if sized_lang == Some(trait_) {
                saw_sized = true;
                continue;
            }
            if self.is_intrinsic_or_coherent_trait(trait_)? {
                return Ok(ScopedParamKind::ForbiddenIntrinsic);
            }
            let full = self.lower_list(preds.types, args, fargs, Cause::Expr(call))?;
            let full_len = self.ty.list_len(full);
            let mut tail = crate::scratch_vec::<Ty>(alloc);
            let capacity = region_capacity(idx(full_len.saturating_sub(1)))?;
            with alloc = alloc { tail.try_reserve_exact(capacity) }.map_err(table_alloc)?;
            for i in 1..full_len {
                with alloc = alloc { tail.try_push(self.ty.shallow_resolve(self.ty.list_get(full, i))) }.map_err(|r| table_alloc(r.why))?;
            }
            let tail_list = self.mk_list(tail.as_slice())?;
            with alloc = alloc { bounds.value_mut().try_push((trait_, tail_list)) }.map_err(|r| table_alloc(r.why))?;
        }
        if bounds.is_empty() && saw_sized && param_name == Name::of("sized") {
            return Ok(ScopedParamKind::ForbiddenIntrinsic);
        }
        if !bounds.is_empty() {
            return Ok(ScopedParamKind::Generic { req_ref_mutbl, req_inner, bounds });
        }
        Ok(ScopedParamKind::Concrete)
    }

    /// Checks whether `cand_self` satisfies every behavioral trait bound in `bounds`.
    fn satisfies_all_scoped_bounds(
        &mut self,
        cand_self: Ty,
        bounds: &[(ItemKey, TyList)],
        alloc: Alloc<'a>,
    ) -> Result<bool, Stop> {
        let cand_self = self.ty.shallow_resolve(cand_self);
        for &(tr, tail) in bounds {
            let tail_len = self.ty.list_len(tail);
            let mut full = crate::scratch_vec::<Ty>(alloc);
            let capacity = 1 + region_capacity(idx(tail_len))?;
            with alloc = alloc { full.try_reserve_exact(capacity) }.map_err(table_alloc)?;
            with alloc = alloc { full.try_push(cand_self) }.map_err(|r| table_alloc(r.why))?;
            for i in 0..tail_len {
                with alloc = alloc { full.try_push(self.ty.shallow_resolve(self.ty.list_get(tail, i))) }.map_err(|r| table_alloc(r.why))?;
            }
            let args = self.mk_list(full.as_slice())?;
            if !self.goal_holds_certain(Goal::Trait { trait_: tr, args })? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Checks whether `ty` is an unrestricted zero-sized witness type constructible with zero
    /// runtime state (`()` -> `ItemKey(0)`, or a non-generic fieldless single-variant `struct`
    /// with no capability/handle/immovable/non-exhaustive restrictions -> `adt_key`).
    fn zero_sized_witness_adt(&mut self, ty: Ty) -> Result<Option<ItemKey>, Stop> {
        let ty = self.ty.shallow_resolve(ty);
        let view = self.ty.view(ty);
        if matches!(view, TyView::Tuple(l) if self.ty.list_len(l) == 0) {
            return Ok(Some(ItemKey(0)));
        }
        let TyView::Adt(adt_key, _) = view else { return Ok(None) };
        let Some(adt) = self.reads.adt(adt_key)? else {
            return Ok(None);
        };
        if adt.kind == AdtKind::Struct
            && adt.generics == 0
            && adt.variants.len() == 1
            && adt.fields.is_empty()
        {
            let attrs = self.reads.attrs(adt_key)?;
            let restricted = TypeAttrs::CAPABILITY
                | TypeAttrs::HANDLE
                | TypeAttrs::IMMOVABLE
                | TypeAttrs::NON_EXHAUSTIVE;
            if (attrs.0 & restricted) == 0 {
                return Ok(Some(adt_key));
            }
        }
        Ok(None)
    }

    /// Rule 3 (Canonical Default Fallback): when no explicit `with` or enclosing `using` binding
    /// supplies a scoped behavioral trait instance, resolves the trait's zero-sized canonical
    /// default witness from:
    /// 1. An associated type default named `Canonical` or `Default` (`type Canonical = NaturalOrd;`),
    /// 2. A trailing trait generic parameter default (`trait OrdStrategy<T, Canonical = NaturalOrd>`),
    /// 3. The zero-sized unit witness `()` (`impl<T: Ord> Ord<T> for ()`).
    fn find_canonical_default_witness(
        &mut self,
        call: ExprId,
        bounds: &[(ItemKey, TyList)],
        alloc: Alloc<'a>,
    ) -> Result<Option<(Ty, ItemKey)>, Stop> {
        let Some(&(primary_tr, primary_tail)) = bounds.first() else {
            return Ok(None);
        };
        let Some(tdef) = self.reads.trait_def(primary_tr)? else {
            return Ok(None);
        };
        let tail_len = self.ty.list_len(primary_tail);
        let mut lower_buf = crate::scratch_vec::<Ty>(alloc);
        let capacity = 1 + region_capacity(idx(tail_len))?;
        with alloc = alloc { lower_buf.try_reserve_exact(capacity) }.map_err(table_alloc)?;
        with alloc = alloc { lower_buf.try_push(self.common.unit) }.map_err(|r| table_alloc(r.why))?;
        for i in 0..tail_len {
            with alloc = alloc { lower_buf.try_push(self.ty.shallow_resolve(self.ty.list_get(primary_tail, i))) }.map_err(|r| table_alloc(r.why))?;
        }
        let lower_args = self.mk_list(lower_buf.as_slice())?;

        // 1. Associated type `Canonical` or `Default` with a default type.
        for a in tdef.assoc_types {
            if a.name == Name::of("Canonical") || a.name == Name::of("Default") {
                let Some(default_pty) = a.default else { continue };
                let witness_ty =
                    self.lower(tdef.types, default_pty, Lower::Args(lower_args), Cause::Expr(call))?;
                let witness_ty = self.ty.shallow_resolve(witness_ty);
                if let Some(adt_key) = self.zero_sized_witness_adt(witness_ty)? {
                    if self.satisfies_all_scoped_bounds(witness_ty, bounds, alloc)? {
                        return Ok(Some((witness_ty, adt_key)));
                    }
                }
            }
        }

        // 2. Trailing trait generic parameter default (e.g. `OrdStrategy<T, Canonical = NaturalOrd>`).
        if let TraitDefaults::Known(defs) = tdef.defaults {
            for &default_pty in defs.iter().rev().flatten() {
                let witness_ty =
                    self.lower(tdef.types, default_pty, Lower::Args(lower_args), Cause::Expr(call))?;
                let witness_ty = self.ty.shallow_resolve(witness_ty);
                if let Some(adt_key) = self.zero_sized_witness_adt(witness_ty)? {
                    if self.satisfies_all_scoped_bounds(witness_ty, bounds, alloc)? {
                        return Ok(Some((witness_ty, adt_key)));
                    }
                }
            }
        }

        // 3. Zero-sized unit witness `()` (e.g. `impl<T: Ord> Ord<T> for ()`).
        let unit = self.common.unit;
        if self.satisfies_all_scoped_bounds(unit, bounds, alloc)? {
            return Ok(Some((unit, ItemKey(0))));
        }

        Ok(None)
    }

    /// Resolves one scoped behavioral trait `using` parameter (`Generic` or `Dynamic`) enforcing:
    /// - Rule 2: explicit `with` (or enclosing `using`) bindings ONLY — never random locals or regions.
    /// - Rule 3: canonical zero-sized default fallback when no `with` binding is active.
    /// - Rule 4: zero ambiguity — two active `with` bindings in the same scope frame produce
    ///   `DiagCode::AmbiguousScopedInstance` naming both conflicting `with` spans.
    fn resolve_scoped_trait_param(
        &mut self,
        call: ExprId,
        ord_u32: u32,
        param_name: Name,
        req_ty: Ty,
        kind: ScopedParamKind<'a>,
        explicit_empty_using: bool,
        ctx_frames: &[usize],
        ctx_bindings: &[ActiveCap],
        resolved_here: &mut HashMap<PatId, bool>,
        capture: &mut impl FnMut(&mut Self, ActiveCap, FnMode) -> Result<bool, Stop>,
        alloc: Alloc<'a>,
    ) -> Result<(), Stop> {
        let (is_dynamic, req_ref_mutbl, req_inner_opt, bounds) = match kind {
            ScopedParamKind::Generic { req_ref_mutbl, req_inner, bounds } => {
                (false, req_ref_mutbl, Some(req_inner), bounds)
            }
            ScopedParamKind::Dynamic { req_ref_mutbl, bounds } => (true, req_ref_mutbl, None, bounds),
            ScopedParamKind::ForbiddenIntrinsic => {
                self.diag(
                    DiagCode::IntrinsicTraitNotScopable,
                    At::Expr(call),
                    About::expected_named(req_ty, param_name),
                );
                return Ok(());
            }
            ScopedParamKind::Concrete => return Ok(()),
        };
        let req_is_mut = matches!(req_ref_mutbl, Some(Mutbl::Mut));

        // Search lexical frames from innermost outward; ONLY explicit `with` or forwarded `using`
        // bindings participate (Rule 2: random `let` locals and `region` bindings are ignored).
        let mut chosen: Option<(ActiveCap, UsingPassMode, Option<Ty>)> = None;
        let mut ambiguous_pair: Option<(ActiveCap, ActiveCap)> = None;

        let mut fi = ctx_frames.len();
        while fi > 0 {
            fi -= 1;
            let start = *ctx_frames.get(fi).ok_or(CheckError::Limit(Limit::Frames))?;
            let end = ctx_frames.get(fi + 1).copied().unwrap_or(ctx_bindings.len());
            let frame = ctx_bindings.get(start..end).ok_or(CheckError::Limit(Limit::Frames))?;

            let mut first: Option<(ActiveCap, UsingPassMode, Option<Ty>)> = None;
            let mut second: Option<ActiveCap> = None;

            for &cap in frame {
                if !matches!(cap.origin, CapOrigin::With | CapOrigin::UsingParam) {
                    continue;
                }
                let cap_ty = self.ty.shallow_resolve(cap.ty);
                let matched_here = if is_dynamic {
                    if let Some(direct) = match_capability(self.ty, cap, req_ty, self.alloc) {
                        Some((direct, None))
                    } else {
                        // Concrete scoped witness coerced to `&dyn Trait` via `UsingPassMode::Unsize`.
                        match req_ref_mutbl {
                            Some(Mutbl::Not) => {
                                let (cand_self, reborrow) = if let TyView::Ref(_, inner) = self.ty.view(cap_ty) {
                                    (self.ty.shallow_resolve(inner), true)
                                } else {
                                    (cap_ty, false)
                                };
                                let dyn_inner = peel_ref_ty(self.ty, req_ty);
                                let unsize_ok = if let Some(unsize_tr) = self.lang(LangItem::Unsize)? {
                                    let u_args = self.mk_list(&[cand_self, dyn_inner])?;
                                    self.goal_holds_certain(Goal::Trait {
                                        trait_: unsize_tr,
                                        args: u_args,
                                    })?
                                } else {
                                    true
                                };
                                if unsize_ok
                                    && self.satisfies_all_scoped_bounds(cand_self, &bounds, alloc)?
                                {
                                    Some((UsingPassMode::Unsize { reborrow }, None))
                                } else {
                                    None
                                }
                            }
                            Some(Mutbl::Mut) | None => None,
                        }
                    }
                } else {
                    let req_inner = req_inner_opt.unwrap_or(req_ty);
                    let candidate = match req_ref_mutbl {
                        None => Some((cap_ty, UsingPassMode::CopyLocal)),
                        Some(Mutbl::Not) => {
                            if let TyView::Ref(mutbl, inner) = self.ty.view(cap_ty) {
                                let pass = match mutbl {
                                    Mutbl::Not => UsingPassMode::CopyLocal,
                                    Mutbl::Mut => UsingPassMode::Reborrow { mutbl: Mutbl::Not },
                                };
                                Some((self.ty.shallow_resolve(inner), pass))
                            } else {
                                Some((cap_ty, UsingPassMode::Borrow { mutbl: Mutbl::Not }))
                            }
                        }
                        Some(Mutbl::Mut) => {
                            if let TyView::Ref(Mutbl::Mut, inner) = self.ty.view(cap_ty) {
                                Some((self.ty.shallow_resolve(inner), UsingPassMode::Reborrow { mutbl: Mutbl::Mut }))
                            } else if cap.is_mut {
                                Some((cap_ty, UsingPassMode::Borrow { mutbl: Mutbl::Mut }))
                            } else {
                                None
                            }
                        }
                    };
                    if let Some((cand_self, pass)) = candidate {
                        let ty_compatible = self.is_ty_var(req_inner)
                            || ty_eq(self.ty, cand_self, req_inner, alloc);
                        if ty_compatible
                            && self.satisfies_all_scoped_bounds(cand_self, &bounds, alloc)?
                        {
                            Some((pass, Some(cand_self)))
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                };

                if let Some((pass, unify_ty)) = matched_here {
                    if first.is_none() {
                        first = Some((cap, pass, unify_ty));
                    } else if second.is_none() {
                        second = Some(cap);
                    }
                }
            }

            if let Some((first_cap, pass, unify_ty)) = first {
                if let Some(second_cap) = second {
                    ambiguous_pair = Some((first_cap, second_cap));
                } else {
                    chosen = Some((first_cap, pass, unify_ty));
                }
                break;
            }
        }

        // Rule 4: never silently guess priority between two matching `with` bindings in one frame.
        if let Some((first_cap, second_cap)) = ambiguous_pair {
            let first_range = self.body.pat_range(first_cap.pat);
            let second_range = self.body.pat_range(second_cap.pat);
            self.diag(
                DiagCode::AmbiguousScopedInstance,
                At::Expr(call),
                About::ambiguous_scoped(
                    req_ty,
                    param_name,
                    first_cap.name,
                    first_range,
                    second_cap.name,
                    second_range,
                ),
            );
            return Ok(());
        }

        if let Some((cap, pass, unify_ty)) = chosen {
            let Some(mode) = self.check_capability_mode(call, cap, pass, req_is_mut)? else {
                return Ok(());
            };
            if let (Some(req_inner), Some(cand_self)) = (req_inner_opt, unify_ty) {
                if self.is_ty_var(req_inner) {
                    let candidate = if mode != FnMode::Exec && !self.ghost_binding(cap.pat) {
                        let saved = core::mem::replace(&mut self.place, Cause::Expr(call));
                        let snapshot = self.logical_type(cand_self);
                        self.place = saved;
                        snapshot?
                    } else {
                        cand_self
                    };
                    self.demand_eq(At::Expr(call), req_inner, candidate)?;
                }
            }
            let final_req_ty = self.ty.shallow_resolve(req_ty);
            if resolved_here.get(&cap.pat).is_some_and(|&prev_mut| prev_mut || req_is_mut) {
                self.diag(
                    DiagCode::AmbiguousCapability,
                    At::Expr(call),
                    About::expected_named(final_req_ty, param_name),
                );
                return Ok(());
            }
            if !capture(self, cap, mode)? {
                return Ok(());
            }
            let _previous = with alloc = alloc { resolved_here.try_insert(cap.pat, req_is_mut) }
                .map_err(|r| table_alloc(r.why))?;
            self.call_using_args.try_push((call, ord_u32, cap.pat, pass, final_req_ty)).map_err(|r| table_alloc(r.why))?;
            return Ok(());
        }

        // Rule 3: Canonical Default Fallback when no active `with` binding is in scope.
        let default = if req_is_mut || explicit_empty_using {
            None
        } else {
            self.find_canonical_default_witness(call, &bounds, alloc)?
        };
        if let Some((witness_ty, witness_adt)) = default {
            let compatible = match req_inner_opt {
                Some(req_inner) => {
                    if self.is_ty_var(req_inner) {
                        self.unify(req_inner, witness_ty)?
                    } else {
                        ty_eq(self.ty, req_inner, witness_ty, alloc)
                    }
                }
                None => true,
            };
            if compatible {
                let final_req_ty = self.ty.shallow_resolve(req_ty);
                let pass = UsingPassMode::CanonicalDefault {
                    witness_adt,
                    by_ref: req_ref_mutbl.is_some(),
                };
                self.call_using_args.try_push((call, ord_u32, PatId(u32::MAX), pass, final_req_ty)).map_err(|r| table_alloc(r.why))?;
                return Ok(());
            }
        }

        self.missing_using_capability(call, param_name, req_ty);
        Ok(())
    }

    /// Checks whether active capability binding `cap` can satisfy `req_ty` either directly
    /// (exact match, borrow, reborrow) or via `#[blaze::provide]` (`Provide<C>::provide(&self)`).
    fn match_capability_for_call(
        &mut self,
        cap: ActiveCap,
        req_ty: Ty,
    ) -> Result<Option<(UsingPassMode, Option<(ItemKey, TyList)>)>, Stop> {
        if let Some(pass) = match_capability(self.ty, cap, req_ty, self.alloc) {
            return Ok(Some((pass, None)));
        }
        let Some(provide_trait) = self.lang(LangItem::Provide)? else {
            return Ok(None);
        };
        let Some(provide_assoc) = self.reads.assoc_item(provide_trait, Name::of("provide"))? else {
            return Ok(None);
        };
        let fn_key = provide_assoc.item;
        let req_ty = self.ty.shallow_resolve(req_ty);
        let cap_ty = self.ty.shallow_resolve(cap.ty);

        // 1. If `cap` is `&T` or `&mut T` (e.g. `using a: &Arena` or `with a = &arena`),
        //    check `T: Provide<req_ty>` and pass `&*cap` as `&self`.
        if let TyView::Ref(_, inner_cap) = self.ty.view(cap_ty) {
            let inner_cap = self.ty.shallow_resolve(inner_cap);
            let args = self.mk_list(&[inner_cap, req_ty])?;
            if self.goal_holds_certain(Goal::Trait { trait_: provide_trait, args })? {
                return Ok(Some((
                    UsingPassMode::Convert { fn_key, reborrow: true },
                    Some((provide_trait, args)),
                )));
            }
        }

        // 2. Owned `T` (e.g. `region tmp = Arena::new();` or `region h = Heap::new();`), or a
        //    direct `impl Provide<C> for &T`: check `cap_ty: Provide<req_ty>` and pass `&cap`.
        let args = self.mk_list(&[cap_ty, req_ty])?;
        if self.goal_holds_certain(Goal::Trait { trait_: provide_trait, args })? {
            return Ok(Some((
                UsingPassMode::Convert { fn_key, reborrow: false },
                Some((provide_trait, args)),
            )));
        }

        Ok(None)
    }

    /// Rejects passing an explicit shorter-lived local region (e.g. `a.grow_in(&tmp)`) or a
    /// value owned by a shorter-lived local region (e.g. `a.push(node_in_tmp)`) to a mutating
    /// call on a longer-lived non-primitive receiver.
    fn check_mut_call_arg_regions(
        &mut self,
        args: impl Iterator<Item = ExprId>,
        target: CallTarget,
        expr_region_ty: &[RegionTyId],
        active_regions: &ActiveRegions,
        local_region_stack: &[LexicalRegionId],
        region_env: &RegionEnv<'a>,
    ) -> Result<(), Stop> {
        let Some(recv_depth) = target.recv_scope_depth else {
            return Ok(());
        };
        if target.recv_is_primitive {
            return Ok(());
        }
        for arg_e in args {
            // 1. Explicit local region binding passed directly (`&tmp`, `&mut tmp`, `tmp`).
            let local = self.peel_local_expr(arg_e)?.and_then(|p| active_regions.local(p));
            if local.is_some_and(|ar| region_depth(Some(ar.id), local_region_stack) > recv_depth) {
                self.diag(
                    DiagCode::RegionEscape,
                    At::Expr(arg_e),
                    About::found(self.checked_expr_ty(arg_e)?),
                );
                continue;
            }
            // 2. Non-crossing value carrying a region strictly shorter-lived than the receiver.
            if self.can_mode_cross_locality(self.checked_expr_ty(arg_e)?)? {
                continue;
            }
            let arg_rty = *region_expr(expr_region_ty, arg_e)?;
            // The first scope below the receiver encloses all shorter-lived scopes.
            let escapes = match local_region_stack.get(recv_depth) {
                Some(&rid) => checked_escape(
                    region_env.analysis.escapes_to_target(arg_rty, rid, target.recv_scope_rid),
                )?,
                None => false,
            };
            if escapes {
                self.diag(
                    DiagCode::RegionEscape,
                    At::Expr(arg_e),
                    About::found(self.checked_expr_ty(arg_e)?),
                );
            }
        }
        Ok(())
    }

    fn resolve_call_capabilities(
        &mut self,
        call: ExprId,
        steps: &mut usize,
        target: CallTarget,
        explicit_empty_using: bool,
        ctx_frames: &[usize],
        ctx_bindings: &[ActiveCap],
        active_regions: &ActiveRegions,
        local_region_stack: &[LexicalRegionId],
        pat_closure_depth: &[u16],
        closure_captures: &mut [blaze_own::cap::Vec<(RegionTyId, Option<PatId>)>],
        closure_rcaps: &mut [RcapSet],
        region_env: &mut RegionEnv<'a>,
        scalar_rty: RegionTyId,
        alloc: Alloc<'a>,
    ) -> Result<(), Stop> {
        let Some(&(callee, using_tys)) = self.pending_using_calls.get(&call) else {
            return Ok(());
        };
        let Some(sig) = self.reads.fn_sig(callee)? else {
            return Ok(());
        };
        if sig.using_params.is_empty() {
            return Ok(());
        }

        let mut resolved_here = LinearGuard::new(HashMap::new(), |map| map.drop_with(alloc));
        with alloc = alloc { resolved_here.try_reserve(region_capacity(sig.using_params.len())?) }.map_err(table_alloc)?;
        // The receiver binding is fixed for the entire call. Resolve inferred types
        // separately for each parameter, since earlier parameters can unify them.
        let owner_binding = target.receiver_owner.and_then(|pat| {
            ctx_bindings.iter().rev().find(|cap| cap.pat == pat).copied()
        });

        // A scoped witness can alias a local region just like a concrete capability.
        // Both must outlive the receiver and be captured in every enclosing closure.
        let mut capture = |m: &mut Self, cap: ActiveCap, mode: FnMode| -> Result<bool, Stop> {
            let local = active_regions.local(cap.pat);
            if target.recv_is_mut && !target.recv_is_primitive
                && target.recv_scope_depth.zip(local).is_some_and(|(depth, ar)| {
                    region_depth(Some(ar.id), local_region_stack) > depth
                })
            {
                m.diag(DiagCode::RegionEscape, At::Expr(call), About::found(cap.ty));
                return Ok(false);
            }
            if mode == FnMode::Exec && !closure_captures.is_empty() {
                let depth = usize::from(*pat_closure_depth.get(cap.pat.ix())
                    .ok_or(CheckError::Malformed(Malformed::Pat(cap.pat)))?);
                let frames = closure_captures.len().saturating_sub(depth);
                *steps = region_capacity(steps.saturating_add(frames))?;
                if let Some(ar) = local {
                    let rty = region_env.analysis.region_ref(ar.id, scalar_rty, None);
                    for frame in closure_captures.iter_mut().skip(depth) {
                        with alloc = alloc { frame.try_push((rty, Some(ar.pat))) }.map_err(|r| table_alloc(r.why))?;
                    }
                }
                let class = m.classify_using_cap_class(cap.ty, local.is_some())?;
                for frame in closure_rcaps.iter_mut().skip(depth) {
                    frame.insert(ReachCap::direct(class)).map_err(|error| CheckError::Limit(Limit::Capability(error)))?;
                }
            }
            Ok(true)
        };

        for (ordinal, u) in sig.using_params.iter().enumerate() {
            let ord_u32 = crate::table_index(ordinal)?;
            if ord_u32 >= self.ty.list_len(using_tys) {
                return Err(CheckError::Malformed(Malformed::List {
                    column: "using_tys", start: ord_u32, len: 1,
                }).into());
            }
            let req_ty = self.ty.shallow_resolve(self.ty.list_get(using_tys, ord_u32));
            let req_is_mut = matches!(self.ty.view(req_ty), TyView::Ref(Mutbl::Mut, _));

            // Unified scoped behavioral trait instance resolution (Rules 1–4):
            // handles `using ord: O` / `using ord: &O` (where `O: OrdStrategy<T>`) and
            // `using ord: &dyn OrdStrategy<T>` before falling through to concrete capability lookup.
            let scoped_kind = self.classify_scoped_using_param(
                call,
                callee,
                &sig,
                u.param_index,
                u.name,
                req_ty,
                alloc,
            )?;
            if !matches!(scoped_kind, ScopedParamKind::Concrete) {
                self.resolve_scoped_trait_param(
                    call,
                    ord_u32,
                    u.name,
                    req_ty,
                    scoped_kind,
                    explicit_empty_using,
                    ctx_frames,
                    ctx_bindings,
                    &mut resolved_here,
                    &mut capture,
                    alloc,
                )?;
                continue;
            }

            let mut chosen: Option<(ActiveCap, UsingPassMode, Option<(ItemKey, TyList)>)> = None;
            let mut ambiguous = false;

            // G1: When the call's receiver is region-tagged (`a: T in r_owner`), bind any
            // compatible `using` capability directly from `r_owner`. This both disambiguates
            // coexisting regions (`r1`, `r2`) and prevents an inner shorter-lived `region tmp`
            // from hijacking mutations on an outer receiver (`a.push(...)` UAF).
            if let Some(owner_pat) = target.receiver_owner {
                let owner_cap = if owner_binding.is_some() {
                    owner_binding
                } else if let Some(r) = active_regions.by_pat(owner_pat)
                    .filter(|r| !explicit_empty_using || !r.is_caller)
                {
                    // A parameter can name a region without providing a capability.
                    // Under `using {}`, only a local provider may supply one.
                    let pat = self.body.pat(owner_pat)?;
                    let ty = self.checked_local_ty(owner_pat)?;
                    Some(ActiveCap {
                        pat: owner_pat,
                        name: r.name,
                        ty: self.ty.shallow_resolve(ty),
                        is_mut: bind_info(pat).is_some_and(|(_, m)| m),
                        origin: CapOrigin::Region,
                    })
                } else {
                    None
                };
                if let Some(cap) = owner_cap {
                    chosen = self.match_capability_for_call(cap, req_ty)?
                        .map(|(pass, provide_sel)| (cap, pass, provide_sel));
                }
            }

            // Otherwise search lexical frames from innermost outward.
            if chosen.is_none() {
                let mut fi = ctx_frames.len();
                while fi > 0 {
                    fi -= 1;
                    let start = *ctx_frames.get(fi).ok_or(CheckError::Limit(Limit::Frames))?;
                    let end = ctx_frames.get(fi + 1).copied().unwrap_or(ctx_bindings.len());
                    let frame = ctx_bindings.get(start..end).ok_or(CheckError::Limit(Limit::Frames))?;

                    let mut matched: Option<(ActiveCap, UsingPassMode, Option<(ItemKey, TyList)>)> =
                        None;
                    let mut match_count = 0usize;
                    let mut direct_matched: Option<(ActiveCap, UsingPassMode)> = None;
                    let mut direct_count = 0usize;
                    let mut name_matched: Option<(
                        ActiveCap,
                        UsingPassMode,
                        Option<(ItemKey, TyList)>,
                    )> = None;
                    let mut name_match_count = 0usize;

                    for &cap in frame {
                        if let Some((pass, provide_sel)) =
                            self.match_capability_for_call(cap, req_ty)?
                        {
                            matched = Some((cap, pass, provide_sel));
                            match_count += 1;
                            if provide_sel.is_none() {
                                direct_matched = Some((cap, pass));
                                direct_count += 1;
                            }
                            if cap.name == u.name {
                                name_matched = Some((cap, pass, provide_sel));
                                name_match_count += 1;
                            }
                        }
                    }

                    if match_count == 0 {
                        continue;
                    }
                    if match_count == 1 {
                        chosen = matched;
                    } else if direct_count == 1 {
                        chosen = direct_matched.map(|(c, p)| (c, p, None));
                    } else if name_match_count == 1 {
                        chosen = name_matched;
                    } else {
                        ambiguous = true;
                    }
                    break;
                }
            }

            if ambiguous {
                self.diag(
                    DiagCode::AmbiguousCapability,
                    At::Expr(call),
                    About::expected_named(req_ty, u.name),
                );
                continue;
            }

            let Some((cap, pass, provide_sel)) = chosen else {
                self.missing_using_capability(call, u.name, req_ty);
                continue;
            };

            let Some(mode) = self.check_capability_mode(call, cap, pass, req_is_mut)? else {
                return Ok(());
            };
            // Reject simultaneous overlapping `&mut` borrows of the same lexical binding.
            if resolved_here.get(&cap.pat).is_some_and(|&prev_mut| prev_mut || req_is_mut) {
                self.diag(
                    DiagCode::AmbiguousCapability,
                    At::Expr(call),
                    About::expected_named(req_ty, u.name),
                );
                continue;
            }
            if !capture(self, cap, mode)? {
                continue;
            }
            let _previous = with alloc = alloc { resolved_here.try_insert(cap.pat, req_is_mut) }
                .map_err(|r| table_alloc(r.why))?;
            if let Some((provide_trait, provide_args)) = provide_sel {
                self.projected.try_push((call, provide_trait, None, provide_args)).map_err(|r| table_alloc(r.why))?;
            }
            self.call_using_args.try_push((call, ord_u32, cap.pat, pass, req_ty)).map_err(|r| table_alloc(r.why))?;
        }
        Ok(())
    }

    fn propagate_call_return_region(
        &mut self,
        call: ExprId,
        receiver: Option<ExprId>,
        arg_list: &[ExprId],
        expr_region_ty: &[RegionTyId],
        expr_owner_region: &[Option<PatId>],
        active_regions: &ActiveRegions,
        region_env: &mut RegionEnv<'a>,
        scalar_rty: RegionTyId,
    ) -> Result<(RegionTyId, Option<PatId>), Stop> {
        let Some((callee, _)) = self.last_callee(call) else {
            return Ok((scalar_rty, None));
        };
        let Some(sig) = self.reads.fn_sig(callee)? else {
            return Ok((scalar_rty, None));
        };
        let Some(ret_r) = sig.return_region else {
            return Ok((scalar_rty, None));
        };
        region_capacity(sig.using_params.len().saturating_add(sig.param_regions.len()))?;

        // A using binding and explicit arguments can name the same result region.
        // Keep all dependencies and record the shortest-lived owner.
        let returned = |name: Name| name == ret_r || sig.return_regions.contains(&name);
        let mut matched = false;
        let mut sources = crate::scratch_vec::<RegionTyId>(self.alloc);
        let mut owner: Option<ActiveRegion> = None;
        let mut record_owner = |region: ActiveRegion| {
            // Local ids increase in lexical nesting order. Caller regions
            // always outlive locals, regardless of when aliases were added.
            if owner.map_or(true, |old| (!region.is_caller, region.id) > (!old.is_caller, old.id)) {
                owner = Some(region);
            }
        };
        for (ord, u) in sig.using_params.iter().enumerate() {
            if returned(u.name) {
                matched = true;
                let ord_u32 = crate::table_index(ord)?;
                if let Some(&(_, _, binding_pat, _, _)) = self
                    .call_using_args
                    .iter()
                    .rev()
                    .find(|&&(c, o, _, _, _)| c == call && o == ord_u32)
                {
                    if let Some(ar) = active_regions.by_pat(binding_pat) {
                        with alloc = self.alloc { sources.try_push(region_env.analysis.region_ref(ar.id, scalar_rty, None)) }
                            .map_err(|r| table_alloc(r.why))?;
                        record_owner(ar);
                    }
                }
            }
        }

        // A method can also declare `-> T in self` without annotating the receiver.
        let receiver_index = (sig.self_param && returned(Name::of("self"))).then_some(0u32);
        let inputs = sig.param_regions.iter().filter_map(|&(idx, name)| returned(name).then_some(idx));
        for input in inputs.chain(receiver_index) {
            matched = true;
            let arg = match receiver {
                Some(recv) if sig.self_param && input == 0 => Some(recv),
                Some(_) if sig.self_param => arg_list.get(self.param_to_source(call, idx(input - 1))).copied(),
                Some(_) | None => arg_list.get(self.param_to_source(call, idx(input))).copied(),
            };
            // Arity errors are diagnosed during call checking.
            let Some(arg) = arg else { continue };
            let rty = *region_expr(expr_region_ty, arg)?;
            if rty != scalar_rty {
                with alloc = self.alloc { sources.try_push(rty) }
                    .map_err(|r| table_alloc(r.why))?;
            }
            let explicit = (*region_expr(expr_owner_region, arg)?).and_then(|p| active_regions.by_pat(p));
            let direct = self.peel_local_expr(arg)?.and_then(|p| active_regions.by_pat(p));
            for region in [explicit, direct].into_iter().flatten() {
                if rty == scalar_rty || explicit.map_or(true, |r| r.id != region.id) {
                    with alloc = self.alloc { sources.try_push(region_env.analysis.region_ref(region.id, scalar_rty, None)) }
                        .map_err(|r| table_alloc(r.why))?;
                }
                record_owner(region);
            }
        }
        if matched {
            let result = match sources.as_slice() {
                [] => scalar_rty,
                [one] => *one,
                many => region_env.analysis.struct_ty(None, many),
            };
            return Ok((result, owner.map(|region| region.pat)));
        }

        // Case 3: direct match by region name in active regions (e.g. caller region with same name).
        if let Some(ar) = active_regions.named(ret_r) {
            let rty = region_env.analysis.region_ref(ar.id, scalar_rty, None);
            return Ok((rty, Some(ar.pat)));
        }

        Ok((scalar_rty, None))
    }

    fn peel_local_expr(&self, mut e: ExprId) -> Result<Option<PatId>, Stop> {
        for _ in 0..self.body.exprs.len().min(MAX_STEPS) {
            let expr = self.body.expr(e)?;
            if let Expr::Local(p) = expr {
                return Ok(Some(p));
            }
            if let Expr::Paren(inner) | Expr::Ref { operand: inner, .. } = expr {
                e = inner;
            } else {
                return Ok(None);
            }
        }
        Err(CheckError::Limit(Limit::Steps).into())
    }

    /// Resolves a callee's built-in lattice `return_region` (`'program`, `'module`, `'actor`,
    /// `'self`), skipping names that bind to one of the callee's own `using` parameters.
    fn callee_builtin_return_tier(
        &mut self,
        call: ExprId,
        current_module: ModuleScopeId,
        current_actor: ActorScopeId,
    ) -> Result<Option<RegionTier>, Stop> {
        let Some((callee, _)) = self.last_callee(call) else {
            return Ok(None);
        };
        let Some(sig) = self.reads.fn_sig(callee)? else {
            return Ok(None);
        };
        let Some(ret_r) = sig.return_region else {
            return Ok(None);
        };
        if sig.using_params.iter().any(|u| u.name == ret_r) {
            return Ok(None);
        }
        Ok(resolve_builtin_region_tier(ret_r, current_module, current_actor))
    }

    /// Determines the lattice target tier for an assignment LHS:
    /// - Static global (`Expr::Path`) targets [`RegionTier::Program`], preventing `'module` or
    ///   `'actor` values from escaping into process globals.
    /// - Annotated local targets its declared [`RegionTier`].
    /// - Unannotated local receiving a `'self` value targets `Actor(current_actor)` so `'self`
    ///   cannot escape its owning struct via assignment.
    fn assign_target_tier(
        &self,
        base: Expr,
        pat_region_tier: &[TierProvenance],
        rhs_tier: TierProvenance,
        current_actor: ActorScopeId,
    ) -> Result<Option<RegionTier>, CheckError> {
        if let Expr::Path(_) = base {
            return Ok(Some(RegionTier::Program));
        }
        let Expr::Local(p) = base else { return Ok(None) };
        let pat_tier = pat_region_tier.get(p.ix()).ok_or(CheckError::Malformed(Malformed::Pat(p)))?;
        Ok(pat_tier.as_target_tier().or_else(|| rhs_tier.has_self_owner().then_some(RegionTier::Actor(current_actor))))
    }
    /// Propagates `(rty, owner, rcaps, tier)` into every non-crossing `Pat::Bind` reachable inside
    /// `root` (covering destructuring `let (a, b) = ...`, `match ... { Some(x) => ... }`, `if let`).
    fn propagate_pat_region(
        &mut self,
        root: PatId,
        rty: RegionTyId,
        owner: Option<PatId>,
        rcaps: RcapSet,
        tier: TierProvenance,
        scalar_rty: RegionTyId,
        pat_region_ty: &mut [RegionTyId],
        pat_owner_region: &mut [Option<PatId>],
        pat_rcaps: &mut [RcapSet],
        pat_region_tier: &mut [TierProvenance],
    ) -> Result<(), Stop> {
        self.walk_region_pattern(root, |m, p| {
            if let Pat::Bind { .. } = m.body.pat(p)? {
                let crosses = p != root && m.can_mode_cross_locality(m.checked_local_ty(p)?)?;
                if crosses {
                    *pat_region_ty.get_mut(p.ix()).ok_or(CheckError::Malformed(Malformed::Pat(p)))? = scalar_rty;
                    *pat_region_tier.get_mut(p.ix()).ok_or(CheckError::Malformed(Malformed::Pat(p)))? = TierProvenance::Unconstrained;
                } else {
                    *pat_region_ty.get_mut(p.ix()).ok_or(CheckError::Malformed(Malformed::Pat(p)))? = rty;
                    *pat_owner_region.get_mut(p.ix()).ok_or(CheckError::Malformed(Malformed::Pat(p)))? = owner;
                    *pat_rcaps.get_mut(p.ix()).ok_or(CheckError::Malformed(Malformed::Pat(p)))? = rcaps;
                    *pat_region_tier.get_mut(p.ix()).ok_or(CheckError::Malformed(Malformed::Pat(p)))? = tier;
                    if let Some(owner_pat) = owner {
                        m.local_region_owners.try_push((p, owner_pat)).map_err(|r| table_alloc(r.why))?;
                    }
                }
            }
            Ok(())
        })
    }

    fn record_pat_decl_info(
        &mut self,
        root: PatId,
        reg: Option<LexicalRegionId>,
        closure_depth: u16,
        out_reg: &mut [Option<LexicalRegionId>],
        out_depth: &mut [u16],
    ) -> Result<(), Stop> {
        self.walk_region_pattern(root, |_, p| {
            *out_reg.get_mut(p.ix()).ok_or(CheckError::Malformed(Malformed::Pat(p)))? = reg;
            *out_depth.get_mut(p.ix()).ok_or(CheckError::Malformed(Malformed::Pat(p)))? = closure_depth;
            Ok(())
        })
    }

    /// Declarations and provenance must reach exactly the same bindings, even for wide patterns.
    fn walk_region_pattern(
        &mut self,
        root: PatId,
        mut visit: impl FnMut(&mut Self, PatId) -> Result<(), Stop>,
    ) -> Result<(), Stop> {
        let mut stack = crate::scratch_vec::<PatId>(self.alloc);
        let mut p = root;
        region_capacity(self.body.pat_lists.len())?;
        region_capacity(self.body.field_pats.len())?;
        for _ in 0..MAX_STEPS {
            self.pat_children(p, &mut stack)?;
            region_capacity(stack.len())?;
            visit(self, p)?;
            let Some(next) = stack.pop() else { return Ok(()) };
            p = next;
        }
        Err(CheckError::Limit(Limit::Steps).into())
    }
}

#[cfg(test)]
mod tests {
    use blaze_ty::effect_ty::{CapClassId, CapClassifier, CapClassifierError, RcapSet, ReachCap};

    use super::{check_actor_spawn_rcaps, check_container_rcaps};
    use crate::body::IntSuffix;
    use crate::diag::DiagCode;
    use crate::fixture::{Bb, Fx};
    use crate::ids::{FloatTy, ItemKey, LangItem, Mutbl, Name, PathIdx, ScopeId, UintTy};
    use crate::infer::InferCtx;
    use crate::portable::{PNode, PTy, PTys};
    use crate::world::{
        Adt, AssocItem, AssocParent, ClosureFacts, ConstHolds, ConstParams, Def, Fetch, FnSig,
        Hidden, ImplHeader, Needs, Predicates, Seal, Shape, TraitDef, TypeAttrs, UsingParam,
    };
    use crate::{Outcome, check};

    fn run_check(
        fx: &impl crate::world::World,
        bb: &Bb,
        owner: ItemKey,
        root: crate::ids::ExprId,
    ) -> crate::Checked<'static> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = InferCtx::new_in(alloc);
        match check(&bb.view(owner, root), fx, &mut cx, &Needs::new_in(alloc), alloc) {
            Ok(Outcome::Done(c)) => c,
            Ok(Outcome::Need(n)) => panic!("world missed {:?}", n.questions),
            Err(e) => panic!("check error: {e:?}"),
        }
    }

    #[test]
    fn region_walks_reach_wide_bindings_and_refuse_incomplete_supertraits() -> Result<(), crate::Stop> {
        use crate::machine::{Machine, Plant};
        use crate::world::Reads;
        use crate::{CheckError, Limit, Stop};

        let alloc = blaze_own::testing::heap().alloc();
        let mut fx = Fx::new();
        let copy = fx.tr("Copy", 1, [].into(), &[]);
        fx.lang(LangItem::Copy, copy);
        let param = fx.param(0);
        let mut root = copy;
        for i in 0..64 {
            let name = blaze_own::format_in!(alloc, "Wrapper{i}");
            let sup = fx.bound(root, &[param]);
            root = fx.tr(&name, 1, [sup].into(), &[]);
        }
        fx.finish();
        let mut b = Bb::new();
        let mut fields = blaze_own::Vec::new_in(alloc);
        for _ in 0..130 {
            fields.push(b.bind("binding"));
        }
        let pat = b.tuple_pat(fields.as_slice());
        let e = b.bool();
        let mut cx = InferCtx::new_in(alloc);
        let reads = Reads::new_in(&fx, alloc);
        let mut m = Machine::new_in(b.view(ItemKey(42), e), reads, &mut cx, Plant::None, alloc)?;
        let mut work = crate::scratch_vec(alloc);
        m.push_expr_children(e, crate::body::Expr::OutRef { operand: e }, &mut work)?;
        assert!(matches!(work.as_slice(), [super::Action::EnterExpr(child)] if *child == e));
        let mut depths = [0; 131];
        let mut scopes = [None; 131];
        m.record_pat_decl_info(pat, None, 1, &mut scopes, &mut depths)?;
        assert_eq!(depths, [1; 131]);
        assert_eq!(
            m.is_intrinsic_or_coherent_trait(root),
            Err(Stop::Error(CheckError::Limit(Limit::Supertraits)))
        );
        Ok(())
    }

    #[test]
    fn leaving_a_region_restores_shadowed_names_and_local_owners() -> Result<(), crate::CheckError> {
        use super::{ActiveRegion, ActiveRegions, LexicalRegionId, PatId};

        let alloc = blaze_own::testing::heap().alloc();
        let mut regions = crate::zir::Guarded::new(with alloc = alloc { ActiveRegions::new(1) }?, alloc);
        let name = Name::of("arena");
        let outer = ActiveRegion { name, id: LexicalRegionId::new(1), pat: PatId(0), is_caller: false };
        with alloc = alloc { regions.value_mut().push(outer) }?;
        let mark = regions.stack.len();
        let inner = ActiveRegion { name, id: LexicalRegionId::new(2), pat: PatId(1), is_caller: false };
        with alloc = alloc { regions.value_mut().push(inner) }?;
        with alloc = alloc { regions.value_mut().push(ActiveRegion { name: Name::of("alias"), is_caller: true, ..outer }) }?;
        assert_eq!(regions.named(name).map(|r| r.id), Some(inner.id));
        assert!(regions.by_pat(outer.pat).is_some_and(|r| r.is_caller));
        assert_eq!(regions.local(outer.pat).map(|r| r.id), Some(outer.id));
        regions.value_mut().truncate(mark)?;
        assert_eq!(regions.named(name).map(|r| r.id), Some(outer.id));
        assert!(regions.by_pat(outer.pat).is_some_and(|r| !r.is_caller));
        assert!(regions.named(Name::of("alias")).is_none());
        assert!(regions.local(inner.pat).is_none());
        Ok(())
    }

    #[test]
    fn pod_scalar_and_tuple_cross_out_of_region_while_opaque_and_linear_escape_is_rejected() {
        let mut fx = Fx::new();
        let sized = fx.tr("Sized", 1, [].into(), &[]);
        let copy = fx.tr("Copy", 1, [].into(), &[]);
        fx.lang(LangItem::Sized, sized);
        fx.lang(LangItem::Copy, copy);

        let u32_ = fx.u32();
        let f64_ = fx.ty(PNode::Float(FloatTy::F64));
        let pair_ty = fx.tuple(&[u32_, f64_]);
        fx.imp("impl Copy for u32", 0, u32_, Some((copy, &[])), &[], [].into());
        fx.imp("impl Copy for f64", 0, f64_, Some((copy, &[])), &[], [].into());

        let arena = fx.strukt("Arena", 0, &[]);
        let arena_ty = fx.adt(arena, &[]);
        let _mk_arena = fx.func("mk_arena", 0, &[], arena_ty, [].into());

        // Verified `#[blaze::pod]` struct `Point { x: u32, y: u32 }`.
        let point = fx.strukt("Point", 0, &[("x", u32_), ("y", u32_)]);
        fx.set_attrs(point, TypeAttrs(TypeAttrs::POD | TypeAttrs::REPR_C));
        let point_ty = fx.adt(point, &[]);
        let _mk_point = fx.func("mk_point", 0, &[], point_ty, [].into());

        // Integer-backed opaque handle `#[blaze::handle] struct Fd { raw: u32 }`.
        let fd = fx.strukt("Fd", 0, &[("raw", u32_)]);
        fx.set_attrs(fd, TypeAttrs(TypeAttrs::HANDLE));
        let fd_ty = fx.adt(fd, &[]);
        let _mk_fd = fx.func("mk_fd", 0, &[], fd_ty, [].into());

        // Unmarked nominal opaque handle `struct SlotId { raw: u32 }`.
        let slot_id = fx.strukt("SlotId", 0, &[("raw", u32_)]);
        let slot_ty = fx.adt(slot_id, &[]);
        let _mk_slot = fx.func("mk_slot", 0, &[], slot_ty, [].into());

        // Linear / immovable resource `#[blaze::immovable] struct LinearRes { id: u32 }`.
        let linear_res = fx.strukt("LinearRes", 0, &[("id", u32_)]);
        fx.set_attrs(linear_res, TypeAttrs(TypeAttrs::IMMOVABLE));
        let linear_ty = fx.adt(linear_res, &[]);
        let _mk_linear = fx.func("mk_linear", 0, &[], linear_ty, [].into());

        let f_u32 = fx.func("ret_u32_in_tmp", 0, &[], u32_, [].into());
        let f_pair = fx.func("ret_pair_in_tmp", 0, &[], pair_ty, [].into());
        let f_pod = fx.func("ret_pod_in_tmp", 0, &[], point_ty, [].into());
        let f_fd = fx.func("ret_fd_in_tmp", 0, &[], fd_ty, [].into());
        let f_slot = fx.func("ret_slot_in_tmp", 0, &[], slot_ty, [].into());
        let f_lin = fx.func("ret_linear_in_tmp", 0, &[], linear_ty, [].into());
        fx.finish();

        // 1. POD `u32` tagged `in tmp` automatically mode-crosses out of `region tmp` -> 0 diags.
        {
            let mut bb = Bb::new();
            let tmp = bb.bind("tmp");
            let c = bb.path(&["mk_arena"]);
            let i = bb.call(c, &[]);
            let s_tmp = bb.let_(tmp, None, i);
            bb.mark_region(s_tmp);

            let x = bb.bind("x");
            bb.pat_in_region(x, "tmp");
            let val = bb.int(Some(IntSuffix::Uint(UintTy::U32)));
            let sx = bb.let_(x, None, val);
            let tail = bb.local(x);
            let root = bb.block(&[s_tmp, sx], Some(tail));

            let checked = run_check(&fx, &bb, f_u32, root);
            assert!(checked.diags.is_empty(), "POD u32 must mode-cross out of region tmp: {:?}", checked.diags);
        }

        // 2. POD tuple `(u32, f64)` tagged `in tmp` mode-crosses out of `region tmp` -> 0 diags.
        {
            let mut bb = Bb::new();
            let tmp = bb.bind("tmp");
            let c = bb.path(&["mk_arena"]);
            let i = bb.call(c, &[]);
            let s_tmp = bb.let_(tmp, None, i);
            bb.mark_region(s_tmp);

            let p = bb.bind("p");
            bb.pat_in_region(p, "tmp");
            let a = bb.int(Some(IntSuffix::Uint(UintTy::U32)));
            let b = bb.float(Some(FloatTy::F64));
            let tup = bb.tuple(&[a, b]);
            let sp = bb.let_(p, None, tup);
            let tail = bb.local(p);
            let root = bb.block(&[s_tmp, sp], Some(tail));

            let checked = run_check(&fx, &bb, f_pair, root);
            assert!(checked.diags.is_empty(), "POD tuple (u32, f64) must mode-cross out of region tmp: {:?}", checked.diags);
        }

        // 3. Verified `#[blaze::pod]` struct `Point` tagged `in tmp` mode-crosses -> 0 diags.
        {
            let mut bb = Bb::new();
            let tmp = bb.bind("tmp");
            let c = bb.path(&["mk_arena"]);
            let i = bb.call(c, &[]);
            let s_tmp = bb.let_(tmp, None, i);
            bb.mark_region(s_tmp);

            let pt = bb.bind("pt");
            bb.pat_in_region(pt, "tmp");
            let mp = bb.path(&["mk_point"]);
            let ip = bb.call(mp, &[]);
            let spt = bb.let_(pt, None, ip);
            let tail = bb.local(pt);
            let root = bb.block(&[s_tmp, spt], Some(tail));

            let checked = run_check(&fx, &bb, f_pod, root);
            assert!(checked.diags.is_empty(), "#[blaze::pod] Point must mode-cross out of region tmp: {:?}", checked.diags);
        }

        // 4. Opaque `#[blaze::handle] struct Fd(u32)` tagged `in tmp` MUST be rejected!
        {
            let mut bb = Bb::new();
            let tmp = bb.bind("tmp");
            let c = bb.path(&["mk_arena"]);
            let i = bb.call(c, &[]);
            let s_tmp = bb.let_(tmp, None, i);
            bb.mark_region(s_tmp);

            let h = bb.bind("fd");
            bb.pat_in_region(h, "tmp");
            let mf = bb.path(&["mk_fd"]);
            let init = bb.call(mf, &[]);
            let sh = bb.let_(h, None, init);
            let tail = bb.local(h);
            let root = bb.block(&[s_tmp, sh], Some(tail));

            let checked = run_check(&fx, &bb, f_fd, root);
            assert!(
                checked.diags.iter().any(|d| d.code == DiagCode::RegionEscape),
                "opaque handle Fd(u32) must NOT escape region tmp: {:?}",
                checked.diags
            );
        }

        // 5. Unmarked nominal opaque `SlotId(u32)` tagged `in tmp` MUST be rejected!
        {
            let mut bb = Bb::new();
            let tmp = bb.bind("tmp");
            let c = bb.path(&["mk_arena"]);
            let i = bb.call(c, &[]);
            let s_tmp = bb.let_(tmp, None, i);
            bb.mark_region(s_tmp);

            let h = bb.bind("slot");
            bb.pat_in_region(h, "tmp");
            let ms = bb.path(&["mk_slot"]);
            let init = bb.call(ms, &[]);
            let sh = bb.let_(h, None, init);
            let tail = bb.local(h);
            let root = bb.block(&[s_tmp, sh], Some(tail));

            let checked = run_check(&fx, &bb, f_slot, root);
            assert!(
                checked.diags.iter().any(|d| d.code == DiagCode::RegionEscape),
                "opaque SlotId(u32) must NOT escape region tmp: {:?}",
                checked.diags
            );
        }

        // 6. `#[blaze::immovable]` linear resource tagged `in tmp` MUST be rejected!
        {
            let mut bb = Bb::new();
            let tmp = bb.bind("tmp");
            let c = bb.path(&["mk_arena"]);
            let i = bb.call(c, &[]);
            let s_tmp = bb.let_(tmp, None, i);
            bb.mark_region(s_tmp);

            let lin = bb.bind("lin");
            bb.pat_in_region(lin, "tmp");
            let ml = bb.path(&["mk_linear"]);
            let init = bb.call(ml, &[]);
            let sl = bb.let_(lin, None, init);
            let tail = bb.local(lin);
            let root = bb.block(&[s_tmp, sl], Some(tail));

            let checked = run_check(&fx, &bb, f_lin, root);
            assert!(
                checked.diags.iter().any(|d| d.code == DiagCode::RegionEscape),
                "linear resource must NOT escape region tmp: {:?}",
                checked.diags
            );
        }
    }

    #[test]
    fn rcap_actor_spawn_boundary_propagates_through_container_and_enforces_classifier() -> Result<(), CapClassifierError> {
        // 1. Direct Capless reach-capability helper verification.
        let mut portable_caps = RcapSet::EMPTY;
        assert_eq!(portable_caps.insert(ReachCap::direct(CapClassId::Alloc)), Ok(()));
        assert_eq!(portable_caps.insert(ReachCap::direct(CapClassId::IoNet)), Ok(()));
        let container_ok =
            check_container_rcaps(&portable_caps, 11, &CapClassifier::ACTOR_SPAWN_SAFE)?;
        assert_eq!(check_actor_spawn_rcaps(&container_ok), Ok(()));

        let local_caps = RcapSet::single(ReachCap::direct(CapClassId::LocalRegion));
        assert_eq!(
            check_container_rcaps(&local_caps, 12, &CapClassifier::ACTOR_SPAWN_SAFE),
            Err(CapClassifierError::DisallowedCapability {
                cap: ReachCap::through_container(12, CapClassId::LocalRegion),
                classifier: CapClassifier::ACTOR_SPAWN_SAFE,
            })
        );

        let non_portable_caps = RcapSet::single(ReachCap::direct(CapClassId::NonPortable));
        assert_eq!(
            check_actor_spawn_rcaps(&non_portable_caps),
            Err(CapClassifierError::DisallowedCapability {
                cap: ReachCap::direct(CapClassId::NonPortable),
                classifier: CapClassifier::ACTOR_SPAWN_SAFE,
            })
        );

        // 2. End-to-end body check: closure capturing `region tmp` wrapped in a generic tuple
        //    container passed to `actors.spawn(...)` is rejected with `RegionEscape`, while a
        //    closure capturing portable `using alloc: Alloc` passes cleanly.
        let mut fx = Fx::new();
        let sized = fx.tr("Sized", 1, [].into(), &[]);
        let copy = fx.tr("Copy", 1, [].into(), &[]);
        let fn_once = fx.tr("FnOnce", 2, [].into(), &[]);
        let fn_mut = fx.tr("FnMut", 2, [].into(), &[]);
        let fn_ = fx.tr("Fn", 2, [].into(), &[]);
        fx.lang(LangItem::Sized, sized);
        fx.lang(LangItem::Copy, copy);
        fx.lang(LangItem::FnOnce, fn_once);
        fx.lang(LangItem::FnMut, fn_mut);
        fx.lang(LangItem::Fn, fn_);

        let unit = fx.unit();
        let p0 = fx.param(0);
        let arena = fx.strukt("Arena", 0, &[]);
        let arena_ty = fx.adt(arena, &[]);
        let r_arena = fx.r(Mutbl::Not, arena_ty);
        let _mk_arena = fx.func("mk_arena", 0, &[], arena_ty, [].into());

        let alloc_adt = fx.strukt("Alloc", 0, &[]);
        let alloc_ty = fx.adt(alloc_adt, &[]);
        fx.imp("impl Copy for Alloc", 0, alloc_ty, Some((copy, &[])), &[], [].into());

        let use_arena = fx.func("use_arena", 0, &[r_arena], unit, [].into());
        fx.set_using_params(
            use_arena,
            &[UsingParam { name: Name::of("alloc"), param_index: 0, mutbl: Mutbl::Not }],
        );
        let use_alloc = fx.func("use_alloc", 0, &[alloc_ty], unit, [].into());
        fx.set_using_params(
            use_alloc,
            &[UsingParam { name: Name::of("alloc"), param_index: 0, mutbl: Mutbl::Not }],
        );

        let actors = fx.strukt("Actors", 0, &[]);
        let actors_ty = fx.adt(actors, &[]);
        let r_actors = fx.r(Mutbl::Not, actors_ty);
        let actors_imp = fx.imp("impl Actors", 0, actors_ty, None, &[], [].into());
        let _spawn_fn =
            fx.impl_fn_own(actors_imp, "spawn", true, 1, &[r_actors, p0], unit, [].into());

        let f_bad_spawn = fx.func("spawn_local_region", 0, &[r_actors], unit, [].into());
        let f_ok_spawn = fx.func("spawn_portable_alloc", 0, &[r_actors, alloc_ty], unit, [].into());
        fx.set_using_params(
            f_ok_spawn,
            &[UsingParam { name: Name::of("alloc"), param_index: 1, mutbl: Mutbl::Not }],
        );
        fx.finish();

        // Case A: closure captures local `region tmp`, placed in tuple container, passed to `actors.spawn`.
        {
            let mut bb = Bb::new();
            let actors_p = bb.param("actors");

            let tmp = bb.bind("tmp");
            let ma = bb.path(&["mk_arena"]);
            let ia = bb.call(ma, &[]);
            let s_tmp = bb.let_(tmp, None, ia);
            bb.mark_region(s_tmp);

            let ua = bb.path(&["use_arena"]);
            let call_ua = bb.call(ua, &[]);
            let cl = bb.closure(&[], call_ua);
            let boxed = bb.tuple(&[cl]);
            let box_pat = bb.bind("boxed");
            let s_box = bb.let_(box_pat, None, boxed);

            let a_use = bb.local(actors_p);
            let b_use = bb.local(box_pat);
            let sp_call = bb.method(a_use, "spawn", &[b_use]);
            let root = bb.block(&[s_tmp, s_box], Some(sp_call));

            let checked = run_check(&fx, &bb, f_bad_spawn, root);
            assert!(
                checked.diags.iter().any(|d| d.code == DiagCode::RegionEscape),
                "spawning container holding LocalRegion-capturing closure must emit RegionEscape: {:?}",
                checked.diags
            );
        }

        // Case B: closure captures portable `using alloc: Alloc`, placed in tuple container, passed to `actors.spawn`.
        {
            let mut bb = Bb::new();
            let actors_p = bb.param("actors");
            let _alloc_p = bb.param("alloc");

            let ua = bb.path(&["use_alloc"]);
            let call_ua = bb.call(ua, &[]);
            let cl = bb.closure(&[], call_ua);
            let boxed = bb.tuple(&[cl]);
            let box_pat = bb.bind("boxed");
            let s_box = bb.let_(box_pat, None, boxed);

            let a_use = bb.local(actors_p);
            let b_use = bb.local(box_pat);
            let sp_call = bb.method(a_use, "spawn", &[b_use]);
            let root = bb.block(&[s_box], Some(sp_call));

            let checked = run_check(&fx, &bb, f_ok_spawn, root);
            assert!(
                checked.diags.is_empty(),
                "spawning container holding portable Alloc-capturing closure must pass: {:?}",
                checked.diags
            );
        }
        Ok(())
    }

    #[test]
    fn unified_region_lattice_refuses_module_to_program_and_actor_to_module_escapes() {
        use crate::diag::Because;

        let mut fx = Fx::new();
        let sized = fx.tr("Sized", 1, [].into(), &[]);
        fx.lang(LangItem::Sized, sized);

        let u32_ = fx.u32();
        let sym = fx.strukt("ModuleSym", 0, &[("addr", u32_)]);
        fx.set_attrs(sym, TypeAttrs(TypeAttrs::HANDLE));
        let sym_ty = fx.adt(sym, &[]);
        let _mk_sym = fx.func("mk_sym", 0, &[], sym_ty, [].into());

        // `fn leak_to_program() -> ModuleSym in 'program`
        let f_mod_to_prog = fx.func("leak_to_program", 0, &[], sym_ty, [].into());
        fx.set_return_region(f_mod_to_prog, "'program");

        // `fn valid_prog_to_mod() -> ModuleSym in 'module`
        let f_prog_to_mod = fx.func("valid_prog_to_mod", 0, &[], sym_ty, [].into());
        fx.set_return_region(f_prog_to_mod, "'module");

        // `fn leak_actor_to_mod() -> ModuleSym in 'module`
        let f_actor_to_mod = fx.func("leak_actor_to_mod", 0, &[], sym_ty, [].into());
        fx.set_return_region(f_actor_to_mod, "'module");

        // `fn load_module_sym() -> ModuleSym in 'module`
        let f_load_mod = fx.func("load_module_sym", 0, &[], sym_ty, [].into());
        fx.set_return_region(f_load_mod, "'module");

        // `fn leak_via_call() -> ModuleSym in 'program { load_module_sym() }`
        let f_leak_call = fx.func("leak_via_call", 0, &[], sym_ty, [].into());
        fx.set_return_region(f_leak_call, "'program");

        // `Actors::spawn` + closure capturing `'actor` handle.
        let fn_once = fx.tr("FnOnce", 2, [].into(), &[]);
        let fn_mut = fx.tr("FnMut", 2, [].into(), &[]);
        let fn_ = fx.tr("Fn", 2, [].into(), &[]);
        fx.lang(LangItem::FnOnce, fn_once);
        fx.lang(LangItem::FnMut, fn_mut);
        fx.lang(LangItem::Fn, fn_);
        let unit = fx.unit();
        let p0 = fx.param(0);
        let actors = fx.strukt("Actors", 0, &[]);
        let actors_ty = fx.adt(actors, &[]);
        let r_actors = fx.r(Mutbl::Not, actors_ty);
        let actors_imp = fx.imp("impl Actors", 0, actors_ty, None, &[], [].into());
        let _spawn_fn =
            fx.impl_fn_own(actors_imp, "spawn", true, 1, &[r_actors, p0], unit, [].into());
        let _consume_sym = fx.func("consume_sym", 0, &[sym_ty], unit, [].into());
        let f_spawn_actor_ref = fx.func("spawn_actor_ref", 0, &[r_actors], unit, [].into());

        // `fn leak_self() -> ModuleSym`
        let f_self_escape = fx.func("leak_self", 0, &[], sym_ty, [].into());
        let f_assign = fx.func("assign", 0, &[], unit, [].into());
        fx.finish();

        // A projected or parenthesized assignment still writes to the annotated binding.
        {
            let mut bb = Bb::new();
            let dst = bb.bind_mut("dst");
            bb.pat_in_region(dst, "'program");
            let make = bb.path(&["mk_sym"]);
            let init = bb.call(make, &[]);
            let decl = bb.let_(dst, None, init);
            let mut lhs = bb.local(dst);
            for _ in 0..33 {
                lhs = bb.e(crate::body::Expr::Paren(lhs));
            }
            let load = bb.path(&["load_module_sym"]);
            let rhs = bb.call(load, &[]);
            let assign = bb.assign_expr(lhs, rhs);
            let root = bb.block(&[decl], Some(assign));
            let checked = run_check(&fx, &bb, f_assign, root);
            assert!(checked.diags.iter().any(|d| d.code == DiagCode::RegionEscape), "{:?}", checked.diags);
        }

        // 1. Returning `'module` handle as `'program` MUST be rejected with actionable diagnostic.
        {
            let mut bb = Bb::new();
            let s = bb.bind("sym");
            bb.pat_in_region(s, "'module");
            let mk = bb.path(&["mk_sym"]);
            let call = bb.call(mk, &[]);
            let st = bb.let_(s, None, call);
            let tail = bb.local(s);
            let root = bb.block(&[st], Some(tail));

            let checked = run_check(&fx, &bb, f_mod_to_prog, root);
            assert!(
                checked.diags.iter().any(|d| {
                    d.code == DiagCode::RegionEscape
                        && matches!(
                            d.because,
                            Some(Because::Reference { rule: "region-lattice", says })
                                if says.contains("'module") && says.contains("'program")
                        )
                }),
                "escaping 'module into 'program must emit RegionEscape with region-lattice message: {:?}",
                checked.diags
            );
        }

        // 2. Returning `'program` handle as `'module` is ALLOWED (`'program > 'module`).
        {
            let mut bb = Bb::new();
            let s = bb.bind("sym");
            bb.pat_in_region(s, "'program");
            let mk = bb.path(&["mk_sym"]);
            let call = bb.call(mk, &[]);
            let st = bb.let_(s, None, call);
            let tail = bb.local(s);
            let root = bb.block(&[st], Some(tail));

            let checked = run_check(&fx, &bb, f_prog_to_mod, root);
            assert!(
                checked.diags.is_empty(),
                "'program handle returned into 'module must pass: {:?}",
                checked.diags
            );
        }

        // 3. Returning `'actor` handle into `'module` is REJECTED (`'actor < 'module`).
        {
            let mut bb = Bb::new();
            let s = bb.bind("sym");
            bb.pat_in_region(s, "'actor");
            let mk = bb.path(&["mk_sym"]);
            let call = bb.call(mk, &[]);
            let st = bb.let_(s, None, call);
            let tail = bb.local(s);
            let root = bb.block(&[st], Some(tail));

            let checked = run_check(&fx, &bb, f_actor_to_mod, root);
            assert!(
                checked.diags.iter().any(|d| d.code == DiagCode::RegionEscape),
                "escaping 'actor into 'module must emit RegionEscape: {:?}",
                checked.diags
            );
        }

        // 4. Returning `'self` handle out of a function is REJECTED.
        {
            let mut bb = Bb::new();
            let s = bb.bind("sym");
            bb.pat_in_region(s, "'self");
            let mk = bb.path(&["mk_sym"]);
            let call = bb.call(mk, &[]);
            let st = bb.let_(s, None, call);
            let tail = bb.local(s);
            let root = bb.block(&[st], Some(tail));

            let checked = run_check(&fx, &bb, f_self_escape, root);
            assert!(
                checked.diags.iter().any(|d| d.code == DiagCode::RegionEscape),
                "escaping 'self out of owning struct/fn must emit RegionEscape: {:?}",
                checked.diags
            );
        }

        // 5. Returning callee result `load_module_sym() -> ModuleSym in 'module` from
        //    `-> ModuleSym in 'program` MUST be rejected with region-lattice diagnostic.
        {
            let mut bb = Bb::new();
            let f = bb.path(&["load_module_sym"]);
            let call = bb.call(f, &[]);
            let root = bb.block(&[], Some(call));

            let checked = run_check(&fx, &bb, f_leak_call, root);
            assert!(
                checked.diags.iter().any(|d| {
                    d.code == DiagCode::RegionEscape
                        && matches!(
                            d.because,
                            Some(Because::Reference { rule: "region-lattice", says })
                                if says.contains("'module") && says.contains("'program")
                        )
                }),
                "returning 'module callee result into 'program must emit RegionEscape: {:?}",
                checked.diags
            );
        }

        // 6. Closure capturing an `'actor`-scoped handle passed to `actors.spawn(...)` MUST be rejected!
        {
            let mut bb = Bb::new();
            let actors_p = bb.param("actors");
            let h = bb.bind("actor_sym");
            bb.pat_in_region(h, "'actor");
            let mk = bb.path(&["mk_sym"]);
            let init = bb.call(mk, &[]);
            let sh = bb.let_(h, None, init);

            let cons = bb.path(&["consume_sym"]);
            let h_use = bb.local(h);
            let body_call = bb.call(cons, &[h_use]);
            let cl = bb.closure(&[], body_call);

            let a_use = bb.local(actors_p);
            let sp = bb.method(a_use, "spawn", &[cl]);
            let root = bb.block(&[sh], Some(sp));

            let checked = run_check(&fx, &bb, f_spawn_actor_ref, root);
            assert!(
                checked.diags.iter().any(|d| d.code == DiagCode::RegionEscape),
                "spawning closure capturing 'actor handle must emit RegionEscape: {:?}",
                checked.diags
            );
        }
    }

    #[test]
    fn capability_equality_respects_the_object_lifetime() {
        use crate::ty::Ty;
        use blaze_ty::{List, Region};

        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = InferCtx::new_in(alloc);
        let tys = &mut cx.terms.cx.tys;
        let param = tys.re_early_param(0);
        let a = Ty(tys.dynamic(List::EMPTY, param).node().bits());
        let b = Ty(tys.dynamic(List::EMPTY, Region::STATIC).node().bits());
        assert!(!super::ty_eq(&mut cx, a, b, alloc));
        assert!(super::ty_eq(&mut cx, a, a, alloc));
    }

    #[test]
    fn missing_using_names_the_instantiated_type_and_with_provides_it_locally() {
        let mut fx = Fx::new();
        let sized = fx.tr("Sized", 1, [].into(), &[]);
        fx.lang(LangItem::Sized, sized);
        let alloc = fx.strukt("Alloc", 0, &[]);
        let alloc_ty = fx.adt(alloc, &[]);
        let unit = fx.unit();
        let t = fx.param(0);
        let needs = fx.func("needs", 1, &[t, t], unit, [].into());
        fx.set_using_params(needs, &[UsingParam {
            name: Name::of("alloc"), param_index: 1, mutbl: Mutbl::Not,
        }]);
        let _make = fx.func("make", 0, &[], alloc_ty, [].into());
        let ordinary = fx.func("ordinary", 0, &[alloc_ty], unit, [].into());
        let empty = fx.func("empty", 0, &[alloc_ty], unit, [].into());
        fx.set_using_params(empty, &[]);
        fx.finish();
        assert!(fx.sig_of(empty).is_some_and(|sig| sig.explicit_empty_using));

        for owner in [ordinary, empty] {
            for provided in [false, true] {
                let mut bb = Bb::new();
                bb.blaze_edition(Some(edition::BlazeEdition::Blaze2026_11));
                let _input = bb.param("input");
                let binding = bb.bind("alloc");
                let provider = bb.path(&["make"]);
                let value = bb.call(provider, &[]);
                let declaration = bb.let_(binding, None, value);
                if provided {
                    bb.mark_with(declaration);
                }
                let sample_pat = bb.bind("sample");
                if owner == empty {
                    // The ordinary input names a region but is not an ambient provider.
                    bb.pat_in_region(sample_pat, "input");
                }
                let make = bb.path(&["make"]);
                let init = bb.call(make, &[]);
                let sample_decl = bb.let_(sample_pat, None, init);
                let callee = bb.path(&["needs"]);
                let sample = bb.local(sample_pat);
                let call = bb.call(callee, &[sample]);
                let root = bb.block(&[declaration, sample_decl], Some(call));
                let checked = run_check(&fx, &bb, owner, root);
                let args = checked.call_using_args_of(call);
                if provided {
                    assert!(checked.diags.is_empty(), "{:?}", checked.diags);
                    assert!(matches!(args, [arg] if arg.binding == binding));
                } else {
                    assert!(args.is_empty());
                    let suggestion = checked.diags.iter().find_map(crate::Diag::missing_using)
                        .map(|missing| std::format!("{}", missing.display(
                            |name| { assert_eq!(name, Name::of("alloc")); "alloc" },
                            |ty| {
                                assert!(matches!(checked.types.view().get(ty),
                                    Some(PNode::Adt(key, _)) if *key == alloc));
                                fx.name_of(alloc)
                            },
                        )));
                    assert_eq!(suggestion.as_deref(), Some("add using alloc: Alloc"));
                }
            }
        }
    }

    #[test]
    fn using_dynamic_trait_object_capability_matches_via_ty_eq() {
        let mut fx = Fx::new();
        let sized = fx.tr("Sized", 1, [].into(), &[]);
        let logger = fx.tr("Logger", 1, [].into(), &[]);
        fx.lang(LangItem::Sized, sized);

        let unit = fx.unit();
        let ex_logger = fx.ty(PNode::ExTrait(logger, crate::ids::List::EMPTY));
        let dyn_preds = fx.list(&[ex_logger]);
        let dyn_logger = fx.ty(PNode::Dynamic(dyn_preds));
        let ref_dyn_logger = fx.r(Mutbl::Not, dyn_logger);

        let log_msg = fx.func("log_msg", 0, &[ref_dyn_logger], unit, [].into());
        fx.set_using_params(
            log_msg,
            &[UsingParam { name: Name::of("log"), param_index: 0, mutbl: Mutbl::Not }],
        );

        let caller = fx.func("caller", 0, &[ref_dyn_logger], unit, [].into());
        fx.set_using_params(
            caller,
            &[UsingParam { name: Name::of("log"), param_index: 0, mutbl: Mutbl::Not }],
        );
        fx.finish();

        let mut bb = Bb::new();
        let _log_p = bb.param("log");
        let f_path = bb.path(&["log_msg"]);
        let call = bb.call(f_path, &[]);
        let checked = run_check(&fx, &bb, caller, call);
        assert!(
            checked.diags.is_empty(),
            "`using log: &dyn Logger` must match callee's `using log: &dyn Logger`: {:?}",
            checked.diags
        );
    }

    #[test]
    fn too_deep_to_prove_a_region_escape_fails_closed() {
        use crate::error::{CheckError, Limit};

        let mut fx = Fx::new();
        let sized = fx.tr("Sized", 1, [].into(), &[]);
        fx.lang(LangItem::Sized, sized);
        let u32_ty = fx.u32();
        let mut bb = Bb::new();
        let tmp = bb.bind("tmp");
        let init = bb.int(Some(IntSuffix::Uint(UintTy::U32)));
        let region = bb.let_(tmp, None, init);
        bb.mark_region(region);
        let x = bb.bind("x");
        bb.pat_in_region(x, "tmp");
        let value = bb.int(Some(IntSuffix::Uint(UintTy::U32)));
        let binding = bb.let_(x, None, value);
        let mut tail = bb.local(x);
        let mut output = u32_ty;
        for _ in 0..=blaze_ty::region_ty::MAX_WALK_DEPTH {
            tail = bb.tuple(&[tail]);
            output = fx.tuple(&[output]);
        }
        let owner = fx.func("deep", 0, &[], output, [].into());
        fx.finish();
        let root = bb.block(&[region, binding], Some(tail));
        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = InferCtx::new_in(alloc);
        assert!(matches!(
            check(&bb.view(owner, root), &fx, &mut cx, &Needs::new_in(alloc), alloc),
            Err(CheckError::Limit(Limit::RegionAnalysis(blaze_ty::region_ty::RegionAnalysisError::DepthLimit(_))))
        ));
    }

    // Fx has no parameter-region setter. Override only the signature of pick.
    struct PickWorld<'a> {
        inner: &'a Fx,
        pick: ItemKey,
        regions: [(u32, Name); 2],
    }

    impl crate::world::World for PickWorld<'_> {
        fn fn_param_names(&self, seal: Seal, item: ItemKey) -> Fetch<Option<&[Option<Name>]>> {
            crate::world::World::fn_param_names(self.inner, seal, item)
        }

        fn fn_sig(&self, seal: Seal, item: ItemKey) -> Fetch<Option<FnSig<'_>>> {
            let mut sig = crate::world::World::fn_sig(self.inner, seal, item)?;
            if item == self.pick {
                if let Some(row) = &mut sig {
                    row.param_regions = &self.regions;
                }
            }
            Ok(sig)
        }

        fn predicates(&self, seal: Seal, item: ItemKey) -> Fetch<Predicates<'_>> {
            crate::world::World::predicates(self.inner, seal, item)
        }

        fn adt(&self, seal: Seal, item: ItemKey) -> Fetch<Option<Adt<'_>>> {
            crate::world::World::adt(self.inner, seal, item)
        }

        fn impls_of(&self, seal: Seal, trait_: ItemKey, shape: Shape) -> Fetch<&[ItemKey]> {
            crate::world::World::impls_of(self.inner, seal, trait_, shape)
        }

        fn impl_header(&self, seal: Seal, item: ItemKey) -> Fetch<Option<ImplHeader<'_>>> {
            crate::world::World::impl_header(self.inner, seal, item)
        }

        fn inherent(&self, seal: Seal, shape: Shape, name: Name) -> Fetch<&[AssocItem]> {
            crate::world::World::inherent(self.inner, seal, shape, name)
        }

        fn assoc_item(&self, seal: Seal, container: ItemKey, name: Name) -> Fetch<Option<AssocItem>> {
            crate::world::World::assoc_item(self.inner, seal, container, name)
        }

        fn traits_in_scope(&self, seal: Seal, scope: ScopeId) -> Fetch<&[ItemKey]> {
            crate::world::World::traits_in_scope(self.inner, seal, scope)
        }

        fn resolve_path(
            &self,
            seal: Seal,
            scope: ScopeId,
            path: PathIdx,
            segments: &[Name],
        ) -> Fetch<crate::path_miss::PathAnswer> {
            crate::world::World::resolve_path(self.inner, seal, scope, path, segments)
        }

        fn lang_item(&self, seal: Seal, item: LangItem) -> Fetch<Option<ItemKey>> {
            crate::world::World::lang_item(self.inner, seal, item)
        }

        fn lang_path(&self, seal: Seal, item: LangItem) -> Fetch<Option<Def>> {
            crate::world::World::lang_path(self.inner, seal, item)
        }

        fn const_value(&self, seal: Seal, item: ItemKey) -> Fetch<Option<u64>> {
            crate::world::World::const_value(self.inner, seal, item)
        }

        fn opaque_hidden(&self, seal: Seal, item: ItemKey) -> Fetch<Option<Hidden<'_>>> {
            crate::world::World::opaque_hidden(self.inner, seal, item)
        }

        fn closure(&self, seal: Seal, owner: ItemKey, ordinal: u32) -> Fetch<Option<ClosureFacts<'_>>> {
            crate::world::World::closure(self.inner, seal, owner, ordinal)
        }

        fn attrs(&self, seal: Seal, item: ItemKey) -> Fetch<TypeAttrs> {
            crate::world::World::attrs(self.inner, seal, item)
        }

        fn trait_def(&self, seal: Seal, trait_: ItemKey) -> Fetch<Option<TraitDef<'_>>> {
            crate::world::World::trait_def(self.inner, seal, trait_)
        }

        fn assoc_parent(&self, seal: Seal, item: ItemKey) -> Fetch<Option<AssocParent>> {
            crate::world::World::assoc_parent(self.inner, seal, item)
        }

        fn const_holds(&self, seal: Seal, cond: ItemKey, args: &[PTy], types: PTys<'_>) -> Fetch<ConstHolds> {
            crate::world::World::const_holds(self.inner, seal, cond, args, types)
        }

        fn const_params(&self, seal: Seal, item: ItemKey) -> Fetch<ConstParams<'_>> {
            crate::world::World::const_params(self.inner, seal, item)
        }
    }

    #[test]
    fn call_result_borrows_only_from_inputs_named_by_the_return_region() -> Result<(), crate::CheckError> {
        use blaze_own::DropWith;
        let mut fx = Fx::new();
        let sized = fx.tr("Sized", 1, [].into(), &[]);
        fx.lang(LangItem::Sized, sized);
        let raw = fx.u32();
        let handle = fx.strukt("Handle", 0, &[("raw", raw)]);
        fx.set_attrs(handle, TypeAttrs(TypeAttrs::HANDLE));
        let ty = fx.adt(handle, &[]);
        let unit = fx.unit();
        let _mk = fx.func("mk_handle", 0, &[], ty, [].into());
        let pick = fx.func("pick", 0, &[ty, ty], ty, [].into());
        let left = Some(Name::of("left"));
        let right = Some(Name::of("right"));
        fx.set_param_names(pick, &[left, right]);
        fx.set_return_region(pick, "r2");
        let imp = fx.imp("impl Handle", 0, ty, None, &[], [].into());
        let method = fx.impl_fn(imp, "choose", true, &[ty, ty], ty);
        fx.set_return_region(method, "r2");
        let owner = fx.func("caller", 0, &[], unit, [].into());
        fx.finish();

        for (callee, first_region, second_region, inner_first, escapes, reordered) in [
            (pick, "r1", "r2", false, true, false),
            (pick, "r1", "r2", true, false, false),
            (pick, "r1", "r2", false, true, true),
            (pick, "r1", "r2", true, false, true),
            (pick, "r2", "r2", true, true, false),
            (pick, "r2", "r2", false, true, false),
            (method, "r1", "r2", false, true, false),
            (method, "r1", "r2", true, false, false),
            (method, "r2", "r1", true, true, false),
            (method, "r2", "r1", false, false, false),
        ] {
            let world = PickWorld {
                inner: &fx,
                pick: callee,
                regions: [(0, Name::of(first_region)), (1, Name::of(second_region))],
            };
            let mut bb = Bb::new();
            let outer = bb.bind("outer");
            let init = bb.int(Some(IntSuffix::Uint(UintTy::U32)));
            let outer_region = bb.let_(outer, None, init);
            bb.mark_region(outer_region);
            let outer_h = bb.bind("outer_h");
            bb.pat_in_region(outer_h, "outer");
            let mk = bb.path(&["mk_handle"]);
            let h = bb.call(mk, &[]);
            let outer_binding = bb.let_(outer_h, None, h);
            let inner = bb.bind("inner");
            let init = bb.int(Some(IntSuffix::Uint(UintTy::U32)));
            let inner_region = bb.let_(inner, None, init);
            bb.mark_region(inner_region);
            let inner_h = bb.bind("inner_h");
            bb.pat_in_region(inner_h, "inner");
            let mk = bb.path(&["mk_handle"]);
            let h = bb.call(mk, &[]);
            let inner_binding = bb.let_(inner_h, None, h);
            let a = bb.local(outer_h);
            let b = bb.local(inner_h);
            let [first, second] = if inner_first { [b, a] } else { [a, b] };
            let call = if callee == method {
                bb.method(first, "choose", &[second])
            } else {
                let path = bb.path(&["pick"]);
                if reordered {
                    // Reverse source order while preserving the formal region bindings.
                    bb.blaze_edition(Some(edition::BlazeEdition::Blaze2026_11));
                    bb.call(path, &[second, first])
                } else {
                    bb.call(path, &[first, second])
                }
            };
            let result = bb.bind("result");
            let binding = bb.let_(result, None, call);
            let tail = bb.local(result);
            let block = bb.block(&[inner_region, inner_binding, binding], Some(tail));
            let discard = bb.semi(block);
            let root = bb.block(&[outer_region, outer_binding, discard], None);
            let checked = if reordered {
                let alloc = blaze_own::testing::heap().alloc();
                let mut cx = InferCtx::new_in(alloc);
                let specs = [
                    crate::CallArgSpec { expr: second, label: right, span_start: Some(0) },
                    crate::CallArgSpec { expr: first, label: left, span_start: Some(1) },
                ];
                let (out, report) = crate::check_with_named_args(
                    &bb.view(owner, root), &world, &mut cx, &Needs::new_in(alloc), &specs, alloc,
                )?;
                report.drop_with(alloc);
                let Outcome::Done(result) = out else {
                    return Err(crate::CheckError::Malformed(crate::Malformed::HoleInAnswer));
                };
                result
            } else {
                run_check(&world, &bb, owner, root)
            };
            let expected_owner = if escapes { inner } else { outer };
            assert_eq!(checked.local_region_owner_of(result), Some(expected_owner));
            if escapes {
                assert!(
                    checked.diags.iter().any(|d| d.code == DiagCode::RegionEscape),
                    "{:?}",
                    checked.diags
                );
            } else {
                assert!(checked.diags.is_empty(), "{:?}", checked.diags);
            }
        }
        Ok(())
    }
}
