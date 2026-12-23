//! A self-contained, `#![no_std]`, `#![forbid(unsafe_code)]`, explicit-allocator (`Alloc<'a>`)
//! **Lean 4 Dependent Type Theory Kernel Checker**.
//!
//! This module implements a standalone trusted kernel for Lean 4's Calculus of Inductive
//! Constructions (CIC) with:
//!
//! - **Universe levels** ([`Level`], [`LevelId`]): `Zero`, `Succ`, `Max`, `IMax`, `Param`,
//!   normalization, universe polymorphism substitution, and sound `level_leq` / `level_eq`.
//! - **Core expressions** ([`Expr`], [`ExprId`]): arena-allocated de Bruijn terms (`BVar`, `FVar`,
//!   `Sort`, `Const`, `App`, `Lam`, `ForallE`, `LetE`, `Lit`, `Proj`) with explicit depth and fuel
//!   guards against recursion overflow and non-termination.
//! - **Environment & declarations** ([`Decl`], [`RecRule`]): `Axiom`, `Def` (delta-reducible),
//!   `Theorem` (opaque `Prop` proof), `Inductive`, `Ctor`, `Recursor` (with iota-reduction rules),
//!   and `Quot`.
//! - **Reduction & definitional equality** (`whnf`, `is_def_eq`): beta, zeta, lazy delta, iota
//!   (recursor on constructor and `Nat` literals), structure projection reduction, proof
//!   irrelevance, and eta-equivalence.
//! - **Bidirectional type checking & theorem verification** (`infer_type`, `check_decl`,
//!   `verify_theorem`): universe-stratified typing (`Sort u : Sort (u + 1)`), impredicative `Prop`
//!   (`IMax`), and transitive axiom auditing against an allowlist (catching `sorryAx` and rogue
//!   axioms).
//! - **Lean 4 `.export` certificate loader & exporter** (`load_export`, `export_env`,
//!   `export_theorem_cert`): parses and emits standard line-based Lean 4 kernel export
//!   certificates (`#NS`, `#NI`, `#US`, `#UM`, `#UIM`, `#UP`, `#EV`, `#ES`, `#EC`, `#EA`, `#EL`,
//!   `#EP`, `#EZ`, `#EJ`, `#ELN`, `#ELS`, `#IND`, `#CTOR`, `#REC`, `#AX`, `#DEF`, `#THM`,
//!   `#QUOT`) and type-checks every declaration directly in Rust with zero external Lean
//!   installation.

use core::borrow::Borrow;
use core::cmp::Ordering;
use core::fmt;
use core::ops::Range;

use blaze_int::{idx, len32};
use blaze_own::cap::{String, Vec};
use blaze_own::{ABTreeMap, ABTreeSet, Alloc};

use crate::guarded::{Guarded, format_into, format_scratch, guard};

/// Default allowed classical axioms for [`KernelEnv::verify_theorem`].
///
/// Any axiom outside this list (such as `sorryAx` or custom axioms) is rejected.
pub const DEFAULT_ALLOWED_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

/// Default maximum recursion depth for term traversal and reduction.
pub const DEFAULT_MAX_DEPTH: u32 = 256;

/// Default reduction/checking fuel budget per top-level kernel operation.
pub const DEFAULT_FUEL_BUDGET: u32 = 500_000;

/// Interned hierarchical declaration or parameter name in [`KernelEnv`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct NameId(pub u32);

/// Arena handle for a universe [`Level`] in [`KernelEnv`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LevelId(pub u32);

/// Arena handle for a core [`Expr`] in [`KernelEnv`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ExprId(pub u32);

/// Slice range into [`KernelEnv`]'s level-list pool for [`Expr::Const`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LevelRange {
    pub start: u32,
    pub len: u32,
}

/// Slice range into [`KernelEnv`]'s name-list pool (level parameters or constructor lists).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct NameRange {
    start: u32,
    len: u32,
}

/// Slice range into [`KernelEnv`]'s recursor-rule pool.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct RuleRange {
    start: u32,
    len: u32,
}

/// Universe level expression in Lean 4's stratified hierarchy.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Level {
    /// Universe `0` (`Sort 0 = Prop`).
    Zero,
    /// Successor universe `u + 1`.
    Succ(LevelId),
    /// Maximum universe `max u v`.
    Max(LevelId, LevelId),
    /// Impredicative maximum `imax u v`: `0` when `v = 0`, otherwise `max u v`.
    IMax(LevelId, LevelId),
    /// Universe polymorphism parameter.
    Param(NameId),
}

/// Core Lean 4 literal value.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Literal {
    Nat(u64),
    Str(NameId),
}

/// Core Lean 4 expression node stored in [`KernelEnv`]'s arena.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Expr {
    /// Bound variable (de Bruijn index, `0` = innermost binder).
    BVar(u32),
    /// Local context free variable carrying its unique ID and closed type.
    FVar { id: u32, ty: ExprId },
    /// Universe sort (`Sort 0 = Prop`, `Sort 1 = Type 0`, `Sort (Succ u) = Type u`).
    Sort(LevelId),
    /// Environment constant instantiated with universe level arguments.
    Const { name: NameId, levels: LevelRange },
    /// Function application `f a`.
    App(ExprId, ExprId),
    /// Lambda abstraction `fun (_ : binder_ty) => body`.
    Lam { binder_ty: ExprId, body: ExprId },
    /// Dependent product `∀ (_ : binder_ty), body`.
    ForallE { binder_ty: ExprId, body: ExprId },
    /// Local let binding `let (_ : ty) := val; body`.
    LetE { ty: ExprId, val: ExprId, body: ExprId },
    /// Primitive literal (`Nat` or `String`).
    Lit(Literal),
    /// Structure field projection `expr.field_idx` for single-constructor inductive `struct_name`.
    Proj { struct_name: NameId, field_idx: u32, expr: ExprId },
}

/// One iota-reduction rule for a [`Decl::Recursor`].
///
/// `rhs` is a closed lambda taking `(params..., motives..., minors..., ctor_fields...)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RecRule {
    pub ctor_name: NameId,
    pub nfields: u32,
    pub rhs: ExprId,
}

/// A Lean 4 environment declaration submitted to [`KernelEnv::check_decl`].
#[derive(Debug)]
pub enum Decl<'a> {
    /// Unproven axiom `axiom name.{level_params} : ty`.
    Axiom {
        name: NameId,
        level_params: &'a [NameId],
        ty: ExprId,
    },
    /// Definition (`is_theorem == false`, delta-reducible) or theorem (`is_theorem == true`,
    /// opaque and required to inhabit `Prop`).
    Def {
        name: NameId,
        level_params: &'a [NameId],
        ty: ExprId,
        value: ExprId,
        is_theorem: bool,
    },
    /// Inductive type family.
    Inductive {
        name: NameId,
        level_params: &'a [NameId],
        num_params: u32,
        ty: ExprId,
        ctors: &'a [NameId],
    },
    /// Constructor of an inductive type.
    Ctor {
        name: NameId,
        ind_name: NameId,
        ctor_idx: u32,
        num_params: u32,
        num_fields: u32,
        level_params: &'a [NameId],
        ty: ExprId,
    },
    /// Recursor / eliminator of an inductive type with iota-reduction rules.
    Recursor {
        name: NameId,
        ind_name: NameId,
        num_params: u32,
        num_indices: u32,
        num_motives: u32,
        num_minors: u32,
        level_params: &'a [NameId],
        ty: ExprId,
        rules: &'a [RecRule],
    },
    /// Quotient primitive declaration (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`).
    Quot {
        name: NameId,
        level_params: &'a [NameId],
        ty: ExprId,
    },
}

/// Read-only classification of a stored declaration in [`KernelEnv`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DeclKind {
    Axiom,
    Def { is_theorem: bool },
    Inductive { num_params: u32, num_ctors: u32 },
    Ctor { ind_name: NameId, ctor_idx: u32, num_params: u32, num_fields: u32 },
    Recursor {
        ind_name: NameId,
        num_params: u32,
        num_indices: u32,
        num_motives: u32,
        num_minors: u32,
    },
    Quot,
}

/// Compact `Copy` representation of a checked declaration stored in [`KernelEnv`].
#[derive(Clone, Copy, Debug)]
enum StoredDecl {
    Axiom {
        level_params: NameRange,
        ty: ExprId,
    },
    Def {
        level_params: NameRange,
        ty: ExprId,
        value: ExprId,
        is_theorem: bool,
        height: u32,
    },
    Inductive {
        level_params: NameRange,
        num_params: u32,
        ty: ExprId,
        ctors: NameRange,
    },
    Ctor {
        ind_name: NameId,
        ctor_idx: u32,
        num_params: u32,
        num_fields: u32,
        level_params: NameRange,
        ty: ExprId,
    },
    Recursor {
        ind_name: NameId,
        num_params: u32,
        num_indices: u32,
        num_motives: u32,
        num_minors: u32,
        level_params: NameRange,
        ty: ExprId,
        rules: RuleRange,
    },
    Quot {
        level_params: NameRange,
        ty: ExprId,
    },
}

impl StoredDecl {
    fn ty(self) -> ExprId {
        match self {
            StoredDecl::Axiom { ty, .. }
            | StoredDecl::Def { ty, .. }
            | StoredDecl::Inductive { ty, .. }
            | StoredDecl::Ctor { ty, .. }
            | StoredDecl::Recursor { ty, .. }
            | StoredDecl::Quot { ty, .. } => ty,
        }
    }

    fn level_params(self) -> NameRange {
        match self {
            StoredDecl::Axiom { level_params, .. }
            | StoredDecl::Def { level_params, .. }
            | StoredDecl::Inductive { level_params, .. }
            | StoredDecl::Ctor { level_params, .. }
            | StoredDecl::Recursor { level_params, .. }
            | StoredDecl::Quot { level_params, .. } => level_params,
        }
    }
}

/// Specific `.export` parsing error category.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExportParseKind {
    InvalidInteger(core::num::IntErrorKind),
    InvalidHeader,
    InvalidName,
    DuplicateIndex(u32),
    TrailingToken,
    MissingToken,
    UnknownTag,
    UnknownNameIndex(u32),
    UnknownLevelIndex(u32),
    UnknownExprIndex(u32),
    InvalidBinderInfo,
    InvalidHexString,
    InvalidHexByte(core::num::IntErrorKind),
    InvalidUtf8(core::str::Utf8Error),
}

impl fmt::Display for ExportParseKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl core::error::Error for ExportParseKind {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        if let Self::InvalidUtf8(cause) = self {
            return Some(cause);
        }
        None
    }
}

/// Typed error returned by the Lean 4 kernel checker.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KernelError {
    /// Expected type and inferred type are not definitionally equal.
    TypeMismatch { expected: ExprId, got: ExprId },
    /// Theorem transitively depends on an axiom not in the caller's allowlist.
    DisallowedAxiom { theorem: NameId, axiom: NameId },
    /// Theorem type does not inhabit `Prop` (`Sort 0`).
    NotAProp { name: NameId, sort: LevelId },
    /// Applied expression does not have a `ForallE` (function) type.
    NotAFunction { expr: ExprId, ty: ExprId },
    /// Expression expected to be a type does not have a `Sort` type.
    NotASort { expr: ExprId, ty: ExprId },
    /// Referenced constant does not exist in the environment.
    UnknownConst(NameId),
    /// Attempted to add a declaration whose name already exists.
    DuplicateDecl(NameId),
    /// Duplicate universe parameter name in a declaration.
    DuplicateLevelParam(NameId),
    /// Universe parameter used in a declaration was not declared in its `level_params`.
    UnknownLevelParam(NameId),
    /// Constant instantiated with the wrong number of universe arguments.
    LevelParamCountMismatch { name: NameId, expected: u32, got: u32 },
    /// Unbound de Bruijn variable encountered during type checking.
    LooseBVar(u32),
    /// Invalid structure projection (missing struct, non-struct, out-of-range field, or
    /// illegal non-`Prop` projection from a `Prop` structure).
    InvalidProjection { struct_name: NameId, field_idx: u32 },
    /// Constructor or recursor references a missing or non-inductive parent type.
    InvalidInductive(NameId),
    /// `verify_theorem` called on a declaration that has no proof body (e.g. an axiom).
    NotATheorem(NameId),
    /// Reduction or checking fuel budget exhausted.
    FuelExhausted,
    /// Recursion depth guard exceeded.
    DepthExceeded,
    /// Kernel index cannot fit the 32-bit table format.
    IndexOverflow { index: usize, cause: core::num::TryFromIntError },
    /// Signed literal outside the supported range for natural numbers.
    NatLiteralOutOfRange { value: i128, cause: core::num::TryFromIntError },
    /// Malformed line in a Lean 4 `.export` certificate.
    ExportParseError { line: u32, kind: ExportParseKind },
}

impl fmt::Display for KernelError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "lean_kernel error: {self:?}")
    }
}

impl core::error::Error for KernelError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::IndexOverflow { cause, .. } | Self::NatLiteralOutOfRange { cause, .. } => Some(cause),
            Self::ExportParseError { kind, .. } => Some(kind),
            Self::TypeMismatch { .. }
            | Self::DisallowedAxiom { .. }
            | Self::NotAProp { .. }
            | Self::NotAFunction { .. }
            | Self::NotASort { .. }
            | Self::UnknownConst(_)
            | Self::DuplicateDecl(_)
            | Self::DuplicateLevelParam(_)
            | Self::UnknownLevelParam(_)
            | Self::LevelParamCountMismatch { .. }
            | Self::LooseBVar(_)
            | Self::InvalidProjection { .. }
            | Self::InvalidInductive(_)
            | Self::NotATheorem(_)
            | Self::FuelExhausted
            | Self::DepthExceeded => None,
        }
    }
}

/// Kernel tables, proof nodes and export line numbers share a 32-bit limit.
/// Running out of indices is a resource limit, never evidence of an unsolvable goal.
pub(super) fn kernel_index(index: usize) -> Result<u32, KernelError> {
    u32::try_from(index).map_err(|cause| KernelError::IndexOverflow { index, cause })
}

/// Proof verification summary returned by [`KernelEnv::verify_theorem`].
#[derive(Debug)]
pub struct VerifiedTheorem<'a> {
    pub name: NameId,
    pub used_axioms: Guarded<'a, Vec<NameId>>,
}

/// Summary of declarations checked while loading a `.export` certificate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExportSummary {
    pub names: u32,
    pub levels: u32,
    pub exprs: u32,
    pub decls: u32,
}

/// Internal recursion budget threaded through kernel operations.
#[derive(Clone, Copy)]
struct Budget {
    fuel: u32,
    max_depth: u32,
    // Per-operation proofs that local types inhabit a sort. Collisions only
    // evict entries. Never key this by the caller-supplied free variable ID.
    checked_types: [Option<ExprId>; 16],
}

impl Budget {
    fn type_slot(&mut self, ty: ExprId) -> Result<&mut Option<ExprId>, KernelError> {
        let slot = idx(ty.0) % self.checked_types.len();
        self.checked_types.get_mut(slot).ok_or(KernelError::DepthExceeded)
    }

    #[inline]
    fn tick(&mut self, depth: u32) -> Result<(), KernelError> {
        if depth > self.max_depth {
            return Err(KernelError::DepthExceeded);
        }
        if self.fuel == 0 {
            return Err(KernelError::FuelExhausted);
        }
        self.fuel -= 1;
        Ok(())
    }
}

/// De Bruijn expression transformation dispatched by [`KernelEnv::subst_expr_rec`].
#[derive(Clone, Copy)]
enum SubstOp {
    /// Lift `BVar(i)` with `i >= bvar_depth` by `amount` (checked).
    Lift { amount: u32 },
    /// Substitute `BVar(bvar_depth)` with `arg` (lifted by `bvar_depth`), shifting higher `BVar`s down by `1`.
    Instantiate { arg: ExprId },
    /// Abstract `FVar { id == target_fvar }` to `BVar(bvar_depth)`, shifting `BVar(i >= bvar_depth)` up by `1`.
    AbstractFVar { target_fvar: u32 },
}

struct InternedName<'a>(Guarded<'a, String>);

impl Borrow<str> for InternedName<'_> {
    fn borrow(&self) -> &str {
        self.0.as_str()
    }
}

impl PartialEq for InternedName<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other).is_eq()
    }
}

impl Eq for InternedName<'_> {}

impl PartialOrd for InternedName<'_> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for InternedName<'_> {
    fn cmp(&self, other: &Self) -> Ordering {
        self.0.as_str().cmp(other.0.as_str())
    }
}

// Both caches record the additional depth needed to reproduce a completed walk.
struct LevelComparison<'a> {
    steps: usize,
    searches: Guarded<'a, Vec<Option<(Option<NameId>, u32)>>>,
    pairs: ABTreeMap<'a, (LevelId, LevelId), (bool, u32)>,
}

/// Self-contained Lean 4 Dependent Type Theory kernel environment and arena.
pub struct KernelEnv<'a> {
    alloc: Alloc<'a>,
    name_ranges: Guarded<'a, Vec<Range<usize>>>,
    name_text: Guarded<'a, String>,
    name_intern: ABTreeMap<'a, InternedName<'a>, NameId>,
    levels: Guarded<'a, Vec<(Level, bool)>>,
    // Per-walk (result, required depth), indexed by input LevelId.
    level_memo: Guarded<'a, Vec<Option<(LevelId, u32)>>>,
    level_intern: ABTreeMap<'a, Level, LevelId>,
    level_lists: Guarded<'a, Vec<LevelId>>,
    level_list_intern_1: ABTreeMap<'a, LevelId, LevelRange>,
    level_list_intern_2: ABTreeMap<'a, (LevelId, LevelId), LevelRange>,
    name_lists: Guarded<'a, Vec<NameId>>,
    rec_rules: Guarded<'a, Vec<RecRule>>,
    exprs: Guarded<'a, Vec<Expr>>,
    expr_intern: ABTreeMap<'a, Expr, ExprId>,
    decls: ABTreeMap<'a, NameId, StoredDecl>,
    // An inductive reserves all constructor names before their types are checked.
    ctor_owners: ABTreeMap<'a, NameId, NameId>,
    decl_order: Guarded<'a, Vec<NameId>>,
    next_fvar: Option<u32>,
    reserved_fvars: ABTreeSet<'a, u32>,
    next_def_height: u32,
    max_depth: u32,
    fuel_budget: u32,
    zero_level: LevelId,
}

impl<'a> KernelEnv<'a> {
    /// Create a fresh empty kernel environment backed by `alloc`.
    pub fn new_in(alloc: Alloc<'a>) -> Self {
        let mut levels = guard(Vec::new(), alloc);
        let mut level_intern = ABTreeMap::new_in(alloc);
        with alloc = alloc {
            levels.get_mut().push((Level::Zero, false));
        }
        let zero_level = LevelId(0);
        level_intern.insert(Level::Zero, zero_level);

        let mut env = Self {
            alloc,
            name_ranges: guard(Vec::new(), alloc),
            name_text: guard(String::new(), alloc),
            name_intern: ABTreeMap::new_in(alloc),
            levels,
            level_memo: guard(Vec::new(), alloc),
            level_intern,
            level_lists: guard(Vec::new(), alloc),
            level_list_intern_1: ABTreeMap::new_in(alloc),
            level_list_intern_2: ABTreeMap::new_in(alloc),
            name_lists: guard(Vec::new(), alloc),
            rec_rules: guard(Vec::new(), alloc),
            exprs: guard(Vec::new(), alloc),
            expr_intern: ABTreeMap::new_in(alloc),
            decls: ABTreeMap::new_in(alloc),
            ctor_owners: ABTreeMap::new_in(alloc),
            decl_order: guard(Vec::new(), alloc),
            next_fvar: Some(0),
            reserved_fvars: ABTreeSet::new_in(alloc),
            next_def_height: 1,
            max_depth: DEFAULT_MAX_DEPTH,
            fuel_budget: DEFAULT_FUEL_BUDGET,
            zero_level,
        };
        // Reserve NameId(0) for the anonymous root name "".
        let _anon = env.intern_name("");
        env
    }

    /// Return the allocator backing this environment.
    #[inline]
    pub fn alloc(&self) -> Alloc<'a> {
        self.alloc
    }

    /// Tighten the recursion guard. A caller cannot disable the stack bound.
    #[inline]
    pub fn set_max_depth(&mut self, max_depth: u32) {
        self.max_depth = max_depth.min(DEFAULT_MAX_DEPTH);
    }

    /// Configure the per-operation reduction/type-checking fuel budget.
    #[inline]
    pub fn set_fuel_budget(&mut self, fuel_budget: u32) {
        self.fuel_budget = fuel_budget;
    }

    #[inline]
    fn budget(&self) -> Budget {
        Budget { fuel: self.fuel_budget, max_depth: self.max_depth, checked_types: [None; 16] }
    }

    // -------------------------------------------------------------------------
    // Name interning
    // -------------------------------------------------------------------------

    /// Intern a dotted name (e.g. `"Nat.add"`) and return its [`NameId`].
    pub fn intern_name(&mut self, name: &str) -> NameId {
        if let Some(&id) = self.name_intern.get(name) {
            return id;
        }
        let id = NameId(len32(self.name_ranges.len()).unwrap_or(u32::MAX));
        if id.0 == u32::MAX {
            return id;
        }
        let start = self.name_text.len();
        with alloc = self.alloc {
            self.name_text.get_mut().push_str(name);
            self.name_ranges.get_mut().push(start..self.name_text.len());
            let key = InternedName(Guarded::from_str(name));
            self.name_intern.insert(key, id);
        }
        id
    }

    /// Look up an already-interned name without allocating.
    pub fn lookup_name(&self, name: &str) -> Option<NameId> {
        self.name_intern.get(name).copied()
    }

    /// Borrow the string representation of `id`, or the anonymous name for an invalid handle.
    #[inline]
    pub fn name_str(&self, id: NameId) -> &str {
        self.name_ranges.as_slice().get(idx(id.0))
            .and_then(|range| self.name_text.as_str().get(range.clone()))
            .unwrap_or("")
    }

    // -------------------------------------------------------------------------
    // Universe Levels
    // -------------------------------------------------------------------------

    /// Return `Level::Zero`.
    #[inline]
    pub fn level_zero(&self) -> LevelId {
        self.zero_level
    }

    /// An invalid handle denotes an undeclared parameter, never a valid universe.
    #[inline]
    pub fn level(&self, id: LevelId) -> Level {
        self.levels.as_slice().get(idx(id.0)).map_or(Level::Param(NameId(u32::MAX)), |entry| entry.0)
    }

    fn intern_level(&mut self, lvl: Level) -> LevelId {
        if let Some(&id) = self.level_intern.get(&lvl) {
            return id;
        }
        let id = LevelId(len32(self.levels.len()).unwrap_or(u32::MAX));
        // Reject forward references before interning, including self-cycles.
        let valid = match lvl {
            Level::Zero => true,
            Level::Param(p) => idx(p.0) < self.name_ranges.len(),
            Level::Succ(u) => u < id,
            Level::Max(u, v) | Level::IMax(u, v) => u < id && v < id,
        };
        if !valid || id.0 == u32::MAX {
            return LevelId(u32::MAX);
        }
        // Children are interned first. Compute this once even for heavily shared DAGs.
        let nonzero = match lvl {
            Level::Zero | Level::Param(_) => false,
            Level::Succ(_) => true,
            Level::Max(a, b) => self.is_level_nonzero(a) || self.is_level_nonzero(b),
            Level::IMax(_, b) => self.is_level_nonzero(b),
        };
        with alloc = self.alloc {
            self.levels.get_mut().push((lvl, nonzero));
        }
        self.level_intern.insert(lvl, id);
        id
    }

    /// Construct `Succ(u)`.
    pub fn mk_level_succ(&mut self, u: LevelId) -> LevelId {
        self.intern_level(Level::Succ(u))
    }

    /// Construct `Max(u, v)`.
    pub fn mk_level_max(&mut self, u: LevelId, v: LevelId) -> LevelId {
        self.intern_level(Level::Max(u, v))
    }

    /// Construct `IMax(u, v)`.
    pub fn mk_level_imax(&mut self, u: LevelId, v: LevelId) -> LevelId {
        self.intern_level(Level::IMax(u, v))
    }

    /// Construct `Param(name)`.
    pub fn mk_level_param(&mut self, name: NameId) -> LevelId {
        self.intern_level(Level::Param(name))
    }

    /// Construct concrete numeral universe `Succ^n(Zero)`.
    pub fn mk_level_nat(&mut self, n: u32) -> LevelId {
        let mut cur = self.zero_level;
        for _ in 0..n {
            cur = self.mk_level_succ(cur);
        }
        cur
    }

    /// Peel off outer `Succ` constructors: returns `(base, offset)` with `l == Succ^offset(base)`.
    fn level_to_offset_checked(&self, mut l: LevelId) -> Result<(LevelId, u32), KernelError> {
        let mut off = 0u32;
        while let Level::Succ(inner) = self.level(l) {
            l = inner;
            off = off.checked_add(1).ok_or(KernelError::DepthExceeded)?;
            if off > self.max_depth.saturating_mul(4) {
                return Err(KernelError::DepthExceeded);
            }
        }
        Ok((l, off))
    }

    fn level_add_offset(&mut self, mut base: LevelId, offset: u32) -> LevelId {
        for _ in 0..offset {
            base = self.mk_level_succ(base);
        }
        base
    }

    /// True if `l` is guaranteed to evaluate to a strictly positive universe (`>= 1`) under
    /// every parameter assignment.
    fn is_level_nonzero(&self, l: LevelId) -> bool {
        self.levels.as_slice().get(idx(l.0)).is_some_and(|entry| entry.1)
    }

    /// Normalize a universe level expression into canonical simplified form.
    ///
    /// Implements:
    /// - `IMax(u, Zero) = Zero`
    /// - `IMax(u, Succ(v)) = Max(u, Succ(v))` (and generally when `v` is nonzero)
    /// - `IMax(Zero, v) = v`, `IMax(u, u) = u`
    /// - `Max(Zero, u) = u`, `Max(u, Zero) = u`, `Max(u, u) = u`
    /// - `Max(Succ(u), Succ(v)) = Succ(Max(u, v))`
    pub fn normalize_level(&mut self, l: LevelId) -> LevelId {
        self.normalize_level_rec_checked(l, 0).unwrap_or(LevelId(u32::MAX))
    }

    fn normalize_level_rec_checked(&mut self, l: LevelId, depth: u32) -> Result<LevelId, KernelError> {
        self.transform_level_checked(l, depth, None)
    }

    // Each pass has its own depth limit and fixed substitution.
    fn transform_level_checked(
        &mut self,
        l: LevelId,
        depth: u32,
        subst: Option<(&[NameId], &[LevelId])>,
    ) -> Result<LevelId, KernelError> {
        let mut touched = guard(Vec::new(), self.alloc);
        with alloc = self.alloc {
            self.level_memo.get_mut().resize(self.levels.len(), None);
        }
        let result = self.transform_level_rec(l, depth, subst, touched.get_mut());
        // Clear only visited entries, including on depth exhaustion.
        for &id in touched.iter() {
            *self.level_memo.get_mut().get_mut(idx(id.0)).ok_or(KernelError::DepthExceeded)? = None;
        }
        result.map(|(value, _)| value)
    }

    fn transform_level_rec(
        &mut self,
        l: LevelId,
        depth: u32,
        subst: Option<(&[NameId], &[LevelId])>,
        touched: &mut Vec<LevelId>,
    ) -> Result<(LevelId, u32), KernelError> {
        if depth > self.max_depth {
            return Err(KernelError::DepthExceeded);
        }
        let cached = self.level_memo.as_slice().get(idx(l.0)).ok_or(KernelError::DepthExceeded)?;
        if let Some((value, required)) = *cached {
            // A shared child can be reached later along a longer path.
            if required > self.max_depth - depth {
                return Err(KernelError::DepthExceeded);
            }
            return Ok((value, depth + required));
        }

        let mut peak = depth;
        let node = self.level(l);
        let value = match node {
            Level::Zero => l,
            Level::Param(p) => {
                let mut value = l;
                if let Some((params, args)) = subst {
                    for (&param, &arg) in params.iter().zip(args.iter()) {
                        if p == param {
                            value = arg;
                            break;
                        }
                    }
                }
                value
            }
            Level::Succ(u) => {
                let (a, child_peak) = self.transform_level_rec(u, depth + 1, subst, touched)?;
                peak = child_peak;
                if a == u { l } else { self.mk_level_succ(a) }
            }
            Level::Max(u, v) | Level::IMax(u, v) => {
                let (a, left) = self.transform_level_rec(u, depth + 1, subst, touched)?;
                let (b, right) = self.transform_level_rec(v, depth + 1, subst, touched)?;
                peak = left.max(right);
                if subst.is_some() {
                    if (a, b) == (u, v) {
                        l
                    } else if matches!(node, Level::Max(..)) {
                        self.mk_level_max(a, b)
                    } else {
                        self.mk_level_imax(a, b)
                    }
                } else if matches!(node, Level::Max(..)) {
                    self.simplify_max(a, b, depth + 1, &mut peak)?
                } else {
                    let mut distributed = ABTreeMap::new_in(self.alloc);
                    self.simplify_imax(a, b, depth + 1, &mut peak, &mut distributed)?
                }
            }
        };
        if idx(value.0) >= self.levels.len() {
            return Err(KernelError::DepthExceeded);
        }
        with alloc = self.alloc {
            touched.push(l);
        }
        *self.level_memo.get_mut().get_mut(idx(l.0)).ok_or(KernelError::DepthExceeded)? = Some((value, peak - depth));
        Ok((value, peak))
    }

    fn simplify_max(
        &mut self,
        u: LevelId,
        v: LevelId,
        depth: u32,
        peak: &mut u32,
    ) -> Result<LevelId, KernelError> {
        *peak = (*peak).max(depth);
        if depth > self.max_depth {
            return Err(KernelError::DepthExceeded);
        }
        if u == v {
            return Ok(u);
        }
        if u == self.zero_level {
            return Ok(v);
        }
        if v == self.zero_level {
            return Ok(u);
        }
        if let (Level::Succ(u1), Level::Succ(v1)) = (self.level(u), self.level(v)) {
            let inner = self.simplify_max(u1, v1, depth + 1, peak)?;
            return Ok(self.mk_level_succ(inner));
        }
        // Absorb concrete vs offset when base matches (e.g. Max(u, Succ(u)) = Succ(u)).
        let (u_base, u_off) = self.level_to_offset_checked(u)?;
        let (v_base, v_off) = self.level_to_offset_checked(v)?;
        if u_base == v_base {
            return Ok(if u_off >= v_off { u } else { v });
        }
        if u_base == self.zero_level && u_off <= v_off {
            return Ok(v);
        }
        if v_base == self.zero_level && v_off <= u_off {
            return Ok(u);
        }
        // Canonical ordering so Max(u, v) and Max(v, u) share the same LevelId.
        Ok(if u <= v { self.mk_level_max(u, v) } else { self.mk_level_max(v, u) })
    }

    fn simplify_imax(
        &mut self,
        u: LevelId,
        v: LevelId,
        depth: u32,
        peak: &mut u32,
        distributed: &mut ABTreeMap<'a, LevelId, (LevelId, u32)>,
    ) -> Result<LevelId, KernelError> {
        *peak = (*peak).max(depth);
        if depth > self.max_depth {
            return Err(KernelError::DepthExceeded);
        }
        if v == self.zero_level {
            return Ok(self.zero_level);
        }
        if u == self.zero_level || u == v {
            return Ok(v);
        }
        if self.is_level_nonzero(v) {
            return self.simplify_max(u, v, depth + 1, peak);
        }
        if let Level::Max(v1, v2) = self.level(v) {
            // Distribution traverses a normalized DAG with a fixed left operand.
            if let Some(&(value, required)) = distributed.get(&v) {
                if required > self.max_depth - depth {
                    return Err(KernelError::DepthExceeded);
                }
                *peak = (*peak).max(depth + required);
                return Ok(value);
            }
            let mut local_peak = depth;
            let a = self.simplify_imax(u, v1, depth + 1, &mut local_peak, distributed)?;
            let b = self.simplify_imax(u, v2, depth + 1, &mut local_peak, distributed)?;
            let value = self.simplify_max(a, b, depth + 1, &mut local_peak)?;
            distributed.insert(v, (value, local_peak - depth));
            *peak = (*peak).max(local_peak);
            return Ok(value);
        }
        Ok(self.mk_level_imax(u, v))
    }

    /// Instantiate universe parameters `params` with `args` inside `l` and normalize.
    pub fn subst_level(&mut self, l: LevelId, params: &[NameId], args: &[LevelId]) -> LevelId {
        // Never expose a partially substituted level. Kernel checks propagate errors.
        self.subst_level_checked(l, params, args).unwrap_or(LevelId(u32::MAX))
    }

    fn check_level_args(&self, params: &[NameId], args: &[LevelId]) -> Result<(), KernelError> {
        if params.len() != args.len()
            || params.iter().any(|p| idx(p.0) >= self.name_ranges.len())
            || args.iter().any(|a| idx(a.0) >= self.levels.len())
        {
            return Err(KernelError::DepthExceeded);
        }
        self.check_unique_level_params(params)
    }

    fn subst_level_checked(
        &mut self,
        l: LevelId,
        params: &[NameId],
        args: &[LevelId],
    ) -> Result<LevelId, KernelError> {
        self.check_level_args(params, args)?;
        self.subst_level_with_checked_args(l, params, args)
    }

    // The expression walker checks the substitution once at entry, or obtains
    // unique parameters from a checked declaration and levels from mk_const.
    fn subst_level_with_checked_args(
        &mut self,
        l: LevelId,
        params: &[NameId],
        args: &[LevelId],
    ) -> Result<LevelId, KernelError> {
        let substituted = self.transform_level_checked(l, 0, Some((params, args)))?;
        self.normalize_level_rec_checked(substituted, 0)
    }

    /// Find an arbitrary universe parameter appearing in the second argument of an `IMax`,
    /// used for sound case-splitting (`p = 0` vs `p = Succ p`) in [`KernelEnv::level_leq`].
    fn find_imax_param(
        &self,
        l: LevelId,
        depth: u32,
        peak: &mut u32,
        memo: &mut Vec<Option<(Option<NameId>, u32)>>,
    ) -> Result<Option<NameId>, KernelError> {
        if depth > self.max_depth {
            return Err(KernelError::DepthExceeded);
        }
        let i = idx(l.0);
        // Case splits and offset distribution can intern new levels during comparison.
        if i >= self.levels.len() {
            return Err(KernelError::DepthExceeded);
        }
        if i >= memo.len() {
            with alloc = self.alloc {
                memo.resize(i + 1, None);
            }
        }
        if let Some((param, required)) = *memo.get(i).ok_or(KernelError::DepthExceeded)? {
            if required > self.max_depth - depth {
                return Err(KernelError::DepthExceeded);
            }
            *peak = (*peak).max(depth + required);
            return Ok(param);
        }
        let mut local_peak = depth;
        let param = match self.level(l) {
            Level::Zero | Level::Param(_) => None,
            Level::Succ(u) => self.find_imax_param(u, depth + 1, &mut local_peak, memo)?,
            Level::Max(u, v) => {
                match self.find_imax_param(u, depth + 1, &mut local_peak, memo)? {
                    Some(p) => Some(p),
                    None => self.find_imax_param(v, depth + 1, &mut local_peak, memo)?,
                }
            }
            Level::IMax(u, v) => {
                if let Level::Param(p) = self.level(v) {
                    Some(p)
                } else {
                    match self.find_imax_param(v, depth + 1, &mut local_peak, memo)? {
                        Some(p) => Some(p),
                        None => self.find_imax_param(u, depth + 1, &mut local_peak, memo)?,
                    }
                }
            }
        };
        *memo.get_mut(i).ok_or(KernelError::DepthExceeded)? = Some((param, local_peak - depth));
        *peak = (*peak).max(local_peak);
        Ok(param)
    }

    /// Sound universe inequality check: returns `true` only if `u <= v` holds for all universe
    /// parameter assignments.
    pub fn level_leq(&mut self, u: LevelId, v: LevelId) -> bool {
        self.level_leq_checked(u, v).unwrap_or(false)
    }

    fn level_leq_checked(&mut self, u: LevelId, v: LevelId) -> Result<bool, KernelError> {
        let u_norm = self.normalize_level_rec_checked(u, 0)?;
        let v_norm = self.normalize_level_rec_checked(v, 0)?;
        let mut comparison = self.level_comparison();
        self.level_leq_core(u_norm, v_norm, 0, &mut comparison, &mut 0)
    }

    fn level_comparison(&self) -> LevelComparison<'a> {
        LevelComparison {
            steps: idx(self.fuel_budget),
            searches: guard(Vec::new(), self.alloc),
            pairs: ABTreeMap::new_in(self.alloc),
        }
    }

    fn level_leq_core(
        &mut self,
        u: LevelId,
        v: LevelId,
        depth: u32,
        comparison: &mut LevelComparison<'a>,
        peak: &mut u32,
    ) -> Result<bool, KernelError> {
        if idx(u.0) >= self.levels.len() || idx(v.0) >= self.levels.len() {
            return Err(KernelError::DepthExceeded);
        }
        let limit = self.max_depth.min(64);
        if depth > limit {
            return Err(KernelError::DepthExceeded);
        }
        if let Some(&(value, required)) = comparison.pairs.get(&(u, v)) {
            if required > limit - depth {
                return Err(KernelError::DepthExceeded);
            }
            *peak = (*peak).max(depth + required);
            return Ok(value);
        }
        comparison.steps = comparison.steps.checked_sub(1).ok_or(KernelError::DepthExceeded)?;
        let mut local_peak = depth;
        let value = u == v || u == self.zero_level
            || self.level_leq_uncached(u, v, depth, comparison, &mut local_peak)?;
        comparison.pairs.insert((u, v), (value, local_peak - depth));
        *peak = (*peak).max(local_peak);
        Ok(value)
    }

    fn level_leq_uncached(
        &mut self,
        u: LevelId,
        v: LevelId,
        depth: u32,
        comparison: &mut LevelComparison<'a>,
        peak: &mut u32,
    ) -> Result<bool, KernelError> {
        // Case-split on any parameter controlling an `IMax(_, Param(p))` so that e.g.
        // `v <= IMax(u, v)` and `IMax(u, v) <= Max(u, v)` are decided soundly and completely.
        let searches = comparison.searches.get_mut();
        let param = match self.find_imax_param(u, 0, &mut 0, searches)? {
            Some(p) => Some(p),
            None => self.find_imax_param(v, 0, &mut 0, searches)?,
        };
        if let Some(p) = param {
            let zero = self.zero_level;
            let p_lvl = self.mk_level_param(p);
            let p_succ = self.mk_level_succ(p_lvl);

            let u0 = self.subst_level_checked(u, &[p], &[zero])?;
            let v0 = self.subst_level_checked(v, &[p], &[zero])?;
            if !self.level_leq_core(u0, v0, depth + 1, comparison, peak)? {
                return Ok(false);
            }
            let u1 = self.subst_level_checked(u, &[p], &[p_succ])?;
            let v1 = self.subst_level_checked(v, &[p], &[p_succ])?;
            return self.level_leq_core(u1, v1, depth + 1, comparison, peak);
        }

        let (u_base, u_off) = self.level_to_offset_checked(u)?;
        let (v_base, v_off) = self.level_to_offset_checked(v)?;

        if u_base == v_base {
            return Ok(u_off <= v_off);
        }
        if u_base == self.zero_level && u_off <= v_off {
            return Ok(true);
        }

        // Distribute offsets into `Max` on the left: `Max(a, b) + k <= v` iff `a + k <= v && b + k <= v`.
        if let Level::Max(a, b) = self.level(u_base) {
            let a_off = self.level_add_offset(a, u_off);
            let b_off = self.level_add_offset(b, u_off);
            return Ok(self.level_leq_core(a_off, v, depth + 1, comparison, peak)?
                && self.level_leq_core(b_off, v, depth + 1, comparison, peak)?);
        }

        // Distribute offsets into `Max` on the right: `u <= Max(a, b) + k` if `u <= a + k || u <= b + k`.
        if let Level::Max(a, b) = self.level(v_base) {
            let a_off = self.level_add_offset(a, v_off);
            let b_off = self.level_add_offset(b, v_off);
            return Ok(self.level_leq_core(u, a_off, depth + 1, comparison, peak)?
                || self.level_leq_core(u, b_off, depth + 1, comparison, peak)?);
        }

        // Peel common `Succ` offsets.
        if u_off > 0 && v_off > 0 {
            let common = u_off.min(v_off);
            let u_rem = self.level_add_offset(u_base, u_off - common);
            let v_rem = self.level_add_offset(v_base, v_off - common);
            return self.level_leq_core(u_rem, v_rem, depth + 1, comparison, peak);
        }

        // Sound fallback for residual `IMax` without bare `Param`: `IMax(a, b) <= Max(a, b)`.
        if let Level::IMax(a, b) = self.level(u_base) {
            let m = self.simplify_max(a, b, 0, &mut 0)?;
            let m_off = self.level_add_offset(m, u_off);
            return self.level_leq_core(m_off, v, depth + 1, comparison, peak);
        }

        Ok(false)
    }

    /// Sound universe equality check (`u <= v && v <= u`).
    pub fn level_eq(&mut self, u: LevelId, v: LevelId) -> bool {
        self.level_eq_checked(u, v).unwrap_or(false)
    }

    fn level_eq_checked(&mut self, u: LevelId, v: LevelId) -> Result<bool, KernelError> {
        let u_norm = self.normalize_level_rec_checked(u, 0)?;
        let v_norm = self.normalize_level_rec_checked(v, 0)?;
        if u_norm == v_norm {
            self.budget().tick(0)?;
            return Ok(true);
        }
        let mut comparison = self.level_comparison();
        Ok(self.level_leq_core(u_norm, v_norm, 0, &mut comparison, &mut 0)?
            && self.level_leq_core(v_norm, u_norm, 0, &mut comparison, &mut 0)?)
    }

    // -------------------------------------------------------------------------
    // Core Expr Arena & Constructors
    // -------------------------------------------------------------------------

    fn checked_expr(&self, id: ExprId) -> Result<ExprId, KernelError> {
        if idx(id.0) >= self.exprs.len() {
            return Err(KernelError::DepthExceeded);
        }
        Ok(id)
    }

    /// Invalid handles yield a loose variable that cannot occur in a closed term.
    #[inline]
    pub fn expr(&self, id: ExprId) -> Expr {
        self.exprs.as_slice().get(idx(id.0)).copied().unwrap_or(Expr::BVar(u32::MAX))
    }

    /// Return the universe level arguments slice referenced by a [`LevelRange`].
    #[inline]
    pub fn const_levels(&self, range: LevelRange) -> &[LevelId] {
        self.checked_levels(range).unwrap_or(&[])
    }

    fn checked_levels(&self, range: LevelRange) -> Option<&[LevelId]> {
        let end = range.start.checked_add(range.len)?;
        self.level_lists.as_slice().get(idx(range.start)..idx(end))
    }

    #[inline]
    fn name_slice(&self, range: NameRange) -> &[NameId] {
        let start = idx(range.start);
        // Only the append-only pool creates ranges, with checked u32 ends.
        let end = start.saturating_add(idx(range.len));
        self.name_lists.as_slice().get(start..end).unwrap_or(&[])
    }

    #[inline]
    fn rule_slice(&self, range: RuleRange) -> &[RecRule] {
        let start = idx(range.start);
        // Only the append-only pool creates ranges, with checked u32 ends.
        let end = start.saturating_add(idx(range.len));
        self.rec_rules.as_slice().get(start..end).unwrap_or(&[])
    }

    fn push_level_range(&mut self, lvls: &[LevelId]) -> Option<LevelRange> {
        let Ok(start) = len32(self.level_lists.len()) else { return None };
        let Ok(len) = len32(lvls.len()) else { return None };
        start.checked_add(len)?;
        match lvls {
            [] => Some(LevelRange { start: 0, len: 0 }),
            &[l0] => {
                if let Some(&r) = self.level_list_intern_1.get(&l0) {
                    return Some(r);
                }
                with alloc = self.alloc {
                    self.level_lists.get_mut().push(l0);
                }
                let r = LevelRange { start, len: 1 };
                self.level_list_intern_1.insert(l0, r);
                Some(r)
            }
            &[l0, l1] => {
                if let Some(&r) = self.level_list_intern_2.get(&(l0, l1)) {
                    return Some(r);
                }
                with alloc = self.alloc {
                    self.level_lists.get_mut().push(l0);
                    self.level_lists.get_mut().push(l1);
                }
                let r = LevelRange { start, len: 2 };
                self.level_list_intern_2.insert((l0, l1), r);
                Some(r)
            }
            [_, _, _, ..] => {
                if let Some(pos) = self.level_lists.as_slice().windows(lvls.len()).position(|w| w == lvls) {
                    let Ok(start) = len32(pos) else { return None };
                    return Some(LevelRange { start, len });
                }
                with alloc = self.alloc {
                    self.level_lists.get_mut().extend_from_slice(lvls);
                }
                Some(LevelRange { start, len })
            }
        }
    }

    fn push_name_range(&mut self, names: &[NameId]) -> Result<NameRange, KernelError> {
        if names.is_empty() {
            return Ok(NameRange { start: 0, len: 0 });
        }
        let start = kernel_index(self.name_lists.len())?;
        let len = kernel_index(names.len())?;
        start.checked_add(len).ok_or(KernelError::DepthExceeded)?;
        with alloc = self.alloc {
            self.name_lists.get_mut().extend_from_slice(names);
        }
        Ok(NameRange { start, len })
    }

    fn push_rule_range(&mut self, rules: &[RecRule]) -> Result<RuleRange, KernelError> {
        if rules.is_empty() {
            return Ok(RuleRange { start: 0, len: 0 });
        }
        let start = kernel_index(self.rec_rules.len())?;
        let len = kernel_index(rules.len())?;
        start.checked_add(len).ok_or(KernelError::DepthExceeded)?;
        with alloc = self.alloc {
            self.rec_rules.get_mut().extend_from_slice(rules);
        }
        Ok(RuleRange { start, len })
    }

    fn intern_expr(&mut self, e: Expr) -> ExprId {
        if let Some(&id) = self.expr_intern.get(&e) {
            return id;
        }
        let id = ExprId(len32(self.exprs.len()).unwrap_or(u32::MAX));
        // Only backward edges are legal. Spine walks depend on this DAG invariant.
        let valid = match e {
            Expr::BVar(_) | Expr::Lit(Literal::Nat(_)) => true,
            Expr::FVar { ty, .. } => ty < id,
            Expr::Sort(level) => idx(level.0) < self.levels.len(),
            Expr::Const { name, levels } => {
                idx(name.0) < self.name_ranges.len()
                    && self.checked_levels(levels).is_some()
            }
            Expr::Lit(Literal::Str(name)) => idx(name.0) < self.name_ranges.len(),
            Expr::App(a, b) | Expr::Lam { binder_ty: a, body: b }
            | Expr::ForallE { binder_ty: a, body: b } => a < id && b < id,
            Expr::LetE { ty, val, body } => ty < id && val < id && body < id,
            Expr::Proj { struct_name, expr, .. } => expr < id && idx(struct_name.0) < self.name_ranges.len(),
        };
        if !valid || id.0 == u32::MAX {
            return ExprId(u32::MAX);
        }
        with alloc = self.alloc {
            self.exprs.get_mut().push(e);
        }
        self.expr_intern.insert(e, id);
        id
    }

    /// Construct `BVar(index)`.
    pub fn mk_bvar(&mut self, index: u32) -> ExprId {
        self.intern_expr(Expr::BVar(index))
    }

    /// Construct `FVar { id, ty }`.
    pub fn mk_fvar(&mut self, id: u32, ty: ExprId) -> ExprId {
        if id == u32::MAX {
            return ExprId(u32::MAX);
        }
        if self.next_fvar.is_some_and(|next| id >= next) {
            self.reserved_fvars.insert(id);
        }
        self.intern_expr(Expr::FVar { id, ty })
    }

    /// Allocate a fresh local, returning an invalid term on identifier exhaustion.
    pub fn mk_fresh_fvar(&mut self, ty: ExprId) -> (u32, ExprId) {
        self.try_mk_fresh_fvar(ty).unwrap_or((u32::MAX, ExprId(u32::MAX)))
    }

    pub(crate) fn try_mk_fresh_fvar(&mut self, ty: ExprId) -> Result<(u32, ExprId), KernelError> {
        while let Some(id) = self.next_fvar {
            self.next_fvar = id.checked_add(1);
            // Reserve MAX for the infallible builder’s exhaustion marker.
            if id != u32::MAX && !self.reserved_fvars.contains(&id) {
                let expr = self.intern_expr(Expr::FVar { id, ty });
                if expr.0 == u32::MAX {
                    return Err(KernelError::DepthExceeded);
                }
                return Ok((id, expr));
            }
        }
        Err(KernelError::DepthExceeded)
    }

    /// Construct `Sort(level)`.
    pub fn mk_sort(&mut self, level: LevelId) -> ExprId {
        self.intern_expr(Expr::Sort(level))
    }

    /// Construct `Prop = Sort 0`.
    pub fn mk_prop(&mut self) -> ExprId {
        let z = self.zero_level;
        self.mk_sort(z)
    }

    /// Construct `Type 0 = Sort 1`.
    pub fn mk_type0(&mut self) -> ExprId {
        let one = self.mk_level_succ(self.zero_level);
        self.mk_sort(one)
    }

    /// Construct `Const { name, levels }`.
    pub fn mk_const(&mut self, name: NameId, levels: &[LevelId]) -> ExprId {
        if levels.iter().any(|l| idx(l.0) >= self.levels.len()) {
            return ExprId(u32::MAX);
        }
        let Some(range) = self.push_level_range(levels) else {
            return ExprId(u32::MAX);
        };
        self.intern_expr(Expr::Const { name, levels: range })
    }

    /// Construct `App(f, a)`.
    pub fn mk_app(&mut self, f: ExprId, a: ExprId) -> ExprId {
        self.intern_expr(Expr::App(f, a))
    }

    /// Construct iterated application `(((f a_0) a_1) ... a_{n-1})`.
    pub fn mk_apps(&mut self, mut f: ExprId, args: &[ExprId]) -> ExprId {
        for &arg in args {
            f = self.mk_app(f, arg);
        }
        f
    }

    /// Construct `Lam { binder_ty, body }`.
    pub fn mk_lam(&mut self, binder_ty: ExprId, body: ExprId) -> ExprId {
        self.intern_expr(Expr::Lam { binder_ty, body })
    }

    /// Construct `ForallE { binder_ty, body }`.
    pub fn mk_forall(&mut self, binder_ty: ExprId, body: ExprId) -> ExprId {
        self.intern_expr(Expr::ForallE { binder_ty, body })
    }

    /// Construct a non-dependent arrow `dom → cod` (lifts loose `BVar`s in `cod` by `1`).
    pub fn mk_arrow(&mut self, dom: ExprId, cod: ExprId) -> Result<ExprId, KernelError> {
        let mut budget = self.budget();
        let lifted = self.subst_expr_rec(cod, SubstOp::Lift { amount: 1 }, 0, 0, &mut budget)?;
        let arrow = self.mk_forall(dom, lifted);
        self.checked_expr(arrow)
    }

    /// Construct `LetE { ty, val, body }`.
    pub fn mk_let(&mut self, ty: ExprId, val: ExprId, body: ExprId) -> ExprId {
        self.intern_expr(Expr::LetE { ty, val, body })
    }

    /// Construct `Lit(Literal::Nat(n))`.
    pub fn mk_lit_nat(&mut self, n: u64) -> ExprId {
        self.intern_expr(Expr::Lit(Literal::Nat(n)))
    }

    /// Construct `Lit(Literal::Str(s))`.
    pub fn mk_lit_str(&mut self, s: NameId) -> ExprId {
        self.intern_expr(Expr::Lit(Literal::Str(s)))
    }

    /// Construct `Proj { struct_name, field_idx, expr }`.
    pub fn mk_proj(&mut self, struct_name: NameId, field_idx: u32, expr: ExprId) -> ExprId {
        self.intern_expr(Expr::Proj { struct_name, field_idx, expr })
    }

    // -------------------------------------------------------------------------
    // De Bruijn Substitution, Lifting, Abstraction & Level Instantiation
    // -------------------------------------------------------------------------

    /// Shared binder-depth-tracking traversal for [`SubstOp::Lift`], [`SubstOp::Instantiate`],
    /// and [`SubstOp::AbstractFVar`].
    fn subst_expr_rec(
        &mut self,
        expr: ExprId,
        op: SubstOp,
        bvar_depth: u32,
        depth: u32,
        budget: &mut Budget,
    ) -> Result<ExprId, KernelError> {
        self.checked_expr(expr)?;
        budget.tick(depth)?;
        if let SubstOp::Lift { amount: 0 } = op {
            return Ok(expr);
        }
        let result: Result<ExprId, KernelError> = match self.expr(expr) {
            Expr::BVar(i) => match op {
                SubstOp::Lift { amount } => {
                    if i >= bvar_depth {
                        Ok(self.mk_bvar(i.checked_add(amount).ok_or(KernelError::DepthExceeded)?))
                    } else {
                        Ok(expr)
                    }
                }
                SubstOp::Instantiate { arg } => {
                    if i == bvar_depth {
                        if bvar_depth == 0 {
                            Ok(arg)
                        } else {
                            self.subst_expr_rec(
                                arg,
                                SubstOp::Lift { amount: bvar_depth },
                                0,
                                depth + 1,
                                budget,
                            )
                        }
                    } else if i > bvar_depth {
                        Ok(self.mk_bvar(i - 1))
                    } else {
                        Ok(expr)
                    }
                }
                SubstOp::AbstractFVar { .. } => {
                    if i >= bvar_depth {
                        Ok(self.mk_bvar(i.checked_add(1).ok_or(KernelError::DepthExceeded)?))
                    } else {
                        Ok(expr)
                    }
                }
            },
            Expr::FVar { id, .. } => match op {
                SubstOp::AbstractFVar { target_fvar } if id == target_fvar => {
                    Ok(self.mk_bvar(bvar_depth))
                }
                SubstOp::Lift { .. } | SubstOp::Instantiate { .. } | SubstOp::AbstractFVar { .. } => Ok(expr),
            },
            Expr::Sort(_) | Expr::Const { .. } | Expr::Lit(_) => Ok(expr),
            Expr::App(f, a) => {
                let f2 = self.subst_expr_rec(f, op, bvar_depth, depth + 1, budget)?;
                let a2 = self.subst_expr_rec(a, op, bvar_depth, depth + 1, budget)?;
                if f2 == f && a2 == a { Ok(expr) } else { Ok(self.mk_app(f2, a2)) }
            }
            Expr::Lam { binder_ty, body } => {
                let t2 = self.subst_expr_rec(binder_ty, op, bvar_depth, depth + 1, budget)?;
                let inner = bvar_depth.checked_add(1).ok_or(KernelError::DepthExceeded)?;
                let b2 = self.subst_expr_rec(body, op, inner, depth + 1, budget)?;
                if t2 == binder_ty && b2 == body { Ok(expr) } else { Ok(self.mk_lam(t2, b2)) }
            }
            Expr::ForallE { binder_ty, body } => {
                let t2 = self.subst_expr_rec(binder_ty, op, bvar_depth, depth + 1, budget)?;
                let inner = bvar_depth.checked_add(1).ok_or(KernelError::DepthExceeded)?;
                let b2 = self.subst_expr_rec(body, op, inner, depth + 1, budget)?;
                if t2 == binder_ty && b2 == body { Ok(expr) } else { Ok(self.mk_forall(t2, b2)) }
            }
            Expr::LetE { ty, val, body } => {
                let t2 = self.subst_expr_rec(ty, op, bvar_depth, depth + 1, budget)?;
                let v2 = self.subst_expr_rec(val, op, bvar_depth, depth + 1, budget)?;
                let inner = bvar_depth.checked_add(1).ok_or(KernelError::DepthExceeded)?;
                let b2 = self.subst_expr_rec(body, op, inner, depth + 1, budget)?;
                if t2 == ty && v2 == val && b2 == body {
                    Ok(expr)
                } else {
                    Ok(self.mk_let(t2, v2, b2))
                }
            }
            Expr::Proj { struct_name, field_idx, expr: inner } => {
                let x2 = self.subst_expr_rec(inner, op, bvar_depth, depth + 1, budget)?;
                if x2 == inner { Ok(expr) } else { Ok(self.mk_proj(struct_name, field_idx, x2)) }
            }
        };
        self.checked_expr(result?)
    }

    /// Substitute `BVar(0)` with `arg` in `expr`, shifting outer de Bruijn indices down by `1`.
    pub fn instantiate(&mut self, expr: ExprId, arg: ExprId) -> Result<ExprId, KernelError> {
        let mut budget = self.budget();
        self.instantiate_impl(expr, arg, 0, &mut budget)
    }

    #[inline]
    fn instantiate_impl(
        &mut self,
        expr: ExprId,
        arg: ExprId,
        depth: u32,
        budget: &mut Budget,
    ) -> Result<ExprId, KernelError> {
        self.checked_expr(arg)?;
        self.subst_expr_rec(expr, SubstOp::Instantiate { arg }, 0, depth, budget)
    }

    /// Abstract free variable `target_fvar` into `BVar(0)` (shifting existing `BVar`s up).
    pub fn abstract_fvar(&mut self, expr: ExprId, target_fvar: u32) -> Result<ExprId, KernelError> {
        if target_fvar == u32::MAX {
            return Err(KernelError::DepthExceeded);
        }
        let mut budget = self.budget();
        self.subst_expr_rec(expr, SubstOp::AbstractFVar { target_fvar }, 0, 0, &mut budget)
    }

    /// Instantiate universe level parameters `params` with `args` throughout `expr`.
    pub fn instantiate_levels(
        &mut self,
        expr: ExprId,
        params: &[NameId],
        args: &[LevelId],
    ) -> Result<ExprId, KernelError> {
        self.checked_expr(expr)?;
        self.check_level_args(params, args)?;
        let mut budget = self.budget();
        if params.is_empty() {
            budget.tick(0)?;
            return Ok(expr);
        }
        self.instantiate_levels_rec(expr, params, args, 0, &mut budget)
    }

    fn instantiate_levels_rec(
        &mut self,
        expr: ExprId,
        params: &[NameId],
        args: &[LevelId],
        depth: u32,
        budget: &mut Budget,
    ) -> Result<ExprId, KernelError> {
        budget.tick(depth)?;
        let result: Result<ExprId, KernelError> = match self.expr(expr) {
            Expr::BVar(_) | Expr::Lit(_) => Ok(expr),
            Expr::FVar { id, ty } => {
                let ty2 = self.instantiate_levels_rec(ty, params, args, depth + 1, budget)?;
                if ty2 == ty { Ok(expr) } else { Ok(self.mk_fvar(id, ty2)) }
            }
            Expr::Sort(l) => {
                budget.tick(depth + 1)?;
                let l2 = self.subst_level_with_checked_args(l, params, args)?;
                if l2 == l { Ok(expr) } else { Ok(self.mk_sort(l2)) }
            }
            Expr::Const { name, levels } => {
                if levels.len == 0 {
                    return Ok(expr);
                }
                // Check the full width before allocating the substituted argument list.
                if levels.len > budget.fuel {
                    return Err(KernelError::FuelExhausted);
                }
                with alloc = self.alloc {
                    let mut new_lvls = guard(Vec::with_capacity(idx(levels.len).min(1024)), alloc);
                    let mut changed = false;
                    for i in 0..levels.len {
                        budget.tick(depth + 1)?;
                        let old = *self.const_levels(levels).get(idx(i)).ok_or(KernelError::DepthExceeded)?;
                        let new = self.subst_level_with_checked_args(old, params, args)?;
                        if new != old {
                            changed = true;
                        }
                        new_lvls.get_mut().push(new);
                    }
                    Ok(if changed { self.mk_const(name, new_lvls.as_slice()) } else { expr })
                }
            }
            Expr::App(f, a) => {
                let f2 = self.instantiate_levels_rec(f, params, args, depth + 1, budget)?;
                let a2 = self.instantiate_levels_rec(a, params, args, depth + 1, budget)?;
                if f2 == f && a2 == a { Ok(expr) } else { Ok(self.mk_app(f2, a2)) }
            }
            Expr::Lam { binder_ty, body } => {
                let t2 = self.instantiate_levels_rec(binder_ty, params, args, depth + 1, budget)?;
                let b2 = self.instantiate_levels_rec(body, params, args, depth + 1, budget)?;
                if t2 == binder_ty && b2 == body { Ok(expr) } else { Ok(self.mk_lam(t2, b2)) }
            }
            Expr::ForallE { binder_ty, body } => {
                let t2 = self.instantiate_levels_rec(binder_ty, params, args, depth + 1, budget)?;
                let b2 = self.instantiate_levels_rec(body, params, args, depth + 1, budget)?;
                if t2 == binder_ty && b2 == body { Ok(expr) } else { Ok(self.mk_forall(t2, b2)) }
            }
            Expr::LetE { ty, val, body } => {
                let t2 = self.instantiate_levels_rec(ty, params, args, depth + 1, budget)?;
                let v2 = self.instantiate_levels_rec(val, params, args, depth + 1, budget)?;
                let b2 = self.instantiate_levels_rec(body, params, args, depth + 1, budget)?;
                if t2 == ty && v2 == val && b2 == body {
                    Ok(expr)
                } else {
                    Ok(self.mk_let(t2, v2, b2))
                }
            }
            Expr::Proj { struct_name, field_idx, expr: inner } => {
                let x2 = self.instantiate_levels_rec(inner, params, args, depth + 1, budget)?;
                if x2 == inner { Ok(expr) } else { Ok(self.mk_proj(struct_name, field_idx, x2)) }
            }
        };
        self.checked_expr(result?)
    }

    fn instantiate_levels_from_ranges(
        &mut self,
        expr: ExprId,
        param_range: NameRange,
        arg_range: LevelRange,
        depth: u32,
        budget: &mut Budget,
    ) -> Result<ExprId, KernelError> {
        let levels = self.checked_levels(arg_range).ok_or(KernelError::DepthExceeded)?;
        if param_range.len != arg_range.len {
            return Err(KernelError::DepthExceeded);
        }
        if param_range.len == 0 {
            budget.tick(depth)?;
            return self.checked_expr(expr);
        }
        with alloc = self.alloc {
            let params = guard(Vec::from_slice(self.name_slice(param_range)), alloc);
            let args = guard(Vec::from_slice(levels), alloc);
            self.instantiate_levels_rec(expr, params.as_slice(), args.as_slice(), depth, budget)
        }
    }

    /// Check that `expr` has no unbound de Bruijn variables and all universe parameters
    /// occurring in it are declared in `allowed_params`.
    fn validate_closed_and_levels(
        &self,
        expr: ExprId,
        allowed_params: &[NameId],
        bvar_depth: u32,
        depth: u32,
        budget: &mut Budget,
    ) -> Result<(), KernelError> {
        budget.tick(depth)?;
        match self.expr(expr) {
            Expr::BVar(i) => {
                if i >= bvar_depth {
                    return Err(KernelError::LooseBVar(i - bvar_depth));
                }
                Ok(())
            }
            Expr::FVar { id, .. } => Err(KernelError::LooseBVar(id)),
            Expr::Sort(l) => self.validate_level_params(l, allowed_params, depth + 1, budget),
            Expr::Const { levels, .. } => {
                for &l in self.checked_levels(levels).ok_or(KernelError::DepthExceeded)? {
                    self.validate_level_params(l, allowed_params, depth + 1, budget)?;
                }
                Ok(())
            }
            Expr::App(f, a) => {
                self.validate_closed_and_levels(f, allowed_params, bvar_depth, depth + 1, budget)?;
                self.validate_closed_and_levels(a, allowed_params, bvar_depth, depth + 1, budget)
            }
            Expr::Lam { binder_ty, body } | Expr::ForallE { binder_ty, body } => {
                self.validate_closed_and_levels(
                    binder_ty,
                    allowed_params,
                    bvar_depth,
                    depth + 1,
                    budget,
                )?;
                self.validate_closed_and_levels(
                    body,
                    allowed_params,
                    bvar_depth.checked_add(1).ok_or(KernelError::DepthExceeded)?,
                    depth + 1,
                    budget,
                )
            }
            Expr::LetE { ty, val, body } => {
                self.validate_closed_and_levels(ty, allowed_params, bvar_depth, depth + 1, budget)?;
                self.validate_closed_and_levels(
                    val,
                    allowed_params,
                    bvar_depth,
                    depth + 1,
                    budget,
                )?;
                self.validate_closed_and_levels(
                    body,
                    allowed_params,
                    bvar_depth.checked_add(1).ok_or(KernelError::DepthExceeded)?,
                    depth + 1,
                    budget,
                )
            }
            Expr::Lit(_) => Ok(()),
            Expr::Proj { expr: inner, .. } => {
                self.validate_closed_and_levels(inner, allowed_params, bvar_depth, depth + 1, budget)
            }
        }
    }

    fn validate_level_params(
        &self,
        l: LevelId,
        allowed: &[NameId],
        depth: u32,
        budget: &mut Budget,
    ) -> Result<(), KernelError> {
        // A small level can have a large arena ID. Allocate only for visited nodes.
        let mut best_depth = ABTreeMap::new_in(self.alloc);
        self.validate_level_params_rec(l, allowed, depth, &mut best_depth, budget)
    }

    fn validate_level_params_rec(
        &self,
        l: LevelId,
        allowed: &[NameId],
        depth: u32,
        best_depth: &mut ABTreeMap<'a, LevelId, u32>,
        budget: &mut Budget,
    ) -> Result<(), KernelError> {
        budget.tick(depth)?;
        if let Some(&prev) = best_depth.get(&l) {
            // A deeper successful walk had less room for every descendant.
            if depth <= prev {
                return Ok(());
            }
        }
        match self.level(l) {
            Level::Zero => return Ok(()),
            Level::Param(p) => {
                if !allowed.contains(&p) {
                    return Err(KernelError::UnknownLevelParam(p));
                }
                return Ok(());
            }
            Level::Succ(u) => self.validate_level_params_rec(u, allowed, depth + 1, best_depth, budget)?,
            Level::Max(u, v) | Level::IMax(u, v) => {
                self.validate_level_params_rec(u, allowed, depth + 1, best_depth, budget)?;
                self.validate_level_params_rec(v, allowed, depth + 1, best_depth, budget)?;
            }
        }
        best_depth.insert(l, depth);
        Ok(())
    }

    // -------------------------------------------------------------------------
    // WHNF Reduction (beta, zeta, delta, iota, projection)
    // -------------------------------------------------------------------------

    /// Unpack an application spine `(((head a_0) a_1) ... a_{n-1})` into `(head, [a_0, ..., a_{n-1}])`.
    pub(crate) fn unpack_app_spine(&self, mut e: ExprId) -> (ExprId, Guarded<'a, Vec<ExprId>>) {
        with alloc = self.alloc {
            let mut rev_args = guard(Vec::new(), alloc);
            while let Expr::App(f, a) = self.expr(e) {
                rev_args.get_mut().push(a);
                e = f;
            }
            rev_args.get_mut().reverse();
            (e, rev_args)
        }
    }

    /// Match a constant application directly, reducing only if its shape did not match.
    pub(crate) fn match_const_app<T>(
        &mut self,
        expr: ExprId,
        target: NameId,
        project: impl Fn(&[LevelId], &[ExprId]) -> Option<T>,
    ) -> Option<T> {
        let try_one = |env: &Self, e| {
            let (head, args) = env.unpack_app_spine(e);
            let Expr::Const { name, levels } = env.expr(head) else { return None };
            if name != target {
                return None;
            }
            project(env.checked_levels(levels)?, args.as_slice())
        };
        if let Some(result) = try_one(self, expr) {
            return Some(result);
        }
        let reduced = self.whnf(expr).ok()?;
        if reduced != expr { try_one(self, reduced) } else { None }
    }

    /// Search for a specific free variable, or any free variable when target is None.
    /// A depth bound alone permits exponential visits to shared subterms.
    pub(crate) fn contains_fvar(
        &self,
        e: ExprId,
        target: Option<u32>,
        depth: u32,
    ) -> Result<bool, KernelError> {
        self.contains_fvar_rec(e, target, depth, &mut self.budget())
    }

    fn contains_fvar_rec(
        &self,
        e: ExprId,
        target: Option<u32>,
        depth: u32,
        budget: &mut Budget,
    ) -> Result<bool, KernelError> {
        budget.tick(depth)?;
        self.checked_expr(e)?;
        let mut contains = |child| self.contains_fvar_rec(child, target, depth + 1, budget);
        Ok(match self.expr(e) {
            Expr::FVar { id, .. } => target.is_none() || target == Some(id),
            Expr::BVar(_) | Expr::Sort(_) | Expr::Const { .. } | Expr::Lit(_) => false,
            Expr::App(f, a) => contains(f)? || contains(a)?,
            Expr::Lam { binder_ty, body } | Expr::ForallE { binder_ty, body } => {
                contains(binder_ty)? || contains(body)?
            }
            Expr::LetE { ty, val, body } => contains(ty)? || contains(val)? || contains(body)?,
            Expr::Proj { expr, .. } => contains(expr)?,
        })
    }

    /// Reduce `e` to Weak Head Normal Form (beta, zeta, delta, iota, projection).
    ///
    /// Opaque `Theorem` definitions are never unfolded.
    pub fn whnf(&mut self, e: ExprId) -> Result<ExprId, KernelError> {
        let mut budget = self.budget();
        self.whnf_impl(e, true, 0, &mut budget)
    }

    fn whnf_impl(
        &mut self,
        mut e: ExprId,
        unfold_delta: bool,
        depth: u32,
        budget: &mut Budget,
    ) -> Result<ExprId, KernelError> {
        loop {
            budget.tick(depth)?;
            self.checked_expr(e)?;
            let (head, args_storage) = self.unpack_app_spine(e);
            let args = args_storage.get();
            match self.expr(head) {
                Expr::Lam { body, .. } => {
                    // Beta-reduction.
                    let Some((&arg, rest)) = args.as_slice().split_first() else {
                        return Ok(e);
                    };
                    let reduced = self.instantiate_impl(body, arg, depth + 1, budget)?;
                    e = self.mk_apps(reduced, rest);
                }
                Expr::LetE { val, body, .. } => {
                    // Zeta-reduction.
                    let reduced = self.instantiate_impl(body, val, depth + 1, budget)?;
                    e = self.mk_apps(reduced, args.as_slice());
                }
                Expr::Proj { struct_name, field_idx, expr: target } => {
                    // Structure projection reduction.
                    let target_whnf = self.whnf_impl(target, true, depth + 1, budget)?;
                    let (t_head, t_args_storage) = self.unpack_app_spine(target_whnf);
                    let t_args = t_args_storage.get();
                    let Expr::Const { name: ctor_name, .. } = self.expr(t_head) else {
                        return Ok(e);
                    };
                    let Some(&StoredDecl::Ctor { ind_name, num_params, num_fields, .. }) =
                        self.decls.get(&ctor_name)
                    else {
                        return Ok(e);
                    };
                    if ind_name == struct_name && field_idx < num_fields
                        && t_args.len().checked_sub(idx(num_params)) == Some(idx(num_fields))
                    {
                        if let Some(&arg) = t_args.as_slice().get(idx(num_params)..)
                            .and_then(|fields| fields.get(idx(field_idx)))
                        {
                            e = self.mk_apps(arg, args.as_slice());
                            continue;
                        }
                    }
                    return Ok(e);
                }
                Expr::Const { name, levels } => {
                    let Some(&decl) = self.decls.get(&name) else {
                        return Ok(e);
                    };
                    match decl {
                        StoredDecl::Def { level_params, value, is_theorem: false, .. }
                            if unfold_delta =>
                        {
                            // Delta-unfolding (only non-theorem defs).
                            if levels.len != level_params.len {
                                return Err(KernelError::LevelParamCountMismatch {
                                    name,
                                    expected: level_params.len,
                                    got: levels.len,
                                });
                            }
                            let unfolded = self.instantiate_levels_from_ranges(
                                value,
                                level_params,
                                levels,
                                depth + 1,
                                budget,
                            )?;
                            e = self.mk_apps(unfolded, args.as_slice());
                        }
                        StoredDecl::Recursor {
                            ind_name,
                            num_params,
                            num_indices,
                            num_motives,
                            num_minors,
                            level_params,
                            rules,
                            ..
                        } => {
                            // Iota-reduction: recursor applied to a constructor (or Nat literal).
                            let prefix = num_params
                                .checked_add(num_motives)
                                .and_then(|n| n.checked_add(num_minors))
                                .ok_or(KernelError::InvalidInductive(ind_name))?;
                            let prefix_len = idx(prefix);
                            let major_idx = idx(prefix.checked_add(num_indices)
                                .ok_or(KernelError::InvalidInductive(ind_name))?);
                            let Some((&major, rest)) = args.as_slice().get(major_idx..)
                                .and_then(|tail| tail.split_first()) else {
                                return Ok(e);
                            };
                            let prefix = args.as_slice().get(..prefix_len)
                                .ok_or(KernelError::InvalidInductive(ind_name))?;
                            if levels.len != level_params.len {
                                return Err(KernelError::LevelParamCountMismatch {
                                    name,
                                    expected: level_params.len,
                                    got: levels.len,
                                });
                            }
                            let major_whnf =
                                self.whnf_impl(major, true, depth + 1, budget)?;
                            if let Some(reduced) = self.try_reduce_recursor(
                                ind_name,
                                level_params,
                                levels,
                                rules,
                                prefix,
                                major_whnf,
                                rest,
                                depth + 1,
                                budget,
                            )? {
                                e = reduced;
                                continue;
                            }
                            return Ok(e);
                        }
                        StoredDecl::Quot { .. } => {
                            // Quot.lift f h (Quot.mk r a) ~> f a
                            if self.name_str(name) == "Quot.lift" {
                                let [_, _, _, f, _, major, rest @ ..] = args.as_slice() else {
                                    return Ok(e);
                                };
                                let major_whnf =
                                    self.whnf_impl(*major, true, depth + 1, budget)?;
                                let (m_head, m_args_storage) = self.unpack_app_spine(major_whnf);
                                let m_args = m_args_storage.get();
                                if let Expr::Const { name: mk_name, .. } = self.expr(m_head) {
                                    if self.name_str(mk_name) == "Quot.mk"
                                        && matches!(self.decls.get(&mk_name), Some(StoredDecl::Quot { .. }))
                                    {
                                        let &[_, _, a] = m_args.as_slice() else {
                                            return Ok(e);
                                        };
                                        let f_a = self.mk_app(*f, a);
                                        e = self.mk_apps(f_a, rest);
                                        continue;
                                    }
                                }
                            }
                            return Ok(e);
                        }
                        StoredDecl::Def { .. }
                        | StoredDecl::Axiom { .. }
                        | StoredDecl::Ctor { .. }
                        | StoredDecl::Inductive { .. } => return Ok(e),
                    }
                }
                Expr::App(..)
                | Expr::ForallE { .. }
                | Expr::FVar { .. }
                | Expr::Sort(_)
                | Expr::Lit(_)
                | Expr::BVar(_) => return Ok(e),
            }
        }
    }

    fn try_reduce_recursor(
        &mut self,
        ind_name: NameId,
        rec_level_params: NameRange,
        rec_levels: LevelRange,
        rules: RuleRange,
        prefix: &[ExprId],
        major_whnf: ExprId,
        rest: &[ExprId],
        depth: u32,
        budget: &mut Budget,
    ) -> Result<Option<ExprId>, KernelError> {
        budget.tick(depth)?;
        // Use the same constructor and arity checks for literal and explicit majors.
        let major_whnf = self.expand_nat_literal(major_whnf, depth + 1, budget)?.unwrap_or(major_whnf);
        let (m_head, m_args_storage) = self.unpack_app_spine(major_whnf);
        let m_args = m_args_storage.get();
        let Expr::Const { name: ctor_name, .. } = self.expr(m_head) else {
            return Ok(None);
        };
        let Some(&StoredDecl::Ctor {
            ind_name: ctor_ind,
            num_params: ctor_num_params,
            num_fields: ctor_num_fields,
            ..
        }) = self.decls.get(&ctor_name)
        else {
            return Ok(None);
        };
        if ctor_ind != ind_name {
            return Ok(None);
        }
        let matched_rule =
            self.rule_slice(rules).iter().copied().find(|r| r.ctor_name == ctor_name);
        let Some(rule) = matched_rule else {
            return Ok(None);
        };
        if rule.nfields != ctor_num_fields
            || m_args.len().checked_sub(idx(ctor_num_params)) != Some(idx(ctor_num_fields))
        {
            return Ok(None);
        }
        let Some(fields) = m_args.as_slice().get(idx(ctor_num_params)..)
            .and_then(|tail| tail.get(..idx(rule.nfields))) else {
            return Ok(None);
        };

        let rhs_inst = self.instantiate_levels_from_ranges(
            rule.rhs,
            rec_level_params,
            rec_levels,
            depth + 1,
            budget,
        )?;
        let mut res = self.mk_apps(rhs_inst, prefix);
        res = self.mk_apps(res, fields);
        res = self.mk_apps(res, rest);
        Ok(Some(res))
    }

    // -------------------------------------------------------------------------
    // Definitional Equality (proof irrelevance, eta, lazy delta, Nat literals)
    // -------------------------------------------------------------------------

    /// Check whether `a` and `b` are definitionally equal in Lean 4's kernel.
    pub fn is_def_eq(&mut self, a: ExprId, b: ExprId) -> Result<bool, KernelError> {
        let mut budget = self.budget();
        // Internal conversion assumes checked operands (in particular for proof irrelevance).
        self.infer_type_impl(a, false, 0, &mut budget)?;
        if b != a {
            self.infer_type_impl(b, false, 0, &mut budget)?;
        }
        self.is_def_eq_impl(a, b, 0, &mut budget)
    }

    fn is_def_eq_impl(
        &mut self,
        a: ExprId,
        b: ExprId,
        depth: u32,
        budget: &mut Budget,
    ) -> Result<bool, KernelError> {
        budget.tick(depth)?;
        self.checked_expr(a)?;
        self.checked_expr(b)?;
        // Even equal Sort IDs must satisfy the current universe depth bound.
        if let (Expr::Sort(u), Expr::Sort(v)) = (self.expr(a), self.expr(b)) {
            return self.level_eq_checked(u, v);
        }
        if a == b {
            return Ok(true);
        }

        // Proof irrelevance: if `a : P`, `b : Q`, `P : Prop`, and `P ≡ Q`, then `a ≡ b`.
        if self.is_def_eq_proof_irrel(a, b, depth + 1, budget)? {
            return Ok(true);
        }

        // Reduce both sides using non-delta WHNF first (beta, zeta, iota, proj).
        let a1 = self.whnf_impl(a, false, depth + 1, budget)?;
        let b1 = self.whnf_impl(b, false, depth + 1, budget)?;
        if a1 == b1 && !matches!(self.expr(a1), Expr::Sort(_)) {
            return Ok(true);
        }

        // Direct structural match on core constructors.
        match (self.expr(a1), self.expr(b1)) {
            (Expr::Sort(u), Expr::Sort(v)) => return self.level_eq_checked(u, v),
            (Expr::BVar(i), Expr::BVar(j)) => return Ok(i == j),
            // Interned identity includes the local type as well as its numeric ID.
            (Expr::FVar { .. }, Expr::FVar { .. }) => return Ok(a1 == b1),
            (Expr::Lit(l1), Expr::Lit(l2)) => return Ok(l1 == l2),
            (
                Expr::Lam { binder_ty: t1, body: e1 },
                Expr::Lam { binder_ty: t2, body: e2 },
            )
            | (
                Expr::ForallE { binder_ty: t1, body: e1 },
                Expr::ForallE { binder_ty: t2, body: e2 },
            ) => {
                if !self.is_def_eq_impl(t1, t2, depth + 1, budget)? {
                    return Ok(false);
                }
                let (_, x) = self.try_mk_fresh_fvar(t1)?;
                let e1_x = self.instantiate_impl(e1, x, depth + 1, budget)?;
                let e2_x = self.instantiate_impl(e2, x, depth + 1, budget)?;
                return self.is_def_eq_impl(e1_x, e2_x, depth + 1, budget);
            }
            (Expr::BVar(_) | Expr::Sort(_) | Expr::Lit(_) | Expr::App(..), _)
            | (Expr::Lam { .. } | Expr::ForallE { .. } | Expr::FVar { .. }, _)
            | (Expr::Const { .. } | Expr::Proj { .. } | Expr::LetE { .. }, _) => {}
        }

        // Lazy delta-unfolding and spine comparison.
        if let Some(eq) = self.is_def_eq_delta_or_spine(a1, b1, depth + 1, budget)? {
            return Ok(eq);
        }

        // Full WHNF (including delta) on both sides for eta, Nat-literal expansion, and final compare.
        let a2 = self.whnf_impl(a1, true, depth + 1, budget)?;
        let b2 = self.whnf_impl(b1, true, depth + 1, budget)?;
        if a2 != a1 || b2 != b1 {
            return self.is_def_eq_impl(a2, b2, depth + 1, budget);
        }

        // Nat literal vs `Nat.zero` / `Nat.succ` constructor equivalence.
        if let Some(a_exp) = self.expand_nat_literal(a2, depth + 1, budget)? {
            return self.is_def_eq_impl(a_exp, b2, depth + 1, budget);
        }
        if let Some(b_exp) = self.expand_nat_literal(b2, depth + 1, budget)? {
            return self.is_def_eq_impl(a2, b_exp, depth + 1, budget);
        }

        // Eta-equivalence: `(fun x : A => body) ≡ f` iff `body ≡ f x` for fresh `x : A`.
        if let Expr::Lam { binder_ty, body } = self.expr(a2) {
            return self.is_def_eq_eta(binder_ty, body, b2, depth + 1, budget);
        }
        if let Expr::Lam { binder_ty, body } = self.expr(b2) {
            return self.is_def_eq_eta(binder_ty, body, a2, depth + 1, budget);
        }

        Ok(false)
    }

    fn is_def_eq_proof_irrel(
        &mut self,
        a: ExprId,
        b: ExprId,
        depth: u32,
        budget: &mut Budget,
    ) -> Result<bool, KernelError> {
        budget.tick(depth)?;
        // Sorts and ForallE are types/propositions themselves (their type is `Sort _`, never a
        // proof of a `Prop`).
        for expr in [self.expr(a), self.expr(b)] {
            if matches!(expr, Expr::Sort(_) | Expr::ForallE { .. } | Expr::BVar(_)) {
                return Ok(false);
            }
        }

        let ty_a = self.infer_type_impl(a, true, depth + 1, budget)?;
        if !self.is_prop_type_impl(ty_a, depth + 1, budget)? {
            return Ok(false);
        }
        let ty_b = self.infer_type_impl(b, true, depth + 1, budget)?;
        if ty_a != ty_b && !self.is_prop_type_impl(ty_b, depth + 1, budget)? {
            return Ok(false);
        }
        self.is_def_eq_impl(ty_a, ty_b, depth + 1, budget)
    }

    /// Check whether `ty` is a `Prop` (i.e. `ty : Sort 0`).
    fn is_prop_type_impl(
        &mut self,
        ty: ExprId,
        depth: u32,
        budget: &mut Budget,
    ) -> Result<bool, KernelError> {
        budget.tick(depth)?;
        let sort_expr = self.infer_type_impl(ty, true, depth + 1, budget)?;
        let sort_whnf = self.whnf_impl(sort_expr, true, depth + 1, budget)?;
        let Expr::Sort(lvl) = self.expr(sort_whnf) else {
            return Ok(false);
        };
        self.level_eq_checked(lvl, self.zero_level)
    }

    fn is_def_eq_eta(
        &mut self,
        binder_ty: ExprId,
        body: ExprId,
        other: ExprId,
        depth: u32,
        budget: &mut Budget,
    ) -> Result<bool, KernelError> {
        budget.tick(depth)?;
        // Verify `other` has a function type whose domain matches `binder_ty`.
        let other_ty = self.infer_type_impl(other, true, depth + 1, budget)?;
        let other_ty_whnf = self.whnf_impl(other_ty, true, depth + 1, budget)?;
        let Expr::ForallE { binder_ty: dom, .. } = self.expr(other_ty_whnf) else {
            return Ok(false);
        };
        if !self.is_def_eq_impl(binder_ty, dom, depth + 1, budget)? {
            return Ok(false);
        }
        let (_, x) = self.try_mk_fresh_fvar(binder_ty)?;
        let lhs = self.instantiate_impl(body, x, depth + 1, budget)?;
        let rhs = self.mk_app(other, x);
        self.is_def_eq_impl(lhs, rhs, depth + 1, budget)
    }

    // Literal syntax is an implicit constructor. A declaration named Nat alone
    // could be empty, a proposition, or have unrelated reduction rules.
    fn nat_schema(&mut self) -> Result<(ExprId, NameId, NameId), KernelError> {
        let nat = self.intern_name("Nat");
        let Some(&StoredDecl::Inductive { ty, num_params: 0, level_params, ctors }) =
            self.decls.get(&nat) else {
            return Err(KernelError::InvalidInductive(nat));
        };
        let &[zero, succ] = self.name_slice(ctors) else {
            return Err(KernelError::InvalidInductive(nat));
        };
        let Expr::Sort(level) = self.expr(ty) else {
            return Err(KernelError::InvalidInductive(nat));
        };
        let one = self.mk_level_succ(self.zero_level);
        if level_params.len != 0 || (level != one && !self.level_eq_checked(level, one)?)
            || self.name_str(zero) != "Nat.zero" || self.name_str(succ) != "Nat.succ"
        {
            return Err(KernelError::InvalidInductive(nat));
        }
        let nat_ty = self.mk_const(nat, &[]);
        let succ_ty = self.mk_forall(nat_ty, nat_ty);
        for (ctor, fields, expected) in [(zero, 0, nat_ty), (succ, 1, succ_ty)] {
            let Some(&StoredDecl::Ctor { ind_name, num_fields, ty, .. }) = self.decls.get(&ctor)
            else {
                return Err(KernelError::InvalidInductive(nat));
            };
            if ind_name != nat || num_fields != fields || ty != expected {
                return Err(KernelError::InvalidInductive(nat));
            }
        }
        Ok((nat_ty, zero, succ))
    }

    fn expand_nat_literal(
        &mut self,
        e: ExprId,
        depth: u32,
        budget: &mut Budget,
    ) -> Result<Option<ExprId>, KernelError> {
        let Expr::Lit(Literal::Nat(n)) = self.expr(e) else {
            return Ok(None);
        };
        budget.tick(depth)?;
        let (_, zero, succ) = self.nat_schema()?;
        let expanded = if n == 0 {
            self.mk_const(zero, &[])
        } else {
            let succ_c = self.mk_const(succ, &[]);
            let pred = self.mk_lit_nat(n - 1);
            self.mk_app(succ_c, pred)
        };
        Ok(Some(self.checked_expr(expanded)?))
    }

    fn def_height(&self, e: ExprId) -> Option<(NameId, LevelRange, NameRange, ExprId, u32)> {
        let Expr::Const { name, levels } = self.expr(e) else {
            return None;
        };
        let &StoredDecl::Def { level_params, value, is_theorem: false, height, .. } = self.decls.get(&name)? else {
            return None;
        };
        Some((name, levels, level_params, value, height))
    }

    fn is_def_eq_delta_or_spine(
        &mut self,
        a: ExprId,
        b: ExprId,
        depth: u32,
        budget: &mut Budget,
    ) -> Result<Option<bool>, KernelError> {
        budget.tick(depth)?;
        let (h1, args1_storage) = self.unpack_app_spine(a);
        let args1 = args1_storage.get();
        let (h2, args2_storage) = self.unpack_app_spine(b);
        let args2 = args2_storage.get();

        let d1 = self.def_height(h1);
        let d2 = self.def_height(h2);

        // If heads are syntactically compatible and arities match, try structural arg comparison
        // before unfolding any definitions.
        let same_head = match (self.expr(h1), self.expr(h2)) {
            (
                Expr::Const { name: n1, levels: l1 },
                Expr::Const { name: n2, levels: l2 },
            ) if n1 == n2 && l1.len == l2.len => {
                let mut ok = true;
                for i in 0..l1.len {
                    budget.tick(depth + 1)?;
                    let u = *self.const_levels(l1).get(idx(i)).ok_or(KernelError::DepthExceeded)?;
                    let v = *self.const_levels(l2).get(idx(i)).ok_or(KernelError::DepthExceeded)?;
                    if !self.level_eq_checked(u, v)? {
                        ok = false;
                        break;
                    }
                }
                ok
            }
            (Expr::FVar { .. }, Expr::FVar { .. }) => h1 == h2,
            (
                Expr::Proj { struct_name: s1, field_idx: f1, expr: e1 },
                Expr::Proj { struct_name: s2, field_idx: f2, expr: e2 },
            ) if s1 == s2 && f1 == f2 => self.is_def_eq_impl(e1, e2, depth + 1, budget)?,
            (Expr::BVar(_) | Expr::Sort(_) | Expr::Lit(_) | Expr::App(..), _)
            | (Expr::Lam { .. } | Expr::ForallE { .. } | Expr::FVar { .. }, _)
            | (Expr::Const { .. } | Expr::Proj { .. } | Expr::LetE { .. }, _) => false,
        };

        if same_head && args1.len() == args2.len() {
            let mut all_eq = true;
            for (&left, &right) in args1.iter().zip(args2.iter()) {
                if !self.is_def_eq_impl(left, right, depth + 1, budget)? {
                    all_eq = false;
                    break;
                }
            }
            if all_eq {
                return Ok(Some(true));
            }
        }

        // Lazy delta unfolding: unfold whichever definition has the greater definition height
        // (or both if they are the same definition whose arguments differed).
        match (d1, d2) {
            (Some((n1, l1, lp1, v1, ht1)), Some((n2, l2, lp2, v2, ht2))) => {
                if ht1 > ht2 {
                    let a_unf = self.unfold_const_app(n1, l1, lp1, v1, args1.as_slice(), depth + 1, budget)?;
                    Ok(Some(self.is_def_eq_impl(a_unf, b, depth + 1, budget)?))
                } else if ht2 > ht1 {
                    let b_unf = self.unfold_const_app(n2, l2, lp2, v2, args2.as_slice(), depth + 1, budget)?;
                    Ok(Some(self.is_def_eq_impl(a, b_unf, depth + 1, budget)?))
                } else {
                    let a_unf = self.unfold_const_app(n1, l1, lp1, v1, args1.as_slice(), depth + 1, budget)?;
                    let b_unf = self.unfold_const_app(n2, l2, lp2, v2, args2.as_slice(), depth + 1, budget)?;
                    Ok(Some(self.is_def_eq_impl(a_unf, b_unf, depth + 1, budget)?))
                }
            }
            (Some((n1, l1, lp1, v1, _)), None) => {
                let a_unf = self.unfold_const_app(n1, l1, lp1, v1, args1.as_slice(), depth + 1, budget)?;
                Ok(Some(self.is_def_eq_impl(a_unf, b, depth + 1, budget)?))
            }
            (None, Some((n2, l2, lp2, v2, _))) => {
                let b_unf = self.unfold_const_app(n2, l2, lp2, v2, args2.as_slice(), depth + 1, budget)?;
                Ok(Some(self.is_def_eq_impl(a, b_unf, depth + 1, budget)?))
            }
            (None, None) => Ok(None),
        }
    }

    fn unfold_const_app(
        &mut self,
        name: NameId,
        levels: LevelRange,
        level_params: NameRange,
        value: ExprId,
        args: &[ExprId],
        depth: u32,
        budget: &mut Budget,
    ) -> Result<ExprId, KernelError> {
        budget.tick(depth)?;
        if levels.len != level_params.len {
            return Err(KernelError::LevelParamCountMismatch {
                name,
                expected: level_params.len,
                got: levels.len,
            });
        }
        let unfolded =
            self.instantiate_levels_from_ranges(value, level_params, levels, depth + 1, budget)?;
        Ok(self.mk_apps(unfolded, args))
    }

    // -------------------------------------------------------------------------
    // Bidirectional Type Checker
    // -------------------------------------------------------------------------

    /// Infer and fully check the type of `e`.
    pub fn infer_type(&mut self, e: ExprId) -> Result<ExprId, KernelError> {
        let mut budget = self.budget();
        self.infer_type_impl(e, false, 0, &mut budget)
    }

    /// Infer the type of `e` and reduce it to `Sort(u)`, returning normalized `u`.
    pub fn infer_sort(&mut self, e: ExprId) -> Result<LevelId, KernelError> {
        let mut budget = self.budget();
        self.infer_sort_impl(e, false, 0, &mut budget)
    }

    /// Infer the type of `e` and reduce it to a `Sort(u)`, returning `u`.
    fn infer_sort_impl(
        &mut self,
        e: ExprId,
        infer_only: bool,
        depth: u32,
        budget: &mut Budget,
    ) -> Result<LevelId, KernelError> {
        budget.tick(depth)?;
        let ty = self.infer_type_impl(e, infer_only, depth + 1, budget)?;
        let ty_whnf = self.whnf_impl(ty, true, depth + 1, budget)?;
        let Expr::Sort(lvl) = self.expr(ty_whnf) else {
            return Err(KernelError::NotASort { expr: e, ty: ty_whnf });
        };
        let level = self.normalize_level_rec_checked(lvl, 0)?;
        if !infer_only {
            *budget.type_slot(e)? = Some(e);
        }
        Ok(level)
    }

    fn infer_type_impl(
        &mut self,
        e: ExprId,
        infer_only: bool,
        depth: u32,
        budget: &mut Budget,
    ) -> Result<ExprId, KernelError> {
        budget.tick(depth)?;
        let result: Result<ExprId, KernelError> = match self.expr(e) {
            Expr::BVar(i) => Err(KernelError::LooseBVar(i)),
            Expr::FVar { ty, .. } => {
                if !infer_only && *budget.type_slot(ty)? != Some(ty) {
                    self.infer_sort_impl(ty, false, depth + 1, budget)?;
                }
                Ok(ty)
            }
            Expr::Sort(u) => {
                // Sort(u) : Sort(Succ u) — strictly stratified, prevents Girard's paradox.
                let u_norm = self.normalize_level_rec_checked(u, 0)?;
                let succ = self.mk_level_succ(u_norm);
                Ok(self.mk_sort(succ))
            }
            Expr::Const { name, levels } => {
                let Some(&decl) = self.decls.get(&name) else {
                    return Err(KernelError::UnknownConst(name));
                };
                let level_params = decl.level_params();
                if levels.len != level_params.len {
                    return Err(KernelError::LevelParamCountMismatch {
                        name,
                        expected: level_params.len,
                        got: levels.len,
                    });
                }
                self.instantiate_levels_from_ranges(
                    decl.ty(),
                    level_params,
                    levels,
                    depth + 1,
                    budget,
                )
            }
            Expr::App(f, a) => {
                let f_ty = self.infer_type_impl(f, infer_only, depth + 1, budget)?;
                let f_ty_whnf = self.whnf_impl(f_ty, true, depth + 1, budget)?;
                let Expr::ForallE { binder_ty, body } = self.expr(f_ty_whnf) else {
                    return Err(KernelError::NotAFunction { expr: f, ty: f_ty_whnf });
                };
                if !infer_only {
                    let a_ty = self.infer_type_impl(a, false, depth + 1, budget)?;
                    if !self.is_def_eq_impl(a_ty, binder_ty, depth + 1, budget)? {
                        return Err(KernelError::TypeMismatch { expected: binder_ty, got: a_ty });
                    }
                }
                self.instantiate_impl(body, a, depth + 1, budget)
            }
            Expr::Lam { binder_ty, body } => {
                if !infer_only {
                    let _u = self.infer_sort_impl(binder_ty, false, depth + 1, budget)?;
                }
                let (x_id, x) = self.try_mk_fresh_fvar(binder_ty)?;
                let body_open = self.instantiate_impl(body, x, depth + 1, budget)?;
                let body_ty = self.infer_type_impl(body_open, infer_only, depth + 1, budget)?;
                let body_ty_abs = self.subst_expr_rec(
                    body_ty,
                    SubstOp::AbstractFVar { target_fvar: x_id },
                    0,
                    depth + 1,
                    budget,
                )?;
                Ok(self.mk_forall(binder_ty, body_ty_abs))
            }
            Expr::ForallE { binder_ty, body } => {
                let u = self.infer_sort_impl(binder_ty, infer_only, depth + 1, budget)?;
                let (_, x) = self.try_mk_fresh_fvar(binder_ty)?;
                let body_open = self.instantiate_impl(body, x, depth + 1, budget)?;
                let v = self.infer_sort_impl(body_open, infer_only, depth + 1, budget)?;
                // Impredicative Prop: Sort(IMax(u, v)) yields Prop whenever v == 0.
                let imax_raw = self.mk_level_imax(u, v);
                let imax = self.normalize_level_rec_checked(imax_raw, 0)?;
                Ok(self.mk_sort(imax))
            }
            Expr::LetE { ty, val, body } => {
                if !infer_only {
                    let _u = self.infer_sort_impl(ty, false, depth + 1, budget)?;
                    let val_ty = self.infer_type_impl(val, false, depth + 1, budget)?;
                    if !self.is_def_eq_impl(val_ty, ty, depth + 1, budget)? {
                        return Err(KernelError::TypeMismatch { expected: ty, got: val_ty });
                    }
                }
                let body_inst = self.instantiate_impl(body, val, depth + 1, budget)?;
                self.infer_type_impl(body_inst, infer_only, depth + 1, budget)
            }
            Expr::Lit(Literal::Nat(_)) => Ok(self.nat_schema()?.0),
            Expr::Lit(Literal::Str(_)) => {
                // Strings are opaque here. Check a closed inhabitant before
                // admitting them, even when the input defines its own String.
                let string = self.intern_name("String");
                let Some(&StoredDecl::Inductive { ty, num_params: 0, level_params, .. }) =
                    self.decls.get(&string) else {
                    return Err(KernelError::InvalidInductive(string));
                };
                let Expr::Sort(level) = self.expr(ty) else {
                    return Err(KernelError::InvalidInductive(string));
                };
                let one = self.mk_level_succ(self.zero_level);
                if level_params.len != 0 || (level != one && !self.level_eq_checked(level, one)?) {
                    return Err(KernelError::InvalidInductive(string));
                }
                let mk = self.intern_name("String.mk");
                let nil = self.intern_name("List.nil");
                let ch = self.intern_name("Char");
                let mk_c = self.mk_const(mk, &[]);
                let nil_c = self.mk_const(nil, &[self.zero_level]);
                let char_c = self.mk_const(ch, &[]);
                let chars = self.mk_app(nil_c, char_c);
                let empty = self.mk_app(mk_c, chars);
                let empty_ty = self.infer_type_impl(empty, false, depth + 1, budget)?;
                let string_ty = self.mk_const(string, &[]);
                if !self.is_def_eq_impl(empty_ty, string_ty, depth + 1, budget)? {
                    return Err(KernelError::InvalidInductive(string));
                }
                Ok(string_ty)
            }
            Expr::Proj { struct_name, field_idx, expr: inner } => {
                self.infer_proj_type(struct_name, field_idx, inner, infer_only, depth + 1, budget)
            }
        };
        self.checked_expr(result?)
    }

    fn infer_proj_type(
        &mut self,
        struct_name: NameId,
        field_idx: u32,
        inner: ExprId,
        infer_only: bool,
        depth: u32,
        budget: &mut Budget,
    ) -> Result<ExprId, KernelError> {
        budget.tick(depth)?;
        let inner_ty = self.infer_type_impl(inner, infer_only, depth + 1, budget)?;
        let inner_ty_whnf = self.whnf_impl(inner_ty, true, depth + 1, budget)?;
        let (ind_head, ind_args_storage) = self.unpack_app_spine(inner_ty_whnf);
        let ind_args = ind_args_storage.get();

        let Expr::Const { name: ind_name, levels: ind_levels } = self.expr(ind_head) else {
            return Err(KernelError::InvalidProjection { struct_name, field_idx });
        };
        if ind_name != struct_name {
            return Err(KernelError::InvalidProjection { struct_name, field_idx });
        }

        let Some(&StoredDecl::Inductive { num_params, ctors, .. }) = self.decls.get(&struct_name)
        else {
            return Err(KernelError::InvalidProjection { struct_name, field_idx });
        };
        // Structure projections are valid only on single-constructor inductive types.
        let &[ctor_name] = self.name_slice(ctors) else {
            return Err(KernelError::InvalidProjection { struct_name, field_idx });
        };
        let Some(&StoredDecl::Ctor {
            ind_name: parent,
            num_fields,
            level_params: ctor_level_params,
            ty: ctor_ty_raw,
            ..
        }) = self.decls.get(&ctor_name)
        else {
            return Err(KernelError::InvalidProjection { struct_name, field_idx });
        };
        if parent != struct_name || field_idx >= num_fields || ind_args.len() != idx(num_params) {
            return Err(KernelError::InvalidProjection { struct_name, field_idx });
        }
        if ind_levels.len != ctor_level_params.len {
            return Err(KernelError::LevelParamCountMismatch {
                name: ctor_name,
                expected: ctor_level_params.len,
                got: ind_levels.len,
            });
        }

        let mut cur_ty = self.instantiate_levels_from_ranges(
            ctor_ty_raw,
            ctor_level_params,
            ind_levels,
            depth + 1,
            budget,
        )?;

        // Instantiate inductive parameters.
        for &param in ind_args.iter().take(idx(num_params)) {
            let cur_whnf = self.whnf_impl(cur_ty, true, depth + 1, budget)?;
            let Expr::ForallE { body, .. } = self.expr(cur_whnf) else {
                return Err(KernelError::InvalidProjection { struct_name, field_idx });
            };
            cur_ty = self.instantiate_impl(body, param, depth + 1, budget)?;
        }

        // Instantiate preceding dependent fields via `Proj(struct_name, i, inner)`.
        let inner_is_prop =
            !infer_only && self.is_prop_type_impl(inner_ty_whnf, depth + 1, budget)?;
        for i in 0..field_idx {
            let cur_whnf = self.whnf_impl(cur_ty, true, depth + 1, budget)?;
            let Expr::ForallE { binder_ty, body } = self.expr(cur_whnf) else {
                return Err(KernelError::InvalidProjection { struct_name, field_idx });
            };
            if inner_is_prop && !self.is_prop_type_impl(binder_ty, depth + 1, budget)? {
                return Err(KernelError::InvalidProjection { struct_name, field_idx });
            }
            let prev_proj = self.mk_proj(struct_name, i, inner);
            cur_ty = self.instantiate_impl(body, prev_proj, depth + 1, budget)?;
        }

        let cur_whnf = self.whnf_impl(cur_ty, true, depth + 1, budget)?;
        let Expr::ForallE { binder_ty: field_ty, .. } = self.expr(cur_whnf) else {
            return Err(KernelError::InvalidProjection { struct_name, field_idx });
        };

        // Soundness: prevent projecting non-`Prop` data out of a `Prop` structure (e.g. `Exists`).
        if inner_is_prop && !self.is_prop_type_impl(field_ty, depth + 1, budget)? {
            return Err(KernelError::InvalidProjection { struct_name, field_idx });
        }

        Ok(field_ty)
    }

    // -------------------------------------------------------------------------
    // Declaration Checking & Theorem Verification
    // -------------------------------------------------------------------------

    fn local_ty(&self, var: ExprId, ind: NameId) -> Result<ExprId, KernelError> {
        let Expr::FVar { ty, .. } = self.expr(var) else {
            return Err(KernelError::InvalidInductive(ind));
        };
        Ok(ty)
    }

    fn open_pi(
        &mut self,
        ty: ExprId,
        ind: NameId,
        budget: &mut Budget,
    ) -> Result<(ExprId, ExprId), KernelError> {
        let whnf = self.whnf_impl(ty, true, 0, budget)?;
        let Expr::ForallE { binder_ty, body } = self.expr(whnf) else {
            return Err(KernelError::InvalidInductive(ind));
        };
        let (_, var) = self.try_mk_fresh_fvar(binder_ty)?;
        Ok((var, self.instantiate_impl(body, var, 0, budget)?))
    }

    // Open parallel telescopes with the SAME locals, including dependent indices.
    fn consume_pi(
        &mut self,
        ty: ExprId,
        var: ExprId,
        ind: NameId,
        budget: &mut Budget,
    ) -> Result<ExprId, KernelError> {
        let whnf = self.whnf_impl(ty, true, 0, budget)?;
        let Expr::ForallE { binder_ty, body } = self.expr(whnf) else {
            return Err(KernelError::InvalidInductive(ind));
        };
        if !self.is_def_eq_impl(binder_ty, self.local_ty(var, ind)?, 0, budget)? {
            return Err(KernelError::InvalidInductive(ind));
        }
        self.instantiate_impl(body, var, 0, budget)
    }

    fn check_recursor(
        &mut self,
        name: NameId,
        ind: NameId,
        num_params: u32,
        num_indices: u32,
        num_motives: u32,
        num_minors: u32,
        levels: &[NameId],
        mut ty: ExprId,
        rules: &[RecRule],
        budget: &mut Budget,
    ) -> Result<(), KernelError> {
        let invalid = KernelError::InvalidInductive(ind);
        let Some(&StoredDecl::Inductive {
            level_params, num_params: params, ty: mut family, ctors,
        }) = self.decls.get(&ind) else {
            return Err(invalid);
        };
        if params != num_params || num_motives != 1 || num_minors != ctors.len
            || rules.len() != idx(ctors.len) || !levels.ends_with(self.name_slice(level_params))
        {
            return Err(invalid);
        }
        with alloc = self.alloc {
            let mut universes = guard(Vec::new(), alloc);
            for &level in levels {
                universes.get_mut().push(self.mk_level_param(level));
            }
            let start = levels.len().checked_sub(idx(level_params.len)).ok_or(invalid)?;
            let ind_levels = universes.as_slice().get(start..).ok_or(invalid)?;
            let family_head = self.mk_const(ind, ind_levels);
            let mut major_ty = family_head;
            let mut prefix = guard(Vec::new(), alloc);
            for _ in 0..params {
                let (param, rest) = self.open_pi(family, ind, budget)?;
                family = rest;
                ty = self.consume_pi(ty, param, ind, budget)?;
                major_ty = self.mk_app(major_ty, param);
                prefix.get_mut().push(param);
            }
            let (motive, rest) = self.open_pi(ty, ind, budget)?;
            prefix.get_mut().push(motive);
            ty = rest;
            for _ in 0..num_minors {
                let (minor, rest) = self.open_pi(ty, ind, budget)?;
                prefix.get_mut().push(minor);
                ty = rest;
            }
            let mut motive_ty = self.local_ty(motive, ind)?;
            let mut result = motive;
            for _ in 0..num_indices {
                let (index, rest) = self.open_pi(family, ind, budget)?;
                family = rest;
                ty = self.consume_pi(ty, index, ind, budget)?;
                motive_ty = self.consume_pi(motive_ty, index, ind, budget)?;
                major_ty = self.mk_app(major_ty, index);
                result = self.mk_app(result, index);
            }
            let family = self.whnf_impl(family, true, 0, budget)?;
            let Expr::Sort(source) = self.expr(family) else {
                return Err(invalid);
            };
            let (major, codomain) = self.open_pi(ty, ind, budget)?;
            if !self.is_def_eq_impl(self.local_ty(major, ind)?, major_ty, 0, budget)? {
                return Err(invalid);
            }
            motive_ty = self.whnf_impl(motive_ty, true, 0, budget)?;
            let dependent = matches!(self.expr(motive_ty), Expr::ForallE { .. });
            if dependent {
                let target = self.consume_pi(motive_ty, major, ind, budget)?;
                motive_ty = self.whnf_impl(target, true, 0, budget)?;
                result = self.mk_app(result, major);
            } else if !self.level_eq_checked(source, self.zero_level)? {
                return Err(invalid);
            }
            let Expr::Sort(target) = self.expr(motive_ty) else {
                return Err(invalid);
            };
            // Sort u may specialize to Prop, where distinct proofs are definitionally equal.
            let large = !self.is_level_nonzero(source)
                && !self.level_eq_checked(target, self.zero_level)?;
            if (large && ctors.len > 1) || !self.is_def_eq_impl(codomain, result, 0, budget)? {
                return Err(invalid);
            }

            let rec = self.mk_const(name, universes.get());
            let recurse = self.mk_apps(rec, prefix.get());
            for (i, rule) in rules.iter().enumerate() {
                let ctor = *self.name_slice(ctors).get(i).ok_or(invalid)?;
                let Some(&StoredDecl::Ctor {
                    ind_name, ctor_idx, num_fields, ty: mut ctor_ty, ..
                }) = self.decls.get(&ctor) else {
                    return Err(invalid);
                };
                if ind_name != ind || idx(ctor_idx) != i
                    || rule.ctor_name != ctor || rule.nfields != num_fields
                {
                    return Err(invalid);
                }
                self.validate_closed_and_levels(rule.rhs, levels, 0, 0, budget)?;
                if idx(num_params) > prefix.len() {
                    return Err(invalid);
                }
                let (params, tail) = prefix.as_slice().split_at(idx(num_params));
                for &param in params {
                    ctor_ty = self.consume_pi(ctor_ty, param, ind, budget)?;
                }
                let (_, minors) = tail.split_first().ok_or(invalid)?;
                let minor = *minors.get(i).ok_or(invalid)?;
                let mut minor_ty = self.local_ty(minor, ind)?;
                let mut fields = guard(Vec::new(), alloc);
                for _ in 0..num_fields {
                    let (field, rest) = self.open_pi(ctor_ty, ind, budget)?;
                    ctor_ty = rest;
                    minor_ty = self.consume_pi(minor_ty, field, ind, budget)?;
                    fields.get_mut().push(field);
                }
                let ctor_ty = self.whnf_impl(ctor_ty, true, 0, budget)?;
                let (_, args) = self.unpack_app_spine(ctor_ty);
                let indices = args.as_slice().get(params.len()..).ok_or(invalid)?;
                let mut expected = self.mk_apps(motive, indices);
                if dependent {
                    let c = self.mk_const(ctor, ind_levels);
                    let c = self.mk_apps(c, params);
                    let c = self.mk_apps(c, fields.get());
                    expected = self.mk_app(expected, c);
                }

                // Derive each induction hypothesis from its field. Never expose unverified
                // reduction rules, even temporarily, to definitional equality.
                let mut body = self.mk_apps(minor, fields.get());
                for &field in fields.iter() {
                    let field_ty = self.local_ty(field, ind)?;
                    if large && !indices.contains(&field)
                        && !self.is_prop_type_impl(field_ty, 0, budget)?
                    {
                        return Err(invalid);
                    }
                    // For f : ∀ x, I (i x), the IH is ∀ x, motive (i x) (f x).
                    let mut field_ty = self.whnf_impl(field_ty, true, 0, budget)?;
                    let mut binders = guard(Vec::new(), alloc);
                    while matches!(self.expr(field_ty), Expr::ForallE { .. }) {
                        let (arg, rest) = self.open_pi(field_ty, ind, budget)?;
                        binders.get_mut().push(arg);
                        field_ty = self.whnf_impl(rest, true, 0, budget)?;
                    }
                    let (head, args) = self.unpack_app_spine(field_ty);
                    if matches!(self.expr(head), Expr::Const { name, .. } if name == ind) {
                        if head != family_head || !args.as_slice().starts_with(params) {
                            return Err(invalid);
                        }
                        let indices = args.as_slice().get(params.len()..).ok_or(invalid)?;
                        let child = self.mk_apps(field, binders.get());
                        let mut ih_ty = self.mk_apps(motive, indices);
                        if dependent {
                            ih_ty = self.mk_app(ih_ty, child);
                        }
                        let rec_at = self.mk_apps(recurse, indices);
                        let mut call = self.mk_app(rec_at, child);
                        for &arg in binders.iter().rev() {
                            let Expr::FVar { id, ty } = self.expr(arg) else {
                                return Err(invalid);
                            };
                            let op = SubstOp::AbstractFVar { target_fvar: id };
                            let result = self.subst_expr_rec(ih_ty, op, 0, 0, budget)?;
                            ih_ty = self.mk_forall(ty, result);
                            let applied = self.subst_expr_rec(call, op, 0, 0, budget)?;
                            call = self.mk_lam(ty, applied);
                        }
                        let (_, ih) = self.try_mk_fresh_fvar(ih_ty)?;
                        minor_ty = self.consume_pi(minor_ty, ih, ind, budget)?;
                        body = self.mk_app(body, call);
                    }
                }
                if !self.is_def_eq_impl(minor_ty, expected, 0, budget)? {
                    return Err(invalid);
                }

                // Check the RHS against the same telescope. Its body must be the
                // corresponding minor applied to the fields and structurally smaller
                // recursive calls. Type equality alone would admit looping rules.
                let mut rhs = rule.rhs;
                for &var in prefix.iter().chain(fields.iter()) {
                    let Expr::Lam { binder_ty, body } = self.expr(rhs) else {
                        return Err(invalid);
                    };
                    self.infer_sort_impl(binder_ty, false, 0, budget)?;
                    if !self.is_def_eq_impl(binder_ty, self.local_ty(var, ind)?, 0, budget)? {
                        return Err(invalid);
                    }
                    rhs = self.instantiate_impl(body, var, 0, budget)?;
                }
                if rhs != body {
                    return Err(invalid);
                }
            }
        }
        Ok(())
    }

    fn inductive_shape(
        &mut self,
        mut ty: ExprId,
        ind: NameId,
        budget: &mut Budget,
    ) -> Result<(u32, LevelId), KernelError> {
        let mut arity = 0u32;
        loop {
            ty = self.whnf_impl(ty, true, 0, budget)?;
            if let Expr::Sort(level) = self.expr(ty) {
                return Ok((arity, level));
            }
            let (_, rest) = self.open_pi(ty, ind, budget)?;
            arity = arity.checked_add(1).ok_or(KernelError::InvalidInductive(ind))?;
            ty = rest;
        }
    }

    // Only the final result of a field telescope may be recursive. An unknown
    // type operator cannot be assumed covariant. Follow aliases even inside
    // applications, where head reduction alone cannot expose a negative use.
    fn require_nonrecursive(
        &self,
        expr: ExprId,
        ind: NameId,
        seen: &mut ABTreeSet<'a, ExprId>,
        depth: u32,
        budget: &mut Budget,
    ) -> Result<(), KernelError> {
        budget.tick(depth)?;
        if !seen.insert(expr) {
            return Ok(());
        }
        let mut visit = |e| self.require_nonrecursive(e, ind, seen, depth + 1, budget);
        match self.expr(expr) {
            Expr::BVar(_) | Expr::FVar { .. } | Expr::Sort(_) | Expr::Lit(_) => {}
            Expr::Const { name, .. } | Expr::Proj { struct_name: name, .. } => {
                if name == ind {
                    return Err(KernelError::InvalidInductive(ind));
                }
                if let Expr::Proj { expr: inner, .. } = self.expr(expr) {
                    visit(inner)?;
                }
                let decl = *self.decls.get(&name).ok_or(KernelError::UnknownConst(name))?;
                visit(decl.ty())?;
                match decl {
                    StoredDecl::Inductive { ctors, .. } => {
                        // An unfinished family could later acquire a negative
                        // edge back to ind. Only traverse closed families.
                        for &ctor in self.name_slice(ctors) {
                            let Some(&StoredDecl::Ctor { ind_name, ty, .. }) = self.decls.get(&ctor)
                            else {
                                return Err(KernelError::InvalidInductive(ind));
                            };
                            if ind_name != name {
                                return Err(KernelError::InvalidInductive(ind));
                            }
                            visit(ty)?;
                        }
                    }
                    StoredDecl::Def { value, .. } => visit(value)?,
                    StoredDecl::Recursor { rules, .. } => {
                        for rule in self.rule_slice(rules) {
                            visit(rule.rhs)?;
                        }
                    }
                    StoredDecl::Axiom { .. } | StoredDecl::Ctor { .. } | StoredDecl::Quot { .. } => {}
                }
            }
            Expr::App(a, b)
            | Expr::Lam { binder_ty: a, body: b }
            | Expr::ForallE { binder_ty: a, body: b } => {
                visit(a)?;
                visit(b)?;
            }
            Expr::LetE { ty, val, body } => {
                visit(ty)?;
                visit(val)?;
                visit(body)?;
            }
        }
        Ok(())
    }

    fn matches_level_params(&self, levels: LevelRange, params: &[NameId]) -> bool {
        let Some(actual) = self.checked_levels(levels) else { return false };
        actual.len() == params.len()
            && actual.iter().zip(params).all(|(&l, &p)| self.level(l) == Level::Param(p))
    }

    fn check_positive_field(
        &mut self,
        mut ty: ExprId,
        ind: NameId,
        level_params: &[NameId],
        params: &[ExprId],
        seen: &mut ABTreeSet<'a, ExprId>,
        budget: &mut Budget,
    ) -> Result<(), KernelError> {
        loop {
            ty = self.whnf_impl(ty, true, 0, budget)?;
            if let Expr::ForallE { binder_ty, .. } = self.expr(ty) {
                self.require_nonrecursive(binder_ty, ind, seen, 0, budget)?;
                let (_, rest) = self.open_pi(ty, ind, budget)?;
                ty = rest;
            } else {
                let (head, args) = self.unpack_app_spine(ty);
                for &arg in args.as_slice() {
                    self.require_nonrecursive(arg, ind, seen, 0, budget)?;
                }
                if let Expr::Const { name, levels } = self.expr(head) {
                    if name == ind {
                        if !self.matches_level_params(levels, level_params)
                            || !args.as_slice().starts_with(params)
                        {
                            return Err(KernelError::InvalidInductive(ind));
                        }
                        return Ok(());
                    }
                }
                return self.require_nonrecursive(head, ind, seen, 0, budget);
            }
        }
    }

    fn check_ctor_type(
        &mut self,
        ind: NameId,
        mut ind_ty: ExprId,
        mut ty: ExprId,
        num_params: u32,
        num_fields: u32,
        level_params: &[NameId],
        budget: &mut Budget,
    ) -> Result<(), KernelError> {
        with alloc = self.alloc {
            let mut params = guard(Vec::new(), alloc);
            for _ in 0..num_params {
                let (param, rest) = self.open_pi(ind_ty, ind, budget)?;
                ind_ty = rest;
                ty = self.consume_pi(ty, param, ind, budget)?;
                params.get_mut().push(param);
            }
            let (indices, level) = self.inductive_shape(ind_ty, ind, budget)?;
            let prop = self.level_eq_checked(level, self.zero_level)?;
            let mut seen = ABTreeSet::new_in(self.alloc);
            for _ in 0..num_fields {
                let (field, rest) = self.open_pi(ty, ind, budget)?;
                let field_ty = self.local_ty(field, ind)?;
                self.check_positive_field(
                    field_ty, ind, level_params, params.as_slice(), &mut seen, budget,
                )?;
                if !prop {
                    let sort = self.infer_sort_impl(field_ty, false, 0, budget)?;
                    if !self.level_leq_checked(sort, level)? {
                        return Err(KernelError::InvalidInductive(ind));
                    }
                }
                ty = rest;
            }
            let result = self.whnf_impl(ty, true, 0, budget)?;
            let (head, args) = self.unpack_app_spine(result);
            let Expr::Const { name, levels } = self.expr(head) else {
                return Err(KernelError::InvalidInductive(ind));
            };
            if name != ind
                || !self.matches_level_params(levels, level_params)
                || args.len().checked_sub(params.len()) != Some(idx(indices))
                || !args.as_slice().starts_with(params.as_slice())
            {
                return Err(KernelError::InvalidInductive(ind));
            }
            // The result head is positive. Its indices are arbitrary terms,
            // where another occurrence of the family can appear negatively.
            for &index in args.iter().skip(params.len()) {
                self.require_nonrecursive(index, ind, &mut seen, 0, budget)?;
            }
            Ok(())
        }
    }

    fn check_unique_level_params(&self, params: &[NameId]) -> Result<(), KernelError> {
        if params.len() < 2 {
            return Ok(());
        }
        let mut seen = ABTreeSet::new_in(self.alloc);
        for &p in params {
            if !seen.insert(p) {
                return Err(KernelError::DuplicateLevelParam(p));
            }
        }
        Ok(())
    }

    /// Type-check `decl` and add it to the kernel environment upon success.
    pub fn check_decl(&mut self, decl: Decl<'_>) -> Result<(), KernelError> {
        let (name, params) = match &decl {
            Decl::Axiom { name, level_params, .. } | Decl::Def { name, level_params, .. }
            | Decl::Inductive { name, level_params, .. } | Decl::Ctor { name, level_params, .. }
            | Decl::Recursor { name, level_params, .. } | Decl::Quot { name, level_params, .. } => (*name, *level_params),
        };
        if name == NameId(0) || idx(name.0) >= self.name_ranges.len() {
            return Err(KernelError::UnknownConst(name));
        }
        if self.decls.contains_key(&name) {
            return Err(KernelError::DuplicateDecl(name));
        }
        if let Some(owner) = self.ctor_owners.get(&name) {
            if !matches!(&decl, Decl::Ctor { ind_name, .. } if ind_name == owner) {
                return Err(KernelError::DuplicateDecl(name));
            }
        }
        for &param in params {
            if param == NameId(0) || idx(param.0) >= self.name_ranges.len() {
                return Err(KernelError::UnknownLevelParam(param));
            }
        }
        self.check_unique_level_params(params)?;
        let mut budget = self.budget();
        match decl {
            Decl::Axiom { name, level_params, ty } => {
                self.validate_closed_and_levels(ty, level_params, 0, 0, &mut budget)?;
                let _sort = self.infer_sort_impl(ty, false, 0, &mut budget)?;
                let lp_range = self.push_name_range(level_params)?;
                self.decls.insert(name, StoredDecl::Axiom { level_params: lp_range, ty });
                with alloc = self.alloc {
                    self.decl_order.get_mut().push(name);
                }
                Ok(())
            }
            Decl::Def { name, level_params, ty, value, is_theorem } => {
                self.validate_closed_and_levels(ty, level_params, 0, 0, &mut budget)?;
                self.validate_closed_and_levels(
                    value,
                    level_params,
                    0,
                    0,
                    &mut budget,
                )?;
                let ty_sort = self.infer_sort_impl(ty, false, 0, &mut budget)?;
                if is_theorem && !self.level_eq_checked(ty_sort, self.zero_level)? {
                    return Err(KernelError::NotAProp { name, sort: ty_sort });
                }
                let val_ty = self.infer_type_impl(value, false, 0, &mut budget)?;
                if !self.is_def_eq_impl(val_ty, ty, 0, &mut budget)? {
                    return Err(KernelError::TypeMismatch { expected: ty, got: val_ty });
                }
                let lp_range = self.push_name_range(level_params)?;
                let height = self.next_def_height;
                self.next_def_height = height.checked_add(1).ok_or(KernelError::DepthExceeded)?;
                self.decls.insert(
                    name,
                    StoredDecl::Def { level_params: lp_range, ty, value, is_theorem, height },
                );
                with alloc = self.alloc {
                    self.decl_order.get_mut().push(name);
                }
                Ok(())
            }
            Decl::Inductive { name, level_params, num_params, ty, ctors } => {
                self.validate_closed_and_levels(ty, level_params, 0, 0, &mut budget)?;
                let _sort = self.infer_sort_impl(ty, false, 0, &mut budget)?;
                let (arity, _) = self.inductive_shape(ty, name, &mut budget)?;
                let mut seen = ABTreeSet::new_in(self.alloc);
                if arity < num_params || ctors.iter().any(|&ctor| {
                    ctor == NameId(0) || ctor == name || idx(ctor.0) >= self.name_ranges.len()
                        || self.decls.contains_key(&ctor) || self.ctor_owners.contains_key(&ctor)
                        || !seen.insert(ctor)
                }) {
                    return Err(KernelError::InvalidInductive(name));
                }
                let lp_range = self.push_name_range(level_params)?;
                let ctors_range = self.push_name_range(ctors)?;
                for &ctor in ctors {
                    self.ctor_owners.insert(ctor, name);
                }
                self.decls.insert(
                    name,
                    StoredDecl::Inductive {
                        level_params: lp_range,
                        num_params,
                        ty,
                        ctors: ctors_range,
                    },
                );
                with alloc = self.alloc {
                    self.decl_order.get_mut().push(name);
                }
                Ok(())
            }
            Decl::Ctor { name, ind_name, ctor_idx, num_params, num_fields, level_params, ty } => {
                let Some(&StoredDecl::Inductive {
                    level_params: ind_levels,
                    num_params: ind_params,
                    ty: ind_ty,
                    ctors,
                }) = self.decls.get(&ind_name) else {
                    return Err(KernelError::InvalidInductive(ind_name));
                };
                if self.name_slice(ctors).get(idx(ctor_idx)) != Some(&name)
                    || num_params != ind_params
                    || level_params != self.name_slice(ind_levels)
                {
                    return Err(KernelError::InvalidInductive(ind_name));
                }
                self.validate_closed_and_levels(ty, level_params, 0, 0, &mut budget)?;
                let _sort = self.infer_sort_impl(ty, false, 0, &mut budget)?;
                self.check_ctor_type(
                    ind_name, ind_ty, ty, num_params, num_fields, level_params, &mut budget,
                )?;
                let lp_range = self.push_name_range(level_params)?;
                self.decls.insert(
                    name,
                    StoredDecl::Ctor {
                        ind_name,
                        ctor_idx,
                        num_params,
                        num_fields,
                        level_params: lp_range,
                        ty,
                    },
                );
                with alloc = self.alloc {
                    self.decl_order.get_mut().push(name);
                }
                Ok(())
            }
            Decl::Recursor {
                name,
                ind_name,
                num_params,
                num_indices,
                num_motives,
                num_minors,
                level_params,
                ty,
                rules,
            } => {
                if !matches!(self.decls.get(&ind_name), Some(StoredDecl::Inductive { .. })) {
                    return Err(KernelError::InvalidInductive(ind_name));
                }
                self.validate_closed_and_levels(ty, level_params, 0, 0, &mut budget)?;
                let _sort = self.infer_sort_impl(ty, false, 0, &mut budget)?;

                self.check_recursor(
                    name, ind_name, num_params, num_indices, num_motives, num_minors,
                    level_params, ty, rules, &mut budget,
                )?;
                let lp_range = self.push_name_range(level_params)?;
                let rules_range = self.push_rule_range(rules)?;
                self.decls.insert(
                    name,
                    StoredDecl::Recursor {
                        ind_name,
                        num_params,
                        num_indices,
                        num_motives,
                        num_minors,
                        level_params: lp_range,
                        ty,
                        rules: rules_range,
                    },
                );

                with alloc = self.alloc {
                    self.decl_order.get_mut().push(name);
                }
                Ok(())
            }
            Decl::Quot { name, level_params, ty } => {
                let arity = match self.name_str(name) {
                    "Quot" | "Quot.mk" | "Quot.ind" => 1,
                    "Quot.lift" => 2,
                    _other => return Err(KernelError::InvalidInductive(name)),
                };
                if level_params.len() != arity || !self.trusted_dependencies(name)? {
                    return Err(KernelError::InvalidInductive(name));
                }
                self.validate_closed_and_levels(ty, level_params, 0, 0, &mut budget)?;
                let _sort = self.infer_sort_impl(ty, false, 0, &mut budget)?;
                let expected = self.canonical_signature(name, level_params)?;
                if !self.is_def_eq_impl(ty, expected, 0, &mut budget)? {
                    return Err(KernelError::TypeMismatch { expected, got: ty });
                }
                let lp_range = self.push_name_range(level_params)?;
                self.decls.insert(name, StoredDecl::Quot { level_params: lp_range, ty });
                with alloc = self.alloc {
                    self.decl_order.get_mut().push(name);
                }
                Ok(())
            }
        }
    }

    /// Return `true` if a declaration named `name` exists in the environment.
    #[inline]
    pub fn contains_decl(&self, name: NameId) -> bool {
        self.decls.contains_key(&name)
    }

    /// Return the 0-based constructor index if `name` is a declared inductive constructor.
    #[inline]
    pub fn ctor_idx(&self, name: NameId) -> Option<u32> {
        let StoredDecl::Ctor { ctor_idx, .. } = self.decls.get(&name)? else { return None };
        Some(*ctor_idx)
    }

    /// Return the read-only [`DeclKind`] of `name`, if declared.
    #[inline]
    pub fn decl_kind(&self, name: NameId) -> Option<DeclKind> {
        match *self.decls.get(&name)? {
            StoredDecl::Axiom { .. } => Some(DeclKind::Axiom),
            StoredDecl::Def { is_theorem, .. } => Some(DeclKind::Def { is_theorem }),
            StoredDecl::Inductive { num_params, ctors, .. } => {
                Some(DeclKind::Inductive { num_params, num_ctors: ctors.len })
            }
            StoredDecl::Ctor { ind_name, ctor_idx, num_params, num_fields, .. } => {
                Some(DeclKind::Ctor { ind_name, ctor_idx, num_params, num_fields })
            }
            StoredDecl::Recursor {
                ind_name,
                num_params,
                num_indices,
                num_motives,
                num_minors,
                ..
            } => Some(DeclKind::Recursor {
                ind_name,
                num_params,
                num_indices,
                num_motives,
                num_minors,
            }),
            StoredDecl::Quot { .. } => Some(DeclKind::Quot),
        }
    }

    /// Return the declared type of `name`, if present.
    #[inline]
    pub fn decl_ty(&self, name: NameId) -> Option<ExprId> {
        self.decls.get(&name).map(|d| d.ty())
    }

    /// Return the universe level parameter names of `name`.
    #[inline]
    pub fn decl_level_params(&self, name: NameId) -> &[NameId] {
        match self.decls.get(&name) {
            Some(d) => self.name_slice(d.level_params()),
            None => &[],
        }
    }

    /// Return the constructor names of inductive `name`, if `name` is an inductive declaration.
    #[inline]
    pub fn inductive_ctors(&self, name: NameId) -> Option<&[NameId]> {
        let StoredDecl::Inductive { ctors, .. } = self.decls.get(&name)? else { return None };
        Some(self.name_slice(*ctors))
    }

    /// Return the body of a transparent (non-theorem) definition `name`, if present.
    #[inline]
    pub fn def_value(&self, name: NameId) -> Option<ExprId> {
        let StoredDecl::Def { value, is_theorem: false, .. } = self.decls.get(&name)? else { return None };
        Some(*value)
    }

    /// Return all declaration names in deterministic [`NameId`] order.
    pub fn decl_names(&self) -> impl Iterator<Item = NameId> + '_ {
        self.decls.iter().map(|(&name, _)| name)
    }

    fn is_quot_primitive(&self, text: &str) -> bool {
        matches!(self.lookup_name(text).and_then(|id| self.decls.get(&id)), Some(StoredDecl::Quot { .. }))
    }

    // These names occur in the statements of trusted axioms or reduction rules.
    // Type checking the statement alone would also accept lookalike declarations.
    fn trusted_dependencies(&mut self, name: NameId) -> Result<bool, KernelError> {
        Ok(match self.name_str(name) {
            "Quot" => true,
            "Quot.mk" => self.is_quot_primitive("Quot"),
            "Quot.ind" => self.is_quot_primitive("Quot") && self.is_quot_primitive("Quot.mk"),
            "Quot.lift" | "Quot.sound" => {
                self.is_quot_primitive("Quot") && self.is_quot_primitive("Quot.mk")
                    && self.is_canonical_eq_inductive()?
            }
            "propext" => self.is_canonical_eq_inductive()?
                && self.canonical_inductive("Iff", "Iff.intro", 0, 2, 2)?,
            "Classical.choice" => self.canonical_inductive("Nonempty", "Nonempty.intro", 1, 1, 1)?,
            _other => false,
        })
    }

    fn is_canonical_eq_inductive(&mut self) -> Result<bool, KernelError> {
        self.canonical_inductive("Eq", "Eq.refl", 1, 2, 0)
    }

    fn canonical_inductive(
        &mut self,
        family: &str,
        constructor: &str,
        universes: u32,
        params: u32,
        fields: u32,
    ) -> Result<bool, KernelError> {
        let Some(name) = self.lookup_name(family) else { return Ok(false) };
        let Some(ctor) = self.lookup_name(constructor) else { return Ok(false) };
        let Some(&StoredDecl::Inductive { level_params, num_params, ty, ctors }) =
            self.decls.get(&name) else { return Ok(false) };
        let Some(&StoredDecl::Ctor {
            ind_name, ctor_idx: 0, num_params: ctor_params, num_fields,
            level_params: ctor_levels, ty: ctor_ty,
        }) = self.decls.get(&ctor) else { return Ok(false) };
        let levels = self.name_slice(level_params);
        if level_params.len != universes || num_params != params || self.name_slice(ctors) != [ctor]
            || ind_name != name || ctor_params != params || num_fields != fields
            || self.name_slice(ctor_levels) != levels
        {
            return Ok(false);
        }
        // Expressions are interned. Require the exact schemas at the declared
        // universe, without unfolding any user definitions.
        let level = levels.first().copied();
        let args = level.as_slice();
        Ok(ty == self.canonical_signature(name, args)? && ctor_ty == self.canonical_signature(ctor, args)?)
    }

    // Callers check universe arity before constructing the signature. Binder
    // annotations are erased by this kernel, including implicit arguments.
    fn canonical_signature(
        &mut self,
        name: NameId,
        params: &[NameId],
    ) -> Result<ExprId, KernelError> {
        let prop = self.mk_prop();
        let b0 = self.mk_bvar(0);
        let b1 = self.mk_bvar(1);
        let b2 = self.mk_bvar(2);
        let b3 = self.mk_bvar(3);
        let b4 = self.mk_bvar(4);
        if self.name_str(name) == "Iff" {
            let tail = self.mk_forall(prop, prop);
            return Ok(self.mk_forall(prop, tail));
        }
        if self.name_str(name) == "Iff.intro" {
            let iff_name = self.intern_name("Iff");
            let iff = self.mk_const(iff_name, &[]);
            let result = self.mk_apps(iff, &[b3, b2]);
            let mp = self.mk_forall(b1, b1);
            let mpr = self.mk_forall(b1, b3);
            let tail = self.mk_forall(mpr, result);
            let fields = self.mk_forall(mp, tail);
            let all_b = self.mk_forall(prop, fields);
            return Ok(self.mk_forall(prop, all_b));
        }
        if self.name_str(name) == "propext" {
            let iff_name = self.intern_name("Iff");
            let iff = self.mk_const(iff_name, &[]);
            let ab = self.mk_apps(iff, &[b1, b0]);
            let eq_name = self.intern_name("Eq");
            let one = self.mk_level_nat(1);
            let eq = self.mk_const(eq_name, &[one]);
            let equal = self.mk_apps(eq, &[prop, b1, b0]);
            let implication = self.mk_arrow(ab, equal)?;
            let inner = self.mk_forall(prop, implication);
            return Ok(self.mk_forall(prop, inner));
        }
        let u = self.mk_level_param(*params.first().ok_or(KernelError::InvalidInductive(name))?);
        let sort_u = self.mk_sort(u);
        if self.name_str(name) == "Eq" {
            let tail = self.mk_forall(b1, prop);
            let args = self.mk_forall(b0, tail);
            return Ok(self.mk_forall(sort_u, args));
        }
        if self.name_str(name) == "Eq.refl" {
            let eq_name = self.intern_name("Eq");
            let eq = self.mk_const(eq_name, &[u]);
            let result = self.mk_apps(eq, &[b1, b0, b0]);
            let all_a = self.mk_forall(b0, result);
            return Ok(self.mk_forall(sort_u, all_a));
        }
        if self.name_str(name) == "Nonempty" {
            return Ok(self.mk_forall(sort_u, prop));
        }
        if self.name_str(name) == "Nonempty.intro" {
            let ne_name = self.intern_name("Nonempty");
            let ne = self.mk_const(ne_name, &[u]);
            let result = self.mk_app(ne, b1);
            let witness = self.mk_forall(b0, result);
            return Ok(self.mk_forall(sort_u, witness));
        }
        if self.name_str(name) == "Classical.choice" {
            let ne_name = self.intern_name("Nonempty");
            let ne = self.mk_const(ne_name, &[u]);
            let inhabited = self.mk_app(ne, b0);
            let choice = self.mk_forall(inhabited, b1);
            return Ok(self.mk_forall(sort_u, choice));
        }

        // Common prefix (α : Sort u) (r : α → α → Prop).
        let pred = self.mk_forall(b1, prop);
        let relation = self.mk_forall(b0, pred);
        let quot_name = self.intern_name("Quot");
        let quot = self.mk_const(quot_name, &[u]);
        let tail = match self.name_str(name) {
            "Quot" => sort_u,
            "Quot.mk" => {
                let result = self.mk_apps(quot, &[b2, b1]);
                self.mk_forall(b1, result)
            }
            "Quot.lift" => {
                // β, f : α → β, h : ∀ a b, r a b → f a = f b, q : Quot r
                let v = self.mk_level_param(*params.get(1).ok_or(KernelError::InvalidInductive(name))?);
                let sort_v = self.mk_sort(v);
                let f_ty = self.mk_forall(b2, b1);
                let related = self.mk_apps(b4, &[b1, b0]);
                let fa = self.mk_app(b2, b1);
                let fb = self.mk_app(b2, b0);
                let eq_name = self.intern_name("Eq");
                let eq = self.mk_const(eq_name, &[v]);
                let equal = self.mk_apps(eq, &[b3, fa, fb]);
                let implication = self.mk_arrow(related, equal)?;
                let all_b = self.mk_forall(b4, implication);
                let h_ty = self.mk_forall(b3, all_b);
                let q_ty = self.mk_apps(quot, &[b4, b3]);
                let result = self.mk_forall(q_ty, b3);
                let all_h = self.mk_forall(h_ty, result);
                let all_f = self.mk_forall(f_ty, all_h);
                self.mk_forall(sort_v, all_f)
            }
            "Quot.ind" | "Quot.sound" => {
                let mk_name = self.intern_name("Quot.mk");
                let mk = self.mk_const(mk_name, &[u]);
                if self.name_str(name) == "Quot.ind" {
                    // p : Quot r → Prop, h : ∀ a, p (mk r a), q : Quot r
                    let q = self.mk_apps(quot, &[b1, b0]);
                    let motive = self.mk_forall(q, prop);
                    let ma = self.mk_apps(mk, &[b3, b2, b0]);
                    let p_ma = self.mk_app(b1, ma);
                    let h_ty = self.mk_forall(b2, p_ma);
                    let q_ty = self.mk_apps(quot, &[b3, b2]);
                    let p_q = self.mk_app(b2, b0);
                    let result = self.mk_forall(q_ty, p_q);
                    let all_h = self.mk_forall(h_ty, result);
                    self.mk_forall(motive, all_h)
                } else {
                    // a b : α, h : r a b
                    let q = self.mk_apps(quot, &[b3, b2]);
                    let ma = self.mk_apps(mk, &[b3, b2, b1]);
                    let mb = self.mk_apps(mk, &[b3, b2, b0]);
                    let eq_name = self.intern_name("Eq");
                    let eq = self.mk_const(eq_name, &[u]);
                    let equal = self.mk_apps(eq, &[q, ma, mb]);
                    let related = self.mk_apps(b2, &[b1, b0]);
                    let implication = self.mk_arrow(related, equal)?;
                    let all_b = self.mk_forall(b2, implication);
                    self.mk_forall(b1, all_b)
                }
            }
            _other => return Err(KernelError::InvalidInductive(name)),
        };
        let all_r = self.mk_forall(relation, tail);
        Ok(self.mk_forall(sort_u, all_r))
    }

    /// Verify a theorem in the environment:
    /// 1. Confirms `name` is a checked `Def`/`Theorem` with a proof body.
    /// 2. Confirms its type inhabits `Prop` (`Sort 0`).
    /// 3. Confirms `infer_type(proof) ≡ ty`.
    /// 4. Collects all transitively referenced `Axiom`s and rejects any axiom not in
    ///    `allowed_axioms`.
    pub fn verify_theorem(
        &mut self,
        name: NameId,
        allowed_axioms: &[&str],
    ) -> Result<VerifiedTheorem<'a>, KernelError> {
        with alloc = self.alloc {
            let Some(&decl) = self.decls.get(&name) else {
                return Err(KernelError::UnknownConst(name));
            };
            let StoredDecl::Def { ty, value, .. } = decl else {
                return Err(KernelError::NotATheorem(name));
            };

            let mut budget = self.budget();
            let ty_sort = self.infer_sort_impl(ty, false, 0, &mut budget)?;
            if !self.level_eq_checked(ty_sort, self.zero_level)? {
                return Err(KernelError::NotAProp { name, sort: ty_sort });
            }
            let val_ty = self.infer_type_impl(value, false, 0, &mut budget)?;
            if !self.is_def_eq_impl(val_ty, ty, 0, &mut budget)? {
                return Err(KernelError::TypeMismatch { expected: ty, got: val_ty });
            }

            let mut used_axioms = guard(Vec::new(), alloc);
            self.dependencies(name, false, |dep| {
                if !allowed_axioms.contains(&self.name_str(dep)) {
                    return Err(KernelError::DisallowedAxiom { theorem: name, axiom: dep });
                }
                used_axioms.get_mut().push(dep);
                Ok(())
            })?;
            for &dep in used_axioms.as_slice() {
                if DEFAULT_ALLOWED_AXIOMS.contains(&self.name_str(dep)) {
                    let error = KernelError::DisallowedAxiom { theorem: name, axiom: dep };
                    let arity = if self.name_str(dep) == "propext" { 0 } else { 1 };
                    if !self.trusted_dependencies(dep)? {
                        return Err(error);
                    }
                    let params = self.decl_level_params(dep);
                    if params.len() != arity {
                        return Err(error);
                    }
                    let expected = if arity == 0 {
                        self.canonical_signature(dep, &[])?
                    } else {
                        let u = *params.first().ok_or(error)?;
                        self.canonical_signature(dep, &[u])?
                    };
                    let actual = self.decl_ty(dep).ok_or(KernelError::UnknownConst(dep))?;
                    // Reject missing or ill-typed dependencies of the canonical signature.
                    let check = self.infer_sort_impl(expected, false, 0, &mut budget)
                        .and_then(|_| self.is_def_eq_impl(actual, expected, 0, &mut budget));
                    if !check.map_err(|cause| {
                        if matches!(
                            cause,
                            KernelError::DepthExceeded | KernelError::FuelExhausted | KernelError::IndexOverflow { .. }
                        ) {
                            cause
                        } else {
                            error
                        }
                    })? {
                        return Err(error);
                    }
                }
            }
            Ok(VerifiedTheorem { name, used_axioms })
        }
    }

    /// Visit the declaration closure in a stable order. Export also needs implicit
    /// literal types and the constructor names printed in recursor rules.
    fn dependencies(
        &self,
        root: NameId,
        export: bool,
        mut visit_axiom: impl FnMut(NameId) -> Result<(), KernelError>,
    ) -> Result<ABTreeSet<'a, NameId>, KernelError> using alloc: Alloc<'_> {
        let mut needed = ABTreeSet::new_in(self.alloc);
        let mut worklist = guard(Vec::new(), alloc);
        let mut stack = guard(Vec::new(), alloc);
        needed.insert(root);
        worklist.get_mut().push(root);
        while let Some(dep) = worklist.get_mut().pop() {
            let Some(&decl) = self.decls.get(&dep) else {
                return Err(KernelError::UnknownConst(dep));
            };
            if let StoredDecl::Axiom { .. } = decl {
                visit_axiom(dep)?;
            }
            if let StoredDecl::Ctor { ind_name, .. } | StoredDecl::Recursor { ind_name, .. } = decl {
                if needed.insert(ind_name) {
                    worklist.get_mut().push(ind_name);
                }
            }
            self.collect_expr_consts(decl.ty(), stack.get_mut(), worklist.get_mut(), &mut needed)?;
            match decl {
                StoredDecl::Def { value, .. } => {
                    self.collect_expr_consts(value, stack.get_mut(), worklist.get_mut(), &mut needed)?;
                }
                StoredDecl::Inductive { ctors, .. } => {
                    for &ctor in self.name_slice(ctors) {
                        if needed.insert(ctor) {
                            worklist.get_mut().push(ctor);
                        }
                    }
                }
                StoredDecl::Recursor { rules, .. } => {
                    for rule in self.rule_slice(rules) {
                        if export && needed.insert(rule.ctor_name) {
                            worklist.get_mut().push(rule.ctor_name);
                        }
                        self.collect_expr_consts(rule.rhs, stack.get_mut(), worklist.get_mut(), &mut needed)?;
                    }
                }
                StoredDecl::Axiom { .. } | StoredDecl::Ctor { .. } | StoredDecl::Quot { .. } => {}
            }
        }
        Ok(needed)
    }

    /// Iterative traversal of `root` to enqueue all referenced declaration [`NameId`]s.
    fn collect_expr_consts(
        &self,
        root: ExprId,
        stack: &mut Vec<ExprId>,
        worklist: &mut Vec<NameId>,
        visited: &mut ABTreeSet<'a, NameId>,
    ) -> Result<(), KernelError> using alloc: Alloc<'_> {
        let mut seen_exprs: ABTreeSet<'a, ExprId> = ABTreeSet::new_in(self.alloc);
        stack.clear();
        stack.push(root);
        while let Some(cur) = stack.pop() {
            if !seen_exprs.insert(cur) {
                continue;
            }
            match self.expr(cur) {
                Expr::BVar(_) | Expr::Sort(_) => {}
                Expr::Lit(lit) => {
                    // Include the same implicit declarations for trust checks and export.
                    let names: &[&str] = match lit {
                        Literal::Nat(_) => &["Nat"],
                        Literal::Str(_) => &["String", "String.mk", "List.nil", "Char"],
                    };
                    for &text in names {
                        let name = self.lookup_name(text).ok_or(KernelError::DepthExceeded)?;
                        if visited.insert(name) {
                            worklist.push(name);
                        }
                    }
                }
                Expr::FVar { ty, .. } => stack.push(ty),
                Expr::Const { name, .. } => {
                    if visited.insert(name) {
                        worklist.push(name);
                    }
                }
                Expr::App(f, a) => {
                    stack.push(f);
                    stack.push(a);
                }
                Expr::Lam { binder_ty, body } | Expr::ForallE { binder_ty, body } => {
                    stack.push(binder_ty);
                    stack.push(body);
                }
                Expr::LetE { ty, val, body } => {
                    stack.push(ty);
                    stack.push(val);
                    stack.push(body);
                }
                Expr::Proj { struct_name, expr: inner, .. } => {
                    if visited.insert(struct_name) {
                        worklist.push(struct_name);
                    }
                    stack.push(inner);
                }
            }
        }
        Ok(())
    }

    // -------------------------------------------------------------------------
    // Lean 4 `.export` Certificate Loader & Exporter
    // -------------------------------------------------------------------------

    /// Parse and type-check a Lean 4 line-based `.export` kernel certificate.
    ///
    /// Supported tags:
    /// - Names: `#NS`, `#NI`
    /// - Universe levels: `#US`, `#UM`, `#UIM`, `#UP`
    /// - Expressions: `#EV`, `#ES`, `#EC`, `#EA`, `#EL`, `#EP`, `#EZ`, `#EJ`, `#ELN`, `#ELS`
    /// - Declarations: `#IND`, `#CTOR`, `#REC`, `#AX`, `#DEF`, `#THM`, `#QUOT`
    pub fn load_export(&mut self, src: &str) -> Result<ExportSummary, KernelError> {
        let start = self.decl_order.len();
        let height = self.next_def_height;
        let result = self.load_export_records(src, start);
        if result.is_err() && self.decl_order.len() != start {
            // Keep interned nodes stable, but never make a rejected prefix visible
            // to subsequent imports. Rebuild the declaration indexes only on error.
            self.decl_order.get_mut().truncate(start);
            self.next_def_height = height;
            let mut decls = ABTreeMap::new_in(self.alloc);
            let mut owners = ABTreeMap::new_in(self.alloc);
            for &name in self.decl_order.as_slice() {
                let &decl = self.decls.get(&name).ok_or(KernelError::UnknownConst(name))?;
                decls.insert(name, decl);
                if let StoredDecl::Inductive { ctors, .. } = decl {
                    for &ctor in self.name_slice(ctors) {
                        owners.insert(ctor, name);
                    }
                }
            }
            self.decls = decls;
            self.ctor_owners = owners;
        }
        result
    }

    fn load_export_records(&mut self, src: &str, start: usize) -> Result<ExportSummary, KernelError> {
        let mut exp_names: ABTreeMap<'a, u32, NameId> = ABTreeMap::new_in(self.alloc);
        let mut exp_levels: ABTreeMap<'a, u32, LevelId> = ABTreeMap::new_in(self.alloc);
        let mut exp_exprs: ABTreeMap<'a, u32, ExprId> = ABTreeMap::new_in(self.alloc);

        // Lean 4 export tables pre-seed index 0 as anonymous name "" and Level::Zero.
        exp_names.insert(0, NameId(0));
        exp_levels.insert(0, self.zero_level);

        let mut summary = ExportSummary { names: 0, levels: 0, exprs: 0, decls: 0 };

        // check_decl copies each slice into its range table before we reuse the storage.
        let mut params = guard(Vec::new(), self.alloc);
        let mut ctors = guard(Vec::new(), self.alloc);
        let mut rules = guard(Vec::new(), self.alloc);

        let mut at_header = true;
        for (line_idx, raw_line) in src.lines().enumerate() {
            // Each line increments at most one summary counter. Reject the first
            // unrepresentable line before any counter can wrap.
            let line_no = kernel_index(line_idx + 1)?;
            let line = raw_line.trim();
            if line.is_empty() || line.starts_with("--") || line.starts_with("//") {
                continue;
            }
            // Only the first non-comment record can be a version header.
            if line.contains('.') && line.bytes().all(|b| b.is_ascii_digit() || b == b'.') {
                let mut parts = line.split('.');
                if !at_header || !(0..3).all(|_| matches!(parts.next(), Some(s) if !s.is_empty()))
                    || parts.next().is_some()
                {
                    return Err(KernelError::ExportParseError {
                        line: line_no,
                        kind: ExportParseKind::InvalidHeader,
                    });
                }
                at_header = false;
                continue;
            }
            at_header = false;

            let mut tokens = line.split_ascii_whitespace();
            let Some(first) = tokens.next() else {
                continue;
            };

            if first.starts_with('#') {
                // Declaration line: `#IND`, `#CTOR`, `#REC`, `#AX`, `#DEF`, `#THM`, `#QUOT`.
                match first {
                    "#IND" => {
                        let nidx = parse_u32_tok(&mut tokens, line_no)?;
                        let num_params = parse_u32_tok(&mut tokens, line_no)?;
                        let ty_idx = parse_u32_tok(&mut tokens, line_no)?;
                        let num_ctors = parse_u32_tok(&mut tokens, line_no)?;
                        let name = lookup_export_name(&exp_names, nidx, line_no)?;
                        let ty = lookup_export_expr(&exp_exprs, ty_idx, line_no)?;
                        ctors.get_mut().clear();
                        with alloc = self.alloc {
                            for _ in 0..num_ctors {
                                let cidx = parse_u32_tok(&mut tokens, line_no)?;
                                ctors.get_mut().push(lookup_export_name(&exp_names, cidx, line_no)?);
                            }
                        }
                        let level_params = with alloc = self.alloc {
                            parse_export_name_list(params.get_mut(), &mut tokens, &exp_names, line_no)?
                        };
                        self.check_decl(Decl::Inductive {
                            name,
                            level_params,
                            num_params,
                            ty,
                            ctors: ctors.as_slice(),
                        })?;
                        summary.decls += 1;
                    }
                    "#CTOR" => {
                        let nidx = parse_u32_tok(&mut tokens, line_no)?;
                        let ind_nidx = parse_u32_tok(&mut tokens, line_no)?;
                        let ctor_idx = parse_u32_tok(&mut tokens, line_no)?;
                        let num_params = parse_u32_tok(&mut tokens, line_no)?;
                        let num_fields = parse_u32_tok(&mut tokens, line_no)?;
                        let ty_idx = parse_u32_tok(&mut tokens, line_no)?;
                        let name = lookup_export_name(&exp_names, nidx, line_no)?;
                        let ind_name = lookup_export_name(&exp_names, ind_nidx, line_no)?;
                        let ty = lookup_export_expr(&exp_exprs, ty_idx, line_no)?;
                        let level_params = with alloc = self.alloc {
                            parse_export_name_list(params.get_mut(), &mut tokens, &exp_names, line_no)?
                        };
                        self.check_decl(Decl::Ctor {
                            name,
                            ind_name,
                            ctor_idx,
                            num_params,
                            num_fields,
                            level_params,
                            ty,
                        })?;
                        summary.decls += 1;
                    }
                    "#REC" => {
                        let nidx = parse_u32_tok(&mut tokens, line_no)?;
                        let ind_nidx = parse_u32_tok(&mut tokens, line_no)?;
                        let num_params = parse_u32_tok(&mut tokens, line_no)?;
                        let num_indices = parse_u32_tok(&mut tokens, line_no)?;
                        let num_motives = parse_u32_tok(&mut tokens, line_no)?;
                        let num_minors = parse_u32_tok(&mut tokens, line_no)?;
                        let ty_idx = parse_u32_tok(&mut tokens, line_no)?;
                        let num_rules = parse_u32_tok(&mut tokens, line_no)?;
                        let name = lookup_export_name(&exp_names, nidx, line_no)?;
                        let ind_name = lookup_export_name(&exp_names, ind_nidx, line_no)?;
                        let ty = lookup_export_expr(&exp_exprs, ty_idx, line_no)?;
                        rules.get_mut().clear();
                        with alloc = self.alloc {
                            for _ in 0..num_rules {
                                let ctor_nidx = parse_u32_tok(&mut tokens, line_no)?;
                                let nfields = parse_u32_tok(&mut tokens, line_no)?;
                                let rhs_eidx = parse_u32_tok(&mut tokens, line_no)?;
                                let ctor_name = lookup_export_name(&exp_names, ctor_nidx, line_no)?;
                                let rhs = lookup_export_expr(&exp_exprs, rhs_eidx, line_no)?;
                                rules.get_mut().push(RecRule { ctor_name, nfields, rhs });
                            }
                        }
                        let level_params = with alloc = self.alloc {
                            parse_export_name_list(params.get_mut(), &mut tokens, &exp_names, line_no)?
                        };
                        self.check_decl(Decl::Recursor {
                            name,
                            ind_name,
                            num_params,
                            num_indices,
                            num_motives,
                            num_minors,
                            level_params,
                            ty,
                            rules: rules.as_slice(),
                        })?;
                        summary.decls += 1;
                    }
                    "#AX" => {
                        let nidx = parse_u32_tok(&mut tokens, line_no)?;
                        let eidx = parse_u32_tok(&mut tokens, line_no)?;
                        let name = lookup_export_name(&exp_names, nidx, line_no)?;
                        let ty = lookup_export_expr(&exp_exprs, eidx, line_no)?;
                        let level_params = with alloc = self.alloc {
                            parse_export_name_list(params.get_mut(), &mut tokens, &exp_names, line_no)?
                        };
                        self.check_decl(Decl::Axiom { name, level_params, ty })?;
                        summary.decls += 1;
                    }
                    "#DEF" => {
                        let nidx = parse_u32_tok(&mut tokens, line_no)?;
                        let ty_idx = parse_u32_tok(&mut tokens, line_no)?;
                        let val_idx = parse_u32_tok(&mut tokens, line_no)?;
                        let name = lookup_export_name(&exp_names, nidx, line_no)?;
                        let ty = lookup_export_expr(&exp_exprs, ty_idx, line_no)?;
                        let value = lookup_export_expr(&exp_exprs, val_idx, line_no)?;

                        // Optional lean4export reducibility hint (`O`, `A`, or `R <height>`).
                        let mut after_hint = tokens.clone();
                        if let Some(hint @ ("O" | "A" | "R")) = after_hint.next() {
                            tokens = after_hint;
                            if hint == "R" {
                                let _height = parse_u32_tok(&mut tokens, line_no)?;
                            }
                        }
                        let level_params = with alloc = self.alloc {
                            parse_export_name_list(params.get_mut(), &mut tokens, &exp_names, line_no)?
                        };
                        self.check_decl(Decl::Def {
                            name,
                            level_params,
                            ty,
                            value,
                            is_theorem: false,
                        })?;
                        summary.decls += 1;
                    }
                    "#THM" => {
                        let nidx = parse_u32_tok(&mut tokens, line_no)?;
                        let ty_idx = parse_u32_tok(&mut tokens, line_no)?;
                        let val_idx = parse_u32_tok(&mut tokens, line_no)?;
                        let name = lookup_export_name(&exp_names, nidx, line_no)?;
                        let ty = lookup_export_expr(&exp_exprs, ty_idx, line_no)?;
                        let value = lookup_export_expr(&exp_exprs, val_idx, line_no)?;
                        let level_params = with alloc = self.alloc {
                            parse_export_name_list(params.get_mut(), &mut tokens, &exp_names, line_no)?
                        };
                        self.check_decl(Decl::Def {
                            name,
                            level_params,
                            ty,
                            value,
                            is_theorem: true,
                        })?;
                        summary.decls += 1;
                    }
                    "#QUOT" => {
                        let nidx = parse_u32_tok(&mut tokens, line_no)?;
                        let ty_idx = parse_u32_tok(&mut tokens, line_no)?;
                        let name = lookup_export_name(&exp_names, nidx, line_no)?;
                        let ty = lookup_export_expr(&exp_exprs, ty_idx, line_no)?;
                        let level_params = with alloc = self.alloc {
                            parse_export_name_list(params.get_mut(), &mut tokens, &exp_names, line_no)?
                        };
                        self.check_decl(Decl::Quot { name, level_params, ty })?;
                        summary.decls += 1;
                    }
                    _ => {
                        return Err(KernelError::ExportParseError {
                            line: line_no,
                            kind: ExportParseKind::UnknownTag,
                        });
                    }
                }
            } else {
                // Indexed item line: `<id> <TAG> <args...>`.
                let id = parse_export_uint::<u32>(first, line_no)?;
                let tag = tokens.next().ok_or(KernelError::ExportParseError {
                    line: line_no,
                    kind: ExportParseKind::MissingToken,
                })?;

                // Names, levels and expressions have independent index spaces.
                // In particular neither pre-seeded zero can be rebound.
                let duplicate = match tag {
                    "#NS" | "#NI" => exp_names.contains_key(&id),
                    "#US" | "#UM" | "#UIM" | "#UP" => exp_levels.contains_key(&id),
                    _ => exp_exprs.contains_key(&id),
                };
                if duplicate {
                    return Err(KernelError::ExportParseError {
                        line: line_no,
                        kind: ExportParseKind::DuplicateIndex(id),
                    });
                }
                match tag {
                    "#NS" => {
                        let parent_idx = parse_u32_tok(&mut tokens, line_no)?;
                        let seg = tokens.next().ok_or(KernelError::ExportParseError {
                            line: line_no,
                            kind: ExportParseKind::MissingToken,
                        })?;
                        if !is_export_name(seg) {
                            return Err(KernelError::ExportParseError {
                                line: line_no,
                                kind: ExportParseKind::InvalidName,
                            });
                        }
                        let parent_id = lookup_export_name(&exp_names, parent_idx, line_no)?;
                        let full = self.join_name_str(parent_id, seg);
                        if full.0 == u32::MAX {
                            return Err(KernelError::DepthExceeded);
                        }
                        exp_names.insert(id, full);
                        summary.names += 1;
                    }
                    "#NI" => {
                        let parent_idx = parse_u32_tok(&mut tokens, line_no)?;
                        let num = parse_u64_tok(&mut tokens, line_no)?;
                        let parent_id = lookup_export_name(&exp_names, parent_idx, line_no)?;
                        let full = self.join_name_num(parent_id, num);
                        if full.0 == u32::MAX {
                            return Err(KernelError::DepthExceeded);
                        }
                        exp_names.insert(id, full);
                        summary.names += 1;
                    }
                    "#US" => {
                        let uidx = parse_u32_tok(&mut tokens, line_no)?;
                        let u = lookup_export_level(&exp_levels, uidx, line_no)?;
                        let lvl = self.mk_level_succ(u);
                        if lvl.0 == u32::MAX {
                            return Err(KernelError::DepthExceeded);
                        }
                        exp_levels.insert(id, lvl);
                        summary.levels += 1;
                    }
                    "#UM" => {
                        let u1_idx = parse_u32_tok(&mut tokens, line_no)?;
                        let u2_idx = parse_u32_tok(&mut tokens, line_no)?;
                        let u1 = lookup_export_level(&exp_levels, u1_idx, line_no)?;
                        let u2 = lookup_export_level(&exp_levels, u2_idx, line_no)?;
                        let lvl = self.mk_level_max(u1, u2);
                        if lvl.0 == u32::MAX {
                            return Err(KernelError::DepthExceeded);
                        }
                        exp_levels.insert(id, lvl);
                        summary.levels += 1;
                    }
                    "#UIM" => {
                        let u1_idx = parse_u32_tok(&mut tokens, line_no)?;
                        let u2_idx = parse_u32_tok(&mut tokens, line_no)?;
                        let u1 = lookup_export_level(&exp_levels, u1_idx, line_no)?;
                        let u2 = lookup_export_level(&exp_levels, u2_idx, line_no)?;
                        let lvl = self.mk_level_imax(u1, u2);
                        if lvl.0 == u32::MAX {
                            return Err(KernelError::DepthExceeded);
                        }
                        exp_levels.insert(id, lvl);
                        summary.levels += 1;
                    }
                    "#UP" => {
                        let nidx = parse_u32_tok(&mut tokens, line_no)?;
                        let name = lookup_export_name(&exp_names, nidx, line_no)?;
                        let lvl = self.mk_level_param(name);
                        if lvl.0 == u32::MAX {
                            return Err(KernelError::DepthExceeded);
                        }
                        exp_levels.insert(id, lvl);
                        summary.levels += 1;
                    }
                    "#EV" => {
                        let bvar = parse_u32_tok(&mut tokens, line_no)?;
                        let expr = self.mk_bvar(bvar);
                        exp_exprs.insert(id, self.checked_expr(expr)?);
                        summary.exprs += 1;
                    }
                    "#ES" => {
                        let uidx = parse_u32_tok(&mut tokens, line_no)?;
                        let lvl = lookup_export_level(&exp_levels, uidx, line_no)?;
                        let expr = self.mk_sort(lvl);
                        exp_exprs.insert(id, self.checked_expr(expr)?);
                        summary.exprs += 1;
                    }
                    "#EC" => {
                        let nidx = parse_u32_tok(&mut tokens, line_no)?;
                        let name = lookup_export_name(&exp_names, nidx, line_no)?;
                        let lvls = with alloc = self.alloc {
                            let mut lvls = guard(Vec::new(), alloc);
                            for tok in &mut tokens {
                                let uidx = parse_export_uint::<u32>(tok, line_no)?;
                                lvls.get_mut().push(lookup_export_level(&exp_levels, uidx, line_no)?);
                            }
                            lvls
                        };
                        let expr = self.mk_const(name, lvls.as_slice());
                        exp_exprs.insert(id, self.checked_expr(expr)?);
                        summary.exprs += 1;
                    }
                    "#EA" => {
                        let f_idx = parse_u32_tok(&mut tokens, line_no)?;
                        let a_idx = parse_u32_tok(&mut tokens, line_no)?;
                        let f = lookup_export_expr(&exp_exprs, f_idx, line_no)?;
                        let a = lookup_export_expr(&exp_exprs, a_idx, line_no)?;
                        let expr = self.mk_app(f, a);
                        exp_exprs.insert(id, self.checked_expr(expr)?);
                        summary.exprs += 1;
                    }
                    "#EL" | "#EP" => {
                        let bi = tokens.next().ok_or(KernelError::ExportParseError {
                            line: line_no,
                            kind: ExportParseKind::MissingToken,
                        })?;
                        if !matches!(bi, "#BD" | "#BI" | "#BS" | "#BC") {
                            return Err(KernelError::ExportParseError {
                                line: line_no,
                                kind: ExportParseKind::InvalidBinderInfo,
                            });
                        }
                        let binder_nidx = parse_u32_tok(&mut tokens, line_no)?;
                        let _binder_name = lookup_export_name(&exp_names, binder_nidx, line_no)?;
                        let ty_idx = parse_u32_tok(&mut tokens, line_no)?;
                        let body_idx = parse_u32_tok(&mut tokens, line_no)?;
                        let binder_ty = lookup_export_expr(&exp_exprs, ty_idx, line_no)?;
                        let body = lookup_export_expr(&exp_exprs, body_idx, line_no)?;
                        let expr = if tag == "#EL" {
                            self.mk_lam(binder_ty, body)
                        } else {
                            self.mk_forall(binder_ty, body)
                        };
                        exp_exprs.insert(id, self.checked_expr(expr)?);
                        summary.exprs += 1;
                    }
                    "#EZ" => {
                        let binder_nidx = parse_u32_tok(&mut tokens, line_no)?;
                        let _binder_name = lookup_export_name(&exp_names, binder_nidx, line_no)?;
                        let ty_idx = parse_u32_tok(&mut tokens, line_no)?;
                        let val_idx = parse_u32_tok(&mut tokens, line_no)?;
                        let body_idx = parse_u32_tok(&mut tokens, line_no)?;
                        let ty = lookup_export_expr(&exp_exprs, ty_idx, line_no)?;
                        let val = lookup_export_expr(&exp_exprs, val_idx, line_no)?;
                        let body = lookup_export_expr(&exp_exprs, body_idx, line_no)?;
                        let expr = self.mk_let(ty, val, body);
                        exp_exprs.insert(id, self.checked_expr(expr)?);
                        summary.exprs += 1;
                    }
                    "#EJ" => {
                        let struct_nidx = parse_u32_tok(&mut tokens, line_no)?;
                        let field_idx = parse_u32_tok(&mut tokens, line_no)?;
                        let inner_idx = parse_u32_tok(&mut tokens, line_no)?;
                        let struct_name = lookup_export_name(&exp_names, struct_nidx, line_no)?;
                        let inner = lookup_export_expr(&exp_exprs, inner_idx, line_no)?;
                        let expr = self.mk_proj(struct_name, field_idx, inner);
                        exp_exprs.insert(id, self.checked_expr(expr)?);
                        summary.exprs += 1;
                    }
                    "#ELN" => {
                        let n = parse_u64_tok(&mut tokens, line_no)?;
                        let expr = self.mk_lit_nat(n);
                        exp_exprs.insert(id, self.checked_expr(expr)?);
                        summary.exprs += 1;
                    }
                    "#ELS" => {
                        let invalid = |kind| KernelError::ExportParseError { line: line_no, kind };
                        let bytes = with alloc = self.alloc {
                            let mut bytes = guard(Vec::new(), alloc);
                            for hex_tok in &mut tokens {
                                // from_str_radix accepts a leading plus, but #ELS requires two digits.
                                if hex_tok.len() != 2 || hex_tok.starts_with('+') {
                                    return Err(invalid(ExportParseKind::InvalidHexString));
                                }
                                let b = u8::from_str_radix(hex_tok, 16)
                                    .map_err(|cause| invalid(ExportParseKind::InvalidHexByte(*cause.kind())))?;
                                bytes.get_mut().push(b);
                            }
                            bytes
                        };
                        let text = core::str::from_utf8(bytes.as_slice())
                            .map_err(|cause| invalid(ExportParseKind::InvalidUtf8(cause)))?;
                        let s_id = self.intern_name(text);
                        if s_id.0 == u32::MAX {
                            return Err(KernelError::DepthExceeded);
                        }
                        let expr = self.mk_lit_str(s_id);
                        exp_exprs.insert(id, self.checked_expr(expr)?);
                        summary.exprs += 1;
                    }
                    _ => {
                        return Err(KernelError::ExportParseError {
                            line: line_no,
                            kind: ExportParseKind::UnknownTag,
                        });
                    }
                }
            }
            if tokens.next().is_some() {
                return Err(KernelError::ExportParseError {
                    line: line_no,
                    kind: ExportParseKind::TrailingToken,
                });
            }
        }

        let added = self.decl_order.as_slice().get(start..).ok_or(KernelError::DepthExceeded)?;
        for &name in added {
            if let Some(ctors) = self.inductive_ctors(name) {
                self.check_export_ctors(name, ctors)?;
            }
        }
        Ok(summary)
    }

    // Interactive construction can temporarily leave a family incomplete.
    // A replayable certificate must contain all its advertised constructors.
    fn check_export_ctors(&self, name: NameId, ctors: &[NameId]) -> Result<(), KernelError> {
        for ctor in ctors {
            let Some(&StoredDecl::Ctor { ind_name, .. }) = self.decls.get(ctor) else {
                return Err(KernelError::InvalidInductive(name));
            };
            if ind_name != name {
                return Err(KernelError::InvalidInductive(name));
            }
        }
        Ok(())
    }

    /// Serialize the entire kernel environment in canonical insertion order as a deterministic
    /// Lean 4 `.export` certificate (header `3.0.0`, `#NS`, `#US/#UM/#UIM/#UP`,
    /// `#EV/#ES/#EC/#EA/#EL/#EP/#EZ/#EJ/#ELN/#ELS`, and
    /// `#IND/#CTOR/#REC/#AX/#DEF/#THM/#QUOT`).
    pub fn export_env(&self) -> Result<Guarded<'a, String>, KernelError> {
        let mut writer = ExportWriter::new(self);
        for &name in self.decl_order.as_slice() {
            writer.emit_decl(name)?;
        }
        writer.finish()
    }

    /// Serialize a self-contained Lean 4 `.export` certificate for `theorem_name`, containing the
    /// exact transitive dependency closure of `theorem_name` in topological insertion order.
    ///
    /// A fresh `KernelEnv::new_in(alloc)` loading the returned certificate via `load_export` and
    /// calling `verify_theorem` will independently re-check the theorem and all its dependencies.
    pub fn export_theorem_cert(&self, theorem_name: NameId) -> Result<Guarded<'a, String>, KernelError> {
        let needed = with alloc = self.alloc {
            self.dependencies(theorem_name, true, |_| Ok(()))?
        };
        // ProofCertificate owns this buffer directly across the crate boundary.
        let mut writer = ExportWriter::new(self);
        for &name in self.decl_order.as_slice() {
            if needed.contains(&name) {
                writer.emit_decl(name)?;
            }
        }
        writer.finish()
    }

    fn join_name_str(&mut self, parent: NameId, seg: &str) -> NameId {
        with alloc = self.alloc {
            if parent.0 == 0 {
                return self.intern_name(seg);
            }
            let parent_str = self.name_str(parent);
            let mut buf = guard(String::new(), alloc);
            buf.get_mut().push_str(parent_str);
            buf.get_mut().push('.');
            buf.get_mut().push_str(seg);
            self.intern_name(buf.as_str())
        }
    }

    fn join_name_num(&mut self, parent: NameId, num: u64) -> NameId {
        let digits = format_scratch(self.alloc, format_args!("{num}"));
        self.join_name_str(parent, digits.as_str())
    }
}

/// Deterministic serializer emitting Lean 4 `.export` lines on demand in topological DAG order.
struct ExportWriter<'env, 'a> {
    env: &'env KernelEnv<'a>,
    out: Guarded<'a, String>,
    name_ids: ABTreeMap<'a, &'env str, u32>,
    name_id_cache: ABTreeMap<'a, NameId, u32>,
    level_ids: ABTreeMap<'a, LevelId, u32>,
    expr_ids: ABTreeMap<'a, ExprId, u32>,
    next_name: u32,
    next_level: u32,
    next_expr: u32,
}

impl<'env, 'a> ExportWriter<'env, 'a> {
    fn new(env: &'env KernelEnv<'a>) -> Self {
        let alloc = env.alloc;
        let out = with alloc = env.alloc { Guarded::from_str("3.0.0\n") };

        let mut name_ids = ABTreeMap::new_in(alloc);
        name_ids.insert("", 0);

        let mut name_id_cache = ABTreeMap::new_in(alloc);
        name_id_cache.insert(NameId(0), 0);

        let mut level_ids = ABTreeMap::new_in(alloc);
        level_ids.insert(env.zero_level, 0);

        Self {
            env,
            out,
            name_ids,
            name_id_cache,
            level_ids,
            expr_ids: ABTreeMap::new_in(alloc),
            next_name: 1,
            next_level: 1,
            next_expr: 0,
        }
    }

    fn push_str(&mut self, text: &str) {
        with alloc = self.env.alloc {
            self.out.get_mut().push_str(text);
        }
    }

    fn push(&mut self, ch: char) {
        with alloc = self.env.alloc {
            self.out.get_mut().push(ch);
        }
    }

    fn finish(self) -> Result<Guarded<'a, String>, KernelError> {
        // Never publish a certificate whose saturated counters could alias two nodes.
        if self.next_name == u32::MAX || self.next_level == u32::MAX || self.next_expr == u32::MAX {
            return Err(KernelError::DepthExceeded);
        }
        Ok(self.out)
    }

    fn emit_name_str(&mut self, mut name: &'env str) -> u32 {
        // A single certificate token can contain arbitrarily many dots.
        // Walk back to a cached prefix without recursing on the native stack.
        with alloc = self.env.alloc {
            let mut pending = guard(Vec::new(), alloc);
            let mut parent_id = loop {
                if let Some(&id) = self.name_ids.get(name) {
                    break id;
                }
                let (parent, seg) = name.rsplit_once('.').unwrap_or(("", name));
                pending.get_mut().push((name, seg));
                name = parent;
            };
            while let Some((prefix, seg)) = pending.get_mut().pop() {
                let id = self.next_name;
                self.next_name = self.next_name.saturating_add(1);
                self.push_u32(id);
                self.push_str(" #NS ");
                self.push_u32(parent_id);
                self.push(' ');
                self.push_str(seg);
                self.push('\n');
                self.name_ids.insert(prefix, id);
                parent_id = id;
            }
            parent_id
        }
    }

    fn emit_name(&mut self, id: NameId) -> Result<u32, KernelError> {
        if let Some(&exp_id) = self.name_id_cache.get(&id) {
            return Ok(exp_id);
        }
        let env = self.env;
        let text = env.name_str(id);
        if !is_export_name(text) {
            return Err(KernelError::ExportParseError { line: 0, kind: ExportParseKind::InvalidName });
        }
        let exp_id = self.emit_name_str(text);
        self.name_id_cache.insert(id, exp_id);
        Ok(exp_id)
    }

    fn emit_level(&mut self, lvl: LevelId, depth: u32) -> Result<u32, KernelError> {
        if depth > self.env.max_depth {
            return Err(KernelError::DepthExceeded);
        }
        if let Some(&exp_id) = self.level_ids.get(&lvl) {
            return Ok(exp_id);
        }
        let exp_id = match self.env.level(lvl) {
            Level::Zero => 0,
            Level::Succ(u) => {
                let u_id = self.emit_level(u, depth + 1)?;
                let id = self.next_level;
                self.next_level = self.next_level.saturating_add(1);
                self.push_u32(id);
                self.push_str(" #US ");
                self.push_u32(u_id);
                self.push('\n');
                id
            }
            Level::Max(u, v) => {
                let u_id = self.emit_level(u, depth + 1)?;
                let v_id = self.emit_level(v, depth + 1)?;
                let id = self.next_level;
                self.next_level = self.next_level.saturating_add(1);
                self.push_u32(id);
                self.push_str(" #UM ");
                self.push_u32(u_id);
                self.push(' ');
                self.push_u32(v_id);
                self.push('\n');
                id
            }
            Level::IMax(u, v) => {
                let u_id = self.emit_level(u, depth + 1)?;
                let v_id = self.emit_level(v, depth + 1)?;
                let id = self.next_level;
                self.next_level = self.next_level.saturating_add(1);
                self.push_u32(id);
                self.push_str(" #UIM ");
                self.push_u32(u_id);
                self.push(' ');
                self.push_u32(v_id);
                self.push('\n');
                id
            }
            Level::Param(p) => {
                let p_id = self.emit_name(p)?;
                let id = self.next_level;
                self.next_level = self.next_level.saturating_add(1);
                self.push_u32(id);
                self.push_str(" #UP ");
                self.push_u32(p_id);
                self.push('\n');
                id
            }
        };
        self.level_ids.insert(lvl, exp_id);
        Ok(exp_id)
    }

    fn alloc_expr_id(&mut self) -> u32 {
        let id = self.next_expr;
        self.next_expr = self.next_expr.saturating_add(1);
        id
    }

    fn emit_expr(&mut self, root: ExprId) -> Result<u32, KernelError> {
        with alloc = self.env.alloc {
            if let Some(&id) = self.expr_ids.get(&root) {
                return Ok(id);
            }
            let mut stack = guard(Vec::new(), alloc);
            stack.get_mut().push((root, false));

            while let Some((cur, ready)) = stack.get_mut().pop() {
                if self.expr_ids.contains_key(&cur) {
                    continue;
                }
                if !ready {
                    stack.get_mut().push((cur, true));
                    match self.env.expr(cur) {
                        Expr::BVar(_) | Expr::Sort(_) | Expr::Const { .. } | Expr::Lit(_) => {}
                        Expr::FVar { .. } => return Err(KernelError::LooseBVar(0)),
                        Expr::App(f, a) => {
                            stack.get_mut().push((a, false));
                            stack.get_mut().push((f, false));
                        }
                        Expr::Lam { binder_ty, body } | Expr::ForallE { binder_ty, body } => {
                            stack.get_mut().push((body, false));
                            stack.get_mut().push((binder_ty, false));
                        }
                        Expr::LetE { ty, val, body } => {
                            stack.get_mut().push((body, false));
                            stack.get_mut().push((val, false));
                            stack.get_mut().push((ty, false));
                        }
                        Expr::Proj { expr: inner, .. } => {
                            stack.get_mut().push((inner, false));
                        }
                    }
                    continue;
                }

                let id = match self.env.expr(cur) {
                    Expr::BVar(i) => {
                        let id = self.alloc_expr_id();
                        self.push_u32(id);
                        self.push_str(" #EV ");
                        self.push_u32(i);
                        self.push('\n');
                        id
                    }
                    Expr::FVar { .. } => return Err(KernelError::LooseBVar(0)),
                    Expr::Sort(l) => {
                        let l_id = self.emit_level(l, 0)?;
                        let id = self.alloc_expr_id();
                        self.push_u32(id);
                        self.push_str(" #ES ");
                        self.push_u32(l_id);
                        self.push('\n');
                        id
                    }
                    Expr::Const { name, levels } => {
                        let n_id = self.emit_name(name)?;
                        let mut lvl_ids = guard(Vec::with_capacity(idx(levels.len).min(1024)), alloc);
                        for &l in self.env.const_levels(levels) {
                            lvl_ids.get_mut().push(self.emit_level(l, 0)?);
                        }
                        let id = self.alloc_expr_id();
                        self.push_u32(id);
                        self.push_str(" #EC ");
                        self.push_u32(n_id);
                        for &li in lvl_ids.as_slice() {
                            self.push(' ');
                            self.push_u32(li);
                        }
                        self.push('\n');
                        id
                    }
                    Expr::App(f, a) => {
                        let f_id = self.expr_ids.get(&f).copied().ok_or(KernelError::LooseBVar(0))?;
                        let a_id = self.expr_ids.get(&a).copied().ok_or(KernelError::LooseBVar(0))?;
                        let id = self.alloc_expr_id();
                        self.push_u32(id);
                        self.push_str(" #EA ");
                        self.push_u32(f_id);
                        self.push(' ');
                        self.push_u32(a_id);
                        self.push('\n');
                        id
                    }
                    Expr::Lam { binder_ty, body } => {
                        let t_id =
                            self.expr_ids.get(&binder_ty).copied().ok_or(KernelError::LooseBVar(0))?;
                        let b_id =
                            self.expr_ids.get(&body).copied().ok_or(KernelError::LooseBVar(0))?;
                        let id = self.alloc_expr_id();
                        self.push_u32(id);
                        self.push_str(" #EL #BD 0 ");
                        self.push_u32(t_id);
                        self.push(' ');
                        self.push_u32(b_id);
                        self.push('\n');
                        id
                    }
                    Expr::ForallE { binder_ty, body } => {
                        let t_id =
                            self.expr_ids.get(&binder_ty).copied().ok_or(KernelError::LooseBVar(0))?;
                        let b_id =
                            self.expr_ids.get(&body).copied().ok_or(KernelError::LooseBVar(0))?;
                        let id = self.alloc_expr_id();
                        self.push_u32(id);
                        self.push_str(" #EP #BD 0 ");
                        self.push_u32(t_id);
                        self.push(' ');
                        self.push_u32(b_id);
                        self.push('\n');
                        id
                    }
                    Expr::LetE { ty, val, body } => {
                        let t_id = self.expr_ids.get(&ty).copied().ok_or(KernelError::LooseBVar(0))?;
                        let v_id = self.expr_ids.get(&val).copied().ok_or(KernelError::LooseBVar(0))?;
                        let b_id =
                            self.expr_ids.get(&body).copied().ok_or(KernelError::LooseBVar(0))?;
                        let id = self.alloc_expr_id();
                        self.push_u32(id);
                        self.push_str(" #EZ 0 ");
                        self.push_u32(t_id);
                        self.push(' ');
                        self.push_u32(v_id);
                        self.push(' ');
                        self.push_u32(b_id);
                        self.push('\n');
                        id
                    }
                    Expr::Lit(Literal::Nat(n)) => {
                        let id = self.alloc_expr_id();
                        self.push_u32(id);
                        self.push_str(" #ELN ");
                        self.push_u64(n);
                        self.push('\n');
                        id
                    }
                    Expr::Lit(Literal::Str(s)) => {
                        let id = self.alloc_expr_id();
                        self.push_u32(id);
                        self.push_str(" #ELS");
                        for &b in self.env.name_str(s).as_bytes() {
                            self.push(' ');
                            self.push_hex_byte(b);
                        }
                        self.push('\n');
                        id
                    }
                    Expr::Proj { struct_name, field_idx, expr: inner } => {
                        let s_id = self.emit_name(struct_name)?;
                        let inner_id =
                            self.expr_ids.get(&inner).copied().ok_or(KernelError::LooseBVar(0))?;
                        let id = self.alloc_expr_id();
                        self.push_u32(id);
                        self.push_str(" #EJ ");
                        self.push_u32(s_id);
                        self.push(' ');
                        self.push_u32(field_idx);
                        self.push(' ');
                        self.push_u32(inner_id);
                        self.push('\n');
                        id
                    }
                };
                self.expr_ids.insert(cur, id);
            }

            self.expr_ids.get(&root).copied().ok_or(KernelError::LooseBVar(0))
        }
    }

    fn emit_name_list(&mut self, range: NameRange) -> Result<Guarded<'a, Vec<u32>>, KernelError> {
        with alloc = self.env.alloc {
            let mut ids = guard(Vec::with_capacity(idx(range.len).min(1024)), alloc);
            for &n in self.env.name_slice(range) {
                ids.get_mut().push(self.emit_name(n)?);
            }
            Ok(ids)
        }
    }

    fn push_trailing_ids(&mut self, ids: &[u32]) {
        for &id in ids {
            self.push(' ');
            self.push_u32(id);
        }
    }

    fn emit_decl(&mut self, name: NameId) -> Result<(), KernelError> {
        with alloc = self.env.alloc {
            let Some(&decl) = self.env.decls.get(&name) else {
                return Err(KernelError::UnknownConst(name));
            };
            match decl {
                StoredDecl::Axiom { level_params, ty } => {
                    let n_id = self.emit_name(name)?;
                    let ty_id = self.emit_expr(ty)?;
                    let lp_ids = self.emit_name_list(level_params)?;
                    self.push_str("#AX ");
                    self.push_u32(n_id);
                    self.push(' ');
                    self.push_u32(ty_id);
                    self.push_trailing_ids(lp_ids.as_slice());
                    self.push('\n');
                }
                StoredDecl::Def { level_params, ty, value, is_theorem, height } => {
                    let n_id = self.emit_name(name)?;
                    let ty_id = self.emit_expr(ty)?;
                    let val_id = self.emit_expr(value)?;
                    let lp_ids = self.emit_name_list(level_params)?;
                    if is_theorem {
                        self.push_str("#THM ");
                        self.push_u32(n_id);
                        self.push(' ');
                        self.push_u32(ty_id);
                        self.push(' ');
                        self.push_u32(val_id);
                        self.push_trailing_ids(lp_ids.as_slice());
                        self.push('\n');
                    } else {
                        self.push_str("#DEF ");
                        self.push_u32(n_id);
                        self.push(' ');
                        self.push_u32(ty_id);
                        self.push(' ');
                        self.push_u32(val_id);
                        self.push_str(" R ");
                        self.push_u32(height);
                        self.push_trailing_ids(lp_ids.as_slice());
                        self.push('\n');
                    }
                }
                StoredDecl::Inductive { level_params, num_params, ty, ctors } => {
                    self.env.check_export_ctors(name, self.env.name_slice(ctors))?;
                    let n_id = self.emit_name(name)?;
                    let ty_id = self.emit_expr(ty)?;
                    let ctor_ids = self.emit_name_list(ctors)?;
                    let lp_ids = self.emit_name_list(level_params)?;
                    self.push_str("#IND ");
                    self.push_u32(n_id);
                    self.push(' ');
                    self.push_u32(num_params);
                    self.push(' ');
                    self.push_u32(ty_id);
                    self.push(' ');
                    self.push_u32(ctors.len);
                    self.push_trailing_ids(ctor_ids.as_slice());
                    self.push_trailing_ids(lp_ids.as_slice());
                    self.push('\n');
                }
                StoredDecl::Ctor { ind_name, ctor_idx, num_params, num_fields, level_params, ty } => {
                    let n_id = self.emit_name(name)?;
                    let ind_id = self.emit_name(ind_name)?;
                    let ty_id = self.emit_expr(ty)?;
                    let lp_ids = self.emit_name_list(level_params)?;
                    self.push_str("#CTOR ");
                    self.push_u32(n_id);
                    self.push(' ');
                    self.push_u32(ind_id);
                    self.push(' ');
                    self.push_u32(ctor_idx);
                    self.push(' ');
                    self.push_u32(num_params);
                    self.push(' ');
                    self.push_u32(num_fields);
                    self.push(' ');
                    self.push_u32(ty_id);
                    self.push_trailing_ids(lp_ids.as_slice());
                    self.push('\n');
                }
                StoredDecl::Recursor {
                    ind_name,
                    num_params,
                    num_indices,
                    num_motives,
                    num_minors,
                    level_params,
                    ty,
                    rules,
                } => {
                    let n_id = self.emit_name(name)?;
                    let ind_id = self.emit_name(ind_name)?;
                    let ty_id = self.emit_expr(ty)?;
                    let mut rule_ids = guard(Vec::with_capacity(idx(rules.len).min(1024)), alloc);
                    for &r in self.env.rule_slice(rules) {
                        let c_id = self.emit_name(r.ctor_name)?;
                        let rhs_id = self.emit_expr(r.rhs)?;
                        rule_ids.get_mut().push((c_id, r.nfields, rhs_id));
                    }
                    let lp_ids = self.emit_name_list(level_params)?;
                    self.push_str("#REC ");
                    self.push_u32(n_id);
                    self.push(' ');
                    self.push_u32(ind_id);
                    self.push(' ');
                    self.push_u32(num_params);
                    self.push(' ');
                    self.push_u32(num_indices);
                    self.push(' ');
                    self.push_u32(num_motives);
                    self.push(' ');
                    self.push_u32(num_minors);
                    self.push(' ');
                    self.push_u32(ty_id);
                    self.push(' ');
                    self.push_u32(rules.len);
                    for &(c_id, nfields, rhs_id) in rule_ids.as_slice() {
                        self.push(' ');
                        self.push_u32(c_id);
                        self.push(' ');
                        self.push_u32(nfields);
                        self.push(' ');
                        self.push_u32(rhs_id);
                    }
                    self.push_trailing_ids(lp_ids.as_slice());
                    self.push('\n');
                }
                StoredDecl::Quot { level_params, ty } => {
                    let n_id = self.emit_name(name)?;
                    let ty_id = self.emit_expr(ty)?;
                    let lp_ids = self.emit_name_list(level_params)?;
                    self.push_str("#QUOT ");
                    self.push_u32(n_id);
                    self.push(' ');
                    self.push_u32(ty_id);
                    self.push_trailing_ids(lp_ids.as_slice());
                    self.push('\n');
                }
            }
            Ok(())
        }
    }

    fn push_u64(&mut self, num: u64) {
        with alloc = self.env.alloc {
            format_into(self.out.get_mut(), format_args!("{num}"));
        }
    }

    fn push_u32(&mut self, num: u32) {
        self.push_u64(u64::from(num));
    }

    fn push_hex_byte(&mut self, b: u8) {
        for nibble in [b >> 4, b & 0x0f] {
            let digit = if nibble < 10 { b'0' + nibble } else { b'a' + (nibble - 10) };
            self.push(char::from(digit));
        }
    }
}

// A name must round-trip through space-delimited #NS records. String literal
// contents share the interner but are encoded separately as hexadecimal bytes.
fn is_export_name(text: &str) -> bool {
    text.split('.').all(|part| !part.is_empty())
        && !text.chars().any(|ch| ch.is_whitespace() || ch.is_control())
}

fn parse_export_uint<T: core::str::FromStr<Err = core::num::ParseIntError>>(
    s: &str,
    line: u32,
) -> Result<T, KernelError> {
    let invalid = |kind| KernelError::ExportParseError { line, kind: ExportParseKind::InvalidInteger(kind) };
    if s.starts_with('+') {
        return Err(invalid(core::num::IntErrorKind::InvalidDigit));
    }
    s.parse::<T>().map_err(|cause| invalid(*cause.kind()))
}

fn parse_u32_tok<'s>(
    tokens: &mut impl Iterator<Item = &'s str>,
    line: u32,
) -> Result<u32, KernelError> {
    let tok = tokens.next().ok_or(KernelError::ExportParseError {
        line,
        kind: ExportParseKind::MissingToken,
    })?;
    parse_export_uint(tok, line)
}

fn parse_u64_tok<'s>(
    tokens: &mut impl Iterator<Item = &'s str>,
    line: u32,
) -> Result<u64, KernelError> {
    let tok = tokens.next().ok_or(KernelError::ExportParseError {
        line,
        kind: ExportParseKind::MissingToken,
    })?;
    parse_export_uint(tok, line)
}

fn lookup_export_name<'a>(
    map: &ABTreeMap<'a, u32, NameId>,
    id: u32,
    line: u32,
) -> Result<NameId, KernelError> {
    map.get(&id).copied().ok_or(KernelError::ExportParseError {
        line,
        kind: ExportParseKind::UnknownNameIndex(id),
    })
}

fn lookup_export_level<'a>(
    map: &ABTreeMap<'a, u32, LevelId>,
    id: u32,
    line: u32,
) -> Result<LevelId, KernelError> {
    map.get(&id).copied().ok_or(KernelError::ExportParseError {
        line,
        kind: ExportParseKind::UnknownLevelIndex(id),
    })
}

fn lookup_export_expr<'a>(
    map: &ABTreeMap<'a, u32, ExprId>,
    id: u32,
    line: u32,
) -> Result<ExprId, KernelError> {
    map.get(&id).copied().ok_or(KernelError::ExportParseError {
        line,
        kind: ExportParseKind::UnknownExprIndex(id),
    })
}

fn parse_export_name_list<'buf, 's>(
    out: &'buf mut Vec<NameId>,
    tokens: &mut impl Iterator<Item = &'s str>,
    map: &ABTreeMap<'_, u32, NameId>,
    line: u32,
) -> Result<&'buf [NameId], KernelError> using alloc: Alloc<'_> {
    out.clear();
    for tok in tokens {
        let idx_val = parse_export_uint::<u32>(tok, line)?;
        out.push(lookup_export_name(map, idx_val, line)?);
    }
    Ok(out.as_slice())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn alloc() -> Alloc<'static> {
        blaze_own::testing::heap().alloc()
    }

    /// Populate `Eq`, `Eq.refl`, `Eq.rec`, `True`, `True.intro`, `False`, `False.rec`.
    fn add_core_logic(env: &mut KernelEnv<'static>) {
        let u_name = env.intern_name("u");
        let v_name = env.intern_name("v");
        let u_lvl = env.mk_level_param(u_name);
        let v_lvl = env.mk_level_param(v_name);
        let prop = env.mk_prop();
        let sort_u = env.mk_sort(u_lvl);
        let sort_v = env.mk_sort(v_lvl);

        // True : Prop, True.intro : True
        let true_n = env.intern_name("True");
        let true_intro_n = env.intern_name("True.intro");
        let true_c = env.mk_const(true_n, &[]);
        env.check_decl(Decl::Inductive {
            name: true_n,
            level_params: &[],
            num_params: 0,
            ty: prop,
            ctors: &[true_intro_n],
        })
        .expect("check fixture declaration");
        env.check_decl(Decl::Ctor {
            name: true_intro_n,
            ind_name: true_n,
            ctor_idx: 0,
            num_params: 0,
            num_fields: 0,
            level_params: &[],
            ty: true_c,
        })
        .expect("check fixture declaration");

        // False : Prop, False.rec.{u} : ∀ (C : Sort u), False → C
        let false_n = env.intern_name("False");
        let false_rec_n = env.intern_name("False.rec");
        let false_c = env.mk_const(false_n, &[]);
        env.check_decl(Decl::Inductive {
            name: false_n,
            level_params: &[],
            num_params: 0,
            ty: prop,
            ctors: &[],
        })
        .expect("check fixture declaration");
        // ∀ (motive : False → Sort u) (t : False), motive t
        let false_motive_ty = env.mk_arrow(false_c, sort_u).expect("construct arrow type");
        let b0 = env.mk_bvar(0);
        let b1 = env.mk_bvar(1);
        let m_t = env.mk_app(b1, b0);
        let t_to_mt = env.mk_forall(false_c, m_t);
        let false_rec_ty = env.mk_forall(false_motive_ty, t_to_mt);
        env.check_decl(Decl::Recursor {
            name: false_rec_n,
            ind_name: false_n,
            num_params: 0,
            num_indices: 0,
            num_motives: 1,
            num_minors: 0,
            level_params: &[u_name],
            ty: false_rec_ty,
            rules: &[],
        })
        .expect("check fixture declaration");

        // Eq.{u} : ∀ (α : Sort u), α → α → Prop
        let eq_n = env.intern_name("Eq");
        let eq_refl_n = env.intern_name("Eq.refl");
        let eq_rec_n = env.intern_name("Eq.rec");

        let b0 = env.mk_bvar(0);
        let b1 = env.mk_bvar(1);
        let eq_ty_inner = env.mk_forall(b1, prop);
        let eq_ty_mid = env.mk_forall(b0, eq_ty_inner);
        let eq_ty = env.mk_forall(sort_u, eq_ty_mid);
        env.check_decl(Decl::Inductive {
            name: eq_n,
            level_params: &[u_name],
            num_params: 2,
            ty: eq_ty,
            ctors: &[eq_refl_n],
        })
        .expect("check fixture declaration");

        // Eq.refl.{u} : ∀ (α : Sort u) (a : α), Eq.{u} α a a
        let eq_u = env.mk_const(eq_n, &[u_lvl]);
        let eq_a_a = env.mk_apps(eq_u, &[b1, b0, b0]);
        let eq_refl_mid = env.mk_forall(b0, eq_a_a);
        let eq_refl_ty = env.mk_forall(sort_u, eq_refl_mid);
        env.check_decl(Decl::Ctor {
            name: eq_refl_n,
            ind_name: eq_n,
            ctor_idx: 0,
            num_params: 2,
            num_fields: 0,
            level_params: &[u_name],
            ty: eq_refl_ty,
        })
        .expect("check fixture declaration");

        // Eq.rec.{v, u} :
        //   ∀ (α : Sort u) (a : α)
        //     (motive : ∀ (x : α), Eq.{u} α a x → Sort v)
        //     (minor : motive a (Eq.refl.{u} α a))
        //     (b : α) (h : Eq.{u} α a b), motive b h
        // Under (α=BVar 5, a=BVar 4, motive=BVar 3, minor=BVar 2, b=BVar 1, h=BVar 0):
        let eq_refl_u = env.mk_const(eq_refl_n, &[u_lvl]);
        let b0 = env.mk_bvar(0);
        let b1 = env.mk_bvar(1);
        let b2 = env.mk_bvar(2);
        let b3 = env.mk_bvar(3);
        let b4 = env.mk_bvar(4);

        // motive : ∀ (x : α [b1]), Eq α [b2] a [b1] x [b0] → Sort v
        let eq_a_x = env.mk_apps(eq_u, &[b2, b1, b0]);
        let motive_ty_inner = env.mk_forall(eq_a_x, sort_v);
        let motive_ty = env.mk_forall(b1, motive_ty_inner);

        // minor : under (α=b2, a=b1, motive=b0) -> motive a (Eq.refl α a)
        let refl_a = env.mk_apps(eq_refl_u, &[b2, b1]);
        let minor_ty = env.mk_apps(b0, &[b1, refl_a]);

        // h : under (α=b4, a=b3, motive=b2, minor=b1, b=b0) -> Eq α a b
        let h_ty = env.mk_apps(eq_u, &[b4, b3, b0]);
        // body : under (..., h=b0) -> motive [b3] b [b1] h [b0]
        let ret_ty = env.mk_apps(b3, &[b1, b0]);

        let t5 = env.mk_forall(h_ty, ret_ty);
        let t4 = env.mk_forall(b3, t5); // b : α (α=b3)
        let t3 = env.mk_forall(minor_ty, t4);
        let t2 = env.mk_forall(motive_ty, t3);
        let t1 = env.mk_forall(b0, t2); // a : α (α=b0)
        let eq_rec_ty = env.mk_forall(sort_u, t1);

        // Rule RHS for Eq.refl: λ α a motive minor => minor (BVar 0)
        let rhs_l3 = env.mk_lam(minor_ty, b0);
        let rhs_l2 = env.mk_lam(motive_ty, rhs_l3);
        let rhs_l1 = env.mk_lam(b0, rhs_l2);
        let rhs = env.mk_lam(sort_u, rhs_l1);

        env.check_decl(Decl::Recursor {
            name: eq_rec_n,
            ind_name: eq_n,
            num_params: 2,
            num_indices: 1,
            num_motives: 1,
            num_minors: 1,
            level_params: &[v_name, u_name],
            ty: eq_rec_ty,
            rules: &[RecRule { ctor_name: eq_refl_n, nfields: 0, rhs }],
        })
        .expect("check fixture declaration");
    }

    fn nat_succ_rhs(
        env: &mut KernelEnv<'static>,
        rec: NameId,
        u: LevelId,
        domains: [ExprId; 4],
    ) -> ExprId {
        // λ motive z s n => s n (rec.{u} motive z s n)
        let b0 = env.mk_bvar(0);
        let b1 = env.mk_bvar(1);
        let b2 = env.mk_bvar(2);
        let b3 = env.mk_bvar(3);
        let rec_u = env.mk_const(rec, &[u]);
        let ih = env.mk_apps(rec_u, &[b3, b2, b1, b0]);
        let mut rhs = env.mk_apps(b1, &[b0, ih]);
        for &domain in domains.iter().rev() {
            rhs = env.mk_lam(domain, rhs);
        }
        rhs
    }

    /// Populate `Nat`, `Nat.zero`, `Nat.succ`, `Nat.rec`, and `Nat.add`.
    fn add_nat(env: &mut KernelEnv<'static>) {
        let u_name = env.intern_name("u");
        let u_lvl = env.mk_level_param(u_name);
        let sort_u = env.mk_sort(u_lvl);
        let type0 = env.mk_type0();

        let nat_n = env.intern_name("Nat");
        let zero_n = env.intern_name("Nat.zero");
        let succ_n = env.intern_name("Nat.succ");
        let rec_n = env.intern_name("Nat.rec");
        let add_n = env.intern_name("Nat.add");

        let nat_c = env.mk_const(nat_n, &[]);
        let zero_c = env.mk_const(zero_n, &[]);
        let succ_c = env.mk_const(succ_n, &[]);

        env.check_decl(Decl::Inductive {
            name: nat_n,
            level_params: &[],
            num_params: 0,
            ty: type0,
            ctors: &[zero_n, succ_n],
        })
        .expect("check fixture declaration");

        env.check_decl(Decl::Ctor {
            name: zero_n,
            ind_name: nat_n,
            ctor_idx: 0,
            num_params: 0,
            num_fields: 0,
            level_params: &[],
            ty: nat_c,
        })
        .expect("check fixture declaration");

        let succ_ty = env.mk_arrow(nat_c, nat_c).expect("construct arrow type");
        env.check_decl(Decl::Ctor {
            name: succ_n,
            ind_name: nat_n,
            ctor_idx: 1,
            num_params: 0,
            num_fields: 1,
            level_params: &[],
            ty: succ_ty,
        })
        .expect("check fixture declaration");

        // Nat.rec.{u} :
        //   ∀ (motive : Nat → Sort u)
        //     (zero : motive Nat.zero)
        //     (succ : ∀ (n : Nat), motive n → motive (Nat.succ n))
        //     (t : Nat), motive t
        let b0 = env.mk_bvar(0);
        let b1 = env.mk_bvar(1);
        let b2 = env.mk_bvar(2);
        let b3 = env.mk_bvar(3);

        let motive_ty = env.mk_arrow(nat_c, sort_u).expect("construct arrow type");
        let zero_case_ty = env.mk_app(b0, zero_c); // under (motive=b0)

        // Under (motive=b1, zero=b0): ∀ (n : Nat), motive [b2] n [b0] → motive [b3] (succ n [b1])
        let m_n = env.mk_app(b2, b0);
        let succ_n_var = env.mk_app(succ_c, b1);
        let m_succ_n = env.mk_app(b3, succ_n_var);
        let ih_to_step = env.mk_forall(m_n, m_succ_n);
        let succ_case_ty = env.mk_forall(nat_c, ih_to_step);

        // Under (motive=b2, zero=b1, succ=b0): ∀ (t : Nat), motive [b3] t [b0]
        let m_t = env.mk_app(b3, b0);
        let t_to_mt = env.mk_forall(nat_c, m_t);

        let r2 = env.mk_forall(succ_case_ty, t_to_mt);
        let r1 = env.mk_forall(zero_case_ty, r2);
        let nat_rec_ty = env.mk_forall(motive_ty, r1);

        // Rule for Nat.zero: λ motive z s => z (BVar 1)
        let z_rhs_2 = env.mk_lam(succ_case_ty, b1);
        let z_rhs_1 = env.mk_lam(zero_case_ty, z_rhs_2);
        let z_rhs = env.mk_lam(motive_ty, z_rhs_1);

        let s_rhs = nat_succ_rhs(
            env, rec_n, u_lvl, [motive_ty, zero_case_ty, succ_case_ty, nat_c],
        );

        env.check_decl(Decl::Recursor {
            name: rec_n,
            ind_name: nat_n,
            num_params: 0,
            num_indices: 0,
            num_motives: 1,
            num_minors: 2,
            level_params: &[u_name],
            ty: nat_rec_ty,
            rules: &[
                RecRule { ctor_name: zero_n, nfields: 0, rhs: z_rhs },
                RecRule { ctor_name: succ_n, nfields: 1, rhs: s_rhs },
            ],
        })
        .expect("check fixture declaration");

        // Nat.add : Nat → Nat → Nat :=
        //   λ m n => Nat.rec.{1} (λ _ : Nat => Nat) m (λ _ ih => Nat.succ ih) n
        let one_lvl = env.mk_level_nat(1);
        let rec_1 = env.mk_const(rec_n, &[one_lvl]);
        let add_ty_inner = env.mk_arrow(nat_c, nat_c).expect("construct arrow type");
        let add_ty = env.mk_arrow(nat_c, add_ty_inner).expect("construct arrow type");

        let const_nat_motive = env.mk_lam(nat_c, nat_c);
        // step := λ (_ : Nat) (ih : Nat) => Nat.succ ih
        let succ_b0 = env.mk_app(succ_c, b0);
        let step_inner = env.mk_lam(nat_c, succ_b0);
        let step_lam = env.mk_lam(nat_c, step_inner);

        // Under (m=b1, n=b0): Nat.rec.{1} (λ _ => Nat) m step n
        let add_body = env.mk_apps(rec_1, &[const_nat_motive, b1, step_lam, b0]);
        let add_lam_n = env.mk_lam(nat_c, add_body);
        let add_val = env.mk_lam(nat_c, add_lam_n);

        env.check_decl(Decl::Def {
            name: add_n,
            level_params: &[],
            ty: add_ty,
            value: add_val,
            is_theorem: false,
        })
        .expect("check fixture declaration");
    }

    fn mk_nat_church(env: &mut KernelEnv<'static>, n: u32) -> ExprId {
        let zero_n = env.lookup_name("Nat.zero").expect("fixture declares Nat.zero");
        let succ_n = env.lookup_name("Nat.succ").expect("fixture declares Nat.succ");
        let mut cur = env.mk_const(zero_n, &[]);
        let succ_c = env.mk_const(succ_n, &[]);
        for _ in 0..n {
            cur = env.mk_app(succ_c, cur);
        }
        cur
    }

    #[test]
    fn universe_normalization_and_girard_paradox_rejected() {
        let mut env = KernelEnv::new_in(alloc());
        let z = env.level_zero();
        let u_name = env.intern_name("u");
        let v_name = env.intern_name("v");
        let u = env.mk_level_param(u_name);
        let v = env.mk_level_param(v_name);
        let su = env.mk_level_succ(u);
        let sv = env.mk_level_succ(v);

        // IMax(u, Zero) = Zero
        let imax_u_0 = env.mk_level_imax(u, z);
        assert_eq!(env.normalize_level(imax_u_0), z);

        // IMax(u, Succ(v)) = Max(u, Succ(v))
        let imax_u_sv = env.mk_level_imax(u, sv);
        let max_u_sv = env.mk_level_max(u, sv);
        assert!(env.level_eq(imax_u_sv, max_u_sv));

        // Max(Zero, u) = u, Max(u, u) = u
        let max_0_u = env.mk_level_max(z, u);
        assert_eq!(env.normalize_level(max_0_u), u);
        let max_u_u = env.mk_level_max(u, u);
        assert_eq!(env.normalize_level(max_u_u), u);

        // Max(Succ(u), Succ(v)) = Succ(Max(u, v))
        let max_su_sv = env.mk_level_max(su, sv);
        let max_uv = env.mk_level_max(u, v);
        let s_max_uv = env.mk_level_succ(max_uv);
        assert!(env.level_eq(max_su_sv, s_max_uv));

        // Ordering: u <= Succ(u), u <= Max(u, v), !(Succ(u) <= u), !(u <= IMax(u, v))
        let imax_uv = env.mk_level_imax(u, v);
        assert!(env.level_leq(u, su));
        assert!(!env.level_leq(su, u));
        assert!(env.level_leq(u, max_uv));
        assert!(env.level_leq(v, imax_uv));
        assert!(!env.level_leq(u, imax_uv));

        // Sort 0 : Sort 1
        let prop = env.mk_prop();
        let type0 = env.mk_type0();
        let prop_ty = env.infer_type(prop).expect("infer fixture type");
        assert!(env.is_def_eq(prop_ty, type0).expect("check definitional equality"));

        // Reject Girard's paradox: `def bad : Type 0 := Type 0`
        let bad_n = env.intern_name("girard_bad");
        let err = env
            .check_decl(Decl::Def {
                name: bad_n,
                level_params: &[],
                ty: type0,
                value: type0,
                is_theorem: false,
            })
            .unwrap_err();
        assert!(matches!(err, KernelError::TypeMismatch { .. }));
    }

    #[test]
    fn polymorphic_id_prop_modus_ponens_transitivity_and_eta() {
        let mut env = KernelEnv::new_in(alloc());
        let u_name = env.intern_name("u");
        let u = env.mk_level_param(u_name);
        let su = env.mk_level_succ(u);
        let type_u = env.mk_sort(su);
        let prop = env.mk_prop();
        let b0 = env.mk_bvar(0);
        let b1 = env.mk_bvar(1);
        let b2 = env.mk_bvar(2);

        // id.{u} : ∀ (α : Type u), α → α := λ α x => x
        let id_n = env.intern_name("id");
        let a_to_a = env.mk_forall(b0, b1);
        let id_ty = env.mk_forall(type_u, a_to_a);
        let id_inner = env.mk_lam(b0, b0);
        let id_val = env.mk_lam(type_u, id_inner);
        env.check_decl(Decl::Def {
            name: id_n,
            level_params: &[u_name],
            ty: id_ty,
            value: id_val,
            is_theorem: false,
        })
        .expect("check fixture declaration");

        // Check `id.{0} Prop P ≡ P` for a free `P : Prop`.
        let (_, p_var) = env.mk_fresh_fvar(prop);
        let id_0 = env.mk_const(id_n, &[env.level_zero()]);
        let id_prop_p = env.mk_apps(id_0, &[prop, p_var]);
        assert!(env.is_def_eq(id_prop_p, p_var).expect("check definitional equality"));

        // Theorem `modus_ponens : ∀ (P Q : Prop), P → (P → Q) → Q`
        let mp_n = env.intern_name("modus_ponens");
        // Under (P=b3, Q=b2, hp=b1, hpq=b0): body = hpq hp = App(b0, b1)
        let p_to_q = env.mk_forall(b2, b2); // under (P=b2, Q=b1, hp=b0): P=b2, inside binder Q=b2
        let mp_ty_3 = env.mk_forall(p_to_q, b2); // inside binder Q=b2
        let mp_ty_2 = env.mk_forall(b1, mp_ty_3); // hp : P (P=b1)
        let mp_ty_1 = env.mk_forall(prop, mp_ty_2); // Q : Prop
        let mp_ty = env.mk_forall(prop, mp_ty_1); // P : Prop

        let mp_body = env.mk_app(b0, b1);
        let mp_l3 = env.mk_lam(p_to_q, mp_body);
        let mp_l2 = env.mk_lam(b1, mp_l3);
        let mp_l1 = env.mk_lam(prop, mp_l2);
        let mp_val = env.mk_lam(prop, mp_l1);

        env.check_decl(Decl::Def {
            name: mp_n,
            level_params: &[],
            ty: mp_ty,
            value: mp_val,
            is_theorem: true,
        })
        .expect("check fixture declaration");
        let report = env.verify_theorem(mp_n, &DEFAULT_ALLOWED_AXIOMS).expect("verify fixture theorem");
        assert!(report.used_axioms.is_empty());

        // Theorem `imp_trans : ∀ (P Q R : Prop), (P → Q) → (Q → R) → (P → R)`
        let trans_n = env.intern_name("imp_trans");
        // Under (P=b2, Q=b1, R=b0):
        //   P → Q = ForallE(b2, b2)
        // Under (P=b3, Q=b2, R=b1, hpq=b0):
        //   Q → R = ForallE(b2, b2)
        // Under (P=b4, Q=b3, R=b2, hpq=b1, hqr=b0):
        //   P → R = ForallE(b4, b3)
        // Under (P=b5, Q=b4, R=b3, hpq=b2, hqr=b1, hp=b0):
        //   body = hqr (hpq hp) = App(b1, App(b2, b0))
        let pq_ty = env.mk_forall(b2, b2);
        let qr_ty = env.mk_forall(b2, b2);
        let b3 = env.mk_bvar(3);
        let b4 = env.mk_bvar(4);
        let pr_ty = env.mk_forall(b4, b3);

        let t_ty_4 = env.mk_forall(qr_ty, pr_ty);
        let t_ty_3 = env.mk_forall(pq_ty, t_ty_4);
        let t_ty_2 = env.mk_forall(prop, t_ty_3);
        let t_ty_1 = env.mk_forall(prop, t_ty_2);
        let trans_ty = env.mk_forall(prop, t_ty_1);

        let hpq_hp = env.mk_app(b2, b0);
        let hqr_hpq_hp = env.mk_app(b1, hpq_hp);
        let t_l5 = env.mk_lam(b4, hqr_hpq_hp);
        let t_l4 = env.mk_lam(qr_ty, t_l5);
        let t_l3 = env.mk_lam(pq_ty, t_l4);
        let t_l2 = env.mk_lam(prop, t_l3);
        let t_l1 = env.mk_lam(prop, t_l2);
        let trans_val = env.mk_lam(prop, t_l1);

        env.check_decl(Decl::Def {
            name: trans_n,
            level_params: &[],
            ty: trans_ty,
            value: trans_val,
            is_theorem: true,
        })
        .expect("check fixture declaration");
        let report_t = env.verify_theorem(trans_n, &DEFAULT_ALLOWED_AXIOMS).expect("verify fixture theorem");
        assert!(report_t.used_axioms.is_empty());

        // Eta-equivalence: `(λ x : P => f x) ≡ f` for opaque `f : P → P`.
        let p_to_p = env.mk_arrow(p_var, p_var).expect("construct arrow type");
        let (_, f_var) = env.mk_fresh_fvar(p_to_p);
        let f_b0 = env.mk_app(f_var, b0);
        let eta_lam = env.mk_lam(p_var, f_b0);
        assert!(env.is_def_eq(eta_lam, f_var).expect("check definitional equality"));
        assert!(env.is_def_eq(f_var, eta_lam).expect("check definitional equality"));
    }

    #[test]
    fn proof_irrelevance_positive_and_negative() {
        let mut env = KernelEnv::new_in(alloc());
        let prop = env.mk_prop();
        let type0 = env.mk_type0();

        // Two distinct proofs `p, q : P` where `P : Prop` must be definitionally equal.
        let (_, big_p) = env.mk_fresh_fvar(prop);
        let (_, big_q) = env.mk_fresh_fvar(prop);
        let (_, proof1) = env.mk_fresh_fvar(big_p);
        let (_, proof2) = env.mk_fresh_fvar(big_p);
        assert!(env.is_def_eq(proof1, proof2).expect("check definitional equality"));

        // Two distinct propositions `P, Q : Prop` are NOT equal (they live in `Type 0`, not `Prop`).
        assert!(!env.is_def_eq(big_p, big_q).expect("check definitional equality"));

        // Two distinct values `a, b : A` where `A : Type 0` are NOT equal.
        let (_, big_a) = env.mk_fresh_fvar(type0);
        let (_, a1) = env.mk_fresh_fvar(big_a);
        let (_, a2) = env.mk_fresh_fvar(big_a);
        assert!(!env.is_def_eq(a1, a2).expect("check definitional equality"));
    }

    #[test]
    fn recursor_checks_metadata_motive_and_each_iota_equation_before_registration() {
        let mut env = KernelEnv::new_in(alloc());
        add_nat(&mut env);
        let nat = env.lookup_name("Nat").expect("fixture declares Nat");
        let rec = env.lookup_name("Nat.rec").expect("fixture declares Nat.rec");
        let Some(&StoredDecl::Recursor { ty, rules, level_params, .. }) = env.decls.get(&rec)
        else {
            panic!("missing Nat.rec")
        };
        let u = env.name_slice(level_params)[0];
        let zero = env.rule_slice(rules)[0];
        let nat_succ = env.rule_slice(rules)[1];
        let name = env.intern_name("invalidRec");
        let prop = env.mk_prop();
        let loose = env.mk_fvar(101, prop);
        // Rebuild the same well-formed Π telescope with a forged minor or result.
        let mut cursor = ty;
        let mut domains = [prop; 4];
        for domain in &mut domains {
            let Expr::ForallE { binder_ty, body } = env.expr(cursor) else {
                panic!("unexpected Nat.rec telescope")
            };
            *domain = binder_ty;
            cursor = body;
        }
        let level = env.mk_level_param(u);
        let succ = RecRule { rhs: nat_succ_rhs(&mut env, name, level, domains), ..nat_succ };
        let mut wrong_result = prop;
        let mut wrong_minor = cursor;
        for (i, &domain) in domains.iter().enumerate().rev() {
            wrong_result = env.mk_forall(domain, wrong_result);
            wrong_minor = env.mk_forall(if i == 1 { prop } else { domain }, wrong_minor);
        }
        let mut check = |ty, num_params, num_indices, num_motives, num_minors, rules: &[RecRule]| {
            let result = env.check_decl(Decl::Recursor {
                name, ind_name: nat, num_params, num_indices, num_motives, num_minors,
                level_params: &[u], ty, rules,
            });
            assert!(!env.contains_decl(name));
            result.unwrap_err()
        };
        let valid = [zero, succ];
        for (params, indices, motives, minors) in [
            (1, 0, 1, 2), (0, 1, 1, 2), (0, 0, 0, 2), (0, 0, 1, 1),
        ] {
            check(ty, params, indices, motives, minors, &valid);
        }
        check(prop, 0, 0, 1, 2, &valid);
        check(wrong_result, 0, 0, 1, 2, &valid);
        check(wrong_minor, 0, 0, 1, 2, &valid);
        check(ty, 0, 0, 1, 2, &[zero]);
        check(ty, 0, 0, 1, 2, &[succ, zero]);
        check(ty, 0, 0, 1, 2, &[zero, nat_succ]);
        check(ty, 0, 0, 1, 2, &[RecRule { nfields: 1, ..zero }, succ]);
        check(ty, 0, 0, 1, 2, &[RecRule { rhs: succ.rhs, ..zero }, succ]);
        assert_eq!(
            check(ty, 0, 0, 1, 2, &[RecRule { rhs: loose, ..zero }, succ]),
            KernelError::LooseBVar(101),
        );
        let levels = [u];
        let declaration = || Decl::Recursor {
            name, ind_name: nat, num_params: 0, num_indices: 0, num_motives: 1,
            num_minors: 2, level_params: &levels, ty, rules: &valid,
        };
        let stored = *env.decls.get(&succ.ctor_name).expect("constructor is registered");
        let mut corrupted = stored;
        let StoredDecl::Ctor { ctor_idx, .. } = &mut corrupted else {
            panic!("missing Nat.succ")
        };
        *ctor_idx = 0;
        env.decls.insert(succ.ctor_name, corrupted);
        assert_eq!(env.check_decl(declaration()), Err(KernelError::InvalidInductive(nat)));
        env.decls.insert(succ.ctor_name, stored);
        env.check_decl(declaration()).expect("check fixture declaration");
    }

    #[test]
    fn duplicate_constructor_names_are_rejected_before_registration() {
        let mut env = KernelEnv::new_in(alloc());
        let name = env.intern_name("Repeated");
        let ctor = env.intern_name("Repeated.mk");
        let ty = env.mk_type0();
        assert_eq!(
            env.check_decl(Decl::Inductive {
                name, level_params: &[], num_params: 0, ty, ctors: &[ctor, ctor],
            }),
            Err(KernelError::InvalidInductive(name)),
        );
        assert!(!env.contains_decl(name));
    }

    #[test]
    fn two_constructors_in_sort_u_cannot_be_distinguished_in_type() {
        let mut env = KernelEnv::new_in(alloc());
        let u = env.intern_name("u");
        let level = env.mk_level_param(u);
        let sort = env.mk_sort(level);
        let ind = env.intern_name("Two");
        let left = env.intern_name("Two.left");
        let right = env.intern_name("Two.right");
        let name = env.intern_name("Two.rec");
        let two = env.mk_const(ind, &[level]);
        env.check_decl(Decl::Inductive {
            name: ind, level_params: &[u], num_params: 0, ty: sort, ctors: &[left, right],
        }).expect("check fixture declaration");
        for (ctor_idx, ctor) in [(0, left), (1, right)] {
            env.check_decl(Decl::Ctor {
                name: ctor, ind_name: ind, ctor_idx, num_params: 0, num_fields: 0,
                level_params: &[u], ty: two,
            }).expect("check fixture declaration");
        }
        // ∀ (P : Two → Sort v), P left → P right → ∀ t, P t
        let b0 = env.mk_bvar(0);
        let b1 = env.mk_bvar(1);
        let b3 = env.mk_bvar(3);
        let l = env.mk_const(left, &[level]);
        let r = env.mk_const(right, &[level]);
        let left_ty = env.mk_app(b0, l);
        let right_ty = env.mk_app(b1, r);
        let result = env.mk_app(b3, b0);
        let major = env.mk_forall(two, result);
        let right_minor = env.mk_forall(right_ty, major);
        let minors = env.mk_forall(left_ty, right_minor);
        let prop = env.mk_prop();
        for target in [env.mk_type0(), prop] {
            let motive = env.mk_forall(two, target);
            let ty = env.mk_forall(motive, minors);
            let mut rule = |ctor_name, body| {
                let rhs = env.mk_lam(right_ty, body);
                let rhs = env.mk_lam(left_ty, rhs);
                RecRule { ctor_name, nfields: 0, rhs: env.mk_lam(motive, rhs) }
            };
            let rules = [rule(left, b1), rule(right, b0)];
            let result = env.check_decl(Decl::Recursor {
                name, ind_name: ind, num_params: 0, num_indices: 0, num_motives: 1,
                num_minors: 2, level_params: &[u], ty, rules: &rules,
            });
            if target == prop {
                result.expect("Prop inductive must be valid");
            } else {
                assert_eq!(result, Err(KernelError::InvalidInductive(ind)));
            }
        }
    }

    #[test]
    fn two_prop_constructors_cannot_be_distinguished_in_type() {
        let mut env = KernelEnv::new_in(alloc());
        let ind = env.intern_name("TwoProofs");
        let left = env.intern_name("TwoProofs.left");
        let right = env.intern_name("TwoProofs.right");
        let name = env.intern_name("TwoProofs.rec");
        let prop = env.mk_prop();
        let type0 = env.mk_type0();
        let two = env.mk_const(ind, &[]);
        env.check_decl(Decl::Inductive {
            name: ind, level_params: &[], num_params: 0, ty: prop, ctors: &[left, right],
        }).expect("check fixture declaration");
        for (ctor_idx, ctor) in [(0, left), (1, right)] {
            env.check_decl(Decl::Ctor {
                name: ctor, ind_name: ind, ctor_idx, num_params: 0, num_fields: 0,
                level_params: &[], ty: two,
            }).expect("check fixture declaration");
        }
        // ∀ P, P → P → TwoProofs → P
        let b0 = env.mk_bvar(0);
        let b1 = env.mk_bvar(1);
        let b3 = env.mk_bvar(3);
        let major = env.mk_forall(two, b3);
        let right_minor = env.mk_forall(b1, major);
        let minors = env.mk_forall(b0, right_minor);
        for sort in [type0, prop] {
            let ty = env.mk_forall(sort, minors);
            let mut rule = |ctor_name, result| {
                let r = env.mk_lam(b1, result);
                let l = env.mk_lam(b0, r);
                RecRule { ctor_name, nfields: 0, rhs: env.mk_lam(sort, l) }
            };
            let rules = [rule(left, b1), rule(right, b0)];
            let result = env.check_decl(Decl::Recursor {
                name, ind_name: ind, num_params: 0, num_indices: 0, num_motives: 1,
                num_minors: 2, level_params: &[], ty, rules: &rules,
            });
            if sort == prop {
                result.expect("Prop inductive must be valid");
            } else {
                assert_eq!(result, Err(KernelError::InvalidInductive(ind)));
            }
        }
    }

    #[test]
    fn singleton_prop_can_eliminate_when_data_is_an_index() {
        let mut env = KernelEnv::new_in(alloc());
        let ind = env.intern_name("Indexed");
        let ctor = env.intern_name("Indexed.mk");
        let name = env.intern_name("Indexed.rec");
        let prop = env.mk_prop();
        let type0 = env.mk_type0();
        let family = env.mk_forall(type0, prop);
        env.check_decl(Decl::Inductive {
            name: ind, level_params: &[], num_params: 0, ty: family, ctors: &[ctor],
        }).expect("check fixture declaration");
        let b0 = env.mk_bvar(0);
        let b1 = env.mk_bvar(1);
        let b3 = env.mk_bvar(3);
        let indexed = env.mk_const(ind, &[]);
        let indexed_x = env.mk_app(indexed, b0);
        let ctor_ty = env.mk_forall(type0, indexed_x);
        env.check_decl(Decl::Ctor {
            name: ctor, ind_name: ind, ctor_idx: 0, num_params: 0, num_fields: 1,
            level_params: &[], ty: ctor_ty,
        }).expect("check fixture declaration");
        // ∀ (M : Type → Type), (∀ x, M x) → ∀ x, Indexed x → M x
        let motive = env.mk_forall(type0, type0);
        let mx = env.mk_app(b1, b0);
        let minor = env.mk_forall(type0, mx);
        let result = env.mk_app(b3, b1);
        let major = env.mk_forall(indexed_x, result);
        let index = env.mk_forall(type0, major);
        let rest = env.mk_forall(minor, index);
        let ty = env.mk_forall(motive, rest);
        let field = env.mk_lam(type0, mx);
        let body = env.mk_lam(minor, field);
        let rhs = env.mk_lam(motive, body);
        env.check_decl(Decl::Recursor {
            name, ind_name: ind, num_params: 0, num_indices: 1, num_motives: 1,
            num_minors: 1, level_params: &[], ty,
            rules: &[RecRule { ctor_name: ctor, nfields: 1, rhs }],
        }).expect("check fixture declaration");
    }

    #[test]
    fn prop_recursor_cannot_recover_a_hidden_type() {
        let mut env = KernelEnv::new_in(alloc());
        let ind = env.intern_name("Hidden");
        let ctor = env.intern_name("Hidden.mk");
        let name = env.intern_name("Hidden.rec");
        let prop = env.mk_prop();
        let type0 = env.mk_type0();
        let hidden = env.mk_const(ind, &[]);
        env.check_decl(Decl::Inductive {
            name: ind, level_params: &[], num_params: 0, ty: prop, ctors: &[ctor],
        }).expect("check fixture declaration");
        let ctor_ty = env.mk_arrow(type0, hidden).expect("construct arrow type");
        env.check_decl(Decl::Ctor {
            name: ctor, ind_name: ind, ctor_idx: 0, num_params: 0, num_fields: 1,
            level_params: &[], ty: ctor_ty,
        }).expect("check fixture declaration");
        // ∀ (P : Sort u), (Type → P) → Hidden → P
        let b0 = env.mk_bvar(0);
        let b1 = env.mk_bvar(1);
        let b2 = env.mk_bvar(2);
        let minor = env.mk_forall(type0, b1);
        let major = env.mk_forall(hidden, b2);
        let tail = env.mk_forall(minor, major);
        let app = env.mk_app(b1, b0);
        let field = env.mk_lam(type0, app);
        let body = env.mk_lam(minor, field);
        for sort in [type0, prop] {
            let ty = env.mk_forall(sort, tail);
            let rhs = env.mk_lam(sort, body);
            let result = env.check_decl(Decl::Recursor {
                name, ind_name: ind, num_params: 0, num_indices: 0, num_motives: 1,
                num_minors: 1, level_params: &[], ty,
                rules: &[RecRule { ctor_name: ctor, nfields: 1, rhs }],
            });
            if sort == prop {
                result.expect("Prop inductive must be valid");
            } else {
                assert_eq!(result, Err(KernelError::InvalidInductive(ind)));
            }
        }
    }

    #[test]
    fn nat_literals_accept_an_equivalent_universe() {
        let mut env = KernelEnv::new_in(alloc());
        // Sort (max 0 1) is Type 0 even though the two sort IDs differ.
        env.load_export("1 #NS 0 Nat
2 #NS 1 zero
3 #NS 1 succ
1 #US 0
2 #UM 0 1
0 #ES 2
1 #EC 1
2 #EP #BD 0 1 1
#IND 1 0 0 2 2 3
#CTOR 2 1 0 0 0 1
#CTOR 3 1 1 0 1 2").expect("load kernel export");
        let lit = env.mk_lit_nat(1);
        let nat = env.mk_const(env.lookup_name("Nat").expect("fixture declares Nat"), &[]);
        assert_eq!(env.infer_type(lit), Ok(nat));
    }

    #[test]
    fn nat_iota_reduction_add_two_two_equals_four() {
        let mut env = KernelEnv::new_in(alloc());
        add_core_logic(&mut env);
        add_nat(&mut env);

        let one_lvl = env.mk_level_nat(1);
        let nat_c = env.mk_const(env.lookup_name("Nat").expect("fixture declares Nat"), &[]);
        let add_c = env.mk_const(env.lookup_name("Nat.add").expect("fixture declares Nat.add"), &[]);
        let eq_c = env.mk_const(env.lookup_name("Eq").expect("fixture declares Eq"), &[one_lvl]);
        let eq_refl_c = env.mk_const(env.lookup_name("Eq.refl").expect("fixture declares Eq.refl"), &[one_lvl]);

        // Prove `Nat.add 2 2 = 4` using unary constructors.
        let two = mk_nat_church(&mut env, 2);
        let four = mk_nat_church(&mut env, 4);
        let add_2_2 = env.mk_apps(add_c, &[two, two]);
        assert!(env.is_def_eq(add_2_2, four).expect("check definitional equality"));

        let thm_n = env.intern_name("add_two_two");
        let thm_ty = env.mk_apps(eq_c, &[nat_c, add_2_2, four]);
        let thm_pf = env.mk_apps(eq_refl_c, &[nat_c, four]);
        env.check_decl(Decl::Def {
            name: thm_n,
            level_params: &[],
            ty: thm_ty,
            value: thm_pf,
            is_theorem: true,
        })
        .expect("check fixture declaration");
        let verified = env.verify_theorem(thm_n, &DEFAULT_ALLOWED_AXIOMS).expect("verify fixture theorem");
        assert!(verified.used_axioms.is_empty());

        // Also verify with Lean 4 `Literal::Nat` numerals: `Nat.add 2 2 = 4`.
        let lit2 = env.mk_lit_nat(2);
        let lit4 = env.mk_lit_nat(4);
        let lit_add_2_2 = env.mk_apps(add_c, &[lit2, lit2]);
        let lit_thm_n = env.intern_name("add_two_two_lit");
        let lit_thm_ty = env.mk_apps(eq_c, &[nat_c, lit_add_2_2, lit4]);
        let lit_thm_pf = env.mk_apps(eq_refl_c, &[nat_c, lit4]);
        env.check_decl(Decl::Def {
            name: lit_thm_n,
            level_params: &[],
            ty: lit_thm_ty,
            value: lit_thm_pf,
            is_theorem: true,
        })
        .expect("check fixture declaration");
        let verified_lit = env.verify_theorem(lit_thm_n, &DEFAULT_ALLOWED_AXIOMS).expect("verify fixture theorem");
        assert!(verified_lit.used_axioms.is_empty());
    }

    #[test]
    fn blaze_domain_theorems_dir_capability_and_typeset_commutativity() {
        let mut env = KernelEnv::new_in(alloc());
        add_core_logic(&mut env);
        add_nat(&mut env);

        let u_name = env.intern_name("u");
        let u_lvl = env.mk_level_param(u_name);
        let sort_u = env.mk_sort(u_lvl);
        let prop = env.mk_prop();
        let type0 = env.mk_type0();
        let one_lvl = env.mk_level_nat(1);
        let b0 = env.mk_bvar(0);
        let b1 = env.mk_bvar(1);
        let b2 = env.mk_bvar(2);
        let b3 = env.mk_bvar(3);

        let true_c = env.mk_const(env.lookup_name("True").expect("fixture declares True"), &[]);
        let true_intro_c = env.mk_const(env.lookup_name("True.intro").expect("fixture declares True.intro"), &[]);
        let false_c = env.mk_const(env.lookup_name("False").expect("fixture declares False"), &[]);
        let false_rec_0 = env.mk_const(env.lookup_name("False.rec").expect("fixture declares False.rec"), &[env.level_zero()]);

        // -----------------------------------------------------------------
        // 1. Blaze `Dir` capability narrowing monotonicity (`Flat ⊆ Subtree`)
        // -----------------------------------------------------------------
        let dir_n = env.intern_name("Dir");
        let flat_n = env.intern_name("Dir.Flat");
        let subtree_n = env.intern_name("Dir.Subtree");
        let dir_rec_n = env.intern_name("Dir.rec");
        let dir_c = env.mk_const(dir_n, &[]);
        let flat_c = env.mk_const(flat_n, &[]);
        let subtree_c = env.mk_const(subtree_n, &[]);

        env.check_decl(Decl::Inductive {
            name: dir_n,
            level_params: &[],
            num_params: 0,
            ty: type0,
            ctors: &[flat_n, subtree_n],
        })
        .expect("check fixture declaration");
        env.check_decl(Decl::Ctor {
            name: flat_n,
            ind_name: dir_n,
            ctor_idx: 0,
            num_params: 0,
            num_fields: 0,
            level_params: &[],
            ty: dir_c,
        })
        .expect("check fixture declaration");
        env.check_decl(Decl::Ctor {
            name: subtree_n,
            ind_name: dir_n,
            ctor_idx: 1,
            num_params: 0,
            num_fields: 0,
            level_params: &[],
            ty: dir_c,
        })
        .expect("check fixture declaration");

        // Dir.rec.{u} : ∀ (m : Dir → Sort u), m Flat → m Subtree → ∀ (d : Dir), m d
        let dir_motive_ty = env.mk_arrow(dir_c, sort_u).expect("construct arrow type");
        let m_flat = env.mk_app(b0, flat_c);
        let m_sub = env.mk_app(b1, subtree_c);
        let m_d = env.mk_app(b3, b0);
        let d_to_md = env.mk_forall(dir_c, m_d);
        let dr2 = env.mk_forall(m_sub, d_to_md);
        let dr1 = env.mk_forall(m_flat, dr2);
        let dir_rec_ty = env.mk_forall(dir_motive_ty, dr1);

        let flat_rhs_2 = env.mk_lam(m_sub, b1);
        let flat_rhs_1 = env.mk_lam(m_flat, flat_rhs_2);
        let flat_rhs = env.mk_lam(dir_motive_ty, flat_rhs_1);

        let sub_rhs_2 = env.mk_lam(m_sub, b0);
        let sub_rhs_1 = env.mk_lam(m_flat, sub_rhs_2);
        let sub_rhs = env.mk_lam(dir_motive_ty, sub_rhs_1);

        env.check_decl(Decl::Recursor {
            name: dir_rec_n,
            ind_name: dir_n,
            num_params: 0,
            num_indices: 0,
            num_motives: 1,
            num_minors: 2,
            level_params: &[u_name],
            ty: dir_rec_ty,
            rules: &[
                RecRule { ctor_name: flat_n, nfields: 0, rhs: flat_rhs },
                RecRule { ctor_name: subtree_n, nfields: 0, rhs: sub_rhs },
            ],
        })
        .expect("check fixture declaration");

        // Dir.sub : Dir → Dir → Prop
        //   Flat    ⊆ _       := True
        //   Subtree ⊆ Flat    := False
        //   Subtree ⊆ Subtree := True
        let dir_sub_n = env.intern_name("Dir.sub");
        let dir_rec_1 = env.mk_const(dir_rec_n, &[one_lvl]);
        let dir_to_prop = env.mk_arrow(dir_c, prop).expect("construct arrow type");
        let dir_sub_ty = env.mk_arrow(dir_c, dir_to_prop).expect("construct arrow type");

        let const_prop_motive = env.mk_lam(dir_c, prop);
        let sub_when_subtree = env.mk_apps(dir_rec_1, &[const_prop_motive, false_c, true_c, b0]);
        let dir_sub_body =
            env.mk_apps(dir_rec_1, &[const_prop_motive, true_c, sub_when_subtree, b1]);
        let dir_sub_l1 = env.mk_lam(dir_c, dir_sub_body);
        let dir_sub_val = env.mk_lam(dir_c, dir_sub_l1);

        env.check_decl(Decl::Def {
            name: dir_sub_n,
            level_params: &[],
            ty: dir_sub_ty,
            value: dir_sub_val,
            is_theorem: false,
        })
        .expect("check fixture declaration");

        let dir_sub_c = env.mk_const(dir_sub_n, &[]);

        // Theorem 1a: `Dir.flat_sub_subtree : Dir.sub Dir.Flat Dir.Subtree`
        let flat_sub_n = env.intern_name("Dir.flat_sub_subtree");
        let flat_sub_ty = env.mk_apps(dir_sub_c, &[flat_c, subtree_c]);
        env.check_decl(Decl::Def {
            name: flat_sub_n,
            level_params: &[],
            ty: flat_sub_ty,
            value: true_intro_c,
            is_theorem: true,
        })
        .expect("check fixture declaration");
        assert!(env.verify_theorem(flat_sub_n, &DEFAULT_ALLOWED_AXIOMS).expect("verify fixture theorem").used_axioms.is_empty());

        // Theorem 1b: `Dir.sub_refl : ∀ (d : Dir), Dir.sub d d`
        let dir_rec_0 = env.mk_const(dir_rec_n, &[env.level_zero()]);
        let dir_refl_n = env.intern_name("Dir.sub_refl");
        let sub_d_d = env.mk_apps(dir_sub_c, &[b0, b0]);
        let dir_refl_ty = env.mk_forall(dir_c, sub_d_d);
        let refl_motive = env.mk_lam(dir_c, sub_d_d);
        let dir_refl_body = env.mk_apps(dir_rec_0, &[refl_motive, true_intro_c, true_intro_c, b0]);
        let dir_refl_val = env.mk_lam(dir_c, dir_refl_body);
        env.check_decl(Decl::Def {
            name: dir_refl_n,
            level_params: &[],
            ty: dir_refl_ty,
            value: dir_refl_val,
            is_theorem: true,
        })
        .expect("check fixture declaration");
        assert!(env.verify_theorem(dir_refl_n, &DEFAULT_ALLOWED_AXIOMS).expect("verify fixture theorem").used_axioms.is_empty());

        // Theorem 1c: `Dir.sub_trans : ∀ (a b c : Dir), Dir.sub a b → Dir.sub b c → Dir.sub a c`
        let dir_trans_n = env.intern_name("Dir.sub_trans");
        // Under (a=b2, b=b1, c=b0):
        let b4 = env.mk_bvar(4);
        let sub_a_b = env.mk_apps(dir_sub_c, &[b2, b1]);
        let sub_b_c_shifted = env.mk_apps(dir_sub_c, &[b2, b1]); // under (a=b3, b=b2, c=b1, hab=b0)
        let sub_a_c_shifted = env.mk_apps(dir_sub_c, &[b4, b2]); // under (a=b4, b=b3, c=b2, hab=b1, hbc=b0)
        let trans_inner = env.mk_forall(sub_b_c_shifted, sub_a_c_shifted);
        let trans_hab = env.mk_forall(sub_a_b, trans_inner);
        let trans_c = env.mk_forall(dir_c, trans_hab);
        let trans_b = env.mk_forall(dir_c, trans_c);
        let trans_ty = env.mk_forall(dir_c, trans_b);

        // Proof by case split on `a`, then `b`, then `c`:
        // - `a = Flat`: `Dir.sub Flat c` reduces to `True`, proved by `λ b c hab hbc => True.intro`.
        let sub_flat_b = env.mk_apps(dir_sub_c, &[flat_c, b1]);
        let sub_b_c_2 = env.mk_apps(dir_sub_c, &[b2, b1]);
        let case_flat_l3 = env.mk_lam(sub_b_c_2, true_intro_c);
        let case_flat_l2 = env.mk_lam(sub_flat_b, case_flat_l3);
        let case_flat_l1 = env.mk_lam(dir_c, case_flat_l2);
        let case_flat = env.mk_lam(dir_c, case_flat_l1);

        // - `a = Subtree`: case split on `b`:
        //   - `b = Flat`: `hab : Dir.sub Subtree Flat` reduces to `False`, eliminate via `False.rec`!
        let sub_sub_flat = env.mk_apps(dir_sub_c, &[subtree_c, flat_c]);
        let sub_flat_c_1 = env.mk_apps(dir_sub_c, &[flat_c, b1]);
        let sub_sub_c_3 = env.mk_apps(dir_sub_c, &[subtree_c, b3]);
        let false_elim_motive = env.mk_lam(false_c, sub_sub_c_3);
        let elim_hab = env.mk_apps(false_rec_0, &[false_elim_motive, b1]);
        let case_sub_flat_l2 = env.mk_lam(sub_flat_c_1, elim_hab);
        let case_sub_flat_l1 = env.mk_lam(sub_sub_flat, case_sub_flat_l2);
        let case_sub_flat = env.mk_lam(dir_c, case_sub_flat_l1);

        //   - `b = Subtree`: `hbc : Dir.sub Subtree c`, which IS the goal `Dir.sub Subtree c`!
        let sub_sub_sub = env.mk_apps(dir_sub_c, &[subtree_c, subtree_c]);
        let sub_sub_c_1 = env.mk_apps(dir_sub_c, &[subtree_c, b1]);
        let case_sub_sub_l2 = env.mk_lam(sub_sub_c_1, b0);
        let case_sub_sub_l1 = env.mk_lam(sub_sub_sub, case_sub_sub_l2);
        let case_sub_sub = env.mk_lam(dir_c, case_sub_sub_l1);

        // Motive for `b` when `a = Subtree`:
        //   λ b : Dir => ∀ c : Dir, Dir.sub Subtree b → Dir.sub b c → Dir.sub Subtree c
        let m_b_sub_a_b = env.mk_apps(dir_sub_c, &[subtree_c, b1]);
        let m_b_sub_b_c = env.mk_apps(dir_sub_c, &[b2, b1]);
        let m_b_goal = env.mk_apps(dir_sub_c, &[subtree_c, b2]);
        let m_b_t2 = env.mk_forall(m_b_sub_b_c, m_b_goal);
        let m_b_t1 = env.mk_forall(m_b_sub_a_b, m_b_t2);
        let m_b_t0 = env.mk_forall(dir_c, m_b_t1);
        let m_b_motive = env.mk_lam(dir_c, m_b_t0);
        let case_subtree = env.mk_apps(dir_rec_0, &[m_b_motive, case_sub_flat, case_sub_sub]);

        let m_a_motive = env.mk_lam(dir_c, trans_b);
        let trans_val = env.mk_apps(dir_rec_0, &[m_a_motive, case_flat, case_subtree]);

        env.check_decl(Decl::Def {
            name: dir_trans_n,
            level_params: &[],
            ty: trans_ty,
            value: trans_val,
            is_theorem: true,
        })
        .expect("check fixture declaration");
        assert!(env.verify_theorem(dir_trans_n, &DEFAULT_ALLOWED_AXIOMS).expect("verify fixture theorem").used_axioms.is_empty());

        // -----------------------------------------------------------------
        // 2. Blaze `TypeSet` union commutativity (pointwise, 0 axioms)
        // -----------------------------------------------------------------
        let bool_n = env.intern_name("Bool");
        let bfalse_n = env.intern_name("Bool.false");
        let btrue_n = env.intern_name("Bool.true");
        let bool_rec_n = env.intern_name("Bool.rec");
        let bool_c = env.mk_const(bool_n, &[]);
        let bfalse_c = env.mk_const(bfalse_n, &[]);
        let btrue_c = env.mk_const(btrue_n, &[]);

        env.check_decl(Decl::Inductive {
            name: bool_n,
            level_params: &[],
            num_params: 0,
            ty: type0,
            ctors: &[bfalse_n, btrue_n],
        })
        .expect("check fixture declaration");
        env.check_decl(Decl::Ctor {
            name: bfalse_n,
            ind_name: bool_n,
            ctor_idx: 0,
            num_params: 0,
            num_fields: 0,
            level_params: &[],
            ty: bool_c,
        })
        .expect("check fixture declaration");
        env.check_decl(Decl::Ctor {
            name: btrue_n,
            ind_name: bool_n,
            ctor_idx: 1,
            num_params: 0,
            num_fields: 0,
            level_params: &[],
            ty: bool_c,
        })
        .expect("check fixture declaration");

        let bool_motive_ty = env.mk_arrow(bool_c, sort_u).expect("construct arrow type");
        let m_bf = env.mk_app(b0, bfalse_c);
        let m_bt = env.mk_app(b1, btrue_c);
        let m_bv = env.mk_app(b3, b0);
        let bv_to_mbv = env.mk_forall(bool_c, m_bv);
        let br2 = env.mk_forall(m_bt, bv_to_mbv);
        let br1 = env.mk_forall(m_bf, br2);
        let bool_rec_ty = env.mk_forall(bool_motive_ty, br1);

        let bf_rhs_2 = env.mk_lam(m_bt, b1);
        let bf_rhs_1 = env.mk_lam(m_bf, bf_rhs_2);
        let bf_rhs = env.mk_lam(bool_motive_ty, bf_rhs_1);

        let bt_rhs_2 = env.mk_lam(m_bt, b0);
        let bt_rhs_1 = env.mk_lam(m_bf, bt_rhs_2);
        let bt_rhs = env.mk_lam(bool_motive_ty, bt_rhs_1);

        env.check_decl(Decl::Recursor {
            name: bool_rec_n,
            ind_name: bool_n,
            num_params: 0,
            num_indices: 0,
            num_motives: 1,
            num_minors: 2,
            level_params: &[u_name],
            ty: bool_rec_ty,
            rules: &[
                RecRule { ctor_name: bfalse_n, nfields: 0, rhs: bf_rhs },
                RecRule { ctor_name: btrue_n, nfields: 0, rhs: bt_rhs },
            ],
        })
        .expect("check fixture declaration");

        // Bool.or : Bool → Bool → Bool := λ a b => Bool.rec.{1} (λ _ => Bool) b Bool.true a
        let bor_n = env.intern_name("Bool.or");
        let bool_rec_1 = env.mk_const(bool_rec_n, &[one_lvl]);
        let bool_rec_0 = env.mk_const(bool_rec_n, &[env.level_zero()]);
        let bool_to_bool = env.mk_arrow(bool_c, bool_c).expect("construct arrow type");
        let bor_ty = env.mk_arrow(bool_c, bool_to_bool).expect("construct arrow type");
        let const_bool_m = env.mk_lam(bool_c, bool_c);
        let bor_body = env.mk_apps(bool_rec_1, &[const_bool_m, b0, btrue_c, b1]);
        let bor_l1 = env.mk_lam(bool_c, bor_body);
        let bor_val = env.mk_lam(bool_c, bor_l1);
        env.check_decl(Decl::Def {
            name: bor_n,
            level_params: &[],
            ty: bor_ty,
            value: bor_val,
            is_theorem: false,
        })
        .expect("check fixture declaration");

        // Bool.or_comm : ∀ (a b : Bool), Eq Bool (Bool.or a b) (Bool.or b a)
        let bor_c = env.mk_const(bor_n, &[]);
        let eq_1 = env.mk_const(env.lookup_name("Eq").expect("fixture declares Eq"), &[one_lvl]);
        let eq_refl_1 = env.mk_const(env.lookup_name("Eq.refl").expect("fixture declares Eq.refl"), &[one_lvl]);

        let bor_comm_n = env.intern_name("Bool.or_comm");
        let or_ab = env.mk_apps(bor_c, &[b1, b0]);
        let or_ba = env.mk_apps(bor_c, &[b0, b1]);
        let eq_or_ab_ba = env.mk_apps(eq_1, &[bool_c, or_ab, or_ba]);
        let bor_comm_b = env.mk_forall(bool_c, eq_or_ab_ba);
        let bor_comm_ty = env.mk_forall(bool_c, bor_comm_b);

        // Case a = false: Bool.rec (λ b => Eq Bool (or false b) (or b false)) (refl false) (refl true)
        let or_fb = env.mk_apps(bor_c, &[bfalse_c, b0]);
        let or_bf = env.mk_apps(bor_c, &[b0, bfalse_c]);
        let eq_fb_bf = env.mk_apps(eq_1, &[bool_c, or_fb, or_bf]);
        let m_f = env.mk_lam(bool_c, eq_fb_bf);
        let refl_f = env.mk_apps(eq_refl_1, &[bool_c, bfalse_c]);
        let refl_t = env.mk_apps(eq_refl_1, &[bool_c, btrue_c]);
        let case_f = env.mk_apps(bool_rec_0, &[m_f, refl_f, refl_t]);

        // Case a = true: Bool.rec (λ b => Eq Bool (or true b) (or b true)) (refl true) (refl true)
        let or_tb = env.mk_apps(bor_c, &[btrue_c, b0]);
        let or_bt = env.mk_apps(bor_c, &[b0, btrue_c]);
        let eq_tb_bt = env.mk_apps(eq_1, &[bool_c, or_tb, or_bt]);
        let m_t = env.mk_lam(bool_c, eq_tb_bt);
        let case_t = env.mk_apps(bool_rec_0, &[m_t, refl_t, refl_t]);

        let m_a = env.mk_lam(bool_c, bor_comm_b);
        let bor_comm_val = env.mk_apps(bool_rec_0, &[m_a, case_f, case_t]);
        env.check_decl(Decl::Def {
            name: bor_comm_n,
            level_params: &[],
            ty: bor_comm_ty,
            value: bor_comm_val,
            is_theorem: true,
        })
        .expect("check fixture declaration");
        assert!(env.verify_theorem(bor_comm_n, &DEFAULT_ALLOWED_AXIOMS).expect("verify fixture theorem").used_axioms.is_empty());

        // TypeSet := Nat → Bool
        // TypeSet.union (s1 s2 : TypeSet) (t : Nat) : Bool := Bool.or (s1 t) (s2 t)
        let nat_c = env.mk_const(env.lookup_name("Nat").expect("fixture declares Nat"), &[]);
        let ts_n = env.intern_name("TypeSet");
        let ts_val = env.mk_arrow(nat_c, bool_c).expect("construct arrow type");
        env.check_decl(Decl::Def {
            name: ts_n,
            level_params: &[],
            ty: type0,
            value: ts_val,
            is_theorem: false,
        })
        .expect("check fixture declaration");
        let ts_c = env.mk_const(ts_n, &[]);

        let union_n = env.intern_name("TypeSet.union");
        let ts_to_ts = env.mk_arrow(ts_c, ts_c).expect("construct arrow type");
        let union_ty = env.mk_arrow(ts_c, ts_to_ts).expect("construct arrow type");
        // λ (s1 : TypeSet) (s2 : TypeSet) (t : Nat) => Bool.or (s1 t) (s2 t)
        let s1_t = env.mk_app(b2, b0);
        let s2_t = env.mk_app(b1, b0);
        let union_body = env.mk_apps(bor_c, &[s1_t, s2_t]);
        let u_l2 = env.mk_lam(nat_c, union_body);
        let u_l1 = env.mk_lam(ts_c, u_l2);
        let union_val = env.mk_lam(ts_c, u_l1);
        env.check_decl(Decl::Def {
            name: union_n,
            level_params: &[],
            ty: union_ty,
            value: union_val,
            is_theorem: false,
        })
        .expect("check fixture declaration");

        // Theorem `TypeSet.union_comm : ∀ (s1 s2 : TypeSet) (t : Nat),
        //   Eq Bool (TypeSet.union s1 s2 t) (TypeSet.union s2 s1 t)`
        let union_c = env.mk_const(union_n, &[]);
        let bor_comm_c = env.mk_const(bor_comm_n, &[]);
        let ts_comm_n = env.intern_name("TypeSet.union_comm");

        let lhs = env.mk_apps(union_c, &[b2, b1, b0]);
        let rhs = env.mk_apps(union_c, &[b1, b2, b0]);
        let eq_union = env.mk_apps(eq_1, &[bool_c, lhs, rhs]);
        let tc2 = env.mk_forall(nat_c, eq_union);
        let tc1 = env.mk_forall(ts_c, tc2);
        let ts_comm_ty = env.mk_forall(ts_c, tc1);

        let pf_body = env.mk_apps(bor_comm_c, &[s1_t, s2_t]);
        let tp2 = env.mk_lam(nat_c, pf_body);
        let tp1 = env.mk_lam(ts_c, tp2);
        let ts_comm_val = env.mk_lam(ts_c, tp1);

        env.check_decl(Decl::Def {
            name: ts_comm_n,
            level_params: &[],
            ty: ts_comm_ty,
            value: ts_comm_val,
            is_theorem: true,
        })
        .expect("check fixture declaration");
        let report = env.verify_theorem(ts_comm_n, &DEFAULT_ALLOWED_AXIOMS).expect("verify fixture theorem");
        assert!(report.used_axioms.is_empty());
    }

    #[test]
    fn declarations_cannot_capture_locals() {
        let mut env = KernelEnv::new_in(alloc());
        let name = env.intern_name("captured");
        let prop = env.mk_prop();
        let local = env.mk_fvar(37, prop);
        assert_eq!(
            env.check_decl(Decl::Axiom { name, level_params: &[], ty: local }),
            Err(KernelError::LooseBVar(37))
        );
        assert_eq!(
            env.check_decl(Decl::Def {
                name,
                level_params: &[],
                ty: prop,
                value: local,
                is_theorem: false,
            }),
            Err(KernelError::LooseBVar(37))
        );
        assert!(!env.contains_decl(name));
    }

    #[test]
    fn prop_projections_cannot_skip_hidden_data() {
        let mut env = KernelEnv::new_in(alloc());
        let name = env.intern_name("SomeProp");
        let ctor = env.intern_name("SomeProp.mk");
        let prop = env.mk_prop();
        env.check_decl(Decl::Inductive {
            name, level_params: &[], num_params: 0, ty: prop, ctors: &[ctor],
        }).expect("check fixture declaration");
        // SomeProp.mk : ∀ p : Prop, p → SomeProp.
        let some = env.mk_const(name, &[]);
        let p = env.mk_bvar(0);
        let proof = env.mk_forall(p, some);
        let ty = env.mk_forall(prop, proof);
        env.check_decl(Decl::Ctor {
            name: ctor, ind_name: name, ctor_idx: 0, num_params: 0,
            num_fields: 2, level_params: &[], ty,
        }).expect("check fixture declaration");
        let (_, h) = env.mk_fresh_fvar(some);
        for field_idx in 0..2 {
            let proj = env.mk_proj(name, field_idx, h);
            assert_eq!(
                env.infer_type(proj),
                Err(KernelError::InvalidProjection { struct_name: name, field_idx })
            );
        }
    }

    #[test]
    fn variable_indices_never_wrap_or_alias() {
        let mut env = KernelEnv::new_in(alloc());
        let prop = env.mk_prop();
        let max = env.mk_bvar(u32::MAX);
        assert_eq!(env.mk_arrow(prop, max), Err(KernelError::DepthExceeded));
        assert_eq!(env.abstract_fvar(max, 0), Err(KernelError::DepthExceeded));
        let _high = env.mk_fvar(u32::MAX - 1, prop);
        assert_eq!(env.mk_fresh_fvar(prop).0, 0);
        let _low = env.mk_fvar(1, prop);
        assert_eq!(env.mk_fresh_fvar(prop).0, 2);
        // Simulate a cursor that has already allocated every lower identifier.
        env.next_fvar = Some(u32::MAX - 1);
        assert_eq!(env.mk_fresh_fvar(prop), (u32::MAX, ExprId(u32::MAX)));
        assert_eq!(env.mk_fvar(u32::MAX, prop), ExprId(u32::MAX));
        assert!(env.abstract_fvar(prop, u32::MAX).is_err());
        assert_eq!(env.try_mk_fresh_fvar(prop), Err(KernelError::DepthExceeded));
    }

    #[test]
    fn checked_universe_walks_share_work_without_skipping_depth_limits() {
        let mut env = KernelEnv::new_in(alloc());
        let p = env.intern_name("p");
        let u = env.mk_level_param(p);
        let z = env.level_zero();
        let mut shared = u;
        for _ in 0..64 {
            shared = env.mk_level_max(shared, shared);
        }
        assert_eq!(env.normalize_level_rec_checked(shared, 0), Ok(u));
        assert_eq!(env.subst_level_checked(shared, &[p], &[z]), Ok(z));

        let deeper = env.mk_level_succ(shared);
        let root = env.mk_level_max(shared, deeper);
        env.set_max_depth(65);
        assert_eq!(
            env.validate_level_params(root, &[p], 0, &mut env.budget()),
            Err(KernelError::DepthExceeded)
        );
        let mut comparison = env.level_comparison();
        assert_eq!(
            env.find_imax_param(root, 0, &mut 0, comparison.searches.get_mut()),
            Err(KernelError::DepthExceeded)
        );
        assert_eq!(env.normalize_level_rec_checked(root, 0), Err(KernelError::DepthExceeded));
        assert_eq!(env.subst_level_checked(root, &[p], &[z]), Err(KernelError::DepthExceeded));
        env.set_max_depth(66);
        assert_eq!(env.validate_level_params(root, &[p], 0, &mut env.budget()), Ok(()));
        assert_eq!(
            env.validate_level_params(root, &[], 0, &mut env.budget()),
            Err(KernelError::UnknownLevelParam(p))
        );
        assert_eq!(env.find_imax_param(root, 0, &mut 0, comparison.searches.get_mut()), Ok(None));
        assert_eq!(env.normalize_level_rec_checked(root, 0), Ok(env.mk_level_succ(u)));
        assert_eq!(env.subst_level_checked(root, &[p], &[z]), Ok(env.mk_level_succ(z)));
    }

    #[test]
    fn universe_comparison_charges_each_distinct_pair_once() {
        let mut env = KernelEnv::new_in(alloc());
        let p = env.intern_name("p");
        let q = env.intern_name("q");
        let r = env.intern_name("r");
        let mut a = env.mk_level_param(p);
        let mut b = env.mk_level_param(q);
        let other = env.mk_level_param(r);
        for _ in 0..40 {
            let next = env.mk_level_max(a, b);
            a = b;
            b = next;
        }
        // Every right branch is false, so both children of every Max are needed.
        env.set_fuel_budget(41);
        assert_eq!(env.level_leq_checked(other, b), Err(KernelError::DepthExceeded));
        env.set_fuel_budget(42);
        assert_eq!(env.level_leq_checked(other, b), Ok(false));
    }

    #[test]
    fn imax_distribution_shares_nested_maxima() {
        let mut env = KernelEnv::new_in(alloc());
        let p = env.intern_name("p");
        let q = env.intern_name("q");
        let mut a = env.mk_level_param(p);
        let mut b = env.mk_level_param(q);
        for _ in 0..64 {
            let next = env.mk_level_max(a, b);
            a = b;
            b = next;
        }
        let one = env.mk_level_nat(1);
        let root = env.mk_level_imax(one, b);
        let normalized = env.normalize_level_rec_checked(root, 0).expect("normalize universe level");
        assert!(matches!(env.level(normalized), Level::Max(..)));
    }

    #[test]
    fn universe_checks_propagate_depth_exhaustion() {
        let mut env = KernelEnv::new_in(alloc());
        let u = env.intern_name("u");
        let zero = env.level_zero();
        let deep = env.mk_level_nat(9);
        let sort = env.mk_sort(deep);
        env.set_max_depth(2);
        assert_eq!(
            env.validate_level_params(deep, &[], 0, &mut env.budget()),
            Err(KernelError::DepthExceeded)
        );
        assert_eq!(env.level_to_offset_checked(deep), Err(KernelError::DepthExceeded));
        assert_eq!(env.infer_type(sort), Err(KernelError::DepthExceeded));
        assert_eq!(env.is_def_eq(sort, sort), Err(KernelError::DepthExceeded));
        assert_eq!(env.level_leq_checked(zero, deep), Err(KernelError::DepthExceeded));
        assert_eq!(env.instantiate_levels(sort, &[u], &[zero]), Err(KernelError::DepthExceeded));
    }

    #[test]
    fn foreign_handles_and_forward_edges_cannot_create_cycles() {
        let mut env = KernelEnv::new_in(alloc());
        let future = ExprId(0);
        let bad = env.mk_app(future, future);
        assert_eq!(bad, ExprId(u32::MAX));
        assert_eq!(env.expr(bad), Expr::BVar(u32::MAX));
        assert!(env.is_def_eq(bad, bad).is_err());
        assert_eq!(env.name_str(NameId(u32::MAX)), "");
        assert!(env.const_levels(LevelRange { start: u32::MAX, len: 2 }).is_empty());
        assert!(!env.matches_level_params(LevelRange { start: u32::MAX, len: 0 }, &[]));
        let level = env.mk_level_succ(LevelId(1));
        assert!(!env.level_eq(level, level));
        assert!(env.whnf(bad).is_err());
        assert!(env.instantiate(bad, bad).is_err());
        assert!(env.instantiate_levels(bad, &[], &[]).is_err());
        assert!(!env.level_leq(env.level_zero(), level));
        let name = env.intern_name("bad");
        assert!(env.check_decl(Decl::Axiom { name, level_params: &[], ty: bad }).is_err());
        assert!(!env.contains_decl(name));
        assert_eq!(env.mk_prop(), future);
    }

    #[test]
    fn malformed_stored_recursor_arity_cannot_wrap() {
        let mut env = KernelEnv::new_in(alloc());
        let ind_name = env.intern_name("Bad");
        let rec = env.intern_name("Bad.rec");
        let ty = env.mk_prop();
        let level_params = env.push_name_range(&[]).expect("store empty name range");
        let rules = env.push_rule_range(&[]).expect("store empty rule range");
        let head = env.mk_const(rec, &[]);
        for (num_minors, num_indices) in [(1, 0), (0, 1)] {
            env.decls.insert(rec, StoredDecl::Recursor {
                ind_name, num_params: u32::MAX - 1, num_indices, num_motives: 1,
                num_minors, level_params, ty, rules,
            });
            assert_eq!(env.whnf(head), Err(KernelError::InvalidInductive(ind_name)));
        }
    }

    #[test]
    fn projection_reduction_and_let_zeta_reduction() {
        let mut env = KernelEnv::new_in(alloc());
        add_core_logic(&mut env);
        add_nat(&mut env);

        let type0 = env.mk_type0();
        let nat_c = env.mk_const(env.lookup_name("Nat").expect("fixture declares Nat"), &[]);
        let b0 = env.mk_bvar(0);
        let b1 = env.mk_bvar(1);
        let b2 = env.mk_bvar(2);
        let b3 = env.mk_bvar(3);

        // Pair : Type 0 → Type 0 → Type 0, Pair.mk : ∀ (α β : Type 0), α → β → Pair α β
        let pair_n = env.intern_name("Pair");
        let pair_mk_n = env.intern_name("Pair.mk");
        let pair_c = env.mk_const(pair_n, &[]);
        let t0_to_t0 = env.mk_arrow(type0, type0).expect("construct arrow type");
        let pair_ty = env.mk_arrow(type0, t0_to_t0).expect("construct arrow type");

        env.check_decl(Decl::Inductive {
            name: pair_n,
            level_params: &[],
            num_params: 2,
            ty: pair_ty,
            ctors: &[pair_mk_n],
        })
        .expect("check fixture declaration");

        // Pair.mk : ∀ (α : Type 0) (β : Type 0) (a : α) (b : β), Pair α β
        let pair_a_b = env.mk_apps(pair_c, &[b3, b2]);
        let mk_t3 = env.mk_forall(b1, pair_a_b); // b : β (β=b1)
        let mk_t2 = env.mk_forall(b1, mk_t3); // a : α (α=b1)
        let mk_t1 = env.mk_forall(type0, mk_t2);
        let mk_ty = env.mk_forall(type0, mk_t1);
        env.check_decl(Decl::Ctor {
            name: pair_mk_n,
            ind_name: pair_n,
            ctor_idx: 0,
            num_params: 2,
            num_fields: 2,
            level_params: &[],
            ty: mk_ty,
        })
        .expect("check fixture declaration");

        let pair_mk_c = env.mk_const(pair_mk_n, &[]);
        let one = mk_nat_church(&mut env, 1);
        let two = mk_nat_church(&mut env, 2);
        let p = env.mk_apps(pair_mk_c, &[nat_c, nat_c, one, two]);

        let fst = env.mk_proj(pair_n, 0, p);
        let snd = env.mk_proj(pair_n, 1, p);
        assert!(env.is_def_eq(fst, one).expect("check definitional equality"));
        assert!(env.is_def_eq(snd, two).expect("check definitional equality"));
        let fst_ty = env.infer_type(fst).expect("infer fixture type");
        assert!(env.is_def_eq(fst_ty, nat_c).expect("check definitional equality"));

        // LetE zeta-reduction: `let x : Nat := 1; Pair.mk Nat Nat x 2` projected at 0 == 1.
        let pair_let_body = env.mk_apps(pair_mk_c, &[nat_c, nat_c, b0, two]);
        let let_expr = env.mk_let(nat_c, one, pair_let_body);
        let let_fst = env.mk_proj(pair_n, 0, let_expr);
        assert!(env.is_def_eq(let_fst, one).expect("check definitional equality"));
    }

    #[test]
    fn export_certificate_round_trip_and_rejection() {
        let mut env = KernelEnv::new_in(alloc());

        // Pre-register a simple `Box` structure so `#EJ` projection can be tested in `.export` too.
        let type0 = env.mk_type0();
        let box_n = env.intern_name("Box");
        let box_mk_n = env.intern_name("Box.mk");
        let box_c = env.mk_const(box_n, &[]);
        let b0 = env.mk_bvar(0);
        let b1 = env.mk_bvar(1);
        let box_ty = env.mk_arrow(type0, type0).expect("construct arrow type");
        env.check_decl(Decl::Inductive {
            name: box_n,
            level_params: &[],
            num_params: 1,
            ty: box_ty,
            ctors: &[box_mk_n],
        })
        .expect("check fixture declaration");
        // Box.mk : ∀ (α : Type 0), α → Box α
        let box_a = env.mk_app(box_c, b1);
        let mk_inner = env.mk_forall(b0, box_a);
        let box_mk_ty = env.mk_forall(type0, mk_inner);
        env.check_decl(Decl::Ctor {
            name: box_mk_n,
            ind_name: box_n,
            ctor_idx: 0,
            num_params: 1,
            num_fields: 1,
            level_params: &[],
            ty: box_mk_ty,
        })
        .expect("check fixture declaration");

        // Valid Lean 4 `.export` certificate exercising:
        // #NS, #NI, #US, #UM, #UIM, #UP, #EV, #ES, #EC, #EA, #EL, #EP, #EZ, #EJ, #AX, #DEF, #THM.
        let cert = "\
0.1.0
1 #NS 0 u
2 #NS 0 v
3 #NS 0 Exported
4 #NS 3 id
5 #NS 3 mp
6 #NS 3 let_id
7 #NS 3 unbox
8 #NS 3 P
9 #NS 3 Q
10 #NS 3 a
11 #NS 3 x
12 #NI 3 0
13 #NS 0 Box
14 #NS 0 propext
1 #US 0
2 #UP 1
3 #UP 2
4 #US 2
5 #UM 2 3
6 #UIM 2 0
0 #EV 0
1 #EV 1
2 #EV 2
3 #ES 0
4 #ES 1
5 #ES 4
6 #EP #BD 11 0 1
7 #EP #BI 10 5 6
8 #EL #BD 11 0 0
9 #EL #BI 10 5 8
#DEF 4 7 9 A 1
10 #EC 4 0
11 #EP #BD 10 3 3
12 #EL #BD 10 3 0
13 #EZ 11 11 12 0
#DEF 6 11 13 R 1
14 #EC 13
15 #EA 14 0
16 #EJ 13 0 0
17 #EL #BD 11 15 16
18 #EL #BI 10 4 17
19 #EP #BD 11 15 1
20 #EP #BI 10 4 19
#DEF 7 20 18 O
21 #EP #BD 11 2 2
22 #EP #BD 11 21 2
23 #EP #BD 11 1 22
24 #EP #BD 9 3 23
25 #EP #BD 8 3 24
26 #EA 0 1
27 #EL #BD 11 21 26
28 #EL #BD 11 1 27
29 #EL #BD 9 3 28
30 #EL #BD 8 3 29
#THM 5 25 30
#AX 14 3
";

        let summary = env.load_export(cert).expect("load kernel export");
        assert_eq!(summary.decls, 5);
        assert_eq!(summary.names, 14);
        assert_eq!(summary.levels, 6);
        assert_eq!(summary.exprs, 31);

        let mp_id = env.lookup_name("Exported.mp").expect("fixture declares Exported.mp");
        let report = env.verify_theorem(mp_id, &DEFAULT_ALLOWED_AXIOMS).expect("verify fixture theorem");
        assert!(report.used_axioms.is_empty());

        // Negative control: ill-typed `#THM` in an `.export` file must be rejected.
        let bad_cert = "\
0.1.0
1 #NS 0 Bad
2 #NS 1 fake
3 #NS 0 P
0 #EV 0
1 #ES 0
2 #EP #BD 3 1 0
3 #EL #BD 3 1 0
#THM 2 2 3
";
        let err = env.load_export(bad_cert).unwrap_err();
        assert!(matches!(err, KernelError::TypeMismatch { .. }));
    }

    #[test]
    fn negative_soundness_controls_ill_typed_sorry_ax_and_not_a_prop() {
        let mut env = KernelEnv::new_in(alloc());
        let prop = env.mk_prop();
        let type0 = env.mk_type0();
        let b0 = env.mk_bvar(0);
        let b1 = env.mk_bvar(1);

        // 1. Ill-typed proof rejected with `KernelError::TypeMismatch`.
        // Attempt `theorem bad_proof : ∀ (P Q : Prop), P → Q := λ P Q hp => hp`
        let bad_pf_n = env.intern_name("bad_proof");
        let p_to_q = env.mk_forall(b1, b1); // under (P=b1, Q=b0): P -> Q (inside: Q=b1)
        let bad_ty_1 = env.mk_forall(prop, p_to_q);
        let bad_ty = env.mk_forall(prop, bad_ty_1);
        let bad_l2 = env.mk_lam(b1, b0);
        let bad_l1 = env.mk_lam(prop, bad_l2);
        let bad_val = env.mk_lam(prop, bad_l1);
        let err = env
            .check_decl(Decl::Def {
                name: bad_pf_n,
                level_params: &[],
                ty: bad_ty,
                value: bad_val,
                is_theorem: true,
            })
            .unwrap_err();
        assert!(matches!(err, KernelError::TypeMismatch { .. }));

        // 2. Non-Prop theorem rejected with `KernelError::NotAProp`.
        let non_prop_n = env.intern_name("not_a_prop_thm");
        let id_type0_ty = env.mk_arrow(type0, type0).expect("construct arrow type");
        let id_type0_val = env.mk_lam(type0, b0);
        let err = env
            .check_decl(Decl::Def {
                name: non_prop_n,
                level_params: &[],
                ty: id_type0_ty,
                value: id_type0_val,
                is_theorem: true,
            })
            .unwrap_err();
        assert!(matches!(err, KernelError::NotAProp { name, .. } if name == non_prop_n));

        // 3. `sorryAx` rejected by `verify_theorem` (both directly and transitively!).
        let u_name = env.intern_name("u");
        let u_lvl = env.mk_level_param(u_name);
        let sort_u = env.mk_sort(u_lvl);
        let sorry_n = env.intern_name("sorryAx");
        // sorryAx.{u} : ∀ (α : Sort u), α
        let sorry_ty = env.mk_forall(sort_u, b0);
        env.check_decl(Decl::Axiom { name: sorry_n, level_params: &[u_name], ty: sorry_ty })
            .expect("check fixture declaration");

        let helper_n = env.intern_name("helper_with_sorry");
        let false_prop_ty = env.mk_forall(prop, b0); // ∀ (P : Prop), P
        let sorry_0 = env.mk_const(sorry_n, &[env.level_zero()]);
        let sorry_app = env.mk_app(sorry_0, b0);
        let helper_val = env.mk_lam(prop, sorry_app);
        env.check_decl(Decl::Def {
            name: helper_n,
            level_params: &[],
            ty: false_prop_ty,
            value: helper_val,
            is_theorem: true,
        })
        .expect("check fixture declaration");

        // Direct use of `sorryAx` rejected.
        let err = env.verify_theorem(helper_n, &DEFAULT_ALLOWED_AXIOMS).unwrap_err();
        assert_eq!(err, KernelError::DisallowedAxiom { theorem: helper_n, axiom: sorry_n });

        // Transitive use of `sorryAx` through `helper_with_sorry` also rejected!
        let outer_n = env.intern_name("outer_uses_helper");
        let helper_c = env.mk_const(helper_n, &[]);
        env.check_decl(Decl::Def {
            name: outer_n,
            level_params: &[],
            ty: false_prop_ty,
            value: helper_c,
            is_theorem: true,
        })
        .expect("check fixture declaration");
        let err = env.verify_theorem(outer_n, &DEFAULT_ALLOWED_AXIOMS).unwrap_err();
        assert_eq!(err, KernelError::DisallowedAxiom { theorem: outer_n, axiom: sorry_n });

        // 4. Allowed axiom (`propext`) passes when allowlisted, fails when allowlist is empty.
        let propext_n = env.intern_name("propext");
        add_core_logic(&mut env);
        let iff_n = env.intern_name("Iff");
        let intro = env.intern_name("Iff.intro");
        let iff_tail = env.mk_forall(prop, prop);
        let iff_ty = env.mk_forall(prop, iff_tail);
        env.check_decl(Decl::Inductive {
            name: iff_n, level_params: &[], num_params: 2, ty: iff_ty, ctors: &[intro],
        }).expect("check fixture declaration");
        let iff = env.mk_const(iff_n, &[]);
        let ab = env.mk_apps(iff, &[b1, b0]);
        let mp = env.mk_arrow(b1, b0).expect("construct arrow type");
        let mpr = env.mk_arrow(b0, b1).expect("construct arrow type");
        let tail = env.mk_arrow(mpr, ab).expect("construct arrow type");
        let fields = env.mk_arrow(mp, tail).expect("construct arrow type");
        let all_b = env.mk_forall(prop, fields);
        let intro_ty = env.mk_forall(prop, all_b);
        env.check_decl(Decl::Ctor {
            name: intro, ind_name: iff_n, ctor_idx: 0, num_params: 2, num_fields: 2,
            level_params: &[], ty: intro_ty,
        }).expect("check fixture declaration");
        let one = env.mk_level_nat(1);
        let eq = env.mk_const(env.lookup_name("Eq").expect("fixture declares Eq"), &[one]);
        let b2 = env.mk_bvar(2);
        let equal = env.mk_apps(eq, &[prop, b2, b1]);
        let implication = env.mk_forall(ab, equal);
        let all_b = env.mk_forall(prop, implication);
        let propext_ty = env.mk_forall(prop, all_b);
        env.check_decl(Decl::Axiom { name: propext_n, level_params: &[], ty: propext_ty })
            .expect("check fixture declaration");
        let uses_propext_n = env.intern_name("uses_propext");
        let propext_c = env.mk_const(propext_n, &[]);
        env.check_decl(Decl::Def {
            name: uses_propext_n,
            level_params: &[],
            ty: propext_ty,
            value: propext_c,
            is_theorem: true,
        })
        .expect("check fixture declaration");
        let report = env.verify_theorem(uses_propext_n, &DEFAULT_ALLOWED_AXIOMS).expect("verify fixture theorem");
        assert_eq!(report.used_axioms.as_slice(), &[propext_n]);
        let err_strict = env.verify_theorem(uses_propext_n, &[]).unwrap_err();
        assert_eq!(
            err_strict,
            KernelError::DisallowedAxiom { theorem: uses_propext_n, axiom: propext_n }
        );
    }

    #[test]
    fn standard_axiom_names_do_not_whitelist_arbitrary_propositions() {
        for text in DEFAULT_ALLOWED_AXIOMS {
            for arity in 0..=1 {
                let mut env = KernelEnv::new_in(alloc());
                let axiom = env.intern_name(text);
                let theorem = env.intern_name("forgery");
                let u = env.intern_name("u");
                let prop = env.mk_prop();
                let p = env.mk_bvar(0);
                let ty = env.mk_forall(prop, p);
                env.check_decl(Decl::Axiom { name: axiom, level_params: &[u][..arity], ty }).expect("check fixture declaration");
                let value = env.mk_const(axiom, &[env.level_zero()][..arity]);
                env.check_decl(Decl::Def {
                    name: theorem, level_params: &[], ty, value, is_theorem: true,
                }).expect("check fixture declaration");
                assert_eq!(
                    env.verify_theorem(theorem, &DEFAULT_ALLOWED_AXIOMS).unwrap_err(),
                    KernelError::DisallowedAxiom { theorem, axiom }
                );
            }
        }
    }

    #[test]
    fn choice_requires_a_witness_of_the_declared_type() {
        for canonical in [false, true] {
            let mut env = KernelEnv::new_in(alloc());
            let u = env.intern_name("u");
            let level = env.mk_level_param(u);
            let sort = env.mk_sort(level);
            let prop = env.mk_prop();
            let ne = env.intern_name("Nonempty");
            let intro = env.intern_name("Nonempty.intro");
            let ty = env.mk_forall(sort, prop);
            env.check_decl(Decl::Inductive {
                name: ne, level_params: &[u], num_params: 1, ty, ctors: &[intro],
            }).expect("check fixture declaration");
            // Same constructor name and field count, but a proof of P → P
            // for every proposition P cannot witness an arbitrary α.
            let b0 = env.mk_bvar(0);
            let ne_u = env.mk_const(ne, &[level]);
            let result = env.mk_app(ne_u, b0);
            let identity = env.mk_arrow(b0, b0).expect("construct arrow type");
            let tautology = env.mk_forall(prop, identity);
            let tail = env.mk_arrow(if canonical { b0 } else { tautology }, result).expect("construct arrow type");
            let ty = env.mk_forall(sort, tail);
            env.check_decl(Decl::Ctor {
                name: intro, ind_name: ne, ctor_idx: 0, num_params: 1, num_fields: 1,
                level_params: &[u], ty,
            }).expect("check fixture declaration");
            let axiom = env.intern_name("Classical.choice");
            let ty = env.canonical_signature(axiom, &[u]).expect("construct canonical axiom signature");
            env.check_decl(Decl::Axiom { name: axiom, level_params: &[u], ty }).expect("check fixture declaration");
            let theorem = env.intern_name("choice_prop");
            let value = env.mk_const(axiom, &[env.level_zero()]);
            let ty = env.infer_type(value).expect("infer fixture type");
            env.check_decl(Decl::Def {
                name: theorem, level_params: &[], ty, value, is_theorem: true,
            }).expect("check fixture declaration");
            let verdict = env.verify_theorem(theorem, &DEFAULT_ALLOWED_AXIOMS);
            if canonical {
                verdict.expect("canonical axiom must verify");
            } else {
                assert_eq!(verdict.unwrap_err(), KernelError::DisallowedAxiom { theorem, axiom });
            }
        }
    }

    #[test]
    fn quotient_rejects_counterfeit_dependencies() {
        let mut env = KernelEnv::new_in(alloc());
        let u = env.intern_name("u");
        let quot = env.intern_name("Quot");
        let mk = env.intern_name("Quot.mk");
        let ty = env.canonical_signature(quot, &[u]).expect("construct canonical axiom signature");
        env.check_decl(Decl::Axiom { name: quot, level_params: &[u], ty }).expect("check fixture declaration");
        let ty = env.canonical_signature(mk, &[u]).expect("construct canonical axiom signature");
        assert_eq!(
            env.check_decl(Decl::Quot { name: mk, level_params: &[u], ty }),
            Err(KernelError::InvalidInductive(mk))
        );

        let mut env = KernelEnv::new_in(alloc());
        let u = env.intern_name("u");
        let v = env.intern_name("v");
        let eq = env.intern_name("Eq");
        let ty = env.canonical_signature(eq, &[u]).expect("construct canonical axiom signature");
        env.check_decl(Decl::Inductive {
            name: eq, level_params: &[u], num_params: 2, ty, ctors: &[],
        }).expect("check fixture declaration");
        for text in ["Quot", "Quot.mk"] {
            let name = env.intern_name(text);
            let ty = env.canonical_signature(name, &[u]).expect("construct canonical axiom signature");
            env.check_decl(Decl::Quot { name, level_params: &[u], ty }).expect("check fixture declaration");
        }
        let name = env.intern_name("Quot.lift");
        let ty = env.canonical_signature(name, &[u, v]).expect("construct canonical axiom signature");
        assert_eq!(
            env.check_decl(Decl::Quot { name, level_params: &[u, v], ty }),
            Err(KernelError::InvalidInductive(name))
        );
    }

    #[test]
    fn quotient_primitives_require_canonical_types_and_universes() {
        let mut env = KernelEnv::new_in(alloc());
        add_core_logic(&mut env);
        let u = env.intern_name("u");
        let v = env.intern_name("v");
        let prop = env.mk_prop();
        let fake = env.intern_name("Quot.fake");
        assert!(env.check_decl(Decl::Quot { name: fake, level_params: &[u], ty: prop }).is_err());
        for text in ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"] {
            let name = env.intern_name(text);
            let params = [u, v];
            let level_params = &params[..if text == "Quot.lift" { 2 } else { 1 }];
            let ty = env.canonical_signature(name, level_params).expect("construct canonical axiom signature");
            assert!(env.check_decl(Decl::Quot { name, level_params: &[], ty }).is_err());
            assert!(env.check_decl(Decl::Quot { name, level_params, ty: prop }).is_err());
            env.check_decl(Decl::Quot { name, level_params, ty }).expect("check fixture declaration");
        }
        let sound = env.intern_name("Quot.sound");
        let ty = env.canonical_signature(sound, &[u]).expect("construct canonical axiom signature");
        env.check_decl(Decl::Axiom { name: sound, level_params: &[u], ty }).expect("check fixture declaration");
    }

    #[test]
    fn quotient_lift_reduces_only_primitive_mk() {
        for primitive in [false, true] {
            let mut env = KernelEnv::new_in(alloc());
            add_core_logic(&mut env);
            let u = env.intern_name("u");
            let v = env.intern_name("v");
            let quot = env.intern_name("Quot");
            let mk = env.intern_name("Quot.mk");
            let lift = env.intern_name("Quot.lift");
            let ty = env.canonical_signature(quot, &[u]).expect("construct canonical axiom signature");
            env.check_decl(Decl::Quot { name: quot, level_params: &[u], ty }).expect("check fixture declaration");
            let ty = env.canonical_signature(mk, &[u]).expect("construct canonical axiom signature");
            let decl = if primitive {
                Decl::Quot { name: mk, level_params: core::slice::from_ref(&u), ty }
            } else {
                Decl::Axiom { name: mk, level_params: core::slice::from_ref(&u), ty }
            };
            env.check_decl(decl).expect("check fixture declaration");
            let ty = env.canonical_signature(lift, &[u, v]).expect("construct canonical axiom signature");
            let checked = env.check_decl(Decl::Quot { name: lift, level_params: &[u, v], ty });
            if !primitive {
                assert_eq!(checked, Err(KernelError::InvalidInductive(lift)));
                let ind = env.intern_name("Quot.ind");
                let ty = env.canonical_signature(ind, &[u]).expect("construct canonical axiom signature");
                assert_eq!(
                    env.check_decl(Decl::Quot { name: ind, level_params: &[u], ty }),
                    Err(KernelError::InvalidInductive(ind))
                );
                continue;
            }
            checked.expect("primitive quotient lift must check");

            // Probe WHNF directly with opaque arguments.
            let zero = env.level_zero();
            let mk_c = env.mk_const(mk, &[zero]);
            let lift_c = env.mk_const(lift, &[zero, zero]);
            let arg = env.mk_prop();
            let major = env.mk_apps(mk_c, &[arg, arg, arg]);
            let term = env.mk_apps(lift_c, &[arg, arg, arg, arg, arg, major]);
            let reduced = env.mk_app(arg, arg);
            assert_eq!(env.whnf(term).expect("normalize fixture term"), reduced);
        }
    }

    #[test]
    fn eq_rec_iota_theorem_opacity_and_depth_fuel_guards() {
        let mut env = KernelEnv::new_in(alloc());
        add_core_logic(&mut env);
        add_nat(&mut env);

        let one_lvl = env.mk_level_nat(1);
        let nat_c = env.mk_const(env.lookup_name("Nat").expect("fixture declares Nat"), &[]);
        let eq_1 = env.mk_const(env.lookup_name("Eq").expect("fixture declares Eq"), &[one_lvl]);
        let eq_refl_1 = env.mk_const(env.lookup_name("Eq.refl").expect("fixture declares Eq.refl"), &[one_lvl]);
        let eq_rec_01 =
            env.mk_const(env.lookup_name("Eq.rec").expect("fixture declares Eq.rec"), &[env.level_zero(), one_lvl]);
        let zero = mk_nat_church(&mut env, 0);
        let b0 = env.mk_bvar(0);
        let b1 = env.mk_bvar(1);
        let b2 = env.mk_bvar(2);
        let b3 = env.mk_bvar(3);

        // Prove `Eq.symm_nat : ∀ (a b : Nat), Eq Nat a b → Eq Nat b a` via `Eq.rec`.
        let symm_n = env.intern_name("Eq.symm_nat");
        let eq_a_b = env.mk_apps(eq_1, &[nat_c, b1, b0]);
        let eq_b_a_shifted = env.mk_apps(eq_1, &[nat_c, b1, b2]);
        let symm_t2 = env.mk_forall(eq_a_b, eq_b_a_shifted);
        let symm_t1 = env.mk_forall(nat_c, symm_t2);
        let symm_ty = env.mk_forall(nat_c, symm_t1);

        // Inside (a=b2, b=b1, h=b0):
        //   motive := λ (x : Nat) (_ : Eq Nat a [b3] x [b0]) => Eq Nat x [b1] a [b4]
        let b4 = env.mk_bvar(4);
        let eq_a_x = env.mk_apps(eq_1, &[nat_c, b3, b0]);
        let eq_x_a = env.mk_apps(eq_1, &[nat_c, b1, b4]);
        let motive_inner = env.mk_lam(eq_a_x, eq_x_a);
        let motive = env.mk_lam(nat_c, motive_inner);
        let minor = env.mk_apps(eq_refl_1, &[nat_c, b2]);
        let symm_body = env.mk_apps(eq_rec_01, &[nat_c, b2, motive, minor, b1, b0]);
        let symm_l2 = env.mk_lam(eq_a_b, symm_body);
        let symm_l1 = env.mk_lam(nat_c, symm_l2);
        let symm_val = env.mk_lam(nat_c, symm_l1);

        env.check_decl(Decl::Def {
            name: symm_n,
            level_params: &[],
            ty: symm_ty,
            value: symm_val,
            is_theorem: true,
        })
        .expect("check fixture declaration");
        assert!(env.verify_theorem(symm_n, &DEFAULT_ALLOWED_AXIOMS).expect("verify fixture theorem").used_axioms.is_empty());

        // Check `Eq.rec` iota-reduction directly on `Eq.refl Nat 0`.
        let refl_0 = env.mk_apps(eq_refl_1, &[nat_c, zero]);
        let eq_0_x = env.mk_apps(eq_1, &[nat_c, zero, b0]);
        let eq_x_0 = env.mk_apps(eq_1, &[nat_c, b1, zero]);
        let m0_inner = env.mk_lam(eq_0_x, eq_x_0);
        let m0 = env.mk_lam(nat_c, m0_inner);
        let rec_app = env.mk_apps(eq_rec_01, &[nat_c, zero, m0, refl_0, zero, refl_0]);
        assert_eq!(env.whnf(rec_app).expect("normalize fixture term"), refl_0);

        // Opaque theorem stays folded under `whnf`.
        let symm_c = env.mk_const(symm_n, &[]);
        assert_eq!(env.whnf(symm_c).expect("normalize fixture term"), symm_c);

        // Depth and fuel guards fail cleanly with typed errors instead of panicking.
        let mut deep = zero;
        let succ_c = env.mk_const(env.lookup_name("Nat.succ").expect("fixture declares Nat.succ"), &[]);
        for _ in 0..40 {
            deep = env.mk_app(succ_c, deep);
        }
        env.set_max_depth(8);
        assert_eq!(env.infer_type(deep), Err(KernelError::DepthExceeded));

        env.set_max_depth(DEFAULT_MAX_DEPTH);
        env.set_fuel_budget(3);
        assert_eq!(env.infer_type(deep), Err(KernelError::FuelExhausted));
    }

    #[test]
    fn export_env_and_theorem_cert_full_inductive_round_trip() {
        let mut env = KernelEnv::new_in(alloc());
        add_core_logic(&mut env);
        add_nat(&mut env);

        let one_lvl = env.mk_level_nat(1);
        let nat_c = env.mk_const(env.lookup_name("Nat").expect("fixture declares Nat"), &[]);
        let add_c = env.mk_const(env.lookup_name("Nat.add").expect("fixture declares Nat.add"), &[]);
        let eq_1 = env.mk_const(env.lookup_name("Eq").expect("fixture declares Eq"), &[one_lvl]);
        let eq_refl_1 = env.mk_const(env.lookup_name("Eq.refl").expect("fixture declares Eq.refl"), &[one_lvl]);
        let eq_rec_01 =
            env.mk_const(env.lookup_name("Eq.rec").expect("fixture declares Eq.rec"), &[env.level_zero(), one_lvl]);

        // 1. Nat numeral addition theorem: `Nat.add 2 2 = 4`.
        let lit2 = env.mk_lit_nat(2);
        let lit4 = env.mk_lit_nat(4);
        let add_2_2 = env.mk_apps(add_c, &[lit2, lit2]);
        let add_thm_n = env.intern_name("Nat.add_two_two");
        let add_thm_ty = env.mk_apps(eq_1, &[nat_c, add_2_2, lit4]);
        let add_thm_pf = env.mk_apps(eq_refl_1, &[nat_c, lit4]);
        env.check_decl(Decl::Def {
            name: add_thm_n,
            level_params: &[],
            ty: add_thm_ty,
            value: add_thm_pf,
            is_theorem: true,
        })
        .expect("check fixture declaration");

        // 2. `Eq.symm_nat` theorem exercising `Eq.rec`.
        let b0 = env.mk_bvar(0);
        let b1 = env.mk_bvar(1);
        let b2 = env.mk_bvar(2);
        let b3 = env.mk_bvar(3);
        let b4 = env.mk_bvar(4);
        let symm_n = env.intern_name("Eq.symm_nat");
        let eq_a_b = env.mk_apps(eq_1, &[nat_c, b1, b0]);
        let eq_b_a = env.mk_apps(eq_1, &[nat_c, b1, b2]);
        let symm_t2 = env.mk_forall(eq_a_b, eq_b_a);
        let symm_t1 = env.mk_forall(nat_c, symm_t2);
        let symm_ty = env.mk_forall(nat_c, symm_t1);

        let eq_a_x = env.mk_apps(eq_1, &[nat_c, b3, b0]);
        let eq_x_a = env.mk_apps(eq_1, &[nat_c, b1, b4]);
        let motive_inner = env.mk_lam(eq_a_x, eq_x_a);
        let motive = env.mk_lam(nat_c, motive_inner);
        let minor = env.mk_apps(eq_refl_1, &[nat_c, b2]);
        let symm_body = env.mk_apps(eq_rec_01, &[nat_c, b2, motive, minor, b1, b0]);
        let symm_l2 = env.mk_lam(eq_a_b, symm_body);
        let symm_l1 = env.mk_lam(nat_c, symm_l2);
        let symm_val = env.mk_lam(nat_c, symm_l1);
        env.check_decl(Decl::Def {
            name: symm_n,
            level_params: &[],
            ty: symm_ty,
            value: symm_val,
            is_theorem: true,
        })
        .expect("check fixture declaration");

        // 3. Unrelated rogue axiom — should NOT leak into `export_theorem_cert` for pure theorems.
        let prop = env.mk_prop();
        let rogue_n = env.intern_name("rogueAx");
        env.check_decl(Decl::Axiom { name: rogue_n, level_params: &[], ty: prop }).expect("check fixture declaration");

        // Full environment export is deterministic and round-trips through a fresh kernel.
        let full_export = env.export_env().expect("export kernel environment");
        let full_export_2 = env.export_env().expect("export kernel environment");
        assert_eq!(full_export.as_str(), full_export_2.as_str());
        assert!(full_export.as_str().starts_with("3.0.0\n"));
        assert!(full_export.as_str().contains("#IND "));
        assert!(full_export.as_str().contains("#CTOR "));
        assert!(full_export.as_str().contains("#REC "));

        let mut fresh_full = KernelEnv::new_in(alloc());
        let summary = fresh_full.load_export(full_export.as_str()).expect("load kernel export");
        assert_eq!(summary.decls, len32(env.decl_order.len()).expect("declaration count fits u32"));
        let fresh_add_id = fresh_full.lookup_name("Nat.add_two_two").expect("fixture declares Nat.add_two_two");
        let fresh_symm_id = fresh_full.lookup_name("Eq.symm_nat").expect("fixture declares Eq.symm_nat");
        assert!(fresh_full.verify_theorem(fresh_add_id, &[]).expect("verify fixture theorem").used_axioms.is_empty());
        assert!(fresh_full.verify_theorem(fresh_symm_id, &[]).expect("verify fixture theorem").used_axioms.is_empty());

        // Self-contained theorem cert for `Nat.add_two_two` excludes `rogueAx` and `Eq.symm_nat`.
        let add_cert = env.export_theorem_cert(add_thm_n).expect("export theorem certificate");
        assert!(!add_cert.as_str().contains("rogueAx"));
        assert!(!add_cert.as_str().contains("symm_nat"));

        let mut fresh_add = KernelEnv::new_in(alloc());
        fresh_add.load_export(add_cert.as_str()).expect("load kernel export");
        let id = fresh_add.lookup_name("Nat.add_two_two").expect("fixture declares Nat.add_two_two");
        let verified = fresh_add.verify_theorem(id, &DEFAULT_ALLOWED_AXIOMS).expect("verify fixture theorem");
        assert!(verified.used_axioms.is_empty());

        // Self-contained theorem cert for `Eq.symm_nat` round-trips and re-verifies with 0 axioms.
        let symm_cert = env.export_theorem_cert(symm_n).expect("export theorem certificate");
        assert!(!symm_cert.as_str().contains("rogueAx"));
        let mut fresh_symm = KernelEnv::new_in(alloc());
        fresh_symm.load_export(symm_cert.as_str()).expect("load kernel export");
        let symm_id = fresh_symm.lookup_name("Eq.symm_nat").expect("fixture declares Eq.symm_nat");
        assert!(fresh_symm.verify_theorem(symm_id, &[]).expect("verify fixture theorem").used_axioms.is_empty());

        // Unknown constant returns `KernelError::UnknownConst`.
        let missing = env.intern_name("Does.Not.Exist");
        assert_eq!(env.export_theorem_cert(missing).unwrap_err(), KernelError::UnknownConst(missing));
    }

    #[test]
    fn constructor_fields_cannot_close_indirect_negative_cycles() {
        let mut env = KernelEnv::new_in(alloc());
        let type0 = env.mk_type0();
        let prop = env.mk_prop();
        let false_name = env.intern_name("False");
        env.check_decl(Decl::Inductive {
            name: false_name, level_params: &[], num_params: 0, ty: prop, ctors: &[],
        }).expect("check fixture declaration");
        let false_ty = env.mk_const(false_name, &[]);
        let i = env.intern_name("I");
        let j = env.intern_name("J");
        let mk_i = env.intern_name("I.mk");
        let mk_j = env.intern_name("J.mk");
        for (name, ctor) in [(i, mk_i), (j, mk_j)] {
            env.check_decl(Decl::Inductive {
                name, level_params: &[], num_params: 0, ty: type0, ctors: &[ctor],
            }).expect("check fixture declaration");
        }
        let i_ty = env.mk_const(i, &[]);
        let j_ty = env.mk_const(j, &[]);
        let neg_i = env.mk_arrow(i_ty, false_ty).expect("construct arrow type");
        let j_ctor = env.mk_arrow(neg_i, j_ty).expect("construct arrow type");
        let i_ctor = env.mk_arrow(j_ty, i_ty).expect("construct arrow type");
        // Reject the first edge in either registration order.
        for (name, ind_name, ty) in [(mk_j, j, j_ctor), (mk_i, i, i_ctor)] {
            assert_eq!(
                env.check_decl(Decl::Ctor {
                    name, ind_name, ctor_idx: 0, num_params: 0, num_fields: 1,
                    level_params: &[], ty,
                }),
                Err(KernelError::InvalidInductive(ind_name))
            );
        }
        // A completed family's raw constructor type can still mention I,
        // even when its own field reduced to False during registration.
        let k = env.intern_name("K");
        let mk_k = env.intern_name("K.mk");
        env.check_decl(Decl::Inductive {
            name: k, level_params: &[], num_params: 0, ty: type0, ctors: &[mk_k],
        }).expect("check fixture declaration");
        let k_ty = env.mk_const(k, &[]);
        let field = env.mk_let(type0, i_ty, false_ty);
        let k_ctor = env.mk_arrow(field, k_ty).expect("construct arrow type");
        env.check_decl(Decl::Ctor {
            name: mk_k, ind_name: k, ctor_idx: 0, num_params: 0, num_fields: 1,
            level_params: &[], ty: k_ctor,
        }).expect("check fixture declaration");
        let through_k = env.mk_arrow(k_ty, i_ty).expect("construct arrow type");
        assert_eq!(
            env.check_decl(Decl::Ctor {
                name: mk_i, ind_name: i, ctor_idx: 0, num_params: 0, num_fields: 1,
                level_params: &[], ty: through_k,
            }),
            Err(KernelError::InvalidInductive(i))
        );
        // Once J is closed without the back edge, I may depend on it.
        env.check_decl(Decl::Ctor {
            name: mk_j, ind_name: j, ctor_idx: 0, num_params: 0, num_fields: 0,
            level_params: &[], ty: j_ty,
        }).expect("check fixture declaration");
        env.check_decl(Decl::Ctor {
            name: mk_i, ind_name: i, ctor_idx: 0, num_params: 0, num_fields: 1,
            level_params: &[], ty: i_ctor,
        }).expect("check fixture declaration");
    }

    #[test]
    fn inductive_and_ctor_telescope_checks() {
        let mut env = KernelEnv::new_in(alloc());
        let ind = env.intern_name("Tree");
        let ctor = env.intern_name("Tree.node");
        let rogue = env.intern_name("Tree.rogue");
        let type0 = env.mk_type0();
        let prop = env.mk_prop();
        let b0 = env.mk_bvar(0);
        let dependent = env.mk_forall(prop, b0);
        for (num_params, ty) in [(1, type0), (0, dependent)] {
            assert_eq!(
                env.check_decl(Decl::Inductive {
                    name: ind, level_params: &[], num_params, ty, ctors: &[ctor],
                }),
                Err(KernelError::InvalidInductive(ind))
            );
        }
        env.check_decl(Decl::Inductive {
            name: ind, level_params: &[], num_params: 0, ty: type0, ctors: &[ctor],
        }).expect("check fixture declaration");
        let tree = env.mk_const(ind, &[]);
        let arrow = env.mk_arrow(tree, tree).expect("construct arrow type");
        let negative = env.mk_arrow(arrow, tree).expect("construct arrow type");
        let too_large = env.mk_arrow(type0, tree).expect("construct arrow type");
        let alias = env.intern_name("Alias");
        env.check_decl(Decl::Def {
            name: alias, level_params: &[], ty: type0, value: tree, is_theorem: false,
        }).expect("check fixture declaration");
        let hidden = env.mk_const(alias, &[]);
        let hidden_arrow = env.mk_arrow(hidden, tree).expect("construct arrow type");
        let hidden_negative = env.mk_arrow(hidden_arrow, tree).expect("construct arrow type");
        let u = env.intern_name("u");
        let extra_levels = [u];
        let empty: &[NameId] = &[];
        for (name, ctor_idx, num_params, num_fields, level_params, ty) in [
            (rogue, 0, 0, 0, empty, tree),
            (ctor, 1, 0, 0, empty, tree),
            (ctor, 0, 1, 0, empty, tree),
            (ctor, 0, 0, 1, empty, tree),
            (ctor, 0, 0, 0, &extra_levels[..], tree),
            (ctor, 0, 0, 0, empty, prop),
            (ctor, 0, 0, 0, empty, arrow),
            (ctor, 0, 0, 1, empty, negative),
            (ctor, 0, 0, 1, empty, hidden_negative),
            (ctor, 0, 0, 1, empty, too_large),
        ] {
            assert_eq!(
                env.check_decl(Decl::Ctor {
                    name, ind_name: ind, ctor_idx, num_params, num_fields, level_params, ty,
                }),
                Err(KernelError::InvalidInductive(ind))
            );
        }
        env.check_decl(Decl::Ctor {
            name: ctor, ind_name: ind, ctor_idx: 0, num_params: 0, num_fields: 1,
            level_params: &[], ty: arrow,
        }).expect("check fixture declaration");
    }

    #[test]
    fn ctor_must_preserve_inductive_parameters_and_universes() {
        let mut env = KernelEnv::new_in(alloc());
        let ind = env.intern_name("Tagged");
        let ctor = env.intern_name("Tagged.mk");
        let u = env.intern_name("u");
        let level = env.mk_level_param(u);
        let zero = env.level_zero();
        let type0 = env.mk_type0();
        let prop = env.mk_prop();
        let ty = env.mk_arrow(type0, type0).expect("construct arrow type");
        env.check_decl(Decl::Inductive {
            name: ind, level_params: &[u], num_params: 1, ty, ctors: &[ctor],
        }).expect("check fixture declaration");
        let tagged = env.mk_const(ind, &[level]);
        let other = env.mk_const(ind, &[zero]);
        let b0 = env.mk_bvar(0);
        let wrong_arg = env.mk_app(tagged, prop);
        let wrong_level = env.mk_app(other, b0);
        let b1 = env.mk_bvar(1);
        let result = env.mk_app(tagged, b1);
        let wrong_field = env.mk_forall(wrong_level, result);
        let wrong_field_ty = env.mk_forall(type0, wrong_field);
        assert_eq!(
            env.check_decl(Decl::Ctor {
                name: ctor, ind_name: ind, ctor_idx: 0, num_params: 1, num_fields: 1,
                level_params: &[u], ty: wrong_field_ty,
            }),
            Err(KernelError::InvalidInductive(ind))
        );
        for ty in [
            env.mk_forall(prop, wrong_arg),
            env.mk_forall(type0, wrong_arg),
            env.mk_forall(type0, wrong_level),
        ] {
            assert_eq!(
                env.check_decl(Decl::Ctor {
                    name: ctor, ind_name: ind, ctor_idx: 0, num_params: 1, num_fields: 0,
                    level_params: &[u], ty,
                }),
                Err(KernelError::InvalidInductive(ind))
            );
        }
    }
}
