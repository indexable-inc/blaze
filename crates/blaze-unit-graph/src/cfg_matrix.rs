//! SAT/cube-subsumption all-`cfg` matrix planner (`blaze-unit-graph::cfg_matrix`).
//!
//! Given a crate's extracted `#[cfg(...)]` atoms and predicates (`target_os`, `target_arch`,
//! `test`, `feature = "..."`, `debug_assertions`, `unix`, `windows`, ...) plus Cargo feature
//! implication and mutual-exclusion constraints, runs a deterministic, fuel-bounded iterative
//! DPLL/CDCL SAT + greedy cube-packing & subsumption pass to collapse up to `2^N` raw
//! combinations into an inclusion-minimal covering set of reachable [`CfgSlice`]s while detecting
//! unsatisfiable / dead `#[cfg(...)]` branches (such as `#[cfg(all(unix, windows))]`).
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, zero external crates,
//! zero stored allocator fields (`CapVec` / `CapString` + `using alloc: Alloc<'_>` + `DropWith`).

#![blaze::sans_io]
#![forbid(unsafe_code)]

use core::cmp::Ordering;
use core::fmt;
use core::num::TryFromIntError;

use blaze_cond::Atom;
use blaze_cond::cfg::{self, Op};
use blaze_own::cap::{String as CapString, Vec as CapVec};
use blaze_own::{Alloc, AllocFailure, Arena, DropWith, Erased, Inline, LinearGuard, Refused};

/// Hard cap on distinct boolean variables (base atoms + Tseitin auxiliaries) per planning call.
pub const MAX_VARS: usize = 4_096;

/// Hard cap on learned conflict clauses per SAT query so memory stays strictly bounded.
const MAX_LEARNED_CLAUSES: usize = 4_096;

/// Stack-arena bytes for the ops and decoded strings of one `blaze_cond::cfg::parse_cfg` call.
const CFG_PARSE_ARENA_BYTES: usize = 32_768;

/// Sentinel clause index indicating a decision literal (no antecedent clause).
const NO_REASON: u32 = u32::MAX;

/// A borrowed cfg atom specification (`name` or `name = "value"`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct CfgAtomSpec<'s> {
    pub name: &'s str,
    pub value: Option<&'s str>,
}

impl<'s> CfgAtomSpec<'s> {
    #[inline]
    pub const fn flag(name: &'s str) -> Self {
        Self { name, value: None }
    }

    #[inline]
    pub const fn pair(name: &'s str, value: &'s str) -> Self {
        Self { name, value: Some(value) }
    }

    #[inline]
    pub const fn feature(name: &'s str) -> Self {
        Self::pair("feature", name)
    }

    #[inline]
    pub const fn target_os(os: &'s str) -> Self {
        Self::pair("target_os", os)
    }

    #[inline]
    pub const fn target_arch(arch: &'s str) -> Self {
        Self::pair("target_arch", arch)
    }

    #[inline]
    pub const fn target_family(family: &'s str) -> Self {
        Self::pair("target_family", family)
    }

    #[inline]
    pub const fn test() -> Self {
        Self::flag("test")
    }

    #[inline]
    pub const fn debug_assertions() -> Self {
        Self::flag("debug_assertions")
    }

    #[inline]
    pub const fn unix() -> Self {
        Self::flag("unix")
    }

    #[inline]
    pub const fn windows() -> Self {
        Self::flag("windows")
    }

    #[inline]
    const fn from_cond_atom(atom: Atom<'s>) -> Self {
        Self { name: atom.name, value: atom.value }
    }
}

/// Directed logical implication constraint: `antecedent => consequent` (`!antecedent || consequent`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CfgImplication<'s> {
    pub antecedent: CfgAtomSpec<'s>,
    pub consequent: CfgAtomSpec<'s>,
}

impl<'s> CfgImplication<'s> {
    #[inline]
    pub const fn new(antecedent: CfgAtomSpec<'s>, consequent: CfgAtomSpec<'s>) -> Self {
        Self { antecedent, consequent }
    }
}

/// Logical constraints and extracted `#[cfg(...)]` branches for [`plan_cfg_matrix`].
#[derive(Clone, Copy, Debug)]
pub struct CfgConstraints<'s> {
    /// Cargo feature / target implications (`feature_a => feature_b`, etc.).
    pub implications: &'s [CfgImplication<'s>],
    /// Groups where **exactly one** atom must hold (e.g. `target_os ∈ {linux, macos, windows}`).
    pub exactly_one: &'s [&'s [CfgAtomSpec<'s>]],
    /// Groups where **at most one** atom may hold (e.g. mutually exclusive features).
    pub at_most_one: &'s [&'s [CfgAtomSpec<'s>]],
    /// Extracted `#[cfg(...)]` predicate expressions in the crate (e.g. `"all(unix, windows)"`).
    pub branches: &'s [&'s str],
    /// Enforce single-valued target properties and OS implications for
    /// `unix` and `windows`. A target may belong to multiple families.
    pub auto_platform_axioms: bool,
}

impl<'s> CfgConstraints<'s> {
    /// Empty constraints with standard Rust target platform axioms enabled.
    pub const EMPTY: Self = Self {
        implications: &[],
        exactly_one: &[],
        at_most_one: &[],
        branches: &[],
        auto_platform_axioms: true,
    };
}

/// Owned zero-stored-allocator cfg atom (`name` or `name = "value"`).
pub struct OwnedCfgAtom {
    pub name: CapString,
    pub value: Option<CapString>,
}

impl OwnedCfgAtom {
    fn try_from_spec(spec: CfgAtomSpec<'_>) -> Result<Self, CfgMatrixError>
    using alloc: Alloc<'_>
    {
        let name = CapString::try_from_str(spec.name)?;
        let name_guard = LinearGuard::new(name, move |s: CapString| s.drop_with(alloc));
        let value = match spec.value {
            Some(v) => Some(CapString::try_from_str(v)?),
            None => None,
        };
        Ok(Self { name: LinearGuard::dismiss(name_guard), value })
    }

    #[inline]
    pub fn as_spec(&self) -> CfgAtomSpec<'_> {
        CfgAtomSpec {
            name: self.name.as_str(),
            value: self.value.as_ref().map(CapString::as_str),
        }
    }
}

impl PartialEq for OwnedCfgAtom {
    fn eq(&self, other: &Self) -> bool {
        self.as_spec() == other.as_spec()
    }
}

impl Eq for OwnedCfgAtom {}

impl PartialOrd for OwnedCfgAtom {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for OwnedCfgAtom {
    fn cmp(&self, other: &Self) -> Ordering {
        self.as_spec().cmp(&other.as_spec())
    }
}

impl fmt::Debug for OwnedCfgAtom {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.value {
            Some(v) => write!(f, "{} = {:?}", self.name.as_str(), v.as_str()),
            None => f.write_str(self.name.as_str()),
        }
    }
}

impl DropWith<Alloc<'_>> for OwnedCfgAtom {
    fn drop_with(self, alloc: Alloc<'_>) {
        let Self { name, value } = self;
        let _val_guard = LinearGuard::new(value, move |v: Option<CapString>| v.drop_with(alloc));
        name.drop_with(alloc);
    }
}

/// One concrete, SAT-verified reachable `cfg` configuration in the covering matrix.
pub struct CfgSlice {
    /// Active (`true`) cfg atoms in this slice, sorted canonically by `(name, value)`.
    pub atoms: CapVec<OwnedCfgAtom>,
    /// Indices into `constraints.branches` satisfied by this slice, sorted ascending.
    pub covered_branches: CapVec<u32>,
}

impl CfgSlice {
    /// Returns `true` iff `spec` is active in this slice.
    pub fn has_atom(&self, spec: CfgAtomSpec<'_>) -> bool {
        atom_position(self.atoms.as_slice(), spec).is_ok()
    }

    /// Evaluates an arbitrary Rust `#[cfg(...)]` predicate string against this concrete slice.
    pub fn satisfies(&self, cfg_expr: &str) -> Result<bool, CfgMatrixError> {
        holds(cfg_expr, |atom| self.has_atom(CfgAtomSpec::from_cond_atom(atom)))
            .map_err(|error| CfgMatrixError::ParseCfg { branch_index: 0, error })
    }
}

/// Concrete platforms and planned slices must accept the same escaped cfg values.
pub(crate) fn holds(cfg_expr: &str, has: impl for<'s> Fn(Atom<'s>) -> bool) -> Result<bool, blaze_cond::ParseError> {
    let error = match cfg::holds(cfg_expr, &has) {
        Ok(value) => return Ok(value),
        Err(error @ blaze_cond::ParseError::NeedsArena { .. }) => error,
        Err(error) => return Err(error),
    };

    // A decoded atom over 16 KiB leaves room for fewer than 1024 ops in the planner's arena.
    let parse_buf = Inline::<CFG_PARSE_ARENA_BYTES>::new();
    let erased = Erased::new(&parse_buf);
    let ops = cfg::parse_cfg(Arena::of_frame(&erased), cfg_expr)?.ops;
    let malformed = blaze_cond::ParseError::Unexpected { at: cfg_expr.len() };
    let mut stack = blaze_own::FixedVec::<bool, 1024>::new();
    for &op in ops {
        let value = match op {
            Op::True => true,
            Op::False => false,
            Op::Atom(atom) => has(atom),
            Op::Not => !stack.pop().ok_or(malformed)?,
            Op::All(n) => {
                let mut all = true;
                for _ in 0..n {
                    all &= stack.pop().ok_or(malformed)?;
                }
                all
            }
            Op::Any(n) => {
                let mut any = false;
                for _ in 0..n {
                    any |= stack.pop().ok_or(malformed)?;
                }
                any
            }
        };
        if stack.try_push(value).is_err() {
            return Err(error);
        }
    }
    let [value] = stack.as_slice() else { return Err(malformed) };
    Ok(*value)
}

impl PartialEq for CfgSlice {
    fn eq(&self, other: &Self) -> bool {
        self.atoms.as_slice() == other.atoms.as_slice()
            && self.covered_branches.as_slice() == other.covered_branches.as_slice()
    }
}

impl Eq for CfgSlice {}

impl fmt::Debug for CfgSlice {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CfgSlice")
            .field("atoms", &self.atoms.as_slice())
            .field("covered_branches", &self.covered_branches.as_slice())
            .finish()
    }
}

impl DropWith<Alloc<'_>> for CfgSlice {
    fn drop_with(self, alloc: Alloc<'_>) {
        let Self { atoms, covered_branches } = self;
        let _br_guard = LinearGuard::new(covered_branches, move |v: CapVec<u32>| v.drop_with(alloc));
        atoms.drop_with_alloc_elems(alloc);
    }
}

/// A `#[cfg(...)]` branch proven unsatisfiable (dead) under the crate's constraints.
pub struct UnreachableCfg {
    /// Index into `constraints.branches`.
    pub branch_index: u32,
    /// Original `#[cfg(...)]` predicate text.
    pub expr: CapString,
}

impl PartialEq for UnreachableCfg {
    fn eq(&self, other: &Self) -> bool {
        self.branch_index == other.branch_index && self.expr.as_str() == other.expr.as_str()
    }
}

impl Eq for UnreachableCfg {}

impl fmt::Debug for UnreachableCfg {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("UnreachableCfg")
            .field("branch_index", &self.branch_index)
            .field("expr", &self.expr.as_str())
            .finish()
    }
}

impl DropWith<Alloc<'_>> for UnreachableCfg {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.expr.drop_with(alloc);
    }
}

/// Planned minimal covering set of reachable `cfg` slices plus detected dead `#[cfg(...)]` arms.
pub struct CfgMatrixPlan {
    /// Reachable covering `cfg` slices in deterministic canonical order.
    pub slices: CapVec<CfgSlice>,
    /// Unsatisfiable `#[cfg(...)]` branches detected by the SAT solver, in source order.
    pub unreachable_cfgs: CapVec<UnreachableCfg>,
    /// Number of raw `2^N` combinations pruned (`2^N - slices.len()`, saturating).
    pub pruned_count: u64,
}

impl CfgMatrixPlan {
    /// Releases all allocations owned by this plan using the ambient `alloc` capability.
    pub fn free(self)
    using alloc: Alloc<'_>
    {
        self.drop_with(alloc);
    }

    /// Returns `true` iff branch `branch_index` is covered by at least one slice in `self.slices`.
    pub fn covers_branch(&self, branch_index: u32) -> bool {
        self.slices
            .as_slice()
            .iter()
            .any(|s| s.covered_branches.as_slice().binary_search(&branch_index).is_ok())
    }
}

impl PartialEq for CfgMatrixPlan {
    fn eq(&self, other: &Self) -> bool {
        self.slices.as_slice() == other.slices.as_slice()
            && self.unreachable_cfgs.as_slice() == other.unreachable_cfgs.as_slice()
            && self.pruned_count == other.pruned_count
    }
}

impl Eq for CfgMatrixPlan {}

impl fmt::Debug for CfgMatrixPlan {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CfgMatrixPlan")
            .field("slices", &self.slices.as_slice())
            .field("unreachable_cfgs", &self.unreachable_cfgs.as_slice())
            .field("pruned_count", &self.pruned_count)
            .finish()
    }
}

impl DropWith<Alloc<'_>> for CfgMatrixPlan {
    fn drop_with(self, alloc: Alloc<'_>) {
        let Self { slices, unreachable_cfgs, pruned_count: _ } = self;
        let _u_guard = LinearGuard::new(unreachable_cfgs, move |u: CapVec<UnreachableCfg>| {
            u.drop_with_alloc_elems(alloc);
        });
        slices.drop_with_alloc_elems(alloc);
    }
}

/// Typed failure returned by [`plan_cfg_matrix`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CfgMatrixError {
    /// A `#[cfg(...)]` predicate string failed to parse.
    ParseCfg { branch_index: usize, error: blaze_cond::ParseError },
    /// Deterministic solver `fuel` reached zero before planning finished.
    FuelExhausted,
    /// Number of boolean variables (atoms + Tseitin auxiliaries) exceeded [`MAX_VARS`].
    TooManyVars { count: usize },
    /// The constraints themselves are unsatisfiable (no valid `cfg` configuration exists at all).
    UnsatisfiableConstraints,
    /// Learned-clause storage cap reached before SAT completed.
    ClauseLimitExceeded,
    /// Internal SAT solver invariant violation (defensive; never silently returns `Unsat` or skips coverage).
    SolverInvariant,
    /// General allocation refusal retained for existing callers. Planning
    /// reports the specific cause through `Allocation`.
    AllocFailed,
    /// Allocation with its exact capacity or layout refusal.
    Allocation(AllocFailure),
    /// A SAT or branch index cannot be represented by its storage type.
    IndexOverflow(TryFromIntError),
    /// A parsed atom is absent from the canonical universe.
    MissingAtom { insertion_index: usize },
}

impl From<AllocFailure> for CfgMatrixError {
    fn from(error: AllocFailure) -> Self {
        Self::Allocation(error)
    }
}

// Only copyable solver values may be discarded here. Owned atoms and slices
// must still release the returned value with their allocation grant.
impl<T: Copy> From<Refused<T>> for CfgMatrixError {
    fn from(refused: Refused<T>) -> Self {
        Self::Allocation(refused.why)
    }
}

impl From<TryFromIntError> for CfgMatrixError {
    fn from(error: TryFromIntError) -> Self {
        Self::IndexOverflow(error)
    }
}

impl fmt::Display for CfgMatrixError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::ParseCfg { branch_index, error } => {
                write!(f, "cfg branch {branch_index} failed to parse: {error}")
            }
            Self::FuelExhausted => f.write_str("cfg matrix planner exhausted deterministic fuel budget"),
            Self::TooManyVars { count } => {
                write!(f, "cfg matrix planner variable count {count} exceeds limit ({MAX_VARS})")
            }
            Self::UnsatisfiableConstraints => {
                f.write_str("cfg matrix constraints are globally unsatisfiable (no valid configuration exists)")
            }
            Self::ClauseLimitExceeded => {
                write!(f, "cfg matrix planner exceeded learned-clause limit ({MAX_LEARNED_CLAUSES})")
            }
            Self::SolverInvariant => {
                f.write_str("cfg matrix planner hit an internal SAT invariant violation")
            }
            Self::Allocation(error) => write!(f, "cfg matrix planner allocation failed: {error}"),
            Self::IndexOverflow(error) => write!(f, "cfg matrix index out of range: {error}"),
            Self::MissingAtom { insertion_index } => write!(f, "cfg atom missing at universe index {insertion_index}"),
            Self::AllocFailed => f.write_str("cfg matrix planner allocator refused growth"),
        }
    }
}

impl core::error::Error for CfgMatrixError {}

// ============================================================================
// Compact CNF + Iterative DPLL/CDCL SAT Solver (Fuel-Bounded, 0 Recursion)
// ============================================================================

/// Boolean literal encoded as `(var << 1) | neg`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
struct Lit(u32);

#[inline]
fn idx(v: u32) -> Result<usize, CfgMatrixError> {
    usize::try_from(v).map_err(CfgMatrixError::IndexOverflow)
}

fn clause<'a>(lits: &'a [Lit], offs: &[u32], ci: usize) -> Result<&'a [Lit], CfgMatrixError> {
    let Some([start, end, ..]) = offs.get(ci..) else {
        return Err(CfgMatrixError::SolverInvariant);
    };
    lits.get(idx(*start)?..idx(*end)?).ok_or(CfgMatrixError::SolverInvariant)
}

impl Lit {
    #[inline]
    const fn pos(var: u32) -> Self {
        Self(var << 1)
    }

    #[inline]
    const fn neg(var: u32) -> Self {
        Self((var << 1) | 1)
    }

    #[inline]
    fn var(self, limit: usize) -> Result<usize, CfgMatrixError> {
        let v = idx(self.0 >> 1)?;
        if v >= limit {
            return Err(CfgMatrixError::SolverInvariant);
        }
        Ok(v)
    }

    #[inline]
    const fn is_neg(self) -> bool {
        (self.0 & 1) != 0
    }

    #[inline]
    const fn negate(self) -> Self {
        Self(self.0 ^ 1)
    }
}

/// Flat CNF clause database (`lits[offs[c]..offs[c + 1]]`).
struct Cnf {
    num_vars: u32,
    lits: CapVec<Lit>,
    offs: CapVec<u32>,
    trivially_unsat: bool,
}

impl Cnf {
    fn try_new(num_vars: u32) -> Result<Self, CfgMatrixError>
    using alloc: Alloc<'_>
    {
        let mut offs = CapVec::new();
        if let Err(refused) = offs.try_push(0) {
            offs.free();
            return Err(CfgMatrixError::Allocation(refused.why));
        }
        Ok(Self { num_vars, lits: CapVec::new(), offs, trivially_unsat: false })
    }

    fn alloc_var(&mut self) -> Result<u32, CfgMatrixError> {
        let next = self.num_vars;
        if usize::try_from(next).unwrap_or(usize::MAX) >= MAX_VARS {
            return Err(CfgMatrixError::TooManyVars { count: MAX_VARS + 1 });
        }
        self.num_vars = next.checked_add(1).ok_or(CfgMatrixError::TooManyVars { count: MAX_VARS + 1 })?;
        Ok(next)
    }

    fn add_clause(&mut self, raw: &[Lit]) -> Result<(), CfgMatrixError>
    using alloc: Alloc<'_>
    {
        if self.trivially_unsat {
            return Ok(());
        }
        if raw.is_empty() {
            self.trivially_unsat = true;
            return Ok(());
        }
        let mut tmp = LinearGuard::new(CapVec::<Lit>::new(), move |v: CapVec<Lit>| v.drop_with(alloc));
        for &l in raw {
            tmp.try_push(l)?;
        }
        tmp.as_mut_slice().sort_unstable();
        tmp.dedup();
        // Opposite polarities of one variable are consecutive in literal order.
        for pair in tmp.as_slice().windows(2) {
            if let [a, b] = pair {
                if a.negate() == *b {
                    return Ok(());
                }
            }
        }
        for &l in tmp.as_slice() {
            self.lits.try_push(l)?;
        }
        let end = u32::try_from(self.lits.len())?;
        self.offs.try_push(end)?;
        Ok(())
    }

    /// Adds pairwise (for `<= 8`) or Sinz sequential-counter (for `> 8`) at-most-one constraints.
    fn add_at_most_one(&mut self, vars: &[u32]) -> Result<(), CfgMatrixError>
    using alloc: Alloc<'_>
    {
        let n = vars.len();
        if n <= 1 {
            return Ok(());
        }
        if n <= 8 {
            let mut rest = vars;
            while let Some((&first, tail)) = rest.split_first() {
                rest = tail;
                for &other in tail {
                    self.add_clause(&[Lit::neg(first), Lit::neg(other)])?;
                }
            }
            return Ok(());
        }
        // Sinz sequential counter: O(n) clauses and n-1 auxiliary variables.
        let [first, middle @ .., last] = vars else { return Err(CfgMatrixError::SolverInvariant) };
        let mut prev_s = self.alloc_var()?;
        self.add_clause(&[Lit::neg(*first), Lit::pos(prev_s)])?;
        for &v in middle {
            let cur_s = self.alloc_var()?;
            self.add_clause(&[Lit::neg(v), Lit::pos(cur_s)])?;
            self.add_clause(&[Lit::neg(prev_s), Lit::pos(cur_s)])?;
            self.add_clause(&[Lit::neg(v), Lit::neg(prev_s)])?;
            prev_s = cur_s;
        }
        self.add_clause(&[Lit::neg(*last), Lit::neg(prev_s)])?;
        Ok(())
    }

    fn add_exactly_one(&mut self, vars: &[u32]) -> Result<(), CfgMatrixError>
    using alloc: Alloc<'_>
    {
        if vars.is_empty() {
            self.trivially_unsat = true;
            return Ok(());
        }
        let mut alo = LinearGuard::new(CapVec::<Lit>::new(), move |v: CapVec<Lit>| v.drop_with(alloc));
        for &v in vars {
            alo.try_push(Lit::pos(v))?;
        }
        self.add_clause(alo.as_slice())?;
        self.add_at_most_one(vars)
    }
}

impl DropWith<Alloc<'_>> for Cnf {
    fn drop_with(self, alloc: Alloc<'_>) {
        let Self { num_vars: _, lits, offs, trivially_unsat: _ } = self;
        let _o = LinearGuard::new(offs, move |v: CapVec<u32>| v.drop_with(alloc));
        lits.drop_with(alloc);
    }
}

enum SatOutcome {
    Sat(CapVec<u8>),
    Unsat,
}

#[inline]
fn eval_lit(vals: &[i8], lit: Lit) -> Result<i8, CfgMatrixError> {
    let v = *vals.get(lit.var(vals.len())?).ok_or(CfgMatrixError::SolverInvariant)?;
    Ok(if lit.is_neg() { -v } else { v })
}

/// Deterministic, fuel-bounded iterative DPLL/CDCL SAT solver over `cnf` with unit `assumptions`.
fn solve_cnf(
    cnf: &Cnf,
    assumptions: &[Lit],
    fuel: &mut u64,
) -> Result<SatOutcome, CfgMatrixError>
using alloc: Alloc<'_>
{
    if cnf.trivially_unsat {
        return Ok(SatOutcome::Unsat);
    }
    let nvars = usize::try_from(cnf.num_vars)?;

    let mut lits = LinearGuard::new(CapVec::<Lit>::new(), move |v: CapVec<Lit>| v.drop_with(alloc));
    let mut offs = LinearGuard::new(CapVec::<u32>::new(), move |v: CapVec<u32>| v.drop_with(alloc));
    for &l in cnf.lits.as_slice() {
        lits.try_push(l)?;
    }
    for &o in cnf.offs.as_slice() {
        offs.try_push(o)?;
    }

    // Append assumptions as unit clauses so level-0 propagation simplifies immediately.
    for &a in assumptions {
        lits.try_push(a)?;
        let end = u32::try_from(lits.len())?;
        offs.try_push(end)?;
    }

    let mut vals = LinearGuard::new(CapVec::<i8>::new(), move |v: CapVec<i8>| v.drop_with(alloc));
    let mut levels = LinearGuard::new(CapVec::<u32>::new(), move |v: CapVec<u32>| v.drop_with(alloc));
    let mut reasons = LinearGuard::new(CapVec::<u32>::new(), move |v: CapVec<u32>| v.drop_with(alloc));
    let mut seen = LinearGuard::new(CapVec::<u8>::new(), move |v: CapVec<u8>| v.drop_with(alloc));
    for _ in 0..nvars {
        vals.try_push(0)?;
        levels.try_push(0)?;
        reasons.try_push(NO_REASON)?;
        seen.try_push(0)?;
    }

    let mut trail = LinearGuard::new(CapVec::<Lit>::new(), move |v: CapVec<Lit>| v.drop_with(alloc));
    let mut trail_lim = LinearGuard::new(CapVec::<usize>::new(), move |v: CapVec<usize>| v.drop_with(alloc));
    let mut learnt = LinearGuard::new(CapVec::<Lit>::new(), move |v: CapVec<Lit>| v.drop_with(alloc));
    let mut learned_count = 0usize;

    let mut need_propagate = true;
    let mut qhead = 0usize;
    // Variables below this cursor stay assigned until a backjump clears one.
    let mut first_free = 0usize;

    loop {
        // 1. Unit propagation (BCP) with per-clause fuel metering.
        let mut conflict: Option<u32> = None;
        while need_propagate || qhead < trail.len() {
            need_propagate = false;
            qhead = trail.len();
            let num_clauses = offs.len().saturating_sub(1);
            if *fuel == 0 {
                return Err(CfgMatrixError::FuelExhausted);
            }
            *fuel -= 1;
            for ci in 0..num_clauses {
                if *fuel == 0 {
                    return Err(CfgMatrixError::FuelExhausted);
                }
                *fuel -= 1;
                let cl = clause(lits.as_slice(), offs.as_slice(), ci)?;
                let mut satisfied = false;
                let mut unassigned = 0usize;
                let mut unit_lit = Lit(0);
                for &lit in cl {
                    let ev = eval_lit(vals.as_slice(), lit)?;
                    if ev > 0 {
                        satisfied = true;
                        break;
                    }
                    if ev == 0 {
                        unassigned += 1;
                        unit_lit = lit;
                        if unassigned > 1 {
                            break;
                        }
                    }
                }
                if satisfied {
                    continue;
                }
                if unassigned == 0 {
                    conflict = Some(u32::try_from(ci)?);
                    break;
                }
                if unassigned == 1 {
                    let cur_level = u32::try_from(trail_lim.len())?;
                    let v = unit_lit.var(nvars)?;
                    *vals.as_mut_slice().get_mut(v).ok_or(CfgMatrixError::SolverInvariant)? = if unit_lit.is_neg() { -1 } else { 1 };
                    *levels.as_mut_slice().get_mut(v).ok_or(CfgMatrixError::SolverInvariant)? = cur_level;
                    *reasons.as_mut_slice().get_mut(v).ok_or(CfgMatrixError::SolverInvariant)? =
                        u32::try_from(ci)?;
                    trail.try_push(unit_lit)?;
                }
            }
            if conflict.is_some() {
                break;
            }
        }

        // 2. Conflict analysis (1-UIP clause learning + non-chronological backjump).
        if let Some(mut confl_ci) = conflict {
            let cur_level = u32::try_from(trail_lim.len())?;
            if cur_level == 0 {
                return Ok(SatOutcome::Unsat);
            }
            if *fuel == 0 {
                return Err(CfgMatrixError::FuelExhausted);
            }
            *fuel -= 1;

            learnt.clear();
            learnt.try_push(Lit(0))?;
            let mut counter = 0usize;
            let mut pivot: Option<Lit> = None;
            let mut trail_rev = trail.as_slice().iter().rev();

            loop {
                if *fuel == 0 {
                    return Err(CfgMatrixError::FuelExhausted);
                }
                *fuel -= 1;
                for &q in clause(lits.as_slice(), offs.as_slice(), idx(confl_ci)?)? {
                    if pivot == Some(q) {
                        continue;
                    }
                    let v = q.var(nvars)?;
                    let mark = seen.as_mut_slice().get_mut(v).ok_or(CfgMatrixError::SolverInvariant)?;
                    let level = *levels.as_slice().get(v).ok_or(CfgMatrixError::SolverInvariant)?;
                    if *mark == 0 && level > 0 {
                        *mark = 1;
                        if level == cur_level {
                            counter += 1;
                        } else {
                            learnt.try_push(q)?;
                        }
                    }
                }
                // Walk backwards along trail to the next seen literal.
                let (next_lit, next_var) = loop {
                    let &lit = trail_rev.next().ok_or(CfgMatrixError::SolverInvariant)?;
                    let v = lit.var(nvars)?;
                    let mark = seen.as_mut_slice().get_mut(v).ok_or(CfgMatrixError::SolverInvariant)?;
                    if *mark != 0 {
                        *mark = 0;
                        break (lit, v);
                    }
                };
                counter = counter.checked_sub(1).ok_or(CfgMatrixError::SolverInvariant)?;
                pivot = Some(next_lit);
                if counter == 0 {
                    *learnt.as_mut_slice().first_mut().ok_or(CfgMatrixError::SolverInvariant)? = next_lit.negate();
                    break;
                }
                confl_ci = *reasons.as_slice().get(next_var).ok_or(CfgMatrixError::SolverInvariant)?;
                if confl_ci == NO_REASON {
                    return Err(CfgMatrixError::SolverInvariant);
                }
            }

            // Clear marks and find the highest remaining decision level.
            let (&asserting, remaining) = learnt.as_slice().split_first().ok_or(CfgMatrixError::SolverInvariant)?;
            let mut bt_level = 0u32;
            for &l in remaining {
                let v = l.var(nvars)?;
                *seen.as_mut_slice().get_mut(v).ok_or(CfgMatrixError::SolverInvariant)? = 0;
                bt_level = bt_level.max(*levels.as_slice().get(v).ok_or(CfgMatrixError::SolverInvariant)?);
            }

            // Backtrack trail to `bt_level`.
            let bt_usize = idx(bt_level)?;
            let keep_len = *trail_lim.as_slice().get(bt_usize).ok_or(CfgMatrixError::SolverInvariant)?;
            while trail.len() > keep_len {
                if let Some(lit) = trail.pop() {
                    let v = lit.var(nvars)?;
                    *vals.as_mut_slice().get_mut(v).ok_or(CfgMatrixError::SolverInvariant)? = 0;
                    first_free = first_free.min(v);
                    *levels.as_mut_slice().get_mut(v).ok_or(CfgMatrixError::SolverInvariant)? = 0;
                    *reasons.as_mut_slice().get_mut(v).ok_or(CfgMatrixError::SolverInvariant)? = NO_REASON;
                }
            }
            trail_lim.truncate(bt_usize);

            if learned_count >= MAX_LEARNED_CLAUSES {
                return Err(CfgMatrixError::ClauseLimitExceeded);
            }
            let reason_ci = u32::try_from(offs.len().saturating_sub(1))?;
            for &l in learnt.as_slice() {
                lits.try_push(l)?;
            }
            let end = u32::try_from(lits.len())?;
            offs.try_push(end)?;
            learned_count += 1;

            let av = asserting.var(nvars)?;
            *vals.as_mut_slice().get_mut(av).ok_or(CfgMatrixError::SolverInvariant)? = if asserting.is_neg() { -1 } else { 1 };
            *levels.as_mut_slice().get_mut(av).ok_or(CfgMatrixError::SolverInvariant)? = bt_level;
            *reasons.as_mut_slice().get_mut(av).ok_or(CfgMatrixError::SolverInvariant)? = reason_ci;
            trail.try_push(asserting)?;
            qhead = trail.len().saturating_sub(1);
            need_propagate = true;
            continue;
        }

        // 3. Deterministic decision: pick the lowest unassigned variable, defaulting to `false`
        //    so slices keep optional features minimal unless required by constraints/obligations.
        while first_free < nvars && *vals.as_slice().get(first_free).ok_or(CfgMatrixError::SolverInvariant)? != 0 {
            first_free += 1;
        }
        if first_free == nvars {
            // Complete model found!
            let mut model = LinearGuard::new(CapVec::<u8>::new(), move |v: CapVec<u8>| v.drop_with(alloc));
            for &val in vals.as_slice() {
                model.try_push(u8::from(val > 0))?;
            }
            return Ok(SatOutcome::Sat(LinearGuard::dismiss(model)));
        }
        let var = first_free;

        if *fuel == 0 {
            return Err(CfgMatrixError::FuelExhausted);
        }
        *fuel -= 1;

        trail_lim.try_push(trail.len())?;
        let new_level = u32::try_from(trail_lim.len())?;
        let decision = Lit::neg(u32::try_from(var)?);
        *vals.as_mut_slice().get_mut(var).ok_or(CfgMatrixError::SolverInvariant)? = -1;
        *levels.as_mut_slice().get_mut(var).ok_or(CfgMatrixError::SolverInvariant)? = new_level;
        *reasons.as_mut_slice().get_mut(var).ok_or(CfgMatrixError::SolverInvariant)? = NO_REASON;
        trail.try_push(decision)?;
        qhead = trail.len().saturating_sub(1);
        need_propagate = true;
    }
}

// ============================================================================
// Tseitin Encoding of `blaze_cond::cfg::Op` Predicates
// ============================================================================

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum TseitinVal {
    Const(bool),
    Lit(Lit),
}

fn parse_cfg_ops<'a>(
    arena: Arena<'a>,
    branch_index: usize,
    expr: &'a str,
) -> Result<&'a [Op<'a>], CfgMatrixError> {
    let parsed = cfg::parse_cfg(arena, expr).map_err(|error| CfgMatrixError::ParseCfg { branch_index, error })?;
    Ok(parsed.ops)
}

fn atom_position(atoms: &[OwnedCfgAtom], spec: CfgAtomSpec<'_>) -> Result<usize, usize> {
    atoms.binary_search_by(|atom| atom.as_spec().cmp(&spec))
}

// Decoded text can borrow the current branch's scratch arena, so own it before reuse.
fn push_atom(raw: &mut CapVec<Option<OwnedCfgAtom>>, spec: CfgAtomSpec<'_>) -> Result<(), CfgMatrixError>
using alloc: Alloc<'_>
{
    let atom = OwnedCfgAtom::try_from_spec(spec)?;
    if let Err(refused) = raw.try_push(Some(atom)) {
        refused.value.drop_with(alloc);
        return Err(CfgMatrixError::Allocation(refused.why));
    }
    Ok(())
}

// Variable numbers are the canonical positions after deduplication.
fn atom_var(universe: &[OwnedCfgAtom], spec: CfgAtomSpec<'_>) -> Result<u32, CfgMatrixError> {
    let index = atom_position(universe, spec).map_err(|insertion_index| CfgMatrixError::MissingAtom { insertion_index })?;
    u32::try_from(index).map_err(CfgMatrixError::IndexOverflow)
}

fn collect_group_vars(
    universe: &[OwnedCfgAtom],
    group: &[CfgAtomSpec<'_>],
    vars: &mut CapVec<u32>,
) -> Result<(), CfgMatrixError>
using alloc: Alloc<'_>
{
    vars.clear();
    for &spec in group {
        let var = atom_var(universe, spec)?;
        vars.try_push(var)?;
    }
    vars.as_mut_slice().sort_unstable();
    vars.dedup();
    Ok(())
}

fn encode_cfg_expr(
    ops: &[Op<'_>],
    universe: &[OwnedCfgAtom],
    cnf: &mut Cnf,
) -> Result<TseitinVal, CfgMatrixError>
using alloc: Alloc<'_>
{
    let mut stack = LinearGuard::new(CapVec::<TseitinVal>::new(), move |v: CapVec<TseitinVal>| v.drop_with(alloc));
    let mut operand_lits = LinearGuard::new(CapVec::<Lit>::new(), move |v: CapVec<Lit>| v.drop_with(alloc));
    let mut clause_buf = LinearGuard::new(CapVec::<Lit>::new(), move |v: CapVec<Lit>| v.drop_with(alloc));

    for &op in ops {
        match op {
            Op::True => {
                stack.try_push(TseitinVal::Const(true))?;
            }
            Op::False => {
                stack.try_push(TseitinVal::Const(false))?;
            }
            Op::Atom(atom) => {
                let spec = CfgAtomSpec::from_cond_atom(atom);
                let val = TseitinVal::Lit(Lit::pos(atom_var(universe, spec)?));
                stack.try_push(val)?;
            }
            Op::Not => {
                let top = stack.pop().ok_or(CfgMatrixError::SolverInvariant)?;
                let neg = match top {
                    TseitinVal::Const(b) => TseitinVal::Const(!b),
                    TseitinVal::Lit(l) => TseitinVal::Lit(l.negate()),
                };
                stack.try_push(neg)?;
            }
            Op::All(count) => {
                let n = idx(count)?;
                let base = stack.len().checked_sub(n).ok_or(CfgMatrixError::SolverInvariant)?;
                operand_lits.clear();
                let mut any_false = false;
                for &item in stack.as_slice().get(base..).ok_or(CfgMatrixError::SolverInvariant)? {
                    match item {
                        TseitinVal::Const(false) => any_false = true,
                        TseitinVal::Const(true) => {}
                        TseitinVal::Lit(l) => {
                            operand_lits.try_push(l)?;
                        }
                    }
                }
                stack.truncate(base);
                let out = if any_false {
                    TseitinVal::Const(false)
                } else if operand_lits.is_empty() {
                    TseitinVal::Const(true)
                } else if let [only] = operand_lits.as_slice() {
                    TseitinVal::Lit(*only)
                } else {
                    let z = cnf.alloc_var()?;
                    clause_buf.clear();
                    for &l in operand_lits.as_slice() {
                        cnf.add_clause(&[Lit::neg(z), l])?;
                        clause_buf.try_push(l.negate())?;
                    }
                    clause_buf.try_push(Lit::pos(z))?;
                    cnf.add_clause(clause_buf.as_slice())?;
                    TseitinVal::Lit(Lit::pos(z))
                };
                stack.try_push(out)?;
            }
            Op::Any(count) => {
                let n = idx(count)?;
                let base = stack.len().checked_sub(n).ok_or(CfgMatrixError::SolverInvariant)?;
                operand_lits.clear();
                let mut any_true = false;
                for &item in stack.as_slice().get(base..).ok_or(CfgMatrixError::SolverInvariant)? {
                    match item {
                        TseitinVal::Const(true) => any_true = true,
                        TseitinVal::Const(false) => {}
                        TseitinVal::Lit(l) => {
                            operand_lits.try_push(l)?;
                        }
                    }
                }
                stack.truncate(base);
                let out = if any_true {
                    TseitinVal::Const(true)
                } else if operand_lits.is_empty() {
                    TseitinVal::Const(false)
                } else if let [only] = operand_lits.as_slice() {
                    TseitinVal::Lit(*only)
                } else {
                    let z = cnf.alloc_var()?;
                    clause_buf.clear();
                    clause_buf.try_push(Lit::neg(z))?;
                    for &l in operand_lits.as_slice() {
                        cnf.add_clause(&[l.negate(), Lit::pos(z)])?;
                        clause_buf.try_push(l)?;
                    }
                    cnf.add_clause(clause_buf.as_slice())?;
                    TseitinVal::Lit(Lit::pos(z))
                };
                stack.try_push(out)?;
            }
        }
    }

    let [value] = stack.as_slice() else { return Err(CfgMatrixError::SolverInvariant) };
    Ok(*value)
}

// ============================================================================
// Standard Platform Axioms & Covering Matrix Planner
// ============================================================================

fn is_unix_target_os(os: &str) -> bool {
    matches!(
        os,
        "linux"
            | "macos"
            | "freebsd"
            | "netbsd"
            | "openbsd"
            | "dragonfly"
            | "ios"
            | "android"
            | "emscripten"
            | "solaris"
            | "illumos"
            | "redox"
            | "tvos"
            | "watchos"
            | "visionos"
            | "haiku"
            | "hurd"
    )
}

fn add_standard_platform_axioms(
    universe: &[OwnedCfgAtom],
    cnf: &mut Cnf,
) -> Result<(), CfgMatrixError>
using alloc: Alloc<'_>
{
    let mut os_vars = LinearGuard::new(CapVec::<u32>::new(), move |v: CapVec<u32>| v.drop_with(alloc));
    let mut group = LinearGuard::new(CapVec::<u32>::new(), move |v: CapVec<u32>| v.drop_with(alloc));
    let mut property = None;
    let mut unix_family = None;
    let mut windows_family = None;
    let mut unix_var: Option<u32> = None;
    let mut windows_var: Option<u32> = None;

    for (idx, atom) in universe.iter().enumerate() {
        let spec = atom.as_spec();
        let v = u32::try_from(idx)?;
        match (spec.name, spec.value) {
            ("target_os", Some(_)) => os_vars.try_push(v)?,
            ("target_arch" | "target_endian" | "target_pointer_width" | "target_vendor" | "target_env" | "target_abi", Some(_)) => {
                // The universe is sorted by name, then value.
                if property != Some(spec.name) {
                    cnf.add_at_most_one(group.as_slice())?;
                    group.clear();
                    property = Some(spec.name);
                }
                group.try_push(v)?;
            }
            ("target_family", Some("unix")) => unix_family = Some(v),
            ("target_family", Some("windows")) => windows_family = Some(v),
            ("unix", None) => unix_var = Some(v),
            ("windows", None) => windows_var = Some(v),
            (_, Some(_) | None) => {}
        }
    }

    // Observed values of each single-valued target property are mutually exclusive; an
    // exhaustive domain requiring exactly-one is stated explicitly via `constraints.exactly_one`
    // so partial subsets (e.g. only mentioning `linux` and `macos`) never falsely make
    // `not(any(target_os = "linux", target_os = "macos"))` dead. `target_family` is multi-valued
    // in Rust (e.g. Emscripten has both `unix` and `wasm`) so it is never mutually excluded here.
    cnf.add_at_most_one(os_vars.as_slice())?;
    cnf.add_at_most_one(group.as_slice())?;
    // A family predicate can be the only spelling present. Use it as the
    // representative in that case, so OS implications and exclusion still apply.
    for (flag, family) in [(unix_var, unix_family), (windows_var, windows_family)] {
        if let (Some(var), Some(fv)) = (flag, family) {
            cnf.add_clause(&[Lit::neg(fv), Lit::pos(var)])?;
            cnf.add_clause(&[Lit::neg(var), Lit::pos(fv)])?;
        }
    }
    let unix_var = unix_var.or(unix_family);
    let windows_var = windows_var.or(windows_family);
    if let (Some(u), Some(w)) = (unix_var, windows_var) {
        cnf.add_clause(&[Lit::neg(u), Lit::neg(w)])?;
    }

    // Couple `target_os = "..."` with `unix` / `windows` flags whenever present.
    for &ov in os_vars.as_slice() {
        let os_val = universe.get(idx(ov)?).ok_or(CfgMatrixError::SolverInvariant)?.as_spec().value.ok_or(CfgMatrixError::SolverInvariant)?;
        if is_unix_target_os(os_val) {
            if let Some(u) = unix_var {
                cnf.add_clause(&[Lit::neg(ov), Lit::pos(u)])?;
            }
            if let Some(w) = windows_var {
                cnf.add_clause(&[Lit::neg(ov), Lit::neg(w)])?;
            }
        } else if os_val == "windows" {
            if let Some(w) = windows_var {
                cnf.add_clause(&[Lit::neg(ov), Lit::pos(w)])?;
            }
            if let Some(u) = unix_var {
                cnf.add_clause(&[Lit::neg(ov), Lit::neg(u)])?;
            }
        }
    }

    Ok(())
}

/// Plans the minimal covering set of reachable [`CfgSlice`]s for a crate's extracted `#[cfg(...)]`
/// atoms, feature/target constraints, and predicate branches, bounded by deterministic `fuel`.
///
/// - Never emits impossible combinations (e.g. `target_os = "linux"` AND `target_os = "windows"`).
/// - Guarantees every reachable `#[cfg(...)]` branch in `constraints.branches` and every reachable
///   polarity of `atoms` is covered by at least one returned [`CfgSlice`].
/// - Detects and reports unsatisfiable `#[cfg(...)]` arms (e.g. `all(unix, windows)`) in
///   [`CfgMatrixPlan::unreachable_cfgs`].
/// - 100% deterministic across runs with zero wall-clock timeouts.
pub fn plan_cfg_matrix(
    atoms: &[CfgAtomSpec<'_>],
    constraints: &CfgConstraints<'_>,
    mut fuel: u64,
) -> Result<CfgMatrixPlan, CfgMatrixError>
using alloc: Alloc<'_>
{
    // 1. Collect canonical sorted deduplicated atom universe from all inputs and branches.
    let mut universe = LinearGuard::new(
        CapVec::<OwnedCfgAtom>::new(),
        move |v: CapVec<OwnedCfgAtom>| v.drop_with_alloc_elems(alloc),
    );
    {
        let mut raw = LinearGuard::new(
            CapVec::<Option<OwnedCfgAtom>>::new(),
            move |v: CapVec<Option<OwnedCfgAtom>>| v.drop_with_alloc_elems(alloc),
        );
        for &a in atoms {
            push_atom(&mut raw, a)?;
        }
        for imp in constraints.implications {
            push_atom(&mut raw, imp.antecedent)?;
            push_atom(&mut raw, imp.consequent)?;
        }
        for group in constraints.exactly_one.iter().chain(constraints.at_most_one) {
            for &a in *group {
                push_atom(&mut raw, a)?;
            }
        }
        for (branch_index, &expr) in constraints.branches.iter().enumerate() {
            let parse_buf = Inline::<CFG_PARSE_ARENA_BYTES>::new();
            let erased = Erased::new(&parse_buf);
            let arena = Arena::of_frame(&erased);
            let ops = parse_cfg_ops(arena, branch_index, expr)?;
            for &op in ops {
                if let Op::Atom(atom) = op {
                    push_atom(&mut raw, CfgAtomSpec::from_cond_atom(atom))?;
                }
            }
        }

        // Sort indices by OwnedCfgAtom's spec order. Each take leaves a vacant
        // slot so the guard owns exactly the atoms still awaiting transfer.
        let mut order = LinearGuard::new(CapVec::<usize>::new(), move |v: CapVec<usize>| v.drop_with(alloc));
        order.try_extend_from_iter(0..raw.len())?;
        order.as_mut_slice().sort_unstable_by(|&a, &b| raw.as_slice().get(a).cmp(&raw.as_slice().get(b)));
        for &index in order.as_slice() {
            let slot = raw.as_mut_slice().get_mut(index).ok_or(CfgMatrixError::SolverInvariant)?;
            let Some(atom) = blaze_own::take_option(slot) else {
                return Err(CfgMatrixError::SolverInvariant);
            };
            if universe.as_slice().last() == Some(&atom) {
                atom.drop_with(alloc);
            } else if let Err(refused) = universe.try_push(atom) {
                refused.value.drop_with(alloc);
                return Err(CfgMatrixError::Allocation(refused.why));
            }
        }
    }
    if universe.len() > MAX_VARS {
        return Err(CfgMatrixError::TooManyVars { count: universe.len() });
    }

    let base_var_count = universe.len();
    let base_vars_u32 = u32::try_from(base_var_count)?;

    // 2. Build base CNF from constraints + optional standard Rust platform axioms.
    let mut cnf = LinearGuard::new(Cnf::try_new(base_vars_u32)?, move |c: Cnf| c.drop_with(alloc));

    if constraints.auto_platform_axioms {
        add_standard_platform_axioms(universe.as_slice(), &mut cnf)?;
    }
    for imp in constraints.implications {
        let a = atom_var(universe.as_slice(), imp.antecedent)?;
        let b = atom_var(universe.as_slice(), imp.consequent)?;
        cnf.add_clause(&[Lit::neg(a), Lit::pos(b)])?;
    }
    let mut group_vars = LinearGuard::new(CapVec::<u32>::new(), move |v: CapVec<u32>| v.drop_with(alloc));
    for group in constraints.exactly_one {
        collect_group_vars(universe.as_slice(), group, &mut group_vars)?;
        cnf.add_exactly_one(group_vars.as_slice())?;
    }
    for group in constraints.at_most_one {
        collect_group_vars(universe.as_slice(), group, &mut group_vars)?;
        cnf.add_at_most_one(group_vars.as_slice())?;
    }

    // Verify base constraints themselves are satisfiable (unless empty universe & empty constraints).
    let base_model = match solve_cnf(&cnf, &[], &mut fuel)? {
        SatOutcome::Sat(model) => LinearGuard::new(model, move |m: CapVec<u8>| m.drop_with(alloc)),
        SatOutcome::Unsat => return Err(CfgMatrixError::UnsatisfiableConstraints),
    };

    // 3. Tseitin-encode every `#[cfg(...)]` branch and classify reachable vs unreachable.
    let mut branch_vals = LinearGuard::new(
        CapVec::<TseitinVal>::new(),
        move |v: CapVec<TseitinVal>| v.drop_with(alloc),
    );
    let mut unreachable_cfgs = LinearGuard::new(
        CapVec::<UnreachableCfg>::new(),
        move |v: CapVec<UnreachableCfg>| v.drop_with_alloc_elems(alloc),
    );
    let mut obligations = LinearGuard::new(
        CapVec::<Lit>::new(),
        move |v: CapVec<Lit>| v.drop_with(alloc),
    );

    for (branch_index, &expr) in constraints.branches.iter().enumerate() {
        let parse_buf = Inline::<CFG_PARSE_ARENA_BYTES>::new();
        let erased = Erased::new(&parse_buf);
        let arena = Arena::of_frame(&erased);
        let ops = parse_cfg_ops(arena, branch_index, expr)?;
        let tval = encode_cfg_expr(ops, universe.as_slice(), &mut cnf)?;
        let branch_u32 = u32::try_from(branch_index)?;
        let reachable = match tval {
            TseitinVal::Const(true) => true,
            TseitinVal::Const(false) => false,
            TseitinVal::Lit(lit) => match solve_cnf(&cnf, &[lit], &mut fuel)? {
                SatOutcome::Sat(m) => {
                    m.drop_with(alloc);
                    true
                }
                SatOutcome::Unsat => false,
            },
        };
        // The default model predates Tseitin variables. Never evaluate a
        // proven-dead negated auxiliary as though its missing value were false.
        let proven = if reachable { tval } else { TseitinVal::Const(false) };
        branch_vals.try_push(proven)?;
        if !reachable {
            let owned_expr = CapString::try_from_str(expr)?;
            let dead = UnreachableCfg { branch_index: branch_u32, expr: owned_expr };
            if let Err(refused) = unreachable_cfgs.try_push(dead) {
                refused.value.drop_with(alloc);
                return Err(CfgMatrixError::Allocation(refused.why));
            }
        } else if let TseitinVal::Lit(lit) = tval {
            obligations.try_push(lit)?;
        }
    }

    // 4. Add reachable positive & negative polarity obligations for every input atom so the
    //    resulting slices cover every reachable state of every extracted cfg atom.
    collect_group_vars(universe.as_slice(), atoms, &mut group_vars)?;
    for &v in group_vars.as_slice() {
        for lit in [Lit::pos(v), Lit::neg(v)] {
            if let SatOutcome::Sat(m) = solve_cnf(&cnf, &[lit], &mut fuel)? {
                m.drop_with(alloc);
                // Input atoms were deduplicated above. Each polarity occurs once.
                obligations.try_push(lit)?;
            }
        }
    }

    // 5. Greedy SAT-guided maximal cube packing: pack as many compatible uncovered obligations
    //    as possible into each reachable slice!
    let ob_count = obligations.len();
    let mut covered = LinearGuard::new(CapVec::<usize>::new(), move |v: CapVec<usize>| v.drop_with(alloc));
    for _ in 0..ob_count {
        covered.try_push(0)?;
    }

    let mut raw_models = LinearGuard::new(
        CapVec::<CapVec<u8>>::new(),
        move |v: CapVec<CapVec<u8>>| v.drop_with_alloc_elems(alloc),
    );
    let mut cube = LinearGuard::new(CapVec::<Lit>::new(), move |v: CapVec<Lit>| v.drop_with(alloc));

    if ob_count == 0 {
        // Still emit one valid default slice (the base model) when constraints are satisfiable.
        let mut copy = LinearGuard::new(CapVec::<u8>::new(), move |v: CapVec<u8>| v.drop_with(alloc));
        for &b in base_model.as_slice() {
            copy.try_push(b)?;
        }
        let m = LinearGuard::dismiss(copy);
        if let Err(refused) = raw_models.try_push(m) {
            refused.value.drop_with(alloc);
            return Err(CfgMatrixError::Allocation(refused.why));
        }
    } else {
        let drop_model = move |m: CapVec<u8>| m.drop_with(alloc);
        for (seed_idx, &seed_lit) in obligations.as_slice().iter().enumerate() {
            if *covered.as_slice().get(seed_idx).ok_or(CfgMatrixError::SolverInvariant)? != 0 {
                continue;
            }
            if fuel == 0 {
                return Err(CfgMatrixError::FuelExhausted);
            }
            fuel -= 1;
            cube.clear();
            cube.try_push(seed_lit)?;

            // Start with a valid model for `seed_lit`.
            let SatOutcome::Sat(initial_model) = solve_cnf(&cnf, cube.as_slice(), &mut fuel)? else {
                return Err(CfgMatrixError::SolverInvariant);
            };
            let mut best_model = LinearGuard::new(initial_model, drop_model);

            // Greedily pack every compatible uncovered obligation into `cube`.
            for (cand_idx, &cand_lit) in obligations.as_slice().iter().enumerate().skip(seed_idx + 1) {
                if *covered.as_slice().get(cand_idx).ok_or(CfgMatrixError::SolverInvariant)? != 0 {
                    continue;
                }
                if fuel == 0 {
                    return Err(CfgMatrixError::FuelExhausted);
                }
                fuel -= 1;
                if cube.as_slice().contains(&cand_lit) {
                    continue;
                }
                if cube.as_slice().contains(&cand_lit.negate()) {
                    continue;
                }
                // Fast check: if `best_model` already satisfies `cand_lit`, lock it in for free!
                let already_sat = model_satisfies_lit(best_model.as_slice(), cand_lit)?;
                if already_sat {
                    cube.try_push(cand_lit)?;
                    continue;
                }
                cube.try_push(cand_lit)?;
                match solve_cnf(&cnf, cube.as_slice(), &mut fuel)? {
                    SatOutcome::Sat(new_model) => {
                        blaze_own::replace_linear(&mut *best_model, new_model).drop_with(alloc);
                    }
                    SatOutcome::Unsat => {
                        if cube.pop() != Some(cand_lit) {
                            return Err(CfgMatrixError::SolverInvariant);
                        }
                    }
                }
            }

            // Mark every obligation satisfied by `best_model` as covered.
            for (oi, &lit) in obligations.as_slice().iter().enumerate() {
                if model_satisfies_lit(best_model.as_slice(), lit)? {
                    let count = covered.as_mut_slice().get_mut(oi).ok_or(CfgMatrixError::SolverInvariant)?;
                    *count = count.checked_add(1).ok_or(CfgMatrixError::SolverInvariant)?;
                }
            }

            let finished = LinearGuard::dismiss(best_model);
            if let Err(refused) = raw_models.try_push(finished) {
                refused.value.drop_with(alloc);
                return Err(CfgMatrixError::Allocation(refused.why));
            }
        }
    }

    // 6. Cube-subsumption / redundancy pruning: drop any slice whose satisfied obligations are
    //    completely covered by the remaining slices (yields an inclusion-minimal covering set).
    let mut keep = LinearGuard::new(CapVec::<u8>::new(), move |v: CapVec<u8>| v.drop_with(alloc));
    for _ in 0..raw_models.len() {
        keep.try_push(1)?;
    }
    if raw_models.len() > 1 && ob_count > 0 {
        for (candidate, raw_model) in raw_models.as_slice().iter().enumerate() {
            if fuel == 0 {
                return Err(CfgMatrixError::FuelExhausted);
            }
            fuel -= 1;
            // Count only retained witnesses, avoiding a scan of all other
            // models for every obligation and candidate.
            let model = raw_model.as_slice();
            let mut required = false;
            for (oi, &lit) in obligations.as_slice().iter().enumerate() {
                let count = *covered.as_slice().get(oi).ok_or(CfgMatrixError::SolverInvariant)?;
                if count == 1 && model_satisfies_lit(model, lit)? {
                    required = true;
                    break;
                }
            }
            if !required {
                *keep.as_mut_slice().get_mut(candidate).ok_or(CfgMatrixError::SolverInvariant)? = 0;
                for (oi, &lit) in obligations.as_slice().iter().enumerate() {
                    if model_satisfies_lit(model, lit)? {
                        let count = covered.as_mut_slice().get_mut(oi).ok_or(CfgMatrixError::SolverInvariant)?;
                        *count = count.checked_sub(1).ok_or(CfgMatrixError::SolverInvariant)?;
                    }
                }
            }
        }
    }

    // 7. Materialize canonical `CfgSlice`s (sorted active base atoms + sorted covered branches).
    let mut slices = LinearGuard::new(
        CapVec::<CfgSlice>::new(),
        move |v: CapVec<CfgSlice>| v.drop_with_alloc_elems(alloc),
    );
    for (mi, model) in raw_models.as_slice().iter().enumerate() {
        if *keep.as_slice().get(mi).ok_or(CfgMatrixError::SolverInvariant)? == 0 {
            continue;
        }
        let mut active_atoms = LinearGuard::new(
            CapVec::<OwnedCfgAtom>::new(),
            move |v: CapVec<OwnedCfgAtom>| v.drop_with_alloc_elems(alloc),
        );
        for (vi, atom) in universe.as_slice().iter().enumerate() {
            if *model.as_slice().get(vi).ok_or(CfgMatrixError::SolverInvariant)? != 0 {
                let owned = OwnedCfgAtom::try_from_spec(atom.as_spec())?;
                if let Err(refused) = active_atoms.try_push(owned) {
                    refused.value.drop_with(alloc);
                    return Err(CfgMatrixError::Allocation(refused.why));
                }
            }
        }
        let mut covered_branches = LinearGuard::new(
            CapVec::<u32>::new(),
            move |v: CapVec<u32>| v.drop_with(alloc),
        );
        for (bi, &tval) in branch_vals.as_slice().iter().enumerate() {
            let holds = match tval {
                TseitinVal::Const(b) => b,
                TseitinVal::Lit(lit) => model_satisfies_lit(model.as_slice(), lit)?,
            };
            if holds {
                let bi_u32 = u32::try_from(bi)?;
                covered_branches.try_push(bi_u32)?;
            }
        }
        let slice = CfgSlice {
            atoms: LinearGuard::dismiss(active_atoms),
            covered_branches: LinearGuard::dismiss(covered_branches),
        };
        if let Err(refused) = slices.try_push(slice) {
            refused.value.drop_with(alloc);
            return Err(CfgMatrixError::Allocation(refused.why));
        }
    }

    // Sort slices canonically without passing linear `CfgSlice` values through a non-linear
    // generic slice sort (`core::slice::sort_unstable_by`), keeping every linear move explicit.
    let mut sorted_slices = LinearGuard::new(CapVec::<CfgSlice>::new(), |mut v: CapVec<CfgSlice>| {
        with alloc = alloc {
            while let Some(s) = v.pop() {
                s.drop_with(alloc);
            }
            v.free();
        }
    });
    while !slices.is_empty() {
        let best = slices.as_slice().iter().enumerate()
            .min_by(|(_, a), (_, b)| a.atoms.as_slice().cmp(b.atoms.as_slice()))
            .map(|(index, _)| index)
            .ok_or(CfgMatrixError::SolverInvariant)?;
        let next = slices.remove_swap(best);
        if let Err(refused) = sorted_slices.try_push(next) {
            refused.value.drop_with(alloc);
            return Err(CfgMatrixError::Allocation(refused.why));
        }
    }

    let raw_combos: u128 = if base_var_count >= 127 {
        u128::MAX
    } else {
        1u128 << base_var_count
    };
    let slice_len_u128 = u128::try_from(sorted_slices.len())?;
    let pruned_count = u64::try_from(raw_combos.saturating_sub(slice_len_u128)).unwrap_or(u64::MAX);

    Ok(CfgMatrixPlan {
        slices: LinearGuard::dismiss(sorted_slices),
        unreachable_cfgs: LinearGuard::dismiss(unreachable_cfgs),
        pruned_count,
    })
}

#[inline]
fn model_satisfies_lit(model: &[u8], lit: Lit) -> Result<bool, CfgMatrixError> {
    let val = *model.get(lit.var(model.len())?).ok_or(CfgMatrixError::SolverInvariant)? != 0;
    Ok(if lit.is_neg() { !val } else { val })
}

// ============================================================================
// Unit Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::{CfgAtomSpec, CfgConstraints, CfgImplication, CfgMatrixError, CfgMatrixPlan, MAX_VARS, plan_cfg_matrix};
    use blaze_own::{AllocFailure, DropWith, Erased, LinearGuard};

    #[test]
    fn cfg_growth_preserves_the_allocator_refusal() {
        let failing = blaze_own::testing::FailAt::at(blaze_own::testing::heap().alloc(), 0);
        let erased = Erased::new(failing);
        with alloc = erased.handle() {
            match plan_cfg_matrix(&[], &CfgConstraints::EMPTY, 100) {
                Err(CfgMatrixError::Allocation(AllocFailure::Refused { layout, .. })) => {
                    assert!(layout.size() >= core::mem::size_of::<u32>());
                }
                Err(error) => panic!("expected the first clause offset allocation to fail, got {error}"),
                Ok(plan) => {
                    plan.free();
                    panic!("planning succeeded despite a refused allocation");
                }
            }
        }
    }

    #[test]
    fn variable_limit_reports_the_exact_distinct_count() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let names = crate::Scratch::from_iter(
                (0..MAX_VARS + 2).rev().map(|i| crate::format_cap(alloc, format_args!("v{i}"))),
            );
            let atoms = crate::Scratch::from_iter(names.iter().map(|name| CfgAtomSpec::flag(name.as_str())));
            let constraints = CfgConstraints { branches: &["v0", "v1"], ..CfgConstraints::EMPTY };
            match plan_cfg_matrix(atoms.as_slice(), &constraints, 0) {
                Err(error) => assert_eq!(error, CfgMatrixError::TooManyVars { count: MAX_VARS + 2 }),
                Ok(plan) => {
                    plan.free();
                    panic!("planning succeeded above the variable limit");
                }
            }
        }
    }

    #[test]
    fn full_sized_decoded_value_leaves_room_for_branch_ops() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let expr = crate::format_cap(alloc, format_args!(r#"key = "{:x<16383}\n""#, ""));
            let nested = crate::format_cap(alloc, format_args!(r#"all(true,not(false),any(false,key = "{:x<16384}\n"))"#, ""));
            let decoded = crate::format_cap(alloc, format_args!("{:x<16384}\n", ""));
            let key = CfgAtomSpec::pair("key", decoded.as_str());
            let constraints = CfgConstraints { branches: &[expr.as_str(), nested.as_str()], ..CfgConstraints::EMPTY };
            let plan = LinearGuard::new(
                crate::must_ok(plan_cfg_matrix(&[], &constraints, 100_000), "decoded values at and above 16 KiB"),
                move |p: CfgMatrixPlan| p.drop_with(alloc),
            );
            assert!(plan.slices.as_slice().iter().any(|slice| crate::must_ok(slice.satisfies(expr.as_str()), "evaluate cfg branch")));
            assert!(plan.slices.as_slice().iter().any(|slice| slice.has_atom(key)));
            for slice in plan.slices.as_slice() {
                assert_eq!(crate::must_ok(slice.satisfies(nested.as_str()), "evaluate cfg branch"), slice.has_atom(key));
            }
        }
    }

    #[test]
    fn decoded_branch_atoms_survive_reusing_the_parse_arena() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        with alloc = alloc {
            let branches = [
                r#"key = "a\"b""#,
                r##"key = r#"a"b"#"##,
                r#"key = "a\nb""#,
                "key = \"a\r\nb\"",
                r#"key = "\t\x41\u{2603}""#,
                "key = \"a\\\r\n    b\"",
            ];
            let decoded = ["a\"b", "a\"b", "a\nb", "a\nb", "\tA☃", "ab"];
            let constraints = CfgConstraints { branches: &branches, ..CfgConstraints::EMPTY };
            let plan = LinearGuard::new(
                crate::must_ok(plan_cfg_matrix(&[], &constraints, 100_000), "decoded branches"),
                move |p: CfgMatrixPlan| p.drop_with(alloc),
            );
            assert!(plan.unreachable_cfgs.is_empty());
            for (i, &expr) in branches.iter().enumerate() {
                let spec = CfgAtomSpec::pair("key", decoded[i]);
                assert!(plan.covers_branch(crate::must_ok(u32::try_from(i), "small branch index")));
                assert!(plan.slices.as_slice().iter().any(|slice| slice.has_atom(spec)));
                for slice in plan.slices.as_slice() {
                    assert_eq!(crate::must_ok(slice.satisfies(expr), "evaluate cfg branch"), slice.has_atom(spec));
                }
            }
        }
    }

    #[test]
    fn escaped_atoms_share_constraints_with_explicit_values() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        with alloc = alloc {
            let key = CfgAtomSpec::pair("key", "a\"b");
            let required = CfgAtomSpec::flag("required");
            let implications = [CfgImplication::new(key, required)];
            let branches = [
                r#"key = "a\"b""#,
                r#"all(key = "a\"b", not(key = "a\"b"))"#,
                r#"all(key = "a\"b", not(required))"#,
            ];
            let constraints = CfgConstraints {
                implications: &implications,
                branches: &branches,
                ..CfgConstraints::EMPTY
            };
            let plan = LinearGuard::new(
                crate::must_ok(plan_cfg_matrix(&[key], &constraints, 100_000), "escaped implication"),
                move |p: CfgMatrixPlan| p.drop_with(alloc),
            );
            assert!(plan.covers_branch(0));
            assert_eq!(plan.unreachable_cfgs.len(), 2);
            assert_eq!(plan.unreachable_cfgs.as_slice()[0].expr.as_str(), branches[1]);
            assert_eq!(plan.unreachable_cfgs.as_slice()[1].expr.as_str(), branches[2]);
            assert!(plan.slices.as_slice().iter().any(|slice| !slice.has_atom(key)));
            for slice in plan.slices.as_slice() {
                assert_eq!(crate::must_ok(slice.satisfies(branches[0]), "evaluate cfg branch"), slice.has_atom(key));
                if slice.has_atom(key) {
                    assert!(slice.has_atom(required));
                    assert_eq!(slice.atoms.len(), 2);
                }
            }
        }
    }

    /// (a) `target_os ∈ {linux, macos, windows}` + `test` + 3 independent features collapses
    /// cleanly from 2^7 = 128 raw combinations into a tiny covering set with zero impossible
    /// `(linux && windows)` slices, while respecting feature implications (`feat_a => feat_b`).
    #[test]
    fn target_os_test_and_three_features_collapse_without_impossible_slices() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        with alloc = alloc {
            let linux = CfgAtomSpec::target_os("linux");
            let macos = CfgAtomSpec::target_os("macos");
            let windows = CfgAtomSpec::target_os("windows");
            let test_flag = CfgAtomSpec::test();
            let f_a = CfgAtomSpec::feature("a");
            let f_b = CfgAtomSpec::feature("b");
            let f_c = CfgAtomSpec::feature("c");

            let atoms = [linux, macos, windows, test_flag, f_a, f_b, f_c];
            let implications = [CfgImplication::new(f_a, f_b)];
            let os_group = [linux, macos, windows];
            let exactly_one: [&[CfgAtomSpec<'_>]; 1] = [&os_group];
            let branches = [
                r#"target_os = "linux""#,
                r#"target_os = "macos""#,
                r#"target_os = "windows""#,
                r#"all(test, feature = "a")"#,
                r#"all(not(test), feature = "c")"#,
            ];
            let constraints = CfgConstraints {
                implications: &implications,
                exactly_one: &exactly_one,
                at_most_one: &[],
                branches: &branches,
                auto_platform_axioms: true,
            };

            let plan = LinearGuard::new(
                crate::must_ok(plan_cfg_matrix(&atoms, &constraints, 100_000), "plan succeeds"),
                move |p: CfgMatrixPlan| p.drop_with(alloc),
            );
            // 2^7 = 128 raw combos collapse to <= 4 covering slices (pruning > 120 combos!).
            assert!(
                plan.slices.len() <= 4,
                "expected <= 4 covering slices, got {}",
                plan.slices.len()
            );
            assert!(plan.pruned_count >= 124, "expected >= 124 pruned combos, got {}", plan.pruned_count);
            assert!(plan.unreachable_cfgs.is_empty());

            // Every slice must satisfy mutual exclusion of `target_os` and `a => b`.
            for s in plan.slices.as_slice() {
                let os_count = usize::from(s.has_atom(linux))
                    + usize::from(s.has_atom(macos))
                    + usize::from(s.has_atom(windows));
                assert_eq!(os_count, 1, "exactly one target_os must be active in {s:?}");
                assert!(
                    !(s.has_atom(linux) && s.has_atom(windows)),
                    "impossible (linux && windows) slice emitted: {s:?}"
                );
                if s.has_atom(f_a) {
                    assert!(s.has_atom(f_b), "implication a => b violated in {s:?}");
                }
            }

            // (b) Every reachable branch and every reachable atom polarity must be covered!
            for (bi, &expr) in branches.iter().enumerate() {
                let bi_u32 = crate::must_ok(u32::try_from(bi), "branch index fits in u32");
                assert!(plan.covers_branch(bi_u32), "branch {bi} (`{expr}`) not covered");
                assert!(
                    plan.slices.as_slice().iter().any(|s| crate::must_ok(s.satisfies(expr), "evaluate cfg branch")),
                    "no concrete slice satisfies `{expr}`"
                );
            }
            for atom in atoms {
                assert!(
                    plan.slices.as_slice().iter().any(|s| s.has_atom(atom)),
                    "positive polarity of {atom:?} not covered"
                );
                assert!(
                    plan.slices.as_slice().iter().any(|s| !s.has_atom(atom)),
                    "negative polarity of {atom:?} not covered"
                );
            }
        }
    }

    /// (c) Unsatisfiable `all(unix, windows)` and `all(target_os = "linux", target_os = "windows")`
    /// are detected and reported in `unreachable_cfgs`, while reachable arms are all covered.
    #[test]
    fn unsatisfiable_unix_and_windows_is_flagged_in_unreachable_cfgs() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        with alloc = alloc {
            let atoms = [
                CfgAtomSpec::target_os("linux"),
                CfgAtomSpec::target_os("macos"),
                CfgAtomSpec::target_os("windows"),
                CfgAtomSpec::unix(),
                CfgAtomSpec::windows(),
                CfgAtomSpec::debug_assertions(),
            ];
            let branches = [
                "all(unix, windows)",
                r#"all(target_os = "linux", target_os = "windows")"#,
                r#"all(unix, debug_assertions)"#,
                r#"all(windows, not(debug_assertions))"#,
            ];
            let constraints = CfgConstraints {
                implications: &[],
                exactly_one: &[],
                at_most_one: &[],
                branches: &branches,
                auto_platform_axioms: true,
            };

            let plan = LinearGuard::new(
                crate::must_ok(plan_cfg_matrix(&atoms, &constraints, 100_000), "plan succeeds"),
                move |p: CfgMatrixPlan| p.drop_with(alloc),
            );
            assert_eq!(plan.unreachable_cfgs.len(), 2);
            assert_eq!(plan.unreachable_cfgs.as_slice()[0].branch_index, 0);
            assert_eq!(plan.unreachable_cfgs.as_slice()[0].expr.as_str(), "all(unix, windows)");
            assert_eq!(plan.unreachable_cfgs.as_slice()[1].branch_index, 1);
            assert_eq!(
                plan.unreachable_cfgs.as_slice()[1].expr.as_str(),
                r#"all(target_os = "linux", target_os = "windows")"#
            );

            assert!(!plan.covers_branch(0));
            assert!(!plan.covers_branch(1));
            assert!(plan.covers_branch(2));
            assert!(plan.covers_branch(3));

            // No bare flags, no requested atom polarities and no reachable
            // literal obligations. The default slice must cover only all().
            let branches = [
                r#"all(target_os = "linux", target_family = "windows")"#,
                r#"all(target_family = "unix", target_family = "windows")"#,
                "not(any(a, not(a)))",
                "all()",
            ];
            let constraints = CfgConstraints { branches: &branches, ..CfgConstraints::EMPTY };
            let plan = LinearGuard::new(
                crate::must_ok(plan_cfg_matrix(&[], &constraints, 100_000), "default slice"),
                move |p: CfgMatrixPlan| p.drop_with(alloc),
            );
            assert_eq!(plan.unreachable_cfgs.len(), 3);
            assert_eq!(plan.slices.as_slice()[0].covered_branches.as_slice(), &[3]);
        }
    }

    /// (d) Deterministic output across runs, even when input atoms are supplied in permuted order,
    /// plus clean deterministic `FuelExhausted` refusal when fuel is tiny.
    #[test]
    fn deterministic_output_and_fuel_bound() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        with alloc = alloc {
            let a1 = [
                CfgAtomSpec::target_os("linux"),
                CfgAtomSpec::target_os("macos"),
                CfgAtomSpec::target_os("windows"),
                CfgAtomSpec::test(),
                CfgAtomSpec::feature("x"),
                CfgAtomSpec::feature("y"),
            ];
            let a2 = [
                CfgAtomSpec::feature("y"),
                CfgAtomSpec::target_os("windows"),
                CfgAtomSpec::test(),
                CfgAtomSpec::target_os("linux"),
                CfgAtomSpec::feature("x"),
                CfgAtomSpec::target_os("macos"),
            ];
            let branches = [
                r#"all(target_os = "linux", feature = "x")"#,
                r#"all(target_os = "windows", test)"#,
                "all(unix, windows)",
            ];
            let constraints = CfgConstraints {
                implications: &[],
                exactly_one: &[],
                at_most_one: &[],
                branches: &branches,
                auto_platform_axioms: true,
            };

            let release = move |p: CfgMatrixPlan| p.drop_with(alloc);
            let plan1 = LinearGuard::new(crate::must_ok(plan_cfg_matrix(&a1, &constraints, 100_000), "plan1"), release);
            let plan2 = LinearGuard::new(crate::must_ok(plan_cfg_matrix(&a2, &constraints, 100_000), "plan2"), release);
            assert_eq!(*plan1, *plan2, "plan_cfg_matrix must be 100% deterministic across input orders");

            match plan_cfg_matrix(&a1, &constraints, 1) {
                Err(error) => assert_eq!(error, CfgMatrixError::FuelExhausted),
                Ok(plan) => {
                    plan.free();
                    panic!("planning succeeded with one unit of fuel");
                }
            }
        }
    }
}
