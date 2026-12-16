//! Flat-arena verification IR (`Expr`, `Pred`, `Stmt`, `FnContract`) with zero stored
//! allocators (`CompactVec` + `BrandedAlloc<'id, Alloc<'_>>` + `DropWith`).
//!
//! Every node handle ([`VarId`], [`FuncSymId`], [`ExprId`], [`PredId`], [`StmtId`]) is a dense
//! typed `u32` index (Rule 73). Arithmetic constants and evaluation use `i128` internally so
//! every 64-bit signed (`i64`) and unsigned (`u64`) integer fits without wrapping inside the
//! verifier.

#![blaze::sans_io]

use core::{fmt, marker::PhantomData};

use blaze_own::cap::CompactVec;
use blaze_own::{Alloc, Brand, BrandedAlloc, DropWith};

/// Dense typed variable identifier inside a [`VerifyIr`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(transparent)]
pub struct VarId(pub u32);

impl fmt::Debug for VarId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Var({})", self.0)
    }
}

/// Dense typed uninterpreted function symbol identifier inside a [`VerifyIr`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(transparent)]
pub struct FuncSymId(pub u32);

impl fmt::Debug for FuncSymId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Fn({})", self.0)
    }
}

/// Dense typed expression handle inside a [`VerifyIr`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(transparent)]
pub struct ExprId(pub u32);

impl fmt::Debug for ExprId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Expr({})", self.0)
    }
}

/// Dense typed predicate handle inside a [`VerifyIr`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(transparent)]
pub struct PredId(pub u32);

impl fmt::Debug for PredId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Pred({})", self.0)
    }
}

/// Dense typed statement handle inside a [`VerifyIr`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(transparent)]
pub struct StmtId(pub u32);

impl fmt::Debug for StmtId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Stmt({})", self.0)
    }
}

/// Dense typed verification condition identifier.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(transparent)]
pub struct VcId(pub u32);

impl fmt::Debug for VcId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Vc({})", self.0)
    }
}

/// Integer domain sort of a symbolic variable.
///
/// The verifier automatically adds sound domain axioms for bounded/non-negative sorts
/// (e.g., `0 <= x` for `Usize`/`U64`, `i64::MIN <= x <= i64::MAX` for `I64`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum IntSort {
    /// Unbounded mathematical integer (`ℤ`).
    Int,
    /// Unbounded non-negative integer (`ℕ`, `0 <= x`, models arbitrary `usize` lengths/indices).
    Nat,
    /// Signed 64-bit integer (`i64::MIN..=i64::MAX`).
    I64,
    /// Unsigned 64-bit integer (`0..=u64::MAX`).
    U64,
    /// Signed integer with explicit exact inclusive bounds `[min, max]`.
    Range { min: i128, max: i128 },
}

impl IntSort {
    /// Returns the inclusive `(lower, upper)` bounds of this sort, where `None` means unbounded.
    #[inline]
    pub const fn bounds(self) -> (Option<i128>, Option<i128>) {
        match self {
            IntSort::Int => (None, None),
            IntSort::Nat => (Some(0), None),
            IntSort::I64 => (Some(-9_223_372_036_854_775_808i128), Some(9_223_372_036_854_775_807i128)),
            IntSort::U64 => (Some(0), Some(18_446_744_073_709_551_615i128)),
            IntSort::Range { min, max } => (Some(min), Some(max)),
        }
    }

    /// Returns whether `val` lies inside this sort's domain.
    #[inline]
    pub const fn contains(self, val: i128) -> bool {
        let (lo, hi) = self.bounds();
        let lo_ok = match lo {
            Some(l) => val >= l,
            None => true,
        };
        let hi_ok = match hi {
            Some(h) => val <= h,
            None => true,
        };
        lo_ok && hi_ok
    }
}

/// Metadata for a declared symbolic variable in [`VerifyIr`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct VarInfo {
    /// Byte offset into `VerifyIr::names`.
    pub name_offset: u32,
    /// Byte length of the variable's name.
    pub name_len: u16,
    /// Integer domain sort.
    pub sort: IntSort,
    /// `true` when synthesized by VC generation (e.g., loop havoc variable).
    pub synthetic: bool,
    /// Base variable for a synthetic value, or the variable itself for a declaration.
    pub(crate) source_var: VarId,
}

/// Arity of an uninterpreted function symbol.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum FuncArity {
    Unary,
    Binary,
}

/// Metadata for an uninterpreted function symbol (`f(x)` or `g(x, y)`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FuncSymInfo {
    pub name_offset: u32,
    pub name_len: u16,
    pub arity: FuncArity,
}

/// Comparison operator for atomic integer predicates.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum CmpOp {
    Lt,
    Le,
    Eq,
    Ne,
    Gt,
    Ge,
}

impl CmpOp {
    /// Logical negation of the comparison operator over a total order.
    #[inline]
    pub const fn negate(self) -> CmpOp {
        match self {
            CmpOp::Lt => CmpOp::Ge,
            CmpOp::Le => CmpOp::Gt,
            CmpOp::Eq => CmpOp::Ne,
            CmpOp::Ne => CmpOp::Eq,
            CmpOp::Gt => CmpOp::Le,
            CmpOp::Ge => CmpOp::Lt,
        }
    }

    /// Evaluates `lhs <op> rhs` on concrete integer values.
    #[inline]
    pub const fn eval(self, lhs: i128, rhs: i128) -> bool {
        match self {
            CmpOp::Lt => lhs < rhs,
            CmpOp::Le => lhs <= rhs,
            CmpOp::Eq => lhs == rhs,
            CmpOp::Ne => lhs != rhs,
            CmpOp::Gt => lhs > rhs,
            CmpOp::Ge => lhs >= rhs,
        }
    }
}

/// Arithmetic expression node stored inside [`VerifyIr`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Expr {
    /// Exact integer constant.
    Const(i128),
    /// Symbolic variable reference.
    Var(VarId),
    /// Length of slice/array variable `arr` (always `>= 0`, respects congruence `a == b => len(a) == len(b)`).
    Len(VarId),
    /// Integer addition `lhs + rhs`.
    Add(ExprId, ExprId),
    /// Integer subtraction `lhs - rhs`.
    Sub(ExprId, ExprId),
    /// Unary negation `-arg`.
    Neg(ExprId),
    /// Integer multiplication `lhs * rhs` (linear when either side is constant; non-linear otherwise).
    Mul(ExprId, ExprId),
    /// Unary uninterpreted function application `func(arg)`.
    App { func: FuncSymId, arg: ExprId },
    /// Binary uninterpreted function application `func(lhs, rhs)`.
    App2 { func: FuncSymId, lhs: ExprId, rhs: ExprId },
}

/// Logical predicate node stored inside [`VerifyIr`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Pred {
    True,
    False,
    Cmp { op: CmpOp, lhs: ExprId, rhs: ExprId },
    Not(PredId),
    And(PredId, PredId),
    Or(PredId, PredId),
    Implies(PredId, PredId),
}

/// Structured statement node stored inside [`VerifyIr`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Stmt {
    /// No-op statement.
    Nop,
    /// Sequence of statements stored in `VerifyIr::stmt_items[start..start + len]`.
    Seq { start: u32, len: u32 },
    /// Variable assignment `var = expr`.
    Assign { var: VarId, expr: ExprId },
    /// Conditional branch `if cond { then_branch } else { else_branch }`.
    If { cond: PredId, then_branch: StmtId, else_branch: StmtId },
    /// Unbounded loop with inductive invariant `while cond invariant(invariant) { body }`.
    While { invariant: PredId, cond: PredId, body: StmtId },
    /// Array/slice bounds obligation: `0 <= idx && idx < len`.
    IndexCheck { idx: ExprId, len: ExprId, label: u32 },
    /// Disjoint index obligation (e.g. `get_disjoint_mut`): `i != j`.
    DisjointCheck { i: ExprId, j: ExprId, label: u32 },
    /// Non-overflow / range obligation: `min <= expr && expr <= max`.
    NonOverflowCheck { expr: ExprId, min: i128, max: i128, label: u32 },
    /// Explicit assertion obligation.
    Assert { pred: PredId, label: u32 },
    /// Trusted assumption (e.g., proven callee postcondition or pattern-type refinement).
    Assume { pred: PredId },
}

/// Function contract verified by `blaze-verify` (`requires` / `ensures` + structured body).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FnContract {
    /// Byte offset of function name in `VerifyIr::names`.
    pub name_offset: u32,
    /// Byte length of function name in `VerifyIr::names`.
    pub name_len: u16,
    /// Precondition (`requires`).
    pub requires: PredId,
    /// Postcondition (`ensures`).
    pub ensures: PredId,
    /// Structured function body.
    pub body: StmtId,
}

/// Deterministic per-query fuel. The tableau has a fixed traversal order for every seed.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ProveBudget {
    pub step_fuel: u64,
    pub conflict_fuel: u64,
    pub seed: u64,
}

impl ProveBudget {
    pub const DEFAULT: Self = Self::new(50_000, 20_000, 0);

    pub const fn new(step_fuel: u64, conflict_fuel: u64, seed: u64) -> Self {
        Self { step_fuel, conflict_fuel, seed }
    }

    pub const fn from_fuel(fuel: u64, seed: u64) -> Self {
        Self::new(fuel, fuel, seed)
    }

    pub(crate) fn from_limits(limits: VerifyLimits, seed: u64) -> Self {
        Self::new(u64::from(limits.max_steps), u64::from(limits.max_branches), seed)
    }

    /// Intersect with the arena's caps, so even oversized fuel can never relax a bound.
    pub fn apply_to_limits(self, mut limits: VerifyLimits) -> VerifyLimits {
        limits.max_steps = limits.max_steps.min(u32::try_from(self.step_fuel).unwrap_or(u32::MAX));
        limits.max_branches =
            limits.max_branches.min(u32::try_from(self.conflict_fuel).unwrap_or(u32::MAX));
        limits
    }
}

/// Bounded resource caps for VC generation, solving, and SMT-LIB2 emission (Rule 18).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct VerifyLimits {
    /// Maximum symbolic variables (including synthetic havoc variables).
    pub max_vars: u32,
    /// Maximum AST nodes (expressions, predicates, or statements) in one IR arena.
    pub max_nodes: u32,
    /// Maximum AST traversal depth.
    pub max_depth: u32,
    /// Maximum generated VCs per contract.
    pub max_vcs: u32,
    /// Maximum tableau / split branches explored for a single VC.
    pub max_branches: u32,
    /// Unified monotonic step budget for one verification query.
    pub max_steps: u32,
    /// Maximum bytes emitted into an SMT-LIB2 output buffer.
    pub max_smtlib_bytes: usize,
}

impl VerifyLimits {
    pub fn with_budget(self, budget: ProveBudget) -> Self {
        budget.apply_to_limits(self)
    }

    /// Production limits shipped by default (`< 1 ms` per function in the common case).
    pub const SHIPPED: VerifyLimits = VerifyLimits {
        max_vars: 256,
        max_nodes: 16_384,
        max_depth: 128,
        max_vcs: 256,
        max_branches: 128,
        max_steps: 50_000,
        max_smtlib_bytes: 256 * 1024,
    };

    /// Smallest legal limits for boundary / budget-exhaustion simulation tests.
    pub const SMALLEST: VerifyLimits = VerifyLimits {
        max_vars: 4,
        max_nodes: 32,
        max_depth: 4,
        max_vcs: 4,
        max_branches: 2,
        max_steps: 8,
        max_smtlib_bytes: 64,
    };
}

/// Typed error returned by IR construction or VC generation (`errors-name-the-thing`, Rule 19).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum VerifyError {
    /// Arena storage could not grow within its allocation or index limits.
    AllocFailure,
    /// Exceeded `VerifyLimits::max_vars`.
    TooManyVars { count: u32, limit: u32 },
    /// Exceeded `VerifyLimits::max_nodes`.
    TooManyNodes { count: u32, limit: u32 },
    /// Exceeded `VerifyLimits::max_depth`.
    DepthExceeded { depth: u32, limit: u32 },
    /// Exceeded `VerifyLimits::max_vcs`. Reports the low 32 bits of the attempted count.
    TooManyVcs { count: u32, limit: u32 },
    /// Exceeded `VerifyLimits::max_steps` during VC generation.
    StepBudgetExhausted { used: u32, limit: u32 },
    /// Referenced an invalid variable handle.
    InvalidVar { var: VarId, count: u32 },
    /// Referenced an invalid function symbol handle.
    InvalidFunc { func: FuncSymId, count: u32 },
    /// Referenced an invalid expression handle.
    InvalidExpr { expr: ExprId, count: u32 },
    /// Referenced an invalid predicate handle.
    InvalidPred { pred: PredId, count: u32 },
    /// Referenced an invalid statement handle.
    InvalidStmt { stmt: StmtId, count: u32 },
    /// Function symbol arity mismatch (`App` on binary symbol or `App2` on unary symbol).
    FuncArityMismatch { func: FuncSymId, expected: FuncArity, got: FuncArity },
    /// Name exceeds `u16::MAX` bytes.
    NameTooLong { len: usize },
}

/// Monotonic step budget charged on every search/relaxation/transform step (Rule 18).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct StepBudget {
    used: u32,
    limit: u32,
}

impl StepBudget {
    #[inline]
    pub const fn new(limit: u32) -> StepBudget {
        StepBudget { used: 0, limit }
    }

    #[inline]
    pub const fn used(self) -> u32 {
        self.used
    }

    #[inline]
    pub const fn limit(self) -> u32 {
        self.limit
    }

    /// Charges `cost` steps; returns `Err((used, limit))` if the budget would be exceeded.
    #[inline]
    pub fn charge(&mut self, cost: u32) -> Result<(), (u32, u32)> {
        let next = u64::from(self.used) + u64::from(cost);
        if next > u64::from(self.limit) {
            self.used = self.limit;
            Err((self.limit, self.limit))
        } else {
            self.used += cost;
            Ok(())
        }
    }
}

/// Concrete assignment to a single variable or derived term for model evaluation.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum ModelKey {
    /// Value of variable `v`.
    Var(VarId),
    /// Value of `len(v)`.
    Len(VarId),
    /// Value of unary uninterpreted function `func(arg_val)`.
    App { func: FuncSymId, arg: i128 },
    /// Value of binary uninterpreted function `func(lhs_val, rhs_val)`.
    App2 { func: FuncSymId, lhs: i128, rhs: i128 },
}

/// Single key-value assignment inside a counterexample model.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ModelBinding {
    pub key: ModelKey,
    pub value: i128,
}

/// Concrete counterexample model with zero stored allocators (`CompactVec` + `DropWith`).
pub struct Model<'id> {
    _brand: PhantomData<Brand<'id>>,
    bindings: CompactVec<ModelBinding>,
}

impl<'id> Model<'id> {
    /// Creates an empty model.
    #[inline]
    pub const fn empty() -> Model<'id> {
        Model { _brand: PhantomData, bindings: CompactVec::new() }
    }

    /// Creates a model from pre-built bindings.
    #[inline]
    pub(crate) fn from_bindings(bindings: CompactVec<ModelBinding>) -> Model<'id> {
        Model { _brand: PhantomData, bindings }
    }

    /// Returns all concrete bindings in deterministic sorted order.
    #[inline]
    pub fn bindings(&self) -> &[ModelBinding] {
        self.bindings.as_slice()
    }

    /// Looks up a variable's concrete value in the counterexample.
    pub fn var_value(&self, var: VarId) -> Option<i128> {
        self.lookup(ModelKey::Var(var))
    }

    /// Looks up `len(var)`'s concrete value in the counterexample.
    pub fn len_value(&self, var: VarId) -> Option<i128> {
        self.lookup(ModelKey::Len(var))
    }

    /// Looks up a unary uninterpreted function's concrete value `func(arg)`.
    pub fn app_value(&self, func: FuncSymId, arg: i128) -> Option<i128> {
        self.lookup(ModelKey::App { func, arg })
    }

    /// Looks up a binary uninterpreted function's concrete value `func(lhs, rhs)`.
    pub fn app2_value(&self, func: FuncSymId, lhs: i128, rhs: i128) -> Option<i128> {
        self.lookup(ModelKey::App2 { func, lhs, rhs })
    }

    /// Looks up any [`ModelKey`] in the model.
    pub fn lookup(&self, key: ModelKey) -> Option<i128> {
        let mut i = 0;
        let slice = self.bindings.as_slice();
        while i < slice.len() {
            if slice[i].key == key {
                return Some(slice[i].value);
            }
            i += 1;
        }
        None
    }

    /// Releases the model's backing allocation explicitly.
    #[inline]
    pub fn free(self, alloc: &BrandedAlloc<'id, Alloc<'_>>) {
        self.bindings.drop_with(*alloc.alloc());
    }
}

impl<'id> DropWith<&BrandedAlloc<'id, Alloc<'_>>> for Model<'id> {
    #[inline]
    fn drop_with(self, alloc: &BrandedAlloc<'id, Alloc<'_>>) {
        self.free(alloc);
    }
}

impl fmt::Debug for Model<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.bindings.as_slice()).finish()
    }
}

/// Flat-arena IR holding variables, functions, expressions, predicates, and statements.
///
/// Stores **zero allocators**: every mutating method takes `&BrandedAlloc<'id, Alloc<'_>>`,
/// and teardown runs through [`DropWith`] / [`VerifyIr::free`].
pub struct VerifyIr<'id> {
    _brand: PhantomData<Brand<'id>>,
    vars: CompactVec<VarInfo>,
    funcs: CompactVec<FuncSymInfo>,
    names: CompactVec<u8>,
    exprs: CompactVec<Expr>,
    preds: CompactVec<Pred>,
    stmts: CompactVec<Stmt>,
    stmt_items: CompactVec<StmtId>,
    limits: VerifyLimits,
}

impl<'id> VerifyIr<'id> {
    /// Creates an empty IR arena bounded by `limits`.
    #[inline]
    pub const fn new(limits: VerifyLimits) -> VerifyIr<'id> {
        VerifyIr {
            _brand: PhantomData,
            vars: CompactVec::new(),
            funcs: CompactVec::new(),
            names: CompactVec::new(),
            exprs: CompactVec::new(),
            preds: CompactVec::new(),
            stmts: CompactVec::new(),
            stmt_items: CompactVec::new(),
            limits,
        }
    }

    /// Returns the active resource limits of this IR arena.
    #[inline]
    pub const fn limits(&self) -> VerifyLimits {
        self.limits
    }

    /// Releases all arena buffers into `alloc`.
    pub fn free(self, alloc: &BrandedAlloc<'id, Alloc<'_>>) {
        self.vars.drop_with(*alloc.alloc());
        self.funcs.drop_with(*alloc.alloc());
        self.names.drop_with(*alloc.alloc());
        self.exprs.drop_with(*alloc.alloc());
        self.preds.drop_with(*alloc.alloc());
        self.stmts.drop_with(*alloc.alloc());
        self.stmt_items.drop_with(*alloc.alloc());
    }

    /// Number of declared variables.
    #[inline]
    pub fn var_count(&self) -> u32 {
        u32::try_from(self.vars.len()).expect("variable count is bounded by max_vars")
    }

    /// Number of declared uninterpreted functions.
    #[inline]
    pub fn func_count(&self) -> u32 {
        u32::try_from(self.funcs.len()).expect("function count fits u32 handles")
    }

    /// Number of expression nodes.
    #[inline]
    pub fn expr_count(&self) -> u32 {
        u32::try_from(self.exprs.len()).expect("expression count is bounded by max_nodes")
    }

    /// Number of predicate nodes.
    #[inline]
    pub fn pred_count(&self) -> u32 {
        u32::try_from(self.preds.len()).expect("predicate count is bounded by max_nodes")
    }

    /// Number of statement nodes.
    #[inline]
    pub fn stmt_count(&self) -> u32 {
        u32::try_from(self.stmts.len()).expect("statement count is bounded by max_nodes")
    }

    fn total_nodes(&self) -> u32 {
        u32::try_from(self.exprs.len() + self.preds.len() + self.stmts.len())
            .expect("total node count is bounded by max_nodes")
    }

    fn check_node_cap(&self) -> Result<(), VerifyError> {
        let count = self.total_nodes();
        if count >= self.limits.max_nodes {
            return Err(VerifyError::TooManyNodes { count, limit: self.limits.max_nodes });
        }
        Ok(())
    }

    pub(crate) fn intern_name(
        &mut self,
        name: &str,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<(u32, u16), VerifyError> {
        let bytes = name.as_bytes();
        let len = u16::try_from(bytes.len())
            .map_err(|_| VerifyError::NameTooLong { len: bytes.len() })?;
        let offset = u32::try_from(self.names.len()).map_err(|_| VerifyError::AllocFailure)?;
        with alloc = *alloc.alloc() { self.names.try_extend_from_slice(bytes) }
            .map_err(|_| VerifyError::AllocFailure)?;
        Ok((offset, len))
    }

    /// Resolves a stored name slice by `(offset, len)`.
    #[inline]
    pub fn name_str(&self, offset: u32, len: u16) -> &str {
        let start = usize::try_from(offset).expect("name offset fits usize");
        let end = start.saturating_add(usize::from(len));
        let bytes = self.names.as_slice();
        if end <= bytes.len() {
            match core::str::from_utf8(&bytes[start..end]) {
                Ok(s) => s,
                Err(_) => "",
            }
        } else {
            ""
        }
    }

    /// Declares a symbolic variable with the given name and [`IntSort`].
    pub fn add_var(
        &mut self,
        name: &str,
        sort: IntSort,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<VarId, VerifyError> {
        let count = self.var_count();
        if count >= self.limits.max_vars {
            return Err(VerifyError::TooManyVars { count, limit: self.limits.max_vars });
        }
        let (name_offset, name_len) = self.intern_name(name, alloc)?;
        let id = VarId(count);
        with alloc = *alloc.alloc() {
            self.vars.try_push(VarInfo {
                name_offset,
                name_len,
                sort,
                synthetic: false,
                source_var: id,
            }).map_err(|_| VerifyError::AllocFailure)?;
        }
        Ok(id)
    }

    /// Synthesizes a fresh havoc variable (e.g., for loop iteration/exit).
    pub(crate) fn add_synthetic_var(
        &mut self,
        base: VarId,
        suffix: &str,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<VarId, VerifyError> {
        let info = self.var_info(base)?;
        let count = self.var_count();
        if count >= self.limits.max_vars {
            return Err(VerifyError::TooManyVars { count, limit: self.limits.max_vars });
        }
        let offset = u32::try_from(self.names.len()).map_err(|_| VerifyError::AllocFailure)?;
        let base_start = usize::try_from(info.name_offset).expect("name offset fits usize");
        let base_len = usize::from(info.name_len);
        // Copy base name bytes safely without overlapping slices.
        let suffix_bytes = suffix.as_bytes();
        let mut idx_buf = [0u8; 12];
        let idx_len = format_u32_decimal(count, &mut idx_buf);
        let total_len = base_len + suffix_bytes.len() + idx_len;
        let name_len = u16::try_from(total_len)
            .map_err(|_| VerifyError::NameTooLong { len: total_len })?;
        let id = VarId(count);
        with alloc = *alloc.alloc() {
            self.vars.try_reserve(1).map_err(|_| VerifyError::AllocFailure)?;
            self.names.try_reserve(total_len).map_err(|_| VerifyError::AllocFailure)?;
            for i in 0..base_len {
                let b = self.names.as_slice()[base_start + i];
                self.names.try_push(b).map_err(|_| VerifyError::AllocFailure)?;
            }
            self.names.try_extend_from_slice(suffix_bytes).map_err(|_| VerifyError::AllocFailure)?;
            self.names.try_extend_from_slice(&idx_buf[..idx_len])
                .map_err(|_| VerifyError::AllocFailure)?;
            self.vars.try_push(VarInfo {
                name_offset: offset,
                name_len,
                sort: info.sort,
                synthetic: true,
                source_var: base,
            }).map_err(|_| VerifyError::AllocFailure)?;
        }
        Ok(id)
    }

    /// Declares an uninterpreted function symbol (`f(x)` or `g(x, y)`).
    pub fn add_func(
        &mut self,
        name: &str,
        arity: FuncArity,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<FuncSymId, VerifyError> {
        let count = self.func_count();
        let (name_offset, name_len) = self.intern_name(name, alloc)?;
        let id = FuncSymId(count);
        with alloc = *alloc.alloc() {
            self.funcs.try_push(FuncSymInfo { name_offset, name_len, arity })
        }
            .map_err(|_| VerifyError::AllocFailure)?;
        Ok(id)
    }

    /// Builds a [`FnContract`] with its name interned in this arena.
    pub fn make_contract(
        &mut self,
        name: &str,
        requires: PredId,
        ensures: PredId,
        body: StmtId,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<FnContract, VerifyError> {
        self.pred(requires)?;
        self.pred(ensures)?;
        self.stmt(body)?;
        let (name_offset, name_len) = self.intern_name(name, alloc)?;
        Ok(FnContract { name_offset, name_len, requires, ensures, body })
    }

    /// Returns metadata for `var`.
    #[inline]
    pub fn var_info(&self, var: VarId) -> Result<VarInfo, VerifyError> {
        self.vars
            .as_slice()
            .get(usize::try_from(var.0).expect("variable ID fits usize"))
            .copied()
            .ok_or(VerifyError::InvalidVar { var, count: self.var_count() })
    }

    /// Returns the name of `var`.
    #[inline]
    pub fn var_name(&self, var: VarId) -> &str {
        match self.vars.as_slice().get(usize::try_from(var.0).expect("variable ID fits usize")) {
            Some(info) => self.name_str(info.name_offset, info.name_len),
            None => "",
        }
    }

    /// Returns metadata for `func`.
    #[inline]
    pub fn func_info(&self, func: FuncSymId) -> Result<FuncSymInfo, VerifyError> {
        self.funcs
            .as_slice()
            .get(usize::try_from(func.0).expect("function ID fits usize"))
            .copied()
            .ok_or(VerifyError::InvalidFunc { func, count: self.func_count() })
    }

    /// Returns the name of `func`.
    #[inline]
    pub fn func_name(&self, func: FuncSymId) -> &str {
        match self.funcs.as_slice().get(usize::try_from(func.0).expect("function ID fits usize")) {
            Some(info) => self.name_str(info.name_offset, info.name_len),
            None => "",
        }
    }

    /// Returns the expression node for `id`.
    #[inline]
    pub fn expr(&self, id: ExprId) -> Result<Expr, VerifyError> {
        self.exprs
            .as_slice()
            .get(usize::try_from(id.0).expect("expression ID fits usize"))
            .copied()
            .ok_or(VerifyError::InvalidExpr { expr: id, count: self.expr_count() })
    }

    /// Returns the predicate node for `id`.
    #[inline]
    pub fn pred(&self, id: PredId) -> Result<Pred, VerifyError> {
        self.preds
            .as_slice()
            .get(usize::try_from(id.0).expect("predicate ID fits usize"))
            .copied()
            .ok_or(VerifyError::InvalidPred { pred: id, count: self.pred_count() })
    }

    /// Returns the statement node for `id`.
    #[inline]
    pub fn stmt(&self, id: StmtId) -> Result<Stmt, VerifyError> {
        self.stmts
            .as_slice()
            .get(usize::try_from(id.0).expect("statement ID fits usize"))
            .copied()
            .ok_or(VerifyError::InvalidStmt { stmt: id, count: self.stmt_count() })
    }

    /// Returns the child statement slice for a [`Stmt::Seq`].
    #[inline]
    pub fn seq_items(&self, start: u32, len: u32) -> &[StmtId] {
        let s = usize::try_from(start).expect("sequence offset fits usize");
        let e = s.saturating_add(usize::try_from(len).expect("sequence length fits usize"));
        let items = self.stmt_items.as_slice();
        if e <= items.len() { &items[s..e] } else { &[] }
    }

    // ---- Expression constructors ----

    fn push_expr(
        &mut self,
        node: Expr,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<ExprId, VerifyError> {
        self.check_node_cap()?;
        let id = ExprId(self.expr_count());
        with alloc = *alloc.alloc() { self.exprs.try_push(node) }
            .map_err(|_| VerifyError::AllocFailure)?;
        Ok(id)
    }

    pub fn const_int(
        &mut self,
        value: i128,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<ExprId, VerifyError> {
        self.push_expr(Expr::Const(value), alloc)
    }

    pub fn var(
        &mut self,
        var: VarId,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<ExprId, VerifyError> {
        self.var_info(var)?;
        self.push_expr(Expr::Var(var), alloc)
    }

    pub fn len(
        &mut self,
        arr: VarId,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<ExprId, VerifyError> {
        self.var_info(arr)?;
        self.push_expr(Expr::Len(arr), alloc)
    }

    pub fn add(
        &mut self,
        lhs: ExprId,
        rhs: ExprId,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<ExprId, VerifyError> {
        self.expr(lhs)?;
        self.expr(rhs)?;
        self.push_expr(Expr::Add(lhs, rhs), alloc)
    }

    pub fn sub(
        &mut self,
        lhs: ExprId,
        rhs: ExprId,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<ExprId, VerifyError> {
        self.expr(lhs)?;
        self.expr(rhs)?;
        self.push_expr(Expr::Sub(lhs, rhs), alloc)
    }

    pub fn neg(
        &mut self,
        arg: ExprId,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<ExprId, VerifyError> {
        self.expr(arg)?;
        self.push_expr(Expr::Neg(arg), alloc)
    }

    pub fn mul(
        &mut self,
        lhs: ExprId,
        rhs: ExprId,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<ExprId, VerifyError> {
        self.expr(lhs)?;
        self.expr(rhs)?;
        self.push_expr(Expr::Mul(lhs, rhs), alloc)
    }

    pub fn app(
        &mut self,
        func: FuncSymId,
        arg: ExprId,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<ExprId, VerifyError> {
        let info = self.func_info(func)?;
        if info.arity != FuncArity::Unary {
            return Err(VerifyError::FuncArityMismatch {
                func,
                expected: info.arity,
                got: FuncArity::Unary,
            });
        }
        self.expr(arg)?;
        self.push_expr(Expr::App { func, arg }, alloc)
    }

    pub fn app2(
        &mut self,
        func: FuncSymId,
        lhs: ExprId,
        rhs: ExprId,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<ExprId, VerifyError> {
        let info = self.func_info(func)?;
        if info.arity != FuncArity::Binary {
            return Err(VerifyError::FuncArityMismatch {
                func,
                expected: info.arity,
                got: FuncArity::Binary,
            });
        }
        self.expr(lhs)?;
        self.expr(rhs)?;
        self.push_expr(Expr::App2 { func, lhs, rhs }, alloc)
    }

    // ---- Predicate constructors ----

    fn push_pred(
        &mut self,
        node: Pred,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<PredId, VerifyError> {
        self.check_node_cap()?;
        let id = PredId(self.pred_count());
        with alloc = *alloc.alloc() { self.preds.try_push(node) }
            .map_err(|_| VerifyError::AllocFailure)?;
        Ok(id)
    }

    pub fn pred_true(
        &mut self,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<PredId, VerifyError> {
        self.push_pred(Pred::True, alloc)
    }

    pub fn pred_false(
        &mut self,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<PredId, VerifyError> {
        self.push_pred(Pred::False, alloc)
    }

    pub fn cmp(
        &mut self,
        op: CmpOp,
        lhs: ExprId,
        rhs: ExprId,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<PredId, VerifyError> {
        self.expr(lhs)?;
        self.expr(rhs)?;
        self.push_pred(Pred::Cmp { op, lhs, rhs }, alloc)
    }

    pub fn lt(
        &mut self,
        lhs: ExprId,
        rhs: ExprId,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<PredId, VerifyError> {
        self.cmp(CmpOp::Lt, lhs, rhs, alloc)
    }

    pub fn le(
        &mut self,
        lhs: ExprId,
        rhs: ExprId,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<PredId, VerifyError> {
        self.cmp(CmpOp::Le, lhs, rhs, alloc)
    }

    pub fn eq(
        &mut self,
        lhs: ExprId,
        rhs: ExprId,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<PredId, VerifyError> {
        self.cmp(CmpOp::Eq, lhs, rhs, alloc)
    }

    pub fn ne(
        &mut self,
        lhs: ExprId,
        rhs: ExprId,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<PredId, VerifyError> {
        self.cmp(CmpOp::Ne, lhs, rhs, alloc)
    }

    pub fn gt(
        &mut self,
        lhs: ExprId,
        rhs: ExprId,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<PredId, VerifyError> {
        self.cmp(CmpOp::Gt, lhs, rhs, alloc)
    }

    pub fn ge(
        &mut self,
        lhs: ExprId,
        rhs: ExprId,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<PredId, VerifyError> {
        self.cmp(CmpOp::Ge, lhs, rhs, alloc)
    }

    pub fn not(
        &mut self,
        inner: PredId,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<PredId, VerifyError> {
        self.pred(inner)?;
        self.push_pred(Pred::Not(inner), alloc)
    }

    pub fn and(
        &mut self,
        lhs: PredId,
        rhs: PredId,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<PredId, VerifyError> {
        let l = self.pred(lhs)?;
        let r = self.pred(rhs)?;
        if matches!(l, Pred::True) {
            return Ok(rhs);
        }
        if matches!(r, Pred::True) {
            return Ok(lhs);
        }
        if matches!(l, Pred::False) || matches!(r, Pred::False) {
            return self.pred_false(alloc);
        }
        self.push_pred(Pred::And(lhs, rhs), alloc)
    }

    pub fn or(
        &mut self,
        lhs: PredId,
        rhs: PredId,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<PredId, VerifyError> {
        let l = self.pred(lhs)?;
        let r = self.pred(rhs)?;
        if matches!(l, Pred::False) {
            return Ok(rhs);
        }
        if matches!(r, Pred::False) {
            return Ok(lhs);
        }
        if matches!(l, Pred::True) || matches!(r, Pred::True) {
            return self.pred_true(alloc);
        }
        self.push_pred(Pred::Or(lhs, rhs), alloc)
    }

    pub fn implies(
        &mut self,
        premise: PredId,
        conclusion: PredId,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<PredId, VerifyError> {
        let p = self.pred(premise)?;
        let c = self.pred(conclusion)?;
        if matches!(p, Pred::True) {
            return Ok(conclusion);
        }
        if matches!(p, Pred::False) || matches!(c, Pred::True) {
            return self.pred_true(alloc);
        }
        self.push_pred(Pred::Implies(premise, conclusion), alloc)
    }

    // ---- Statement constructors ----

    fn push_stmt(
        &mut self,
        node: Stmt,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<StmtId, VerifyError> {
        self.check_node_cap()?;
        let id = StmtId(self.stmt_count());
        with alloc = *alloc.alloc() { self.stmts.try_push(node) }
            .map_err(|_| VerifyError::AllocFailure)?;
        Ok(id)
    }

    pub fn nop(&mut self, alloc: &BrandedAlloc<'id, Alloc<'_>>) -> Result<StmtId, VerifyError> {
        self.push_stmt(Stmt::Nop, alloc)
    }

    pub fn seq(
        &mut self,
        stmts: &[StmtId],
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<StmtId, VerifyError> {
        for &s in stmts {
            self.stmt(s)?;
        }
        let start = u32::try_from(self.stmt_items.len()).map_err(|_| VerifyError::AllocFailure)?;
        let len = u32::try_from(stmts.len()).map_err(|_| VerifyError::AllocFailure)?;
        with alloc = *alloc.alloc() { self.stmt_items.try_extend_from_slice(stmts) }
            .map_err(|_| VerifyError::AllocFailure)?;
        self.push_stmt(Stmt::Seq { start, len }, alloc)
    }

    pub fn assign(
        &mut self,
        var: VarId,
        expr: ExprId,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<StmtId, VerifyError> {
        self.var_info(var)?;
        self.expr(expr)?;
        self.push_stmt(Stmt::Assign { var, expr }, alloc)
    }

    pub fn if_stmt(
        &mut self,
        cond: PredId,
        then_branch: StmtId,
        else_branch: StmtId,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<StmtId, VerifyError> {
        self.pred(cond)?;
        self.stmt(then_branch)?;
        self.stmt(else_branch)?;
        self.push_stmt(Stmt::If { cond, then_branch, else_branch }, alloc)
    }

    pub fn while_loop(
        &mut self,
        invariant: PredId,
        cond: PredId,
        body: StmtId,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<StmtId, VerifyError> {
        self.pred(invariant)?;
        self.pred(cond)?;
        self.stmt(body)?;
        self.push_stmt(Stmt::While { invariant, cond, body }, alloc)
    }

    pub fn index_check(
        &mut self,
        idx: ExprId,
        len: ExprId,
        label: u32,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<StmtId, VerifyError> {
        self.expr(idx)?;
        self.expr(len)?;
        self.push_stmt(Stmt::IndexCheck { idx, len, label }, alloc)
    }

    pub fn disjoint_check(
        &mut self,
        i: ExprId,
        j: ExprId,
        label: u32,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<StmtId, VerifyError> {
        self.expr(i)?;
        self.expr(j)?;
        self.push_stmt(Stmt::DisjointCheck { i, j, label }, alloc)
    }

    pub fn non_overflow_check(
        &mut self,
        expr: ExprId,
        min: i128,
        max: i128,
        label: u32,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<StmtId, VerifyError> {
        self.expr(expr)?;
        self.push_stmt(Stmt::NonOverflowCheck { expr, min, max, label }, alloc)
    }

    pub fn assert_stmt(
        &mut self,
        pred: PredId,
        label: u32,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<StmtId, VerifyError> {
        self.pred(pred)?;
        self.push_stmt(Stmt::Assert { pred, label }, alloc)
    }

    pub fn assume_stmt(
        &mut self,
        pred: PredId,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<StmtId, VerifyError> {
        self.pred(pred)?;
        self.push_stmt(Stmt::Assume { pred }, alloc)
    }

    // ---- Direct Concrete Model Evaluation (for counterexample self-check & oracles) ----

    /// Evaluates `expr` against a concrete [`Model`], returning `None` if a symbol is missing,
    /// depth is exceeded, or `i128` arithmetic overflows.
    pub fn eval_expr(&self, expr: ExprId, model: &Model<'_>) -> Option<i128> {
        self.eval_expr_depth(expr, model, 0)
    }

    fn eval_expr_depth(&self, expr: ExprId, model: &Model<'_>, depth: u32) -> Option<i128> {
        if depth > self.limits.max_depth {
            return None;
        }
        match self.expr(expr).ok()? {
            Expr::Const(c) => Some(c),
            Expr::Var(v) => model.var_value(v),
            Expr::Len(v) => model.len_value(v),
            Expr::Add(a, b) => {
                let va = self.eval_expr_depth(a, model, depth + 1)?;
                let vb = self.eval_expr_depth(b, model, depth + 1)?;
                va.checked_add(vb)
            }
            Expr::Sub(a, b) => {
                let va = self.eval_expr_depth(a, model, depth + 1)?;
                let vb = self.eval_expr_depth(b, model, depth + 1)?;
                va.checked_sub(vb)
            }
            Expr::Neg(a) => self.eval_expr_depth(a, model, depth + 1)?.checked_neg(),
            Expr::Mul(a, b) => {
                let va = self.eval_expr_depth(a, model, depth + 1)?;
                let vb = self.eval_expr_depth(b, model, depth + 1)?;
                va.checked_mul(vb)
            }
            Expr::App { func, arg } => {
                let va = self.eval_expr_depth(arg, model, depth + 1)?;
                model.app_value(func, va)
            }
            Expr::App2 { func, lhs, rhs } => {
                let vl = self.eval_expr_depth(lhs, model, depth + 1)?;
                let vr = self.eval_expr_depth(rhs, model, depth + 1)?;
                model.app2_value(func, vl, vr)
            }
        }
    }

    /// Evaluates `pred` against a concrete [`Model`].
    pub fn eval_pred(&self, pred: PredId, model: &Model<'_>) -> Option<bool> {
        self.eval_pred_depth(pred, model, 0)
    }

    fn eval_pred_depth(&self, pred: PredId, model: &Model<'_>, depth: u32) -> Option<bool> {
        if depth > self.limits.max_depth {
            return None;
        }
        match self.pred(pred).ok()? {
            Pred::True => Some(true),
            Pred::False => Some(false),
            Pred::Cmp { op, lhs, rhs } => {
                let vl = self.eval_expr_depth(lhs, model, depth + 1)?;
                let vr = self.eval_expr_depth(rhs, model, depth + 1)?;
                Some(op.eval(vl, vr))
            }
            Pred::Not(p) => Some(!self.eval_pred_depth(p, model, depth + 1)?),
            Pred::And(a, b) => {
                let va = self.eval_pred_depth(a, model, depth + 1)?;
                let vb = self.eval_pred_depth(b, model, depth + 1)?;
                Some(va && vb)
            }
            Pred::Or(a, b) => {
                let va = self.eval_pred_depth(a, model, depth + 1)?;
                let vb = self.eval_pred_depth(b, model, depth + 1)?;
                Some(va || vb)
            }
            Pred::Implies(a, b) => {
                let va = self.eval_pred_depth(a, model, depth + 1)?;
                let vb = self.eval_pred_depth(b, model, depth + 1)?;
                Some(!va || vb)
            }
        }
    }

    /// Computes a deterministic BLAKE3 digest of a predicate's full AST structure and sorts.
    pub(crate) fn hash_pred_into(
        &self,
        pred: PredId,
        hasher: &mut blaze_blake3::Hasher,
        depth: u32,
    ) -> Result<(), VerifyError> {
        if depth > self.limits.max_depth {
            return Err(VerifyError::DepthExceeded { depth, limit: self.limits.max_depth });
        }
        match self.pred(pred)? {
            Pred::True => {
                hasher.update(&[0u8]);
            }
            Pred::False => {
                hasher.update(&[1u8]);
            }
            Pred::Cmp { op, lhs, rhs } => {
                let tag = match op {
                    CmpOp::Lt => 2u8,
                    CmpOp::Le => 3u8,
                    CmpOp::Eq => 4u8,
                    CmpOp::Ne => 5u8,
                    CmpOp::Gt => 6u8,
                    CmpOp::Ge => 7u8,
                };
                hasher.update(&[tag]);
                self.hash_expr_into(lhs, hasher, depth + 1)?;
                self.hash_expr_into(rhs, hasher, depth + 1)?;
            }
            Pred::Not(inner) => {
                hasher.update(&[8u8]);
                self.hash_pred_into(inner, hasher, depth + 1)?;
            }
            Pred::And(a, b) => {
                hasher.update(&[9u8]);
                self.hash_pred_into(a, hasher, depth + 1)?;
                self.hash_pred_into(b, hasher, depth + 1)?;
            }
            Pred::Or(a, b) => {
                hasher.update(&[10u8]);
                self.hash_pred_into(a, hasher, depth + 1)?;
                self.hash_pred_into(b, hasher, depth + 1)?;
            }
            Pred::Implies(a, b) => {
                hasher.update(&[11u8]);
                self.hash_pred_into(a, hasher, depth + 1)?;
                self.hash_pred_into(b, hasher, depth + 1)?;
            }
        }
        Ok(())
    }

    fn hash_expr_into(
        &self,
        expr: ExprId,
        hasher: &mut blaze_blake3::Hasher,
        depth: u32,
    ) -> Result<(), VerifyError> {
        if depth > self.limits.max_depth {
            return Err(VerifyError::DepthExceeded { depth, limit: self.limits.max_depth });
        }
        match self.expr(expr)? {
            Expr::Const(c) => {
                hasher.update(&[20u8]);
                hasher.update(&c.to_le_bytes());
            }
            Expr::Var(v) => {
                hasher.update(&[21u8]);
                hasher.update(&v.0.to_le_bytes());
                let info = self.var_info(v)?;
                hash_sort(info.sort, hasher);
            }
            Expr::Len(v) => {
                hasher.update(&[22u8]);
                hasher.update(&v.0.to_le_bytes());
            }
            Expr::Add(a, b) => {
                hasher.update(&[23u8]);
                self.hash_expr_into(a, hasher, depth + 1)?;
                self.hash_expr_into(b, hasher, depth + 1)?;
            }
            Expr::Sub(a, b) => {
                hasher.update(&[24u8]);
                self.hash_expr_into(a, hasher, depth + 1)?;
                self.hash_expr_into(b, hasher, depth + 1)?;
            }
            Expr::Neg(a) => {
                hasher.update(&[25u8]);
                self.hash_expr_into(a, hasher, depth + 1)?;
            }
            Expr::Mul(a, b) => {
                hasher.update(&[26u8]);
                self.hash_expr_into(a, hasher, depth + 1)?;
                self.hash_expr_into(b, hasher, depth + 1)?;
            }
            Expr::App { func, arg } => {
                hasher.update(&[27u8]);
                hasher.update(&func.0.to_le_bytes());
                self.hash_expr_into(arg, hasher, depth + 1)?;
            }
            Expr::App2 { func, lhs, rhs } => {
                hasher.update(&[28u8]);
                hasher.update(&func.0.to_le_bytes());
                self.hash_expr_into(lhs, hasher, depth + 1)?;
                self.hash_expr_into(rhs, hasher, depth + 1)?;
            }
        }
        Ok(())
    }
}

impl<'id> DropWith<&BrandedAlloc<'id, Alloc<'_>>> for VerifyIr<'id> {
    #[inline]
    fn drop_with(self, alloc: &BrandedAlloc<'id, Alloc<'_>>) {
        self.free(alloc);
    }
}

fn hash_sort(sort: IntSort, hasher: &mut blaze_blake3::Hasher) {
    match sort {
        IntSort::Int => {
            hasher.update(&[0u8]);
        }
        IntSort::Nat => {
            hasher.update(&[1u8]);
        }
        IntSort::I64 => {
            hasher.update(&[2u8]);
        }
        IntSort::U64 => {
            hasher.update(&[3u8]);
        }
        IntSort::Range { min, max } => {
            hasher.update(&[4u8]);
            hasher.update(&min.to_le_bytes());
            hasher.update(&max.to_le_bytes());
        }
    }
}

pub(crate) fn format_u32_decimal(mut n: u32, buf: &mut [u8; 12]) -> usize {
    if n == 0 {
        buf[0] = b'0';
        return 1;
    }
    let mut tmp = [0u8; 12];
    let mut len = 0;
    while n > 0 {
        tmp[len] = b'0' + u8::try_from(n % 10).expect("decimal digit is below 10");
        n /= 10;
        len += 1;
    }
    let mut i = 0;
    while i < len {
        buf[i] = tmp[len - 1 - i];
        i += 1;
    }
    len
}
