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
use blaze_own::{Alloc, Brand, BrandedAlloc, DropWith, FixedVec};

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
    /// Boolean represented by 0 (false) or 1 (true).
    Bool,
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
            IntSort::Bool => (Some(0), Some(1)),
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

impl VarInfo {
    /// Source of a widened loop variable. Its word width and signedness
    /// survive havoc, while entry refinements must be proved again.
    pub fn havoc_source(&self, id: VarId) -> Option<VarId> {
        if self.synthetic && self.sort == IntSort::Int && self.source_var != id {
            Some(self.source_var)
        } else {
            None
        }
    }
}

/// Arity of an uninterpreted function symbol.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(transparent)]
pub struct FuncArity(pub u8);

impl FuncArity {
    pub const ZERO: Self = Self(0);
    pub const UNARY: Self = Self(1);
    pub const BINARY: Self = Self(2);

    pub const fn new(count: u8) -> Self {
        Self(count)
    }
}

/// Metadata for an uninterpreted function symbol.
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
    /// Ordered operands in the arena's application argument pool.
    App { func: FuncSymId, args_start: u32, args_len: u16 },
    /// Only the selected arm is evaluated.
    Ite { cond: PredId, then_expr: ExprId, else_expr: ExprId },
    /// Embed a proposition as 0 or 1.
    Bool(PredId),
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
    /// Trusted in executable code (e.g., a proven callee postcondition or refinement).
    /// A proof body must establish this predicate before exporting a lemma.
    Assume { pred: PredId },
    /// A proof call. VC generation instantiates the registered contract,
    /// never trusting caller-supplied predicates as proof of a lemma.
    Call {
        callee: FuncSymId,
        args_start: u32,
        args_len: u16,
        requires: PredId,
        ensures: PredId,
        is_recursive: bool,
        measure: Option<ExprId>,
        label: u32,
    },
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum FnMode {
    Exec,
    Proof,
    Spec,
}

/// Function contract verified by `blaze-verify` (`requires` / `ensures` + structured body).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FnContract {
    pub mode: FnMode,
    pub params_start: u32,
    pub params_len: u16,
    pub decreases: Option<ExprId>,
    pub self_symbol: Option<FuncSymId>,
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
    /// Exceeded `VerifyLimits::max_vcs`. Reports the attempted count saturated at `u32::MAX`.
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
    MissingDecreases { func: FuncSymId },
    MutualRecursionUnsupported { func_a: FuncSymId, func_b: FuncSymId },
    InvalidSpecDef { func: FuncSymId },
    SubstitutionArity { params: usize, args: usize },
    NonVariableLength { var: VarId, replacement: ExprId },
    TooManyArguments { count: usize },
    /// The supplied argument count differs from the declared arity.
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

    pub(crate) fn step(&mut self) -> Result<(), VerifyError> {
        self.charge(1).map_err(|(used, limit)| VerifyError::StepBudgetExhausted { used, limit })
    }

    /// Charges `cost` steps; returns `Err((used, limit))` if the budget would be exceeded.
    #[inline]
    pub fn charge(&mut self, cost: u32) -> Result<(), (u32, u32)> {
        if let Some(next) = self.used.checked_add(cost).filter(|&n| n <= self.limit) {
            self.used = next;
            Ok(())
        } else {
            self.used = self.limit;
            Err((self.limit, self.limit))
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
    /// Concrete argument values in the model's argument pool.
    App { func: FuncSymId, args_start: u32, args_len: u16 },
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
    app_args: CompactVec<i128>,
}

impl<'id> Model<'id> {
    /// Creates an empty model.
    #[inline]
    pub const fn empty() -> Model<'id> {
        Model { _brand: PhantomData, bindings: CompactVec::new(), app_args: CompactVec::new() }
    }

    /// Creates a model from pre-built bindings.
    #[inline]
    pub(crate) fn from_bindings(
        bindings: CompactVec<ModelBinding>,
        app_args: CompactVec<i128>,
    ) -> Model<'id> {
        Model { _brand: PhantomData, bindings, app_args }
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
        self.app_n_value(func, &[arg])
    }

    /// Looks up a binary uninterpreted function's concrete value `func(lhs, rhs)`.
    pub fn app2_value(&self, func: FuncSymId, lhs: i128, rhs: i128) -> Option<i128> {
        self.app_n_value(func, &[lhs, rhs])
    }

    pub fn app_args(&self, start: u32, len: u16) -> &[i128] {
        pool_slice(self.app_args.as_slice(), start, len)
    }

    pub fn app_n_value(&self, func: FuncSymId, args: &[i128]) -> Option<i128> {
        for binding in self.bindings() {
            if let ModelKey::App { func: symbol, args_start, args_len } = binding.key {
                if symbol == func && usize::from(args_len) == args.len()
                    && self.app_args(args_start, args_len) == args
                {
                    return Some(binding.value);
                }
            }
        }
        None
    }

    /// Looks up any [`ModelKey`] in the model.
    pub fn lookup(&self, key: ModelKey) -> Option<i128> {
        self.bindings().iter().find(|binding| binding.key == key).map(|binding| binding.value)
    }

    /// Releases the model's backing allocation explicitly.
    #[inline]
    #[blaze::consumes]
    pub fn free(self, alloc: &BrandedAlloc<'id, Alloc<'_>>) {
        self.bindings.drop_with(*alloc.alloc());
        self.app_args.drop_with(*alloc.alloc());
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

pub(crate) fn pool_slice<T>(pool: &[T], start: u32, len: u16) -> &[T] {
    let Ok(offset) = usize::try_from(start) else { return &[] };
    match pool.get(offset..).and_then(|tail| tail.get(..usize::from(len))) {
        Some(items) => items,
        None => &[],
    }
}

/// One cursor per ancestor keeps the traversal stack independent of function arity.
/// Evaluation and hashing are allocation-free, even for DAGs with many shared nodes.
#[derive(Clone, Copy)]
enum Term {
    Expr(Expr),
    Pred(Pred),
}

const WALK_DEPTH: usize = 256;

impl Term {
    fn child(self, ir: &VerifyIr<'_>, index: usize) -> Result<Option<Self>, VerifyError> {
        let expr = |id| ir.expr(id).map(|e| Some(Self::Expr(e)));
        let pred = |id| ir.pred(id).map(|p| Some(Self::Pred(p)));
        match self {
            Self::Expr(Expr::Var(_) | Expr::Len(_) | Expr::Const(_))
            | Self::Pred(Pred::True | Pred::False) => Ok(None),
            Self::Expr(Expr::Neg(a)) => if index == 0 { expr(a) } else { Ok(None) },
            Self::Expr(Expr::Bool(a)) | Self::Pred(Pred::Not(a)) => {
                if index == 0 { pred(a) } else { Ok(None) }
            }
            Self::Expr(Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b))
            | Self::Pred(Pred::Cmp { lhs: a, rhs: b, .. }) => match index {
                0 => expr(a),
                1 => expr(b),
                _ => Ok(None),
            },
            Self::Pred(Pred::And(a, b) | Pred::Or(a, b) | Pred::Implies(a, b)) => match index {
                0 => pred(a),
                1 => pred(b),
                _ => Ok(None),
            },
            Self::Expr(Expr::Ite { cond, then_expr, else_expr }) => match index {
                0 => pred(cond),
                1 => expr(then_expr),
                2 => expr(else_expr),
                _ => Ok(None),
            },
            Self::Expr(Expr::App { args_start, args_len, .. }) => {
                match ir.app_args(args_start, args_len).get(index) {
                    Some(&arg) => expr(arg),
                    None => Ok(None),
                }
            }
        }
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
    app_args: CompactVec<ExprId>,
    contract_params: CompactVec<VarId>,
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
            app_args: CompactVec::new(),
            contract_params: CompactVec::new(),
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
    #[blaze::consumes]
    pub fn free(self, alloc: &BrandedAlloc<'id, Alloc<'_>>) {
        self.vars.drop_with(*alloc.alloc());
        self.funcs.drop_with(*alloc.alloc());
        self.names.drop_with(*alloc.alloc());
        self.exprs.drop_with(*alloc.alloc());
        self.app_args.drop_with(*alloc.alloc());
        self.contract_params.drop_with(*alloc.alloc());
        self.preds.drop_with(*alloc.alloc());
        self.stmts.drop_with(*alloc.alloc());
        self.stmt_items.drop_with(*alloc.alloc());
    }

    /// Number of declared variables.
    #[inline]
    pub fn var_count(&self) -> u32 {
        u32::try_from(self.vars.len()).unwrap_or(u32::MAX)
    }

    /// Number of declared uninterpreted functions.
    #[inline]
    pub fn func_count(&self) -> u32 {
        u32::try_from(self.funcs.len()).unwrap_or(u32::MAX)
    }

    /// Number of expression nodes.
    #[inline]
    pub fn expr_count(&self) -> u32 {
        u32::try_from(self.exprs.len()).unwrap_or(u32::MAX)
    }

    /// Number of predicate nodes.
    #[inline]
    pub fn pred_count(&self) -> u32 {
        u32::try_from(self.preds.len()).unwrap_or(u32::MAX)
    }

    /// Number of statement nodes.
    #[inline]
    pub fn stmt_count(&self) -> u32 {
        u32::try_from(self.stmts.len()).unwrap_or(u32::MAX)
    }

    fn total_nodes(&self) -> u32 {
        self.expr_count().saturating_add(self.pred_count()).saturating_add(self.stmt_count())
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
        match core::str::from_utf8(pool_slice(self.names.as_slice(), offset, len)) {
            Ok(s) => s,
            Err(_) => "",
        }
    }

    /// Declares a symbolic variable with the given name and [`IntSort`].
    pub fn add_var(
        &mut self,
        name: &str,
        sort: IntSort,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<VarId, VerifyError> {
        self.declare_var(name, sort, false, alloc)
    }

    /// A synthetic variable with its own source identity.
    pub fn fresh_var(
        &mut self,
        sort: IntSort,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<VarId, VerifyError> {
        let mut digits = [0u8; 12];
        let len = format_u32_decimal(self.var_count(), &mut digits);
        let bytes = digits.get(..len).ok_or(VerifyError::AllocFailure)?;
        let name = core::str::from_utf8(bytes).map_err(|_| VerifyError::AllocFailure)?;
        self.declare_var(name, sort, true, alloc)
    }

    fn declare_var(
        &mut self,
        name: &str,
        sort: IntSort,
        synthetic: bool,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<VarId, VerifyError> {
        let count = self.var_count();
        // An empty sort would add contradictory background edges to every query.
        if matches!(sort, IntSort::Range { min, max } if min > max) {
            return Err(VerifyError::InvalidVar { var: VarId(count), count });
        }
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
                synthetic,
                source_var: id,
            }).map_err(|_| VerifyError::AllocFailure)?;
        }
        Ok(id)
    }

    /// Synthesizes a fresh havoc variable (e.g., for loop iteration/exit).
    pub(crate) fn add_synthetic_var(
        &mut self,
        base: VarId,
        sort: IntSort,
        suffix: &str,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<VarId, VerifyError> {
        let info = self.var_info(base)?;
        let count = self.var_count();
        if count >= self.limits.max_vars {
            return Err(VerifyError::TooManyVars { count, limit: self.limits.max_vars });
        }
        let offset = u32::try_from(self.names.len()).map_err(|_| VerifyError::AllocFailure)?;
        let base_start = usize::try_from(info.name_offset).map_err(|_| VerifyError::AllocFailure)?;
        let base_len = usize::from(info.name_len);
        // Copy base name bytes safely without overlapping slices.
        let suffix_bytes = suffix.as_bytes();
        let mut idx_buf = [0u8; 12];
        let idx_len = format_u32_decimal(count, &mut idx_buf);
        let digits = idx_buf.get(..idx_len).ok_or(VerifyError::AllocFailure)?;
        let total_len = base_len.saturating_add(suffix_bytes.len()).saturating_add(idx_len);
        let name_len = u16::try_from(total_len)
            .map_err(|_| VerifyError::NameTooLong { len: total_len })?;
        let id = VarId(count);
        with alloc = *alloc.alloc() {
            self.vars.try_reserve(1).map_err(|_| VerifyError::AllocFailure)?;
            self.names.try_reserve(total_len).map_err(|_| VerifyError::AllocFailure)?;
            for i in 0..base_len {
                let index = base_start.checked_add(i).ok_or(VerifyError::AllocFailure)?;
                let b = *self.names.as_slice().get(index).ok_or(VerifyError::AllocFailure)?;
                self.names.try_push(b).map_err(|_| VerifyError::AllocFailure)?;
            }
            self.names.try_extend_from_slice(suffix_bytes).map_err(|_| VerifyError::AllocFailure)?;
            self.names.try_extend_from_slice(digits)
                .map_err(|_| VerifyError::AllocFailure)?;
            self.vars.try_push(VarInfo {
                name_offset: offset,
                name_len,
                sort,
                synthetic: true,
                source_var: base,
            }).map_err(|_| VerifyError::AllocFailure)?;
        }
        Ok(id)
    }

    /// Declares an uninterpreted function symbol of the given arity.
    pub fn add_func(
        &mut self,
        name: &str,
        arity: FuncArity,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<FuncSymId, VerifyError> {
        let count = self.func_count();
        if count == u32::MAX {
            return Err(VerifyError::AllocFailure);
        }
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
        self.make_contract_full(name, FnMode::Exec, &[], requires, ensures, body, None, None, alloc)
    }

    pub fn make_contract_full(
        &mut self,
        name: &str,
        mode: FnMode,
        params: &[VarId],
        requires: PredId,
        ensures: PredId,
        body: StmtId,
        decreases: Option<ExprId>,
        self_symbol: Option<FuncSymId>,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<FnContract, VerifyError> {
        self.pred(requires)?;
        self.pred(ensures)?;
        self.stmt(body)?;
        if let Some(expr) = decreases {
            self.expr(expr)?;
        }
        if let Some(func) = self_symbol {
            self.check_arity(func, params.len())?;
        }
        for &var in params {
            self.var_info(var)?;
        }
        let params_start = u32::try_from(self.contract_params.len())
            .map_err(|_| VerifyError::AllocFailure)?;
        let params_len = u16::try_from(params.len()).map_err(|_| VerifyError::AllocFailure)?;
        with alloc = *alloc.alloc() { self.contract_params.try_reserve(params.len()) }
            .map_err(|_| VerifyError::AllocFailure)?;
        let (name_offset, name_len) = self.intern_name(name, alloc)?;
        with alloc = *alloc.alloc() { self.contract_params.try_extend_from_slice(params) }
            .map_err(|_| VerifyError::AllocFailure)?;
        Ok(FnContract {
            name_offset, name_len, mode, params_start, params_len, requires, ensures, body,
            decreases, self_symbol,
        })
    }

    pub fn contract_params(&self, contract: &FnContract) -> &[VarId] {
        pool_slice(self.contract_params.as_slice(), contract.params_start, contract.params_len)
    }

    pub(crate) fn validate_contract(
        &self,
        contract: &FnContract,
        checks: &mut StepBudget,
    ) -> Result<(), VerifyError> {
        let params = self.contract_params(contract);
        let expected = usize::from(contract.params_len);
        if params.len() != expected {
            return Err(VerifyError::SubstitutionArity { params: expected, args: params.len() });
        }
        for (i, &param) in params.iter().enumerate() {
            // Include the parameter itself as well as the preceding duplicate checks.
            let cost = u32::try_from(i).ok().and_then(|v| v.checked_add(1))
                .ok_or(VerifyError::TooManyArguments { count: expected })?;
            checks.charge(cost).map_err(|(used, limit)| VerifyError::StepBudgetExhausted { used, limit })?;
            if params.iter().take(i).any(|&previous| previous == param) {
                return Err(VerifyError::InvalidVar { var: param, count: self.var_count() });
            }
        }
        if let Some(func) = contract.self_symbol {
            self.check_arity(func, expected)?;
        }
        if let Some(measure) = contract.decreases {
            self.expr(measure)?;
        }
        if self.name_str(contract.name_offset, contract.name_len).len() != usize::from(contract.name_len) {
            return Err(VerifyError::NameTooLong { len: usize::from(contract.name_len) });
        }
        Ok(())
    }

    /// Returns metadata for `var`.
    #[inline]
    pub fn var_info(&self, var: VarId) -> Result<VarInfo, VerifyError> {
        pool_slice(self.vars.as_slice(), var.0, 1)
            .first()
            .copied()
            .ok_or(VerifyError::InvalidVar { var, count: self.var_count() })
    }

    /// Returns the name of `var`.
    #[inline]
    pub fn var_name(&self, var: VarId) -> &str {
        match self.var_info(var) {
            Ok(info) => self.name_str(info.name_offset, info.name_len),
            Err(_) => "",
        }
    }

    /// Returns metadata for `func`.
    #[inline]
    pub fn func_info(&self, func: FuncSymId) -> Result<FuncSymInfo, VerifyError> {
        pool_slice(self.funcs.as_slice(), func.0, 1)
            .first()
            .copied()
            .ok_or(VerifyError::InvalidFunc { func, count: self.func_count() })
    }

    /// Returns the name of `func`.
    #[inline]
    pub fn func_name(&self, func: FuncSymId) -> &str {
        match self.func_info(func) {
            Ok(info) => self.name_str(info.name_offset, info.name_len),
            Err(_) => "",
        }
    }

    /// Returns the expression node for `id`.
    #[inline]
    pub fn expr(&self, id: ExprId) -> Result<Expr, VerifyError> {
        pool_slice(self.exprs.as_slice(), id.0, 1)
            .first()
            .copied()
            .ok_or(VerifyError::InvalidExpr { expr: id, count: self.expr_count() })
    }

    /// Returns the predicate node for `id`.
    #[inline]
    pub fn pred(&self, id: PredId) -> Result<Pred, VerifyError> {
        pool_slice(self.preds.as_slice(), id.0, 1)
            .first()
            .copied()
            .ok_or(VerifyError::InvalidPred { pred: id, count: self.pred_count() })
    }

    /// Returns the statement node for `id`.
    #[inline]
    pub fn stmt(&self, id: StmtId) -> Result<Stmt, VerifyError> {
        pool_slice(self.stmts.as_slice(), id.0, 1)
            .first()
            .copied()
            .ok_or(VerifyError::InvalidStmt { stmt: id, count: self.stmt_count() })
    }

    /// Returns the child statement slice for a [`Stmt::Seq`].
    #[inline]
    pub fn seq_items(&self, start: u32, len: u32) -> &[StmtId] {
        let Ok(offset) = usize::try_from(start) else { return &[] };
        let Ok(count) = usize::try_from(len) else { return &[] };
        match self.stmt_items.as_slice().get(offset..).and_then(|tail| tail.get(..count)) {
            Some(items) => items,
            None => &[],
        }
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
        self.app_n(func, &[arg], alloc)
    }

    pub fn app2(
        &mut self,
        func: FuncSymId,
        lhs: ExprId,
        rhs: ExprId,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<ExprId, VerifyError> {
        self.app_n(func, &[lhs, rhs], alloc)
    }

    pub fn app_args(&self, start: u32, len: u16) -> &[ExprId] {
        pool_slice(self.app_args.as_slice(), start, len)
    }

    pub(crate) fn check_arity(&self, func: FuncSymId, count: usize) -> Result<u16, VerifyError> {
        let expected = self.func_info(func)?.arity;
        let got = FuncArity(u8::try_from(count)
            .map_err(|_| VerifyError::TooManyArguments { count })?);
        if expected != got {
            return Err(VerifyError::FuncArityMismatch { func, expected, got });
        }
        Ok(u16::from(got.0))
    }

    fn store_args(
        &mut self,
        func: FuncSymId,
        args: &[ExprId],
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<(u32, u16), VerifyError> {
        let len = self.check_arity(func, args.len())?;
        for &expr in args {
            self.expr(expr)?;
        }
        let start = u32::try_from(self.app_args.len()).map_err(|_| VerifyError::AllocFailure)?;
        // Every cursor into the list, including resumed argument walks, is a u32.
        start.checked_add(u32::from(len)).ok_or(VerifyError::AllocFailure)?;
        with alloc = *alloc.alloc() { self.app_args.try_extend_from_slice(args) }
            .map_err(|_| VerifyError::AllocFailure)?;
        Ok((start, len))
    }

    pub fn app_n(
        &mut self,
        func: FuncSymId,
        args: &[ExprId],
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<ExprId, VerifyError> {
        self.check_node_cap()?;
        with alloc = *alloc.alloc() { self.exprs.try_reserve(1) }
            .map_err(|_| VerifyError::AllocFailure)?;
        let (args_start, args_len) = self.store_args(func, args, alloc)?;
        self.push_expr(Expr::App { func, args_start, args_len }, alloc)
    }

    pub fn ite(
        &mut self,
        cond: PredId,
        then_expr: ExprId,
        else_expr: ExprId,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<ExprId, VerifyError> {
        self.pred(cond)?;
        self.expr(then_expr)?;
        self.expr(else_expr)?;
        self.push_expr(Expr::Ite { cond, then_expr, else_expr }, alloc)
    }

    pub fn bool_expr(
        &mut self,
        pred: PredId,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<ExprId, VerifyError> {
        self.pred(pred)?;
        self.push_expr(Expr::Bool(pred), alloc)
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

    pub fn proof_call(
        &mut self,
        callee: FuncSymId,
        args: &[ExprId],
        requires: PredId,
        ensures: PredId,
        label: u32,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<StmtId, VerifyError> {
        self.push_call(callee, args, requires, ensures, false, None, label, alloc)
    }

    pub fn recursive_call(
        &mut self,
        callee: FuncSymId,
        args: &[ExprId],
        requires: PredId,
        ensures: PredId,
        measure: Option<ExprId>,
        label: u32,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<StmtId, VerifyError> {
        self.push_call(callee, args, requires, ensures, true, measure, label, alloc)
    }

    fn push_call(
        &mut self,
        callee: FuncSymId,
        args: &[ExprId],
        requires: PredId,
        ensures: PredId,
        is_recursive: bool,
        measure: Option<ExprId>,
        label: u32,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<StmtId, VerifyError> {
        self.pred(requires)?;
        self.pred(ensures)?;
        if let Some(expr) = measure {
            self.expr(expr)?;
        }
        self.check_node_cap()?;
        with alloc = *alloc.alloc() { self.stmts.try_reserve(1) }
            .map_err(|_| VerifyError::AllocFailure)?;
        let (args_start, args_len) = self.store_args(callee, args, alloc)?;
        self.push_stmt(Stmt::Call {
            callee, args_start, args_len, requires, ensures, is_recursive, measure, label,
        }, alloc)
    }

    // ---- Direct Concrete Model Evaluation (for counterexample self-check & oracles) ----

    /// Evaluates `expr` against a concrete [`Model`], returning `None` if a symbol is missing,
    /// traversal fuel or stack space is exhausted, or `i128` arithmetic overflows.
    pub fn eval_expr(&self, expr: ExprId, model: &Model<'_>) -> Option<i128> {
        let Ok(node) = self.expr(expr) else { return None };
        self.evaluate(Term::Expr(node), model, None, &mut StepBudget::new(self.limits.max_steps))
    }

    /// Evaluates `pred` against a concrete [`Model`].
    pub fn eval_pred(&self, pred: PredId, model: &Model<'_>) -> Option<bool> {
        let Ok(node) = self.pred(pred) else { return None };
        Some(self.evaluate(Term::Pred(node), model, None, &mut StepBudget::new(self.limits.max_steps))? != 0)
    }

    /// Replay the original goal, evaluating only calls reached on the concrete
    /// path. Every observed UF value must agree with its definition, including
    /// calls reached inside a residual body. Exhaustion never confirms a model.
    pub(crate) fn refutes_with_specs(
        &self,
        pred: PredId,
        model: &Model<'_>,
        env: &crate::spec::SpecEnv<'id>,
        steps: &mut StepBudget,
    ) -> Result<bool, VerifyError> {
        Ok(self.evaluate(Term::Pred(self.pred(pred)?), model, Some(env), steps) == Some(0))
    }

    fn evaluate(
        &self,
        root: Term,
        model: &Model<'_>,
        env: Option<&crate::spec::SpecEnv<'id>>,
        steps: &mut StepBudget,
    ) -> Option<i128> {
        let mut parents = FixedVec::<(Term, usize), WALK_DEPTH>::new();
        let mut values = FixedVec::<i128, 1024>::new();
        // The actuals remain below the body's temporaries on the value stack.
        let mut calls = FixedVec::<(FuncSymId, usize), WALK_DEPTH>::new();
        let (mut term, mut next) = (root, 0usize);
        loop {
            if next == 0 {
                if steps.charge(1).is_err() { return None; }
                let Ok(depth) = u32::try_from(parents.len()) else { return None };
                if depth > self.limits.max_depth {
                    return None;
                }
            }
            // The controlling value has just been computed. Skip unselected
            // children, including any missing symbols or overflows there.
            let mut resume = next.checked_add(1)?;
            if next == 1 {
                if let Term::Expr(Expr::Ite { .. }) = term {
                    next = if values.pop()? != 0 { 1 } else { 2 };
                    resume = 3;
                } else if let Term::Pred(Pred::And(..) | Pred::Or(..) | Pred::Implies(..)) = term {
                    let left = values.pop()? != 0;
                    let short_circuit = if matches!(term, Term::Pred(Pred::Or(..))) {
                        left.then_some(1)
                    } else if matches!(term, Term::Pred(Pred::Implies(..))) {
                        (!left).then_some(1)
                    } else {
                        (!left).then_some(0)
                    };
                    if let Some(result) = short_circuit {
                        if values.try_push(result).is_err() {
                            return None;
                        }
                        next = 2;
                    }
                }
            }
            let Ok(child) = term.child(self, next) else { return None };
            if let Some(child) = child {
                if parents.try_push((term, resume)).is_err() { return None; }
                (term, next) = (child, 0);
                continue;
            }
            let result = match term {
                Term::Expr(Expr::Const(c)) => c,
                Term::Expr(Expr::Var(var)) => {
                    if let Some(&(func, start)) = calls.as_slice().last() {
                        let env = env?;
                        let params = env.spec_params(env.spec_def(func)?);
                        let index = params.iter().position(|&p| p == var)?;
                        *values.as_slice().get(start.checked_add(index)?)?
                    } else {
                        model.var_value(var)?
                    }
                }
                // Integer actuals alone do not carry the identity of a slice.
                Term::Expr(Expr::Len(_)) if !calls.as_slice().is_empty() => return None,
                Term::Expr(Expr::Len(var)) => model.len_value(var)?,
                Term::Expr(Expr::Neg(_)) => values.pop()?.checked_neg()?,
                Term::Expr(Expr::Add(..)) => values.pop()?.checked_add(values.pop()?)?,
                Term::Expr(Expr::Mul(..)) => values.pop()?.checked_mul(values.pop()?)?,
                Term::Expr(Expr::Sub(..)) => {
                    let rhs = values.pop()?;
                    values.pop()?.checked_sub(rhs)?
                }
                Term::Expr(Expr::App { func, args_len, .. }) => {
                    let arity = usize::from(args_len);
                    let (start, value) = if let Some(def) = env.and_then(|e| e.spec_def(func)) {
                        if next == arity {
                            let base = values.len().checked_sub(arity)?;
                            let params = env?.spec_params(def);
                            if params.len() != arity { return None; }
                            for (&param, &arg) in params.iter().zip(values.as_slice().get(base..)?) {
                                let Ok(info) = self.var_info(param) else { return None };
                                if !info.sort.contains(arg) { return None; }
                            }
                            if calls.try_push((func, base)).is_err()
                                || parents.try_push((term, arity.checked_add(1)?)).is_err()
                            {
                                return None;
                            }
                            let Ok(body) = self.expr(def.body) else { return None };
                            (term, next) = (Term::Expr(body), 0);
                            continue;
                        }
                        let (_, base) = calls.pop()?;
                        let actual = values.pop()?;
                        let args = values.as_slice().get(base..)?;
                        if model.app_n_value(func, args).is_some_and(|v| v != actual) {
                            return None;
                        }
                        (base, actual)
                    } else {
                        let base = values.len().checked_sub(arity)?;
                        (base, model.app_n_value(func, values.as_slice().get(base..)?)?)
                    };
                    values.truncate(start);
                    value
                }
                Term::Pred(Pred::True) => 1,
                Term::Pred(Pred::False) => 0,
                Term::Pred(Pred::Cmp { op, .. }) => {
                    let rhs = values.pop()?;
                    i128::from(op.eval(values.pop()?, rhs))
                }
                Term::Pred(Pred::Not(_)) => i128::from(values.pop()? == 0),
                Term::Expr(Expr::Ite { .. } | Expr::Bool(_))
                | Term::Pred(Pred::And(..) | Pred::Or(..) | Pred::Implies(..)) => values.pop()?,
            };
            let Some(parent) = parents.pop() else { return Some(result) };
            if values.try_push(result).is_err() { return None; }
            (term, next) = parent;
        }
    }

    /// Computes a deterministic BLAKE3 digest of a predicate's full AST structure and sorts.
    pub(crate) fn hash_pred_into(
        &self,
        pred: PredId,
        hasher: &mut blaze_blake3::Hasher,
        depth: u32,
    ) -> Result<(), VerifyError> {
        self.hash_term_into(Term::Pred(self.pred(pred)?), hasher, depth)
    }

    pub(crate) fn hash_expr_into(
        &self,
        expr: ExprId,
        hasher: &mut blaze_blake3::Hasher,
        depth: u32,
    ) -> Result<(), VerifyError> {
        self.hash_term_into(Term::Expr(self.expr(expr)?), hasher, depth)
    }

    fn hash_term_into(
        &self,
        mut term: Term,
        hasher: &mut blaze_blake3::Hasher,
        depth: u32,
    ) -> Result<(), VerifyError> {
        let mut parents = FixedVec::<(Term, usize), WALK_DEPTH>::new();
        let mut next = 0usize;
        let mut budget = StepBudget::new(self.limits.max_steps);
        let cap = u32::try_from(WALK_DEPTH).map_err(|_| VerifyError::AllocFailure)?;
        let limit = self.limits.max_depth.min(depth.saturating_add(cap));
        let mut level = depth;
        loop {
            if next == 0 {
                if level > limit {
                    return Err(VerifyError::DepthExceeded { depth: level, limit });
                }
                budget.step()?;
                match term {
                    Term::Pred(pred) => Self::hash_pred_tag(pred, hasher),
                    Term::Expr(expr) => self.hash_expr_tag(expr, hasher)?,
                }
            }
            if let Some(child) = term.child(self, next)? {
                level = level.checked_add(1).ok_or(VerifyError::DepthExceeded { depth: level, limit })?;
                parents.try_push((term, next.checked_add(1).ok_or(VerifyError::DepthExceeded { depth: level, limit })?))
                    .map_err(|_| VerifyError::DepthExceeded { depth: level, limit })?;
                (term, next) = (child, 0);
            } else if let Some(parent) = parents.pop() {
                level = level.checked_sub(1).ok_or(VerifyError::DepthExceeded { depth: level, limit })?;
                (term, next) = parent;
            } else {
                return Ok(());
            }
        }
    }

    fn hash_pred_tag(pred: Pred, hasher: &mut blaze_blake3::Hasher) {
        match pred {
            Pred::True => {
                hasher.update(&[0u8]);
            }
            Pred::False => {
                hasher.update(&[1u8]);
            }
            Pred::Cmp { op, .. } => {
                let tag = match op {
                    CmpOp::Lt => 2u8,
                    CmpOp::Le => 3u8,
                    CmpOp::Eq => 4u8,
                    CmpOp::Ne => 5u8,
                    CmpOp::Gt => 6u8,
                    CmpOp::Ge => 7u8,
                };
                hasher.update(&[tag]);
            }
            Pred::Not(_) => {
                hasher.update(&[8u8]);
            }
            Pred::And(..) => {
                hasher.update(&[9u8]);
            }
            Pred::Or(..) => {
                hasher.update(&[10u8]);
            }
            Pred::Implies(..) => {
                hasher.update(&[11u8]);
            }
        }
    }

    fn hash_expr_tag(
        &self,
        expr: Expr,
        hasher: &mut blaze_blake3::Hasher,
    ) -> Result<(), VerifyError> {
        match expr {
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
                hash_sort(self.var_info(v)?.sort, hasher);
            }
            Expr::Add(..) => {
                hasher.update(&[23u8]);
            }
            Expr::Sub(..) => {
                hasher.update(&[24u8]);
            }
            Expr::Neg(_) => {
                hasher.update(&[25u8]);
            }
            Expr::Mul(..) => {
                hasher.update(&[26u8]);
            }
            Expr::App { func, args_len, .. } => {
                hasher.update(&[29u8]);
                let info = self.func_info(func)?;
                hasher.update(&info.name_len.to_le_bytes());
                hasher.update(self.func_name(func).as_bytes());
                hasher.update(&func.0.to_le_bytes());
                hasher.update(&args_len.to_le_bytes());
            }
            Expr::Ite { .. } => {
                hasher.update(&[30u8]);
            }
            Expr::Bool(_) => {
                hasher.update(&[31u8]);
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

pub(crate) fn hash_sort(sort: IntSort, hasher: &mut blaze_blake3::Hasher) {
    match sort {
        IntSort::Bool => {
            hasher.update(&[5u8]);
        }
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

pub(crate) fn format_u32_decimal(n: u32, buf: &mut [u8; 12]) -> usize {
    format_decimal(u64::from(n), buf)
}

pub(crate) fn format_u64_decimal(n: u64, buf: &mut [u8; 20]) -> usize {
    format_decimal(n, buf)
}

// The callers supply 12 bytes for u32 and 20 for u64. The remainder is at most
// nine and each iteration consumes one buffer slot, so neither addition wraps.
fn format_decimal(mut n: u64, buf: &mut [u8]) -> usize {
    let mut len = 0usize;
    for slot in buf.iter_mut() {
        let [digit, ..] = (n % 10).to_le_bytes();
        *slot = b'0'.wrapping_add(digit);
        len = len.wrapping_add(1);
        n /= 10;
        if n == 0 {
            break;
        }
    }
    if let Some(digits) = buf.get_mut(..len) {
        digits.reverse();
    }
    len
}
