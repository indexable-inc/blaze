//! Integer affine domains and proof tokens for loop scheduling and bounds checks.
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

use blaze_own::cap::Vec;
use blaze_own::{Alloc, DropWith, LinearGuard};
use core::fmt;

pub const MAX_DIMS: usize = 8;
pub const MAX_PARAMS: usize = 4;
pub const MAX_VARS: usize = 24;
pub const MAX_DOMAIN_CONSTRAINTS: usize = 24;
pub const MAX_SUBSCRIPTS: usize = 4;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AffineExpr {
    pub coeffs: [i64; MAX_DIMS],
    pub param_coeffs: [i64; MAX_PARAMS],
    pub constant: i64,
}

impl AffineExpr {
    pub const fn constant(constant: i64) -> Self {
        Self::linear([0; MAX_DIMS], [0; MAX_PARAMS], constant)
    }

    /// Constructs an iterator expression.
    ///
    /// # Panics
    ///
    /// Panics if `dim` is at least `MAX_DIMS`.
    pub const fn var(dim: usize) -> Self {
        // A zero expression for an invalid axis could certify a false proof.
        assert!(dim < MAX_DIMS);
        let mut expr = Self::constant(0);
        expr.coeffs[dim] = 1;
        expr
    }

    /// Reject out-of-range parameters so a zero expression cannot certify a false proof.
    pub fn param(index: usize) -> Result<Self, PolyhedralError> {
        let mut expr = Self::constant(0);
        *expr.param_coeffs.get_mut(index).ok_or(PolyhedralError::DimensionMismatch)? = 1;
        Ok(expr)
    }

    pub const fn linear(
        coeffs: [i64; MAX_DIMS],
        param_coeffs: [i64; MAX_PARAMS],
        constant: i64,
    ) -> Self {
        Self { coeffs, param_coeffs, constant }
    }

    pub fn checked_add(self, rhs: Self) -> Option<Self> {
        self.combine(rhs, i128::checked_add)
    }

    pub fn checked_sub(self, rhs: Self) -> Option<Self> {
        self.combine(rhs, i128::checked_sub)
    }

    fn combine(self, rhs: Self, op: fn(i128, i128) -> Option<i128>) -> Option<Self> {
        let combine = |a, b| i64::try_from(op(i128::from(a), i128::from(b))?).ok();
        let mut out = Self::constant(combine(self.constant, rhs.constant)?);
        for (dst, (a, b)) in out.coeffs.iter_mut().zip(self.coeffs.into_iter().zip(rhs.coeffs)) {
            *dst = combine(a, b)?;
        }
        for (dst, (a, b)) in out.param_coeffs.iter_mut()
            .zip(self.param_coeffs.into_iter().zip(rhs.param_coeffs))
        {
            *dst = combine(a, b)?;
        }
        Some(out)
    }

    pub fn scale(self, factor: i64) -> Option<Self> {
        let scale = |x| i64::try_from(i128::from(x).checked_mul(i128::from(factor))?).ok();
        let mut out = self;
        for coefficient in out.coeffs.iter_mut().chain(out.param_coeffs.iter_mut()) {
            *coefficient = scale(*coefficient)?;
        }
        out.constant = scale(out.constant)?;
        Some(out)
    }

    pub fn negate(self) -> Option<Self> {
        self.scale(-1)
    }

    fn fits(&self, depth: usize, params: usize) -> bool {
        depth <= MAX_DIMS && params <= MAX_PARAMS
            && self.coeffs.iter().skip(depth).all(|&a| a == 0)
            && self.param_coeffs.iter().skip(params).all(|&a| a == 0)
    }

    pub fn eval(&self, iters: &[i64], params: &[i64]) -> Option<i128> {
        if !self.fits(iters.len(), params.len()) {
            return None;
        }
        self.coeffs.iter().zip(iters).chain(self.param_coeffs.iter().zip(params))
            .try_fold(i128::from(self.constant), |sum, (&a, &x)| {
                sum.checked_add(i128::from(a).checked_mul(i128::from(x))?)
            })
    }
}

/// An affine expression constrained to be at most zero.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AffineConstraint {
    pub expr: AffineExpr,
}

impl AffineConstraint {
    const ZERO: Self = Self { expr: AffineExpr::constant(0) };

    pub fn le(lhs: AffineExpr, rhs: AffineExpr) -> Option<Self> {
        Some(Self { expr: lhs.checked_sub(rhs)? })
    }

    pub fn lt(lhs: AffineExpr, rhs: AffineExpr) -> Option<Self> {
        let mut expr = lhs;
        // Fuse the strictness adjustment with the constant subtraction before narrowing.
        expr.constant = 0;
        let mut rhs_terms = rhs;
        rhs_terms.constant = 0;
        expr = expr.checked_sub(rhs_terms)?;
        expr.constant = i64::try_from(
            i128::from(lhs.constant).checked_sub(i128::from(rhs.constant))?.checked_add(1)?,
        ).ok()?;
        Some(Self { expr })
    }

    pub fn ge(lhs: AffineExpr, rhs: AffineExpr) -> Option<Self> {
        Self::le(rhs, lhs)
    }

    pub fn gt(lhs: AffineExpr, rhs: AffineExpr) -> Option<Self> {
        Self::lt(rhs, lhs)
    }

    pub fn var_ge(dim: usize, lo: i64) -> Option<Self> {
        if dim >= MAX_DIMS {
            return None;
        }
        Self::ge(AffineExpr::var(dim), AffineExpr::constant(lo))
    }

    pub fn var_lt(dim: usize, hi: i64) -> Option<Self> {
        if dim >= MAX_DIMS {
            return None;
        }
        Self::lt(AffineExpr::var(dim), AffineExpr::constant(hi))
    }

    pub fn var_le(dim: usize, hi: i64) -> Option<Self> {
        if dim >= MAX_DIMS {
            return None;
        }
        Self::le(AffineExpr::var(dim), AffineExpr::constant(hi))
    }

    pub fn eval_satisfied(&self, iters: &[i64], params: &[i64]) -> Option<bool> {
        Some(self.expr.eval(iters, params)? <= 0)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LoopDomain {
    depth: u8,
    num_params: u8,
    constraints: [AffineConstraint; MAX_DOMAIN_CONSTRAINTS],
    len: u8,
}

impl LoopDomain {
    pub fn new(depth: u8, num_params: u8) -> Result<Self, PolyhedralError> {
        if depth == 0 || usize::from(depth) > MAX_DIMS || usize::from(num_params) > MAX_PARAMS {
            return Err(PolyhedralError::InvalidDomain);
        }
        Ok(Self { depth, num_params, constraints: [AffineConstraint::ZERO; MAX_DOMAIN_CONSTRAINTS], len: 0 })
    }

    pub const fn depth(&self) -> u8 {
        self.depth
    }

    pub const fn num_params(&self) -> u8 {
        self.num_params
    }

    pub fn constraints(&self) -> &[AffineConstraint] {
        // append commits len only after a checked copy into this array.
        self.constraints.split_at(usize::from(self.len)).0
    }

    pub fn add_constraint(&mut self, constraint: AffineConstraint) -> Result<(), PolyhedralError> {
        self.append(&[constraint])
    }

    fn append(&mut self, constraints: &[AffineConstraint]) -> Result<(), PolyhedralError> {
        if constraints.iter().any(|c| !self.fits(&c.expr)) {
            return Err(PolyhedralError::DimensionMismatch);
        }
        let start = usize::from(self.len);
        let end = start.checked_add(constraints.len()).ok_or(PolyhedralError::CapacityExceeded)?;
        let dst = self.constraints.get_mut(start..end).ok_or(PolyhedralError::CapacityExceeded)?;
        dst.copy_from_slice(constraints);
        let Ok(len) = u8::try_from(end) else {
            return Err(PolyhedralError::CapacityExceeded);
        };
        self.len = len;
        Ok(())
    }

    pub fn add_rect_bound(&mut self, dim: usize, lo: i64, hi_exclusive: i64) -> Result<(), PolyhedralError> {
        if dim >= usize::from(self.depth) {
            return Err(PolyhedralError::DimensionMismatch);
        }
        self.add_interval(AffineExpr::var(dim), lo, hi_exclusive)
    }

    pub fn add_param_bound(&mut self, index: usize, lo: i64, hi_exclusive: i64) -> Result<(), PolyhedralError> {
        if index >= usize::from(self.num_params) {
            return Err(PolyhedralError::DimensionMismatch);
        }
        self.add_interval(AffineExpr::param(index)?, lo, hi_exclusive)
    }

    fn add_interval(&mut self, expr: AffineExpr, lo: i64, hi: i64) -> Result<(), PolyhedralError> {
        if lo >= hi {
            return self.add_constraint(AffineConstraint { expr: AffineExpr::constant(1) });
        }
        let lower = AffineConstraint::ge(expr, AffineExpr::constant(lo)).ok_or(PolyhedralError::Overflow)?;
        let upper = AffineConstraint::lt(expr, AffineExpr::constant(hi)).ok_or(PolyhedralError::Overflow)?;
        self.append(&[lower, upper])
    }

    pub fn contains(&self, iters: &[i64], params: &[i64]) -> Option<bool> {
        if iters.len() != usize::from(self.depth) || params.len() != usize::from(self.num_params) {
            return None;
        }
        for c in self.constraints() {
            if !c.eval_satisfied(iters, params)? {
                return Some(false);
            }
        }
        Some(true)
    }

    fn fits(&self, expr: &AffineExpr) -> bool {
        expr.fits(usize::from(self.depth), usize::from(self.num_params))
    }

    /// Decides whether the domain contains an integer point within the given solver budget.
    pub fn feasibility(&self, budget: SolverBudget) -> Feasibility using alloc: Alloc<'_> {
        let mut rows = LinearGuard::new(Vec::from_slice(&[]), |rows: Vec<Row>| rows.drop_with(alloc));
        let mut solver = Solver::new(budget, SolverPolicy::SOUND);
        if append_domain(&mut rows, self, 0, usize::from(self.depth), &mut solver).is_none() {
            return solver.failure();
        }
        solver.run(&mut rows)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AccessKind {
    Read,
    Write,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AffineAccess {
    /// Alias class for the modeled storage. Potentially aliasing accesses must share an ID
    /// and express their subscripts in the same coordinate system.
    pub array_id: u32,
    pub kind: AccessKind,
    rank: u8,
    subscripts: [AffineExpr; MAX_SUBSCRIPTS],
}

impl AffineAccess {
    const fn new(array_id: u32, kind: AccessKind, x: AffineExpr, y: Option<AffineExpr>) -> Self {
        let zero = AffineExpr::constant(0);
        let (rank, second) = match y {
            Some(value) => (2, value),
            None => (1, zero),
        };
        Self { array_id, kind, rank, subscripts: [x, second, zero, zero] }
    }

    pub const fn read_1d(array_id: u32, x: AffineExpr) -> Self {
        Self::new(array_id, AccessKind::Read, x, None)
    }

    pub const fn write_1d(array_id: u32, x: AffineExpr) -> Self {
        Self::new(array_id, AccessKind::Write, x, None)
    }

    pub const fn read_2d(array_id: u32, x: AffineExpr, y: AffineExpr) -> Self {
        Self::new(array_id, AccessKind::Read, x, Some(y))
    }

    pub const fn write_2d(array_id: u32, x: AffineExpr, y: AffineExpr) -> Self {
        Self::new(array_id, AccessKind::Write, x, Some(y))
    }

    pub fn read_nd(array_id: u32, subscripts: &[AffineExpr]) -> Result<Self, PolyhedralError> {
        Self::from_slice(array_id, AccessKind::Read, subscripts)
    }

    pub fn write_nd(array_id: u32, subscripts: &[AffineExpr]) -> Result<Self, PolyhedralError> {
        Self::from_slice(array_id, AccessKind::Write, subscripts)
    }

    fn from_slice(array_id: u32, kind: AccessKind, terms: &[AffineExpr]) -> Result<Self, PolyhedralError> {
        if terms.len() > MAX_SUBSCRIPTS {
            return Err(PolyhedralError::CapacityExceeded);
        }
        if terms.is_empty() {
            return Err(PolyhedralError::DimensionMismatch);
        }
        let mut subscripts = [AffineExpr::constant(0); MAX_SUBSCRIPTS];
        subscripts.get_mut(..terms.len()).ok_or(PolyhedralError::CapacityExceeded)?.copy_from_slice(terms);
        let Ok(rank) = u8::try_from(terms.len()) else {
            return Err(PolyhedralError::CapacityExceeded);
        };
        Ok(Self { array_id, kind, rank, subscripts })
    }

    pub const fn rank(&self) -> u8 {
        self.rank
    }

    pub fn subscripts(&self) -> &[AffineExpr] {
        // Both constructors bound rank by MAX_SUBSCRIPTS.
        self.subscripts.split_at(usize::from(self.rank)).0
    }

    /// Evaluates the active subscripts. Entries at and above `rank()` are zero.
    pub fn eval(&self, iters: &[i64], params: &[i64]) -> Option<[i128; MAX_SUBSCRIPTS]> {
        let mut result = [0; MAX_SUBSCRIPTS];
        for (value, expr) in result.iter_mut().zip(self.subscripts()) {
            *value = expr.eval(iters, params)?;
        }
        Some(result)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SolverBudget {
    pub max_constraints: usize,
    pub max_splinters: usize,
    pub max_eq_steps: usize,
}

impl SolverBudget {
    pub const DEFAULT: Self = Self { max_constraints: 512, max_splinters: 128, max_eq_steps: 128 };
}

impl Default for SolverBudget {
    fn default() -> Self {
        Self::DEFAULT
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PolyhedralError {
    Allocation(blaze_own::AllocFailure),
    InvalidDomain,
    DimensionMismatch,
    CapacityExceeded,
    Overflow,
    BudgetExceeded,
    DependenceFound { level: u8 },
    NotPermutable { outer: u8, inner: u8 },
    BoundsViolation { is_lower: bool },
    Unknown,
}

impl fmt::Display for PolyhedralError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::InvalidDomain => f.write_str("invalid affine loop domain"),
            Self::Allocation(cause) => write!(f, "affine solver row allocation: {cause}"),
            Self::DimensionMismatch => f.write_str("affine dimension mismatch"),
            Self::CapacityExceeded => f.write_str("affine representation capacity exceeded"),
            Self::Overflow => f.write_str("affine arithmetic overflow"),
            Self::BudgetExceeded => f.write_str("affine solver budget exceeded"),
            Self::DependenceFound { level } => write!(f, "dependence carried by loop level {level}"),
            Self::NotPermutable { outer, inner } => write!(f, "loop levels {outer} and {inner} are not permutable"),
            Self::BoundsViolation { is_lower: true } => f.write_str("affine index can be negative"),
            Self::BoundsViolation { is_lower: false } => f.write_str("affine index can reach or exceed the length"),
            Self::Unknown => f.write_str("affine solver could not decide feasibility"),
        }
    }
}

impl core::error::Error for PolyhedralError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        if let Self::Allocation(cause) = self { Some(cause) } else { None }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Feasibility {
    Allocation(blaze_own::AllocFailure),
    Unsat,
    Feasible,
    Unknown,
}

#[derive(Clone, Copy)]
struct SolverPolicy {
    enable_gcd: bool,
    enable_direction_sign: bool,
    enable_reverse_order: bool,
    enable_upper_bound: bool,
}

impl SolverPolicy {
    const SOUND: Self = Self {
        enable_gcd: true,
        enable_direction_sign: true,
        enable_reverse_order: true,
        enable_upper_bound: true,
    };
}

#[derive(Clone, Copy)]
struct Row {
    coeffs: [i128; MAX_VARS],
    rhs: i128,
    equality: bool,
}

impl Row {
    const ZERO: Self = Self { coeffs: [0; MAX_VARS], rhs: 0, equality: false };

    fn expression(expr: &AffineExpr, domain: &LoopDomain, offset: usize, params: usize) -> Option<Self> {
        let depth = usize::from(domain.depth);
        let mut row = Self::ZERO;
        for (dst, &src) in row.coeffs.get_mut(offset..)?.get_mut(..depth)?.iter_mut().zip(&expr.coeffs) {
            *dst = i128::from(src);
        }
        for (dst, &src) in row.coeffs.get_mut(params..)?.get_mut(..usize::from(domain.num_params))?
            .iter_mut().zip(&expr.param_coeffs)
        {
            *dst = i128::from(src);
        }
        // Widening an i64 leaves enough headroom to negate it.
        row.rhs = -i128::from(expr.constant);
        Some(row)
    }

    fn difference(mut self, rhs: &Self) -> Option<Self> {
        for (a, &b) in self.coeffs.iter_mut().zip(&rhs.coeffs) {
            *a = a.checked_sub(b)?;
        }
        self.rhs = self.rhs.checked_sub(rhs.rhs)?;
        Some(self)
    }

    fn normalize(&mut self, policy: SolverPolicy) -> Option<RowState> {
        if self.coeffs.iter().all(|&a| a == 0) {
            return Some(if self.rhs < 0 || (self.equality && self.rhs != 0) {
                RowState::Contradiction
            } else {
                RowState::Tautology
            });
        }
        if policy.enable_gcd {
            let mut divisor = 0;
            for &a in &self.coeffs {
                divisor = gcd(divisor, a.checked_abs()?);
            }
            if self.equality && self.rhs.rem_euclid(divisor) != 0 {
                return Some(RowState::Contradiction);
            }
            for a in &mut self.coeffs {
                *a /= divisor;
            }
            self.rhs = self.rhs.div_euclid(divisor);
        }
        Some(RowState::Keep)
    }
}

enum RowState {
    Contradiction,
    Tautology,
    Keep,
}

// Both inputs are nonnegative, so the remainder cannot overflow.
fn gcd(mut a: i128, mut b: i128) -> i128 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

fn append_domain(
    rows: &mut Vec<Row>,
    domain: &LoopDomain,
    offset: usize,
    params: usize,
    solver: &mut Solver,
) -> Option<()> using alloc: Alloc<'_> {
    for constraint in domain.constraints() {
        solver.push_row(rows, &Row::expression(&constraint.expr, domain, offset, params)?)?;
    }
    Some(())
}

#[derive(Clone, Copy, Default)]
struct Interval {
    lower: Option<i128>,
    upper: Option<i128>,
}

#[derive(Clone, Copy, Default)]
struct Column {
    lowers: usize,
    uppers: usize,
    nonunit_lower: bool,
    nonunit_upper: bool,
}

impl Column {
    fn exact(self) -> bool {
        !self.nonunit_lower || !self.nonunit_upper
    }
}

struct Solver {
    budget: SolverBudget,
    policy: SolverPolicy,
    // Recursive arithmetic and budget checks short-circuit through Option.
    // Retain the allocator's reason across that same unwind.
    allocation: Option<blaze_own::AllocFailure>,
}

impl Solver {
    fn new(budget: SolverBudget, policy: SolverPolicy) -> Self {
        Self { budget, policy, allocation: None }
    }

    fn failure(&self) -> Feasibility {
        self.allocation.map_or(Feasibility::Unknown, Feasibility::Allocation)
    }

    fn push_row(&mut self, rows: &mut Vec<Row>, row: &Row) -> Option<()> using alloc: Alloc<'_> {
        if rows.len() >= self.budget.max_constraints {
            return None;
        }
        match rows.try_push(*row) {
            Ok(()) => Some(()),
            Err(error) => {
                self.allocation = Some(error.why);
                None
            }
        }
    }

    fn run(&mut self, rows: &mut Vec<Row>) -> Feasibility using alloc: Alloc<'_> {
        self.solve(rows, 0).unwrap_or_else(|| self.failure())
    }

    fn solve(&mut self, rows: &mut Vec<Row>, depth: usize) -> Option<Feasibility> using alloc: Alloc<'_> {
        // A projection removes one column. A gray branch adds an equality before
        // eliminating a column. Bound stack use even when the equality budget runs out.
        if depth > 2 * MAX_VARS {
            return None;
        }
        loop {
            if !self.prepare(rows)? {
                return Some(Feasibility::Unsat);
            }
            if self.budget.max_eq_steps == 0 {
                if self.split_equalities(rows)? && !self.prepare(rows)? {
                    return Some(Feasibility::Unsat);
                }
            } else if let Some((index, column, magnitude)) = Self::equality_pivot(rows.as_slice())? {
                self.budget.max_eq_steps -= 1;
                Self::substitute(rows, index, column, magnitude)?;
                continue;
            }
            if !Self::interval_possible(rows.as_slice())? {
                return Some(Feasibility::Unsat);
            }
            let Some((column, counts)) = Self::projection_column(rows.as_slice())? else {
                return Some(Feasibility::Feasible);
            };
            if counts.lowers == 0 || counts.uppers == 0 {
                let mut index = 0;
                while index < rows.len() {
                    if *rows.as_slice().get(index)?.coeffs.get(column)? == 0 {
                        index += 1;
                    } else {
                        rows.remove_swap(index);
                    }
                }
                continue;
            }
            let real = self.solve_shadow(rows.as_slice(), column, false, depth + 1)?;
            if real == Feasibility::Unsat || counts.exact() {
                return Some(real);
            }
            if self.solve_shadow(rows.as_slice(), column, true, depth + 1)? == Feasibility::Feasible {
                return Some(Feasibility::Feasible);
            }
            return self.solve_gray(rows.as_slice(), column, depth + 1);
        }
    }

    // Drop constants, tighten by GCD, deduplicate normals, and extract equalities.
    fn prepare(&self, rows: &mut Vec<Row>) -> Option<bool> {
        let mut index = 0;
        while index < rows.len() {
            match rows.as_mut_slice().get_mut(index)?.normalize(self.policy)? {
                RowState::Contradiction => return Some(false),
                RowState::Tautology => { rows.remove_swap(index); }
                RowState::Keep => index += 1,
            }
        }
        let mut first = 0;
        while first < rows.len() {
            let mut second = first + 1;
            while second < rows.len() {
                let a = rows.as_slice().get(first)?;
                let b = rows.as_slice().get(second)?;
                if a.equality == b.equality && a.coeffs == b.coeffs {
                    if a.equality && a.rhs != b.rhs {
                        return Some(false);
                    }
                    let tight = a.rhs.min(b.rhs);
                    rows.as_mut_slice().get_mut(first)?.rhs = tight;
                    rows.remove_swap(second);
                } else {
                    second += 1;
                }
            }
            first += 1;
        }
        // GCD makes single-variable normals unit. Their fixed intervals are
        // therefore the same tight opposite pairs as multi-variable equalities.
        let mut first = 0;
        while first < rows.len() {
            if !rows.as_slice().get(first)?.equality {
                for second in first + 1..rows.len() {
                    let a = rows.as_slice().get(first)?;
                    let b = rows.as_slice().get(second)?;
                    if b.equality || !a.coeffs.iter().zip(&b.coeffs)
                        .all(|(&x, &y)| x.checked_neg() == Some(y))
                    {
                        continue;
                    }
                    let width = a.rhs.checked_add(b.rhs)?;
                    if width < 0 {
                        return Some(false);
                    }
                    if width == 0 && self.budget.max_eq_steps != 0 {
                        rows.as_mut_slice().get_mut(first)?.equality = true;
                        rows.remove_swap(second);
                        break;
                    }
                }
            }
            first += 1;
        }
        Some(true)
    }

    fn equality_pivot(rows: &[Row]) -> Option<Option<(usize, usize, i128)>> {
        let mut best = None;
        let mut smallest = i128::MAX;
        for (index, row) in rows.iter().enumerate().filter(|(_, row)| row.equality) {
            for (column, &a) in row.coeffs.iter().enumerate().filter(|(_, a)| **a != 0) {
                let magnitude = a.checked_abs()?;
                if magnitude == 1 {
                    return Some(Some((index, column, 1)));
                }
                if best.is_none() || magnitude < smallest {
                    best = Some((index, column, magnitude));
                    smallest = magnitude;
                }
            }
        }
        Some(best)
    }

    fn substitute(rows: &mut Vec<Row>, index: usize, column: usize, divisor: i128) -> Option<()> {
        let equation = *rows.as_slice().get(index)?;
        let sign = equation.coeffs.get(column)?.signum();
        let mut quotients = [0; MAX_VARS];
        for (q, &a) in quotients.iter_mut().zip(&equation.coeffs) {
            *q = nearest_quotient(a.checked_mul(sign)?, divisor)?;
        }
        let constant = nearest_quotient(equation.rhs.checked_mul(sign)?, divisor)?;
        if divisor == 1 {
            rows.remove_swap(index);
        }
        // x[column] = sigma + constant - sum(q[j] * x[j], j != column).
        // q[column] is 1. The bijection reuses its column for sigma. The selected
        // equation's other coefficients become centered remainders. A nonzero
        // remainder reduces the smallest pivot magnitude; otherwise GCD reduces it.
        for row in rows.as_mut_slice() {
            let factor = *row.coeffs.get(column)?;
            if factor == 0 {
                continue;
            }
            for (j, (a, &q)) in row.coeffs.iter_mut().zip(&quotients).enumerate() {
                if j != column {
                    *a = a.checked_sub(factor.checked_mul(q)?)?;
                }
            }
            row.rhs = row.rhs.checked_sub(factor.checked_mul(constant)?)?;
            if divisor == 1 {
                *row.coeffs.get_mut(column)? = 0;
            }
        }
        Some(())
    }

    fn split_equalities(&mut self, rows: &mut Vec<Row>) -> Option<bool> using alloc: Alloc<'_> {
        let mut changed = false;
        for index in 0..rows.len() {
            let row = rows.as_mut_slice().get_mut(index)?;
            if row.equality {
                row.equality = false;
                let opposite = Row::ZERO.difference(row)?;
                self.push_row(rows, &opposite)?;
                changed = true;
            }
        }
        Some(changed)
    }

    fn interval_possible(rows: &[Row]) -> Option<bool> {
        let mut bounds = [Interval::default(); MAX_VARS];
        for row in rows {
            let mut nonzero = row.coeffs.iter().enumerate().filter(|(_, a)| **a != 0);
            if let Some((column, &a)) = nonzero.next() {
                if nonzero.next().is_some() {
                    continue;
                }
                let interval = bounds.get_mut(column)?;
                if a > 0 {
                    let hi = row.rhs.div_euclid(a);
                    interval.upper = Some(interval.upper.map_or(hi, |old| old.min(hi)));
                } else {
                    // The nonnegative Euclidean remainder gives a ceiling for a < 0.
                    let lo = row.rhs.checked_div_euclid(a)?;
                    interval.lower = Some(interval.lower.map_or(lo, |old| old.max(lo)));
                }
                if matches!((interval.lower, interval.upper), (Some(lo), Some(hi)) if lo > hi) {
                    return Some(false);
                }
            }
        }
        for row in rows {
            let mut minimum = 0i128;
            let mut bounded = true;
            for (&a, interval) in row.coeffs.iter().zip(&bounds) {
                if a == 0 {
                    continue;
                }
                let bound = if a > 0 { interval.lower } else { interval.upper };
                let Some(bound) = bound else {
                    bounded = false;
                    break;
                };
                minimum = minimum.checked_add(a.checked_mul(bound)?)?;
            }
            if bounded && minimum > row.rhs {
                return Some(false);
            }
        }
        Some(true)
    }

    fn projection_column(rows: &[Row]) -> Option<Option<(usize, Column)>> {
        let mut counts = [Column::default(); MAX_VARS];
        for row in rows {
            for (&a, column) in row.coeffs.iter().zip(&mut counts) {
                if a < 0 {
                    column.lowers += 1;
                    column.nonunit_lower |= a != -1;
                } else if a > 0 {
                    column.uppers += 1;
                    column.nonunit_upper |= a != 1;
                }
            }
        }
        let mut best = None;
        let mut score = (true, usize::MAX);
        for (index, column) in counts.into_iter().enumerate() {
            if column.lowers == 0 && column.uppers == 0 {
                continue;
            }
            let candidate = (!column.exact(), column.lowers.checked_mul(column.uppers)?);
            if best.is_none() || candidate < score {
                score = candidate;
                best = Some((index, column));
            }
        }
        Some(best)
    }

    fn solve_shadow(
        &mut self,
        rows: &[Row],
        column: usize,
        dark: bool,
        depth: usize,
    ) -> Option<Feasibility> using alloc: Alloc<'_> {
        let mut shadow = LinearGuard::new(Vec::from_slice(&[]), |rows: Vec<Row>| rows.drop_with(alloc));
        for row in rows {
            if *row.coeffs.get(column)? == 0 {
                self.push_row(&mut shadow, row)?;
            }
        }
        for (lower, upper) in opposite_sign_pairs(rows, column) {
            let a = lower.coeffs.get(column)?.checked_neg()?;
            let b = *upper.coeffs.get(column)?;
            let divisor = gcd(a, b);
            let (left, right) = (b / divisor, a / divisor);
            let mut combined = Row::ZERO;
            for (j, dst) in combined.coeffs.iter_mut().enumerate() {
                if j != column {
                    *dst = weighted(left, *lower.coeffs.get(j)?, right, *upper.coeffs.get(j)?)?;
                }
            }
            combined.rhs = weighted(left, lower.rhs, right, upper.rhs)?;
            if dark {
                // We divided the normal by the positive GCD before tightening.
                // An integer RHS therefore loses ceil(gap / divisor).
                let gap = shadow_gap(a, b)?;
                let cut = (gap / divisor).checked_add(i128::from(gap % divisor != 0))?;
                combined.rhs = combined.rhs.checked_sub(cut)?;
            }
            self.push_row(&mut shadow, &combined)?;
        }
        self.solve(&mut shadow, depth)
    }

    fn solve_gray(&mut self, rows: &[Row], column: usize, depth: usize) -> Option<Feasibility> using alloc: Alloc<'_> {
        let mut splinter = LinearGuard::new(Vec::from_slice(&[]), |rows: Vec<Row>| rows.drop_with(alloc));
        for (lower, upper) in opposite_sign_pairs(rows, column) {
            let a = lower.coeffs.get(column)?.checked_neg()?;
            let b = *upper.coeffs.get(column)?;
            if a == 1 || b == 1 {
                continue;
            }
            // The dark cut is ceil(gap / gcd) in the reduced normal.
            // Its failure implies b*t + a*u < gap in the original units,
            // where t and u are the integer point's lower and upper slacks.
            // Enumerate the slack with the larger weight for fewer branches.
            let (row, weight) = if a <= b { (lower, b) } else { (upper, a) };
            let last = shadow_gap(a, b)?.checked_sub(1)? / weight;
            for slack in 0..=last {
                self.budget.max_splinters = self.budget.max_splinters.checked_sub(1)?;
                splinter.clear();
                for original in rows {
                    self.push_row(&mut splinter, original)?;
                }
                let mut equality = *row;
                equality.rhs = equality.rhs.checked_sub(slack)?;
                equality.equality = true;
                self.push_row(&mut splinter, &equality)?;
                match self.solve(&mut splinter, depth)? {
                    Feasibility::Feasible => return Some(Feasibility::Feasible),
                    Feasibility::Allocation(cause) => return Some(Feasibility::Allocation(cause)),
                    Feasibility::Unknown => return None,
                    Feasibility::Unsat => {}
                }
            }
        }
        Some(Feasibility::Unsat)
    }
}

fn nearest_quotient(value: i128, divisor: i128) -> Option<i128> {
    let quotient = value.div_euclid(divisor);
    let remainder = value.rem_euclid(divisor);
    quotient.checked_add(i128::from(remainder >= divisor.checked_sub(remainder)?))
}

fn opposite_sign_pairs(rows: &[Row], column: usize) -> impl Iterator<Item = (&Row, &Row)> {
    rows.iter()
        .filter(move |row| matches!(row.coeffs.get(column), Some(&a) if a < 0))
        .flat_map(move |lower| {
            rows.iter()
                .filter(move |row| matches!(row.coeffs.get(column), Some(&a) if a > 0))
                .map(move |upper| (lower, upper))
        })
}

fn weighted(a: i128, x: i128, b: i128, y: i128) -> Option<i128> {
    a.checked_mul(x)?.checked_add(b.checked_mul(y)?)
}

fn shadow_gap(a: i128, b: i128) -> Option<i128> {
    a.checked_sub(1)?.checked_mul(b.checked_sub(1)?)
}

/// Carried-dependence facts for the domain and accesses supplied to the prover.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AffineIndependenceProof {
    depth: u8,
    independent_mask: u8,
    access_count: u16,
}

impl AffineIndependenceProof {
    pub const fn depth(&self) -> u8 {
        self.depth
    }

    pub const fn independent_mask(&self) -> u8 {
        self.independent_mask
    }

    pub const fn is_level_independent(&self, level: u8) -> bool {
        level < self.depth && self.independent_mask & (1 << level) != 0
    }

    pub const fn is_fully_independent(&self) -> bool {
        self.independent_mask == all_levels(self.depth)
    }

    pub const fn can_vectorize(&self, level: u8) -> bool {
        self.is_level_independent(level)
    }

    pub const fn can_parallelize(&self, level: u8) -> bool {
        self.is_level_independent(level)
    }

    pub const fn access_count(&self) -> u16 {
        self.access_count
    }
}

/// Dependences carried within the inclusive band have no backward band component.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PermutableBandProof {
    depth: u8,
    outer: u8,
    inner: u8,
}

impl PermutableBandProof {
    pub fn from_independence(proof: AffineIndependenceProof, outer: u8, inner: u8) -> Option<Self> {
        if outer < inner && inner < proof.depth
            && (outer..inner).all(|p| proof.is_level_independent(p))
        {
            Some(Self { depth: proof.depth, outer, inner })
        } else {
            None
        }
    }

    pub const fn depth(&self) -> u8 {
        self.depth
    }

    pub const fn outer(&self) -> u8 {
        self.outer
    }

    pub const fn inner(&self) -> u8 {
        self.inner
    }

    pub const fn covers(&self, outer: u8, inner: u8) -> bool {
        self.outer <= outer && outer < inner && inner <= self.inner
    }
}

/// A mathematical affine index is in range throughout its proven loop domain.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AffineBoundsProof {
    depth: u8,
}

impl AffineBoundsProof {
    pub const fn depth(&self) -> u8 {
        self.depth
    }

    /// Emits the assumption where the proven domain holds. The caller must pass
    /// its modeled index and length as unsigned LIR values without truncation or wraparound.
    pub fn emit_assume<A: core::alloc::Allocator + Clone, S: crate::builder::Sink<A>>(
        &self,
        builder: &mut crate::builder::Builder<A, S>,
        idx: crate::Value,
        len: crate::Value,
    ) -> crate::Value {
        let in_range = builder.icmp(crate::IntCond::Ult, idx, len);
        builder.assume(in_range);
        in_range
    }
}

const fn all_levels(depth: u8) -> u8 {
    u8::MAX >> (8u8 - depth)
}

pub fn prove_loop_independence(
    domain: &LoopDomain,
    accesses: &[AffineAccess],
) -> Result<AffineIndependenceProof, PolyhedralError> using alloc: Alloc<'_> {
    prove_level_independence(domain, accesses, all_levels(domain.depth))
}

/// Proves that no modeled dependence is carried by a selected level.
/// The access slice must describe all relevant memory effects of the modeled computation.
pub fn prove_level_independence(
    domain: &LoopDomain,
    accesses: &[AffineAccess],
    level_mask: u8,
) -> Result<AffineIndependenceProof, PolyhedralError> using alloc: Alloc<'_> {
    prove_levels(domain, accesses, level_mask, SolverPolicy::SOUND)
}

fn prove_levels(
    domain: &LoopDomain,
    accesses: &[AffineAccess],
    level_mask: u8,
    policy: SolverPolicy,
) -> Result<AffineIndependenceProof, PolyhedralError> using alloc: Alloc<'_> {
    if level_mask & !all_levels(domain.depth) != 0 {
        return Err(PolyhedralError::DimensionMismatch);
    }
    let access_count = validate_accesses(domain, accesses)?;
    for level in 0..domain.depth {
        if level_mask & (1 << level) != 0 {
            require_unsat(
                dependence(domain, accesses, Direction { level, backward: None }, policy)?,
                PolyhedralError::DependenceFound { level },
            )?;
        }
    }
    Ok(AffineIndependenceProof { depth: domain.depth, independent_mask: level_mask, access_count })
}

/// Proves that no modeled dependence carried in the band has a negative later
/// component in that band. Both points in a dependence share the same parameters.
pub fn prove_permutable_band(
    domain: &LoopDomain,
    accesses: &[AffineAccess],
    outer: u8,
    inner: u8,
) -> Result<PermutableBandProof, PolyhedralError> using alloc: Alloc<'_> {
    prove_band(domain, accesses, outer, inner, SolverPolicy::SOUND)
}

fn prove_band(
    domain: &LoopDomain,
    accesses: &[AffineAccess],
    outer: u8,
    inner: u8,
    policy: SolverPolicy,
) -> Result<PermutableBandProof, PolyhedralError> using alloc: Alloc<'_> {
    if outer >= inner || inner >= domain.depth {
        return Err(PolyhedralError::DimensionMismatch);
    }
    validate_accesses(domain, accesses)?;
    for p in outer..inner {
        for q in p + 1..=inner {
            require_unsat(
                dependence(domain, accesses, Direction { level: p, backward: Some(q) }, policy)?,
                PolyhedralError::NotPermutable { outer: p, inner: q },
            )?;
        }
    }
    Ok(PermutableBandProof { depth: domain.depth, outer, inner })
}

fn validate_accesses(domain: &LoopDomain, accesses: &[AffineAccess]) -> Result<u16, PolyhedralError> {
    let Ok(count) = u16::try_from(accesses.len()) else {
        return Err(PolyhedralError::CapacityExceeded);
    };
    if accesses.iter().any(|a| a.subscripts().iter().any(|expr| !domain.fits(expr))) {
        return Err(PolyhedralError::DimensionMismatch);
    }
    Ok(count)
}

fn require_unsat(feasibility: Feasibility, counterexample: PolyhedralError) -> Result<(), PolyhedralError> {
    match feasibility {
        Feasibility::Unsat => Ok(()),
        Feasibility::Allocation(cause) => Err(PolyhedralError::Allocation(cause)),
        Feasibility::Feasible => Err(counterexample),
        Feasibility::Unknown => Err(PolyhedralError::Unknown),
    }
}

#[derive(Clone, Copy)]
struct Direction {
    level: u8,
    backward: Option<u8>,
}

fn dependence(
    domain: &LoopDomain,
    accesses: &[AffineAccess],
    direction: Direction,
    policy: SolverPolicy,
) -> Result<Feasibility, PolyhedralError> using alloc: Alloc<'_> {
    let mut rows = LinearGuard::new(Vec::from_slice(&[]), |rows: Vec<Row>| rows.drop_with(alloc));
    for (index, a) in accesses.iter().enumerate() {
        for (offset, b) in accesses.iter().skip(index).enumerate() {
            if a.array_id != b.array_id || (a.kind == AccessKind::Read && b.kind == AccessKind::Read) {
                continue;
            }
            if a.rank != b.rank {
                return Err(PolyhedralError::DimensionMismatch);
            }
            let first = ordered_pair(&mut rows, domain, a, b, direction, policy);
            if first != Feasibility::Unsat {
                return Ok(first);
            }
            if offset != 0 && policy.enable_reverse_order {
                let reverse = ordered_pair(&mut rows, domain, b, a, direction, policy);
                if reverse != Feasibility::Unsat {
                    return Ok(reverse);
                }
            }
        }
    }
    Ok(Feasibility::Unsat)
}

fn ordered_pair(
    rows: &mut Vec<Row>,
    domain: &LoopDomain,
    left: &AffineAccess,
    right: &AffineAccess,
    direction: Direction,
    policy: SolverPolicy,
) -> Feasibility using alloc: Alloc<'_> {
    rows.clear();
    let mut solver = Solver::new(SolverBudget::DEFAULT, policy);
    if build_pair(rows, domain, left, right, direction, &mut solver).is_none() {
        return solver.failure();
    }
    solver.run(rows)
}

fn build_pair(
    rows: &mut Vec<Row>,
    domain: &LoopDomain,
    left: &AffineAccess,
    right: &AffineAccess,
    direction: Direction,
    solver: &mut Solver,
) -> Option<()> using alloc: Alloc<'_> {
    let depth = usize::from(domain.depth);
    let params = 2 * depth;
    append_domain(rows, domain, 0, params, solver)?;
    append_domain(rows, domain, depth, params, solver)?;
    let level = usize::from(direction.level);
    for dim in 0..=level {
        let mut row = Row::ZERO;
        *row.coeffs.get_mut(dim)? = 1;
        *row.coeffs.get_mut(depth + dim)? = -1;
        row.equality = dim != level;
        row.rhs = if row.equality { 0 } else { -1 };
        solver.push_row(rows, &row)?;
    }
    if let Some(q) = direction.backward {
        let q = usize::from(q);
        let mut row = Row::ZERO;
        let sign = if solver.policy.enable_direction_sign { 1 } else { -1 };
        *row.coeffs.get_mut(q)? = -sign;
        *row.coeffs.get_mut(depth + q)? = sign;
        row.rhs = -1;
        solver.push_row(rows, &row)?;
    }
    for (a, b) in left.subscripts().iter().zip(right.subscripts()) {
        let mut row = Row::expression(a, domain, 0, params)?
            .difference(&Row::expression(b, domain, depth, params)?)?;
        row.equality = true;
        solver.push_row(rows, &row)?;
    }
    Some(())
}

/// For nonnegative coefficients the last point maximizes both the product
/// and the sum. Even u64::MAX² + u64::MAX fits u128. Check operands
/// separately because a zero factor can mask an unrepresentable operand.
pub(crate) fn affine_in_bounds(last: u64, scale: u64, offset: u64, len: u64, max: u64) -> bool {
    let high = u128::from(scale) * u128::from(last) + u128::from(offset);
    last <= max && scale <= max && len <= max && high < u128::from(len)
}

/// A contiguous byte interval starting at stride * iteration + offset.
#[derive(Clone, Copy)]
pub(crate) struct ByteAccess {
    pub stride: i64,
    pub offset: i64,
    pub width: i64,
}

/// Fusion reverses precisely the pairs (first[i], second[j]) with j < i.
/// Banerjee extrema occur at the three vertices of that integer triangle.
/// For unequal strides, intersect the remaining byte band with the integer
/// lattice using the same bounded solver as multidimensional subscripts.
pub(crate) fn fusion_independent(
    first: ByteAccess,
    second: ByteAccess,
    last: i64,
) -> bool using alloc: Alloc<'_> {
    if last < 0 || first.width <= 0 || second.width <= 0 {
        return false;
    }
    if last == 0 {
        return true;
    }
    let a = i128::from(first.stride);
    let b = i128::from(second.stride);
    let n = i128::from(last);
    let delta = i128::from(second.offset) - i128::from(first.offset);
    // Overlap iff delta - width1 < a*i - b*j < delta + width2.
    // Both products have magnitude < 2^126 even for i64::MIN strides.
    let end = a * n;
    let corner = end - b * (n - 1);
    let lo = (delta - i128::from(first.width) + 1).max(a.min(end).min(corner));
    let hi = (delta + i128::from(second.width) - 1).min(a.max(end).max(corner));
    if lo > hi {
        return true;
    }
    // After intersection the byte band has magnitude < 2^65.
    let divisor = gcd(if a < 0 { -a } else { a }, if b < 0 { -b } else { b });
    if divisor != 0 && lo + (-lo).rem_euclid(divisor) > hi {
        return true;
    }
    if a == b || a == 0 || b == 0 {
        // The difference depends only on i-j, j, or i. Every multiple
        // between the extrema occurs (only zero when both strides vanish).
        return false;
    }
    // Keep the signed byte band in i128. Each row means x*i + y*j <= rhs.
    let budget = SolverBudget { max_constraints: 16, max_splinters: 8, max_eq_steps: 16 };
    let mut solver = Solver::new(budget, SolverPolicy::SOUND);
    let mut rows = LinearGuard::new(Vec::from_slice(&[]), |rows: Vec<Row>| rows.drop_with(alloc));
    for (x, y, rhs) in [(0, -1, 0), (-1, 1, -1), (1, 0, n), (-a, b, -lo), (a, -b, hi)] {
        let mut row = Row::ZERO;
        let [first, second, ..] = &mut row.coeffs;
        *first = x;
        *second = y;
        row.rhs = rhs;
        if solver.push_row(&mut rows, &row).is_none() {
            return false;
        }
    }
    solver.run(&mut rows) == Feasibility::Unsat
}

pub fn prove_bounds_in_range(
    domain: &LoopDomain,
    idx: &AffineExpr,
    len: &AffineExpr,
) -> Result<AffineBoundsProof, PolyhedralError> using alloc: Alloc<'_> {
    prove_bounds(domain, idx, len, SolverPolicy::SOUND)
}

fn prove_bounds(
    domain: &LoopDomain,
    idx: &AffineExpr,
    len: &AffineExpr,
    policy: SolverPolicy,
) -> Result<AffineBoundsProof, PolyhedralError> using alloc: Alloc<'_> {
    if !domain.fits(idx) || !domain.fits(len) {
        return Err(PolyhedralError::DimensionMismatch);
    }
    let params = usize::from(domain.depth);
    let index = Row::expression(idx, domain, 0, params).ok_or(PolyhedralError::DimensionMismatch)?;
    let mut lower = index;
    lower.rhs = lower.rhs.checked_sub(1).ok_or(PolyhedralError::Overflow)?;
    let mut rows = LinearGuard::new(Vec::from_slice(&[]), |rows: Vec<Row>| rows.drop_with(alloc));
    require_unsat(
        bounds_violation(&mut rows, domain, &lower, policy),
        PolyhedralError::BoundsViolation { is_lower: true },
    )?;
    if policy.enable_upper_bound {
        let upper = Row::expression(len, domain, 0, params).ok_or(PolyhedralError::DimensionMismatch)?
            .difference(&index).ok_or(PolyhedralError::Overflow)?;
        require_unsat(
            bounds_violation(&mut rows, domain, &upper, policy),
            PolyhedralError::BoundsViolation { is_lower: false },
        )?;
    }
    Ok(AffineBoundsProof { depth: domain.depth })
}

fn bounds_violation(
    rows: &mut Vec<Row>,
    domain: &LoopDomain,
    violation: &Row,
    policy: SolverPolicy,
) -> Feasibility using alloc: Alloc<'_> {
    rows.clear();
    let mut solver = Solver::new(SolverBudget::DEFAULT, policy);
    if append_domain(rows, domain, 0, usize::from(domain.depth), &mut solver).is_none()
        || solver.push_row(rows, violation).is_none()
    {
        return solver.failure();
    }
    solver.run(rows)
}

#[cfg(test)]
mod tests {
    use super::{
        AccessKind, AffineAccess, AffineConstraint, AffineExpr, Alloc, ByteAccess, DropWith,
        Feasibility, LinearGuard, LoopDomain, MAX_DIMS, MAX_PARAMS, PermutableBandProof,
        PolyhedralError, Row, Solver, SolverBudget, SolverPolicy, Vec, affine_in_bounds, fmt,
        fusion_independent, prove_band, prove_bounds, prove_bounds_in_range, prove_level_independence,
        prove_levels, prove_loop_independence, prove_permutable_band,
    };
    use crate::tests::{must_ok, must_some};
    use blaze_own::testing::{TestHeap, heap};
    use blaze_sim::{Broken, Config, Tape};

    fn rect(extents: &[i64]) -> LoopDomain {
        let mut domain = must_ok(LoopDomain::new(must_ok(u8::try_from(extents.len())), 0));
        for (dim, &extent) in extents.iter().enumerate() {
            must_ok(domain.add_rect_bound(dim, 0, extent));
        }
        domain
    }

    #[test]
    fn row_allocation_is_distinct_from_solver_exhaustion() {
        let domain = rect(&[4]);
        let fail = blaze_own::testing::FailAt::at(TestHeap, 0);
        let provider = blaze_own::Erased::new(&fail);
        let decision = with alloc = provider.handle() { domain.feasibility(SolverBudget::DEFAULT) };
        assert!(matches!(decision, Feasibility::Allocation(blaze_own::AllocFailure::Refused { .. })));
        assert!(matches!(
            super::require_unsat(decision, PolyhedralError::Unknown),
            Err(PolyhedralError::Allocation(blaze_own::AllocFailure::Refused { .. }))
        ));
    }

    #[test]
    fn one_dimensional_dependences_and_gcd_disjoint_accesses() {
        let alloc = heap().alloc();
        with alloc = alloc {
            let domain = rect(&[8]);
            let i = AffineExpr::var(0);
            let one = AffineExpr::constant(1);
            let write = AffineAccess::write_1d(0, i);
            let independent = must_ok(prove_loop_independence(&domain, &[write]));
            assert!(independent.is_fully_independent());
            assert!(independent.can_vectorize(0) && independent.can_parallelize(0));
            for accesses in [
                [write, AffineAccess::read_1d(0, must_some(i.checked_sub(one)))],
                [write, AffineAccess::read_1d(0, must_some(i.checked_add(one)))],
            ] {
                assert_eq!(
                    prove_loop_independence(&domain, &accesses),
                    Err(PolyhedralError::DependenceFound { level: 0 }),
                );
            }
            let waw = AffineAccess::write_1d(0, AffineExpr::constant(0));
            assert_eq!(
                prove_loop_independence(&domain, &[waw]),
                Err(PolyhedralError::DependenceFound { level: 0 }),
            );
            let even = must_some(i.scale(2));
            let disjoint = [
                AffineAccess::write_1d(0, even),
                AffineAccess::read_1d(0, must_some(even.checked_add(one))),
            ];
            assert!(must_ok(prove_loop_independence(&domain, &disjoint)).is_fully_independent());
        }
    }

    #[test]
    fn byte_dependence_matches_ordered_iteration_pairs() {
        let alloc = heap().alloc();
        with alloc = alloc {
            for a in -5..=5 {
                for b in -5..=5 {
                    for offset in -12..=12 {
                        for (wa, wb) in [(1, 1), (2, 1), (1, 4), (4, 2)] {
                            let first = ByteAccess { stride: a, offset: 0, width: wa };
                            let second = ByteAccess { stride: b, offset, width: wb };
                            let conflict = (1..=5).any(|i| (0..i).any(|j| {
                                let x = a * i;
                                let y = b * j + offset;
                                x < y + wb && y < x + wa
                            }));
                            assert_eq!(fusion_independent(first, second, 5), !conflict,
                                "strides {a}, {b}, widths {wa}, {wb}, offset {offset}");
                        }
                    }
                }
            }
            let up = ByteAccess { stride: i64::MAX, offset: i64::MAX, width: 8 };
            let down = ByteAccess { stride: i64::MIN, offset: i64::MIN, width: 8 };
            assert!(fusion_independent(up, down, i64::MAX));
            assert!(fusion_independent(down, up, i64::MAX));
            let fixed = ByteAccess { stride: 0, ..up };
            assert!(fusion_independent(fixed, fixed, 0));
            assert!(!fusion_independent(fixed, fixed, 1));
            assert!(!fusion_independent(ByteAccess { width: 0, ..up }, down, 1));
        }
    }

    #[test]
    fn affine_bound_requires_representable_operands_and_strict_end() {
        for max in [u64::from(u32::MAX >> 1), u64::from(u32::MAX), u64::MAX >> 1, u64::MAX] {
            assert!(affine_in_bounds(0, max, max - 1, max, max));
            assert!(affine_in_bounds(max, 0, 0, 1, max));
            assert!(!affine_in_bounds(0, 0, 0, 0, max));
            assert!(!affine_in_bounds(1, max - 1, 1, max, max));
            assert!(!affine_in_bounds(max, max, max, max, max));
            if let Some(too_big) = max.checked_add(1) {
                assert!(!affine_in_bounds(too_big, 0, 0, 1, max));
                assert!(!affine_in_bounds(0, too_big, 0, 1, max));
                assert!(!affine_in_bounds(0, 0, 0, too_big, max));
            }
        }
    }

    fn anti_diagonal() -> [AffineAccess; 2] {
        let [i, j] = [0, 1].map(AffineExpr::var);
        let one = AffineExpr::constant(1);
        [
            AffineAccess::write_2d(0, i, j),
            AffineAccess::read_2d(0, must_some(i.checked_sub(one)), must_some(j.checked_add(one))),
        ]
    }

    #[test]
    fn gemm_and_stencil_loop_bands() {
        let alloc = heap().alloc();
        with alloc = alloc {
            let [m, n, k] = [0, 1, 2].map(AffineExpr::var);
            let gemm = [
                AffineAccess::read_2d(0, m, k),
                AffineAccess::read_2d(1, k, n),
                AffineAccess::write_2d(2, m, n),
            ];
            let domain = rect(&[4, 5, 6]);
            let independent = must_ok(prove_level_independence(&domain, &gemm, 0b011));
            assert_eq!(independent.independent_mask(), 0b011);
            assert!(!independent.is_level_independent(2));
            assert_eq!(
                prove_loop_independence(&domain, &gemm),
                Err(PolyhedralError::DependenceFound { level: 2 }),
            );
            let band = must_some(PermutableBandProof::from_independence(independent, 0, 1));
            assert!(band.covers(0, 1));

            let [i, j] = [0, 1].map(AffineExpr::var);
            let one = AffineExpr::constant(1);
            let wavefront = [
                AffineAccess::write_2d(0, i, j),
                AffineAccess::read_2d(0, must_some(i.checked_sub(one)), j),
                AffineAccess::read_2d(0, i, must_some(j.checked_sub(one))),
            ];
            let domain = rect(&[5, 5]);
            assert_eq!(
                prove_loop_independence(&domain, &wavefront),
                Err(PolyhedralError::DependenceFound { level: 0 }),
            );
            assert!(must_ok(prove_permutable_band(&domain, &wavefront, 0, 1)).covers(0, 1));
            assert_eq!(
                prove_permutable_band(&domain, &anti_diagonal(), 0, 1),
                Err(PolyhedralError::NotPermutable { outer: 0, inner: 1 }),
            );
        }
    }

    #[test]
    fn triangular_bounds_emit_a_verified_unsigned_assume() {
        use crate::builder::{Param, Variadic};
        use crate::func::Conv;
        use crate::{BlockKind, Builder, IntCond, Op, Ty};

        let [i, j] = [0, 1].map(AffineExpr::var);
        let n = must_ok(AffineExpr::param(0));
        let mut domain = must_ok(LoopDomain::new(2, 1));
        must_ok(domain.add_param_bound(0, 0, 9));
        for constraint in [
            AffineConstraint::var_ge(0, 0),
            AffineConstraint::lt(i, n),
            AffineConstraint::var_ge(1, 0),
            AffineConstraint::lt(j, i),
        ] {
            must_ok(domain.add_constraint(must_some(constraint)));
        }
        let alloc = heap().alloc();
        let proof = with alloc = alloc { must_ok(prove_bounds_in_range(&domain, &j, &n)) };
        assert_eq!(proof.depth(), 2);
        assert_eq!(
            with alloc = alloc { prove_bounds_in_range(&domain, &i, &i) },
            Err(PolyhedralError::BoundsViolation { is_lower: false }),
        );

        let mut builder = Builder::<TestHeap>::new_in(64, TestHeap);
        let sig = builder.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I64)]);
        builder.set_signature(sig);
        let entry = builder.create_block(BlockKind::Normal);
        builder.begin(entry);
        // The modeled point (i,j,N)=(4,3,8) is in the triangular domain.
        let idx = builder.iconst(Ty::I64, 3);
        let len = builder.iconst(Ty::I64, 8);
        let comparison = proof.emit_assume(&mut builder, idx, len);
        builder.ret(&[idx]);
        let verified = must_ok(builder.finish_verified());
        let view = verified.view();
        let pos = crate::index(view.data[comparison.index()]);
        assert_eq!(view.op(comparison.index()), Op::Icmp);
        assert_eq!(&view.extra[pos..pos + 3], &[IntCond::Ult.word(), idx.0, len.0]);
        let assume = must_some((0..view.len()).find(|&inst| view.op(inst) == Op::Assume));
        assert_eq!(view.data[assume], comparison.0);
    }

    fn row(x: i128, y: i128, rhs: i128, equality: bool) -> Row {
        let mut row = Row::ZERO;
        row.coeffs[0] = x;
        row.coeffs[1] = y;
        row.rhs = rhs;
        row.equality = equality;
        row
    }

    fn solve_rows(
        input: &[Row],
        budget: SolverBudget,
        policy: SolverPolicy,
    ) -> Feasibility using alloc: Alloc<'_> {
        let mut rows = LinearGuard::new(Vec::from_slice(&[]), |rows: Vec<Row>| rows.drop_with(alloc));
        let mut solver = Solver::new(budget, policy);
        for row in input {
            if solver.push_row(&mut rows, row).is_none() {
                return solver.failure();
            }
        }
        solver.run(&mut rows)
    }

    #[test]
    fn euclidean_substitution_and_overflow_are_distinct() {
        let alloc = heap().alloc();
        let budget = SolverBudget::DEFAULT;
        let policy = SolverPolicy::SOUND;
        with alloc = alloc {
            let equation = row(2, 3, 1, true);
            let x_ge_zero = row(-1, 0, 0, false);
            let x_le_two = row(1, 0, 2, false);
            let x_le_one = row(1, 0, 1, false);
            assert_eq!(solve_rows(&[equation, x_ge_zero, x_le_two], budget, policy), Feasibility::Feasible);
            assert_eq!(solve_rows(&[equation, x_ge_zero, x_le_one], budget, policy), Feasibility::Unsat);
            assert_eq!(
                solve_rows(&[row(i128::MIN, 1, 0, false)], budget, policy),
                Feasibility::Unknown,
            );
        }
    }

    #[test]
    fn deepest_paired_domain_shares_all_symbolic_parameters() {
        assert_eq!(AffineExpr::param(MAX_PARAMS), Err(PolyhedralError::DimensionMismatch));
        let depth = must_ok(u8::try_from(MAX_DIMS));
        let mut domain = must_ok(LoopDomain::new(depth, must_ok(u8::try_from(MAX_PARAMS))));
        for axis in 0..MAX_DIMS {
            must_ok(domain.add_rect_bound(axis, 0, 2));
        }
        for param in 0..MAX_PARAMS {
            must_ok(domain.add_param_bound(param, 0, 3));
        }
        let innermost = AffineExpr::var(MAX_DIMS - 1);
        let last_param = must_ok(AffineExpr::param(MAX_PARAMS - 1));
        let subscript = must_some(innermost.checked_add(last_param));
        let mut access = [AffineAccess::write_1d(0, subscript)];
        let alloc = heap().alloc();
        with alloc = alloc {
            let mask = 1 << (MAX_DIMS - 1);
            let proof = must_ok(prove_level_independence(&domain, &access, mask));
            assert_eq!(proof.independent_mask(), mask);
            access[0] = AffineAccess::write_1d(0, last_param);
            assert_eq!(
                prove_level_independence(&domain, &access, mask),
                Err(PolyhedralError::DependenceFound { level: depth - 1 }),
            );
        }
    }

    #[test]
    fn gray_shadow_proves_integer_emptiness() {
        let rows = [
            row(-2, 3, -1, false),
            row(2, 3, 1, false),
            row(-2, -5, -1, false),
            row(2, -5, 1, false),
        ];
        // The real system has the point (1/2, 0), but no integer point.
        let no_splits = SolverBudget { max_splinters: 0, ..SolverBudget::DEFAULT };
        let alloc = heap().alloc();
        with alloc = alloc {
            assert_eq!(solve_rows(&rows, no_splits, SolverPolicy::SOUND), Feasibility::Unknown);
            assert_eq!(
                solve_rows(&rows, SolverBudget::DEFAULT, SolverPolicy::SOUND),
                Feasibility::Unsat,
            );
        }
    }

    #[test]
    fn gray_shadow_recovers_a_lattice_point_after_a_gcd_reduced_dark_cut() {
        let rows = [
            row(-2, 3, 1, false),
            row(2, 3, 0, false),
            row(-2, -5, 0, false),
            row(2, -5, 1, false),
        ];
        // The (-5, 3) pair of y coefficients forces y >= 1 in the dark
        // shadow, while the (3, 3) pair forces y <= 0. The lower row of
        // the (-5, 3) pair has zero slack at (0, 0).
        let no_splits = SolverBudget { max_splinters: 0, ..SolverBudget::DEFAULT };
        let alloc = heap().alloc();
        with alloc = alloc {
            assert_eq!(solve_rows(&rows, no_splits, SolverPolicy::SOUND), Feasibility::Unknown);
            assert_eq!(
                solve_rows(&rows, SolverBudget::DEFAULT, SolverPolicy::SOUND),
                Feasibility::Feasible,
            );
        }
    }

    #[derive(Debug)]
    enum OracleFailure {
        FalseIndependence(u8),
        FalsePermutability { outer: u8, inner: u8 },
        FalseBounds,
        GcdDisjoint,
        KnownSeparable,
    }

    impl fmt::Display for OracleFailure {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            match *self {
                Self::FalseIndependence(level) => write!(f, "level {level} has a dependence"),
                Self::FalsePermutability { outer, inner } => {
                    write!(f, "band {outer} through {inner} reverses a dependence")
                }
                Self::FalseBounds => f.write_str("a lattice point violates the proven bounds"),
                Self::GcdDisjoint => f.write_str("solver missed the equality divisibility contradiction"),
                Self::KnownSeparable => f.write_str("solver missed a separable or in-bounds proof"),
            }
        }
    }

    blaze_sim::plants! {
        enum PolyhedralPlant breaks OracleFailure {
            None,
            SkipGcd => OracleFailure::GcdDisjoint,
            FlipDirectionSign => OracleFailure::FalsePermutability { .. },
            DropReverseOrder => OracleFailure::FalseIndependence(_),
            DropUpperBound => OracleFailure::FalseBounds,
        }
    }

    struct LatticeFacts {
        carried: u8,
        backward: [u8; 3],
        bounds_safe: bool,
    }

    impl LatticeFacts {
        fn permutable(&self, outer: u8, inner: u8) -> bool {
            let through_inner = (1 << (inner + 1)) - 1;
            (outer..inner).all(|p| self.backward[usize::from(p)] & through_inner == 0)
        }
    }

    // Enumerate the bounding box, then filter it through the modeled constraints.
    fn lattice_facts(
        domain: &LoopDomain,
        [ni, nj, nk]: [i64; 3],
        accesses: &[AffineAccess],
        idx: AffineExpr,
        len: AffineExpr,
    ) -> LatticeFacts {
        let depth = usize::from(domain.depth());
        let mut points = [[0; 3]; 125];
        let mut count = 0;
        for i in 0..ni {
            for j in 0..nj {
                for k in 0..nk {
                    let point = [i, j, k];
                    if must_some(domain.contains(&point[..depth], &[])) {
                        points[count] = point;
                        count += 1;
                    }
                }
            }
        }

        let mut facts = LatticeFacts { carried: 0, backward: [0; 3], bounds_safe: true };
        for left in &points[..count] {
            let left = &left[..depth];
            let value = must_some(idx.eval(left, &[]));
            facts.bounds_safe &= (0..must_some(len.eval(left, &[]))).contains(&value);
            for right in &points[..count] {
                let right = &right[..depth];
                if left >= right {
                    continue;
                }
                let p = must_some(left.iter().zip(right).position(|(i, j)| i != j));
                let aliases = accesses.iter().any(|a| {
                    accesses.iter().any(|b| {
                        a.array_id == b.array_id
                            && (a.kind == AccessKind::Write || b.kind == AccessKind::Write)
                            && must_some(a.eval(left, &[])) == must_some(b.eval(right, &[]))
                    })
                });
                if aliases {
                    facts.carried |= 1 << p;
                    for (q, (i, j)) in left.iter().zip(right).enumerate().skip(p + 1) {
                        if i > j {
                            facts.backward[p] |= 1 << q;
                        }
                    }
                }
            }
        }
        facts
    }

    fn compare_with_lattice(
        domain: &LoopDomain,
        extents: [i64; 3],
        accesses: &[AffineAccess],
        idx: AffineExpr,
        len: AffineExpr,
        policy: SolverPolicy,
    ) -> Result<(), Broken<OracleFailure>> using alloc: Alloc<'_> {
        let facts = lattice_facts(domain, extents, accesses, idx, len);
        for outer in 0..domain.depth() {
            let mask = 1 << outer;
            if prove_levels(domain, accesses, mask, policy).is_ok() && facts.carried & mask != 0 {
                return Err(Broken::Oracle(OracleFailure::FalseIndependence(outer)));
            }
            for inner in outer + 1..domain.depth() {
                if prove_band(domain, accesses, outer, inner, policy).is_ok()
                    && !facts.permutable(outer, inner)
                {
                    return Err(Broken::Oracle(OracleFailure::FalsePermutability { outer, inner }));
                }
            }
        }
        if prove_bounds(domain, &idx, &len, policy).is_ok() && !facts.bounds_safe {
            return Err(Broken::Oracle(OracleFailure::FalseBounds));
        }
        Ok(())
    }

    fn draw_expr(tape: &Tape, depth: usize) -> AffineExpr {
        let mut coeffs = [0; MAX_DIMS];
        for coefficient in &mut coeffs[..depth] {
            *coefficient = tape.int_in(-2_i64..=2, "affine coefficient");
        }
        AffineExpr::linear(coeffs, [0; MAX_PARAMS], tape.int_in(-4_i64..=4, "affine constant"))
    }

    fn random_lattice_case(
        tape: &Tape,
        policy: SolverPolicy,
    ) -> Result<(), Broken<OracleFailure>> using alloc: Alloc<'_> {
        let depth = tape.int_in(1_u8..=3, "depth");
        let mut extents = [1; 3];
        for extent in &mut extents[..usize::from(depth)] {
            *extent = tape.int_in(1_i64..=5, "extent");
        }
        let dims = usize::from(depth);
        let mut domain = rect(&extents[..dims]);
        let [i, j, k] = [0, 1, 2].map(AffineExpr::var);
        if tape.bool("coupled domain") && depth > 1 {
            let offset = AffineExpr::constant(tape.int_in(-1_i64..=2, "coupled offset"));
            let constraint = must_some(AffineConstraint::le(j, must_some(i.checked_add(offset))));
            must_ok(domain.add_constraint(constraint));
        }
        let accesses = [(); 2].map(|()| {
            let array = tape.int_in(0_u32..=1, "array");
            let subscript = draw_expr(tape, dims);
            if tape.bool("write access") {
                AffineAccess::write_1d(array, subscript)
            } else {
                AffineAccess::read_1d(array, subscript)
            }
        });
        let idx = draw_expr(tape, dims);
        let len = if tape.bool("affine length") {
            draw_expr(tape, dims)
        } else {
            AffineExpr::constant(tape.int_in(0_i64..=8, "constant length"))
        };
        compare_with_lattice(&domain, extents, &accesses, idx, len, policy)?;

        let separable = [must_ok(AffineAccess::write_nd(0, &[i, j, k][..dims]))];
        let full_mask = (1 << depth) - 1;
        if prove_levels(&domain, &separable, full_mask, policy).is_err()
            || (depth > 1 && prove_band(&domain, &separable, 0, depth - 1, policy).is_err())
            || prove_bounds(&domain, &i, &AffineExpr::constant(extents[0]), policy).is_err()
        {
            return Err(Broken::Oracle(OracleFailure::KnownSeparable));
        }
        Ok(())
    }

    fn check_controls(
        tape: &Tape,
        plant: PolyhedralPlant,
    ) -> Result<(), Broken<OracleFailure>> using alloc: Alloc<'_> {
        let policy = SolverPolicy {
            enable_gcd: plant != PolyhedralPlant::SkipGcd,
            enable_direction_sign: plant != PolyhedralPlant::FlipDirectionSign,
            enable_reverse_order: plant != PolyhedralPlant::DropReverseOrder,
            enable_upper_bound: plant != PolyhedralPlant::DropUpperBound,
        };
        let finite_budget = SolverBudget {
            max_eq_steps: 0,
            max_splinters: 0,
            ..SolverBudget::DEFAULT
        };
        if solve_rows(&[row(3, -3, 1, true)], finite_budget, policy) != Feasibility::Unsat {
            return Err(Broken::Oracle(OracleFailure::GcdDisjoint));
        }

        let i = AffineExpr::var(0);
        let one = AffineExpr::constant(1);
        let four = AffineExpr::constant(4);
        let domain = rect(&[4]);
        let reverse_raw = [
            AffineAccess::read_1d(0, must_some(i.checked_sub(one))),
            AffineAccess::write_1d(0, i),
        ];
        compare_with_lattice(&domain, [4, 1, 1], &reverse_raw, i, four, policy)?;
        compare_with_lattice(&domain, [4, 1, 1], &[], i, one, policy)?;
        compare_with_lattice(&rect(&[4, 4]), [4, 4, 1], &anti_diagonal(), i, four, policy)?;
        random_lattice_case(tape, policy)
    }

    #[test]
    fn lattice_oracle_and_planted_solver_failures() {
        let alloc = heap().alloc();
        blaze_sim::controls(Config::cases(300), |tape: &Tape, plant: PolyhedralPlant| {
            with alloc = alloc { check_controls(tape, plant) }
        });
    }
}
