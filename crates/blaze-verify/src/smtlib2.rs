//! Deterministic `#![no_std]` SMT-LIB2 emitter (`QF_LIA` / `QF_BV`) writing directly into a
//! caller-provided byte/text buffer under `VerifyLimits::max_smtlib_bytes` (Rules 11, 18, 25).
//!
//! Emits clean, self-contained SMT-LIB2 queries for any [`crate::solver::Verdict::Unknown`]
//! obligation or external audit in Z3 / Bitwuzla:
//!
//! ```smt2
//! (set-logic QF_LIA)
//! (declare-const i Int)
//! (declare-const n Int)
//! (assert (>= n 0))
//! (assert (not (=> (and (<= 0 i) (< i n)) (< i n))))
//! (check-sat)
//! ```

#![blaze::sans_io]

use core::fmt::{self, Write};

use blaze_own::{Alloc, BrandedAlloc, LinearGuard, cap::Vec};

use crate::ir::{
    CmpOp, Expr, ExprId, FuncSymId, IntSort, Pred, PredId, VarId, VerifyError, VerifyIr,
};
pub use crate::vc::{PruneStats, TheorySlice};
use crate::vc::{
    PrunedObligation, VcKind, is_bitvector_func_name, is_builtin_smt_bv_op, is_const_expr,
    prune_and_isolate_context, prune_context_for_slice,
};

/// Target SMT-LIB2 logic for emission.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum SmtLogic {
    /// Quantifier-free linear (or non-linear when `*` appears) integer arithmetic.
    QfLia,
    /// Quantifier-free 64-bit bit-vectors. Arithmetic wraps at 64 bits, while
    /// comparisons extend operands to preserve signedness.
    QfBv64,
}

impl SmtLogic {
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            SmtLogic::QfLia => "QF_LIA",
            SmtLogic::QfBv64 => "QF_BV",
        }
    }
}

/// Typed error returned by SMT-LIB2 emission (`errors-name-the-thing`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SmtEmitError {
    /// Emitted query exceeded `VerifyLimits::max_smtlib_bytes` (`bounded-progress`).
    BufferLimitExceeded { limit: usize },
    /// Underlying `core::fmt::Write` target rejected a write.
    WriteFailed,
    /// AST depth cap exceeded while formatting.
    DepthExceeded { depth: u32, limit: u32 },
    /// Backing scratch allocator refused an allocation.
    AllocFailure,
    /// Underlying IR node handle was invalid.
    IrError(VerifyError),
}

/// Bounded `core::fmt::Write` wrapper enforcing `max_bytes` strictly (Rule 18).
struct BoundedWriter<'a, W: Write> {
    inner: &'a mut W,
    written: usize,
    max_bytes: usize,
    overflowed: bool,
}

impl<'a, W: Write> BoundedWriter<'a, W> {
    #[inline]
    fn new(inner: &'a mut W, max_bytes: usize) -> BoundedWriter<'a, W> {
        BoundedWriter { inner, written: 0, max_bytes, overflowed: false }
    }

    #[inline]
    fn finish(self) -> Result<usize, SmtEmitError> {
        if self.overflowed {
            Err(SmtEmitError::BufferLimitExceeded { limit: self.max_bytes })
        } else {
            Ok(self.written)
        }
    }
}

impl<W: Write> Write for BoundedWriter<'_, W> {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        let Some(next) = self.written.checked_add(s.len()).filter(|&n| n <= self.max_bytes) else {
            self.overflowed = true;
            return Err(fmt::Error);
        };
        self.inner.write_str(s)?;
        self.written = next;
        Ok(())
    }
}

/// Result summary returned by [`emit_smtlib2_isolated`] and [`emit_smtlib2_for_slice`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SmtEmitReport {
    /// Exact number of UTF-8 bytes written into the caller buffer.
    pub bytes_written: usize,
    /// Isolated [`TheorySlice`] chosen for the emitted query (`QF_LIA` / `QF_BV` / `QF_NIA`).
    pub slice: TheorySlice,
    /// Unreachable-context pruning statistics recorded before emission.
    pub prune_stats: PruneStats,
}

fn map_verify_err(e: VerifyError) -> SmtEmitError {
    match e {
        VerifyError::AllocFailure => SmtEmitError::AllocFailure,
        VerifyError::DepthExceeded { depth, limit } => SmtEmitError::DepthExceeded { depth, limit },
        VerifyError::TooManyVars { .. }
        | VerifyError::TooManyNodes { .. }
        | VerifyError::TooManyVcs { .. }
        | VerifyError::StepBudgetExhausted { .. }
        | VerifyError::InvalidVar { .. }
        | VerifyError::InvalidFunc { .. }
        | VerifyError::InvalidExpr { .. }
        | VerifyError::InvalidPred { .. }
        | VerifyError::InvalidStmt { .. }
        | VerifyError::MissingDecreases { .. }
        | VerifyError::MutualRecursionUnsupported { .. }
        | VerifyError::InvalidSpecDef { .. }
        | VerifyError::SubstitutionArity { .. }
        | VerifyError::NonVariableLength { .. }
        | VerifyError::TooManyArguments { .. }
        | VerifyError::FuncArityMismatch { .. }
        | VerifyError::NameTooLong { .. } => SmtEmitError::IrError(e),
    }
}

/// Emits a complete, deterministic, unreachable-context-pruned SMT-LIB2 validity query for `pred`
/// into `out`, returning the exact byte count written.
///
/// Uses `scratch` only for temporary sorted symbol tables (zero stored allocators).
pub fn emit_smtlib2<W: Write>(
    ir: &VerifyIr<'_>,
    pred: PredId,
    label: &str,
    kind: Option<VcKind>,
    logic: SmtLogic,
    out: &mut W,
    scratch: Alloc<'_>,
) -> Result<usize, SmtEmitError> {
    match logic {
        SmtLogic::QfBv64 => {
            emit_smtlib2_for_slice(ir, pred, label, kind, TheorySlice::BitVector, out, scratch)
                .map(|r| r.bytes_written)
        }
        SmtLogic::QfLia => BrandedAlloc::scope(scratch, |balloc| {
            let pruned = prune_and_isolate_context(ir, pred, balloc).map_err(map_verify_err)?;
            let pruned = LinearGuard::new(pruned, |p: PrunedObligation<'_>| p.free(balloc));
            if pruned.slice == TheorySlice::BitVector {
                drop(pruned);
                return emit_smtlib2_for_slice(ir, pred, label, kind, TheorySlice::LinearInt, out, scratch)
                    .map(|r| r.bytes_written);
            }
            emit_pruned_core(ir, &pruned, label, kind, out, scratch).map(|r| r.bytes_written)
        }),
    }
}

/// Emits an unreachable-context-pruned, theory-isolated SMT-LIB2 sub-query for `pred`
/// (Verus SOSP '24), automatically selecting the minimal logic header (`QF_LIA` vs `QF_BV`
/// vs `QF_NIA`, or `QF_UFLIA` / `QF_UFBV` / `QF_UFNIA` when uninterpreted functions remain).
pub fn emit_smtlib2_isolated<W: Write>(
    ir: &VerifyIr<'_>,
    pred: PredId,
    label: &str,
    kind: Option<VcKind>,
    out: &mut W,
    scratch: Alloc<'_>,
) -> Result<SmtEmitReport, SmtEmitError> {
    BrandedAlloc::scope(scratch, |balloc| {
        let pruned = prune_and_isolate_context(ir, pred, balloc).map_err(map_verify_err)?;
        let pruned = LinearGuard::new(pruned, |p: PrunedObligation<'_>| p.free(balloc));
        emit_pruned_core(ir, &pruned, label, kind, out, scratch)
    })
}

/// Emits an unreachable-context-pruned SMT-LIB2 sub-query explicitly targeted at `slice`
/// (`LinearInt` -> `QF_LIA`, `BitVector` -> `QF_BV`, `NonlinearArith` -> `QF_NIA`).
pub fn emit_smtlib2_for_slice<W: Write>(
    ir: &VerifyIr<'_>,
    pred: PredId,
    label: &str,
    kind: Option<VcKind>,
    slice: TheorySlice,
    out: &mut W,
    scratch: Alloc<'_>,
) -> Result<SmtEmitReport, SmtEmitError> {
    BrandedAlloc::scope(scratch, |balloc| {
        let pruned = prune_context_for_slice(ir, pred, slice, balloc).map_err(map_verify_err)?;
        let pruned = LinearGuard::new(pruned, |p: PrunedObligation<'_>| p.free(balloc));
        emit_pruned_core(ir, &pruned, label, kind, out, scratch)
    })
}

fn emit_pruned_core<W: Write>(
    ir: &VerifyIr<'_>,
    pruned: &PrunedObligation<'_>,
    label: &str,
    kind: Option<VcKind>,
    out: &mut W,
    scratch: Alloc<'_>,
) -> Result<SmtEmitReport, SmtEmitError> {
    let limits = ir.limits();
    let smt_logic = match pruned.slice {
        TheorySlice::BitVector => SmtLogic::QfBv64,
        TheorySlice::LinearInt | TheorySlice::NonlinearArith => SmtLogic::QfLia,
    };

    let mut vars = crate::scratch_vec(scratch);
    let mut lens = crate::scratch_vec(scratch);
    let mut funcs = crate::scratch_vec(scratch);
    let mut has_nonlinear_mul = false;
    let kept = pruned.kept_assumptions.as_slice();
    for pred in kept.iter().copied().chain(core::iter::once(pruned.goal)) {
        walk_pred(ir, pred, smt_logic, scratch, false, |token| match token {
            Token::Var(v) => push_unique(&mut vars, v, scratch),
            Token::Len(v) => {
                push_unique(&mut vars, v, scratch)?;
                push_unique(&mut lens, v, scratch)
            }
            Token::Function(f) => push_unique(&mut funcs, f, scratch),
            Token::Product(a, b, depth) => {
                if !is_const_expr(ir, a, depth, limits.max_depth).map_err(map_verify_err)?
                    && !is_const_expr(ir, b, depth, limits.max_depth).map_err(map_verify_err)?
                {
                    has_nonlinear_mul = true;
                }
                Ok(())
            }
            Token::Text(_) | Token::Constant(_) => Ok(()),
        })?;
    }
    vars.as_mut_slice().sort_unstable();
    lens.as_mut_slice().sort_unstable();
    funcs.as_mut_slice().sort_unstable();

    let mut w = BoundedWriter::new(out, limits.max_smtlib_bytes);

    let emit_result = (|| -> Result<(), SmtEmitError> {
        // Header comment naming the obligation.
        write_checked(&mut w, "; blaze-verify SMT-LIB2 obligation: ")?;
        write_sanitized_comment(&mut w, label)?;
        if let Some(k) = kind {
            write_checked(&mut w, " [")?;
            write_checked(&mut w, k.tag())?;
            write_checked(&mut w, "]")?;
        }
        write_checked(&mut w, "\n")?;

        // Minimal logic header per isolated theory slice (`QF_LIA` / `QF_BV` / `QF_NIA`,
        // adding `UF` only when non-builtin uninterpreted functions remain after pruning).
        write_checked(&mut w, "(set-logic ")?;
        let logic_header = match pruned.slice {
            TheorySlice::LinearInt => {
                if has_nonlinear_mul {
                    TheorySlice::NonlinearArith.smt_logic_header_with_uf(!funcs.is_empty())
                } else {
                    TheorySlice::LinearInt.smt_logic_header_with_uf(!funcs.is_empty())
                }
            }
            TheorySlice::BitVector => {
                TheorySlice::BitVector.smt_logic_header_with_uf(!funcs.is_empty())
            }
            TheorySlice::NonlinearArith => {
                TheorySlice::NonlinearArith.smt_logic_header_with_uf(!funcs.is_empty())
            }
        };
        write_checked(&mut w, logic_header)?;
        write_checked(&mut w, ")\n")?;

        let sort_str = match smt_logic {
            SmtLogic::QfLia => "Int",
            SmtLogic::QfBv64 => "(_ BitVec 64)",
        };

        // Declare reachable variables only.
        for &v in vars.as_slice() {
            write_checked(&mut w, "(declare-const ")?;
            write_var_symbol(&mut w, ir, v)?;
            write_checked(&mut w, " ")?;
            write_checked(&mut w, sort_str)?;
            write_checked(&mut w, ")\n")?;
        }

        // Declare reachable `len(<var>)` constants.
        for &v in lens.as_slice() {
            write_checked(&mut w, "(declare-const ")?;
            write_len_symbol(&mut w, ir, v)?;
            write_checked(&mut w, " ")?;
            write_checked(&mut w, sort_str)?;
            write_checked(&mut w, ")\n")?;
        }

        // Declare reachable uninterpreted functions.
        for &f in funcs.as_slice() {
            let info = ir.func_info(f).map_err(SmtEmitError::IrError)?;
            write_checked(&mut w, "(declare-fun ")?;
            write_func_symbol(&mut w, ir, f)?;
            write_checked(&mut w, " (")?;
            for position in 0..info.arity.0 {
                if position != 0 {
                    write_checked(&mut w, " ")?;
                }
                write_checked(&mut w, sort_str)?;
            }
            write_checked(&mut w, ") ")?;
            write_checked(&mut w, sort_str)?;
            write_checked(&mut w, ")\n")?;
        }

        // Domain axioms for reachable variables (under integer slices; bitvectors carry width).
        if smt_logic == SmtLogic::QfLia {
            for &v in vars.as_slice() {
                let info = ir.var_info(v).map_err(SmtEmitError::IrError)?;
                emit_sort_axiom_lia(&mut w, ir, v, info.sort)?;
            }
            for &v in lens.as_slice() {
                write_checked(&mut w, "(assert (>= ")?;
                write_len_symbol(&mut w, ir, v)?;
                write_checked(&mut w, " 0))\n")?;
            }
            // Pairwise congruence axioms for reachable `len` terms.
            let len_slice = lens.as_slice();
            let mut lengths = len_slice.iter();
            while let Some(&la) = lengths.next() {
                for &lb in lengths.as_slice() {
                    write_checked(&mut w, "(assert (=> (= ")?;
                    write_var_symbol(&mut w, ir, la)?;
                    write_checked(&mut w, " ")?;
                    write_var_symbol(&mut w, ir, lb)?;
                    write_checked(&mut w, ") (= ")?;
                    write_len_symbol(&mut w, ir, la)?;
                    write_checked(&mut w, " ")?;
                    write_len_symbol(&mut w, ir, lb)?;
                    write_checked(&mut w, ")))\n")?;
                }
            }
        } else {
            for &v in vars.as_slice() {
                if ir.var_info(v).map_err(map_verify_err)?.sort == IntSort::Bool {
                    write_checked(&mut w, "(assert (bvule ")?;
                    write_var_symbol(&mut w, ir, v)?;
                    write_checked(&mut w, " #x0000000000000001))\n")?;
                }
            }
        }

        // Kept reachable assumptions (unreachable/out-of-slice assumptions are pruned).
        for &apred in kept {
            write_checked(&mut w, "(assert ")?;
            emit_pred(&mut w, ir, apred, smt_logic, scratch)?;
            write_checked(&mut w, ")\n")?;
        }

        // Negated goal obligation: UNSAT iff valid.
        write_checked(&mut w, "(assert (not ")?;
        emit_pred(&mut w, ir, pruned.goal, smt_logic, scratch)?;
        write_checked(&mut w, "))\n(check-sat)\n")?;
        Ok(())
    })();

    match emit_result {
        Ok(()) => {
            let bytes_written = w.finish()?;
            Ok(SmtEmitReport {
                bytes_written,
                slice: pruned.slice,
                prune_stats: pruned.stats,
            })
        }
        Err(e) => {
            if w.overflowed {
                Err(SmtEmitError::BufferLimitExceeded { limit: limits.max_smtlib_bytes })
            } else {
                Err(e)
            }
        }
    }
}

fn emit_sort_axiom_lia<W: Write>(
    w: &mut BoundedWriter<'_, W>,
    ir: &VerifyIr<'_>,
    var: VarId,
    sort: IntSort,
) -> Result<(), SmtEmitError> {
    let (lo, hi) = sort.bounds();
    if let Some(l) = lo {
        write_checked(w, "(assert (>= ")?;
        write_var_symbol(w, ir, var)?;
        write_checked(w, " ")?;
        write_lia_int(w, l)?;
        write_checked(w, "))\n")?;
    }
    if let Some(h) = hi {
        write_checked(w, "(assert (<= ")?;
        write_var_symbol(w, ir, var)?;
        write_checked(w, " ")?;
        write_lia_int(w, h)?;
        write_checked(w, "))\n")?;
    }
    Ok(())
}

enum Token<'a> {
    Text(&'a str),
    Constant(i128),
    Var(VarId),
    Len(VarId),
    Function(FuncSymId),
    Product(ExprId, ExprId, u32),
}

enum Frame {
    Predicate(PredId, u32),
    Expression(ExprId, u32),
    BvOperand(ExprId, u32, bool),
    Text(&'static str),
}

// The IR stores sorts on variables, not on each operation. Follow the
// value operands (never a shift count or an ITE guard). Uninterpreted
// results retain the signed BV64 convention. Literal-only words have
// no declared signedness and take the order of the other operand.
fn unsigned_bv_result(
    ir: &VerifyIr<'_>,
    expr: ExprId,
    depth: u32,
    scratch: Alloc<'_>,
) -> Result<Option<bool>, SmtEmitError> {
    let mut work = crate::scratch_vec(scratch);
    with alloc = scratch { work.try_push((expr, depth)) }.map_err(|_| SmtEmitError::AllocFailure)?;
    let mut unsigned: Option<bool> = None;
    let mut record = |value: bool| {
        if unsigned.is_some_and(|old| old != value) {
            // A mixed expression has no single BV order. Report the invalid
            // operand through the existing public IR error channel.
            return Err(SmtEmitError::IrError(VerifyError::InvalidExpr {
                expr, count: ir.expr_count(),
            }));
        }
        unsigned = Some(value);
        Ok(())
    };
    let mut remaining = ir.limits().max_smtlib_bytes;
    while let Some((id, depth)) = work.pop() {
        remaining = remaining.checked_sub(1).ok_or(SmtEmitError::BufferLimitExceeded {
            limit: ir.limits().max_smtlib_bytes,
        })?;
        if depth > ir.limits().max_depth {
            return Err(SmtEmitError::DepthExceeded { depth, limit: ir.limits().max_depth });
        }
        let next = depth.checked_add(1).ok_or(SmtEmitError::DepthExceeded {
            depth, limit: ir.limits().max_depth,
        })?;
        match ir.expr(id).map_err(map_verify_err)? {
            Expr::Var(v) => {
                let info = ir.var_info(v).map_err(map_verify_err)?;
                // Havoc forgets entry refinements but retains the source word order.
                let sort = match info.havoc_source(v) {
                    Some(source) => ir.var_info(source).map_err(map_verify_err)?.sort,
                    None => info.sort,
                };
                match sort {
                    IntSort::U64 | IntSort::Nat | IntSort::Bool => record(true)?,
                    IntSort::Range { min, max } => {
                        if min > max || min < i128::from(i64::MIN) || max > i128::from(u64::MAX)
                            || (min < 0 && max > i128::from(i64::MAX))
                        {
                            return Err(SmtEmitError::IrError(VerifyError::InvalidExpr {
                                expr: id, count: ir.expr_count(),
                            }));
                        }
                        record(max > i128::from(i64::MAX))?;
                    }
                    IntSort::Int | IntSort::I64 => record(false)?,
                }
            }
            Expr::Len(_) | Expr::Bool(_) => record(true)?,
            // Out-of-signed-range literals cannot inherit signed order. Likewise a
            // negative literal must not turn into a large unsigned bound.
            Expr::Const(c) => {
                if c < 0 {
                    record(false)?;
                } else if c > i128::from(i64::MAX) {
                    record(true)?;
                }
            }
            Expr::Neg(a) => with alloc = scratch { work.try_push((a, next)) }.map_err(|_| SmtEmitError::AllocFailure)?,
            Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b)
            | Expr::Ite { then_expr: a, else_expr: b, .. } => {
                with alloc = scratch { work.try_push((a, next)) }.map_err(|_| SmtEmitError::AllocFailure)?;
                with alloc = scratch { work.try_push((b, next)) }.map_err(|_| SmtEmitError::AllocFailure)?;
            }
            Expr::App { func, args_start, args_len } => {
                let name = ir.func_name(func);
                if !is_builtin_smt_bv_op(name) || args_len != (if name == "bvnot" { 1 } else { 2 }) {
                    record(false)?;
                } else if matches!(name, "bvudiv" | "bvurem" | "bvlshr") {
                    record(true)?;
                } else if matches!(name, "bvsdiv" | "bvsrem" | "bvashr") {
                    record(false)?;
                } else {
                    let count = if name == "bvshl" { 1 } else { usize::from(args_len) };
                    for &arg in ir.app_args(args_start, args_len).iter().take(count) {
                        with alloc = scratch { work.try_push((arg, next)) }.map_err(|_| SmtEmitError::AllocFailure)?;
                    }
                }
            }
        }
    }
    Ok(unsigned)
}

// Share the exact traversal between declarations and terms. In particular, a
// predicate nested in an integer expression can introduce its own symbols.
fn walk_pred<'a>(
    ir: &'a VerifyIr<'_>,
    pred: PredId,
    logic: SmtLogic,
    scratch: Alloc<'_>,
    emit_terms: bool,
    mut visit: impl FnMut(Token<'a>) -> Result<(), SmtEmitError>,
) -> Result<(), SmtEmitError> {
    use Frame::{BvOperand, Expression, Predicate, Text};
    let limit = ir.limits().max_depth;
    let bv = logic == SmtLogic::QfBv64;
    let mut stack = crate::scratch_vec(scratch);
    with alloc = scratch {
        stack.try_push(Predicate(pred, 0)).map_err(|_| SmtEmitError::AllocFailure)?;
        // Every frame emits at least one byte. Bound the declaration pass too,
        // before a shared subexpression can expand into an oversized query.
        let mut remaining = ir.limits().max_smtlib_bytes;
        while let Some(frame) = stack.pop() {
            remaining = remaining.checked_sub(1).ok_or(SmtEmitError::BufferLimitExceeded {
                limit: ir.limits().max_smtlib_bytes,
            })?;
            let depth = match frame {
                Text(_) => 0,
                Predicate(_, depth) | Expression(_, depth) | BvOperand(_, depth, _) => depth,
            };
            if depth > limit {
                return Err(SmtEmitError::DepthExceeded { depth, limit });
            }
            let next = depth.checked_add(1).ok_or(SmtEmitError::DepthExceeded { depth, limit })?;
            stack.try_reserve(6).map_err(|_| SmtEmitError::AllocFailure)?;
            match frame {
                Text(text) => visit(Token::Text(text))?,
                Predicate(id, _) => match ir.pred(id).map_err(map_verify_err)? {
                    Pred::True => visit(Token::Text("true"))?,
                    Pred::False => visit(Token::Text("false"))?,
                    Pred::Not(p) => {
                        visit(Token::Text("(not "))?;
                        stack.push(Text(")"));
                        stack.push(Predicate(p, next));
                    }
                    p @ (Pred::And(a, b) | Pred::Or(a, b) | Pred::Implies(a, b)) => {
                        let op = if matches!(p, Pred::And(..)) {
                            "(and "
                        } else if matches!(p, Pred::Or(..)) {
                            "(or "
                        } else {
                            "(=> "
                        };
                        visit(Token::Text(op))?;
                        stack.push(Text(")"));
                        stack.push(Predicate(b, next));
                        stack.push(Text(" "));
                        stack.push(Predicate(a, next));
                    }
                    Pred::Cmp { op, lhs, rhs } => {
                        let symbol = match op {
                            CmpOp::Ne => "(not (= ",
                            CmpOp::Eq => "(= ",
                            CmpOp::Lt => if bv { "(bvslt " } else { "(< " },
                            CmpOp::Le => if bv { "(bvsle " } else { "(<= " },
                            CmpOp::Gt => if bv { "(bvsgt " } else { "(> " },
                            CmpOp::Ge => if bv { "(bvsge " } else { "(>= " },
                        };
                        visit(Token::Text(symbol))?;
                        stack.push(Text(if op == CmpOp::Ne { "))" } else { ")" }));
                        if emit_terms && bv {
                            // Signed order on 65 bits covers both i64 and u64
                            // without treating bit 63 of an unsigned word as negative.
                            // Equality must use the same embedding as ordering.
                            let left = unsigned_bv_result(ir, lhs, next, scratch)?;
                            let right = unsigned_bv_result(ir, rhs, next, scratch)?;
                            stack.push(BvOperand(rhs, next, right.or(left) == Some(true)));
                            stack.push(Text(" "));
                            stack.push(BvOperand(lhs, next, left.or(right) == Some(true)));
                        } else {
                            stack.push(Expression(rhs, next));
                            stack.push(Text(" "));
                            stack.push(Expression(lhs, next));
                        }
                    }
                },
                BvOperand(id, depth, unsigned) => {
                    visit(Token::Text(if unsigned {
                        "((_ zero_extend 1) "
                    } else {
                        "((_ sign_extend 1) "
                    }))?;
                    stack.push(Text(")"));
                    stack.push(Expression(id, depth));
                }
                Expression(id, _) => match ir.expr(id).map_err(map_verify_err)? {
                    Expr::Const(c) => {
                        if bv && (c < i128::from(i64::MIN) || c > i128::from(u64::MAX)) {
                            return Err(SmtEmitError::IrError(VerifyError::InvalidExpr {
                                expr: id, count: ir.expr_count(),
                            }));
                        }
                        visit(Token::Constant(c))?;
                    }
                    Expr::Var(v) => visit(Token::Var(v))?,
                    Expr::Len(v) => visit(Token::Len(v))?,
                    Expr::Neg(a) => {
                        visit(Token::Text(if bv { "(bvneg " } else { "(- " }))?;
                        stack.push(Text(")"));
                        stack.push(Expression(a, next));
                    }
                    e @ (Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b)) => {
                        let symbol = if matches!(e, Expr::Add(..)) {
                            if bv { "(bvadd " } else { "(+ " }
                        } else if matches!(e, Expr::Sub(..)) {
                            if bv { "(bvsub " } else { "(- " }
                        } else {
                            visit(Token::Product(a, b, next))?;
                            if bv { "(bvmul " } else { "(* " }
                        };
                        visit(Token::Text(symbol))?;
                        stack.push(Text(")"));
                        stack.push(Expression(b, next));
                        stack.push(Text(" "));
                        stack.push(Expression(a, next));
                    }
                    Expr::Bool(p) => {
                        visit(Token::Text("(ite "))?;
                        stack.push(Text(if bv {
                            " #x0000000000000001 #x0000000000000000)"
                        } else {
                            " 1 0)"
                        }));
                        stack.push(Predicate(p, next));
                    }
                    Expr::Ite { cond, then_expr, else_expr } => {
                        visit(Token::Text("(ite "))?;
                        stack.push(Text(")"));
                        stack.push(Expression(else_expr, next));
                        stack.push(Text(" "));
                        stack.push(Expression(then_expr, next));
                        stack.push(Text(" "));
                        stack.push(Predicate(cond, next));
                    }
                    Expr::App { func, args_start, args_len } => {
                        let args = ir.app_args(args_start, args_len);
                        ir.check_arity(func, args.len()).map_err(map_verify_err)?;
                        if args.len() != usize::from(args_len) {
                            return Err(SmtEmitError::IrError(VerifyError::InvalidExpr {
                                expr: id, count: ir.expr_count(),
                            }));
                        }
                        if !args.is_empty() {
                            visit(Token::Text("("))?;
                            stack.push(Text(")"));
                        }
                        let name = ir.func_name(func);
                        let builtin_arity = if name == "bvnot" { 1 } else { 2 };
                        if is_bitvector_func_name(name) {
                            let invalid = SmtEmitError::IrError(VerifyError::InvalidExpr {
                                expr: id, count: ir.expr_count(),
                            });
                            if !bv || !is_builtin_smt_bv_op(name) || args_len != builtin_arity {
                                return Err(invalid);
                            }
                            if matches!(name, "bvshl" | "bvlshr" | "bvashr") {
                                // SMT defines oversized shifts. This slice has exactly
                                // BV64 operands and carries no dynamic count proof.
                                let [_, rhs] = args else { return Err(invalid) };
                                let Expr::Const(count) = ir.expr(*rhs).map_err(map_verify_err)? else {
                                    return Err(invalid);
                                };
                                if count < 0 || count >= i128::from(u64::BITS) {
                                    return Err(invalid);
                                }
                            } else if matches!(name, "bvudiv" | "bvurem" | "bvsdiv" | "bvsrem") {
                                // SMT totalizes division. Without a definedness obligation
                                // only accept divisors that exclude zero and MIN / -1.
                                let [_, rhs] = args else { return Err(invalid) };
                                let Expr::Const(divisor) = ir.expr(*rhs).map_err(map_verify_err)? else {
                                    return Err(invalid);
                                };
                                if divisor == 0 || (matches!(name, "bvsdiv" | "bvsrem")
                                    && (divisor == -1 || divisor == i128::from(u64::MAX)))
                                {
                                    return Err(invalid);
                                }
                            }
                            visit(Token::Text(name))?;
                        } else {
                            visit(Token::Function(func))?;
                        }
                        let slots = args.len().checked_mul(2).ok_or(SmtEmitError::AllocFailure)?;
                        stack.try_reserve(slots).map_err(|_| SmtEmitError::AllocFailure)?;
                        for &arg in args.iter().rev() {
                            stack.push(Expression(arg, next));
                            stack.push(Text(" "));
                        }
                    }
                },
            }
        }
        Ok(())
    }
}

fn emit_pred<W: Write>(
    w: &mut BoundedWriter<'_, W>,
    ir: &VerifyIr<'_>,
    pred: PredId,
    logic: SmtLogic,
    scratch: Alloc<'_>,
) -> Result<(), SmtEmitError> {
    walk_pred(ir, pred, logic, scratch, true, |token| match token {
        Token::Text(text) => write_checked(w, text),
        Token::Constant(c) => match logic {
            SmtLogic::QfLia => write_lia_int(w, c),
            SmtLogic::QfBv64 => write_bv64_int(w, c),
        },
        Token::Var(v) => write_var_symbol(w, ir, v),
        Token::Len(v) => write_len_symbol(w, ir, v),
        Token::Function(f) => write_func_symbol(w, ir, f),
        Token::Product(..) => Ok(()),
    })
}

fn write_checked<W: Write>(w: &mut BoundedWriter<'_, W>, s: &str) -> Result<(), SmtEmitError> {
    w.write_str(s).map_err(|_| {
        if w.overflowed {
            SmtEmitError::BufferLimitExceeded { limit: w.max_bytes }
        } else {
            SmtEmitError::WriteFailed
        }
    })
}

fn write_sanitized_comment<W: Write>(
    w: &mut BoundedWriter<'_, W>,
    s: &str,
) -> Result<(), SmtEmitError> {
    for b in s.bytes() {
        if b.is_ascii_graphic() {
            w.write_char(char::from(b)).map_err(|_| SmtEmitError::WriteFailed)?;
        } else {
            write_checked(w, " ")?;
        }
    }
    Ok(())
}

fn write_lia_int<W: Write>(w: &mut BoundedWriter<'_, W>, c: i128) -> Result<(), SmtEmitError> {
    if c < 0 {
        write_checked(w, "(- ")?;
        write!(w, "{}", c.unsigned_abs()).map_err(|_| SmtEmitError::WriteFailed)?;
        write_checked(w, ")")
    } else {
        write!(w, "{c}").map_err(|_| SmtEmitError::WriteFailed)
    }
}

fn write_bv64_int<W: Write>(w: &mut BoundedWriter<'_, W>, c: i128) -> Result<(), SmtEmitError> {
    let bits = c & i128::from(u64::MAX);
    write!(w, "#x{bits:016x}").map_err(|_| SmtEmitError::WriteFailed)
}

fn write_var_symbol<W: Write>(
    w: &mut BoundedWriter<'_, W>,
    ir: &VerifyIr<'_>,
    var: VarId,
) -> Result<(), SmtEmitError> {
    let name = ir.var_name(var);
    if is_simple_smt_ident(name) {
        write!(w, "{name}_v{}", var.0).map_err(|_| SmtEmitError::WriteFailed)
    } else {
        write!(w, "v{}", var.0).map_err(|_| SmtEmitError::WriteFailed)
    }
}

fn write_len_symbol<W: Write>(
    w: &mut BoundedWriter<'_, W>,
    ir: &VerifyIr<'_>,
    var: VarId,
) -> Result<(), SmtEmitError> {
    let name = ir.var_name(var);
    if is_simple_smt_ident(name) {
        write!(w, "len_{name}_v{}", var.0).map_err(|_| SmtEmitError::WriteFailed)
    } else {
        write!(w, "len_v{}", var.0).map_err(|_| SmtEmitError::WriteFailed)
    }
}

fn write_func_symbol<W: Write>(
    w: &mut BoundedWriter<'_, W>,
    ir: &VerifyIr<'_>,
    func: FuncSymId,
) -> Result<(), SmtEmitError> {
    let name = ir.func_name(func);
    if is_simple_smt_ident(name) {
        write!(w, "{name}_f{}", func.0).map_err(|_| SmtEmitError::WriteFailed)
    } else {
        write!(w, "f{}", func.0).map_err(|_| SmtEmitError::WriteFailed)
    }
}

fn is_simple_smt_ident(s: &str) -> bool {
    let Some((&first, rest)) = s.as_bytes().split_first() else {
        return false;
    };
    if !(first.is_ascii_alphabetic() || first == b'_') {
        return false;
    }
    for &b in rest {
        if !(b.is_ascii_alphanumeric() || b == b'_') {
            return false;
        }
    }
    true
}

fn push_unique<T: Copy + PartialEq>(
    vec: &mut Vec<T>,
    val: T,
    scratch: Alloc<'_>,
) -> Result<(), SmtEmitError> {
    if !vec.as_slice().contains(&val) {
        with alloc = scratch { vec.try_push(val) }.map_err(|_| SmtEmitError::AllocFailure)?;
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn bv_order_preserves_the_high_unsigned_bit() {
    use blaze_own::testing::{Counting, TestHeap};
    use blaze_own::{Erased, String as OwnString};
    use crate::ir::VerifyLimits;

    let erased = Erased::new(Counting::new(TestHeap));
    let scratch = Alloc::of(&erased);
    let built = BrandedAlloc::scope(scratch, |alloc| -> Result<(), VerifyError> {
        let mut ir = LinearGuard::new(VerifyIr::new(VerifyLimits::SHIPPED), |v: VerifyIr<'_>| {
            v.free(alloc);
        });
        let u = ir.add_var("u", IntSort::U64, alloc)?;
        let s = ir.add_var("s", IntSort::I64, alloc)?;
        let x = ir.var(u, alloc)?;
        let y = ir.var(s, alloc)?;
        let high = ir.const_int(1i128 << 63, alloc)?;
        let mixed = ir.lt(x, y, alloc)?;
        let bound = ir.ge(x, high, alloc)?;
        let pred = ir.and(mixed, bound, alloc)?;
        let mut out = OwnString::new_in(scratch);
        assert!(emit_smtlib2(&ir, pred, "order", None, SmtLogic::QfBv64, &mut out, scratch).is_ok());
        assert!(out.as_str().contains("(bvslt ((_ zero_extend 1) u_v0) ((_ sign_extend 1) s_v1))"));
        assert!(out.as_str().contains("((_ zero_extend 1) #x8000000000000000)"));
        for (comparison, expected) in [
            (ir.eq(x, y, alloc)?, "(= ((_ zero_extend 1) u_v0) ((_ sign_extend 1) s_v1))"),
            (ir.ne(x, y, alloc)?, "(not (= ((_ zero_extend 1) u_v0) ((_ sign_extend 1) s_v1)))"),
        ] {
            let mut query = OwnString::new_in(scratch);
            assert!(emit_smtlib2(&ir, comparison, "equality", None, SmtLogic::QfBv64, &mut query, scratch).is_ok());
            assert!(query.as_str().contains(expected));
        }
        let sum = ir.add(x, y, alloc)?;
        let ambiguous = ir.lt(sum, high, alloc)?;
        assert_eq!(
            emit_smtlib2(&ir, ambiguous, "mixed", None, SmtLogic::QfBv64, &mut out, scratch),
            Err(SmtEmitError::IrError(VerifyError::InvalidExpr {
                expr: sum, count: ir.expr_count(),
            })),
        );
        let range = IntSort::Range { min: 0, max: 1i128 << 63 };
        let r = ir.add_var("r", range, alloc)?;
        let havoc = ir.add_synthetic_var(u, IntSort::Int, "_loop", alloc)?;
        for var in [r, havoc] {
            let value = ir.var(var, alloc)?;
            assert_eq!(unsigned_bv_result(&ir, value, 0, scratch), Ok(Some(true)));
        }
        Ok(())
    });
    assert_eq!(built, Ok(()));
    erased.inner().assert_empty();
}

#[cfg(test)]
mod tests {
    use super::{SmtEmitError, SmtLogic, emit_smtlib2};
    use blaze_own::testing::{Counting, TestHeap};
    use blaze_own::{Alloc, BrandedAlloc, Erased, LinearGuard, String as OwnString};
    use crate::ir::{FuncArity, IntSort, VerifyError, VerifyIr, VerifyLimits};

    #[test]
    fn bv_totalization_cannot_hide_an_undefined_operation() {
        let erased = Erased::new(Counting::new(TestHeap));
        let scratch = Alloc::of(&erased);
        let built = BrandedAlloc::scope(scratch, |alloc| -> Result<(), VerifyError> {
            let mut ir = LinearGuard::new(VerifyIr::new(VerifyLimits::SHIPPED), |v: VerifyIr<'_>| {
                v.free(alloc);
            });
            let lhs = ir.const_int(i128::from(i64::MIN), alloc)?;
            let var = ir.add_var("count", IntSort::I64, alloc)?;
            let dynamic = ir.var(var, alloc)?;
            let zero = ir.const_int(0, alloc)?;
            let minus_one = ir.const_int(-1, alloc)?;
            let all_ones = ir.const_int(i128::from(u64::MAX), alloc)?;
            let last = ir.const_int(63, alloc)?;
            let width = ir.const_int(64, alloc)?;
            for name in ["bvshl", "bvlshr", "bvashr", "bvudiv", "bvurem", "bvsdiv", "bvsrem"] {
                let func = ir.add_func(name, FuncArity::BINARY, alloc)?;
                let shift = matches!(name, "bvshl" | "bvlshr" | "bvashr");
                let unsigned_div = matches!(name, "bvudiv" | "bvurem");
                for (rhs, valid) in [
                    (dynamic, false), (zero, shift), (minus_one, unsigned_div),
                    (all_ones, unsigned_div), (last, true), (width, !shift),
                ] {
                    let word = ir.app2(func, lhs, rhs, alloc)?;
                    let goal = ir.eq(word, word, alloc)?;
                    let mut out = OwnString::new_in(scratch);
                    let result = emit_smtlib2(&ir, goal, name, None, SmtLogic::QfBv64, &mut out, scratch);
                    if valid {
                        assert!(result.is_ok(), "{result:?}");
                    } else {
                        assert_eq!(result, Err(SmtEmitError::IrError(VerifyError::InvalidExpr {
                            expr: word, count: ir.expr_count(),
                        })));
                        assert!(out.as_str().is_empty());
                        let verdict = crate::solver::prove_pred(&ir, goal, alloc);
                        assert!(verdict.is_unknown());
                        verdict.free(alloc);
                    }
                }
            }
            Ok(())
        });
        assert_eq!(built, Ok(()));
        erased.inner().assert_empty();
    }
}
