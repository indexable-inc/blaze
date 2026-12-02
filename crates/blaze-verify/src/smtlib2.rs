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
//! (get-model)
//! ```

#![blaze::sans_io]

use core::fmt::{self, Write};

use blaze_own::{Alloc, Vec as OwnVec};

use crate::ir::{
    CmpOp, Expr, ExprId, FuncArity, FuncSymId, IntSort, Pred, PredId, VarId, VerifyError, VerifyIr,
};
use crate::vc::VcKind;

/// Target SMT-LIB2 logic for emission.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum SmtLogic {
    /// Quantifier-free linear (or non-linear when `*` appears) integer arithmetic.
    QfLia,
    /// Quantifier-free 64-bit bit-vectors (`(_ BitVec 64)`).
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
        let next = self.written.saturating_add(s.len());
        if next > self.max_bytes {
            self.overflowed = true;
            return Err(fmt::Error);
        }
        self.inner.write_str(s)?;
        self.written = next;
        Ok(())
    }
}

/// Emits a complete, deterministic SMT-LIB2 validity query for `pred` (`(assert (not <pred>))`)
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
    let limits = ir.limits();
    let mut syms = SymbolCollector {
        vars: OwnVec::new_in(scratch),
        lens: OwnVec::new_in(scratch),
        funcs: OwnVec::new_in(scratch),
        has_nonlinear_mul: false,
        max_depth: limits.max_depth,
    };

    syms.collect_pred(ir, pred, 0)?;

    // Canonical deterministic ordering (Rule 25).
    syms.vars.sort_unstable();
    syms.lens.sort_unstable();
    syms.funcs.sort_unstable();

    let vars = syms.vars;
    let lens = syms.lens;
    let funcs = syms.funcs;
    let has_nonlinear_mul = syms.has_nonlinear_mul;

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

        // Logic declaration (upgrade `QF_LIA` to `QF_NIA` if non-linear multiplication appears,
        // or `QF_UFLIA`/`QF_UFNIA` if uninterpreted functions appear, while keeping explicit
        // `QF_LIA` / `QF_BV` when pure).
        write_checked(&mut w, "(set-logic ")?;
        match logic {
            SmtLogic::QfLia => {
                if !funcs.is_empty() && has_nonlinear_mul {
                    write_checked(&mut w, "QF_UFNIA")?;
                } else if !funcs.is_empty() {
                    write_checked(&mut w, "QF_UFLIA")?;
                } else if has_nonlinear_mul {
                    write_checked(&mut w, "QF_NIA")?;
                } else {
                    write_checked(&mut w, "QF_LIA")?;
                }
            }
            SmtLogic::QfBv64 => {
                if !funcs.is_empty() {
                    write_checked(&mut w, "QF_UFBV")?;
                } else {
                    write_checked(&mut w, "QF_BV")?;
                }
            }
        }
        write_checked(&mut w, ")\n")?;

        let sort_str = match logic {
            SmtLogic::QfLia => "Int",
            SmtLogic::QfBv64 => "(_ BitVec 64)",
        };

        // Declare variables.
        let mut i = 0;
        while i < vars.len() {
            let v = vars[i];
            write_checked(&mut w, "(declare-const ")?;
            write_var_symbol(&mut w, ir, v)?;
            write_checked(&mut w, " ")?;
            write_checked(&mut w, sort_str)?;
            write_checked(&mut w, ")\n")?;
            i += 1;
        }

        // Declare `len(<var>)` constants (and congruence function if multiple lengths appear).
        let mut li = 0;
        while li < lens.len() {
            let v = lens[li];
            write_checked(&mut w, "(declare-const ")?;
            write_len_symbol(&mut w, ir, v)?;
            write_checked(&mut w, " ")?;
            write_checked(&mut w, sort_str)?;
            write_checked(&mut w, ")\n")?;
            li += 1;
        }

        // Declare uninterpreted functions.
        let mut fi = 0;
        while fi < funcs.len() {
            let f = funcs[fi];
            let info = ir.func_info(f).map_err(SmtEmitError::IrError)?;
            write_checked(&mut w, "(declare-fun ")?;
            write_func_symbol(&mut w, ir, f)?;
            write_checked(&mut w, " (")?;
            write_checked(&mut w, sort_str)?;
            if info.arity == FuncArity::Binary {
                write_checked(&mut w, " ")?;
                write_checked(&mut w, sort_str)?;
            }
            write_checked(&mut w, ") ")?;
            write_checked(&mut w, sort_str)?;
            write_checked(&mut w, ")\n")?;
            fi += 1;
        }

        // Domain axioms for variables (under `QF_LIA`; bit-vectors carry width inherently).
        if logic == SmtLogic::QfLia {
            let mut vi = 0;
            while vi < vars.len() {
                let v = vars[vi];
                let info = ir.var_info(v).map_err(SmtEmitError::IrError)?;
                emit_sort_axiom_lia(&mut w, ir, v, info.sort)?;
                vi += 1;
            }
            let mut lj = 0;
            while lj < lens.len() {
                let v = lens[lj];
                write_checked(&mut w, "(assert (>= ")?;
                write_len_symbol(&mut w, ir, v)?;
                write_checked(&mut w, " 0))\n")?;
                lj += 1;
            }
            // Pairwise congruence axioms for `len`: `(= a b) => (= len_a len_b)`.
            let mut a = 0;
            while a < lens.len() {
                let mut b = a + 1;
                while b < lens.len() {
                    write_checked(&mut w, "(assert (=> (= ")?;
                    write_var_symbol(&mut w, ir, lens[a])?;
                    write_checked(&mut w, " ")?;
                    write_var_symbol(&mut w, ir, lens[b])?;
                    write_checked(&mut w, ") (= ")?;
                    write_len_symbol(&mut w, ir, lens[a])?;
                    write_checked(&mut w, " ")?;
                    write_len_symbol(&mut w, ir, lens[b])?;
                    write_checked(&mut w, ")))\n")?;
                    b += 1;
                }
                a += 1;
            }
        }

        // Negated obligation: UNSAT iff valid.
        write_checked(&mut w, "(assert (not ")?;
        emit_pred(&mut w, ir, pred, logic, 0, limits.max_depth)?;
        write_checked(&mut w, "))\n(check-sat)\n(get-model)\n")?;
        Ok(())
    })();

    match emit_result {
        Ok(()) => w.finish(),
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

fn emit_pred<W: Write>(
    w: &mut BoundedWriter<'_, W>,
    ir: &VerifyIr<'_>,
    pred: PredId,
    logic: SmtLogic,
    depth: u32,
    max_depth: u32,
) -> Result<(), SmtEmitError> {
    if depth > max_depth {
        return Err(SmtEmitError::DepthExceeded { depth, limit: max_depth });
    }
    match ir.pred(pred).map_err(SmtEmitError::IrError)? {
        Pred::True => write_checked(w, "true"),
        Pred::False => write_checked(w, "false"),
        Pred::Not(inner) => {
            write_checked(w, "(not ")?;
            emit_pred(w, ir, inner, logic, depth + 1, max_depth)?;
            write_checked(w, ")")
        }
        Pred::And(a, b) => {
            write_checked(w, "(and ")?;
            emit_pred(w, ir, a, logic, depth + 1, max_depth)?;
            write_checked(w, " ")?;
            emit_pred(w, ir, b, logic, depth + 1, max_depth)?;
            write_checked(w, ")")
        }
        Pred::Or(a, b) => {
            write_checked(w, "(or ")?;
            emit_pred(w, ir, a, logic, depth + 1, max_depth)?;
            write_checked(w, " ")?;
            emit_pred(w, ir, b, logic, depth + 1, max_depth)?;
            write_checked(w, ")")
        }
        Pred::Implies(a, b) => {
            write_checked(w, "(=> ")?;
            emit_pred(w, ir, a, logic, depth + 1, max_depth)?;
            write_checked(w, " ")?;
            emit_pred(w, ir, b, logic, depth + 1, max_depth)?;
            write_checked(w, ")")
        }
        Pred::Cmp { op, lhs, rhs } => {
            if op == CmpOp::Ne {
                write_checked(w, "(not (= ")?;
                emit_expr(w, ir, lhs, logic, depth + 1, max_depth)?;
                write_checked(w, " ")?;
                emit_expr(w, ir, rhs, logic, depth + 1, max_depth)?;
                write_checked(w, "))")
            } else {
                let op_str = match (logic, op) {
                    (SmtLogic::QfLia, CmpOp::Lt) => "<",
                    (SmtLogic::QfLia, CmpOp::Le) => "<=",
                    (SmtLogic::QfLia, CmpOp::Eq) => "=",
                    (SmtLogic::QfLia, CmpOp::Gt) => ">",
                    (SmtLogic::QfLia, CmpOp::Ge) => ">=",
                    (SmtLogic::QfBv64, CmpOp::Lt) => "bvslt",
                    (SmtLogic::QfBv64, CmpOp::Le) => "bvsle",
                    (SmtLogic::QfBv64, CmpOp::Eq) => "=",
                    (SmtLogic::QfBv64, CmpOp::Gt) => "bvsgt",
                    (SmtLogic::QfBv64, CmpOp::Ge) => "bvsge",
                    (_, CmpOp::Ne) => unreachable!(),
                };
                write_checked(w, "(")?;
                write_checked(w, op_str)?;
                write_checked(w, " ")?;
                emit_expr(w, ir, lhs, logic, depth + 1, max_depth)?;
                write_checked(w, " ")?;
                emit_expr(w, ir, rhs, logic, depth + 1, max_depth)?;
                write_checked(w, ")")
            }
        }
    }
}

fn emit_expr<W: Write>(
    w: &mut BoundedWriter<'_, W>,
    ir: &VerifyIr<'_>,
    expr: ExprId,
    logic: SmtLogic,
    depth: u32,
    max_depth: u32,
) -> Result<(), SmtEmitError> {
    if depth > max_depth {
        return Err(SmtEmitError::DepthExceeded { depth, limit: max_depth });
    }
    match ir.expr(expr).map_err(SmtEmitError::IrError)? {
        Expr::Const(c) => match logic {
            SmtLogic::QfLia => write_lia_int(w, c),
            SmtLogic::QfBv64 => write_bv64_int(w, c),
        },
        Expr::Var(v) => write_var_symbol(w, ir, v),
        Expr::Len(v) => write_len_symbol(w, ir, v),
        Expr::Add(a, b) => {
            let op = match logic {
                SmtLogic::QfLia => "(+ ",
                SmtLogic::QfBv64 => "(bvadd ",
            };
            write_checked(w, op)?;
            emit_expr(w, ir, a, logic, depth + 1, max_depth)?;
            write_checked(w, " ")?;
            emit_expr(w, ir, b, logic, depth + 1, max_depth)?;
            write_checked(w, ")")
        }
        Expr::Sub(a, b) => {
            let op = match logic {
                SmtLogic::QfLia => "(- ",
                SmtLogic::QfBv64 => "(bvsub ",
            };
            write_checked(w, op)?;
            emit_expr(w, ir, a, logic, depth + 1, max_depth)?;
            write_checked(w, " ")?;
            emit_expr(w, ir, b, logic, depth + 1, max_depth)?;
            write_checked(w, ")")
        }
        Expr::Neg(a) => {
            let op = match logic {
                SmtLogic::QfLia => "(- ",
                SmtLogic::QfBv64 => "(bvneg ",
            };
            write_checked(w, op)?;
            emit_expr(w, ir, a, logic, depth + 1, max_depth)?;
            write_checked(w, ")")
        }
        Expr::Mul(a, b) => {
            let op = match logic {
                SmtLogic::QfLia => "(* ",
                SmtLogic::QfBv64 => "(bvmul ",
            };
            write_checked(w, op)?;
            emit_expr(w, ir, a, logic, depth + 1, max_depth)?;
            write_checked(w, " ")?;
            emit_expr(w, ir, b, logic, depth + 1, max_depth)?;
            write_checked(w, ")")
        }
        Expr::App { func, arg } => {
            write_checked(w, "(")?;
            write_func_symbol(w, ir, func)?;
            write_checked(w, " ")?;
            emit_expr(w, ir, arg, logic, depth + 1, max_depth)?;
            write_checked(w, ")")
        }
        Expr::App2 { func, lhs, rhs } => {
            write_checked(w, "(")?;
            write_func_symbol(w, ir, func)?;
            write_checked(w, " ")?;
            emit_expr(w, ir, lhs, logic, depth + 1, max_depth)?;
            write_checked(w, " ")?;
            emit_expr(w, ir, rhs, logic, depth + 1, max_depth)?;
            write_checked(w, ")")
        }
    }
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
        if b == b'\n' || b == b'\r' {
            write_checked(w, " ")?;
        } else {
            let ch = [b];
            if let Ok(part) = core::str::from_utf8(&ch) {
                write_checked(w, part)?;
            }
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
    let bits = (c as i64) as u64;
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
    let bytes = s.as_bytes();
    if bytes.is_empty() {
        return false;
    }
    let first = bytes[0];
    if !(first.is_ascii_alphabetic() || first == b'_') {
        return false;
    }
    let mut i = 1;
    while i < bytes.len() {
        let b = bytes[i];
        if !(b.is_ascii_alphanumeric() || b == b'_') {
            return false;
        }
        i += 1;
    }
    true
}

struct SymbolCollector<'alloc> {
    vars: OwnVec<VarId, Alloc<'alloc>>,
    lens: OwnVec<VarId, Alloc<'alloc>>,
    funcs: OwnVec<FuncSymId, Alloc<'alloc>>,
    has_nonlinear_mul: bool,
    max_depth: u32,
}

impl<'alloc> SymbolCollector<'alloc> {
    fn collect_pred(
        &mut self,
        ir: &VerifyIr<'_>,
        pred: PredId,
        depth: u32,
    ) -> Result<(), SmtEmitError> {
        if depth > self.max_depth {
            return Err(SmtEmitError::DepthExceeded { depth, limit: self.max_depth });
        }
        match ir.pred(pred).map_err(SmtEmitError::IrError)? {
            Pred::True | Pred::False => Ok(()),
            Pred::Cmp { lhs, rhs, .. } => {
                self.collect_expr(ir, lhs, depth + 1)?;
                self.collect_expr(ir, rhs, depth + 1)
            }
            Pred::Not(p) => self.collect_pred(ir, p, depth + 1),
            Pred::And(a, b) | Pred::Or(a, b) | Pred::Implies(a, b) => {
                self.collect_pred(ir, a, depth + 1)?;
                self.collect_pred(ir, b, depth + 1)
            }
        }
    }

    fn collect_expr(
        &mut self,
        ir: &VerifyIr<'_>,
        expr: ExprId,
        depth: u32,
    ) -> Result<(), SmtEmitError> {
        if depth > self.max_depth {
            return Err(SmtEmitError::DepthExceeded { depth, limit: self.max_depth });
        }
        match ir.expr(expr).map_err(SmtEmitError::IrError)? {
            Expr::Const(_) => Ok(()),
            Expr::Var(v) => push_unique(&mut self.vars, v),
            Expr::Len(v) => {
                push_unique(&mut self.vars, v)?;
                push_unique(&mut self.lens, v)
            }
            Expr::Add(a, b) | Expr::Sub(a, b) => {
                self.collect_expr(ir, a, depth + 1)?;
                self.collect_expr(ir, b, depth + 1)
            }
            Expr::Neg(a) => self.collect_expr(ir, a, depth + 1),
            Expr::Mul(a, b) => {
                let a_const = matches!(ir.expr(a).map_err(SmtEmitError::IrError)?, Expr::Const(_));
                let b_const = matches!(ir.expr(b).map_err(SmtEmitError::IrError)?, Expr::Const(_));
                if !a_const && !b_const {
                    self.has_nonlinear_mul = true;
                }
                self.collect_expr(ir, a, depth + 1)?;
                self.collect_expr(ir, b, depth + 1)
            }
            Expr::App { func, arg } => {
                push_unique(&mut self.funcs, func)?;
                self.collect_expr(ir, arg, depth + 1)
            }
            Expr::App2 { func, lhs, rhs } => {
                push_unique(&mut self.funcs, func)?;
                self.collect_expr(ir, lhs, depth + 1)?;
                self.collect_expr(ir, rhs, depth + 1)
            }
        }
    }
}

fn push_unique<T: Copy + PartialEq>(
    vec: &mut OwnVec<T, Alloc<'_>>,
    val: T,
) -> Result<(), SmtEmitError> {
    if !vec.as_slice().contains(&val) {
        vec.try_push(val).map_err(|_| SmtEmitError::AllocFailure)?;
    }
    Ok(())
}
