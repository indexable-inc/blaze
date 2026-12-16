//! Bounded, owned diagnostics for undecided obligations. No hint is proof evidence.

#![blaze::sans_io]

use blaze_own::{Alloc, BrandedAlloc, FixedString, TextHead, Vec as OwnVec};

use crate::ir::{
    Expr, ExprId, FnContract, FuncSymId, Pred, PredId, ProveBudget, Stmt, StmtId, VarId,
    VerifyError, VerifyIr,
};
use crate::solver::UnknownReason;
use crate::vc::{VcKind, VcObligation, is_const_expr};

/// A suggested next proof step, retained even after releasing the verification arena.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ProofHint {
    MissingLoopInvariant {
        modified_vars: TextHead<128>,
        suggested_clause: TextHead<224>,
    },
    MissingCalleeContract {
        callee: TextHead<128>,
        suggested_ensures: TextHead<224>,
    },
    OpaqueOperation {
        op_desc: TextHead<128>,
        suggested_assert: TextHead<224>,
    },
    FuelExhausted {
        used_steps: u64,
        limit_steps: u64,
        used_conflicts: u64,
        limit_conflicts: u64,
        hotspot_var: TextHead<64>,
        suggestion: TextHead<224>,
    },
}

impl ProofHint {
    pub fn missing_loop_invariant(modified_vars: &str, suggested_clause: &str) -> Self {
        Self::MissingLoopInvariant {
            modified_vars: TextHead::of(modified_vars),
            suggested_clause: TextHead::of(suggested_clause),
        }
    }

    pub fn missing_callee_contract(callee: &str, suggested_ensures: &str) -> Self {
        Self::MissingCalleeContract {
            callee: TextHead::of(callee),
            suggested_ensures: TextHead::of(suggested_ensures),
        }
    }

    pub fn opaque_operation(op_desc: &str, suggested_assert: &str) -> Self {
        Self::OpaqueOperation {
            op_desc: TextHead::of(op_desc),
            suggested_assert: TextHead::of(suggested_assert),
        }
    }

    pub fn fuel_exhausted(
        used_steps: u64,
        limit_steps: u64,
        used_conflicts: u64,
        limit_conflicts: u64,
        hotspot_var: &str,
    ) -> Self {
        let hotspot_var = TextHead::<64>::of(hotspot_var);
        Self::FuelExhausted {
            used_steps,
            limit_steps,
            used_conflicts,
            limit_conflicts,
            hotspot_var,
            suggestion: head(&[
                "Split the proof with an intermediate assert(...) or a helper lemma about ",
                hotspot_var.kept(), cut_suffix(&hotspot_var), ". Increase --fuel only if needed.",
            ]),
        }
    }

    pub const fn kind_tag(&self) -> &'static str {
        match self {
            Self::MissingLoopInvariant { .. } => "missing_loop_invariant",
            Self::MissingCalleeContract { .. } => "missing_callee_contract",
            Self::OpaqueOperation { .. } => "opaque_operation",
            Self::FuelExhausted { .. } => "fuel_exhausted",
        }
    }

    pub fn suggestion_text(&self) -> &str {
        match self {
            Self::MissingLoopInvariant { suggested_clause, .. } => suggested_clause.kept(),
            Self::MissingCalleeContract { suggested_ensures, .. } => suggested_ensures.kept(),
            Self::OpaqueOperation { suggested_assert, .. } => suggested_assert.kept(),
            Self::FuelExhausted { suggestion, .. } => suggestion.kept(),
        }
    }

    /// Write one complete hint box, leaving the trailing newline to the caller.
    pub fn write_human_to(&self, mut push: impl FnMut(&str)) {
        push("  ╭─ proof hint [");
        push(self.kind_tag());
        push("]\n  │ ");
        match self {
            Self::MissingLoopInvariant { modified_vars, .. } => {
                push("modified variables: ");
                push(modified_vars.kept());
                push(cut_suffix(modified_vars));
            }
            Self::MissingCalleeContract { callee, .. } => {
                push("callee: ");
                push(callee.kept());
                push(cut_suffix(callee));
            }
            Self::OpaqueOperation { op_desc, .. } => {
                push("operation: ");
                push(op_desc.kept());
                push(cut_suffix(op_desc));
            }
            Self::FuelExhausted {
                used_steps, limit_steps, used_conflicts, limit_conflicts, hotspot_var, ..
            } => {
                push("steps: ");
                push_u64_dec(*used_steps, &mut push);
                push("/");
                push_u64_dec(*limit_steps, &mut push);
                push("  conflicts: ");
                push_u64_dec(*used_conflicts, &mut push);
                push("/");
                push_u64_dec(*limit_conflicts, &mut push);
                push("  hotspot: ");
                push(hotspot_var.kept());
                push(cut_suffix(hotspot_var));
            }
        }
        push("\n  │ fix: ");
        push(self.suggestion_text());
        push("\n  ╰─");
    }
}

fn push_u64_dec(mut value: u64, push: &mut impl FnMut(&str)) {
    let mut place = 1;
    while place <= value / 10 {
        place *= 10;
    }
    while place != 0 {
        let mut digit = b'0';
        while value >= place {
            digit += 1;
            value -= place;
        }
        push(char::from(digit).encode_utf8(&mut [0; 4]));
        place /= 10;
    }
}

fn cut_suffix<const N: usize>(text: &TextHead<N>) -> &'static str {
    if text.is_cut() { "..." } else { "" }
}

// Keep one extra UTF-8 character beyond the largest head so TextHead::of
// records truncation even when a single name exceeds the whole buffer.
fn push_str(buf: &mut FixedString<228>, text: &str) {
    if text.len() <= buf.capacity() - buf.len() && buf.try_push_str(text).is_ok() {
        return;
    }
    for ch in text.chars() {
        if buf.len() > 224 || buf.try_push(ch).is_err() {
            break;
        }
    }
}

fn head<const N: usize>(parts: &[&str]) -> TextHead<N> {
    let mut buf = FixedString::new();
    for part in parts {
        push_str(&mut buf, part);
    }
    TextHead::of(buf.as_str())
}

fn index(id: u32) -> Result<usize, VerifyError> {
    usize::try_from(id).map_err(|_| VerifyError::AllocFailure)
}

fn add_paths(counts: &mut [u128], id: u32, paths: u128) -> Result<(), VerifyError> {
    let slot = counts.get_mut(index(id)?).ok_or(VerifyError::AllocFailure)?;
    *slot = slot.saturating_add(paths);
    Ok(())
}

fn counts<'a>(n: u32, alloc: Alloc<'a>) -> Result<OwnVec<u128, Alloc<'a>>, VerifyError> {
    let mut values = OwnVec::new_in(alloc);
    let len = index(n)?;
    values.try_reserve(len).map_err(|_| VerifyError::AllocFailure)?;
    values.resize(len, 0);
    Ok(values)
}

// A VC can exhaust fuel before even classifying the goal. IR constructors intern
// children before parents, so a reverse pass counts paths to each variable without
// expanding a shared subtree once per path. Only reachable nodes contribute.
fn variable_paths<'a>(
    ir: &VerifyIr<'_>,
    pred: PredId,
    alloc: Alloc<'a>,
) -> Result<OwnVec<u128, Alloc<'a>>, VerifyError> {
    ir.pred(pred)?;
    let mut preds = counts(pred.0 + 1, alloc)?;
    let mut exprs = counts(ir.expr_count(), alloc)?;
    let mut vars = counts(ir.var_count(), alloc)?;
    add_paths(preds.as_mut_slice(), pred.0, 1)?;
    for i in (0..=pred.0).rev() {
        let paths = *preds.as_slice().get(index(i)?).ok_or(VerifyError::AllocFailure)?;
        if paths != 0 {
            match ir.pred(PredId(i))? {
                Pred::True | Pred::False => {}
                Pred::Not(p) => add_paths(preds.as_mut_slice(), p.0, paths)?,
                Pred::And(a, b) | Pred::Or(a, b) | Pred::Implies(a, b) => {
                    for p in [a, b] {
                        add_paths(preds.as_mut_slice(), p.0, paths)?;
                    }
                }
                Pred::Cmp { lhs, rhs, .. } => {
                    for e in [lhs, rhs] {
                        add_paths(exprs.as_mut_slice(), e.0, paths)?;
                    }
                }
            }
        }
    }
    for i in (0..ir.expr_count()).rev() {
        let paths = *exprs.as_slice().get(index(i)?).ok_or(VerifyError::AllocFailure)?;
        if paths != 0 {
            match ir.expr(ExprId(i))? {
                Expr::Const(_) => {}
                Expr::Var(v) | Expr::Len(v) => {
                    add_paths(vars.as_mut_slice(), v.0, paths)?;
                }
                Expr::Neg(e) | Expr::App { arg: e, .. } => {
                    add_paths(exprs.as_mut_slice(), e.0, paths)?;
                }
                Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b)
                | Expr::App2 { lhs: a, rhs: b, .. } => {
                    for e in [a, b] {
                        add_paths(exprs.as_mut_slice(), e.0, paths)?;
                    }
                }
            }
        }
    }
    Ok(vars)
}

fn hotspot(
    ir: &VerifyIr<'_>,
    pred: PredId,
    alloc: Alloc<'_>,
) -> Result<Option<VarId>, VerifyError> {
    let vars = variable_paths(ir, pred, alloc)?;
    let mut best = 0;
    let mut result = None;
    for i in 0..ir.var_count() {
        let v = VarId(i);
        let count = *vars.as_slice().get(index(i)?).ok_or(VerifyError::AllocFailure)?;
        if count > best && !ir.var_info(v)?.synthetic && !ir.var_name(v).is_empty() {
            best = count;
            result = Some(v);
        }
    }
    Ok(result)
}

#[derive(Default)]
struct Evidence {
    callee: Option<FuncSymId>,
    product: Option<(ExprId, ExprId)>,
}

// Search the classified predicate in preorder. A callee takes precedence over
// an opaque product even when we encounter the product first.
fn scan(
    ir: &VerifyIr<'_>,
    pred: PredId,
    alloc: Alloc<'_>,
) -> Result<Evidence, VerifyError> {
    enum Node {
        Predicate(PredId),
        Expression(ExprId),
    }

    let mut facts = Evidence::default();
    let mut pending = OwnVec::new_in(alloc);
    pending.try_push(Node::Predicate(pred)).map_err(|_| VerifyError::AllocFailure)?;
    while let Some(node) = pending.pop() {
        pending.try_reserve(2).map_err(|_| VerifyError::AllocFailure)?;
        match node {
            Node::Predicate(id) => match ir.pred(id)? {
                Pred::True | Pred::False => {}
                Pred::Not(inner) => pending.push(Node::Predicate(inner)),
                Pred::And(a, b) | Pred::Or(a, b) | Pred::Implies(a, b) => {
                    pending.push(Node::Predicate(b));
                    pending.push(Node::Predicate(a));
                }
                Pred::Cmp { lhs, rhs, .. } => {
                    pending.push(Node::Expression(rhs));
                    pending.push(Node::Expression(lhs));
                }
            },
            Node::Expression(id) => match ir.expr(id)? {
                Expr::Const(_) | Expr::Var(_) | Expr::Len(_) => {}
                Expr::Neg(a) => pending.push(Node::Expression(a)),
                expr @ (Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b)) => {
                    if facts.product.is_none() && matches!(expr, Expr::Mul(..)) {
                        let depth = ir.limits().max_depth;
                        if !is_const_expr(ir, a, 0, depth)? && !is_const_expr(ir, b, 0, depth)? {
                            facts.product = Some((a, b));
                        }
                    }
                    pending.push(Node::Expression(b));
                    pending.push(Node::Expression(a));
                }
                Expr::App { func, .. } | Expr::App2 { func, .. } => {
                    facts.callee = Some(func);
                    break;
                }
            },
        }
    }
    Ok(facts)
}

fn operand(ir: &VerifyIr<'_>, id: ExprId) -> Result<TextHead<40>, VerifyError> {
    Ok(match ir.expr(id)? {
        // scan selects products only when neither operand is constant.
        Expr::Const(_) => TextHead::of("(constant)"),
        Expr::Var(v) => TextHead::of(ir.var_name(v)),
        Expr::Len(v) => head(&["len(", ir.var_name(v), ")"]),
        Expr::Add(..) => TextHead::of("(sum)"),
        Expr::Sub(..) => TextHead::of("(difference)"),
        Expr::Neg(..) => TextHead::of("(-term)"),
        Expr::Mul(..) => TextHead::of("(product)"),
        Expr::App { func, .. } | Expr::App2 { func, .. } => TextHead::of(ir.func_name(func)),
    })
}

fn verify_error_desc(error: VerifyError) -> &'static str {
    match error {
        VerifyError::AllocFailure => "allocation failed",
        VerifyError::TooManyVars { .. } => "variable limit exceeded",
        VerifyError::TooManyNodes { .. } => "node limit exceeded",
        VerifyError::DepthExceeded { .. } => "depth limit exceeded",
        VerifyError::TooManyVcs { .. } => "verification condition limit exceeded",
        VerifyError::StepBudgetExhausted { .. } => "step budget exhausted",
        VerifyError::InvalidVar { .. } => "invalid variable",
        VerifyError::InvalidFunc { .. } => "invalid function",
        VerifyError::InvalidExpr { .. } => "invalid expression",
        VerifyError::InvalidPred { .. } => "invalid predicate",
        VerifyError::InvalidStmt { .. } => "invalid statement",
        VerifyError::FuncArityMismatch { .. } => "function arity mismatch",
        VerifyError::NameTooLong { .. } => "name too long",
    }
}

fn ir_hint(error: VerifyError) -> ProofHint {
    ProofHint::OpaqueOperation {
        op_desc: head(&["verification IR: ", verify_error_desc(error)]),
        suggested_assert: TextHead::of(
            "Isolate the failing expression in a smaller helper lemma and check its inputs with assert(...).",
        ),
    }
}

pub(crate) fn synthesize_proof_hint<'id>(
    ir: &VerifyIr<'id>,
    pred: PredId,
    reason: UnknownReason,
    budget: ProveBudget,
    used_steps: u64,
    used_conflicts: u64,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> ProofHint {
    match reason {
        UnknownReason::StepBudgetExhausted { .. }
        | UnknownReason::BranchBudgetExhausted { .. }
        | UnknownReason::IrError(VerifyError::StepBudgetExhausted { .. }) => {
            let hotspot = match hotspot(ir, pred, *alloc.alloc()) {
                Ok(var) => var.map_or("goal", |v| ir.var_name(v)),
                Err(error) => {
                    let mut hint = ProofHint::fuel_exhausted(
                        used_steps, budget.step_fuel, used_conflicts, budget.conflict_fuel, "goal",
                    );
                    if let ProofHint::FuelExhausted { suggestion, .. } = &mut hint {
                        *suggestion = head(&[
                            "Split the goal with assert(...) before increasing --fuel. Hotspot scan failed: ",
                            verify_error_desc(error),
                        ]);
                    }
                    return hint;
                }
            };
            ProofHint::fuel_exhausted(
                used_steps, budget.step_fuel, used_conflicts, budget.conflict_fuel, hotspot,
            )
        }
        UnknownReason::NonLinear | UnknownReason::NonDifferenceIncomplete => {
            let facts = match scan(ir, pred, *alloc.alloc()) {
                Ok(facts) => facts,
                Err(error) => return ir_hint(error),
            };
            if let Some(func) = facts.callee {
                let callee = TextHead::<128>::of(ir.func_name(func));
                return ProofHint::MissingCalleeContract {
                    callee,
                    suggested_ensures: head(&[
                        "Add ensures(r == ...) to ", callee.kept(), cut_suffix(&callee),
                        " to relate its result to its arguments.",
                    ]),
                };
            }
            if let Some((lhs, rhs)) = facts.product {
                let (a, b) = match (operand(ir, lhs), operand(ir, rhs)) {
                    (Ok(a), Ok(b)) => (a, b),
                    (Err(error), _) | (_, Err(error)) => return ir_hint(error),
                };
                let product = head::<89>(&[
                    a.kept(), cut_suffix(&a), " * ", b.kept(), cut_suffix(&b),
                ]);
                return ProofHint::OpaqueOperation {
                    op_desc: head(&["non-linear multiplication `", product.kept(), "`"]),
                    suggested_assert: head(&[
                        "Prove a bound on ", product.kept(),
                        " in a helper lemma, then assert(...) that bound before the goal.",
                    ]),
                };
            }
            ProofHint::opaque_operation(
                "multi-variable linear relation",
                "Prove an intermediate difference bound such as assert(x - y <= k) before combining the terms.",
            )
        }
        UnknownReason::WeightOverflow => ProofHint::opaque_operation(
            "integer overflow in difference-constraint weights",
            "Use a helper lemma to bound each offset with assert(...) before summing offsets.",
        ),
        UnknownReason::DepthExceeded { .. }
        | UnknownReason::IrError(VerifyError::DepthExceeded { .. }) => ProofHint::opaque_operation(
            "expression nesting exceeds the verifier depth limit",
            "Extract the innermost expression into a helper lemma and assert(...) its result.",
        ),
        UnknownReason::AllocFailure => ir_hint(VerifyError::AllocFailure),
        UnknownReason::IrError(error) => ir_hint(error),
    }
}

// VC generation has already visited the contract and checked its depth. Search only
// reachable statements: unrelated loops can share the same VerifyIr.
fn walk_statements(
    ir: &VerifyIr<'_>,
    root: StmtId,
    alloc: Alloc<'_>,
    mut visit: impl FnMut(Stmt) -> Result<bool, VerifyError>,
) -> Result<bool, VerifyError> {
    let mut pending: OwnVec<StmtId, Alloc<'_>> = OwnVec::new_in(alloc);
    pending.try_push(root).map_err(|_| VerifyError::AllocFailure)?;
    while let Some(id) = pending.pop() {
        let stmt = ir.stmt(id)?;
        if visit(stmt)? {
            return Ok(true);
        }
        match stmt {
            Stmt::Seq { start, len } => {
                for &child in ir.seq_items(start, len).iter().rev() {
                    pending.try_push(child).map_err(|_| VerifyError::AllocFailure)?;
                }
            }
            Stmt::If { then_branch, else_branch, .. } => {
                pending.try_push(else_branch).map_err(|_| VerifyError::AllocFailure)?;
                pending.try_push(then_branch).map_err(|_| VerifyError::AllocFailure)?;
            }
            Stmt::While { body, .. } => {
                pending.try_push(body).map_err(|_| VerifyError::AllocFailure)?;
            }
            Stmt::Nop
            | Stmt::Assign { .. }
            | Stmt::IndexCheck { .. }
            | Stmt::DisjointCheck { .. }
            | Stmt::NonOverflowCheck { .. }
            | Stmt::Assert { .. }
            | Stmt::Assume { .. } => {}
        }
    }
    Ok(false)
}

fn find_loop_hint(
    ir: &VerifyIr<'_>,
    contract: &FnContract,
    ob: VcObligation,
    alloc: Alloc<'_>,
) -> Result<Option<ProofHint>, VerifyError> {
    let mut target = None;
    match ob.kind {
        VcKind::LoopBaseCase { loop_stmt } | VcKind::LoopInductiveStep { loop_stmt } => {
            if let Stmt::While { body, .. } = ir.stmt(loop_stmt)? {
                target = Some(body);
            }
        }
        VcKind::Postcondition
        | VcKind::IndexBounds { .. }
        | VcKind::DisjointIndex { .. }
        | VcKind::Overflow { .. }
        | VcKind::Assertion { .. }
        | VcKind::ProphecyResolution { .. } => {
            let mut refs = variable_paths(ir, ob.pred, alloc)?;
            // VC generation substitutes fresh iteration and exit IDs. Propagate
            // references to their earlier source IDs without comparing names.
            for i in (0..ir.var_count()).rev() {
                let paths = *refs.as_slice().get(index(i)?).ok_or(VerifyError::AllocFailure)?;
                if paths != 0 {
                    let info = ir.var_info(VarId(i))?;
                    if info.synthetic {
                        add_paths(refs.as_mut_slice(), info.source_var.0, paths)?;
                    }
                }
            }
            walk_statements(ir, contract.body, alloc, |stmt| {
                if let Stmt::While { body, invariant, .. } = stmt {
                    if matches!(ir.pred(invariant)?, Pred::True)
                        && walk_statements(ir, body, alloc, |child| {
                            if let Stmt::Assign { var, .. } = child {
                                let count = refs.as_slice().get(index(var.0)?)
                                    .ok_or(VerifyError::AllocFailure)?;
                                return Ok(*count != 0);
                            }
                            Ok(false)
                        })?
                    {
                        target = Some(body);
                    }
                }
                Ok(target.is_some())
            })?;
        }
    }
    let Some(body) = target else { return Ok(None) };
    let mut modified = OwnVec::new_in(alloc);
    let n = index(ir.var_count())?;
    modified.try_reserve(n).map_err(|_| VerifyError::AllocFailure)?;
    modified.resize(n, false);
    walk_statements(ir, body, alloc, |stmt| {
        if let Stmt::Assign { var, .. } = stmt {
            *modified.get_mut(index(var.0)?).ok_or(VerifyError::AllocFailure)? = true;
        }
        Ok(false)
    })?;
    let mut names = FixedString::new();
    let mut clause = FixedString::new();
    push_str(&mut clause, "invariant(");
    let mut first = true;
    for (i, &changed) in modified.as_slice().iter().enumerate() {
        if changed {
            let var = VarId(u32::try_from(i).map_err(|_| VerifyError::AllocFailure)?);
            if !first {
                push_str(&mut names, ", ");
                push_str(&mut clause, " && ");
            }
            let name = ir.var_name(var);
            push_str(&mut names, name);
            push_str(&mut clause, name);
            push_str(&mut clause, " >= 0");
            first = false;
        }
    }
    if first {
        push_str(&mut names, "(none)");
        push_str(&mut clause, "...");
    }
    push_str(&mut clause, ")");
    Ok(Some(ProofHint::missing_loop_invariant(names.as_str(), clause.as_str())))
}

pub(crate) fn loop_hint<'id>(
    ir: &VerifyIr<'id>,
    contract: &FnContract,
    ob: VcObligation,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Option<ProofHint> {
    match find_loop_hint(ir, contract, ob, *alloc.alloc()) {
        Ok(hint) => hint,
        Err(error) => Some(ir_hint(error)),
    }
}
