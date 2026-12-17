//! Bounded, owned diagnostics for undecided obligations. No hint is proof evidence.

#![blaze::sans_io]

use blaze_own::{Alloc, BrandedAlloc, FixedString, TextHead, LinearGuard, cap::Vec};

use crate::ir::{
    Expr, ExprId, FnContract, FuncSymId, Pred, PredId, ProveBudget, Stmt, StmtId, VarId,
    VerifyError, VerifyIr,
};
use crate::rewrite::{Node, children};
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

fn counts<'a>(
    n: u32,
    alloc: Alloc<'a>,
) -> Result<LinearGuard<Vec<u128>, impl FnOnce(Vec<u128>) + 'a>, VerifyError> {
    let mut values = crate::scratch_vec(alloc);
    let len = index(n)?;
    with alloc = alloc { values.try_resize(len, 0) }.map_err(|_| VerifyError::AllocFailure)?;
    Ok(values)
}

impl Node {
    fn slot<'a>(
        self,
        preds: &'a mut [u128],
        exprs: &'a mut [u128],
    ) -> Result<&'a mut u128, VerifyError> {
        match self {
            Self::Pred(p) => {
                let count = u32::try_from(preds.len()).map_err(|_| VerifyError::AllocFailure)?;
                preds.get_mut(index(p.0)?).ok_or(VerifyError::InvalidPred { pred: p, count })
            }
            Self::Expr(e) => {
                let count = u32::try_from(exprs.len()).map_err(|_| VerifyError::AllocFailure)?;
                exprs.get_mut(index(e.0)?).ok_or(VerifyError::InvalidExpr { expr: e, count })
            }
        }
    }
}

// Ite and Bool cross between the two arenas. Reverse postorder gives a single
// parent-before-child order even when a subtree has multiple incoming edges.
fn variable_paths<'a>(
    ir: &VerifyIr<'_>,
    pred: PredId,
    alloc: Alloc<'a>,
) -> Result<LinearGuard<Vec<u128>, impl FnOnce(Vec<u128>) + 'a>, VerifyError> {
    let mut preds = counts(ir.pred_count(), alloc)?;
    let mut exprs = counts(ir.expr_count(), alloc)?;
    let mut vars = counts(ir.var_count(), alloc)?;
    let mut pending = crate::scratch_vec(alloc);
    let mut order = crate::scratch_vec(alloc);
    let root = Node::Pred(pred);
    with alloc = alloc { pending.try_push((root, false)) }.map_err(|_| VerifyError::AllocFailure)?;
    while let Some((node, exiting)) = pending.pop() {
        let seen = node.slot(preds.as_mut_slice(), exprs.as_mut_slice())?;
        if exiting {
            with alloc = alloc { order.try_push(node) }.map_err(|_| VerifyError::AllocFailure)?;
        } else if *seen == 0 {
            *seen = 1;
            with alloc = alloc { pending.try_push((node, true)) }.map_err(|_| VerifyError::AllocFailure)?;
            children(ir, node, |child| {
                with alloc = alloc { pending.try_push((child, false)) }.map_err(|_| VerifyError::AllocFailure)
            })?;
        }
    }
    preds.as_mut_slice().fill(0);
    exprs.as_mut_slice().fill(0);
    *root.slot(preds.as_mut_slice(), exprs.as_mut_slice())? = 1;
    while let Some(node) = order.pop() {
        let paths = *node.slot(preds.as_mut_slice(), exprs.as_mut_slice())?;
        if let Node::Expr(e) = node {
            if let Expr::Var(v) | Expr::Len(v) = ir.expr(e)? {
                add_paths(vars.as_mut_slice(), v.0, paths)?;
            }
        }
        children(ir, node, |child| {
            let count = child.slot(preds.as_mut_slice(), exprs.as_mut_slice())?;
            *count = count.saturating_add(paths);
            Ok(())
        })?;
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
    let mut facts = Evidence::default();
    let mut preds = counts(ir.pred_count(), alloc)?;
    let mut exprs = counts(ir.expr_count(), alloc)?;
    let mut pending = crate::scratch_vec(alloc);
    with alloc = alloc { pending.try_push(Node::Pred(pred)) }.map_err(|_| VerifyError::AllocFailure)?;
    while let Some(node) = pending.pop() {
        if let Node::Expr(id) = node {
            let expr = ir.expr(id)?;
            if let Expr::App { func, .. } = expr {
                facts.callee = Some(func);
                break;
            }
            if let Expr::Mul(a, b) = expr {
                let depth = ir.limits().max_depth;
                if facts.product.is_none()
                    && !is_const_expr(ir, a, 0, depth)?
                    && !is_const_expr(ir, b, 0, depth)?
                {
                    facts.product = Some((a, b));
                }
            }
        }
        let seen = node.slot(preds.as_mut_slice(), exprs.as_mut_slice())?;
        if *seen == 0 {
            *seen = 1;
            children(ir, node, |child| {
                with alloc = alloc { pending.try_push(child) }.map_err(|_| VerifyError::AllocFailure)
            })?;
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
        Expr::Ite { .. } => TextHead::of("(conditional)"),
        Expr::Bool(_) => TextHead::of("(boolean)"),
        Expr::App { func, .. } => TextHead::of(ir.func_name(func)),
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
        VerifyError::MissingDecreases { .. } => "recursive function lacks a decreases clause",
        VerifyError::MutualRecursionUnsupported { .. } => "mutual recursion is unsupported",
        VerifyError::InvalidSpecDef { .. } => "invalid specification definition",
        VerifyError::SubstitutionArity { .. } => "substitution arity mismatch",
        VerifyError::NonVariableLength { .. } => "length requires a variable",
        VerifyError::TooManyArguments { .. } => "argument limit exceeded",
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
        UnknownReason::SpecFuelExhausted { fuel_tried, residual_spec } => {
            let name = TextHead::<64>::of(ir.func_name(residual_spec));
            let mut fuel = FixedString::new();
            push_u64_dec(u64::from(fuel_tried), &mut |s| push_str(&mut fuel, s));
            ProofHint::FuelExhausted {
                used_steps,
                limit_steps: budget.step_fuel,
                used_conflicts,
                limit_conflicts: budget.conflict_fuel,
                hotspot_var: name,
                suggestion: head(&[
                    "Unfolding ", name.kept(), cut_suffix(&name), " exhausted fuel ",
                    fuel.as_str(), ". Prove an inductive proof fn lemma or add an intermediate assert(...).",
                ]),
            }
        }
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
                    (Err(error), Ok(_) | Err(_)) | (Ok(_), Err(error)) => return ir_hint(error),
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
    let mut pending = crate::scratch_vec(alloc);
    with alloc = alloc { pending.try_push(root) }.map_err(|_| VerifyError::AllocFailure)?;
    while let Some(id) = pending.pop() {
        let stmt = ir.stmt(id)?;
        if visit(stmt)? {
            return Ok(true);
        }
        match stmt {
            Stmt::Seq { start, len } => {
                for &child in ir.seq_items(start, len).iter().rev() {
                    with alloc = alloc { pending.try_push(child) }.map_err(|_| VerifyError::AllocFailure)?;
                }
            }
            Stmt::If { then_branch, else_branch, .. } => {
                with alloc = alloc { pending.try_push(else_branch) }.map_err(|_| VerifyError::AllocFailure)?;
                with alloc = alloc { pending.try_push(then_branch) }.map_err(|_| VerifyError::AllocFailure)?;
            }
            Stmt::While { body, .. } => {
                with alloc = alloc { pending.try_push(body) }.map_err(|_| VerifyError::AllocFailure)?;
            }
            Stmt::Nop
            | Stmt::Call { .. }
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
        | VcKind::CallRequires { .. }
        | VcKind::RecursiveDecrease { .. }
        | VcKind::MeasureDomain { .. }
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
    let mut modified = crate::scratch_vec(alloc);
    let n = index(ir.var_count())?;
    with alloc = alloc { modified.try_resize(n, false) }.map_err(|_| VerifyError::AllocFailure)?;
    walk_statements(ir, body, alloc, |stmt| {
        if let Stmt::Assign { var, .. } = stmt {
            *modified.get_mut_at(index(var.0)?).ok_or(VerifyError::AllocFailure)? = true;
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
