//! Fuel-bounded postorder rewrites over the mixed expression and predicate DAG.

#![blaze::sans_io]

use blaze_own::{Alloc, BTreeMap, BrandedAlloc, DropWith, cap::Vec, replace_linear};

use crate::ir::{Expr, ExprId, IntSort, Pred, PredId, StepBudget, VarId, VerifyError, VerifyIr};

/// Apply all replacements simultaneously. Replacement expressions are opaque leaves.
pub fn substitute_pred<'id>(
    ir: &mut VerifyIr<'id>,
    pred: PredId,
    map: &[(VarId, ExprId)],
    steps: &mut StepBudget,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<PredId, VerifyError> {
    if map.is_empty() {
        ir.pred(pred)?;
        return Ok(pred);
    }
    let bindings = bind(ir, map.iter().copied(), steps, *alloc.alloc())?;
    let done = rewrite(ir, Node::Pred(pred), Some(&bindings), steps, alloc)?;
    done.pred(pred, ir)
}

/// Instantiate the formal variables of a body with one application's actual arguments.
pub fn substitute_expr<'id>(
    ir: &mut VerifyIr<'id>,
    expr: ExprId,
    params: &[VarId],
    args_start: u32,
    args_len: u16,
    steps: &mut StepBudget,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<ExprId, VerifyError> {
    let args = ir.app_args(args_start, args_len);
    if params.len() != args.len() || args.len() != usize::from(args_len) {
        return Err(VerifyError::SubstitutionArity { params: params.len(), args: args.len() });
    }
    if params.is_empty() {
        ir.expr(expr)?;
        return Ok(expr);
    }
    let pairs = params.iter().copied().zip(args.iter().copied());
    let bindings = bind(ir, pairs, steps, *alloc.alloc())?;
    let done = rewrite(ir, Node::Expr(expr), Some(&bindings), steps, alloc)?;
    done.expr(expr, ir)
}

type Bindings<'a> = BTreeMap<VarId, ExprId, Alloc<'a>>;

fn bind<'a>(
    ir: &VerifyIr<'_>,
    pairs: impl Iterator<Item = (VarId, ExprId)>,
    steps: &mut StepBudget,
    scratch: Alloc<'a>,
) -> Result<Bindings<'a>, VerifyError> {
    let mut bindings = BTreeMap::new_in(scratch);
    let mut supplied = 0usize;
    for (var, value) in pairs {
        steps.step()?;
        ir.var_info(var)?;
        ir.expr(value)?;
        supplied = supplied.checked_add(1).ok_or(VerifyError::TooManyArguments { count: supplied })?;
        if bindings.try_insert(var, value).map_err(|_| VerifyError::AllocFailure)?.is_some() {
            return Err(VerifyError::SubstitutionArity { params: bindings.len(), args: supplied });
        }
    }
    Ok(bindings)
}

/// Introduce one fresh value per conditional or Boolean term. The defining equations
/// are hypotheses of the validity query, so counterexamples must satisfy them all.
pub fn lower_ite_and_bool_terms<'id>(
    ir: &mut VerifyIr<'id>,
    pred: PredId,
    steps: &mut StepBudget,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<PredId, VerifyError> {
    let mut done = rewrite(ir, Node::Pred(pred), None, steps, alloc)?;
    let goal = done.pred(pred, ir)?;
    imply_definitions(ir, &mut done.definitions, goal, alloc)
}

/// Establish a validity goal under all the definitions introduced by a rewrite.
pub(crate) fn imply_definitions<'id, 'a>(
    ir: &mut VerifyIr<'id>,
    definitions: &mut Vec<PredId>,
    goal: PredId,
    alloc: &BrandedAlloc<'id, Alloc<'a>>,
) -> Result<PredId, VerifyError> {
    match conjunction(ir, definitions, alloc)? {
        Some(definitions) => ir.implies(definitions, goal, alloc),
        None => Ok(goal),
    }
}

pub(crate) fn conjunction<'id, 'a>(
    ir: &mut VerifyIr<'id>,
    definitions: &mut Vec<PredId>,
    alloc: &BrandedAlloc<'id, Alloc<'a>>,
) -> Result<Option<PredId>, VerifyError> {
    // Pairwise reduction avoids introducing linear depth for independent terms.
    while definitions.len() > 1 {
        let mut written = 0usize;
        for start in (0..definitions.len()).step_by(2) {
            let terms = definitions.as_slice();
            let first = *terms.get(start).ok_or(VerifyError::AllocFailure)?;
            let both = match terms.get(start..).and_then(|tail| tail.get(1)) {
                Some(&second) => ir.and(first, second, alloc)?,
                None => first,
            };
            *definitions.get_mut_at(written).ok_or(VerifyError::AllocFailure)? = both;
            written = written.checked_add(1).ok_or(VerifyError::AllocFailure)?;
        }
        definitions.truncate(written);
    }
    Ok(definitions.pop())
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Node {
    Expr(ExprId),
    Pred(PredId),
}

enum Task {
    Visit(Node, u32),
    Finish(Node),
}

// Sparse tables only cover reachable nodes. Record the original height so a second,
// deeper path into an already completed subgraph still observes the depth limit.
struct Completed<'a> {
    exprs: BTreeMap<ExprId, (ExprId, u32), Alloc<'a>>,
    preds: BTreeMap<PredId, (PredId, u32), Alloc<'a>>,
    definitions: Vec<PredId>,
}

impl Drop for Completed<'_> {
    fn drop(&mut self) {
        replace_linear(&mut self.definitions, Vec::new()).drop_with(*self.exprs.allocator());
    }
}

impl Completed<'_> {
    fn expr(&self, expr: ExprId, ir: &VerifyIr<'_>) -> Result<ExprId, VerifyError> {
        self.exprs.get(&expr).map(|v| v.0)
            .ok_or_else(|| VerifyError::InvalidExpr { expr, count: ir.expr_count() })
    }

    fn pred(&self, pred: PredId, ir: &VerifyIr<'_>) -> Result<PredId, VerifyError> {
        self.preds.get(&pred).map(|v| v.0)
            .ok_or_else(|| VerifyError::InvalidPred { pred, count: ir.pred_count() })
    }

    fn height(&self, node: Node) -> Option<u32> {
        match node {
            Node::Expr(id) => self.exprs.get(&id).map(|v| v.1),
            Node::Pred(id) => self.preds.get(&id).map(|v| v.1),
        }
    }
}

/// Visit operands in reverse order for a left-to-right traversal with a LIFO stack.
pub(crate) fn children(
    ir: &VerifyIr<'_>,
    node: Node,
    mut visit: impl FnMut(Node) -> Result<(), VerifyError>,
) -> Result<(), VerifyError> {
    match node {
        Node::Expr(id) => match ir.expr(id)? {
            Expr::Const(_) | Expr::Var(_) | Expr::Len(_) => {}
            Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) => {
                visit(Node::Expr(b))?;
                visit(Node::Expr(a))?;
            }
            Expr::Neg(a) => visit(Node::Expr(a))?,
            Expr::App { func, args_start, args_len } => {
                let args = ir.app_args(args_start, args_len);
                ir.check_arity(func, args.len())?;
                if args.len() != usize::from(args_len) {
                    return Err(VerifyError::InvalidExpr { expr: id, count: ir.expr_count() });
                }
                for &arg in args.iter().rev() {
                    visit(Node::Expr(arg))?;
                }
            }
            Expr::Ite { cond, then_expr, else_expr } => {
                visit(Node::Expr(else_expr))?;
                visit(Node::Expr(then_expr))?;
                visit(Node::Pred(cond))?;
            }
            Expr::Bool(p) => visit(Node::Pred(p))?,
        },
        Node::Pred(id) => match ir.pred(id)? {
            Pred::True | Pred::False => {}
            Pred::Cmp { lhs, rhs, .. } => {
                visit(Node::Expr(rhs))?;
                visit(Node::Expr(lhs))?;
            }
            Pred::Not(p) => visit(Node::Pred(p))?,
            Pred::And(a, b) | Pred::Or(a, b) | Pred::Implies(a, b) => {
                visit(Node::Pred(b))?;
                visit(Node::Pred(a))?;
            }
        },
    }
    Ok(())
}

fn rewrite<'id, 'a>(
    ir: &mut VerifyIr<'id>,
    root: Node,
    substitutions: Option<&Bindings<'_>>,
    steps: &mut StepBudget,
    alloc: &BrandedAlloc<'id, Alloc<'a>>,
) -> Result<Completed<'a>, VerifyError> {
    let scratch = *alloc.alloc();
    let mut done = Completed {
        exprs: BTreeMap::new_in(scratch),
        preds: BTreeMap::new_in(scratch),
        definitions: Vec::new(),
    };
    let limit = ir.limits().max_depth;
    let mut work = crate::scratch_vec(scratch);
    steps.step()?;
    with alloc = scratch { work.try_push(Task::Visit(root, 0)) }.map_err(|_| VerifyError::AllocFailure)?;
    while let Some(task) = work.pop() {
        match task {
            Task::Visit(node, depth) => {
                let cached = done.height(node);
                let deepest = depth.checked_add(cached.unwrap_or(0))
                    .ok_or(VerifyError::DepthExceeded { depth: u32::MAX, limit })?;
                if deepest > limit {
                    return Err(VerifyError::DepthExceeded { depth: deepest, limit });
                }
                if cached.is_none() {
                    with alloc = scratch { work.try_push(Task::Finish(node)) }.map_err(|_| VerifyError::AllocFailure)?;
                    children(ir, node, |child| {
                        steps.step()?;
                        let next = depth.checked_add(1)
                            .ok_or(VerifyError::DepthExceeded { depth, limit })?;
                        with alloc = scratch { work.try_push(Task::Visit(child, next)) }
                            .map_err(|_| VerifyError::AllocFailure)
                    })?;
                }
            }
            Task::Finish(node) => {
                let mut height = 0;
                children(ir, node, |child| {
                    if let Some(h) = done.height(child) {
                        height = height.max(h.checked_add(1)
                            .ok_or(VerifyError::DepthExceeded { depth: h, limit })?);
                    }
                    Ok(())
                })?;
                match node {
                    Node::Expr(id) => {
                        let replacement = rebuild_expr(ir, id, &mut done, substitutions, alloc)?;
                        let _previous = done.exprs.try_insert(id, (replacement, height))
                            .map_err(|_| VerifyError::AllocFailure)?;
                    }
                    Node::Pred(id) => {
                        let replacement = rebuild_pred(ir, id, &done, alloc)?;
                        let _previous = done.preds.try_insert(id, (replacement, height))
                            .map_err(|_| VerifyError::AllocFailure)?;
                    }
                }
            }
        }
    }
    Ok(done)
}

fn rebuild_pred<'id>(
    ir: &mut VerifyIr<'id>,
    id: PredId,
    done: &Completed<'_>,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<PredId, VerifyError> {
    match ir.pred(id)? {
        Pred::True | Pred::False => Ok(id),
        Pred::Cmp { op, lhs, rhs } => {
            let a = done.expr(lhs, ir)?;
            let b = done.expr(rhs, ir)?;
            if (a, b) == (lhs, rhs) { Ok(id) } else { ir.cmp(op, a, b, alloc) }
        }
        Pred::Not(p) => {
            let q = done.pred(p, ir)?;
            if p == q { Ok(id) } else { ir.not(q, alloc) }
        }
        Pred::And(a, b) => {
            let x = done.pred(a, ir)?;
            let y = done.pred(b, ir)?;
            if (x, y) == (a, b) { Ok(id) } else { ir.and(x, y, alloc) }
        }
        Pred::Or(a, b) => {
            let x = done.pred(a, ir)?;
            let y = done.pred(b, ir)?;
            if (x, y) == (a, b) { Ok(id) } else { ir.or(x, y, alloc) }
        }
        Pred::Implies(a, b) => {
            let x = done.pred(a, ir)?;
            let y = done.pred(b, ir)?;
            if (x, y) == (a, b) { Ok(id) } else { ir.implies(x, y, alloc) }
        }
    }
}

fn rebuild_expr<'id>(
    ir: &mut VerifyIr<'id>,
    id: ExprId,
    done: &mut Completed<'_>,
    bindings: Option<&Bindings<'_>>,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<ExprId, VerifyError> {
    match ir.expr(id)? {
        Expr::Const(_) => Ok(id),
        Expr::Var(var) => match bindings.and_then(|map| map.get(&var)) {
            Some(&value) if ir.expr(value)? == Expr::Var(var) => Ok(id),
            Some(&value) => Ok(value),
            None => Ok(id),
        },
        Expr::Len(var) => {
            let Some(&replacement) = bindings.and_then(|map| map.get(&var)) else { return Ok(id) };
            let Expr::Var(new_var) = ir.expr(replacement)? else {
                return Err(VerifyError::NonVariableLength { var, replacement });
            };
            if var == new_var { Ok(id) } else { ir.len(new_var, alloc) }
        }
        Expr::Neg(a) => {
            let x = done.expr(a, ir)?;
            if x == a { Ok(id) } else { ir.neg(x, alloc) }
        }
        Expr::Add(a, b) => {
            let x = done.expr(a, ir)?;
            let y = done.expr(b, ir)?;
            if (x, y) == (a, b) { Ok(id) } else { ir.add(x, y, alloc) }
        }
        Expr::Sub(a, b) => {
            let x = done.expr(a, ir)?;
            let y = done.expr(b, ir)?;
            if (x, y) == (a, b) { Ok(id) } else { ir.sub(x, y, alloc) }
        }
        Expr::Mul(a, b) => {
            let x = done.expr(a, ir)?;
            let y = done.expr(b, ir)?;
            if (x, y) == (a, b) { Ok(id) } else { ir.mul(x, y, alloc) }
        }
        Expr::App { func, args_start, args_len } => {
            let args = ir.app_args(args_start, args_len);
            let mut actual = crate::scratch_vec(*alloc.alloc());
            for &arg in args {
                with alloc = *alloc.alloc() { actual.try_push(done.expr(arg, ir)?) }.map_err(|_| VerifyError::AllocFailure)?;
            }
            if actual.as_slice() == args { Ok(id) } else { ir.app_n(func, actual.as_slice(), alloc) }
        }
        Expr::Ite { cond, then_expr, else_expr } => {
            let p = done.pred(cond, ir)?;
            let a = done.expr(then_expr, ir)?;
            let b = done.expr(else_expr, ir)?;
            if bindings.is_none() {
                define_choice(ir, done, IntSort::Int, p, a, b, alloc)
            } else if (p, a, b) == (cond, then_expr, else_expr) {
                Ok(id)
            } else {
                ir.ite(p, a, b, alloc)
            }
        }
        Expr::Bool(cond) => {
            let p = done.pred(cond, ir)?;
            if bindings.is_none() {
                let one = ir.const_int(1, alloc)?;
                let zero = ir.const_int(0, alloc)?;
                define_choice(ir, done, IntSort::Bool, p, one, zero, alloc)
            } else if p == cond {
                Ok(id)
            } else {
                ir.bool_expr(p, alloc)
            }
        }
    }
}

fn define_choice<'id>(
    ir: &mut VerifyIr<'id>,
    done: &mut Completed<'_>,
    sort: IntSort,
    cond: PredId,
    then_expr: ExprId,
    else_expr: ExprId,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<ExprId, VerifyError> {
    let fresh = ir.fresh_var(sort, alloc)?;
    let value = ir.var(fresh, alloc)?;
    let then_eq = ir.eq(value, then_expr, alloc)?;
    let else_eq = ir.eq(value, else_expr, alloc)?;
    let negative = ir.not(cond, alloc)?;
    // One binary split per ITE. Two independent implications would double
    // the solver's branch count again, including contradictory guards.
    let positive_case = ir.and(cond, then_eq, alloc)?;
    let negative_case = ir.and(negative, else_eq, alloc)?;
    let definition = ir.or(positive_case, negative_case, alloc)?;
    with alloc = *alloc.alloc() { done.definitions.try_push(definition) }.map_err(|_| VerifyError::AllocFailure)?;
    Ok(value)
}
