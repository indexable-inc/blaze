//! Resolve declarations before bodies so both spec and lemma references may point forward.

use super::{
    BvWidth, FnMode, VerificationError as Error, VerificationExpr as Expr, VerificationModule,
    VerificationParam, VerificationPred as Pred, VerificationSort as Sort, VerificationStmt as Stmt,
};
use blaze_own::{Alloc, BrandedAlloc, TextHead, cap::{BTreeMap, CompactVec}};
use blaze_verify::{
    ExprId, FuncArity, FuncSymId, IntSort, PredId, SpecEnv, StmtId, VarId, VerifyError,
    VerifyIr,
};
use crate::guarded::{Guarded, guard};

impl Sort {
    #[blaze::pure]
    fn lower(self) -> Result<IntSort, Error> {
        Ok(match self {
            Self::Int => IntSort::Int,
            Self::Nat => IntSort::Nat,
            Self::Bool => IntSort::Bool,
            Self::I64 => IntSort::I64,
            Self::U64 => IntSort::U64,
            Self::Range { min, max } => {
                if min > max { return Err(Error::InvalidSort(self)); }
                IntSort::Range { min, max }
            }
            Self::Bv { width, signed } => {
                let bv = super::BvWidth::new(width, signed).ok_or(Error::InvalidSort(self))?;
                let (min, max) = bv.bounds();
                IntSort::Range { min, max }
            }
        })
    }
}

pub(super) fn push<T: Copy>(dst: &mut CompactVec<T>, item: T, alloc: Alloc<'_>) -> Result<(), Error> {
    with alloc = alloc { dst.try_push(item) }.map_err(|_| VerifyError::AllocFailure)?;
    Ok(())
}

pub(super) fn symbol(index: usize) -> Result<FuncSymId, Error> {
    Ok(FuncSymId(u32::try_from(index).map_err(|_| VerifyError::AllocFailure)?))
}

#[derive(Clone, Copy)]
pub(super) enum Binding {
    Function(FuncSymId, Option<BvWidth>),
    Body(usize, Option<BvWidth>),
}

pub(super) type Symbols<'src> = BTreeMap<&'src str, Binding>;

pub(super) fn declare<'id, 'src>(
    module: &VerificationModule<'_, 'src>, ir: &mut VerifyIr<'id>, env: &mut SpecEnv<'id>,
    symbols: &mut Symbols<'src>,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<(), Error> {
    let declarations = module.specs.iter().map(|s| (s.name, s.params, s.bit_width()))
        .chain(module.bodies.iter().map(|b| (b.name, b.params, b.bit_width())));
    for (index, (name, params, width)) in declarations.clone().enumerate() {
        let count = params.len();
        let arity = u8::try_from(count).map_err(|_| VerifyError::TooManyArguments { count })?;
        let func = ir.add_func(name, FuncArity::new(arity), alloc)?;
        let binding = match index.checked_sub(module.specs.len()) {
            Some(i) => Binding::Body(i, width?),
            None => Binding::Function(func, width?),
        };
        let prior = with alloc = *alloc.alloc() { symbols.try_insert(name, binding) }
            .map_err(|_| VerifyError::AllocFailure)?;
        if prior.is_some() { return Err(Error::DuplicateName(TextHead::of(name))); }
    }
    for (index, (name, params, width)) in declarations.enumerate() {
        let owner = symbol(index)?;
        let mut vars = guard(CompactVec::new(), *alloc.alloc());
        for (i, param) in params.iter().enumerate() {
            if params.iter().take(i).any(|p| p.name == param.name) {
                return Err(Error::DuplicateName(TextHead::of(param.name)));
            }
            let var = ir.add_var(param.name, param.sort.lower()?, alloc)?;
            push(&mut vars.0, var, *alloc.alloc())?;
        }
        let mut calls = guard(CompactVec::new(), *alloc.alloc());
        let mut cx = Lower {
            width: width?,
            ir, env, module, symbols, owner, params, vars: vars.0.as_slice(), calls: &mut calls.0, alloc,
        };
        if let Some(spec) = module.specs.get(index) {
            let body = cx.expr(&spec.body, 0)?;
            let measure = spec.decreases.as_ref().map(|e| cx.expr(e, 0)).transpose()?;
            env.add_spec_def(ir, owner, vars.0.as_slice(), spec.result_sort.lower()?, body, measure, alloc)?;
        } else {
            let body = module.bodies.get(index - module.specs.len())
                .ok_or_else(|| Error::InvalidCall(TextHead::of(name)))?;
            if body.mode == FnMode::Spec { return Err(VerifyError::InvalidSpecDef { func: owner }.into()); }
            let pre = cx.pred(&body.requires, 0)?;
            let post = cx.pred(&body.ensures, 0)?;
            let measure = body.decreases.as_ref().map(|e| cx.expr(e, 0)).transpose()?;
            env.add_lemma_contract(ir, owner, vars.0.as_slice(), pre, post, measure, alloc)?;
        }
    }
    env.check_no_mutual_recursion(ir, alloc)?;
    Ok(())
}

pub(super) struct Lower<'s, 'items, 'src, 'id, 'a> {
    pub width: Option<BvWidth>,
    pub ir: &'s mut VerifyIr<'id>,
    pub env: &'s SpecEnv<'id>,
    pub module: &'s VerificationModule<'items, 'src>,
    pub symbols: &'s mut Symbols<'src>,
    pub owner: FuncSymId,
    pub params: &'src [VerificationParam<'src>],
    pub vars: &'s [VarId],
    pub calls: &'s mut CompactVec<usize>,
    pub alloc: &'s BrandedAlloc<'id, Alloc<'a>>,
}

impl<'src, 'id, 'a> Lower<'_, '_, 'src, 'id, 'a> {
    fn descend(&self, depth: u32) -> Result<u32, Error> {
        let limit = self.ir.limits().max_depth;
        if depth >= limit { return Err(VerifyError::DepthExceeded { depth, limit }.into()); }
        Ok(depth + 1)
    }

    fn var(&self, name: &str) -> Result<VarId, Error> {
        bstd::iter::zip_exact(self.params, self.vars).find(|(p, _)| p.name == name)
            .map(|(_, &var)| var).ok_or_else(|| Error::UnknownVariable(TextHead::of(name)))
    }

    fn args(&mut self, args: &[Expr<'src>], depth: u32) -> Result<Guarded<'a, CompactVec<ExprId>>, Error> {
        let a = *self.alloc.alloc();
        let mut values = guard(CompactVec::new(), a);
        for arg in args { push(&mut values.0, self.expr(arg, depth)?, a)?; }
        Ok(values)
    }

    fn expr(&mut self, expr: &Expr<'src>, depth: u32) -> Result<ExprId, Error> {
        let d = self.descend(depth)?;
        let a = self.alloc;
        Ok(match *expr {
            Expr::Const(value) => self.ir.const_int(value, a)?,
            Expr::Var(name) => self.ir.var(self.var(name)?, a)?,
            Expr::Len(name) => self.ir.len(self.var(name)?, a)?,
            Expr::Add(x, y) => {
                let (x, y) = (self.expr(x, d)?, self.expr(y, d)?);
                self.ir.add(x, y, a)?
            }
            Expr::Sub(x, y) => {
                let (x, y) = (self.expr(x, d)?, self.expr(y, d)?);
                self.ir.sub(x, y, a)?
            }
            Expr::Neg(x) => {
                let x = self.expr(x, d)?;
                self.ir.neg(x, a)?
            }
            Expr::Mul(x, y) => {
                let (x, y) = (self.expr(x, d)?, self.expr(y, d)?);
                self.ir.mul(x, y, a)?
            }
            Expr::App { callee, args } => {
                // A symbol without a definition stays uninterpreted. The
                // solver can use congruence but cannot invent an equation.
                let sym = match self.symbols.get(callee).copied() {
                    Some(Binding::Body(..)) => return Err(Error::InvalidCall(TextHead::of(callee))),
                    Some(Binding::Function(f, width)) => {
                        if width != self.width { return Err(Error::InvalidCall(TextHead::of(callee))); }
                        f
                    }
                    None => {
                        let count = args.len();
                        let n = u8::try_from(count).map_err(|_| VerifyError::TooManyArguments { count })?;
                        let f = self.ir.add_func(callee, FuncArity::new(n), a)?;
                        let prior = with alloc = *a.alloc() {
                            self.symbols.try_insert(callee, Binding::Function(f, self.width))
                        }.map_err(|_| VerifyError::AllocFailure)?;
                        if prior.is_some() { return Err(Error::DuplicateName(TextHead::of(callee))); }
                        f
                    }
                };
                let args = self.args(args, d)?;
                self.ir.app_n(sym, args.0.as_slice(), a)?
            }
            Expr::Ite { cond, then_expr, else_expr } => {
                let cond = self.pred(cond, d)?;
                let yes = self.expr(then_expr, d)?;
                let no = self.expr(else_expr, d)?;
                self.ir.ite(cond, yes, no, a)?
            }
            Expr::Bool(p) => {
                let p = self.pred(p, d)?;
                self.ir.bool_expr(p, a)?
            }
        })
    }

    fn pred(&mut self, pred: &Pred<'src>, depth: u32) -> Result<PredId, Error> {
        let d = self.descend(depth)?;
        let a = self.alloc;
        Ok(match *pred {
            Pred::True => self.ir.pred_true(a)?,
            Pred::False => self.ir.pred_false(a)?,
            Pred::Cmp { op, lhs, rhs } => {
                let (x, y) = (self.expr(&lhs, d)?, self.expr(&rhs, d)?);
                self.ir.cmp(op, x, y, a)?
            }
            Pred::Not(p) => {
                let p = self.pred(p, d)?;
                self.ir.not(p, a)?
            }
            Pred::And(x, y) => {
                let (x, y) = (self.pred(x, d)?, self.pred(y, d)?);
                self.ir.and(x, y, a)?
            }
            Pred::Or(x, y) => {
                let (x, y) = (self.pred(x, d)?, self.pred(y, d)?);
                self.ir.or(x, y, a)?
            }
            Pred::Implies(x, y) => {
                let (x, y) = (self.pred(x, d)?, self.pred(y, d)?);
                self.ir.implies(x, y, a)?
            }
        })
    }

    pub(super) fn stmt(&mut self, mode: FnMode, stmt: &Stmt<'src>, depth: u32) -> Result<StmtId, Error> {
        let d = self.descend(depth)?;
        let a = self.alloc;
        Ok(match *stmt {
            Stmt::Nop => self.ir.nop(a)?,
            Stmt::Seq(items) => {
                let mut ids = guard(CompactVec::new(), *a.alloc());
                for item in items { push(&mut ids.0, self.stmt(mode, item, d)?, *a.alloc())?; }
                self.ir.seq(ids.0.as_slice(), a)?
            }
            Stmt::Assign { var, expr } => {
                // A lemma postcondition is instantiated at the original argument.
                if mode == FnMode::Proof {
                    return Err(Error::MutableProofParameter(TextHead::of(var)));
                }
                let value = self.expr(&expr, d)?;
                self.ir.assign(self.var(var)?, value, a)?
            }
            Stmt::If { cond, then_branch, else_branch } => {
                let cond = self.pred(&cond, d)?;
                let yes = self.stmt(mode, then_branch, d)?;
                let no = self.stmt(mode, else_branch, d)?;
                self.ir.if_stmt(cond, yes, no, a)?
            }
            Stmt::While { invariant, cond, body } => {
                // Invariance alone admits a diverging proof of any proposition.
                if mode == FnMode::Proof {
                    return Err(Error::UnmeasuredProofLoop);
                }
                let invariant = self.pred(&invariant, d)?;
                let cond = self.pred(&cond, d)?;
                let body = self.stmt(mode, body, d)?;
                self.ir.while_loop(invariant, cond, body, a)?
            }
            Stmt::Assert { pred, label } => {
                let pred = self.pred(&pred, d)?;
                self.ir.assert_stmt(pred, label, a)?
            }
            Stmt::Assume { pred } => {
                let pred = self.pred(&pred, d)?;
                self.ir.assume_stmt(pred, a)?
            }
            Stmt::ProofCall { callee, args, is_recursive, label } => {
                let missing = || Error::InvalidCall(TextHead::of(callee));
                let Some(Binding::Body(index, width)) = self.symbols.get(callee).copied() else {
                    return Err(missing());
                };
                // A mathematical lemma such as x + 1 > x need not hold in a wrapping caller.
                if width != self.width || self.module.bodies.get(index).ok_or_else(missing)?.mode != FnMode::Proof {
                    return Err(missing());
                }
                let sym = symbol(self.module.specs.len() + index)?;
                if is_recursive != (sym == self.owner) { return Err(missing()); }
                let lemma = self.env.lemma_contract(sym).ok_or_else(missing)?;
                let params = self.env.lemma_params(lemma);
                if params.len() != args.len() {
                    return Err(VerifyError::SubstitutionArity { params: params.len(), args: args.len() }.into());
                }
                push(self.calls, index, *a.alloc())?;
                let values = self.args(args, d)?;
                let args = values.0.as_slice();
                // VC generation instantiates the registered template, including argument domains.
                let (pre, post) = (lemma.requires, lemma.ensures);
                if is_recursive {
                    self.ir.recursive_call(sym, args, pre, post, None, label, a)?
                } else {
                    self.ir.proof_call(sym, args, pre, post, label, a)?
                }
            }
        })
    }
}
