//! Branded specification definitions, call-graph checks and finite instantiation.

#![blaze::sans_io]

use core::marker::PhantomData;

use blaze_own::cap::CompactVec;
use blaze_own::{Alloc, BTreeMap, BTreeSet, Brand, BrandedAlloc, DropWith, LinearGuard, cap::Vec, replace_linear};

use crate::ir::{
    Expr, ExprId, FuncSymId, IntSort, PredId, ProveBudget, StepBudget, VarId, VerifyError,
    VerifyIr, pool_slice,
};
use crate::proof_db::SpecDigest;
use crate::rewrite::{Node, children, conjunction, imply_definitions, substitute_expr};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SpecDef {
    pub symbol: FuncSymId,
    pub params_start: u32,
    pub params_len: u16,
    pub result_sort: IntSort,
    pub body: ExprId,
    pub decreases: Option<ExprId>,
    pub definition_digest: SpecDigest,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LemmaContract {
    pub symbol: FuncSymId,
    pub params_start: u32,
    pub params_len: u16,
    pub requires: PredId,
    pub ensures: PredId,
    pub decreases: Option<ExprId>,
    pub contract_digest: SpecDigest,
}

pub struct SpecEnv<'id> {
    // Symbol order makes call lookup logarithmic even for sparse IR handles.
    specs: CompactVec<SpecDef>,
    lemmas: CompactVec<LemmaContract>,
    params: CompactVec<VarId>,
    brand: PhantomData<Brand<'id>>,
}

impl<'id> SpecEnv<'id> {
    pub const fn new() -> Self {
        Self {
            specs: CompactVec::new(),
            lemmas: CompactVec::new(),
            params: CompactVec::new(),
            brand: PhantomData,
        }
    }

    #[blaze::consumes]
    pub fn free(self, alloc: &BrandedAlloc<'id, Alloc<'_>>) {
        self.specs.drop_with(*alloc.alloc());
        self.lemmas.drop_with(*alloc.alloc());
        self.params.drop_with(*alloc.alloc());
    }

    pub fn spec_def(&self, symbol: FuncSymId) -> Option<SpecDef> {
        let defs = self.specs.as_slice();
        let pos = defs.partition_point(|d| d.symbol < symbol);
        defs.get(pos).filter(|d| d.symbol == symbol).copied()
    }

    pub fn lemma_contract(&self, symbol: FuncSymId) -> Option<LemmaContract> {
        let contracts = self.lemmas.as_slice();
        let pos = contracts.partition_point(|c| c.symbol < symbol);
        contracts.get(pos).filter(|c| c.symbol == symbol).copied()
    }

    pub fn spec_params(&self, def: SpecDef) -> &[VarId] {
        pool_slice(self.params.as_slice(), def.params_start, def.params_len)
    }

    pub fn lemma_params(&self, contract: LemmaContract) -> &[VarId] {
        pool_slice(self.params.as_slice(), contract.params_start, contract.params_len)
    }

    fn signature(
        &self,
        ir: &VerifyIr<'id>,
        func: FuncSymId,
        params: &[VarId],
    ) -> Result<(u32, u16), VerifyError> {
        let invalid = VerifyError::InvalidSpecDef { func };
        let len = ir.check_arity(func, params.len())?;
        if self.spec_def(func).is_some() || self.lemma_contract(func).is_some() {
            return Err(invalid);
        }
        for (i, &param) in params.iter().enumerate() {
            ir.var_info(param)?;
            if params.get(..i).ok_or(invalid)?.contains(&param) {
                return Err(invalid);
            }
        }
        let start = u32::try_from(self.params.len()).map_err(|_| VerifyError::AllocFailure)?;
        Ok((start, len))
    }

    pub fn add_spec_def(
        &mut self,
        ir: &VerifyIr<'id>,
        symbol: FuncSymId,
        params: &[VarId],
        result_sort: IntSort,
        body: ExprId,
        decreases: Option<ExprId>,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<SpecDef, VerifyError> {
        let (params_start, params_len) = self.signature(ir, symbol, params)?;
        let mut def = SpecDef {
            symbol, params_start, params_len, result_sort, body, decreases,
            definition_digest: SpecDigest([0; 32]),
        };
        def.definition_digest = SpecDigest::from_spec_def(ir, def, params)?;
        let pos = self.specs.as_slice().partition_point(|d| d.symbol < symbol);
        with alloc = *alloc.alloc() {
            self.specs.try_reserve(1).map_err(|_| VerifyError::AllocFailure)?;
            self.params.try_extend_from_slice(params).map_err(|_| VerifyError::AllocFailure)?;
            self.specs.try_insert_shift(pos, def).map_err(|_| VerifyError::AllocFailure)?;
        }
        Ok(def)
    }

    pub fn add_lemma_contract(
        &mut self,
        ir: &VerifyIr<'id>,
        symbol: FuncSymId,
        params: &[VarId],
        requires: PredId,
        ensures: PredId,
        decreases: Option<ExprId>,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<LemmaContract, VerifyError> {
        let (params_start, params_len) = self.signature(ir, symbol, params)?;
        let contract = LemmaContract {
            symbol, params_start, params_len, requires, ensures, decreases,
            contract_digest: SpecDigest::from_proof_contract(ir, params, requires, ensures, decreases)?,
        };
        let pos = self.lemmas.as_slice().partition_point(|c| c.symbol < symbol);
        with alloc = *alloc.alloc() {
            self.lemmas.try_reserve(1).map_err(|_| VerifyError::AllocFailure)?;
            self.params.try_extend_from_slice(params).map_err(|_| VerifyError::AllocFailure)?;
            self.lemmas.try_insert_shift(pos, contract).map_err(|_| VerifyError::AllocFailure)?;
        }
        Ok(contract)
    }

    /// The exit marker is visited after every child. An edge back to a different
    /// entered but unfinished definition therefore closes a nontrivial cycle.
    pub fn check_no_mutual_recursion(
        &self,
        ir: &VerifyIr<'id>,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<(), VerifyError> {
        let mut steps = StepBudget::new(ir.limits().max_steps);
        self.check_no_mutual_recursion_budgeted(ir, self.specs.as_slice(), &mut steps, alloc)
    }

    pub(crate) fn check_no_mutual_recursion_budgeted(
        &self,
        ir: &VerifyIr<'id>,
        roots: &[SpecDef],
        steps: &mut StepBudget,
        alloc: &BrandedAlloc<'id, Alloc<'_>>,
    ) -> Result<(), VerifyError> {
        let mut walk = Walk::new(*alloc.alloc());
        for &root in roots {
            if !walk.seen.contains(&(root.symbol, None)) {
                walk.enter(root)?;
                while let Some((caller, call)) = walk.next(ir, steps)? {
                    if let Some(callee) = self.spec_def(call.func) {
                        if caller != call.func && !walk.seen.contains(&(call.func, None)) {
                            if walk.seen.contains(&(call.func, Some(Node::Expr(callee.body)))) {
                                return Err(VerifyError::MutualRecursionUnsupported {
                                    func_a: call.func, func_b: caller,
                                });
                            }
                            walk.enter(callee)?;
                        }
                    }
                }
            }
        }
        Ok(())
    }
}

impl<'id> DropWith<&BrandedAlloc<'id, Alloc<'_>>> for SpecEnv<'id> {
    fn drop_with(self, alloc: &BrandedAlloc<'id, Alloc<'_>>) {
        self.free(alloc);
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum UnfoldFuel {
    Zero,
    One,
    Two,
}

impl UnfoldFuel {
    const fn consume(self) -> Option<Self> {
        match self {
            Self::Zero => None,
            Self::One => Some(Self::Zero),
            Self::Two => Some(Self::One),
        }
    }
}

#[must_use]
pub struct SpecInstantiation<'id> {
    pub pred: PredId,
    pub unfolded_spec_digests: CompactVec<SpecDigest>,
    pub residual_spec_sym: Option<FuncSymId>,
    pub unfold_count: u32,
    brand: PhantomData<Brand<'id>>,
}

impl<'id> SpecInstantiation<'id> {
    pub fn free(self, alloc: &BrandedAlloc<'id, Alloc<'_>>) {
        self.unfolded_spec_digests.drop_with(*alloc.alloc());
    }
}

impl<'id> DropWith<&BrandedAlloc<'id, Alloc<'_>>> for SpecInstantiation<'id> {
    fn drop_with(self, alloc: &BrandedAlloc<'id, Alloc<'_>>) {
        self.free(alloc);
    }
}

#[derive(Clone, Copy)]
struct Call {
    id: ExprId,
    func: FuncSymId,
    start: u32,
    len: u16,
}

/// Context distinguishes visits to a shared node from different definitions or
/// with different remaining fuel. None is the DFS exit marker for a definition.
struct Walk<'a, C> {
    pending: Vec<(C, Option<Node>)>,
    seen: BTreeSet<(C, Option<Node>), Alloc<'a>>,
}

impl<C> Drop for Walk<'_, C> {
    fn drop(&mut self) {
        replace_linear(&mut self.pending, Vec::new()).drop_with(*self.seen.allocator());
    }
}

impl Walk<'_, FuncSymId> {
    fn enter(&mut self, def: SpecDef) -> Result<(), VerifyError> {
        self.push(def.symbol, None)?;
        self.push(def.symbol, Some(Node::Expr(def.body)))
    }
}

impl<'a, C: Copy + Ord> Walk<'a, C> {
    fn new(scratch: Alloc<'a>) -> Self {
        Self { pending: Vec::new(), seen: BTreeSet::new_in(scratch) }
    }

    fn push(&mut self, ctx: C, node: Option<Node>) -> Result<(), VerifyError> {
        with alloc = *self.seen.allocator() { self.pending.try_push((ctx, node)) }.map_err(|_| VerifyError::AllocFailure)
    }

    fn next(
        &mut self,
        ir: &VerifyIr<'_>,
        steps: &mut StepBudget,
    ) -> Result<Option<(C, Call)>, VerifyError> {
        while let Some((ctx, item)) = self.pending.pop() {
            steps.step()?;
            if self.seen.try_insert((ctx, item)).map_err(|_| VerifyError::AllocFailure)? {
                if let Some(node) = item {
                    children(ir, node, |child| self.push(ctx, Some(child)))?;
                    if let Node::Expr(id) = node {
                        if let Expr::App { func, args_start: start, args_len: len } = ir.expr(id)? {
                            if ir.app_args(start, len).len() != usize::from(len)
                                || u16::from(ir.func_info(func)?.arity.0) != len
                            {
                                return Err(VerifyError::InvalidSpecDef { func });
                            }
                            return Ok(Some((ctx, Call { id, func, start, len })));
                        }
                    }
                }
            }
        }
        Ok(None)
    }
}

pub(crate) fn first_opaque<'id>(
    ir: &VerifyIr<'id>,
    pred: PredId,
    env: &SpecEnv<'id>,
    steps: &mut StepBudget,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<Option<FuncSymId>, VerifyError> {
    let mut walk = Walk::new(*alloc.alloc());
    walk.push((), Some(Node::Pred(pred)))?;
    while let Some(((), call)) = walk.next(ir, steps)? {
        if env.spec_def(call.func).is_none() {
            return Ok(Some(call.func));
        }
    }
    Ok(None)
}

/// Intern ordered argument lists by exact prefix equality. Two applications may
/// have different pool offsets for identical operands. Only IDs survive IR growth.
fn argument_key(
    prefixes: &mut BTreeMap<(usize, ExprId), usize, Alloc<'_>>,
    args: &[ExprId],
) -> Result<usize, VerifyError> {
    let mut prefix = 0;
    for &arg in args {
        let key = (prefix, arg);
        prefix = match prefixes.get(&key) {
            Some(&id) => id,
            None => {
                let id = prefixes.len().checked_add(1).ok_or(VerifyError::AllocFailure)?;
                let _previous = prefixes.try_insert(key, id).map_err(|_| VerifyError::AllocFailure)?;
                id
            }
        };
    }
    Ok(prefix)
}

/// Termination is established only on the formal parameter domains. A call
/// outside those domains (even in a dead ITE arm) must remain uninterpreted.
pub(crate) fn argument_domain<'id>(
    ir: &mut VerifyIr<'id>,
    params: &[VarId],
    args_start: u32,
    args_len: u16,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<Option<PredId>, VerifyError> {
    let args = ir.app_args(args_start, args_len).len();
    let invalid = VerifyError::SubstitutionArity { params: params.len(), args };
    if args != params.len() || args != usize::from(args_len) {
        return Err(invalid);
    }
    let mut guards = crate::scratch_vec(*alloc.alloc());
    for (i, &param) in params.iter().enumerate() {
        let &arg = ir.app_args(args_start, args_len).get(i).ok_or(invalid)?;
        let sort = ir.var_info(param)?.sort;
        // WP may still substitute assignments for variables of the same sort.
        if !matches!(ir.expr(arg)?, Expr::Const(value) if sort.contains(value)) {
            let (lo, hi) = sort.bounds();
            if let Some(lo) = lo {
                let bound = ir.const_int(lo, alloc)?;
                let guard = ir.le(bound, arg, alloc)?;
                with alloc = *alloc.alloc() { guards.try_push(guard) }.map_err(|_| VerifyError::AllocFailure)?;
            }
            if let Some(hi) = hi {
                let bound = ir.const_int(hi, alloc)?;
                let guard = ir.le(arg, bound, alloc)?;
                with alloc = *alloc.alloc() { guards.try_push(guard) }.map_err(|_| VerifyError::AllocFailure)?;
            }
        }
    }
    conjunction(ir, &mut guards, alloc)
}

/// Add one defining equation per distinct call and fuel level. Only entering
/// the substituted body consumes fuel. Actual arguments retain the caller's fuel.
pub fn instantiate_spec_definitions<'id>(
    ir: &mut VerifyIr<'id>,
    pred: PredId,
    env: &SpecEnv<'id>,
    fuel: UnfoldFuel,
    steps: &mut StepBudget,
    alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<SpecInstantiation<'id>, VerifyError> {
    let mut result = LinearGuard::new(
        SpecInstantiation {
            pred,
            unfolded_spec_digests: CompactVec::new(),
            residual_spec_sym: None,
            unfold_count: 0,
            brand: PhantomData,
        },
        |r: SpecInstantiation<'id>| r.free(alloc),
    );
    let scratch = *alloc.alloc();
    let mut walk = Walk::new(scratch);
    let mut prefixes = BTreeMap::new_in(scratch);
    let mut calls = BTreeSet::new_in(scratch);
    let mut checked = BTreeSet::new_in(scratch);
    let mut digests = BTreeSet::new_in(scratch);
    let mut hypotheses = crate::scratch_vec(scratch);
    walk.push(fuel, Some(Node::Pred(pred)))?;
    while let Some((remaining, call)) = walk.next(ir, steps)? {
        if let Some(def) = env.spec_def(call.func) {
            let args = argument_key(&mut prefixes, ir.app_args(call.start, call.len))?;
            if calls.try_insert((call.func, args, remaining)).map_err(|_| VerifyError::AllocFailure)? {
                match remaining.consume() {
                    None => {
                        if result.residual_spec_sym.is_none() {
                            result.residual_spec_sym = Some(call.func);
                        }
                    }
                    Some(next) => {
                        // Public callers can construct an environment without the
                        // module driver's termination pass. Even one equation
                        // f(x) = 1 + f(x) would make every goal provable.
                        if checked.try_insert(call.func).map_err(|_| VerifyError::AllocFailure)? {
                            let mut limits = ir.limits();
                            limits.max_steps = limits.max_steps.min(steps.limit().saturating_sub(steps.used()));
                            let termination = crate::solver::verify_spec_def_termination(
                                ir, def, env, ProveBudget::from_limits(limits, 0), alloc,
                            )?;
                            let termination = LinearGuard::new(termination, |v: crate::solver::SpecVerdict<'id>| v.free(alloc));
                            let cost = termination.verdict.proof().ok_or(VerifyError::InvalidSpecDef { func: call.func })?.steps_used();
                            steps.charge(cost).map_err(|(used, limit)| {
                                VerifyError::StepBudgetExhausted { used, limit }
                            })?;
                        }
                        let body = substitute_expr(
                            ir, def.body, env.spec_params(def), call.start, call.len, steps, alloc,
                        )?;
                        let equation = ir.eq(call.id, body, alloc)?;
                        let equation = match argument_domain(
                            ir, env.spec_params(def), call.start, call.len, alloc,
                        )? {
                            Some(domain) => ir.implies(domain, equation, alloc)?,
                            None => equation,
                        };
                        with alloc = scratch { hypotheses.try_push(equation) }.map_err(|_| VerifyError::AllocFailure)?;
                        if digests.try_insert(def.definition_digest).map_err(|_| VerifyError::AllocFailure)? {
                            with alloc = scratch {
                                result.unfolded_spec_digests.try_push(def.definition_digest)
                            }
                                .map_err(|_| VerifyError::AllocFailure)?;
                        }
                        walk.push(next, Some(Node::Expr(body)))?;
                    }
                }
            }
        }
    }
    result.unfold_count = u32::try_from(hypotheses.len()).map_err(|_| VerifyError::AllocFailure)?;
    result.pred = imply_definitions(ir, &mut hypotheses, pred, alloc)?;
    Ok(LinearGuard::dismiss(result))
}
