//! Integer arithmetic in safe Blaze bodies. ZIR expression ids are postorder, so a
//! successful proof can feed later operations without a second expression walk.
//! Only immutable by-value bindings inherit initializer facts. A mutable binding
//! may have changed through an alias, loop or branch before its next use.

use blaze_air::checked_arith::{
    CheckedArithEntry, CheckedArithInsertError, CheckedArithOp, CheckedArithTable, IntInterval,
    IntKind, IntVal, OverflowWitness, ProvenNoOverflowToken, TargetPtrBits, prove_no_overflow_for_expr,
};
use blaze_own::{Alloc, DropWith, cap::Vec};

use crate::body::{BinOp, Expr, Lit, Pat, Stmt, UnOp};
use crate::diag::{About, At, DiagCode};
use crate::error::{CheckError, Malformed, Stop, table_alloc};
use crate::expr_buckets::ExprArchetype;
use crate::ids::{ExprId, IntTy, Name, UintTy};
use crate::machine::Machine;
use crate::ty::{Ty, TyList, TyView, TypeCtx};
use crate::world::World;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum CheckedArithPolicy {
    /// Retain a runtime check whenever the interval proof fails.
    #[default]
    RecordAndWitness,
    /// Also require a static proof at every implicit arithmetic site.
    DenyUnproved,
}

/// Explicit traps have no failed interval proof (for example, strict_pow).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArithmeticWitness {
    Overflow(OverflowWitness),
    Explicit { name: Name, kind: IntKind },
}

#[blaze::linear]
pub struct CheckedArithReport {
    pub table: CheckedArithTable,
    pub witnesses: Vec<(ExprId, ArithmeticWitness)>,
}

impl CheckedArithReport {
    pub const fn new() -> Self {
        Self { table: CheckedArithTable::new(), witnesses: Vec::new() }
    }
}

impl DropWith<Alloc<'_>> for CheckedArithReport {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.table.drop_with(alloc);
        self.witnesses.drop_with(alloc);
    }
}

fn is_trapping_explicit_method_name(name: Name) -> bool {
    use blaze_air::checked_arith::TRAPPING_EXPLICIT_METHODS;

    // Method calls already carry interned names. Hash AIR's spellings once at compile time.
    const NAMES: [Name; TRAPPING_EXPLICIT_METHODS.len()] = {
        let mut names = [Name(0); TRAPPING_EXPLICIT_METHODS.len()];
        let mut slots: &mut [Name] = &mut names;
        let mut methods = TRAPPING_EXPLICIT_METHODS;
        while let (Some((slot, tail)), Some((&spelling, rest))) =
            (slots.split_first_mut(), methods.split_first())
        {
            *slot = Name::of(spelling);
            slots = tail;
            methods = rest;
        }
        names
    };
    NAMES.contains(&name)
}

fn operation(op: BinOp) -> Option<CheckedArithOp> {
    use CheckedArithOp::{Add, Div, Mul, Rem, Shl, Shr, Sub};
    Some(match op {
        BinOp::Add => Add,
        BinOp::Sub => Sub,
        BinOp::Mul => Mul,
        BinOp::Div => Div,
        BinOp::Rem => Rem,
        BinOp::Shl => Shl,
        BinOp::Shr => Shr,
        BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::And | BinOp::Or
        | BinOp::Eq | BinOp::Ne | BinOp::Le | BinOp::Lt | BinOp::Ge | BinOp::Gt => return None,
    })
}

// A canonical range can straddle the numeric boundary (zero for unsigned
// integers, the sign bit for signed integers). At most one pair splits there.
const MAX_INTERVALS: usize = crate::portable::MAX_PATTERN_RANGES + 1;

/// Recorded in expression order, only for builtin unsigned operations.
#[derive(Clone, Copy)]
pub(super) struct StrictDecrease {
    expr: ExprId,
    local: crate::ids::PatId,
}

impl StrictDecrease {
    pub(super) fn proves(facts: &[Self], expr: ExprId, local: crate::ids::PatId) -> bool {
        facts.binary_search_by_key(&expr, |fact| fact.expr)
            .is_ok_and(|i| facts.get(i).is_some_and(|fact| fact.local == local))
    }
}

#[derive(Clone, Copy)]
enum Parent {
    Root,
    Unique(ExprId),
    Shared,
}

fn hull(a: IntInterval, b: IntInterval) -> IntInterval {
    IntInterval { lo: a.lo.min(b.lo), hi: a.hi.max(b.hi) }
}

impl<W: World, C: TypeCtx> Machine<'_, '_, '_, '_, W, C> {
    fn arithmetic_kind(&mut self, ty: Ty) -> Option<IntKind> {
        let view = self.view(ty);
        let base = if let TyView::Pat(t, _) = view { self.view(t) } else { view };
        Self::integer_kind(base)
    }

    fn integer_kind(base: TyView) -> Option<IntKind> {
        if let TyView::Int(i) = base {
            Some(match i {
                IntTy::I8 => IntKind::I8,
                IntTy::I16 => IntKind::I16,
                IntTy::I32 => IntKind::I32,
                IntTy::I64 => IntKind::I64,
                IntTy::I128 => IntKind::I128,
                IntTy::Isize => IntKind::Isize,
                IntTy::Bits(w) => IntKind::SignedBits(u16::from(w.get())),
            })
        } else if let TyView::Uint(u) = base {
            Some(match u {
                UintTy::U8 => IntKind::U8,
                UintTy::U16 => IntKind::U16,
                UintTy::U32 => IntKind::U32,
                UintTy::U64 => IntKind::U64,
                UintTy::U128 => IntKind::U128,
                UintTy::Usize => IntKind::Usize,
                UintTy::Bits(w) => IntKind::UnsignedBits(u16::from(w.get())),
            })
        } else {
            None
        }
    }

    // An odd number of const-set members plus the Never tag also has even length.
    fn range_endpoint_count(&self, list: TyList) -> Option<u32> {
        let n = self.ty.list_len(list);
        (n >= 2 && n % 2 == 0
            && matches!(self.ty.view(self.ty.list_get(list, 0)), TyView::ConstValue { .. }))
            .then_some(n)
    }

    pub(super) fn arithmetic_base(&mut self, op: BinOp, t: Ty) -> Ty {
        if self.body.blaze_edition.is_some_and(edition::BlazeEdition::is_blaze_safe_by_default)
            && operation(op).is_some()
            && let TyView::Pat(base, list) = self.view(t)
            && self.range_endpoint_count(list).is_some()
            && self.arithmetic_kind(t).is_some()
        {
            return base;
        }
        t
    }

    /// Decode canonical endpoint pairs in numeric order, including high u128
    /// values that cannot be represented in the signed index-pattern decoder.
    fn arithmetic_ranges<'s>(
        &mut self, ty: Ty, kind: IntKind, buf: &'s mut [IntInterval],
    ) -> Result<&'s [IntInterval], CheckError> {
        let TyView::Pat(_, list) = self.view(ty) else { return Ok(&[]) };
        let Some(n) = self.range_endpoint_count(list) else { return Ok(&[]) };
        let width = if matches!(kind, IntKind::Isize | IntKind::Usize)
            && self.target_ptr_bits == Some(TargetPtrBits::Bits32) { 32 } else { kind.bit_width() };
        if !(1..=128).contains(&width) {
            return Ok(&[]);
        }
        let shift = 128 - width;
        // Flip the sign bit so unsigned ranks follow numeric order. This lets
        // us test adjacency across zero and up to u128::MAX without overflow.
        let mask = u128::MAX >> shift;
        let sign = if kind.is_signed() { 1_u128 << (width - 1) } else { 0 };
        let rank = |bits: u128| -> Option<u128> {
            if bits > mask {
                let raw = i128::from_ne_bytes(bits.to_ne_bytes());
                if !kind.is_signed() || raw != (raw << shift) >> shift {
                    return None;
                }
            }
            Some((bits & mask) ^ sign)
        };
        let decode = |rank: u128| -> IntVal {
            let bits = rank ^ sign;
            if kind.is_signed() {
                let raw = i128::from_ne_bytes(bits.to_ne_bytes());
                ((raw << shift) >> shift).into()
            } else {
                bits.into()
            }
        };
        let limit = CheckError::Limit(crate::error::Limit::PatternRanges);
        let mut ranks = [(0_u128, 0_u128); crate::portable::MAX_PATTERN_RANGES];
        let pairs = usize::try_from(n / 2).map_err(|_| limit)?;
        let ranks = ranks.get_mut(..pairs).ok_or(limit)?;
        for (slot, i) in ranks.iter_mut().zip((0..n).step_by(2)) {
            let a = self.ty.list_get(list, i);
            let b = self.ty.list_get(list, i + 1);
            let TyView::ConstValue { bits: start, .. } = self.view(a) else { return Ok(&[]) };
            let TyView::ConstValue { bits: end, .. } = self.view(b) else { return Ok(&[]) };
            let Some((lo, hi)) = rank(start).zip(rank(end)) else { return Ok(&[]) };
            *slot = (lo, hi);
        }
        let (runs, count) = crate::portable::canonical_ranges(width, ranks)?;
        let mut used = count;
        for (i, &(lo, hi)) in runs.get(..count).ok_or(limit)?.iter().enumerate() {
            // Canonicalization puts the only wrapping run first. Send its
            // high half to the end to keep the linear intervals sorted.
            let start = if lo > hi {
                *buf.get_mut(count).ok_or(limit)? = IntInterval { lo: decode(lo), hi: decode(mask) };
                used += 1;
                0
            } else { lo };
            *buf.get_mut(i).ok_or(limit)? = IntInterval { lo: decode(start), hi: decode(hi) };
        }
        buf.get(..used).ok_or(limit)
    }

    fn arithmetic_refinement(&mut self, ty: Ty, kind: IntKind) -> Result<Option<IntInterval>, CheckError> {
        if !matches!(self.view(ty), TyView::Pat(..)) { return Ok(None) }
        let mut buf = [IntInterval::unsigned(0, 0); MAX_INTERVALS];
        let ranges = self.arithmetic_ranges(ty, kind, &mut buf)?;
        let Some((&first, rest)) = ranges.split_first() else { return Ok(None) };
        Ok(Some(rest.iter().copied().fold(first, hull)))
    }

    // Only unique parent edges carry branch facts. A shared expression may
    // also execute outside the guarded arm.
    fn index_guard_parents(&self, parents: &mut Vec<Parent>) -> Result<(), Stop> {
        if !self.expr_buckets.has(ExprArchetype::If) { return Ok(()) }
        let body = self.body;
        let alloc = self.alloc;
        with alloc = alloc { parents.try_resize(body.exprs.len(), Parent::Root) }.map_err(table_alloc)?;
        let mut children = crate::scratch_vec(alloc);
        for (i, &expr) in body.exprs.iter().enumerate() {
            if !self.reached.get(i).copied().ok_or(CheckError::Limit(crate::error::Limit::Table))? {
                continue;
            }
            let parent = ExprId(crate::table_index(i)?);
            children.clear();
            body.children(expr, &mut children, alloc)?;
            for &child in children.iter() {
                let edge = parents.get_mut(child.ix()).ok_or(CheckError::Malformed(Malformed::Expr(child)))?;
                *edge = match *edge {
                    Parent::Root => Parent::Unique(parent),
                    Parent::Unique(_) | Parent::Shared => Parent::Shared,
                };
            }
        }
        Ok(())
    }

    fn guarded_nonzero(&mut self, mut child: ExprId, p: crate::ids::PatId, parents: &[Parent]) -> Result<bool, Stop> {
        if parents.is_empty() || !self.body.params.contains(&p)
            || !matches!(self.body.pat(p)?, Pat::Bind { ann, sub: None, .. }
                if !ann.mutable && ann.by_ref.is_none())
        {
            return Ok(false);
        }
        for _ in 0..parents.len() {
            let Some(&Parent::Unique(parent)) = parents.get(child.ix()) else { return Ok(false) };
            let node = self.body.expr(parent)?;
            if matches!(node, Expr::Closure { .. } | Expr::AsyncBlock { .. }) { return Ok(false) }
            if let Expr::If { cond, then, else_ } = node
                && (then == child || else_ == Some(child))
            {
                let cond = self.unparen(cond)?;
                if let Expr::Binary { op, lhs, rhs } = self.body.expr(cond)? {
                    let on_left = self.measure_local(lhs)? == Some(p);
                    let on_right = self.measure_local(rhs)? == Some(p);
                    let literal = self.measure_literal(if on_left { rhs } else { lhs })?;
                    let strict = on_left && op == BinOp::Gt || on_right && op == BinOp::Lt;
                    let inclusive = on_left && op == BinOp::Ge || on_right && op == BinOp::Le;
                    let excludes_zero = if then == child {
                        strict && literal.is_some() || inclusive && literal.is_some_and(|k| k >= 1)
                            || op == BinOp::Ne && literal == Some(0)
                    } else {
                        op == BinOp::Eq && literal == Some(0)
                    };
                    if (on_left || on_right) && excludes_zero {
                        if let Some((_, args)) = self.last_callee(cond)
                            && !self.operator_settled_builtin(cond, args)?
                        {
                            return Ok(false);
                        }
                        return Ok(true);
                    }
                }
            }
            child = parent;
        }
        Err(CheckError::Limit(crate::error::Limit::Steps).into())
    }

    fn check_integer_op(
        &mut self, e: ExprId, op: CheckedArithOp, lhs: Option<ExprId>, rhs: ExprId,
        facts: &[Option<IntInterval>], parents: &[Parent], descent: &mut Vec<StrictDecrease>,
    ) -> Result<Option<IntInterval>, Stop> {
        if let Some((_, args)) = self.last_callee(e) {
            if !self.operator_settled_builtin(e, args)? {
                return Ok(None);
            }
        }
        let right = self.checked_expr_ty(rhs)?;
        // Unary negation is subtraction from a zero of the operand's type.
        let left = if let Some(id) = lhs { self.checked_expr_ty(id)? } else { right };
        let Some(kind) = self.arithmetic_kind(left) else { return Ok(None) };
        let Some(right_kind) = self.arithmetic_kind(right) else { return Ok(None) };
        // A shift count can have a different width and signedness from its input.
        let target = self.target_ptr_bits;
        if lhs.is_none() {
            if !kind.is_signed() { return Ok(None) }
            // -128i8 is one literal, not a subtraction with an out-of-range
            // operand. Its value still feeds subsequent arithmetic, e.g. -(-128i8).
            let min = if kind == IntKind::Isize && target != Some(TargetPtrBits::Bits64) {
                IntKind::I32.min_i128()
            } else {
                kind.min_i128()
            };
            let literal = self.unparen(rhs)?;
            if matches!(self.body.expr(literal)?, Expr::Lit(Lit::Int(_)))
                && self.body.call_arg_int(literal) == Some(min.unsigned_abs())
            {
                return Ok(Some(IntInterval::signed(min, min)));
            }
        }
        let interval = |id: ExprId, k: IntKind| facts.get(id.ix()).copied().flatten()
            .unwrap_or_else(|| k.full_interval_for_target(target));
        let right_range = interval(rhs, right_kind);
        let mut buf = [IntInterval::unsigned(0, 0); MAX_INTERVALS];
        let mut place = None;
        let mut ranges: &[IntInterval] = &[];
        if matches!(self.body.expr(e)?, Expr::AssignOp { .. })
            && let TyView::Pat(base, _) = self.view(left)
        {
            place = Some(base);
            ranges = self.arithmetic_ranges(left, kind, &mut buf)?;
        }
        // A hull is sound for reads, but would admit writes into a union's gaps.
        // Keep the proof only if every constituent operation succeeds.
        let prove = |input| prove_no_overflow_for_expr(e.0, op, kind, target, input, right_range);
        let contained = |out: IntInterval| ranges.iter().any(|r| r.contains(out.lo) && r.contains(out.hi));
        let mut input = lhs.map_or(IntInterval::signed(0, 0), |id| interval(id, kind));
        // A successful checked subtraction strictly decreases even when the
        // check may trap. Division and shifts additionally need a positive
        // dividend, since zero is a fixed point of both operations.
        if !kind.is_signed() && matches!(self.body.expr(e)?, Expr::Binary { .. })
            && matches!(op, CheckedArithOp::Sub | CheckedArithOp::Div | CheckedArithOp::Shr)
            && let Some(id) = lhs && let Some(p) = self.measure_local(id)?
            && let Some(k) = self.measure_literal(rhs)?
            && k > 0 && k <= right_kind.max_u128()
        {
            let zero = IntVal::from(0_u128);
            if input.lo == zero && input.hi > zero && self.guarded_nonzero(e, p, parents)? {
                input.lo = IntVal::from(1_u128);
            }
            if op == CheckedArithOp::Sub || input.lo > zero && (
                op == CheckedArithOp::Div && k >= 2
                || op == CheckedArithOp::Shr && k < u128::from(kind.bit_width())
            ) {
                with alloc = self.alloc { descent.try_push(StrictDecrease { expr: e, local: p }) }.map_err(|r| table_alloc(r.why))?;
            }
        }
        let result = match prove(ranges.first().copied().unwrap_or(input)) {
            Ok((token, out)) if ranges.len() > 1 => {
                let malformed = CheckError::Malformed(Malformed::Expr(e));
                let mut proofs = [token; MAX_INTERVALS];
                let proofs = proofs.get_mut(..ranges.len()).ok_or(malformed)?;
                let mut rest = proofs.iter_mut().zip(ranges).skip(1);
                let outputs = rest.try_fold((out, contained(out)), |(acc, fits), (proof, &arm)| {
                    let (next, value) = prove(arm)?;
                    *proof = next;
                    Ok((hull(acc, value), fits && contained(value)))
                });
                match outputs {
                    Ok((values, fits)) => {
                        let combined = ProvenNoOverflowToken::combine_union(proofs).ok_or(malformed)?;
                        Ok((combined, values, fits))
                    }
                    Err(witness) => Err(witness),
                }
            }
            Ok((token, out)) => Ok((token, out, contained(out))),
            Err(witness) => Err(witness),
        };
        let (entry, out, fits) = match result {
            Ok((token, out, fits)) => (Some(CheckedArithEntry::proven(token)), Some(out), fits),
            Err(witness) => {
                with alloc = self.alloc {
                    self.arith_report.value_mut().witnesses.try_push((e, ArithmeticWitness::Overflow(witness)))
                }.map_err(|r| table_alloc(r.why))?;
                if self.arith_policy == CheckedArithPolicy::DenyUnproved {
                    self.diag(DiagCode::UnprovedIntArithOverflow, At::Expr(e), About::Types {
                        expected: None, found: left, name: Some(Name::of(op.symbol())),
                    });
                }
                (CheckedArithEntry::checked_by_default(e.0, op, kind), None, false)
            }
        };
        if let Some(entry) = entry {
            with alloc = self.alloc { self.arith_report.value_mut().table.try_push(entry) }
                .map_err(|error| match error {
                    CheckedArithInsertError::Alloc(cause) => table_alloc(cause),
                    CheckedArithInsertError::TargetMismatch => CheckError::Malformed(Malformed::Expr(e)),
                })?;
        }
        if let Some(base) = place && !fits {
            self.diag(DiagCode::PatternNotBase, At::Expr(e), About::types(left, base));
        }
        Ok(out)
    }

    pub(super) fn check_checked_integer_arithmetic(&mut self, descent: &mut Vec<StrictDecrease>) -> Result<(), Stop> {
        let table = CheckedArithTable::new_for_target(self.target_ptr_bits);
        blaze_own::replace_linear(&mut self.arith_report.value_mut().table, table).drop_with(self.alloc);
        if self.expr_buckets.has(ExprArchetype::Binary) || self.expr_buckets.has(ExprArchetype::AssignOp)
            || self.expr_buckets.has(ExprArchetype::Unary)
        {
            self.check_integer_operators(descent)?;
        }
        Ok(())
    }

    /// The effect pass visits each resolved call once to record explicit witnesses,
    /// including in bodies that do not track effect rows.
    pub(super) fn is_trapping_integer_call(&mut self, site: super::named_args::CallSite) -> Result<bool, Stop> {
        use crate::portable::PNode;
        let e = site.call;
        if !self.reached.get(e.ix()).copied().ok_or(CheckError::Malformed(Malformed::Expr(e)))? {
            return Ok(false);
        }
        let expr = self.body.expr(e)?;
        let spelling = if let Expr::MethodCall { name, .. } = expr {
            if !is_trapping_explicit_method_name(name) { return Ok(false) }
            Some(name)
        } else if let Expr::Call { .. } = expr {
            None
        } else {
            return Ok(false);
        };
        let Some(parent) = self.reads.assoc_parent(site.callee)? else { return Ok(false) };
        let name = parent.name;
        if !matches!(parent.kind, crate::world::AssocKind::Fn { self_param: true })
            || !spelling.map_or_else(|| is_trapping_explicit_method_name(name), |n| n == name)
        {
            return Ok(false);
        }
        let Some(header) = self.reads.impl_header(parent.container)? else { return Ok(false) };
        if header.trait_.is_some() { return Ok(false) }
        // Autoderef can resolve a wrapper's call to an inherent integer method.
        let owner = header.types.node(header.self_ty)?;
        let base = if let PNode::Pat(t, _) = owner { header.types.node(t)? } else { owner };
        let kind = if let PNode::Int(i) = base {
            Self::integer_kind(TyView::Int(i))
        } else if let PNode::Uint(u) = base {
            Self::integer_kind(TyView::Uint(u))
        } else {
            None
        };
        let Some(kind) = kind else { return Ok(false) };
        with alloc = self.alloc {
            self.arith_report.value_mut().witnesses.try_push((e, ArithmeticWitness::Explicit { name, kind }))
        }.map_err(|r| table_alloc(r.why))?;
        Ok(true)
    }

    fn check_integer_operators(&mut self, descent: &mut Vec<StrictDecrease>) -> Result<(), Stop> {
        let body = self.body;
        let mut parents = crate::scratch_vec(self.alloc);
        self.index_guard_parents(&mut parents)?;
        let mut initializers = crate::scratch_vec::<Option<ExprId>>(self.alloc);
        with alloc = self.alloc { initializers.try_resize(body.pats.len(), None) }.map_err(table_alloc)?;
        for &stmt in body.stmts {
            if let Stmt::Let { pat, init: Some(init), .. } = stmt
                && let Pat::Bind { ann, sub: None, .. } = body.pat(pat)?
                && !ann.mutable && ann.by_ref.is_none()
            {
                *initializers.get_mut(pat.ix()).ok_or(CheckError::Malformed(Malformed::Pat(pat)))? = Some(init);
            }
        }
        let mut facts = crate::scratch_vec::<Option<IntInterval>>(self.alloc);
        with alloc = self.alloc { facts.try_reserve(body.exprs.len()) }.map_err(table_alloc)?;
        for (i, &expr) in body.exprs.iter().enumerate() {
            let e = ExprId(crate::table_index(i)?);
            if !self.reached.get(i).copied().ok_or(CheckError::Malformed(Malformed::Expr(e)))? {
                with alloc = self.alloc { facts.try_push(None) }.map_err(|r| table_alloc(r.why))?;
                continue;
            }
            let known = |id: ExprId| facts.get(id.ix()).copied().flatten();
            // Only operator nodes can require implicit checks. Method calls,
            // including AIR's explicit overflow families, retain their own semantics.
            let mut range = None;
            if let Expr::Binary { op, lhs, rhs } | Expr::AssignOp { op, lhs, rhs } = expr {
                if let Some(op) = operation(op) {
                    range = self.check_integer_op(e, op, Some(lhs), rhs, facts.as_slice(), &parents, descent)?;
                }
            } else if let Expr::Unary { op: UnOp::Neg, operand } = expr {
                range = self.check_integer_op(e, CheckedArithOp::Sub, None, operand, facts.as_slice(), &parents, descent)?;
            } else {
                let ty = self.checked_expr_ty(e)?;
                if let Some(kind) = self.arithmetic_kind(ty) {
                    range = self.arithmetic_refinement(ty, kind)?;
                    if let Expr::Local(pat) = expr {
                        let local = self.checked_local_ty(pat)?;
                        if range.is_none() {
                            range = self.arithmetic_refinement(local, kind)?;
                        }
                        if let Some(&Some(init)) = initializers.get(pat.ix()) {
                            range = known(init).or(range);
                        }
                    } else if let Expr::Paren(inner) = expr {
                        range = known(inner).or(range);
                    } else if let Expr::Lit(Lit::Int(_)) = expr {
                        if let Some(v) = body.call_arg_int(e).filter(|v| *v <= kind.max_u128()) {
                            range = Some(IntInterval::unsigned(v, v));
                        }
                    }
                }
            }
            with alloc = self.alloc { facts.try_push(range) }.map_err(|r| table_alloc(r.why))?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::{ArithmeticWitness, CheckedArithPolicy, CheckedArithReport, operation};
    use blaze_air::checked_arith::{
        ArithOverflowMode, CheckedArithOp, IntInterval, IntKind, OverflowReason, TargetPtrBits,
        UNPROVED_ARITH_PANIC_WITNESS, is_explicit_overflow_method,
    };
    use blaze_own::DropWith;
    use blaze_ty::effect_ty::{EffectRow, EffectSet};
    use crate::fixture::{Bb, Fx};
    use crate::portable::PNode;
    use crate::{
        ArithmeticCheckError, Because, BinOp, CheckError, Checked, DiagCode, Expr, ExprId, InferCtx,
        IntTy, ItemKey, Malformed, Node, UintTy, UnOp, world::Needs,
    };

    fn overflows(report: &CheckedArithReport) -> impl Iterator<Item = (ExprId, blaze_air::checked_arith::OverflowWitness)> + '_ {
        report.witnesses.iter().filter_map(|&(id, witness)| match witness {
            ArithmeticWitness::Overflow(w) => Some((id, w)),
            ArithmeticWitness::Explicit { .. } => None,
        })
    }

    fn inspect(
        world: &Fx, b: &Bb, owner: ItemKey, root: ExprId, policy: CheckedArithPolicy,
        verify: impl FnOnce(&Checked<'_>, &CheckedArithReport),
    ) -> Result<(), CheckError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut cx = InferCtx::analysis_in(alloc);
        let (checked, report) = crate::check_with_checked_arith(
            &b.view(owner, root), world, &mut cx, &Needs::new_in(alloc), policy, alloc,
        ).map_err(|err| match err {
            ArithmeticCheckError::Check(cause) => cause,
            ArithmeticCheckError::Need(_) => CheckError::Malformed(Malformed::HoleInAnswer),
        })?;
        let report = crate::zir::Guarded::new(report, alloc);
        verify(&checked, &report);
        Ok(())
    }

    fn safe_body() -> Bb {
        let mut b = Bb::new();
        b.blaze_edition(Some(edition::BlazeEdition::Blaze2026_11));
        b
    }

    #[test]
    fn digits_without_metadata_accepts_runtime_checks_and_retries_missing_signatures() -> Result<(), CheckError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut fx = Fx::new();
        let i32_ty = fx.ty(PNode::Int(IntTy::I32));
        let digits = fx.func("digits", 0, &[i32_ty, i32_ty], i32_ty, [].into());
        let caller = fx.func("caller", 0, &[], i32_ty, [].into());
        fx.set_effect_row(digits, EffectRow::concrete(EffectSet::PANIC));
        fx.set_effect_row(caller, EffectRow::concrete(EffectSet::PANIC));
        fx.finish();

        let mut b = safe_body();
        let a = b.param("a");
        let second = b.param("b");
        let lhs = b.local(a);
        let rhs = b.int_valued(None, 10);
        let product = b.e(Expr::Binary { op: BinOp::Mul, lhs, rhs });
        let rhs = b.local(second);
        let sum = b.e(Expr::Binary { op: BinOp::Add, lhs: product, rhs });
        inspect(&fx, &b, digits, sum, CheckedArithPolicy::RecordAndWitness, |checked, report| {
            assert!(checked.diags.is_empty(), "{:?}", checked.diags);
            assert!(report.witnesses.iter().map(|(e, _)| *e).eq([product, sum]));
        })?;

        let mut b = safe_body();
        let path = b.path(&["digits"]);
        let a = b.int_valued(None, 4);
        let second = b.int_valued(None, 2);
        let root = b.call(path, &[a, second]);
        let body = b.view(caller, root);
        let missing = crate::Question::FnSig(digits);
        fx.withhold(missing);
        let mut cx = InferCtx::analysis_in(alloc);
        let needs = match crate::check_with_checked_arith(
            &body, &fx, &mut cx, &Needs::new_in(alloc), CheckedArithPolicy::RecordAndWitness, alloc,
        ) {
            Err(ArithmeticCheckError::Need(needs)) => needs,
            Err(ArithmeticCheckError::Check(error)) => return Err(error),
            Ok((_, report)) => {
                report.drop_with(alloc);
                return Err(CheckError::Malformed(Malformed::HoleInAnswer));
            }
        };
        assert!(needs.missing.contains(&missing));
        fx.clear_withheld();
        let mut cx = InferCtx::analysis_in(alloc);
        let crate::Outcome::Done(checked) = crate::check(&body, &fx, &mut cx, &needs, alloc)? else {
            return Err(CheckError::Malformed(Malformed::HoleInAnswer));
        };
        // Without parameter names, both i32 arguments remain positional on retry.
        assert!(checked.diags.is_empty(), "{:?}", checked.diags);
        Ok(())
    }

    #[test]
    fn integer_const_set_does_not_consume_range_slots() -> Result<(), CheckError> {
        let mut fx = Fx::new();
        let base = fx.u32();
        let mut members = [0_u128; 33];
        for (slot, digest) in members.iter_mut().zip(1_u128..) {
            *slot = digest;
        }
        let set = fx.t.pattern_const_set(base, &members)?;
        let owner = fx.func("f", 0, &[set], base, [].into());
        fx.finish();
        let mut b = safe_body();
        let p = b.param("x");
        let x = b.local(p);
        let stmt = b.semi(x);
        // A binary expression triggers interval collection for the whole body.
        let lhs = b.int_valued(Some(crate::body::IntSuffix::Uint(UintTy::U32)), 1);
        let rhs = b.int_valued(None, 2);
        let sum = b.e(Expr::Binary { op: BinOp::Add, lhs, rhs });
        let root = b.block(&[stmt], Some(sum));
        inspect(&fx, &b, owner, root, CheckedArithPolicy::RecordAndWitness, |c, r| {
            assert!(c.diags.is_empty(), "{:?}", c.diags);
            assert!(r.table.lookup(sum.0).is_some_and(|entry| entry.proven_no_overflow()));
        })
    }

    #[test]
    fn refinements_feed_arithmetic_and_immutable_lets() -> Result<(), CheckError> {
        let mut fx = Fx::new();
        let base = fx.u32();
        let small = fx.t.pattern(base, base, 32, &[(0, 100)])?;
        let step = fx.t.pattern(base, base, 32, &[(1, 10)])?;
        let owner = fx.func("sum", 0, &[small, step], base, [].into());
        fx.finish();
        let mut b = safe_body();
        let a = b.param("a");
        let n = b.param("n");
        let lhs = b.local(a);
        let rhs = b.local(n);
        let add = b.e(Expr::Binary { op: BinOp::Add, lhs, rhs });
        let tmp = b.bind("tmp");
        let stmt = b.let_(tmp, None, add);
        let lhs = b.local(tmp);
        let rhs = b.int_valued(None, 2);
        let mul = b.e(Expr::Binary { op: BinOp::Mul, lhs, rhs });
        let root = b.block(&[stmt], Some(mul));
        inspect(&fx, &b, owner, root, CheckedArithPolicy::RecordAndWitness, |c, r| {
            assert!(c.diags.is_empty(), "{:?}", c.diags);
            assert!(r.witnesses.is_empty());
            assert!(!r.table.requires_panic_effect());
            for id in [add, mul] {
                assert!(r.table.lookup(id.0).is_some_and(|entry|
                    entry.mode() == ArithOverflowMode::ProvenNoOverflow && entry.proven_no_overflow()
                    && !entry.traps_in_all_builds() && !entry.requires_panic_effect()));
            }
        })
    }

    #[test]
    fn unproved_add_in_pure_body_reports_one_effect_witness() -> Result<(), CheckError> {
        let mut fx = Fx::new();
        let base = fx.u32();
        let owner = fx.func("increment", 0, &[base], base, [].into());
        fx.finish();
        let mut b = safe_body();
        let p = b.param("n");
        let lhs = b.local(p);
        let rhs = b.int_valued(None, 1);
        let add = b.e(Expr::Binary { op: BinOp::Add, lhs, rhs });
        inspect(&fx, &b, owner, add, CheckedArithPolicy::RecordAndWitness, |checked, report| {
            assert_eq!(checked.diags.len(), 1, "{:?}", checked.diags);
            assert!(checked.diags.iter().all(|d| {
                d.node == Some(Node::Expr(add)) && d.code == DiagCode::EffectRowViolation
                    && d.because == Some(Because::Reference {
                        rule: "checked-arith-panic", says: UNPROVED_ARITH_PANIC_WITNESS,
                    })
            }));
            assert!(report.table.lookup(add.0).is_some_and(|e|
                e.mode() == ArithOverflowMode::CheckedByDefault && e.traps_in_all_builds()
                    && e.requires_panic_effect()));
        })
    }

    #[test]
    fn explicit_integer_calls_charge_only_trapping_methods() -> Result<(), CheckError> {
        let mut fx = Fx::new();
        let uint = fx.u32();
        let param = fx.param(0);
        let (option, _) = fx.enum_("Option", 1, &[("None", &[]), ("Some", &[param])]);
        let checked = fx.adt(option, &[uint]);
        let imp = fx.imp("Unsigned", 0, uint, None, &[], [].into());
        let methods = [
            ("wrapping_div", uint, true), ("strict_mul", uint, true),
            ("wrapping_add", uint, false), ("saturating_add", uint, false),
            ("checked_add", checked, false), ("checked_div", checked, false),
        ];
        for (name, output, _) in methods {
            let method = fx.impl_fn(imp, name, true, &[uint, uint], output);
            if name == "strict_mul" {
                fx.set_effect_row(method, EffectRow::concrete(EffectSet::PANIC));
            }
        }
        let pure = fx.func("pure", 0, &[uint, uint], uint, [].into());
        let optional = fx.func("optional", 0, &[uint, uint], checked, [].into());
        let trapping = fx.func("trapping", 0, &[uint, uint], uint, [].into());
        fx.set_effect_row(trapping, EffectRow::concrete(EffectSet::PANIC));
        fx.finish();
        for (name, output, traps) in methods {
            for ufcs in [false, true] {
                let mut b = safe_body();
                let x = b.param("x");
                let y = b.param("y");
                let lhs = b.local(x);
                let rhs = b.local(y);
                let call = if ufcs {
                    let ty = b.ty(PNode::Uint(UintTy::U32));
                    let callee = b.qpath(ty, &[name]);
                    b.call(callee, &[lhs, rhs])
                } else {
                    b.method(lhs, name, &[rhs])
                };
                let owner = if output == checked { optional } else { pure };
                inspect(&fx, &b, owner, call, CheckedArithPolicy::RecordAndWitness, |c, report| {
                    assert_eq!(report.witnesses.len(), usize::from(traps));
                    assert!(report.table.lookup(call.0).is_none());
                    assert_eq!(c.diags.len(), usize::from(traps), "{name} ufcs={ufcs} {:?}", c.diags);
                    assert!(c.diags.iter().all(|d| d.node == Some(Node::Expr(call))
                        && d.code == DiagCode::EffectRowViolation
                        && d.because == Some(Because::Reference {
                            rule: "checked-arith-panic", says: UNPROVED_ARITH_PANIC_WITNESS,
                        })));
                })?;
                if traps {
                    inspect(&fx, &b, trapping, call, CheckedArithPolicy::RecordAndWitness, |c, _| {
                        assert!(c.diags.is_empty(), "{name} ufcs={ufcs} {:?}", c.diags);
                    })?;
                }
            }
        }
        Ok(())
    }

    #[test]
    fn autoderef_to_wrapping_div_requires_panic() -> Result<(), CheckError> {
        use crate::ids::{LangItem, Mutbl, Name};
        let mut fx = Fx::new();
        let uint = fx.u32();
        let wrapper = fx.strukt("Wrapper", 0, &[("value", uint)]);
        let wrapper = fx.adt(wrapper, &[]);
        let deref = fx.tr("Deref", 1, [].into(), &["Target"]);
        fx.lang(LangItem::Deref, deref);
        let self_ty = fx.param(0);
        let self_ref = fx.r(Mutbl::Not, self_ty);
        let target = fx.alias(deref, "Target", &[self_ty]);
        let target_ref = fx.r(Mutbl::Not, target);
        fx.trait_fn(deref, "deref", true, &[self_ref], target_ref);
        fx.imp("wrapper_deref", 0, wrapper, Some((deref, &[])), &[("Target", uint)], [].into());
        let imp = fx.imp("Unsigned", 0, uint, None, &[], [].into());
        fx.impl_fn(imp, "wrapping_div", true, &[uint, uint], uint);
        let pure = fx.func("pure", 0, &[wrapper], uint, [].into());
        let trapping = fx.func("trapping", 0, &[wrapper], uint, [].into());
        fx.set_effect_row(trapping, EffectRow::concrete(EffectSet::PANIC));
        fx.finish();

        let mut b = safe_body();
        let param = b.param("wrapper");
        let receiver = b.local(param);
        let zero = b.int_valued(None, 0);
        let call = b.method(receiver, "wrapping_div", &[zero]);
        inspect(&fx, &b, pure, call, CheckedArithPolicy::RecordAndWitness, |c, report| {
            assert!(report.witnesses.iter().copied().eq([(call, ArithmeticWitness::Explicit {
                name: Name::of("wrapping_div"), kind: IntKind::U32,
            })]));
            assert_eq!(c.diags.len(), 1, "{:?}", c.diags);
            assert!(c.diags.iter().all(|d| d.node == Some(Node::Expr(call))
                && d.code == DiagCode::EffectRowViolation
                && d.because == Some(Because::Reference {
                    rule: "checked-arith-panic", says: UNPROVED_ARITH_PANIC_WITNESS,
                })));
        })?;
        inspect(&fx, &b, trapping, call, CheckedArithPolicy::RecordAndWitness, |c, _| {
            assert!(c.diags.is_empty(), "{:?}", c.diags);
        })
    }

    #[test]
    fn wrapping_div_and_denied_add_report_once_per_site() -> Result<(), CheckError> {
        for row in [EffectRow::PURE, EffectRow::concrete(EffectSet::PANIC)] {
            let mut fx = Fx::new();
            let uint = fx.u32();
            let imp = fx.imp("Unsigned", 0, uint, None, &[], [].into());
            let div = fx.impl_fn(imp, "wrapping_div", true, &[uint, uint], uint);
            fx.set_effect_row(div, row);
            let pure = fx.func("pure", 0, &[uint, uint], uint, [].into());
            fx.finish();
            for ufcs in [false, true] {
                let mut b = safe_body();
                let x = b.param("x");
                let y = b.param("y");
                let lhs = b.local(x);
                let rhs = b.local(y);
                let call = if ufcs {
                    let ty = b.ty(PNode::Uint(UintTy::U32));
                    let callee = b.qpath(ty, &["wrapping_div"]);
                    b.call(callee, &[lhs, rhs])
                } else {
                    b.method(lhs, "wrapping_div", &[rhs])
                };
                let rhs = b.int_valued(None, 1);
                let add = b.e(Expr::Binary { op: BinOp::Add, lhs: call, rhs });
                inspect(&fx, &b, pure, add, CheckedArithPolicy::DenyUnproved, |c, report| {
                    assert_eq!(report.witnesses.len(), 2);
                    assert_eq!(c.diags.len(), 2, "row={row:?} ufcs={ufcs} {:?}", c.diags);
                    assert!(c.diags.iter().any(|d| d.node == Some(Node::Expr(add))
                        && d.code == DiagCode::UnprovedIntArithOverflow));
                    assert!(c.diags.iter().any(|d| d.node == Some(Node::Expr(call))
                        && d.code == DiagCode::EffectRowViolation
                        && d.because == Some(Because::Reference {
                            rule: "checked-arith-panic", says: UNPROVED_ARITH_PANIC_WITNESS,
                        })));
                })?;
            }
        }
        Ok(())
    }

    #[test]
    fn closure_arithmetic_charges_only_the_invocation() -> Result<(), CheckError> {
        let mut fx = Fx::new();
        let base = fx.u32();
        let unit = fx.unit();
        let pure = fx.func("pure", 0, &[base], unit, [].into());
        let trapping = fx.func("trapping", 0, &[base], unit, [].into());
        fx.set_effect_row(trapping, EffectRow::concrete(EffectSet::PANIC));
        fx.finish();
        for (owner, invoked) in [(pure, false), (pure, true), (trapping, true)] {
            let mut b = safe_body();
            let p = b.param("n");
            let lhs = b.local(p);
            let rhs = b.int_valued(None, 1);
            let sum = b.e(Expr::Binary { op: BinOp::Add, lhs, rhs });
            let closure = b.closure(&[], sum);
            let cb = b.bind("cb");
            let binding = b.let_(cb, None, closure);
            let call = invoked.then(|| {
                let callee = b.local(cb);
                b.call(callee, &[])
            });
            let root = if let Some(id) = call {
                let stmt = b.semi(id);
                b.block(&[binding, stmt], None)
            } else {
                b.block(&[binding], None)
            };
            inspect(&fx, &b, owner, root, CheckedArithPolicy::RecordAndWitness, |checked, report| {
                assert!(report.table.requires_panic_effect());
                assert_eq!(checked.diags.len(), usize::from(invoked && owner == pure), "{:?}", checked.diags);
                assert!(checked.diags.iter().all(|d| d.code == DiagCode::EffectRowViolation
                    && d.node == call.map(Node::Expr)));
            })?;
        }
        Ok(())
    }

    #[test]
    fn checked_by_default_and_optional_denial_share_the_same_witness() -> Result<(), CheckError> {
        let mut fx = Fx::new();
        let base = fx.u32();
        let step = fx.t.pattern(base, base, 32, &[(1, 10)])?;
        let owner = fx.func("sum", 0, &[base, step], base, [].into());
        fx.set_effect_row(owner, EffectRow::concrete(EffectSet::PANIC));
        fx.finish();
        let mut b = safe_body();
        let a = b.param("a");
        let n = b.param("n");
        let lhs = b.local(a);
        let rhs = b.local(n);
        let root = b.e(Expr::Binary { op: BinOp::Add, lhs, rhs });
        for policy in [CheckedArithPolicy::RecordAndWitness, CheckedArithPolicy::DenyUnproved] {
            inspect(&fx, &b, owner, root, policy, |c, r| {
                assert_eq!(c.diags.len(), usize::from(policy == CheckedArithPolicy::DenyUnproved));
                assert!(c.diags.iter().all(|d| d.code == DiagCode::UnprovedIntArithOverflow));
                assert!(r.table.lookup(root.0).is_some_and(|entry|
                    entry.mode() == ArithOverflowMode::CheckedByDefault && !entry.proven_no_overflow()
                    && entry.traps_in_all_builds() && entry.requires_panic_effect()));
                let [(id, ArithmeticWitness::Overflow(witness))] = r.witnesses.as_slice() else { panic!("expected one witness") };
                assert_eq!(*id, root);
                assert_eq!(std::format!("{witness}"),
                    "lhs in 0..=u32::MAX, rhs in 1..=10 -> sum may overflow u32::MAX");
            })?;
        }
        Ok(())
    }

    #[test]
    fn all_binary_and_compound_operators_and_edition_gate() -> Result<(), CheckError> {
        let mut fx = Fx::new();
        let base = fx.u32();
        let unit = fx.unit();
        let owner = fx.func("update", 0, &[base, base], unit, [].into());
        fx.set_effect_row(owner, EffectRow::concrete(EffectSet::PANIC));
        fx.finish();
        let mut b = safe_body();
        let a = b.param_mut("a");
        let n = b.param("n");
        let mut stmts = std::vec::Vec::new();
        let mut sites = std::vec::Vec::new();
        for op in [BinOp::Add, BinOp::Sub, BinOp::Mul, BinOp::Div, BinOp::Rem, BinOp::Shl, BinOp::Shr] {
            let lhs = b.local(a);
            let rhs = b.local(n);
            let binary = b.e(Expr::Binary { op, lhs, rhs });
            stmts.push(b.semi(binary));
            let lhs = b.local(a);
            let rhs = b.local(n);
            let assign = b.e(Expr::AssignOp { op, lhs, rhs });
            stmts.push(b.semi(assign));
            sites.push((op, binary, assign));
        }
        let root = b.block(&stmts, None);
        inspect(&fx, &b, owner, root, CheckedArithPolicy::RecordAndWitness, |c, r| {
            assert!(c.diags.is_empty(), "{:?}", c.diags);
            assert_eq!(r.witnesses.len(), 2 * sites.len());
            for &(op, binary, assign) in &sites {
                for e in [binary, assign] {
                    assert_eq!(r.table.lookup(e.0).map(|row| row.op()), operation(op));
                }
            }
        })?;
        b.blaze_edition(None);
        inspect(&fx, &b, owner, root, CheckedArithPolicy::DenyUnproved, |c, r| {
            assert!(c.diags.is_empty(), "{:?}", c.diags);
            assert!(r.witnesses.is_empty());
            for &(_, binary, assign) in &sites {
                assert!(r.table.lookup(binary.0).is_none() && r.table.lookup(assign.0).is_none());
            }
        })
    }

    #[test]
    fn portable_usize_proof_requires_32_bit_safety() -> Result<(), CheckError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut fx = Fx::new();
        let base = fx.ty(PNode::Uint(UintTy::Usize));
        let max = u128::from(u32::MAX);
        let bound = fx.t.pattern(base, base, 64, &[(max, max)])?;
        let owner = fx.func("increment", 0, &[bound], base, [].into());
        fx.set_effect_row(owner, EffectRow::concrete(EffectSet::PANIC));
        fx.finish();
        let mut b = safe_body();
        let x = b.param("x");
        let lhs = b.local(x);
        let rhs = b.int_valued(None, 1);
        let root = b.e(Expr::Binary { op: BinOp::Add, lhs, rhs });
        for target in [None, Some(TargetPtrBits::Bits32), Some(TargetPtrBits::Bits64)] {
            let mut cx = InferCtx::analysis_in(alloc);
            let extras = crate::CheckExtras {
                target_ptr_bits: target, collect_arith: true, ..crate::CheckExtras::default()
            };
            let (outcome, report) = crate::check_with_extras(
                &b.view(owner, root), &fx, &mut cx, &Needs::new_in(alloc), extras, alloc,
            )?;
            let report = crate::zir::Guarded::new(report, alloc);
            let crate::Outcome::Done(checked) = outcome else {
                return Err(CheckError::Malformed(Malformed::HoleInAnswer));
            };
            assert!(checked.diags.is_empty(), "{:?}", checked.diags);
            let proven = report.arith_report.table.lookup(root.0).map(|entry| entry.proven_no_overflow());
            assert_eq!(proven, Some(target == Some(TargetPtrBits::Bits64)));
        }
        Ok(())
    }

    #[test]
    fn exact_width_arithmetic_is_never_skipped() -> Result<(), CheckError> {
        let Some(i12) = IntTy::bits(12) else { return Err(CheckError::Malformed(Malformed::HoleInAnswer)) };
        let Some(u24) = UintTy::bits(24) else { return Err(CheckError::Malformed(Malformed::HoleInAnswer)) };
        for (ty, kind) in [(PNode::Int(i12), IntKind::SignedBits(12)), (PNode::Uint(u24), IntKind::UnsignedBits(24))] {
            let mut fx = Fx::new();
            let base = fx.ty(ty);
            let owner = fx.func("add", 0, &[base, base], base, [].into());
            fx.set_effect_row(owner, EffectRow::concrete(EffectSet::PANIC));
            fx.finish();
            let mut b = safe_body();
            let a = b.param("a");
            let n = b.param("n");
            let lhs = b.local(a);
            let rhs = b.local(n);
            let root = b.e(Expr::Binary { op: BinOp::Add, lhs, rhs });
            inspect(&fx, &b, owner, root, CheckedArithPolicy::RecordAndWitness, |c, r| {
                assert!(c.diags.is_empty(), "{:?}", c.diags);
                assert_eq!(r.table.lookup(root.0).map(|entry| entry.int_kind()), Some(kind));
                assert!(r.witnesses.iter().map(|(id, _)| *id).eq([root]));
            })?;
        }
        Ok(())
    }

    #[test]
    fn compound_write_preserves_single_ranges_and_unions() -> Result<(), CheckError> {
        for ranges in [[(0, 100)].as_slice(), [(1, 2), (5, 6)].as_slice()] {
            let mut fx = Fx::new();
            let base = fx.u32();
            let bounded = fx.t.pattern(base, base, 32, ranges)?;
            let unit = fx.unit();
            let owner = fx.func("increment", 0, &[bounded], unit, [].into());
            fx.finish();
            for n in [0, 1] {
                let mut b = safe_body();
                let p = b.param_mut("n");
                let lhs = b.local(p);
                let rhs = b.int_valued(None, n);
                let root = b.e(Expr::AssignOp { op: BinOp::Add, lhs, rhs });
                inspect(&fx, &b, owner, root, CheckedArithPolicy::DenyUnproved, |c, r| {
                    assert!(r.table.lookup(root.0).is_some_and(|entry| entry.proven_no_overflow()));
                    assert_eq!(c.diags.len(), usize::from(n == 1));
                    assert!(c.diags.iter().all(|d| d.code == DiagCode::PatternNotBase));
                })?;
            }
        }
        Ok(())
    }

    #[test]
    fn signed_compound_division_can_cross_zero_but_not_a_gap() -> Result<(), CheckError> {
        for (ranges, fits) in [
            ([(128, 127)].as_slice(), true),
            ([(128, 255), (1, 127)].as_slice(), false),
        ] {
            let mut fx = Fx::new();
            let base = fx.ty(PNode::Int(IntTy::I8));
            let bounded = fx.t.pattern(base, base, 8, ranges)?;
            let unit = fx.unit();
            let owner = fx.func("halve", 0, &[bounded], unit, [].into());
            fx.finish();
            let mut b = safe_body();
            let p = b.param_mut("x");
            let lhs = b.local(p);
            let rhs = b.int_valued(None, 2);
            let root = b.e(Expr::AssignOp { op: BinOp::Div, lhs, rhs });
            inspect(&fx, &b, owner, root, CheckedArithPolicy::DenyUnproved, |c, r| {
                assert!(r.table.lookup(root.0).is_some_and(|entry| entry.proven_no_overflow()));
                assert_eq!(c.diags.len(), usize::from(!fits), "{:?}", c.diags);
                assert!(c.diags.iter().all(|d| d.code == DiagCode::PatternNotBase));
            })?;
        }
        Ok(())
    }

    #[test]
    fn overflow_on_second_union_arm_prevents_a_proven_write() -> Result<(), CheckError> {
        let mut fx = Fx::new();
        let base = fx.u32();
        let max = u128::from(u32::MAX);
        let bounded = fx.t.pattern(base, base, 32, &[(1, 2), (max, max)])?;
        let unit = fx.unit();
        let owner = fx.func("increment", 0, &[bounded], unit, [].into());
        fx.finish();
        let mut b = safe_body();
        let x = b.param_mut("x");
        let lhs = b.local(x);
        let rhs = b.int_valued(None, 1);
        let root = b.e(Expr::AssignOp { op: BinOp::Add, lhs, rhs });
        inspect(&fx, &b, owner, root, CheckedArithPolicy::DenyUnproved, |c, r| {
            assert!(c.diags.iter().any(|d| d.code == DiagCode::UnprovedIntArithOverflow));
            assert_eq!(r.table.lookup(root.0).map(|entry| entry.mode()), Some(ArithOverflowMode::CheckedByDefault));
            assert!(overflows(r).map(|(id, w)| (id, w.lhs)).eq([(root, IntInterval::unsigned(max, max))]));
        })
    }

    #[test]
    fn signed_negation_needs_a_proof_excluding_min() -> Result<(), CheckError> {
        let mut fx = Fx::new();
        let signed = fx.ty(PNode::Int(IntTy::I32));
        let lo = u128::from(u32::from_ne_bytes((-100_i32).to_ne_bytes()));
        let small = fx.t.pattern(signed, signed, 32, &[(lo, 100)])?;
        let full = fx.func("full", 0, &[signed], signed, [].into());
        let bounded = fx.func("bounded", 0, &[small], signed, [].into());
        fx.finish();
        let mut b = safe_body();
        let x = b.param("x");
        let operand = b.local(x);
        let root = b.e(Expr::Unary { op: UnOp::Neg, operand });
        inspect(&fx, &b, full, root, CheckedArithPolicy::DenyUnproved, |c, r| {
            assert!(c.diags.iter().map(|d| d.code).eq([DiagCode::UnprovedIntArithOverflow]));
            assert_eq!(r.table.lookup(root.0).map(|entry| entry.mode()), Some(ArithOverflowMode::CheckedByDefault));
            assert!(overflows(r).map(|(id, w)| (id, w.op, w.lhs, w.rhs)).eq([
                (root, CheckedArithOp::Sub, IntInterval::signed(0, 0), IntInterval::full(IntKind::I32)),
            ]));
        })?;
        inspect(&fx, &b, bounded, root, CheckedArithPolicy::DenyUnproved, |c, r| {
            assert!(c.diags.is_empty(), "{:?}", c.diags);
            assert!(r.witnesses.is_empty());
            assert_eq!(r.table.lookup(root.0).map(|entry| entry.mode()), Some(ArithOverflowMode::ProvenNoOverflow));
        })
    }

    #[test]
    fn signed_min_literal_is_valid_but_negating_it_overflows() -> Result<(), CheckError> {
        let mut fx = Fx::new();
        let signed = fx.ty(PNode::Int(IntTy::I8));
        let owner = fx.func("edge", 0, &[], signed, [].into());
        fx.finish();
        for depth in 0..=2 {
            let mut b = safe_body();
            let mut operand = b.int_valued(Some(crate::body::IntSuffix::Int(IntTy::I8)), 128);
            for _ in 0..depth {
                operand = b.e(Expr::Paren(operand));
            }
            let min = b.e(Expr::Unary { op: UnOp::Neg, operand });
            let operand = b.e(Expr::Paren(min));
            let root = b.e(Expr::Unary { op: UnOp::Neg, operand });
            inspect(&fx, &b, owner, root, CheckedArithPolicy::DenyUnproved, |c, r| {
                assert!(c.diags.iter().map(|d| d.code).eq([DiagCode::UnprovedIntArithOverflow]));
                assert!(r.table.lookup(min.0).is_none());
                assert!(overflows(r).map(|(id, w)| (id, w.rhs)).eq([(root, IntInterval::signed(-128, -128))]));
            })?;
        }
        Ok(())
    }

    #[test]
    fn signed_min_division_zero_and_shift_limits() -> Result<(), CheckError> {
        let mut fx = Fx::new();
        let signed = fx.ty(PNode::Int(IntTy::I32));
        let min_bits = 1u128 << 31;
        let min = fx.t.pattern(signed, signed, 32, &[(min_bits, min_bits)])?;
        let owner = fx.func("edge", 0, &[min], signed, [].into());
        fx.set_effect_row(owner, EffectRow::concrete(EffectSet::PANIC));
        fx.finish();
        for (op, magnitude, reason) in [
            (BinOp::Div, 1, OverflowReason::SignedMinDivNegOne),
            (BinOp::Rem, 1, OverflowReason::SignedMinDivNegOne),
            (BinOp::Div, 0, OverflowReason::MayDivideByZero),
            (BinOp::Shl, 32, OverflowReason::ShiftCountOutOfRange { max_shift: 31 }),
            (BinOp::Shr, 32, OverflowReason::ShiftCountOutOfRange { max_shift: 31 }),
        ] {
            let mut b = safe_body();
            let p = b.param("min");
            let lhs = b.local(p);
            let lit = b.int_valued(None, magnitude);
            let rhs = if magnitude == 1 { b.e(Expr::Unary { op: UnOp::Neg, operand: lit }) } else { lit };
            let root = b.e(Expr::Binary { op, lhs, rhs });
            inspect(&fx, &b, owner, root, CheckedArithPolicy::RecordAndWitness, |c, r| {
                assert!(c.diags.is_empty(), "{:?}", c.diags);
                assert_eq!(overflows(r).next().map(|(e, w)| (e, w.reason)), Some((root, reason)));
            })?;
        }
        Ok(())
    }

    #[test]
    fn explicit_methods_bypass_implicit_checks() -> Result<(), CheckError> {
        let mut fx = Fx::new();
        let base = fx.u32();
        let inherent = fx.imp("Unsigned", 0, base, None, &[], [].into());
        let names = ["wrapping_add", "saturating_add", "checked_add"];
        for name in names {
            assert!(is_explicit_overflow_method(name).is_some());
            fx.impl_fn(inherent, name, true, &[base, base], base);
        }
        let owner = fx.func("explicit", 0, &[base, base], base, [].into());
        fx.finish();
        for name in names {
            let mut b = safe_body();
            let p = b.param("a");
            let q = b.param("b");
            let lhs = b.local(p);
            let rhs = b.local(q);
            let call = b.method(lhs, name, &[rhs]);
            inspect(&fx, &b, owner, call, CheckedArithPolicy::RecordAndWitness, |c, r| {
                assert!(c.diags.is_empty(), "{:?}", c.diags);
                assert!(r.table.lookup(call.0).is_none());
                assert!(!r.table.requires_panic_effect());
                assert!(!r.table.entries().iter().any(|e| e.traps_in_all_builds()));
                assert!(r.witnesses.is_empty());
            })?;
        }
        Ok(())
    }
}
