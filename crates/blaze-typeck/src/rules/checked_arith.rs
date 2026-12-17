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
use crate::ty::{Ty, TyView, TypeCtx};
use crate::world::World;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum CheckedArithPolicy {
    /// Retain a runtime check whenever the interval proof fails.
    #[default]
    RecordAndWitness,
    /// Also require a static proof at every implicit arithmetic site.
    DenyUnproved,
}

#[blaze::linear]
pub struct CheckedArithReport {
    pub table: CheckedArithTable,
    pub witnesses: Vec<(ExprId, OverflowWitness)>,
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

fn hull(a: IntInterval, b: IntInterval) -> IntInterval {
    IntInterval { lo: a.lo.min(b.lo), hi: a.hi.max(b.hi) }
}

impl<W: World, C: TypeCtx> Machine<'_, '_, '_, '_, W, C> {
    fn arithmetic_kind(&mut self, ty: Ty) -> Option<IntKind> {
        let view = self.view(ty);
        let base = if let TyView::Pat(t, _) = view { self.view(t) } else { view };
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

    pub(super) fn arithmetic_base(&mut self, op: BinOp, t: Ty) -> Ty {
        if self.body.blaze_edition.is_some_and(edition::BlazeEdition::is_blaze_safe_by_default)
            && operation(op).is_some()
            && let TyView::Pat(base, list) = self.view(t)
            && self.ty.list_len(list) >= 2 && self.ty.list_len(list) % 2 == 0
            && matches!(self.ty.view(self.ty.list_get(list, 0)), TyView::ConstValue { .. })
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
        let n = self.ty.list_len(list);
        if n % 2 != 0 {
            return Ok(&[]);
        }
        let domain = kind.full_interval_for_target(self.target_ptr_bits);
        let width = if matches!(kind, IntKind::Isize | IntKind::Usize)
            && self.target_ptr_bits == Some(TargetPtrBits::Bits32) { 32 } else { kind.bit_width() };
        if !(1..=128).contains(&width) {
            return Ok(&[]);
        }
        let shift = 128 - width;
        let decode = |bits: u128| -> Option<IntVal> {
            if kind.is_signed() {
                let raw = i128::from_ne_bytes(bits.to_ne_bytes());
                let value = (raw << shift) >> shift;
                (bits <= (u128::MAX >> shift) || raw == value).then_some(value.into())
            } else {
                (bits <= (u128::MAX >> shift)).then_some(bits.into())
            }
        };
        let limit = CheckError::Limit(crate::error::Limit::PatternRanges);
        let mut used = 0;
        for i in (0..n).step_by(2) {
            let a = self.ty.list_get(list, i);
            let b = self.ty.list_get(list, i + 1);
            let TyView::ConstValue { bits: start, .. } = self.view(a) else { return Ok(&[]) };
            let TyView::ConstValue { bits: end, .. } = self.view(b) else { return Ok(&[]) };
            let Some((lo, hi)) = decode(start).zip(decode(end)) else { return Ok(&[]) };
            if lo <= hi {
                *buf.get_mut(used).ok_or(limit)? = IntInterval { lo, hi };
                used += 1;
            } else {
                let Some([low, high, ..]) = buf.get_mut(used..) else { return Err(limit) };
                *low = IntInterval { lo: domain.lo, hi };
                *high = IntInterval { lo, hi: domain.hi };
                used += 2;
            }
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

    fn check_integer_op(
        &mut self, e: ExprId, op: CheckedArithOp, lhs: Option<ExprId>, rhs: ExprId,
        facts: &[Option<IntInterval>],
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
        let input = lhs.map_or(IntInterval::signed(0, 0), |id| interval(id, kind));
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
                    self.arith_report.value_mut().witnesses.try_push((e, witness))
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

    pub(crate) fn check_checked_integer_arithmetic(&mut self) -> Result<(), Stop> {
        let table = CheckedArithTable::new_for_target(self.target_ptr_bits);
        core::mem::replace(&mut self.arith_report.value_mut().table, table).drop_with(self.alloc);
        if !self.expr_buckets.has(ExprArchetype::Binary) && !self.expr_buckets.has(ExprArchetype::AssignOp)
            && !self.expr_buckets.has(ExprArchetype::Unary)
        {
            return Ok(());
        }
        let body = self.body;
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
                    range = self.check_integer_op(e, op, Some(lhs), rhs, facts.as_slice())?;
                }
            } else if let Expr::Unary { op: UnOp::Neg, operand } = expr {
                range = self.check_integer_op(e, CheckedArithOp::Sub, None, operand, facts.as_slice())?;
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
    use super::*;
    use blaze_air::checked_arith::{ArithOverflowMode, OverflowReason, is_explicit_overflow_method};
    use crate::fixture::{Bb, Fx};
    use crate::ids::ItemKey;
    use crate::portable::PNode;
    use crate::{ArithmeticCheckError, Checked, InferCtx, world::Needs};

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
        // The retried call has two positional i32 arguments and no parameter names.
        assert!(checked.diags.iter().map(|d| d.code).eq([DiagCode::AdjacentSameTypePositionalArgs]));
        Ok(())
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
        inspect(&fx, &b, owner, root, CheckedArithPolicy::DenyUnproved, |c, r| {
            assert!(c.diags.is_empty(), "{:?}", c.diags);
            assert!(r.witnesses.is_empty());
            for id in [add, mul] {
                assert!(r.table.lookup(id.0).is_some_and(|entry|
                    entry.mode() == ArithOverflowMode::ProvenNoOverflow && entry.proven_no_overflow()));
            }
        })
    }

    #[test]
    fn checked_by_default_and_optional_denial_share_the_same_witness() -> Result<(), CheckError> {
        let mut fx = Fx::new();
        let base = fx.u32();
        let step = fx.t.pattern(base, base, 32, &[(1, 10)])?;
        let owner = fx.func("sum", 0, &[base, step], base, [].into());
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
                    entry.mode() == ArithOverflowMode::CheckedByDefault && !entry.proven_no_overflow()));
                let [(id, witness)] = r.witnesses.as_slice() else { panic!("expected one witness") };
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
            assert!(r.witnesses.iter().map(|&(id, w)| (id, w.lhs)).eq([(root, IntInterval::unsigned(max, max))]));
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
            assert!(r.witnesses.iter().map(|&(id, w)| (id, w.op, w.lhs, w.rhs)).eq([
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
                assert!(r.witnesses.iter().map(|&(id, w)| (id, w.rhs)).eq([(root, IntInterval::signed(-128, -128))]));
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
                assert_eq!(r.witnesses.first().map(|(e, w)| (*e, w.reason)), Some((root, reason)));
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
            inspect(&fx, &b, owner, call, CheckedArithPolicy::DenyUnproved, |c, r| {
                assert!(c.diags.is_empty(), "{:?}", c.diags);
                assert!(r.table.lookup(call.0).is_none());
                assert!(r.witnesses.is_empty());
            })?;
        }
        Ok(())
    }
}
