use core::alloc::Allocator;

use blaze_typeck::typed_body::{
    AggregateKind, AirTy, AssertKind, BinOp, Block, BlockKind, BorrowKind, Callee, CalleeId,
    CastKind, ConstKind, LocalKind, Operand, PlaceId, Proj, Range, Span, StmtKind, SuspendKind, SwitchCase,
    UnOp, Unwind, Value, ref_flags, ref_kind,
};
use blaze_own::{Alloc, DropWith, cap::Vec as CapVec, blaze_int::idx};
#[cfg(feature = "regex")]
use blaze_own::blaze_int::Cast;
use blaze_typeck::borrow_air::identity::{Identity, Role};
#[cfg(feature = "regex")]
use blaze_typeck::regex_dfa::{
    CompiledMultiDfa, CompleteDfa, MintermTable, NO_ARM, RegexArm, RegexDfaErrorKind, RegexDfaLimits,
    ReverseSuffixTrie, check_regex_match,
};
use blaze_typeck::{
    AdjustKind, AdtKind, BinOp as RustBin, CaptureKind, CtorKind, Def, Expr, ExprId, ItemKey, List,
    Lit, Mutbl, PNode, PTy, Pat, StructBase, UintTy, UnOp as RustUn, UsingCap, UsingPassMode,
};
#[cfg(feature = "regex")]
use blaze_typeck::PatId;

use super::place::{PlaceKind, is_copy_pty};
use super::{
    Abi, Adjustments, BecomeRefusal, BuildError, CallAlloc, DropAction, FnTrait, IndexSlots, Instance, IntRepr, Intrinsic,
    LayoutCx, Layouts, Lower, NonParamLocalKind, OriginRegion, SimdOp, StatePlant, Which, WitnessBuiltin,
    adjustments, expr_def, ground, ix, layout_error, malformed, missing_record,
};

#[path = "fmt.rs"]
mod fmt;

/// A pointer relocation is a placeholder, never a scalar's bit pattern.
pub(super) fn scalar_record_bits(
    record: &dyn crate::data::DataRead, width_bytes: usize, ptr_bytes: crate::layout::PtrBytes,
) -> Result<Option<u128>, BuildError> {
    let root = record.alloc(0).ok_or(malformed("a scalar constant without its value"))?;
    if root.bytes.len() != width_bytes || !root.relocs.is_empty() {
        return Ok(None);
    }
    record.check_for_ptr_size(ptr_bytes.bytes_u64()).map_err(|error| malformed(error.reason()))?;
    let mut word = [0u8; 16];
    word.get_mut(..width_bytes).ok_or(malformed("a scalar constant wider than u128"))?
        .copy_from_slice(root.bytes);
    Ok(Some(u128::from_le_bytes(word)))
}

#[derive(Clone, Copy)]
pub(super) enum UnionTransfer {
    Widen,
    /// Read-only subpattern test. Guards cannot run against a copied payload.
    Probe(Block),
    Narrow(Block),
}

#[derive(Clone, Copy)]
enum WriteSource {
    Ambient,
    Place(PlaceId),
    Aggregate(Range),
}

impl WriteSource {
    fn operand(value: Operand) -> Self {
        match value {
            Operand::Move(place) | Operand::Copy(place) => Self::Place(place),
            Operand::Const(_) => Self::Ambient,
        }
    }
}

#[derive(Clone, Copy)]
struct StructField {
    name: blaze_typeck::Name,
    value: Option<Operand>,
    spread: Option<(usize, u32)>,
    next_winner: Option<usize>,
}

impl StructField {
    fn new(name: blaze_typeck::Name) -> Self {
        Self { name, value: None, spread: None, next_winner: None }
    }

    fn index<A: Allocator>(
        fields: &[Self],
        backing: A,
    ) -> Result<IndexSlots<A>, BuildError> {
        let mut slots = IndexSlots::new_in(backing);
        for (i, field) in fields.iter().enumerate() {
            let prefix = fields.get(..=i).ok_or(malformed("struct field index prefix"))?;
            slots.record_push(prefix, i, field.name.0, |slot| slot.name.0);
        }
        Ok(slots)
    }
}

// A signed i8 count cannot reach 128. Encoding the bound in i8 would
// instead compare every legal count against -128.
fn shift_upper_bound(width: u32, rhs_width: u32, rhs_signed: bool) -> Option<u128> {
    let magnitude_bits = rhs_width - u32::from(rhs_signed);
    (width.ilog2() < magnitude_bits).then_some(u128::from(width))
}

fn wrapping_shift_reduction(width: u32) -> (BinOp, u128) {
    if width.is_power_of_two() {
        (BinOp::BitAnd, u128::from(width - 1))
    } else {
        (BinOp::Rem, u128::from(width))
    }
}

// Arithmetic right shift produces -1 for a negative remainder and zero
// otherwise. Only the former needs the width added to make it Euclidean.
fn signed_shift_count<T: Copy>(
    count: T,
    width: T,
    sign_bit: T,
    mut binary: impl FnMut(BinOp, T, T) -> Result<T, BuildError>,
) -> Result<T, BuildError> {
    let remainder = binary(BinOp::Rem, count, width)?;
    let sign = binary(BinOp::Shr, remainder, sign_bit)?;
    let correction = binary(BinOp::BitAnd, sign, width)?;
    binary(BinOp::Add, remainder, correction)
}

/// Nested expressions append after their parent's mark. Commit each completed
/// operand list to AIR as one contiguous range, then reuse that suffix.
#[blaze::linear]
pub(super) struct ExprScratch {
    pub(super) operands: CapVec<Operand>,
    activations: CapVec<u32>,
    fields: CapVec<StructField>,
    spreads: CapVec<(AirTy, Option<usize>)>,
    ground: CapVec<PTy>,
}

impl DropWith<Alloc<'_>> for ExprScratch {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.operands.drop_with(alloc);
        self.activations.drop_with(alloc);
        self.fields.drop_with(alloc);
        self.spreads.drop_with(alloc);
        self.ground.drop_with(alloc);
    }
}

impl ExprScratch {
    pub(super) fn new() -> Self {
        Self {
            operands: CapVec::new(),
            activations: CapVec::new(),
            fields: CapVec::new(),
            spreads: CapVec::new(),
            ground: CapVec::new(),
        }
    }
}

impl<'a, 'b, A: Allocator + Copy> Lower<'a, 'b, '_, '_, '_, '_, '_, A> {
    pub(super) fn lower_into(&mut self, expr: ExprId, dest: PlaceId) -> Result<(), BuildError>
using alloc: Alloc<'a> {
        let expr = self.unadjusted_parens(expr)?;
        if self.depth == 256 {
            return Err(self.unsupported(expr, "AIR expression nesting exceeds 256 levels"));
        }
        let adjusted = self.adjustments(expr);
        let ty = self.place_row(dest)?.ty;
        let dest_node = self.unrefined_node(ty)?;
        let diverges = if let Some((kind, _)) = adjusted.first() {
            kind == AdjustKind::NeverToAny
        } else {
            dest_node == PNode::Never
        };
        // A lossless integer coercion has no adjustment row. In particular, a call
        // must write its own return type before we extend it into the destination.
        let widen = if !diverges && matches!(dest_node, PNode::Int(_) | PNode::Uint(_)) {
            let src = self.adjusted_type(expr)?;
            src != ty && self.is_integer(src)?
        } else {
            false
        };
        self.depth += 1;
        let result = if diverges {
            self.lower_never(expr)
        } else if widen {
            self.operand(expr).and_then(|operand| {
                self.assign(dest, Value::Cast { kind: CastKind::IntToInt, operand, ty }, self.span(expr))
            })
        } else if adjusted.is_empty() {
            self.unadjusted(expr, dest)
        } else {
            let result = self.adjusted_operand(expr, adjusted);
            result.and_then(|operand| self.assign(dest, Value::Use(operand), self.span(expr)))
        };
        self.depth -= 1;
        result
    }

    pub(super) fn unadjusted_parens(&self, mut expr: ExprId) -> Result<ExprId, BuildError> {
        while let Expr::Paren(inner) = self.expr(expr)? {
            if !self.adjustments(expr).is_empty()
                || self.outlined_cold_expr(expr).is_some()
            {
                break;
            }
            expr = inner;
        }
        Ok(expr)
    }

    fn adjustments(&self, expr: ExprId) -> Adjustments<'b> {
        adjustments(self.checked, expr)
    }

    pub(super) fn adjusted_type(&mut self, expr: ExprId) -> Result<AirTy, BuildError> using alloc: Alloc<'a>
    {
        let ty =
            self.adjustments(expr).last().map_or_else(|| self.raw_ty(expr), |(_, ty)| Ok(ty))?;
        self.check_type(ty)
    }

    pub(super) fn consume(&self, place: PlaceId) -> Result<Operand, BuildError> {
        let ty = self.place_row(place)?.ty;
        // Checked AIR has no trait-level Copy answer for a grounded nominal type.
        let copy = is_copy_pty(
            self.subst.ground.view(), self.ground_row(ty)?, None, self.backing,
        )?;
        Ok(if copy { Operand::Copy(place) } else { Operand::Move(place) })
    }

    fn to_place(&mut self, operand: Operand, expr: ExprId) -> Result<PlaceId, BuildError>
using alloc: Alloc<'a> {
        match operand {
            Operand::Copy(place) | Operand::Move(place) => Ok(place),
            Operand::Const(_) => {
                let ty = self.operand_type(operand)?;
                self.assert_no_forbidden_stack_copy(
                    self.classify_place_expr(expr)?, self.ground_row(ty)?,
                )?;
                self.materialize(operand, expr)
            }
        }
    }

    /// Project the original value through its promoted address. Only the pointer
    /// gets a stack slot, so a borrow returned by Deref or Index stays valid.
    fn promoted_place(
        &mut self,
        record_expr: ExprId,
        base_expr: ExprId,
        mutbl: Mutbl,
    ) -> Result<PlaceId, BuildError> using alloc: Alloc<'a> {
        let raw = self.check_type(self.raw_ty(base_expr)?)?;
        let pointee = self.ground_row(raw)?;
        let reference = self.new_type(PNode::Ref(mutbl, pointee))?;
        let address = self.constant(reference, ConstKind::Promoted(self.body.source_expr(record_expr).0))?;
        let address = self.to_place(address, base_expr)?;
        self.project(address, Proj::Deref, raw)
    }

    fn adjusted_operand(
        &mut self,
        expr: ExprId,
        adjusted: Adjustments<'_>,
    ) -> Result<Operand, BuildError>
using alloc: Alloc<'a> {
        let deref_prefix = adjusted
            .iter()
            .take_while(|(kind, _)| matches!(kind, AdjustKind::Deref { .. }))
            .count();
        for prefix in (1..=deref_prefix).rev() {
            if let Some(place) = self.captured_place(expr, ix(prefix)?)? {
                let current = self.consume(place)?;
                return self.apply_adjustments(expr, current, adjusted.suffix(prefix));
            }
        }
        let place_kind = self.classify_place_expr(expr)?;
        let promoted = place_kind != Some(PlaceKind::Static)
            && self.checked.promoted.binary_search(&expr).is_ok()
            && !matches!(self.expr(expr)?, Expr::Ref { .. } | Expr::Index { .. });
        let (current, adjusted) = if let (true, Some((AdjustKind::Borrow { raw: false, .. }, ty))) =
            (promoted, adjusted.first())
        {
            let ty = self.check_type(ty)?;
            (self.constant(ty, ConstKind::Promoted(self.body.source_expr(expr).0))?, adjusted.suffix(1))
        } else if promoted
            && matches!(adjusted.first(), Some((AdjustKind::Deref { overloaded: Some(Mutbl::Not) }, _)))
        {
            // The implicit borrow is promoted. Deref itself still runs at runtime.
            (Operand::Copy(self.promoted_place(expr, expr, Mutbl::Not)?), adjusted)
        } else if matches!(
            adjusted.first(),
            Some((AdjustKind::Borrow { .. } | AdjustKind::Deref { .. }, _))
        ) && place_kind.is_some() {
            // The first adjustment uses the place without reading its value.
            (Operand::Copy(self.place(expr)?), adjusted)
        } else {
            (self.raw_operand(expr)?, adjusted)
        };
        self.apply_adjustments(expr, current, adjusted)
    }

    fn apply_adjustments(
        &mut self,
        expr: ExprId,
        mut current: Operand,
        adjusted: Adjustments<'_>,
    ) -> Result<Operand, BuildError> using alloc: Alloc<'a> {
        let static_expr =
            matches!(self.classify_place_expr(expr)?, Some(PlaceKind::Static { .. }));
        for (step, (kind, ty)) in adjusted.iter().enumerate() {
            let target = self.check_type(ty)?;
            let span = self.span(expr);
            current = match kind {
                AdjustKind::Deref { overloaded: None } => {
                    let old = self.to_place(current, expr)?;
                    let place = self.project(old, Proj::Deref, target)?;
                    self.consume(place)?
                }
                AdjustKind::Borrow { mutbl, two_phase, raw } => {
                    let src = self.to_place(current, expr)?;
                    if step == 0 && static_expr && self.place_row(src)?.parent.is_none() {
                        return Err(malformed(
                            "a static borrow materialized a stack temporary instead of borrowing the static place",
                        ));
                    }
                    let dest = self.temp(target, expr)?;
                    if raw {
                        self.assign(
                            dest,
                            Value::RawAddress { place: src, mutable: mutbl == Mutbl::Mut },
                            span,
                        )?;
                    } else {
                        let kind =
                            if two_phase { BorrowKind::TwoPhase } else { Self::borrow_kind(mutbl) };
                        self.borrow(dest, src, kind, span)?;
                    }
                    self.consume(dest)?
                }
                AdjustKind::ReifyFnPointer => {
                    self.cast_value(expr, current, target, CastKind::ReifyFnPointer)?
                }
                AdjustKind::ClosureFnPointer => {
                    self.cast_value(expr, current, target, CastKind::ClosureFnPointer)?
                }
                AdjustKind::UnsafeFnPointer => {
                    self.cast_value(expr, current, target, CastKind::UnsafeFnPointer)?
                }
                AdjustKind::MutToConstPointer => {
                    self.cast_value(expr, current, target, CastKind::MutToConstPointer)?
                }
                AdjustKind::Unsize => self.cast_value(expr, current, target, CastKind::Unsize)?,
                AdjustKind::UniformityWiden => current,
                AdjustKind::UnionInject { variant } => {
                    self.lower_union_inject(expr, current, target, variant)?
                }
                AdjustKind::NeverToAny => {
                    // The raw operand has already ended the reachable path.
                    Operand::Move(self.local(target, NonParamLocalKind::Temp(expr.0), true)?)
                }
                AdjustKind::Deref { overloaded: Some(mutbl) } => {
                    let old = self.to_place(current, expr)?;
                    let src = self.place_row(old)?.ty;
                    let place = if matches!(self.node(src)?, PNode::Adt(item, _)
                        if self.adts.lang_adt(blaze_typeck::LangItem::OwnedBox) == Some(item))
                    {
                        self.project(old, Proj::DerefBox, target)?
                    } else {
                        let method = self.adts.deref_fn(mutbl).ok_or(BuildError::NoLangFn {
                            expr: Some(expr),
                            name: if mutbl == Mutbl::Mut { "deref_mut" } else { "deref" },
                        })?;
                        let self_ty = self.ground_row(src)?;
                        let args = self
                            .subst
                            .ground
                            .intern_list(&[self_ty])
                            .map_err(BuildError::Erasure)?;
                        self.call_place_method(expr, old, target, mutbl, method, args, None)?
                    };
                    self.consume(place)?
                }
                AdjustKind::UnionWiden => {
                    self.lower_union_widen(expr, current, target, span)?
                }
                AdjustKind::RecordProject => {
                    return Err(self.unsupported(expr, "a structural widening adjustment"));
                }
            };
        }
        Ok(current)
    }

    fn lower_union_inject(
        &mut self,
        expr: ExprId,
        payload: Operand,
        target: AirTy,
        variant: u32,
    ) -> Result<Operand, BuildError> using alloc: Alloc<'a> {
        if !matches!(self.node(target)?, PNode::Union(members) if variant < members.len) {
            return Err(malformed("union injection without a valid destination member"));
        }
        let dest = self.temp(target, expr)?;
        let operands = self.ops(&[payload])?;
        self.assign(
            dest,
            Value::Aggregate { kind: AggregateKind::Adt(variant), ty: target, operands },
            self.span(expr),
        )?;
        self.consume(dest)
    }

    fn cast_value(
        &mut self,
        expr: ExprId,
        operand: Operand,
        ty: AirTy,
        kind: CastKind,
    ) -> Result<Operand, BuildError> using alloc: Alloc<'a> {
        let dest = self.temp(ty, expr)?;
        self.assign(dest, Value::Cast { kind, operand, ty }, self.span(expr))?;
        self.consume(dest)
    }

    fn lower_union_widen(
        &mut self,
        expr: ExprId,
        current: Operand,
        target: AirTy,
        span: Span,
    ) -> Result<Operand, BuildError> using alloc: Alloc<'a> {
        if self.operand_type(current)? == target {
            return Ok(current);
        }
        let source = self.to_place(current, expr)?;
        let dest = self.temp(target, expr)?;
        self.remap_union(expr, source, dest, UnionTransfer::Widen, span)?;
        self.consume(dest)
    }

    /// Widening covers the source. Residual patterns cover the destination
    /// and reject tags eliminated by preceding arms.
    pub(super) fn remap_union(
        &mut self,
        expr: ExprId,
        src_place: PlaceId,
        dest: PlaceId,
        transfer: UnionTransfer,
        span: Span,
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        let src_ty = self.place_row(src_place)?.ty;
        let target = self.place_row(dest)?.ty;
        let PNode::Union(src_list) = self.node(src_ty)? else {
            return Err(malformed("a non-union source for union remapping"));
        };
        let PNode::Union(dst_list) = self.node(target)? else {
            return Err(malformed("a non-union destination for union remapping"));
        };
        let ground = self.subst.ground.view();
        let src_members = ground.list(src_list)
            .map_err(BuildError::Erasure)?;
        let dst_members = ground.list(dst_list)
            .map_err(BuildError::Erasure)?;
        // Grounding preserves variant order, not PTy index order. Index the
        // destination slice directly so its row numbers remain the ABI tags.
        let scratch_error = |cause| BuildError::AirBody(blaze_typeck::typed_body::BodyError::Scratch(cause));
        let destinations = IndexSlots::try_for_slice(dst_members, alloc, |ty| u64::from(ty.0))
            .map_err(scratch_error)?;
        let mut remap = super::scratch(
            CapVec::try_with_capacity(src_members.len().min(dst_members.len())).map_err(scratch_error)?,
            alloc,
        );
        for (src_idx, &member) in src_members.iter().enumerate() {
            let Some(dst_idx) = destinations.find_by(dst_members, u64::from(member.0), |&dm| dm == member) else {
                if !matches!(transfer, UnionTransfer::Widen) {
                    continue;
                }
                return Err(malformed(
                    "a union widening whose source member is absent from the target union",
                ));
            };
            let src_idx = ix(src_idx)?;
            let dst_idx = ix(dst_idx)?;
            remap.try_push((src_idx, dst_idx, member)).map_err(|r| scratch_error(r.why))?;
        }
        if !matches!(transfer, UnionTransfer::Widen) && remap.len() != dst_members.len() {
            return Err(malformed("a residual union with members absent from the scrutinee"));
        }
        if remap.is_empty() {
            if src_list.len == 0 && matches!(transfer, UnionTransfer::Widen) {
                return self.emit(StmtKind::Unreachable, span);
            }
            return Err(malformed("a union remap without any shared member"));
        }
        let switch = if src_list.len > 1 {
            let tag = self.union_tag(expr, src_place, span)?;
            let done = self.block(BlockKind::Normal)?;
            let otherwise = match transfer {
                UnionTransfer::Probe(fail) | UnionTransfer::Narrow(fail) => fail,
                UnionTransfer::Widen => self.block(BlockKind::Normal)?,
            };
            let start = ix(self.air.0.cases.len())?;
            for &(src_idx, _, _) in remap.iter() {
                let target = self.block(BlockKind::Normal)?;
                self.air.0.cases.try_push(SwitchCase { value: u128::from(src_idx), target })
                    .map_err(|r| scratch_error(r.why))?;
            }
            let cases = Range { start, end: ix(self.air.0.cases.len())? };
            self.emit(StmtKind::SwitchInt { on: tag, cases, otherwise }, span)?;
            if matches!(transfer, UnionTransfer::Widen) {
                self.begin(otherwise)?;
                self.emit(StmtKind::Unreachable, span)?;
            }
            Some((cases, done))
        } else {
            None
        };
        for (ordinal, &(src_idx, dst_idx, member_pty)) in remap.iter().enumerate() {
            if let Some((cases, _)) = switch {
                let block = self.air.0.cases.get(cases.range())
                    .and_then(|cases| cases.get(ordinal))
                    .ok_or(malformed("a missing union remap case"))?.target;
                self.begin(block)?;
            }
            let member_ty = self.air_type(member_pty)?;
            if matches!(self.node(member_ty)?, PNode::Never) {
                self.emit(StmtKind::Unreachable, span)?;
                continue;
            }
            let down = self.project(src_place, Proj::Downcast(src_idx), src_ty)?;
            let field = self.project(down, Proj::Field(0), member_ty)?;
            let payload = match transfer {
                UnionTransfer::Probe(_) => Operand::Copy(field),
                UnionTransfer::Widen | UnionTransfer::Narrow(_) => self.consume(field)?,
            };
            let operands = self.ops(&[payload])?;
            self.assign(
                dest,
                Value::Aggregate { kind: AggregateKind::Adt(dst_idx), ty: target, operands },
                span,
            )?;
            if let Some((_, done)) = switch {
                self.emit(StmtKind::Goto(done), span)?;
            }
        }
        if let Some((_, done)) = switch {
            self.begin(done)?;
        }
        Ok(())
    }

    pub(super) fn operand(&mut self, expr: ExprId) -> Result<Operand, BuildError> using alloc: Alloc<'a>
    {
        let expr = self.unadjusted_parens(expr)?;
        let adjusts = self.adjustments(expr);
        if adjusts.is_empty() {
            self.raw_operand(expr)
        } else {
            self.adjusted_operand(expr, adjusts)
        }
    }

    fn raw_operand(&mut self, expr: ExprId) -> Result<Operand, BuildError> using alloc: Alloc<'a>
    {
        let ty = self.check_type(self.raw_ty(expr)?)?;
        if self.node(ty)? == PNode::Never {
            self.lower_never(expr)?;
            let dead = self.block(BlockKind::Normal)?;
            self.begin(dead)?;
            return Ok(Operand::Move(self.local(ty, NonParamLocalKind::Temp(expr.0), true)?));
        }
        if self.classify_place_expr(expr)?.is_some() {
            let place = self.place(expr)?;
            return self.consume(place);
        }
        let form = self.expr(expr)?;
        if let Expr::Lit(lit) = form {
            return self.literal(expr, lit);
        }
        if let Expr::Paren(inner) = form {
            return self.operand(inner);
        }
        if matches!(
            self.expr_def(expr),
            Some(Def::Static(item, _)) if !self.is_extern_weak_static(item)
        ) {
            return Err(malformed(
                "a static lowered as a temporary value instead of a place",
            ));
        }
        let dest = self.temp(ty, expr)?;
        self.unadjusted(expr, dest)?;
        if self.current.is_none() {
            let dead = self.block(BlockKind::Normal)?;
            self.begin(dead)?;
        }
        self.consume(dest)
    }

    fn lower_never(&mut self, expr: ExprId) -> Result<(), BuildError> using alloc: Alloc<'a> {
        if self.classify_place_expr(expr)?.is_some() {
            self.place(expr)?;
        } else {
            let ty = self.new_type(PNode::Never)?;
            let dest = self.local(ty, NonParamLocalKind::Temp(expr.0), true)?;
            self.unadjusted(expr, dest)?;
        }
        if self.current.is_some() {
            self.emit(StmtKind::Unreachable, self.span(expr))?;
        }
        Ok(())
    }

    pub(super) fn discard(&mut self, expr: ExprId) -> Result<(), BuildError> using alloc: Alloc<'a>
    {
        let ty =
            self.adjustments(expr).last().map_or_else(|| self.raw_ty(expr), |(_, ty)| Ok(ty))?;
        let ty = self.check_type(ty)?;
        let place = self.temp(ty, expr)?;
        self.lower_into(expr, place)
    }

    pub(super) fn place(&mut self, expr: ExprId) -> Result<PlaceId, BuildError> using alloc: Alloc<'a>
    {
        let mut expr = self.unadjusted_parens(expr)?;
        let form = loop {
            if let Some(place) = self.captured_place(expr, 0)? {
                return Ok(place);
            }
            let form = self.expr(expr)?;
            let Expr::Paren(inner) = form else { break form };
            expr = self.unadjusted_parens(inner)?;
        };
        let raw = self.raw_ty(expr)?;
        let ty = self.check_type(raw)?;
        match self.classify_place_expr(expr)? {
            Some(PlaceKind::Local) => {
                let Expr::Local(pat) = form else { return Err(malformed("an AIR local place")) };
                self.binding(pat)
            }
            Some(PlaceKind::TupleField) => {
                let Expr::TupleField { base, index } = form else {
                    return Err(malformed("an AIR tuple field place"));
                };
                let base = self.place_base(base)?;
                self.project(base, Proj::Field(index), ty)
            }
            Some(PlaceKind::Field) => {
                let Expr::Field { base, .. } = form else {
                    return Err(malformed("an AIR field place"));
                };
                let rows = self.checked.fields.column::<0>();
                let row = rows.partition_point(|&e| e < expr);
                if rows.get(row) != Some(&expr) {
                    return Err(malformed("missing checked field projection"));
                }
                let &variant = self.checked.fields.column::<1>().get(row)
                    .ok_or(malformed("a checked field without a variant"))?;
                let &index = self.checked.fields.column::<2>().get(row)
                    .ok_or(malformed("a checked field without an index"))?;
                let base = self.place_base(base)?;
                let base = self.variant_place(base, variant)?;
                self.project(base, Proj::Field(index), ty)
            }
            Some(PlaceKind::Index) => {
                let Expr::Index { base, index } = form else {
                    return Err(malformed("an AIR index place"));
                };
                let base_expr = base;
                let base_ty = self.adjusted_type(base_expr)?;
                let index_ty = self.adjusted_type(index)?;
                let index_node = self.node(index_ty)?;
                let usize_index = if let PNode::Pat(base, _) = index_node {
                    matches!(self.subst.ground.view().node(base), Ok(PNode::Uint(UintTy::Usize)))
                } else {
                    matches!(index_node, PNode::Uint(UintTy::Usize))
                };
                let builtin = usize_index
                    && matches!(self.node(base_ty)?, PNode::Array(..) | PNode::Slice(_));
                let base = if self.checked.promoted.binary_search(&expr).is_ok() {
                    // This record contains the original base. The index is evaluated at runtime.
                    let mutbl =
                        if self.checked.index_is_mut(expr) { Mutbl::Mut } else { Mutbl::Not };
                    let base = self.promoted_place(expr, base_expr, mutbl)?;
                    let adjusts = self.adjustments(base_expr);
                    if adjusts.is_empty() {
                        base
                    } else {
                        let operand = self.consume(base)?;
                        let adjusted = self.apply_adjustments(base_expr, operand, adjusts)?;
                        self.to_place(adjusted, base_expr)?
                    }
                } else {
                    self.place_base(base_expr)?
                };
                if !builtin {
                    let mutbl =
                        if self.checked.index_is_mut(expr) { Mutbl::Mut } else { Mutbl::Not };
                    let method = self.adts.index_fn(mutbl).ok_or(BuildError::NoLangFn {
                        expr: Some(expr),
                        name: if mutbl == Mutbl::Mut { "index_mut" } else { "index" },
                    })?;
                    let self_ty = self.ground_row(base_ty)?;
                    let index_ty = self.ground_row(index_ty)?;
                    let args = self
                        .subst
                        .ground
                        .intern_list(&[self_ty, index_ty])
                        .map_err(BuildError::Erasure)?;
                    return self.call_place_method(
                        expr,
                        base,
                        ty,
                        mutbl,
                        method,
                        args,
                        Some(index),
                    );
                }
                let base_ty = self.place_row(base)?.ty;
                let idx = if let PNode::Array(_, len) = self.node(base_ty)? {
                    // Keep symbolic dependencies in AIR without assigning a dead usize
                    // temporary. Ordinary blocks and adjusted expressions still run once.
                    let idx = match self.constant_operand(index, Some(index_ty))? {
                        Some(value) => value,
                        None => self.operand(index)?,
                    };
                    if let ConstKind::Scalar { bits } = self.const_arg_kind(len)? {
                        if let Some(projection) = self.fixed_index(idx, bits)? {
                            return self.project(base, projection, ty);
                        }
                    }
                    idx
                } else {
                    self.operand(index)?
                };
                let idx = self.to_place(idx, index)?;
                let idx_row = self.place_row(idx)?;
                let idx_ty = idx_row.ty;
                let idx_local = idx_row.local;
                // AIR indices address a root local. An index expression can itself project a field.
                let idx = if idx == self.root_place(idx_local)? {
                    idx
                } else {
                    let tmp = self.temp(idx_ty, index)?;
                    self.assign(tmp, Value::Use(Operand::Copy(idx)), self.span(index))?;
                    tmp
                };
                let span = self.span(expr);
                let node = self.node(base_ty)?;
                let len = if let PNode::Array(_, len) = node {
                    self.constant(idx_ty, self.const_arg_kind(len)?)?
                } else if matches!(node, PNode::Slice(_)) {
                    let len = self.temp(idx_ty, expr)?;
                    self.assign(len, Value::Len(base), span)?;
                    Operand::Copy(len)
                } else {
                    return Err(self.unsupported(expr, "an AIR index on a non-array place"));
                };
                let bound = Operand::Copy(idx);
                let cond = self.test_value(expr, BinOp::Lt, bound, len)?;
                if self.checked.is_bounds_elided(expr) {
                    self.emit(StmtKind::Assume(cond), span)?;
                } else {
                    self.assert(expr, cond, true, AssertKind::Bounds, &[len, bound])?;
                }
                self.project(base, Proj::Index(self.place_row(idx)?.local), ty)
            }
            Some(PlaceKind::Deref) => {
                let Expr::Unary { operand, .. } = form else {
                    return Err(malformed("an AIR dereference place"));
                };
                let base = self.place_base(operand)?;
                if self.adjustments(operand).last().map_or(false, |(kind, _)| {
                    matches!(kind, AdjustKind::Deref { overloaded: Some(_) })
                }) {
                    return Ok(base);
                }
                let base_ty = self.air.0.places.get(base.index()).ok_or(malformed("deref base"))?.ty;
                if matches!(self.node(base_ty)?, PNode::Adt(item, _)
                    if self.adts.lang_adt(blaze_typeck::LangItem::OwnedBox) == Some(item))
                {
                    return self.project(base, Proj::DerefBox, ty);
                }
                self.project(base, Proj::Deref, ty)
            }
            Some(PlaceKind::Static) => {
                let Some(Def::Static(item, mutbl)) = self.expr_def(expr) else {
                    return Err(self.unsupported(expr, "an AIR path that does not denote a place"));
                };
                let facts =
                    self.adts.static_item(item).ok_or(BuildError::NoStatic { expr, item })?;
                if facts.extern_weak {
                    return Err(malformed("an extern_weak static lowered as a memory place"));
                }
                let ground = self.ground_row(ty)?;
                let ptr = self.new_type(PNode::Ptr(mutbl, ground))?;
                let item = self.item(item, ref_kind::STATIC)?;
                if facts.thread_local {
                    self.air.0.refs.get_mut(item.index())
                        .ok_or(malformed("an AIR thread-local reference"))?.flags |= ref_flags::IS_THREAD_LOCAL;
                }
                let addr = self.constant(ptr, ConstKind::StaticAddr(item))?;
                let tmp = self.temp(ptr, expr)?;
                let value = if facts.thread_local {
                    let Operand::Const(id) = addr else {
                        return Err(malformed("a static address constant"));
                    };
                    Value::ThreadLocalAddr(id)
                } else {
                    Value::Use(addr)
                };
                self.assign(tmp, value, self.span(expr))?;
                self.project(tmp, Proj::Deref, ty)
            }
            None => {
                let msg = if matches!(form, Expr::Path(_)) {
                    "an AIR path that does not denote a place"
                } else {
                    "an expression that is not an AIR place"
                };
                Err(self.unsupported(expr, msg))
            }
        }
    }

    fn call_place_method(
        &mut self,
        expr: ExprId,
        place: PlaceId,
        result: AirTy,
        mutbl: Mutbl,
        method: ItemKey,
        type_args: List,
        index: Option<ExprId>,
    ) -> Result<PlaceId, BuildError> using alloc: Alloc<'a> {
        let span = self.span(expr);
        let self_ty = self.ground_row(self.place_row(place)?.ty)?;
        let receiver_ty = self.new_type(PNode::Ref(mutbl, self_ty))?;
        let receiver = self.temp(receiver_ty, expr)?;
        self.borrow(receiver, place, Self::borrow_kind(mutbl), span)?;
        let receiver = self.consume(receiver)?;
        let result_ty = self.ground_row(result)?;
        let reference = self.new_type(PNode::Ref(mutbl, result_ty))?;
        let output = self.temp(reference, expr)?;
        let callee = self.direct_callee(method, type_args, true)?;
        if let Some(index) = index {
            let arg = self.operand(index)?;
            self.emit_call(callee, &[receiver, arg], &[], Some(output), expr)?;
        } else {
            self.emit_call(callee, &[receiver], &[], Some(output), expr)?;
        }
        self.project(output, Proj::Deref, result)
    }

    pub(super) fn place_base(&mut self, expr: ExprId) -> Result<PlaceId, BuildError>
using alloc: Alloc<'a> {
        let expr = self.unadjusted_parens(expr)?;
        if self.adjustments(expr).is_empty() && self.classify_place_expr(expr)?.is_some() {
            self.place(expr)
        } else {
            let operand = self.operand(expr)?;
            self.to_place(operand, expr)
        }
    }

    fn operator_reference(
        &mut self,
        expr: ExprId,
        mutbl: Mutbl,
        kind: BorrowKind,
    ) -> Result<(Operand, u32), BuildError> using alloc: Alloc<'a> {
        let place = self.place_base(expr)?;
        let pointee = self.ground_row(self.place_row(place)?.ty)?;
        let ty = self.new_type(PNode::Ref(mutbl, pointee))?;
        let reference = self.temp(ty, expr)?;
        let loan = self.borrow(reference, place, kind, self.span(expr))?;
        Ok((Operand::Move(reference), loan))
    }

    /// Fold only a direct usize constant, using the same ground arguments as Stage B.
    fn fixed_index(
        &mut self, operand: Operand, len: u128,
    ) -> Result<Option<Proj>, BuildError> using alloc: Alloc<'a> {
        let Operand::Const(id) = operand else { return Ok(None) };
        let width = self.adts.target_layout().ptr_bytes;
        let kind = self.air.0.consts.get(id.index())
            .ok_or(malformed("an AIR index constant"))?.kind;
        let bits = if let ConstKind::Scalar { bits } = kind {
            bits
        } else {
            let record = if let ConstKind::Anon(index) = kind {
                self.adts.const_block_record(self.body.owner, ExprId(index), self.subst.args)
            } else if let ConstKind::Item { item, args } = kind {
                let args = self.air.0.tys.view().list(args)
                    .ok_or(malformed("array index constant arguments"))?;
                let ground = &mut self.expr_scratch.0.ground;
                let mark = ground.len();
                for arg in args {
                    ground.push(*self.ground_types.get(arg.index())
                        .ok_or(malformed("an array index constant argument type"))?);
                }
                let &key = self.refs.get(item.index())
                    .ok_or(malformed("an array index constant item"))?;
                let args = ground.get(mark..).ok_or(malformed("an array index argument mark"))?;
                let record = self.adts.const_record(key, args);
                ground.truncate(mark);
                record
            } else {
                return Ok(None);
            };
            let Some(record) = record else { return Ok(None) };
            if record.allocs() != 1 {
                return Ok(None);
            }
            let Some(bits) = scalar_record_bits(record, usize::from(width.bytes()), width)? else {
                return Ok(None);
            };
            bits
        };
        // Check the full scalar against the target before narrowing either AIR projection field.
        if bits >= len || len >= (1u128 << width.bits()) {
            return Ok(None);
        }
        // Both AIR fields are u32. A large index can still fit when measured
        // from the end of the fixed array. Otherwise retain the checked path.
        if let Ok(min_length) = u32::try_from(bits + 1) {
            return Ok(Some(Proj::ConstIndex {
                offset: min_length - 1, min_length, from_end: false,
            }));
        }
        let Ok(offset) = u32::try_from(len - bits) else { return Ok(None) };
        Ok(Some(Proj::ConstIndex {
            offset, min_length: offset, from_end: true,
        }))
    }

    fn literal(&mut self, expr: ExprId, lit: Lit) -> Result<Operand, BuildError>
using alloc: Alloc<'a> {
        let ty = self.check_type(self.raw_ty(expr)?)?;
        let owner = self.body.owner;
        // Literal payloads are stored by source id even after projection compacts AIR inputs.
        let source = self.body.source_expr(expr);
        let missing = BuildError::NoLiteralValue { expr: source };
        let kind = match lit {
            Lit::Bool(value) => ConstKind::Scalar { bits: u128::from(value) },
            Lit::Int(_) => {
                let bits = self
                    .body
                    .call_arg_ints
                    .iter()
                    .find(|&(key, _)| *key == expr)
                    .map(|&(_, v)| v)
                    .or_else(|| self.adts.int_lit(owner, source))
                    .ok_or(missing)?;
                ConstKind::Scalar { bits }
            }
            Lit::Float(_) => {
                ConstKind::Scalar { bits: self.adts.float_lit(owner, source).ok_or(missing)? }
            }
            Lit::Char => ConstKind::Scalar { bits: self.adts.int_lit(owner, source).ok_or(missing)? },
            Lit::Str | Lit::ByteStr(_) | Lit::CStr => {
                let adts = self.adts;
                let data = if matches!(lit, Lit::Str) {
                    adts.str_lit(owner, source).map(str::as_bytes)
                } else {
                    adts.byte_str(owner, source)
                }
                .ok_or(missing)?;
                let start = ix(self.air.0.data.len())?;
                self.air.0.data.extend_from_slice(data);
                if matches!(lit, Lit::CStr) {
                    self.air.0.data.push(0);
                }
                let bytes = Range { start, end: ix(self.air.0.data.len())? };
                if matches!(lit, Lit::CStr) {
                    ConstKind::CStr(bytes)
                } else {
                    ConstKind::Bytes(bytes)
                }
            }
        };
        self.constant(ty, kind)
    }

    pub(super) fn expr_def(&self, expr: ExprId) -> Option<Def> {
        expr_def(self.checked, expr)
    }

    fn callee_of(&self, expr: ExprId) -> Result<Option<(ItemKey, List)>, BuildError> {
        let rows = self.checked.callees.column::<0>();
        let row = rows.partition_point(|&e| e < expr);
        if rows.get(row) != Some(&expr) {
            return Ok(None);
        }
        let &item = self.checked.callees.column::<1>().get(row)
            .ok_or(malformed("a checked callee without an item"))?;
        let &args = self.checked.callees.column::<2>().get(row)
            .ok_or(malformed("a checked callee without arguments"))?;
        Ok(Some((item, args)))
    }

    pub(super) fn ground_args(&mut self, args: List) -> Result<List, BuildError> using alloc: Alloc<'a> {
        let types = self.checked.types.view();
        let args = types.list(args).map_err(BuildError::Erasure)?;
        let mark = self.expr_scratch.0.ground.len();
        for &ty in args {
            let ground = self.ground_type(ty)?;
            self.expr_scratch.0.ground.push(ground);
        }
        let result = self.subst
            .ground
            .intern_list(self.expr_scratch.0.ground.get(mark..)
                .ok_or(malformed("a call argument mark"))?)
            .map_err(BuildError::Erasure);
        self.expr_scratch.0.ground.truncate(mark);
        result
    }

    pub(super) fn direct_callee(
        &mut self,
        key: ItemKey,
        args: List,
        method: bool,
    ) -> Result<CalleeId, BuildError> using alloc: Alloc<'a> {
        let air_args = self.type_list(args, 0)?;
        let row = if self.adts.intrinsic(key).is_some() {
            let item = self.item(key, ref_kind::INTRINSIC)?;
            Callee::Intrinsic { item, args: air_args }
        } else if method {
            let item = self.item(key, ref_kind::METHOD)?;
            Callee::Method { item, args: air_args }
        } else {
            let item = self.item(key, ref_kind::FN)?;
            Callee::FnItem { item, args: air_args }
        };
        self.callee(row, super::CalleeTarget::Direct(Instance { item: key, args }))
    }

    pub(super) fn emit_call(
        &mut self,
        callee: CalleeId,
        args: &[Operand],
        using_args: &[Operand],
        dest: Option<PlaceId>,
        expr: ExprId,
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        let args = self.ops(args)?;
        let using_args = self.ops(using_args)?;
        self.emit_call_ranges(callee, args, using_args, dest, expr, false)
    }

    pub(super) fn commit_operands(&mut self, mark: usize) -> Result<Range, BuildError>
    using alloc: Alloc<'a> {
        let start = ix(self.air.0.operands.len())?;
        let operands = self.expr_scratch.0.operands.get(mark..)
            .ok_or(malformed("an invalid call operand mark"))?;
        self.air.0.operands.extend_from_slice(operands);
        self.expr_scratch.0.operands.truncate(mark);
        Ok(Range { start, end: ix(self.air.0.operands.len())? })
    }

    pub(super) fn callee_row(&self, id: CalleeId) -> Result<Callee, BuildError> {
        self.air.0.callees.get(id.index()).copied().ok_or(malformed("an AIR callee index"))
    }

    fn resolved_call_passes_alloc(
        &mut self, expr: ExprId, callee: CalleeId, using_args: Range,
    ) -> Result<CallAlloc, BuildError> {
        let Some(super::CalleeTarget::Direct(instance)) = self.callees.get(callee.index()) else {
            return Ok(CallAlloc::None);
        };
        let rows = self.checked.call_using_args_of(expr);
        let count = idx(using_args.len());
        let classify = |this: &Self, i: usize, eligible: bool| -> Result<CallAlloc, BuildError> {
            let args = this.air.0.operands.get(using_args.range()).ok_or(malformed("AIR capability operands"))?;
            if eligible && rows.len() == count
                && let Some(row) = rows.get(i)
                && idx(row.ordinal) == i
                && matches!(row.pass, UsingPassMode::CopyLocal | UsingPassMode::Convert { .. })
                && let Some(Operand::Copy(p) | Operand::Move(p)) = args.get(i)
                && this.is_active_provider(*p)
                && let Some(region) = this.active_alloc_region()
            {
                return Ok(CallAlloc::Active { region, ordinal: i });
            }
            Ok(CallAlloc::Foreign)
        };
        if instance.item == self.body.owner && let Some((i, mutbl)) = self.own_alloc_ordinal {
            return classify(self, i, mutbl == Mutbl::Not);
        }
        if let Some(params) = self.adts.using_params(instance.item) {
            let Some((i, param)) = params.iter().enumerate().find(|(_, p)| p.cap() == UsingCap::Alloc) else {
                return Ok(CallAlloc::None);
            };
            return classify(self, i, param.mutbl == Mutbl::Not && params.len() == count);
        }
        // Synthetic calls (including Provide conversions) share the outer
        // expression but do not pass its implicit arguments.
        if count == 0 {
            return Ok(CallAlloc::None);
        }
        if rows.len() != count {
            return Err(malformed("a call with mismatched resolved capabilities"));
        }
        // Frontends without signatures still identify alloc by binding and target type.
        for (i, row) in rows.iter().enumerate() {
            if matches!(row.pass, UsingPassMode::CopyLocal | UsingPassMode::Convert { .. })
                && matches!(self.pat(row.binding)?, Pat::Bind { name: blaze_typeck::UsingParam::ALLOC_NAME, .. })
            {
                let target = self.ground_type(row.target_ty)?;
                if crate::body_layout::is_canonical_alloc(
                    self.adts.type_names(), target, self.subst.ground.view(),
                )? || self.adts.is_bump_alloc(target, self.subst.ground)
                {
                    return classify(self, i, self.is_active_provider(self.binding(row.binding)?));
                }
            }
        }
        Ok(CallAlloc::None)
    }

    pub(super) fn emit_call_ranges(
        &mut self,
        callee: CalleeId,
        args: Range,
        using_args: Range,
        dest: Option<PlaceId>,
        expr: ExprId,
        closure_dispatch: bool,
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        let span = self.span(expr);
        let next = if let Some(dest) = dest {
            let ty = self.place_row(dest)?.ty;
            (!matches!(self.node(ty)?, PNode::Never))
                .then(|| self.block(BlockKind::Normal))
                .transpose()?
        } else {
            None
        };
        let unwind = self.unwind(self.work.0.live.len(), span)?;
        let dest = dest.filter(|_| next.is_some());
        let row = if matches!(self.callee_row(callee)?, Callee::Intrinsic { .. })
            && using_args.is_empty()
        {
            StmtKind::Intrinsic { callee, args, dest, next, unwind }
        } else {
            StmtKind::CallPoly {
                callee,
                witness_args: Range::EMPTY,
                using_args,
                args,
                dest,
                next,
                unwind,
            }
        };
        let call_alloc = self.resolved_call_passes_alloc(expr, callee, using_args)?;
        self.emit_with_call_binding(row, span, call_alloc, closure_dispatch)?;
        if let Some(next) = next {
            self.begin(next)?;
        }
        Ok(())
    }

    fn default_argument(
        &mut self,
        expr: ExprId,
        item: ItemKey,
        args: List,
        slot: usize,
        sig: Option<blaze_typeck::FnSig<'_>>,
    ) -> Result<Operand, BuildError> using alloc: Alloc<'a> {
        let default = self.adts.fn_param_default(item, slot).ok_or_else(|| {
            self.unsupported(expr, "missing Adts::fn_param_default for an omitted argument")
        })?;
        let sig = sig.ok_or_else(|| {
            self.unsupported(expr, "missing Adts::fn_call_sig for an omitted argument")
        })?;
        let input = *sig.inputs.get(slot).ok_or(malformed("a default outside the signature"))?;
        let ground = self.ground_member(sig.types, input, args)?;
        let ty = self.air_type(ground)?;
        match default {
            crate::ParamDefault::Scalar(bits) => {
                use blaze_typeck::FloatTy;

                let node = self.node(ty)?;
                let is_char = self.unrefined_node(ty)? == PNode::Char;
                let shape = if is_char {
                    Some((32, false))
                } else {
                    self.int_shape(ty)?
                };
                let valid = if node == PNode::Bool {
                    bits <= 1
                } else if let PNode::Float(float) = node {
                    match float {
                        FloatTy::F16 => u16::try_from(bits).is_ok(),
                        FloatTy::F32 => u32::try_from(bits).is_ok(),
                        FloatTy::F64 => u64::try_from(bits).is_ok(),
                        FloatTy::F128 => true,
                    }
                } else if let Some((width, signed)) = shape {
                    // Check width before WrappingRange masks the two's-complement bits.
                    let mask = crate::layout::mask(width);
                    if bits > mask
                        || (is_char && !u32::try_from(bits).is_ok_and(|n| char::from_u32(n).is_some()))
                    {
                        false
                    } else if let PNode::Pat(base, ranges) = node {
                        let types = self.subst.ground.view();
                        let bounds = types.list(ranges).map_err(BuildError::Erasure)?;
                        if bounds.is_empty() || !matches!(
                            types.node(base).map_err(BuildError::Erasure)?,
                            PNode::Int(_) | PNode::Uint(_) | PNode::Char
                        ) {
                            return Err(malformed("unverifiable scalar parameter default refinement"));
                        }
                        let bound = |id: PTy| {
                            let PNode::ConstValue { ty, bits } = types.node(id).map_err(BuildError::Erasure)? else {
                                return Err(malformed("non-constant scalar parameter default bound"));
                            };
                            // Portable negative isize bounds may be sign-extended to 128 bits.
                            let normalized = bits & mask;
                            let fits = bits == normalized
                                || (signed && crate::layout::sign_extend(normalized, width) == i128::from_le_bytes(bits.to_le_bytes()));
                            if ty != base || !fits {
                                return Err(malformed("mismatched scalar parameter default bound"));
                            }
                            Ok(normalized)
                        };
                        // Validate later bounds even after a match.
                        let mut member = false;
                        for pair in bounds.chunks(2) {
                            let [lo, hi] = pair else {
                                return Err(malformed("unpaired scalar parameter default bound"));
                            };
                            let range = crate::layout::WrappingRange {
                                start: bound(*lo)?,
                                end: bound(*hi)?,
                            };
                            if is_char && !range.is_char_range() {
                                return Err(malformed("invalid char range for scalar parameter default"));
                            }
                            member |= range.contains(bits, width);
                        }
                        member
                    } else {
                        true
                    }
                } else {
                    false
                };
                if !valid {
                    return Err(malformed("invalid scalar parameter default for the declared input"));
                }
                self.constant(ty, ConstKind::Scalar { bits })
            }
            crate::ParamDefault::Thunk(key) => {
                let thunk = self.direct_callee(key, args, false)?;
                let tmp = self.temp(ty, expr)?;
                self.emit_call(thunk, &[], &[], Some(tmp), expr)?;
                self.consume(tmp)
            }
        }
    }

    fn call(
        &mut self,
        expr: ExprId,
        dest: Option<PlaceId>,
        callee: Option<ExprId>,
        receiver: Option<ExprId>,
        args: List,
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        let expressions = self
            .body
            .expr_lists
            .get(super::list_range(args)?)
            .ok_or(malformed("call argument expressions"))?;
        if let Some(Def::Ctor { kind: CtorKind::Tuple, variant, .. }) =
            callee.and_then(|callee| self.expr_def(callee))
        {
            let dest = dest.ok_or(BuildError::Become { expr, why: BecomeRefusal::Ctor })?;
            return self.aggregate(expr, dest, expressions, AggregateKind::Adt(variant));
        }
        let checked = self.callee_of(expr)?;
        let through_fn_trait = checked.map_or(false, |(item, _)| {
            [FnTrait::Fn, FnTrait::FnMut, FnTrait::FnOnce]
                .into_iter()
                .any(|which| self.adts.fn_trait_method(which) == Some(item))
        });
        let mut prefix = None;
        let mut overloaded = false;
        let direct = match callee {
            Some(callee) => {
                let ty = self.adjusted_type(callee)?;
                let node = self.node(ty)?;
                if let PNode::FnDef(item, args) = node {
                    // The type determines the target, but computing the function
                    // item can still run code or check a place (e.g. table[i]()).
                    let value = self.unadjusted_parens(callee)?;
                    if !matches!(self.expr(value)?, Expr::Path(_)) || !self.adjustments(value).is_empty() {
                        self.discard(value)?;
                        if self.current.is_none() {
                            return Ok(());
                        }
                    }
                    match checked {
                        Some((resolved, written)) if !through_fn_trait => {
                            Some((resolved, self.ground_args(written)?))
                        }
                        Some(_) | None => Some((item, args)),
                    }
                } else if matches!(node, PNode::FnPtr(..)) {
                    None
                } else if matches!(node, PNode::Closure { .. }) && !through_fn_trait && dest.is_some() {
                    prefix = Some(self.closure_callee(callee, ty)?);
                    None
                } else {
                    if dest.is_none() {
                        return Err(BuildError::Become { expr, why: BecomeRefusal::CalleeNotFn });
                    }
                    overloaded = through_fn_trait;
                    match checked {
                        Some((key, written)) => Some((key, self.ground_args(written)?)),
                        None => None,
                    }
                }
            }
            None => {
                let (key, written) = checked.ok_or(malformed("a method call without a resolved callee"))?;
                Some((key, self.ground_args(written)?))
            }
        };
        if let (None, Some((item, _))) = (dest, direct) {
            if self.adts.intrinsic(item).is_some() || self.adts.witness_builtin(item).is_some() {
                return Err(BuildError::Become { expr, why: BecomeRefusal::Intrinsic });
            }
            if self.adts.c_variadic(item).is_some() {
                return Err(BuildError::Become { expr, why: BecomeRefusal::CVariadic });
            }
        }
        if let (Some((item, args)), Some(dest)) = (direct, dest) {
            if receiver.is_none() && expressions.is_empty() {
                if let Some(value) = self.layout_builtin(expr, dest, item, args)? {
                    return self.assign(dest, value, self.span(expr));
                }
            }
            if matches!(self.adts.intrinsic(item), Some(Intrinsic::Table(Which::ConstEvalSelect))) {
                return self.const_eval_select(expr, dest, receiver, expressions);
            }
        }
        let function = callee;
        let callee = match (prefix, direct) {
            (Some((callee, _)), _) => callee,
            (None, Some((key, args))) => self.direct_callee(key, args, receiver.is_some() || overloaded)?,
            (None, None) => {
                let expr =
                    callee.ok_or(malformed("an indirect call without a callee expression"))?;
                let value = self.operand(expr)?;
                let value = self.freeze(value, expr)?;
                self.callee(Callee::Value(value), super::CalleeTarget::Indirect)?
            }
        };
        // Both closure_method_instance and checked Fn* calls use [Self, Args].
        // AIR already passes the receiver separately and flattens Args.
        let mut ground_inputs = None;
        let spread_tuple = if prefix.is_some() || overloaded {
            let Some(super::CalleeTarget::Direct(instance)) = self.callees.get(callee.index()) else {
                return Err(malformed("an indirect Fn trait method instance"));
            };
            let ground = self.subst.ground.view();
            let [_, tuple] = ground.list(instance.args).map_err(BuildError::Erasure)? else {
                return Err(malformed("an Fn trait call without Self and Args"));
            };
            let PNode::Tuple(inputs) = ground.node(*tuple).map_err(BuildError::Erasure)? else {
                return Err(malformed("non-tuple Args in an Fn trait call"));
            };
            if crate::u32_to_usize(inputs.len) != expressions.len() {
                return Err(malformed("an Fn trait call with inconsistent argument count"));
            }
            ground_inputs = Some(inputs);
            false
        } else if let Callee::Value(value) = self.callee_row(callee)? {
            if let PNode::FnPtr(types, header) = self.node(self.operand_type(value)?)? {
                let len = types.len.checked_sub(1).ok_or(malformed("a function pointer without an output"))?;
                ground_inputs = Some(List { len, ..types });
                header.abi == blaze_typeck::Abi::RustCall
            } else {
                false
            }
        } else {
            direct.is_some_and(|(key, _)| self.adts.abi(key) == Some(Abi::RustCall))
        };
        let activation_mark = self.expr_scratch.0.activations.len();
        let mark = self.expr_scratch.0.operands.len();
        if let Some((_, receiver)) = prefix {
            self.expr_scratch.0.operands.push(receiver);
        }
        if overloaded {
            let receiver = function.ok_or(malformed("an overloaded call without a receiver"))?;
            let arg = self.call_argument(receiver)?;
            self.expr_scratch.0.operands.push(arg);
        }
        if let Some(receiver) = receiver {
            let arg = self.call_argument(receiver)?;
            self.expr_scratch.0.operands.push(arg);
        }
        let written = self.expr_scratch.0.operands.len();
        let offset = usize::from(receiver.is_some());
        let adts = self.adts;
        let ordinary = direct.filter(|_| !overloaded);
        // A recursive call can reuse the owner's declaration even when the
        // adapter supplies only ABI metadata. Ground it with the call's args.
        let sig = ordinary.and_then(|(item, _)| {
            adts.fn_call_sig(item).or_else(|| self.owner_sig.filter(|_| item == self.body.owner).copied())
        });
        let plan = ordinary.and_then(|_| adts.call_arg_binding(self.body.owner, self.body.source_expr(expr)));
        let invalid = || malformed("inconsistent checked call argument binding");
        if let Some(plan) = plan {
            if plan.source_order.len() != expressions.len()
                || sig.is_some_and(|s| s.explicit_input_count().checked_sub(offset) != Some(plan.param_to_source.len()))
            {
                return Err(invalid());
            }
        }
        for (i, &arg) in expressions.iter().enumerate() {
            let index = ix(i)?;
            if direct
                .map_or(false, |(key, _)| self.adts.legacy_const_generics(key).contains(&index))
            {
                if plan.is_some() {
                    return Err(invalid());
                }
                continue;
            }
            let param = if let Some(plan) = plan {
                let row = plan.source_order.get(i).ok_or_else(invalid)?;
                if row.source_index != i || row.expr != self.body.source_expr(arg)
                    || plan.param_to_source.get(row.param_index) != Some(&i)
                {
                    return Err(invalid());
                }
                row.param_index
            } else {
                self.expr_scratch.0.operands.len().checked_sub(written).ok_or_else(invalid)?
            };
            let constant = if param == 2
                && direct.map_or(false, |(key, _)| {
                    matches!(
                        self.adts.intrinsic(key),
                        Some(Intrinsic::Table(Which::Simd(SimdOp::Shuffle)))
                    )
                })
            {
                self.constant_operand(arg, None)?
            } else {
                None
            };
            let operand = match constant {
                Some(operand) => operand,
                None => self.call_argument(arg)?,
            };
            let slot = param.checked_add(offset).ok_or_else(invalid)?;
            let target = if (sig.is_none() && ground_inputs.is_none()) || !self.is_integer(self.operand_type(operand)?)? {
                None
            } else if let (Some(sig), Some((_, args))) = (sig.filter(|s| slot < s.explicit_input_count()), ordinary) {
                let input = *sig.inputs.get(slot).ok_or_else(invalid)?;
                Some(self.ground_member(sig.types, input, args)?)
            } else if let Some(inputs) = ground_inputs {
                self.subst.ground.view().list(inputs).map_err(BuildError::Erasure)?.get(slot).copied()
            } else {
                None
            };
            let operand = if let Some(target) = target {
                let ty = self.air_type(target)?;
                self.widen_integer(operand, ty, arg)?
            } else {
                operand
            };
            self.expr_scratch.0.operands.push(operand);
        }
        // Freeze every supplied argument in source order before evaluating any
        // defaults. Only permute this call's written interval, never its receiver.
        if let Some((item, args)) = ordinary {
            if let Some(plan) = plan {
                let end = self.expr_scratch.0.operands.len();
                for (param, &source) in plan.param_to_source.iter().enumerate() {
                    let value = if source == usize::MAX {
                        self.default_argument(expr, item, args, param.checked_add(offset).ok_or_else(invalid)?, sig)?
                    } else {
                        if plan.source_order.get(source).map(|row| row.param_index) != Some(param) {
                            return Err(invalid());
                        }
                        *self.expr_scratch.0.operands.get(written..end)
                            .and_then(|values| values.get(source)).ok_or_else(invalid)?
                    };
                    self.expr_scratch.0.operands.push(value);
                }
                let values = &mut self.expr_scratch.0.operands;
                values.copy_within(end.., written);
                values.truncate(written.checked_add(plan.param_to_source.len()).ok_or_else(invalid)?);
            } else if let Some(sig) = sig {
                let supplied = self.expr_scratch.0.operands.len().checked_sub(mark).ok_or_else(invalid)?;
                for slot in supplied..sig.explicit_input_count() {
                    let value = self.default_argument(expr, item, args, slot, Some(sig))?;
                    self.expr_scratch.0.operands.push(value);
                }
            }
        }
        if spread_tuple && self.expr_scratch.0.operands.len() > written {
            let tuple = self.expr_scratch.0.operands.pop().ok_or_else(invalid)?;
            self.spread_call_tuple(tuple, expressions.last().copied().unwrap_or(expr))?;
        }
        let explicit = self.expr_scratch.0.operands.len().checked_sub(mark)
            .ok_or(malformed("an invalid explicit argument mark"))?;
        for row in self.checked.call_using_args_of(expr) {
            let target = self.check_type(row.target_ty)?;
            let operand = match row.pass {
                UsingPassMode::CopyLocal => {
                    let place = self.binding(row.binding)?;
                    self.consume(place)?
                }
                UsingPassMode::Borrow { mutbl } | UsingPassMode::Reborrow { mutbl } => {
                    let place = self.binding(row.binding)?;
                    let place = if matches!(row.pass, UsingPassMode::Reborrow { .. }) {
                        let PNode::Ref(_, pointee) =
                            self.node(self.place_row(place)?.ty)?
                        else {
                            return Err(malformed(
                                "an implicit capability reborrow of a non-reference",
                            ));
                        };
                        let pointee = self.air_type(pointee)?;
                        self.project(place, Proj::Deref, pointee)?
                    } else {
                        place
                    };
                    let tmp = self.temp(target, expr)?;
                    self.borrow(tmp, place, Self::borrow_kind(mutbl), self.span(expr))?;
                    self.consume(tmp)?
                }
                UsingPassMode::Unsize { reborrow } | UsingPassMode::Convert { reborrow, .. } => {
                    let place = self.binding(row.binding)?;
                    let source = if reborrow {
                        let PNode::Ref(_, pointee) =
                            self.node(self.place_row(place)?.ty)?
                        else {
                            return Err(malformed(
                                "an implicit capability conversion reborrow of a non-reference",
                            ));
                        };
                        let pointee = self.air_type(pointee)?;
                        self.project(place, Proj::Deref, pointee)?
                    } else {
                        place
                    };
                    let source_ground =
                        self.ground_row(self.place_row(source)?.ty)?;
                    let ref_ty = self.new_type(PNode::Ref(Mutbl::Not, source_ground))?;
                    let tmp = self.temp(ref_ty, expr)?;
                    self.borrow(tmp, source, BorrowKind::Shared, self.span(expr))?;
                    let ref_op = self.consume(tmp)?;
                    if let UsingPassMode::Convert { fn_key, .. } = row.pass {
                        // Match typeck's Provide<C> obligation: [Self, C] and one &Self receiver.
                        let capability = self.ground_row(target)?;
                        let args = self.subst.ground.intern_list(&[source_ground, capability])
                            .map_err(BuildError::Erasure)?;
                        let provide = self.direct_callee(fn_key, args, true)?;
                        let output = self.temp(target, expr)?;
                        let active = self.is_active_provider(place);
                        self.emit_call(provide, &[ref_op], &[], Some(output), expr)?;
                        if active {
                            self.set_provider_region(output, self.active_alloc_region())?;
                        }
                        self.consume(output)?
                    } else {
                        self.cast_value(expr, ref_op, target, CastKind::Unsize)?
                    }
                }
                UsingPassMode::CanonicalDefault { witness_adt, by_ref } => {
                    self.lower_canonical_default_using(expr, target, witness_adt, by_ref)?
                }
            };
            self.expr_scratch.0.operands.push(operand);
        }
        for i in activation_mark..self.expr_scratch.0.activations.len() {
            let &loan = self.expr_scratch.0.activations.get(i)
                .ok_or(malformed("a missing two-phase activation"))?;
            self.emit(StmtKind::TwoPhaseActivate(loan), self.span(expr))?;
        }
        self.expr_scratch.0.activations.truncate(activation_mark);
        let args = self.commit_operands(mark)?;
        let split = args.start.checked_add(ix(explicit)?)
            .filter(|&split| split <= args.end)
            .ok_or(malformed("explicit arguments outside the call operand range"))?;
        let explicit_args = Range { end: split, ..args };
        let using_args = Range { start: split, ..args };
        if dest.is_some() {
            return self.emit_call_ranges(callee, explicit_args, using_args, dest, expr, prefix.is_some());
        }
        // A tail call bypasses both CallPoly write tracking and return_now.
        // Check the two ranges before cleanup and the terminal move resets.
        let call_alloc = self.resolved_call_passes_alloc(expr, callee, using_args)?;
        let origin = self.call_origin(
            self.ret, explicit_args, using_args, call_alloc, self.callee_row(callee)?, false,
        )?;
        if let (Some(ret), Some(entry)) = (self.ret, self.entry_alloc_region)
            && self.ty_is_contextual(self.ground_row(self.place_row(ret)?.ty)?)?
        {
            // A neutral constructor takes its region from the caller too.
            let result = if origin == OriginRegion::Unwritten {
                self.active_alloc_region().map_or(OriginRegion::Unwritten, OriginRegion::Exact)
            } else {
                origin
            };
            if result != OriginRegion::Exact(entry) {
                return Err(BuildError::UnsupportedSig { what: super::WRONG_ALLOC_DROP });
            }
            self.record_origin(ret, result)?;
            self.record_checked_return(ret, entry)?;
        }
        self.emit_tail_call(callee, args, expr)
    }

    /// Synthesizes a zero-sized canonical default behavioral-trait witness at a call site
    /// (`UsingPassMode::CanonicalDefault`), passing 0 bytes at runtime when passed by value
    /// (`CallPass::Ignore` in Stage B) or borrowing/unsizing a temporary ZST witness when passed
    /// by `&O` / `&dyn Trait`.
    fn lower_canonical_default_using(
        &mut self,
        expr: ExprId,
        target: AirTy,
        witness_adt: ItemKey,
        by_ref: bool,
    ) -> Result<Operand, BuildError> using alloc: Alloc<'a> {
        let span = self.span(expr);
        if !by_ref {
            let tmp = self.synthesize_zst_using(expr, target)?;
            return self.consume(tmp);
        }
        let PNode::Ref(_, pointee) = self.node(target)? else {
            return Err(malformed(
                "a by-ref canonical default capability with non-reference target",
            ));
        };
        let pointee_air = self.air_type(pointee)?;
        if matches!(self.node(pointee_air)?, PNode::Dynamic(_)) {
            let witness_node = if witness_adt == ItemKey(0) {
                PNode::Tuple(List::EMPTY)
            } else {
                PNode::Adt(witness_adt, List::EMPTY)
            };
            let witness_ground = self
                .subst
                .ground
                .intern(witness_node)
                .map_err(BuildError::Erasure)?;
            let witness_air = self.air_type(witness_ground)?;
            let witness_place = self.synthesize_zst_using(expr, witness_air)?;
            let ref_ground = self
                .subst
                .ground
                .intern(PNode::Ref(Mutbl::Not, witness_ground))
                .map_err(BuildError::Erasure)?;
            let ref_air = self.air_type(ref_ground)?;
            let ref_tmp = self.temp(ref_air, expr)?;
            self.borrow(ref_tmp, witness_place, BorrowKind::Shared, span)?;
            let ref_op = self.consume(ref_tmp)?;
            self.cast_value(expr, ref_op, target, CastKind::Unsize)
        } else {
            let witness_place = self.synthesize_zst_using(expr, pointee_air)?;
            let ref_tmp = self.temp(target, expr)?;
            self.borrow(ref_tmp, witness_place, BorrowKind::Shared, span)?;
            self.consume(ref_tmp)
        }
    }

    fn synthesize_zst_using(&mut self, expr: ExprId, ty: AirTy) -> Result<PlaceId, BuildError>
    using alloc: Alloc<'a>
    {
        let kind = if matches!(self.node(ty)?, PNode::Tuple(_)) {
            AggregateKind::Tuple
        } else {
            AggregateKind::Adt(0)
        };
        let tmp = self.temp(ty, expr)?;
        self.assign(
            tmp,
            Value::Aggregate { kind, ty, operands: Range::EMPTY },
            self.span(expr),
        )?;
        Ok(tmp)
    }

    fn lower_become(&mut self, value: ExprId) -> Result<(), BuildError> using alloc: Alloc<'a> {
        let refuse = |expr, why| BuildError::Become { expr, why };
        if self.ready.is_some() {
            return Err(refuse(value, BecomeRefusal::Coroutine));
        }
        let mut call = value;
        let mut parens = 0;
        while let Expr::Paren(inner) = self.expr(call)? {
            if parens == 16 {
                return Err(refuse(value, BecomeRefusal::Parens));
            }
            call = inner;
            parens += 1;
        }
        if !self.adjustments(value).is_empty() || !self.adjustments(call).is_empty() {
            return Err(refuse(value, BecomeRefusal::Adjusted));
        }
        let form = self.expr(call)?;
        if let Expr::Call { callee, args } = form {
            self.call(call, None, Some(callee), None, args)
        } else if let Expr::MethodCall { receiver, args, .. } = form {
            self.call(call, None, None, Some(receiver), args)
        } else {
            Err(refuse(value, BecomeRefusal::NotACall))
        }
    }

    fn emit_tail_call(&mut self, callee: CalleeId, args: Range, expr: ExprId) -> Result<(), BuildError>
using alloc: Alloc<'a> {
        let pointer = match self.callee_row(callee)? {
            Callee::Value(value) => {
                if matches!(self.node(self.operand_type(value)?)?, PNode::FnPtr(_, header) if header.c_variadic) {
                    return Err(BuildError::Become { expr, why: BecomeRefusal::CVariadic });
                }
                Some(value)
            }
            Callee::WitnessMethod { .. } => {
                return Err(BuildError::Become { expr, why: BecomeRefusal::DynMethod });
            }
            Callee::FnItem { .. } | Callee::Method { .. } | Callee::Intrinsic { .. } => None,
        };
        let span = self.span(expr);
        // Keep the already evaluated argument homes across the caller's cleanup.
        // Putting them first also leaves them live on a destructor's unwind edge.
        let operands = self.air.0.operands.get(args.range())
            .ok_or(malformed("tail call operands"))?;
        let kept = |live: &super::Live| -> Result<bool, BuildError> {
            let local = self.place_row(live.place)?.local;
            for operand in operands.iter().copied().chain(pointer) {
                if let Operand::Copy(place) | Operand::Move(place) = operand {
                    if self.place_row(place)?.local == local {
                        return Ok(true);
                    }
                }
            }
            Ok(false)
        };
        let mut ordered = super::scratch(CapVec::with_capacity(self.work.0.live.len()), alloc);
        for live in self.work.0.live.iter() {
            if kept(live)? {
                ordered.push(*live);
            }
        }
        let mark = ordered.len();
        for live in self.work.0.live.iter() {
            if !kept(live)? {
                ordered.push(*live);
            }
        }
        for live in ordered.iter_mut() {
            live.cleanup = None;
        }
        blaze_own::swap_linear(&mut self.work.0.live, &mut *ordered);
        let result = self.run_defers(0, span)
            .and_then(|()| self.drop_entries(mark, span))
            .and_then(|()| self.emit(StmtKind::TailCall { callee, args }, span));
        blaze_own::swap_linear(&mut self.work.0.live, &mut *ordered);
        result
    }

    fn spread_call_tuple(
        &mut self,
        operand: Operand,
        expr: ExprId,
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        let ty = self.operand_type(operand)?;
        let PNode::Tuple(fields) = self.node(ty)? else {
            return Err(malformed("a call argument to unpack that is not a tuple"));
        };
        let count = self.subst.ground.view().list(fields).map_err(BuildError::Erasure)?.len();
        if count == 0 {
            return Ok(());
        }
        let tuple = self.to_place(operand, expr)?;
        for field in 0..count {
            let ty = *self.subst.ground.view().list(fields).map_err(BuildError::Erasure)?
                .get(field).ok_or(malformed("a missing call argument tuple field"))?;
            let ty = self.air_type(ty)?;
            let place = self.project(tuple, Proj::Field(ix(field)?), ty)?;
            let value = self.consume(place)?;
            self.expr_scratch.0.operands.push(value);
        }
        Ok(())
    }

    fn const_eval_select(
        &mut self,
        expr: ExprId,
        dest: PlaceId,
        receiver: Option<ExprId>,
        expressions: &[ExprId],
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        let (None, &[tuple, const_fn, runtime_fn]) = (receiver, expressions) else {
            return Err(malformed("a const_eval_select call without three arguments"));
        };
        let operand = self.operand(tuple)?;
        let operand = self.freeze(operand, tuple)?;
        self.operand(const_fn)?;
        let function = self.operand(runtime_fn)?;
        let PNode::FnDef(item, generics) = self.node(self.operand_type(function)?)? else {
            return Err(self.unsupported(expr, "const_eval_select with a run-time function that is not a function item"));
        };
        let mark = self.expr_scratch.0.operands.len();
        self.spread_call_tuple(operand, tuple)?;
        let callee = self.direct_callee(item, generics, false)?;
        let args = self.commit_operands(mark)?;
        self.emit_call_ranges(callee, args, Range { start: args.end, end: args.end }, Some(dest), expr, false)
    }

    fn layout_builtin(
        &mut self,
        expr: ExprId,
        dest: PlaceId,
        item: ItemKey,
        args: List,
    ) -> Result<Option<Value>, BuildError> using alloc: Alloc<'a> {
        let intrinsic = self.adts.intrinsic(item);
        let wrapper = self.adts.witness_builtin(item);
        let size = matches!(intrinsic, Some(Intrinsic::Table(Which::SizeOf)))
            || matches!(wrapper, Some(WitnessBuiltin::SizeOf));
        let align = matches!(intrinsic, Some(Intrinsic::Table(Which::AlignOf)))
            || matches!(wrapper, Some(WitnessBuiltin::AlignOf));
        let drop = matches!(intrinsic, Some(Intrinsic::Table(Which::NeedsDrop)));
        if !size && !align && !drop {
            return Ok(None);
        }
        let types = self.subst.ground.view();
        let [ground] =
            types.list(args).map_err(BuildError::Erasure)?
        else {
            return Err(
                self.unsupported(expr, "a layout intrinsic without exactly one type argument")
            );
        };
        let ground = *ground;
        if drop {
            let needs = self.concrete_needs_drop(ground)?;
            let dest_ty = self.place_row(dest)?.ty;
            let result = self.constant(dest_ty, ConstKind::Scalar { bits: u128::from(needs) })?;
            return Ok(Some(Value::Use(result)));
        }
        let ty = self.air_type(ground)?;
        Ok(Some(if size { Value::SizeOf(ty) } else { Value::AlignOf(ty) }))
    }

    fn call_argument(
        &mut self,
        expr: ExprId,
    ) -> Result<Operand, BuildError>
using alloc: Alloc<'a> {
        let first = self.air.0.loans.len();
        let value = self.operand(expr)?;
        let adjusted = self.adjustments(expr);
        // The call owns only the operand's final reservation. A nested call owns
        // any loans it activated while producing that operand.
        if adjusted
            .iter()
            .any(|(kind, _)| matches!(kind, AdjustKind::Borrow { two_phase: true, .. }))
        {
            if let Some((i, _)) = self.air.0.loans.iter().enumerate().skip(first).rev()
                .find(|(_, loan)| loan.kind == BorrowKind::TwoPhase)
            {
                self.expr_scratch.0.activations.push(ix(i)?);
            } else {
                return Err(malformed("an AIR two-phase call argument without a reservation"));
            }
        }
        if matches!(self.node(self.operand_type(value)?)?, PNode::Dynamic(_)) {
            // A by-value object receiver moves from its original place at the
            // call, allowing an earlier unwind to drop the owning Box normally.
            Ok(value)
        } else {
            self.freeze(value, expr)
        }
    }

    // Keep the constant as an operand for array indexing and SIMD shuffle.
    // Const generic parameters here are scalars, never shuffle vectors.
    fn constant_operand(
        &mut self, expr: ExprId, index_ty: Option<AirTy>,
    ) -> Result<Option<Operand>, BuildError> using alloc: Alloc<'a> {
        let expr = self.unadjusted_parens(expr)?;
        if !self.adjustments(expr).is_empty() {
            return Ok(None);
        }
        let form = self.expr(expr)?;
        let kind = if let Expr::ConstBlock { .. } = form {
            ConstKind::Anon(self.body.source_expr(expr).0)
        } else if let Expr::Path(_) = form {
            let def = self.expr_def(expr);
            if !matches!(def, Some(Def::Const(_)))
                && !(index_ty.is_some() && matches!(def, Some(Def::TyParam(_))))
            {
                return Ok(None);
            }
            self.const_path_kind(expr)?
        } else {
            return Ok(None);
        };
        let ty = match index_ty {
            Some(ty) => ty,
            None => self.check_type(self.raw_ty(expr)?)?,
        };
        Ok(Some(self.constant(ty, kind)?))
    }

    fn aggregate(
        &mut self,
        expr: ExprId,
        dest: PlaceId,
        fields: &[ExprId],
        kind: AggregateKind,
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        let mark = self.expr_scratch.0.operands.len();
        let ty = self.place_row(dest)?.ty;
        for (index, &field) in fields.iter().enumerate() {
            let operand = self.operand(field)?;
            let operand = if self.is_integer(self.operand_type(operand)?)? {
                let target = match kind {
                    AggregateKind::Array => {
                        let PNode::Array(elem, _) = self.node(ty)? else {
                            return Err(malformed("an array initializer without an array type"));
                        };
                        self.air_type(elem)?
                    }
                    AggregateKind::Tuple => self.field_type(ty, 0, ix(index)?)?,
                    AggregateKind::Adt(variant) => self.field_type(ty, variant, ix(index)?)?,
                    AggregateKind::Closure | AggregateKind::Coroutine => {
                        return Err(malformed("a capture passed to a field initializer"));
                    }
                };
                self.widen_integer(operand, target, field)?
            } else {
                operand
            };
            let operand = self.freeze(operand, field)?;
            self.expr_scratch.0.operands.push(operand);
        }
        let operands = self.commit_operands(mark)?;
        self.assign(dest, Value::Aggregate { kind, ty, operands }, self.span(expr))
    }

    fn struct_expr(
        &mut self,
        expr: ExprId,
        dest: PlaceId,
        fields: List,
        base: StructBase,
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        let dest_ty = self.place_row(dest)?.ty;
        let ty = if matches!(self.node(dest_ty)?, PNode::Adt(..) | PNode::Record(..)) {
            dest_ty
        } else {
            let checked_ty = self
                .checked
                .expr_ty
                .get(expr.ix())
                .copied()
                .ok_or(malformed("a struct expression's checked type"))?;
            self.check_type(checked_ty)?
        };
        let fields = self
            .body
            .field_inits
            .get(super::list_range(fields)?)
            .ok_or(malformed("struct field expressions"))?;
        let mark = self.expr_scratch.0.fields.len();
        let node = self.node(ty)?;
        let (variant, is_union) = if let PNode::Adt(item, _) = node {
            let variant = match self.expr_def(expr) {
                Some(Def::Ctor { variant, .. }) => variant,
                Some(Def::Adt(_)) => 0,
                None | Some(Def::Fn(_) | Def::Const(_) | Def::Static(..) | Def::Trait(_)
                    | Def::TyParam(_) | Def::Prim(_) | Def::SelfTy | Def::Alias(_)) => {
                    return Err(malformed("an unresolved struct constructor"));
                }
            };
            let adt = self.adts.adt(item).ok_or(BuildError::NoAdt { adt: item })?;
            let index = usize::try_from(variant).map_err(|_| malformed("struct variant index"))?;
            let def = adt.variants.get(index).ok_or(malformed("struct variant index"))?;
            let start = usize::try_from(def.fields.start).map_err(|_| malformed("variant start"))?;
            let count = usize::try_from(def.fields.len).map_err(|_| malformed("variant length"))?;
            let fields = adt.fields.get(start..).and_then(|tail| tail.get(..count))
                .ok_or(malformed("variant field types"))?;
            self.expr_scratch.0.fields.extend_from_iter(fields.iter().map(|field| StructField::new(field.name)));
            (variant, adt.kind == AdtKind::Union)
        } else if let PNode::Record(schema, _) = node {
            let fields = self
                .subst
                .ground
                .view()
                .record_names(schema)
                .ok_or(malformed("record field names"))?;
            self.expr_scratch.0.fields.extend_from_iter(fields.iter().copied().map(StructField::new));
            (0, false)
        } else {
            return Err(malformed("a struct literal of non-aggregate type"));
        };
        if is_union {
            let [field] = fields else {
                return Err(malformed("a union initializer without exactly one field"));
            };
            if base != StructBase::None {
                return Err(malformed("a union initializer with a base"));
            }
            let index = self.expr_scratch.0.fields.get(mark..).ok_or(malformed("union fields"))?
                .iter().position(|slot| slot.name == field.name)
                .ok_or(malformed("a union initializer's selected field"))?;
            self.expr_scratch.0.fields.truncate(mark);
            let index = ix(index)?;
            let field_ty = self.field_type(ty, variant, index)?;
            if dest_ty != ty {
                let tmp = self.temp(ty, expr)?;
                let target = self.project(tmp, Proj::Field(index), field_ty)?;
                self.lower_into(field.expr, target)?;
                return self.assign(dest, Value::Use(Operand::Move(tmp)), self.span(expr));
            }
            let target = self.project(dest, Proj::Field(index), field_ty)?;
            return self.lower_into(field.expr, target);
        }
        let targets = self.expr_scratch.0.fields.get(mark..).ok_or(malformed("struct fields"))?;
        let names = StructField::index(targets, self.backing)?;
        for field in fields {
            let targets = self.expr_scratch.0.fields.get(mark..).ok_or(malformed("struct fields"))?;
            let index = names.find_by(targets, field.name.0, |slot| slot.name == field.name)
                .ok_or(malformed("a named field absent from its constructor"))?;
            let operand = self.operand(field.expr)?;
            let operand = if self.is_integer(self.operand_type(operand)?)? {
                let target = self.field_type(ty, variant, ix(index)?)?;
                self.widen_integer(operand, target, field.expr)?
            } else {
                operand
            };
            // Written fields are evaluated in source order. Materialize a use before
            // another initializer can modify its source.
            let place = self.materialize(operand, field.expr)?;
            let value = self.consume(place)?;
            self.expr_scratch.0.fields.get_mut(mark..).and_then(|fields| fields.get_mut(index))
                .ok_or(malformed("struct initializer field"))?.value = Some(value);
        }
        if let Some(spreads) = blaze_typeck::zir::multi_spread_bases(self.body, expr, base) {
            // Multi-spread structural record literal (`.{ ..a, ..b, c: 3 }`):
            // 1. Resolve each spread's substituted record type and canonical field names.
            // 2. For every target field not already filled by `fields`, the rightmost spread
            //    carrying that field name wins.
            // 3. Evaluate each spread base expression ONCE in left-to-right source order so side
            //    effects and drops happen exactly once, projecting only its winning fields
            //    and materializing before any later spread can alias.
            let spread_mark = self.expr_scratch.0.spreads.len();
            for (spread_idx, &spread_expr) in spreads.iter().enumerate() {
                let spread_air_ty = self.adjusted_type(spread_expr)?;
                let PNode::Record(spread_schema, _) = self.node(spread_air_ty)? else {
                    return Err(malformed("a record spread base of non-record type"));
                };
                let spread_names = self
                    .subst
                    .ground
                    .view()
                    .record_names(spread_schema)
                    .ok_or(malformed("record spread field names"))?;
                let targets = self.expr_scratch.0.fields.get_mut(mark..)
                    .ok_or(malformed("spread target fields"))?;
                for (src_pos, &name) in spread_names.iter().enumerate() {
                    if let Some(index) = names.find_by(targets, name.0, |slot| slot.name == name) {
                        let slot = targets.get_mut(index).ok_or(malformed("spread target field"))?;
                        if slot.value.is_none() {
                            slot.spread = Some((spread_idx, ix(src_pos)?));
                        }
                    }
                }
                self.expr_scratch.0.spreads.push((spread_air_ty, None));
            }
            // Group winners in destination order without rescanning all targets per spread.
            let scratch = &mut self.expr_scratch.0;
            let sources = scratch.spreads.get_mut(spread_mark..)
                .ok_or(malformed("spread sources"))?;
            for (index, slot) in scratch.fields.iter_mut().enumerate().skip(mark).rev() {
                if let Some((spread, _)) = slot.spread {
                    let source = sources.get_mut(spread).ok_or(malformed("winning spread"))?;
                    slot.next_winner = source.1.replace(index);
                }
            }
            for (spread_idx, &spread_expr) in spreads.iter().enumerate() {
                let &(spread_air_ty, mut winner) = self.expr_scratch.0.spreads.get(spread_mark..)
                    .and_then(|sources| sources.get(spread_idx))
                    .ok_or(malformed("spread source"))?;
                let mut source: Option<PlaceId> = None;
                let has_later_spread = spread_idx + 1 < spreads.len();
                if winner.is_none() {
                    self.place_base(spread_expr)?;
                }
                while let Some(target_idx) = winner {
                    let field = self.expr_scratch.0.fields.get(target_idx)
                        .ok_or(malformed("winning spread field"))?;
                    winner = field.next_winner;
                    let (_, src_field_idx) = field.spread.ok_or(malformed("missing spread source"))?;
                    let place = if let Some(place) =
                        self.captured_field(spread_expr, 0, src_field_idx)?
                    {
                        place
                    } else {
                        let src = match source {
                            Some(src) => src,
                            None => {
                                let src = self.place_base(spread_expr)?;
                                source = Some(src);
                                src
                            }
                        };
                        let field_ty = self.field_type(spread_air_ty, 0, src_field_idx)?;
                        self.project(src, Proj::Field(src_field_idx), field_ty)?
                    };
                    let op = self.consume(place)?;
                    let value = if has_later_spread {
                        let mat = self.materialize(op, spread_expr)?;
                        self.consume(mat)?
                    } else {
                        op
                    };
                    self.expr_scratch.0.fields.get_mut(target_idx)
                        .ok_or(malformed("winning spread field"))?.value = Some(value);
                }
            }
            self.expr_scratch.0.spreads.truncate(spread_mark);
        } else if let StructBase::Expr(base) = base {
            let mut source = None;
            let (indices, tys) = self.checked.fru_fields_of(expr);
            for (&index, &ty) in indices.iter().zip(tys) {
                let place = if let Some(place) = self.captured_field(base, variant, index)? {
                    place
                } else {
                    let src = match source {
                        Some(src) => src,
                        None => {
                            let src = self.place_base(base)?;
                            let src = self.variant_place(src, variant)?;
                            source = Some(src);
                            src
                        }
                    };
                    let ty = self.check_type(ty)?;
                    self.project(src, Proj::Field(index), ty)?
                };
                let value = self.consume(place)?;
                self.expr_scratch.0.fields.get_mut(mark..)
                    .and_then(|fields| fields.get_mut(idx(index)))
                    .ok_or(malformed("a struct update field outside its constructor"))?.value = Some(value);
            }
            if indices.is_empty() {
                self.place_base(base)?;
            }
        } else {
            let (indices, items) = self.checked.default_fields_of(expr);
            for (&index, &item) in indices.iter().zip(items) {
                let field_ty = self.field_type(ty, variant, index)?;
                let args = if let PNode::Adt(_, args) = self.node(ty)? {
                    self.type_list(args, 0)?
                } else {
                    Range::EMPTY
                };
                let item = self.item(item, ref_kind::CONST)?;
                let value = self.constant(field_ty, ConstKind::Item { item, args })?;
                self.expr_scratch.0.fields.get_mut(mark..)
                    .and_then(|fields| fields.get_mut(idx(index)))
                    .ok_or(malformed("a default field outside its constructor"))?.value = Some(value);
            }
        }
        let start = ix(self.air.0.operands.len())?;
        for slot in self.expr_scratch.0.fields.get(mark..).ok_or(malformed("struct fields"))? {
            self.air.0.operands.push(slot.value.ok_or(malformed("missing struct initializer field"))?);
        }
        self.expr_scratch.0.fields.truncate(mark);
        let operands = Range { start, end: ix(self.air.0.operands.len())? };
        let kind = if matches!(self.node(ty)?, PNode::Record(..)) {
            AggregateKind::Tuple
        } else {
            AggregateKind::Adt(variant)
        };
        self.assign(dest, Value::Aggregate { kind, ty, operands }, self.span(expr))
    }

    pub(super) fn operand_type(&self, operand: Operand) -> Result<AirTy, BuildError> {
        match operand {
            Operand::Copy(place) | Operand::Move(place) => Ok(self.place_row(place)?.ty),
            Operand::Const(id) => self.air.0.consts.get(id.index())
                .map(|row| row.ty).ok_or(malformed("an AIR constant operand")),
        }
    }

    pub(super) fn field_type(
        &mut self,
        ty: AirTy,
        variant: u32,
        field: u32,
    ) -> Result<AirTy, BuildError> using alloc: Alloc<'a>
    {
        let ty = self.field_ground_type(self.ground_row(ty)?, variant, field)?;
        self.air_type(ty)
    }

    pub(super) fn field_ground_type(
        &mut self,
        ty: PTy,
        variant: u32,
        field: u32,
    ) -> Result<PTy, BuildError> using alloc: Alloc<'a>
    {
        let node = self.subst.ground.view().node(ty).map_err(BuildError::Erasure)?;
        if let PNode::Tuple(fields) | PNode::Record(_, fields) = node {
            let ty = self
                .subst
                .ground
                .view()
                .list(fields)
                .map_err(BuildError::Erasure)?
                .get(usize::try_from(field).map_err(|_| malformed("tuple field index"))?)
                .copied()
                .ok_or(malformed("a tuple's field index"))?;
            Ok(ty)
        } else if let PNode::Union(members) = node {
            if field != 0 {
                return Err(malformed("a union variant field index past 0"));
            }
            let ty = self
                .subst
                .ground
                .view()
                .list(members)
                .map_err(BuildError::Erasure)?
                .get(usize::try_from(variant).map_err(|_| malformed("union variant index"))?)
                .copied()
                .ok_or(malformed("a union's variant index"))?;
            Ok(ty)
        } else {
            let (types, ty, args, path) = if let PNode::Adt(item, args) = node {
                let adt = self.adts.adt(item).ok_or(BuildError::NoAdt { adt: item })?;
                let fields = adt
                    .variants
                    .get(usize::try_from(variant).map_err(|_| malformed("ADT variant index"))?)
                    .ok_or(malformed("an ADT variant index"))?
                    .fields;
                if field >= fields.len {
                    return Err(malformed("an ADT field index"));
                }
                let absolute = fields.start.checked_add(field).ok_or(malformed("ADT field overflow"))?;
                let index = usize::try_from(absolute).map_err(|_| malformed("ADT field index"))?;
                let ty = adt.fields.get(index).ok_or(malformed("ADT field type"))?.ty;
                (adt.types, ty, args, Some((item, absolute)))
            } else if let PNode::Closure { owner, ordinal, args } = node {
                if variant != 0 || field != 0 {
                    return Err(malformed("a closure environment field index"));
                }
                let facts = self.adts.facts().closure(owner, ordinal)
                    .ok_or(BuildError::ClosureOwnerUnchecked { owner, ordinal })?;
                (facts.types, facts.env, args, None)
            } else {
                return Err(malformed("a field on a non-aggregate type"));
            };
            self.ground_member(types, ty, args).map_err(|error| if let Some((item, absolute)) = path {
                error.in_field(item, absolute)
            } else {
                error
            })
        }
    }

    /// Instantiate a field or formal parameter in its declaration's type table.
    fn ground_member(
        &mut self,
        types: blaze_typeck::PTys<'_>,
        ty: PTy,
        args: List,
    ) -> Result<PTy, BuildError> using alloc: Alloc<'a> {
        let view = self.subst.ground.view();
        let mark = self.expr_scratch.0.ground.len();
        self.expr_scratch.0.ground.extend_from_slice(
            view.list(args).map_err(BuildError::Erasure)?,
        );
        let result = ground(
            types,
            ty,
            self.expr_scratch.0.ground.get(mark..).ok_or(malformed("generic arguments"))?,
            self.subst.ground,
            self.subst.scratch,
            self.adts.facts(),
        );
        self.expr_scratch.0.ground.truncate(mark);
        result
    }

    pub(super) fn variant_place(
        &mut self,
        base: PlaceId,
        variant: u32,
    ) -> Result<PlaceId, BuildError>
using alloc: Alloc<'a> {
        let ty = self.place_row(base)?.ty;
        let node = self.node(ty)?;
        if let PNode::Adt(item, _) = node {
            if self.adts.adt(item).ok_or(BuildError::NoAdt { adt: item })?.kind == AdtKind::Enum {
                return self.project(base, Proj::Downcast(variant), ty);
            }
        } else if matches!(node, PNode::Union(_)) {
            return self.project(base, Proj::Downcast(variant), ty);
        }
        Ok(base)
    }

    /// Typeck only records this conversion for core's blanket FromResidual impl.
    /// Break has already bound Result<Infallible, E>, so Err is its only live
    /// variant. Constructing the output here replaces the conversion call.
    pub(super) fn return_union_error(
        &mut self,
        site: blaze_typeck::const_try::DesugaredTryMatch,
        kind: AdjustKind,
        target: PTy,
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        let expr = site.residual_call;
        let span = self.span(expr);
        let arg = site.residual_operand(self.body).ok_or(malformed("missing residual operand"))?;
        let residual = self.place_base(arg)?;
        let source = self.place_row(residual)?.ty;
        let ret = self.ret.ok_or(malformed("a return without an AIR return place"))?;
        let ty = self.place_row(ret)?.ty;
        let (PNode::Adt(item, _), PNode::Adt(output, _)) = (self.node(source)?, self.node(ty)?) else {
            return Err(malformed("a union residual outside Result"));
        };
        let adt = self.adts.adt(item).ok_or(BuildError::NoAdt { adt: item })?;
        let err = ix(adt.variants.iter().position(|v| v.name == blaze_typeck::Name::of("Err"))
            .ok_or(malformed("a residual without Err"))?)?;
        let target = self.check_type(target)?;
        if item != output || self.field_type(ty, err, 0)? != target {
            return Err(malformed("a residual conversion for a different return type"));
        }
        let payload_ty = self.field_type(source, err, 0)?;
        let down = self.project(residual, Proj::Downcast(err), source)?;
        let field = self.project(down, Proj::Field(0), payload_ty)?;
        let payload = self.consume(field)?;
        let converted = if let AdjustKind::UnionInject { variant } = kind {
            self.lower_union_inject(expr, payload, target, variant)?
        } else if kind == AdjustKind::UnionWiden {
            self.lower_union_widen(expr, payload, target, span)?
        } else {
            return Err(malformed("a non-union residual conversion"));
        };
        if self.current.is_none() {
            return Ok(());
        }
        let operands = self.ops(&[converted])?;
        self.assign(ret, Value::Aggregate { kind: AggregateKind::Adt(err), ty, operands }, span)?;
        self.return_now(span)
    }

    fn unadjusted(&mut self, expr: ExprId, dest: PlaceId) -> Result<(), BuildError> using alloc: Alloc<'a>
    {
        if let Some(region) = self.outlined_cold_expr(expr) {
            return self.emit_outline(region, None, expr);
        }
        let span = self.span(expr);
        let ty = self.place_row(dest)?.ty;
        if self.classify_place_expr(expr)?.is_some() {
            let place = self.place(expr)?;
            return self.assign(dest, Value::Use(self.consume(place)?), span);
        }
        match self.expr(expr)? {
            Expr::Lit(lit) => {
                let value = self.literal(expr, lit)?;
                self.assign(dest, Value::Use(value), span)
            }
            Expr::Path(_) => self.path(expr, dest, span),
            Expr::Paren(inner) => self.lower_into(inner, dest),
            Expr::Block { stmts, tail, .. } => self.lower_block(expr, stmts, tail, dest),
            Expr::If { cond, then, else_ } => self.in_control(|cx| with alloc = alloc {
                cx.lower_if(expr, cond, then, else_, dest)
            }),
            Expr::Match { scrutinee, arms } => {
                // Typeck marks both expressions as diverging when it omits FromResidual.
                let site = blaze_typeck::const_try::detect_desugared_try_match(self.body, expr);
                if let Some(site) = site {
                    if self.callee_of(site.residual_call)?.is_none() {
                        for id in [site.break_body, site.residual_call] {
                            if !matches!(self.checked.types.view().get(self.raw_ty(id)?), Some(PNode::Never)) {
                                return Err(malformed("missing FromResidual callee without both never types"));
                            }
                        }
                        return Err(malformed(
                            "const-context `?` reached runtime lowering without compile-time const evaluation",
                        ));
                    }
                }
                self.in_control(|cx| with alloc = alloc {
                    #[cfg(feature = "regex")]
                    if cx.try_lower_regex_match(expr, scrutinee, arms, dest)? {
                        return Ok(());
                    }
                    cx.lower_match(expr, scrutinee, arms, dest, site)
                })
            }
            Expr::Loop { body } => self.in_control(|cx| with alloc = alloc {
                cx.lower_loop(expr, body, dest)
            }),
            Expr::Break { value, target } => self.lower_break(expr, value, target),
            Expr::Continue { target } => self.lower_continue(expr, target),
            Expr::Return { value } => {
                let ret = self.ret.ok_or(malformed("a return without an AIR return place"))?;
                self.result(value, ret, span)?;
                if self.current.is_some() {
                    self.return_now(span)?;
                }
                Ok(())
            }
            Expr::Call { callee, args } => self.call(expr, Some(dest), Some(callee), None, args),
            Expr::MethodCall { receiver, args, .. } => {
                self.call(expr, Some(dest), None, Some(receiver), args)
            }
            Expr::Unary { op, operand } => {
                // Rust permits the minimum signed literal even with parentheses
                // between the minus and its magnitude, e.g. -(128i8).
                let literal_negation = matches!(self.expr(self.unadjusted_parens(operand)?)?, Expr::Lit(Lit::Int(_)));
                let operand = self.operand(operand)?;
                if let Some((item, args)) = self.callee_of(expr)? {
                    let args = self.ground_args(args)?;
                    let target = self.direct_callee(item, args, true)?;
                    return self.emit_call(target, &[operand], &[], Some(dest), expr);
                }
                let op = match op {
                    RustUn::Not => UnOp::Not,
                    RustUn::Neg => UnOp::Neg,
                    RustUn::Deref => {
                        return Err(malformed("deref sent through AIR unary lowering"));
                    }
                };
                let operand = self.scalar_base_operand(expr, operand)?;
                if op == UnOp::Neg
                    && !literal_negation
                    && self.adts.overflow_checks().on()
                {
                    if let Some(min) = self.int_min(self.operand_type(operand)?)? {
                        let min =
                            self.constant(self.operand_type(operand)?, ConstKind::Scalar { bits: min })?;
                        let overflow = self.test_value(expr, BinOp::Eq, operand, min)?;
                        self.assert(expr, overflow, false, AssertKind::OverflowNeg, &[])?;
                    }
                }
                self.assign(dest, Value::Unary { op, operand }, span)
            }
            Expr::Binary { op: RustBin::And | RustBin::Or, lhs, rhs } => self.in_control(|cx| with alloc = alloc {
                cx.short_circuit(expr, lhs, rhs, dest)
            }),
            Expr::Binary { op, lhs, rhs } => {
                if matches!(
                    op,
                    RustBin::Eq | RustBin::Ne | RustBin::Lt | RustBin::Le | RustBin::Gt | RustBin::Ge
                ) {
                    if let Some((item, args)) = self.callee_of(expr)? {
                        let (lhs, _) = self.operator_reference(lhs, Mutbl::Not, BorrowKind::Shared)?;
                        let (rhs, _) = self.operator_reference(rhs, Mutbl::Not, BorrowKind::Shared)?;
                        let args = self.ground_args(args)?;
                        let callee = self.direct_callee(item, args, true)?;
                        return self.emit_call(callee, &[lhs, rhs], &[], Some(dest), expr);
                    }
                }
                let lhs = self.operand(lhs)?;
                let lhs = self.freeze(lhs, expr)?;
                let rhs = self.operand(rhs)?;
                self.binary(expr, dest, op, lhs, rhs)
            }
            Expr::Assign { lhs, rhs } => {
                if matches!(self.expr(lhs)?, Expr::Underscore) {
                    if self.is_pure_local_place(rhs)? {
                        return self.unit(dest, span);
                    }
                    let _ = self.place_base(rhs)?;
                    if self.current.is_none() {
                        return Ok(());
                    }
                    return self.unit(dest, span);
                }
                let source = self.operand(rhs)?;
                let source = self.freeze(source, expr)?;
                let target = self.place(lhs)?;
                let source = self.widen_integer(source, self.place_row(target)?.ty, rhs)?;
                self.drop_assignment_target(target, source, span)?;
                self.assign(target, Value::Use(source), span)?;
                self.unit(dest, span)
            }
            Expr::AssignOp { op, lhs, rhs } => {
                if let Some((item, args)) = self.callee_of(expr)? {
                    // Reserve the receiver before the RHS, which can still read the receiver.
                    let (lhs, loan) =
                        self.operator_reference(lhs, Mutbl::Mut, BorrowKind::TwoPhase)?;
                    let rhs = self.operand(rhs)?;
                    let rhs = self.freeze(rhs, expr)?;
                    let args = self.ground_args(args)?;
                    let callee = self.direct_callee(item, args, true)?;
                    self.emit(StmtKind::TwoPhaseActivate(loan), span)?;
                    return self.emit_call(callee, &[lhs, rhs], &[], Some(dest), expr);
                }
                let rhs = self.operand(rhs)?;
                let rhs = self.freeze(rhs, expr)?;
                let lhs = self.place(lhs)?;
                self.binary(expr, lhs, op, Operand::Copy(lhs), rhs)?;
                self.unit(dest, span)
            }
            Expr::Ref { mutbl, operand } => {
                if self.checked.promoted.binary_search(&expr).is_ok() {
                    let value = self.constant(ty, ConstKind::Promoted(self.body.source_expr(expr).0))?;
                    return self.assign(dest, Value::Use(value), span);
                }
                let src = self.place_base(operand)?;
                self.borrow(dest, src, Self::borrow_kind(mutbl), span)?;
                Ok(())
            }
            Expr::RawRef { mutbl, operand } => {
                let src = self.place_base(operand)?;
                self.assign(
                    dest,
                    Value::RawAddress { place: src, mutable: mutbl == Mutbl::Mut },
                    span,
                )
            }
            Expr::OutRef { operand } => {
                let src = self.place(operand)?;
                self.borrow(dest, src, BorrowKind::Out, span)?;
                Ok(())
            }
            Expr::Cast { operand, .. } => {
                let operand = self.operand(operand)?;
                if self.operand_type(operand)? == ty {
                    return self.assign(dest, Value::Use(operand), span);
                }
                self.cast(expr, dest, operand, ty)
            }
            Expr::Tuple { elems } | Expr::Array { elems } => {
                let kind = if matches!(self.expr(expr)?, Expr::Tuple { .. }) {
                    AggregateKind::Tuple
                } else {
                    AggregateKind::Array
                };
                let elems = self
                    .body
                    .expr_lists
                    .get(super::list_range(elems)?)
                    .ok_or(malformed("aggregate element expressions"))?;
                self.aggregate(expr, dest, elems, kind)
            }
            Expr::Repeat { elem, .. } => {
                let PNode::Array(element, len) = self.node(ty)? else {
                    return Err(malformed("an AIR repeat without an array type"));
                };
                let kind = self.const_arg_kind(len)?;
                if matches!(kind, ConstKind::Scalar { bits: 0 }) {
                    let elem = self.unadjusted_parens(elem)?;
                    // Zero repeats leave const operands unevaluated; ordinary values
                    // still initialize a scheduled temporary for their effects and drop.
                    if !matches!(self.expr(elem)?, Expr::ConstBlock { .. })
                        && !matches!(self.expr_def(elem), Some(Def::Const(_)))
                    {
                        self.discard(elem)?;
                    }
                    if self.current.is_none() {
                        return Ok(());
                    }
                    return self.aggregate(expr, dest, &[], AggregateKind::Array);
                }
                let operand = self.operand(elem)?;
                let element = self.air_type(element)?;
                let operand = self.widen_integer(operand, element, elem)?;
                let count_ty = self.new_type(PNode::Uint(blaze_typeck::UintTy::Usize))?;
                let Operand::Const(count) = self.constant(count_ty, kind)?
                else {
                    return Err(malformed("a repeat constant"));
                };
                self.assign(dest, Value::Repeat { operand, count }, span)
            }
            Expr::Struct { fields, base, .. } | Expr::Record { fields, base } => {
                self.struct_expr(expr, dest, fields, base)
            }
            Expr::ConstBlock { .. } => {
                // Layout resolves Anon through const_block_record at the concrete instance.
                // Keep the block's assertions and discharged `?` arms out of runtime AIR.
                let value = self.constant(ty, ConstKind::Anon(self.body.source_expr(expr).0))?;
                self.assign(dest, Value::Use(value), span)
            }
            Expr::Closure { is_async: false, .. } => self.closure_value(expr, dest),
            Expr::Do(request) => {
                let operand = self.operand(request)?;
                let resume = self.block(BlockKind::Normal)?;
                let drop = self.block(BlockKind::Normal)?;
                self.emit(
                    StmtKind::Suspend { kind: SuspendKind::Do { operand, dest }, resume, drop },
                    span,
                )?;
                self.begin(drop)?;
                self.exit_scope(0, 0, span)?;
                self.emit(StmtKind::Cancelled, span)?;
                self.begin(resume)
            }
            Expr::Defer(cleanup) => {
                self.work.0.defers.push(cleanup);
                self.unit(dest, span)
            }
            Expr::Let { .. } if {
                let is_pattern = self.body.is_pattern_expr(expr).is_some();
                #[cfg(test)]
                let is_pattern = is_pattern || self.adts.fixture_pattern_boolean() == Some(expr);
                is_pattern
            } => {
                self.in_control(|cx| with alloc = alloc { cx.pattern_boolean(expr, dest) })
            }
            Expr::Let { .. } => {
                Err(self.unsupported(expr, "an AIR let expression outside a condition"))
            }
            Expr::Become { value } => self.lower_become(value),
            Expr::AsyncBlock { .. } => self.coroutine_value(expr, dest),
            Expr::Await(operand) => self.lower_await(expr, operand, dest),
            Expr::Closure { is_async: true, .. } => {
                Err(self.unsupported(expr, "an async closure expression in AIR"))
            }
            Expr::Asm { pieces, operands, options, clobber_abis, arch } => {
                self.inline_asm(expr, dest, pieces, operands, options, clobber_abis, arch)
            }
            Expr::OffsetOf { ty, fields } => self.offset_of(expr, ty, fields, dest),
            Expr::FormatArgs { args, uses } => self.format_args(expr, dest, args, uses),
            Expr::Missing | Expr::Underscore | Expr::Local(_) | Expr::Field { .. }
            | Expr::TupleField { .. } | Expr::Index { .. } => {
                Err(malformed("an expression sent to non-place AIR value lowering"))
            }
        }
    }

    pub(super) fn track_write(
        &mut self, kind: StmtKind, call_alloc: CallAlloc, closure_dispatch: bool,
    ) -> Result<(), BuildError> {
        use super::RefTarget;

        let mut call = OriginRegion::Unwritten;
        let (dest, source) = match kind {
            StmtKind::InlineAsm { outputs, .. } => {
                for i in outputs.range() {
                    if let Some(dest) = self.asm_output(i)? {
                        if self.is_reference(dest)? {
                            self.write_referent(dest, RefTarget::Ambiguous, None)?;
                        } else {
                            self.invalidate_aggregate_write(dest)?;
                        }
                        // Assembly supplies no proof of the allocator used by the output.
                        if self.enclosing_contextual_ancestor(dest).is_some()
                            || self.ty_is_contextual(self.ground_row(self.place_row(dest)?.ty)?)?
                        {
                            let origin = OriginRegion::Exact(self.fresh_alloc_region()?);
                            self.record_origin(dest, origin)?;
                            if let DropAction::Fields { start, end } = self.write_action(dest)? {
                                for index in start..end {
                                    let &(field, drop) = self.work.0.drop_fields.get(index)
                                        .ok_or(malformed("an AIR assembly output field"))?;
                                    if matches!(drop, DropAction::Context { region: Some(_), .. } | DropAction::Unresolved) {
                                        self.record_origin(field, origin)?;
                                    }
                                }
                            }
                        }
                    }
                }
                return Ok(());
            }
            StmtKind::BorrowPlace { dest, place, .. }
            | StmtKind::Assign { dest, value: Value::RawAddress { place, .. } } => {
                let target = self.deref_target(place)?.unwrap_or(RefTarget::Place(place));
                return self.write_referent(dest, target, Some((place, true)));
            }
            StmtKind::Assign { dest, value: Value::Use(value) }
            | StmtKind::Assign { dest, value: Value::Cast { operand: value, .. } }
            | StmtKind::Assign { dest, value: Value::Repeat { operand: value, .. } }
            | StmtKind::StorePlace { place: dest, value } => (dest, WriteSource::operand(value)),
            StmtKind::LoadPlace { dest, place } | StmtKind::MovePlace { dest, place } => {
                (dest, WriteSource::Place(place))
            }
            StmtKind::Assign { dest, value: Value::Aggregate { operands, .. } } => {
                (dest, WriteSource::Aggregate(operands))
            }
            StmtKind::CallPoly { callee, dest, args, .. }
            | StmtKind::Intrinsic { callee, dest, args, .. } => {
                let using_args = if let StmtKind::CallPoly { using_args, .. } = kind {
                    using_args
                } else {
                    Range::EMPTY
                };
                call = self.call_origin(
                    dest, args, using_args, call_alloc, self.callee_row(callee)?, closure_dispatch,
                )?;
                let Some(dest) = dest else { return Ok(()) };
                (dest, WriteSource::Ambient)
            }
            // These operations do not transfer ownership of an operand.
            StmtKind::Assign {
                dest,
                value: Value::Binary { .. } | Value::CheckedBinary { .. } | Value::Unary { .. }
                    | Value::Len(_) | Value::Discriminant(_) | Value::SizeOf(_) | Value::AlignOf(_)
                    | Value::ThreadLocalAddr(_) | Value::OffsetOf { .. } | Value::FormatArgs { .. },
            }
            | StmtKind::MakeClosure { dest, .. }
            | StmtKind::Suspend { kind: SuspendKind::Do { dest, .. }, .. } => (dest, WriteSource::Ambient),
            StmtKind::Suspend { kind: SuspendKind::Await, .. }
            | StmtKind::Nop | StmtKind::TwoPhaseActivate(_)
            | StmtKind::DropPlace { .. } | StmtKind::DropWith { .. }
            | StmtKind::StorageLive(_) | StmtKind::StorageDead(_)
            | StmtKind::SwitchInt { .. } | StmtKind::Goto(_) | StmtKind::Return
            | StmtKind::Resume | StmtKind::Unreachable
            | StmtKind::Assert { .. } | StmtKind::Assume(_) | StmtKind::RefineCheck { .. }
            | StmtKind::SetDiscriminant { .. } | StmtKind::Cancelled | StmtKind::Terminate
            | StmtKind::FakeRead(_) | StmtKind::Deinit(_) | StmtKind::Defer(_)
            | StmtKind::TailCall { .. } => return Ok(()),
        };
        // Reference values generally have no destructor. Propagate their
        // targets before taking the non-contextual fast path.
        self.invalidate_aggregate_write(dest)?;
        // A repeat inherits its element's origin, but the array itself is never a reference.
        if !matches!(kind, StmtKind::CallPoly { .. } | StmtKind::Intrinsic { .. }
            | StmtKind::Assign { value: Value::Repeat { .. }, .. })
        {
            let src = match source {
                WriteSource::Place(src) => Some(src),
                WriteSource::Ambient | WriteSource::Aggregate(_) => None,
            };
            let target = src.map(|place| self.referent(place)).transpose()?.flatten();
            if target.is_some() || self.referent(dest)?.is_some() || self.is_reference(dest)? {
                self.write_referent(dest, target.unwrap_or(RefTarget::Ambiguous), src.map(|p| (p, false)))?;
            }
        }
        let action = self.write_action(dest)?;
        if matches!(action, DropAction::None | DropAction::Ordinary | DropAction::Context { region: None, .. }) {
            return Ok(());
        }
        let fallback = if call != OriginRegion::Unwritten {
            call
        } else if matches!(kind, StmtKind::Assign {
            value: Value::Aggregate { kind: AggregateKind::Closure, .. }, ..
        }) {
            OriginRegion::Unwritten
        } else {
            self.active_alloc_region().map_or(OriginRegion::Unwritten, OriginRegion::Exact)
        };
        if let DropAction::Fields { start, end } = action {
            // The product plan is flat, even for nested tuples and structs.
            for i in start..end {
                let &(field, drop) = self.work.0.drop_fields.get(i).ok_or(malformed("an AIR write field"))?;
                if matches!(drop, DropAction::Context { region: Some(_), .. } | DropAction::Unresolved) {
                    let (child, leaf_fallback) = self.field_source(dest, field, source, fallback, 0)?;
                    let incoming = self.source_origin(child, leaf_fallback)?;
                    if let WriteSource::Place(src) = child {
                        self.record_flow(src, field)?;
                    } else if let WriteSource::Place(src) = source && self.has_deref(src)? {
                        // The source field may never have been projected in AIR.
                        self.record_flow(src, field)?;
                    } else if matches!(kind, StmtKind::CallPoly { .. } | StmtKind::Intrinsic { .. }) {
                        // Call arguments flow to the result root. Share that
                        // join across the contextual leaves of the result.
                        self.record_flow(dest, field)?;
                    }
                    self.record_origin(field, incoming)?;
                }
            }
            return Ok(());
        }
        let origin = self.source_origin(source, fallback)?;
        if let WriteSource::Place(src) = source {
            self.record_flow(src, dest)?;
        }
        // Like a repeat, an array inherits its elements' allocator when known.
        let is_array = matches!(kind, StmtKind::Assign {
            value: Value::Aggregate { kind: AggregateKind::Array, .. }, ..
        });
        if !is_array {
            self.record_origin(dest, origin)?;
        }
        if let WriteSource::Aggregate(operands) = source {
            let mut has_origin = false;
            // A whole-value destructor must agree with the origins of the
            // contextual values consumed by its constructor.
            for i in operands.range() {
                let operand = *self.air.0.operands.get(i).ok_or(malformed("an AIR aggregate operand"))?;
                if let WriteSource::Place(place) = WriteSource::operand(operand) {
                    self.record_flow(place, dest)?;
                    let incoming = self.contextual_origin(place)?;
                    if incoming != OriginRegion::Unwritten {
                        self.record_origin(dest, incoming)?;
                        has_origin = true;
                    }
                }
            }
            if is_array && !has_origin {
                self.record_origin(dest, origin)?;
            }
        }
        Ok(())
    }

    fn source_origin(&mut self, source: WriteSource, fallback: OriginRegion) -> Result<OriginRegion, BuildError> {
        use super::RefTarget;
        if let WriteSource::Place(place) = source {
            // A reused projection can still hold the origin of a previous
            // pointee. Resolve the current owner before consulting cached writes.
            match self.deref_target(place)? {
                Some(RefTarget::Place(owner)) => return self.owner_origin(owner),
                Some(RefTarget::External(Some(region))) => return Ok(OriginRegion::Exact(region)),
                Some(RefTarget::External(None) | RefTarget::Ambiguous) => {
                    return Ok(OriginRegion::Exact(self.fresh_alloc_region()?));
                }
                None => {}
            }
            // A repeat consumes the whole product, including its leaf origins.
            let origin = self.contextual_origin(place)?;
            if origin != OriginRegion::Unwritten {
                return Ok(origin);
            }
        }
        Ok(fallback)
    }

    // Replay the destination field path on the source without creating
    // projections. An aggregate's first field selects its operand instead.
    fn field_source(
        &mut self, dest: PlaceId, field: PlaceId, source: WriteSource, origin: OriginRegion, depth: u32,
    ) -> Result<(WriteSource, OriginRegion), BuildError> {
        if field == dest || matches!(source, WriteSource::Ambient) {
            return Ok((source, origin));
        }
        if depth >= 256 {
            return Err(BuildError::UnsupportedSig { what: "contextual drop exceeds 256 nested products" });
        }
        let row = self.place_row(field)?;
        let (Some(parent), Some(Proj::Field(k))) = (row.parent, row.projection) else {
            return Err(malformed("a contextual product field without a parent or index"));
        };
        let (base, fallback) = self.field_source(dest, parent, source, origin, depth + 1)?;
        let child = match base {
            WriteSource::Ambient => WriteSource::Ambient,
            WriteSource::Place(place) => {
                // Only an absent projection needs the enclosing product's
                // origin. An unwritten projected leaf must not inherit siblings.
                let Some(child) = self.find_projection(place, Proj::Field(k), row.ty) else {
                    return Ok((WriteSource::Ambient, self.source_origin(base, fallback)?));
                };
                WriteSource::Place(child)
            }
            WriteSource::Aggregate(operands) => {
                let operand = self.air.0.operands.get(operands.range()).and_then(|ops| ops.get(idx(k)))
                    .ok_or(malformed("a missing contextual field operand"))?;
                WriteSource::operand(*operand)
            }
        };
        Ok((child, fallback))
    }

    fn drop_assignment_target(
        &mut self,
        target: PlaceId,
        source: Operand,
        span: Span,
    ) -> Result<(), BuildError> {
        // A shadowing allocator at the assignment site need not be the
        // provider that owns the old value. Reuse its scheduled action.
        let drop = self.assignment_drop(target)?;
        if drop == DropAction::None {
            return Ok(());
        }
        let next = self.block(BlockKind::Normal)?;
        // Dropping deinitializes the old value on both edges. For a local
        // replacement, the cleanup ladder then drops the waiting RHS.
        let mut unwind = if drop == DropAction::Unresolved {
            Unwind::Unreachable
        } else {
            self.unwind(self.work.0.live.len(), span)?
        };
        if matches!(unwind, Unwind::Continue | Unwind::Cleanup(_)) && self.place_row(target)?.parent.is_some() {
            // A projected place may be observed by its owner during cleanup.
            // Install the replacement before giving control back to that owner.
            let current = self.current.take();
            let resume = match unwind {
                Unwind::Cleanup(block) => block,
                Unwind::Continue | Unwind::Unreachable | Unwind::Terminate => self.resume_block(span)?,
            };
            let replace = self.block(BlockKind::Cleanup)?;
            self.begin(replace)?;
            self.assign(target, Value::Use(source), span)?;
            self.emit(StmtKind::Goto(resume), span)?;
            self.current = current;
            unwind = Unwind::Cleanup(replace);
        }
        self.emit_drop(drop, target, next, unwind, span)?;
        self.begin(next)
    }

    fn offset_of(
        &mut self,
        expr: ExprId,
        written: PTy,
        fields: List,
        dest: PlaceId,
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        let adts = self.adts;
        let ground = ground(
            self.body.types, written, self.subst.args, self.subst.ground,
            self.subst.scratch, adts.facts(),
        )?;
        let owner = self.air_type(ground)?;
        let mut ty = owner;
        let steps = self.body.segments.get(super::list_range(fields)?)
            .filter(|steps| !steps.is_empty()).ok_or(malformed("an offset_of field path"))?;
        let mut layouts = Layouts::with_target_layout_in(adts.target_layout(), self.backing);
        let mut total = 0u64;
        let start = ix(self.air.0.data.len())?;
        for step in steps {
            let node = self.node(ty)?;
            let index = if let PNode::Adt(item, _) = node {
                let adt = adts.adt(item).ok_or(BuildError::NoAdt { adt: item })?;
                if adt.kind == AdtKind::Enum {
                    return Err(self.unsupported(expr, "offset_of through an enum variant"));
                }
                let fields = adt.variants.first().ok_or(malformed("an ADT without fields"))?.fields;
                adt.fields.get(super::list_range(fields)?).ok_or(malformed("offset_of ADT fields"))?
                    .iter().position(|field| field.name == step.name)
            } else if let PNode::Record(schema, _) = node {
                self.subst.ground.view().record_names(schema)
                    .and_then(|names| names.iter().position(|name| *name == step.name))
            } else if let PNode::Tuple(fields) = node {
                (0..fields.len).position(|index| blaze_typeck::Name::of_index(index) == step.name)
            } else {
                return Err(self.unsupported(expr, "offset_of through a non-product type"));
            }.ok_or(malformed("an offset_of step naming a missing field"))?;
            let index = ix(index)?;
            if adts.symbolic_air() {
                // Symbolic AIR keeps declaration indices until the layouts are ground.
                self.air.0.data.extend_from_slice(&index.to_le_bytes());
            } else {
                let ground = self.ground_row(ty)?;
                let layout = layouts.of(ground, &mut LayoutCx {
                    ground: self.subst.ground, facts: adts.facts(), scratch: self.subst.scratch,
                }).map_err(layout_error)?;
                let offset = layouts.field_offset(layout, index)
                    .ok_or(malformed("an offset_of field without a layout offset"))?;
                total = total.checked_add(offset).ok_or(malformed("an offset_of path past u64"))?;
            }
            ty = self.field_type(ty, 0, index)?;
        }
        let value = if adts.symbolic_air() {
            let fields = Range { start, end: ix(self.air.0.data.len())? };
            Value::OffsetOf { ty: owner, fields }
        } else {
            let ty = self.place_row(dest)?.ty;
            Value::Use(self.constant(ty, ConstKind::Scalar { bits: u128::from(total) })?)
        };
        self.assign(dest, value, self.span(expr))
    }

    pub(super) fn is_pure_local_place(&self, mut expr: ExprId) -> Result<bool, BuildError> {
        loop {
            expr = self.unadjusted_parens(expr)?;
            if !self.adjustments(expr).is_empty() {
                return Ok(false);
            }
            let form = self.expr(expr)?;
            if let Expr::Field { base, .. } | Expr::TupleField { base, .. } = form {
                expr = base;
            } else {
                return Ok(matches!(form, Expr::Local(_)));
            }
        }
    }

    fn capture_env_tuple(
        &mut self, expr: ExprId, closure_dest: Option<PlaceId>,
    ) -> Result<(PlaceId, Option<super::AllocRegionId>, OriginRegion), BuildError>
using alloc: Alloc<'a> {
        let provider = self.captured_alloc_region(expr)?;
        let captured_alloc = provider.map(|(_, region)| region);
        let mut closure_region = captured_alloc;
        let mut origin = OriginRegion::Unwritten;
        let mark = self.expr_scratch.0.operands.len();
        let type_mark = self.expr_scratch.0.ground.len();
        for field in self.checked.env_fields_by::<blaze_typeck::Places>(expr) {
            let (mut place, taken) = self.capture_source(field)?;
            for offset in taken..field.len {
                use blaze_typeck::env_fields::CaptureProj;
                let (kind, ty) = self
                    .checked
                    .capture_proj(field.start.checked_add(offset)
                        .ok_or(malformed("closure capture projection overflow"))?)
                    .ok_or(malformed("closure capture projection"))?;
                let ty = self.check_type(ty)?;
                let projection = match kind {
                    CaptureProj::Deref if field.derefs_box(self.checked, offset) == Some(true) => {
                        Proj::DerefBox
                    }
                    CaptureProj::Deref => Proj::Deref,
                    CaptureProj::Field { variant, field } => {
                        place = self.variant_place(place, variant)?;
                        Proj::Field(field)
                    }
                    CaptureProj::Index => {
                        return Err(self.unsupported(expr, "an indexed closure capture"));
                    }
                };
                place = self.project(place, projection, ty)?;
            }
            // Validate owners against the captured alloc even if another
            // provider prevents attributing the whole environment to it.
            if let Some((source, region)) = provider
                && place != source
            {
                let ty = self.place_row(place)?.ty;
                let root = self.ground_row(ty)?;
                if self.ty_reaches_provider(root, |this, field| this.is_alloc_provider(field))? {
                    let direct = self.is_alloc_provider(root)?
                        || matches!(self.node(ty)?, PNode::Ref(Mutbl::Not, inner) if self.is_alloc_provider(inner)?);
                    if !direct || self.operand_provider_region(Operand::Copy(place))? != Some(region) {
                        closure_region = None;
                    } else {
                        self.record_checked_provider(place, region)?;
                    }
                }
            }
            let is_ref = self.contextual_pointee(place)?;
            if is_ref || self.ty_is_contextual(self.ground_row(self.place_row(place)?.ty)?)? {
                self.validate_capture(expr, place, captured_alloc, is_ref)?;
                self.record_checked_capture(expr, place, captured_alloc, is_ref)?;
                // Building the tuple can end a moved owner's epoch.
                if let Some(dest) = closure_dest {
                    let target = if is_ref { self.referent(place)? } else { self.deref_target(place)? };
                    let local = self.place_row(dest)?.local;
                    origin = origin.join(self.contextual_origin(place)?, local);
                    if let Some(super::RefTarget::Place(owner)) = target && owner != place {
                        self.record_flow(owner, dest)?;
                        origin = origin.join(self.contextual_origin(owner)?, local);
                    } else {
                        self.record_flow(place, dest)?;
                    }
                }
            }
            let operand = match field.how {
                CaptureKind::ByValue => self.consume(place)?,
                CaptureKind::ByRef | CaptureKind::ByMutRef => {
                    let mutbl =
                        if field.how == CaptureKind::ByRef { Mutbl::Not } else { Mutbl::Mut };
                    let ty = self.capture_type(field, self.place_row(place)?.ty)?;
                    let dest = self.temp(ty, expr)?;
                    self.borrow(dest, place, Self::borrow_kind(mutbl), self.span(expr))?;
                    self.consume(dest)?
                }
            };
            let ty = self.ground_row(self.operand_type(operand)?)?;
            self.expr_scratch.0.operands.push(operand);
            self.expr_scratch.0.ground.push(ty);
        }
        let span = self.span(expr);
        let list = self
            .subst
            .ground
            .intern_list(self.expr_scratch.0.ground.get(type_mark..)
                .ok_or(malformed("a closure environment type mark"))?)
            .map_err(BuildError::Erasure)?;
        self.expr_scratch.0.ground.truncate(type_mark);
        let tuple_ty = self.new_type(PNode::Tuple(list))?;
        let tuple = self.temp(tuple_ty, expr)?;
        let captures = self.commit_operands(mark)?;
        self.assign(
            tuple,
            Value::Aggregate { kind: AggregateKind::Tuple, ty: tuple_ty, operands: captures },
            span,
        )?;
        Ok((tuple, closure_region, origin))
    }

    fn closure_value(&mut self, expr: ExprId, dest: PlaceId) -> Result<(), BuildError>
using alloc: Alloc<'a> {
        let ty = self.place_row(dest)?.ty;
        let PNode::Closure { .. } = self.node(ty)? else {
            return Err(malformed("a closure expression's AIR type"));
        };
        let (tuple, captured_alloc, origin) = self.capture_env_tuple(expr, Some(dest))?;
        let operands = self.ops(&[Operand::Move(tuple)])?;
        self.assign(
            dest,
            Value::Aggregate { kind: AggregateKind::Closure, ty, operands },
            self.span(expr),
        )?;
        self.join_origin(dest, origin)?;
        if let Some(region) = captured_alloc {
            self.set_provider_region(dest, Some(region))?;
        }
        Ok(())
    }

    fn coroutine_value(&mut self, expr: ExprId, dest: PlaceId) -> Result<(), BuildError>
using alloc: Alloc<'a> {
        let ty = self.place_row(dest)?.ty;
        let PNode::Coroutine { .. } = self.node(ty)? else {
            return Err(malformed("a coroutine expression's AIR type"));
        };
        let (tuple, _, _) = self.capture_env_tuple(expr, None)?;
        let operands = self.ops(&[Operand::Move(tuple)])?;
        self.assign(
            dest,
            Value::Aggregate { kind: AggregateKind::Coroutine, ty, operands },
            self.span(expr),
        )
    }

    fn enum_discriminant_info(
        &self,
        expr: ExprId,
        item: ItemKey,
    ) -> Result<(PNode, usize), BuildError> {
        let adt = self.adts.adt(item).ok_or(BuildError::NoAdt { adt: item })?;
        if adt.kind != AdtKind::Enum {
            return Err(self.unsupported(expr, "an AIR discriminant of a struct or union"));
        }
        let repr = self.adts.facts().repr(item).map_err(missing_record)?;
        let ty = match repr.int {
            Some(IntRepr::Signed(ty)) => PNode::Int(ty),
            Some(IntRepr::Unsigned(ty)) => PNode::Uint(ty),
            None => PNode::Int(blaze_typeck::IntTy::Isize),
        };
        Ok((ty, adt.variants.len()))
    }

    pub(super) fn variant_discriminant(
        &self, item: ItemKey, variant: u32, variant_count: usize,
    ) -> Result<u128, BuildError> {
        if idx(variant) >= variant_count {
            return Err(malformed("an AIR discriminant outside the enum variant table"));
        }
        let facts = self.adts.facts();
        if let Some(value) = facts.discriminant(item, variant).map_err(missing_record)? {
            return Ok(u128::from_ne_bytes(value.to_ne_bytes()));
        }
        let repr = facts.repr(item).map_err(missing_record)?;
        let mut prev = None;
        for i in 0..variant {
            let written = facts.discriminant(item, i).map_err(missing_record)?;
            prev = Some(repr.next_discriminant(prev, written).map_err(malformed)?);
        }
        let value = repr.next_discriminant(prev, None).map_err(malformed)?;
        Ok(u128::from_ne_bytes(value.to_ne_bytes()))
    }

    fn lower_await(
        &mut self,
        expr: ExprId,
        operand: ExprId,
        dest: PlaceId,
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        let coro = self
            .coro
            .ok_or(malformed("an AIR `.await` outside a coroutine body"))?;
        let span = self.span(expr);
        let poll_item = self
            .adts
            .future_poll()
            .ok_or(BuildError::NoLangFn { expr: Some(expr), name: "poll" })?;
        let (into_item, into_args) = self.callee_of(expr)?.ok_or_else(|| {
            self.unsupported(expr, "`.await` with no `IntoFuture::into_future` callee")
        })?;
        let held_checked = self.checked.awaited_of(expr).ok_or_else(|| {
            self.unsupported(expr, "`.await` whose held future the check did not record")
        })?;
        let held_ty = self.check_type(held_checked)?;
        let held_ground = self.ground_row(held_ty)?;

        let op_mark = self.work.0.live.len();
        let op = self.operand(operand)?;
        if self.current.is_none() {
            return Ok(());
        }

        let fut = self.local_with_identity(
            held_ty,
            NonParamLocalKind::Temp(expr.0),
            true,
            Some(Identity::Temp(expr, Role::Awaitee)),
            Some(expr),
        )?;
        let fut_local = self.place_row(fut)?.local;
        self.emit(StmtKind::StorageLive(fut_local), span)?;

        let into_args = self.ground_args(into_args)?;
        let into_callee = self.direct_callee(into_item, into_args, true)?;
        self.emit_call(into_callee, &[op], &[], Some(fut), expr)?;
        if self.current.is_none() {
            return Ok(());
        }

        // End storage for a fresh top-level operand temp that `into_future` just
        // consumed by value so it is never retained across a subsequent suspension.
        if let Operand::Move(op_place) | Operand::Copy(op_place) = op {
            let op_row = self.place_row(op_place)?;
            if op_row.parent.is_none()
                && matches!(
                    self.air.0.locals.get(op_row.local.index())
                        .ok_or(malformed("a missing await operand local"))?.kind,
                    LocalKind::Temp(_)
                )
            {
                if let Some((idx, _)) = self.work.0.live.iter().enumerate().skip(op_mark)
                    .rfind(|(_, live)| live.place == op_place && live.storage)
                {
                    self.remove_live_range(idx, idx + 1)?;
                    self.emit(StmtKind::StorageDead(op_row.local), span)?;
                }
            }
        }

        let fut_mark = self.work.0.live.len();
        let defer_mark = self.work.0.defers.len();
        // `fut` already had `StorageLive` emitted before `into_future`; schedule its
        // drop and `StorageDead` from here through the `Ready` edge (or cancel/unwind).
        self.schedule(fut, false, span)?;
        if let Some(last) = self.work.0.live.last_mut() {
            last.storage = true;
        }

        // Test-only planted-bug control (`StatePlant::BuilderSlot`): keep an unnamed
        // local alive across the suspend and read it on `ready` so `split_in` must
        // refuse it at `expr` with `UNNAMED_ACROSS`.
        let planted = if cfg!(test)
            && coro.plant == StatePlant::BuilderSlot
        {
            let u64_ty = self.new_type(PNode::Uint(UintTy::U64))?;
            let slot = self.local_with_identity(
                u64_ty,
                NonParamLocalKind::Temp(expr.0),
                true,
                None,
                Some(expr),
            )?;
            let local = self.place_row(slot)?.local;
            self.emit(StmtKind::StorageLive(local), span)?;
            let seven = self.constant(u64_ty, ConstKind::Scalar { bits: 7 })?;
            self.assign(slot, Value::Use(seven), span)?;
            Some((slot, local, u64_ty))
        } else {
            None
        };

        let out_ty = self.place_row(dest)?.ty;
        let out_ground = self.ground_row(out_ty)?;
        let out_never = matches!(self.node(out_ty)?, PNode::Never);
        let fut_ref_ty = self.new_type(PNode::Ref(Mutbl::Mut, held_ground))?;
        let fut_ref_ground = self.ground_row(fut_ref_ty)?;
        let pin_args = self
            .subst
            .ground
            .intern_list(&[fut_ref_ground])
            .map_err(BuildError::Erasure)?;
        let pin_ty = self.new_type(PNode::Adt(coro.items.pin, pin_args))?;
        let poll_args = self
            .subst
            .ground
            .intern_list(&[out_ground])
            .map_err(BuildError::Erasure)?;
        let poll_ty = self.new_type(PNode::Adt(coro.items.poll, poll_args))?;
        let poll_callee_args = self
            .subst
            .ground
            .intern_list(&[held_ground])
            .map_err(BuildError::Erasure)?;
        let poll_callee = self.direct_callee(poll_item, poll_callee_args, true)?;

        // Loop-local scratch slots: live strictly within one poll iteration,
        // never across `StmtKind::Suspend`.
        let fut_ref = self.local_with_identity(
            fut_ref_ty,
            NonParamLocalKind::Temp(expr.0),
            true,
            None,
            Some(expr),
        )?;
        let fut_ref_local = self.place_row(fut_ref)?.local;
        let pin = self.local_with_identity(
            pin_ty,
            NonParamLocalKind::Temp(expr.0),
            true,
            None,
            Some(expr),
        )?;
        let pin_local = self.place_row(pin)?.local;
        let poll_res = self.local_with_identity(
            poll_ty,
            NonParamLocalKind::Temp(expr.0),
            true,
            None,
            Some(expr),
        )?;
        let poll_res_local = self.place_row(poll_res)?.local;

        let head = self.block(BlockKind::Normal)?;
        self.emit(StmtKind::Goto(head), span)?;
        self.begin(head)?;

        if let Some((slot, _, u64_ty)) = planted {
            let sink = self.local_with_identity(
                u64_ty,
                NonParamLocalKind::Temp(expr.0),
                true,
                None,
                Some(expr),
            )?;
            let sink_local = self.place_row(sink)?.local;
            self.emit(StmtKind::StorageLive(sink_local), span)?;
            self.assign(sink, Value::Use(Operand::Copy(slot)), span)?;
            self.emit(StmtKind::StorageDead(sink_local), span)?;
        }

        self.emit(StmtKind::StorageLive(fut_ref_local), span)?;
        self.borrow(fut_ref, fut, BorrowKind::Mut, span)?;
        self.emit(StmtKind::StorageLive(pin_local), span)?;
        let pin_ops = self.ops(&[Operand::Move(fut_ref)])?;
        self.assign(
            pin,
            Value::Aggregate { kind: AggregateKind::Adt(0), ty: pin_ty, operands: pin_ops },
            span,
        )?;
        self.emit(StmtKind::StorageDead(fut_ref_local), span)?;
        self.emit(StmtKind::StorageLive(poll_res_local), span)?;
        self.emit_call(
            poll_callee,
            &[Operand::Move(pin), Operand::Copy(coro.cx)],
            &[],
            Some(poll_res),
            expr,
        )?;
        if self.current.is_none() {
            return Ok(());
        }
        self.emit(StmtKind::StorageDead(pin_local), span)?;

        let pending = self.block(BlockKind::Normal)?;
        let cancel = self.block(BlockKind::Normal)?;
        if out_never {
            self.emit(StmtKind::Goto(pending), span)?;
        } else {
            let ready = self.block(BlockKind::Normal)?;
            let (tag_node, variants) = self.enum_discriminant_info(expr, coro.items.poll)?;
            let tag_ty = self.new_type(tag_node)?;
            let tag = self.local_with_identity(
                tag_ty,
                NonParamLocalKind::Temp(expr.0),
                true,
                None,
                Some(expr),
            )?;
            let tag_local = self.place_row(tag)?.local;
            self.emit(StmtKind::StorageLive(tag_local), span)?;
            self.assign(tag, Value::Discriminant(poll_res), span)?;
            let ready_disc = self.variant_discriminant(coro.items.poll, coro.items.ready, variants)?;
            let case_start = ix(self.air.0.cases.len())?;
            self.air.0.cases.push(SwitchCase { value: ready_disc, target: ready });
            let cases = Range { start: case_start, end: ix(self.air.0.cases.len())? };
            self.emit(
                StmtKind::SwitchInt { on: Operand::Copy(tag), cases, otherwise: pending },
                span,
            )?;

            self.begin(pending)?;
            self.emit(StmtKind::StorageDead(tag_local), span)?;
            self.emit(StmtKind::StorageDead(poll_res_local), span)?;
            let pending_ops = self.ops(&[])?;
            self.assign(
                coro.result,
                Value::Aggregate {
                    kind: AggregateKind::Adt(coro.items.pending),
                    ty: coro.poll_ty,
                    operands: pending_ops,
                },
                span,
            )?;
            self.emit(
                StmtKind::Suspend { kind: SuspendKind::Await, resume: head, drop: cancel },
                span,
            )?;

            self.begin(cancel)?;
            self.exit_scope(0, 0, span)?;
            self.emit(StmtKind::Cancelled, span)?;

            self.begin(ready)?;
            self.emit(StmtKind::StorageDead(tag_local), span)?;
            let down = self.project(poll_res, Proj::Downcast(coro.items.ready), poll_ty)?;
            let payload = self.project(down, Proj::Field(0), out_ty)?;
            let value = self.consume(payload)?;
            self.assign(dest, Value::Use(value), span)?;
            self.emit(StmtKind::StorageDead(poll_res_local), span)?;
            if let Some((_, local, _)) = planted {
                self.emit(StmtKind::StorageDead(local), span)?;
            }
            self.exit_scope(fut_mark, defer_mark, span)?;
            self.work.0.live.truncate(fut_mark);
            self.work.0.defers.truncate(defer_mark);
            return Ok(());
        }

        // `out_never` path: `Poll::Ready(!)` is uninhabited, so poll always yields `Pending`.
        self.begin(pending)?;
        self.emit(StmtKind::StorageDead(poll_res_local), span)?;
        let pending_ops = self.ops(&[])?;
        self.assign(
            coro.result,
            Value::Aggregate {
                kind: AggregateKind::Adt(coro.items.pending),
                ty: coro.poll_ty,
                operands: pending_ops,
            },
            span,
        )?;
        self.emit(
            StmtKind::Suspend { kind: SuspendKind::Await, resume: head, drop: cancel },
            span,
        )?;

        self.begin(cancel)?;
        self.exit_scope(0, 0, span)?;
        self.emit(StmtKind::Cancelled, span)?;
        Ok(())
    }

    fn capture_source(&mut self, field: blaze_typeck::EnvField) -> Result<(PlaceId, u32), BuildError>
using alloc: Alloc<'a> {
        if let Some(place) = self.work.0.bindings.get(field.base.ix()).copied().flatten() {
            return Ok((place, 0));
        }
        // A nested closure can capture a place that the enclosing closure
        // holds only by projection. Start at that field of its environment.
        let (index, outer) = self
            .work.0.capture_fields
            .iter()
            .copied()
            .enumerate()
            .find(|&(_, outer)| {
                outer.base == field.base
                    && outer.len <= field.len
                    && (0..outer.len).all(|offset| {
                        outer.proj(self.checked, offset).map(|(proj, _)| proj)
                            == field.proj(self.checked, offset).map(|(proj, _)| proj)
                    })
            })
            .ok_or(malformed("a nested closure capture without an enclosing binding or capture"))?;

        let place = self
            .work.0.captures
            .get(index)
            .map(|capture| capture.referent)
            .ok_or(malformed("an enclosing closure capture without an AIR place"))?;
        Ok((place, outer.len))
    }

    fn path(&mut self, expr: ExprId, dest: PlaceId, span: Span) -> Result<(), BuildError>
using alloc: Alloc<'a> {
        let ty = self.place_row(dest)?.ty;
        let kind = if let PNode::FnDef(key, args) = self.node(ty)? {
            ConstKind::FnItem {
                item: self.item(key, ref_kind::FN)?,
                args: self.type_list(args, 0)?,
            }
        } else {
            match self.expr_def(expr) {
                Some(Def::Ctor { variant, .. }) => {
                    return self.aggregate(expr, dest, &[], AggregateKind::Adt(variant));
                }
                Some(Def::Const(_) | Def::TyParam(_)) => self.const_path_kind(expr)?,
                Some(Def::Static(item, _)) => {
                    let facts =
                        self.adts.static_item(item).ok_or(BuildError::NoStatic { expr, item })?;
                    if facts.extern_weak {
                        if facts.thread_local {
                            return Err(self.unsupported(expr, "a thread-local extern_weak static"));
                        }
                        ConstKind::StaticAddr(self.item(item, ref_kind::STATIC)?)
                    } else {
                        let place = self.place(expr)?;
                        return self.assign(dest, Value::Use(self.consume(place)?), span);
                    }
                }
                None | Some(Def::Fn(_) | Def::Adt(_) | Def::Trait(_) | Def::Prim(_)
                    | Def::SelfTy | Def::Alias(_)) => {
                    return Err(self.unsupported(expr, "an unresolved AIR value path"));
                }
            }
        };
        let value = self.constant(ty, kind)?;
        self.assign(dest, Value::Use(value), span)
    }

    pub(super) fn const_path_kind(&mut self, expr: ExprId) -> Result<ConstKind, BuildError>
    using alloc: Alloc<'a> {
        match self.expr_def(expr) {
            Some(Def::Const(key)) => {
                let args = self.ground_args(self.checked.const_args_of(expr).unwrap_or(List::EMPTY))?;
                Ok(ConstKind::Item {
                    item: self.item(key, ref_kind::CONST)?,
                    args: self.type_list(args, 0)?,
                })
            }
            Some(Def::TyParam(index)) => {
                let arg = self.subst.args.get(idx(index)).copied()
                    .ok_or(malformed("a const generic argument"))?;
                self.const_arg_kind(arg)
            }
            None | Some(Def::Fn(_) | Def::Static(..) | Def::Ctor { .. } | Def::Adt(_)
                | Def::Trait(_) | Def::Prim(_) | Def::SelfTy | Def::Alias(_)) => {
                Err(self.unsupported(expr, "an AIR const path without a resolved constant"))
            }
        }
    }

    fn const_arg_kind(&self, arg: PTy) -> Result<ConstKind, BuildError> {
        let node = self.subst.ground.view().node(arg).map_err(BuildError::Erasure)?;
        if let PNode::ConstValue { bits, .. } = node {
            Ok(ConstKind::Scalar { bits })
        } else if let PNode::ConstParam(index) = node {
            Ok(ConstKind::Param(index))
        } else {
            Err(malformed("an AIR const argument without a value or parameter"))
        }
    }

    pub(super) fn enum_discriminant(
        &mut self,
        expr: ExprId,
        source: PlaceId,
        item: ItemKey,
    ) -> Result<Operand, BuildError>
    using alloc: Alloc<'a> {
        let (ty, variants) = self.enum_discriminant_info(expr, item)?;
        let constant = if variants == 1 {
            let value = self.adts.facts().discriminant(item, 0).map_err(missing_record)?.unwrap_or(0);
            Some(u128::from_ne_bytes(value.to_ne_bytes()))
        } else {
            None
        };
        let ty = self.new_type(ty)?;
        if let Some(bits) = constant {
            return self.constant(ty, ConstKind::Scalar { bits });
        }
        let tag = self.temp(ty, expr)?;
        self.assign(tag, Value::Discriminant(source), self.span(expr))?;
        Ok(Operand::Copy(tag))
    }

    pub(super) fn freeze(&mut self, operand: Operand, expr: ExprId) -> Result<Operand, BuildError>
using alloc: Alloc<'a> {
        if matches!(operand, Operand::Const(_)) {
            return Ok(operand);
        }
        let tmp = self.materialize(operand, expr)?;
        self.consume(tmp)
    }

    fn materialize(&mut self, operand: Operand, expr: ExprId) -> Result<PlaceId, BuildError>
    using alloc: Alloc<'a> {
        let tmp = self.temp(self.operand_type(operand)?, expr)?;
        self.assign(tmp, Value::Use(operand), self.span(expr))?;
        Ok(tmp)
    }

    fn int_min(&self, ty: AirTy) -> Result<Option<u128>, BuildError> {
        Ok(self.int_shape(ty)?.and_then(|(bits, signed)| signed.then(|| 1u128 << (bits - 1))))
    }

    fn unrefined_node(&self, ty: AirTy) -> Result<PNode, BuildError> {
        let mut node = self.node(ty)?;
        while let PNode::Pat(base, _) = node {
            node = self.subst.ground.view().node(base).map_err(BuildError::Erasure)?;
        }
        Ok(node)
    }

    pub(super) fn is_integer(&self, ty: AirTy) -> Result<bool, BuildError> {
        Ok(matches!(self.unrefined_node(ty)?, PNode::Int(_) | PNode::Uint(_)))
    }

    /// Typeck proves domain inclusion, including for refined source ranges.
    /// Stage B uses the source signedness and the target's actual pointer width.
    fn widen_integer(
        &mut self,
        value: Operand,
        dst_ty: AirTy,
        expr: ExprId,
    ) -> Result<Operand, BuildError> using alloc: Alloc<'a> {
        let src = self.operand_type(value)?;
        if src != dst_ty && self.is_integer(dst_ty)? && self.is_integer(src)? {
            self.cast_value(expr, value, dst_ty, CastKind::IntToInt)
        } else {
            Ok(value)
        }
    }

    fn scalar_base_operand(
        &mut self,
        expr: ExprId,
        operand: Operand,
    ) -> Result<Operand, BuildError>
using alloc: Alloc<'a> {
        let ty = self.operand_type(operand)?;
        let PNode::Pat(mut base, _) = self.node(ty)? else {
            return Ok(operand);
        };
        let types = self.subst.ground.view();
        let kind = loop {
            let node = types.node(base).map_err(BuildError::Erasure)?;
            if let PNode::Pat(inner, _) = node {
                base = inner;
            } else if matches!(node, PNode::Ptr(..)) {
                break CastKind::PtrToPtr;
            } else if matches!(node, PNode::Bool | PNode::Int(_) | PNode::Uint(_) | PNode::Char) {
                break CastKind::IntToInt;
            } else {
                return Err(self.unsupported(expr, "a refined AIR scalar with a non-scalar base"));
            }
        };
        let ty = self.air_type(base)?;
        self.cast_value(expr, operand, ty, kind)
    }

    pub(super) fn int_shape(&self, ty: AirTy) -> Result<Option<(u32, bool)>, BuildError> {
        use blaze_typeck::IntTy;
        let ptr = self.adts.target_layout().ptr_bits();
        let node = self.unrefined_node(ty)?;
        let (width, signed) = if let PNode::Int(ty) = node {
            (
                match ty {
                    IntTy::I8 => 8,
                    IntTy::I16 => 16,
                    IntTy::I32 => 32,
                    IntTy::I64 => 64,
                    IntTy::I128 => 128,
                    IntTy::Isize => ptr,
                    IntTy::Bits(w) => u32::from(w.get()),
                },
                true,
            )
        } else if let PNode::Uint(ty) = node {
            (
                match ty {
                    UintTy::U8 => 8,
                    UintTy::U16 => 16,
                    UintTy::U32 => 32,
                    UintTy::U64 => 64,
                    UintTy::U128 => 128,
                    UintTy::Usize => ptr,
                    UintTy::Bits(w) => u32::from(w.get()),
                },
                false,
            )
        } else {
            return Ok(None);
        };
        if !(1..=128).contains(&width) {
            return Err(malformed("an AIR integer width outside 1..=128"));
        }
        Ok(Some((width, signed)))
    }

    pub(super) fn test_value(
        &mut self,
        expr: ExprId,
        op: BinOp,
        lhs: Operand,
        rhs: Operand,
    ) -> Result<Operand, BuildError> using alloc: Alloc<'a> {
        let lhs = self.scalar_base_operand(expr, lhs)?;
        let rhs = self.scalar_base_operand(expr, rhs)?;
        let ty = self.new_type(PNode::Bool)?;
        self.emit_binary(expr, ty, op, lhs, rhs)
    }

    fn emit_binary(
        &mut self,
        expr: ExprId,
        ty: AirTy,
        op: BinOp,
        lhs: Operand,
        rhs: Operand,
    ) -> Result<Operand, BuildError> using alloc: Alloc<'a> {
        let place = self.temp(ty, expr)?;
        self.assign(place, Value::Binary { op, lhs, rhs }, self.span(expr))?;
        Ok(Operand::Copy(place))
    }

    fn assert(
        &mut self,
        expr: ExprId,
        cond: Operand,
        expected: bool,
        kind: AssertKind,
        msg: &[Operand],
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        let span = self.span(expr);
        let next = self.block(BlockKind::Normal)?;
        let unwind = self.unwind(self.work.0.live.len(), span)?;
        let msg = self.ops(msg)?;
        self.emit(StmtKind::Assert { cond, expected, kind, msg, next, unwind }, span)?;
        self.begin(next)
    }

    fn binary(
        &mut self,
        expr: ExprId,
        dest: PlaceId,
        op: RustBin,
        lhs: Operand,
        rhs: Operand,
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        if let Some((item, args)) = self.callee_of(expr)? {
            let args = self.ground_args(args)?;
            let callee = self.direct_callee(item, args, true)?;
            return self.emit_call(callee, &[lhs, rhs], &[], Some(dest), expr);
        }
        let lhs = self.scalar_base_operand(expr, lhs)?;
        let rhs = self.scalar_base_operand(expr, rhs)?;
        let op = match op {
            RustBin::Add => BinOp::Add,
            RustBin::Sub => BinOp::Sub,
            RustBin::Mul => BinOp::Mul,
            RustBin::Div => BinOp::Div,
            RustBin::Rem => BinOp::Rem,
            RustBin::BitAnd => BinOp::BitAnd,
            RustBin::BitOr => BinOp::BitOr,
            RustBin::BitXor => BinOp::BitXor,
            RustBin::Shl => BinOp::Shl,
            RustBin::Shr => BinOp::Shr,
            RustBin::Eq => BinOp::Eq,
            RustBin::Ne => BinOp::Ne,
            RustBin::Lt => BinOp::Lt,
            RustBin::Le => BinOp::Le,
            RustBin::Gt => BinOp::Gt,
            RustBin::Ge => BinOp::Ge,
            RustBin::And | RustBin::Or => {
                return Err(malformed("a short-circuit AIR binary operator"));
            }
        };
        let ty = self.operand_type(lhs)?;
        let Some((width, signed)) = self.int_shape(ty)? else {
            return self.assign(dest, Value::Binary { op, lhs, rhs }, self.span(expr));
        };
        if matches!(op, BinOp::Div | BinOp::Rem) {
            let zero = self.constant(ty, ConstKind::Scalar { bits: 0 })?;
            let is_zero = self.test_value(expr, BinOp::Eq, rhs, zero)?;
            let kind = if op == BinOp::Div {
                AssertKind::DivisionByZero
            } else {
                AssertKind::RemainderByZero
            };
            self.assert(expr, is_zero, false, kind, &[])?;
            if let Some(min) = self.int_min(ty)? {
                let min = self.constant(ty, ConstKind::Scalar { bits: min })?;
                let neg_one =
                    self.constant(ty, ConstKind::Scalar { bits: u128::MAX >> (128 - width) })?;
                let is_min = self.test_value(expr, BinOp::Eq, lhs, min)?;
                let is_neg_one = self.test_value(expr, BinOp::Eq, rhs, neg_one)?;
                let overflow = self.test_value(expr, BinOp::BitAnd, is_min, is_neg_one)?;
                self.assert(expr, overflow, false, AssertKind::Overflow(op), &[])?;
            }
        }
        let checked = self.adts.overflow_checks().on();
        if matches!(op, BinOp::Shl | BinOp::Shr) {
            let rhs_ty = self.operand_type(rhs)?;
            let (rhs_width, rhs_signed) = self
                .int_shape(rhs_ty)?
                .ok_or(malformed("an AIR shift with a non-integer count"))?;
            if checked {
                if rhs_signed {
                    let zero = self.constant(rhs_ty, ConstKind::Scalar { bits: 0 })?;
                    let negative = self.test_value(expr, BinOp::Lt, rhs, zero)?;
                    self.assert(expr, negative, false, AssertKind::Overflow(op), &[])?;
                }
                if let Some(bits) = shift_upper_bound(width, rhs_width, rhs_signed) {
                    let too_large = self.constant(rhs_ty, ConstKind::Scalar { bits })?;
                    let overflow = self.test_value(expr, BinOp::Ge, rhs, too_large)?;
                    self.assert(expr, overflow, false, AssertKind::Overflow(op), &[])?;
                }
            }
            let (rhs, count_ty) = if checked {
                // The count is proven in range. Masking loses valid bits for u3, u24, etc.
                (rhs, rhs_ty)
            } else {
                let (reduce, bits) = wrapping_shift_reduction(width);
                let signed_rem = reduce == BinOp::Rem && rhs_signed;
                let count_ty = if signed_rem {
                    // Converting -1 to unsigned first adds 2^N before the remainder.
                    let int = if rhs_width > 64 { blaze_typeck::IntTy::I128 } else { blaze_typeck::IntTy::I64 };
                    self.new_type(PNode::Int(int))?
                } else if reduce == BinOp::Rem || rhs_width - u32::from(rhs_signed) < width.ilog2() {
                    // The mask must fit the positive range too, or a later widening
                    // cast can sign-extend the reduced count (e.g. i3 into u8).
                    let unsigned = if rhs_width > 64 { UintTy::U128 } else { UintTy::U64 };
                    self.new_type(PNode::Uint(unsigned))?
                } else {
                    rhs_ty
                };
                let count = if count_ty == rhs_ty {
                    rhs
                } else {
                    self.cast_value(expr, rhs, count_ty, CastKind::IntToInt)?
                };
                let bound = self.constant(count_ty, ConstKind::Scalar { bits })?;
                let reduced = if signed_rem {
                    let bits = if rhs_width > 64 { 127 } else { 63 };
                    let sign = self.constant(count_ty, ConstKind::Scalar { bits })?;
                    signed_shift_count(count, bound, sign, |op, a, b| {
                        self.emit_binary(expr, count_ty, op, a, b)
                    })?
                } else {
                    self.emit_binary(expr, count_ty, reduce, count, bound)?
                };
                (reduced, count_ty)
            };
            let rhs = if count_ty == ty {
                rhs
            } else {
                self.cast_value(expr, rhs, ty, CastKind::IntToInt)?
            };
            return self.assign(dest, Value::Binary { op, lhs, rhs }, self.span(expr));
        }
        if checked && matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) {
            let result = self.emit_binary(expr, ty, op, lhs, rhs)?;
            if op == BinOp::Mul {
                self.assert_mul(expr, ty, width, signed, lhs, rhs, result)?;
            } else {
                let overflow = if !signed && op == BinOp::Add {
                    self.test_value(expr, BinOp::Lt, result, lhs)?
                } else if !signed {
                    self.test_value(expr, BinOp::Lt, lhs, rhs)?
                } else {
                    let first = self.emit_binary(expr, ty, BinOp::BitXor, lhs, result)?;
                    let second_base = if op == BinOp::Add { result } else { lhs };
                    let second = self.emit_binary(expr, ty, BinOp::BitXor, rhs, second_base)?;
                    let overflow_bits =
                        self.emit_binary(expr, ty, BinOp::BitAnd, first, second)?;
                    let zero = self.constant(ty, ConstKind::Scalar { bits: 0 })?;
                    self.test_value(expr, BinOp::Lt, overflow_bits, zero)?
                };
                self.assert(expr, overflow, false, AssertKind::Overflow(op), &[])?;
            }
            return self.assign(dest, Value::Use(result), self.span(expr));
        }
        self.assign(dest, Value::Binary { op, lhs, rhs }, self.span(expr))
    }

    fn assert_mul(
        &mut self,
        expr: ExprId,
        ty: AirTy,
        width: u32,
        signed: bool,
        lhs: Operand,
        rhs: Operand,
        result: Operand,
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        let span = self.span(expr);
        let join = self.block(BlockKind::Normal)?;
        let zero = self.constant(ty, ConstKind::Scalar { bits: 0 })?;
        let is_zero = self.test_value(expr, BinOp::Eq, rhs, zero)?;
        self.test_switch(is_zero, 1, join, span)?;
        if signed {
            let neg_one =
                self.constant(ty, ConstKind::Scalar { bits: u128::MAX >> (128 - width) })?;
            let is_neg_one = self.test_value(expr, BinOp::Eq, rhs, neg_one)?;
            let negative_one = self.block(BlockKind::Normal)?;
            self.test_switch(is_neg_one, 1, negative_one, span)?;
            let division_path = self
                .current
                .take()
                .ok_or(malformed("missing AIR multiplication check continuation"))?;
            self.begin(negative_one)?;
            let min = self.constant(ty, ConstKind::Scalar { bits: 1u128 << (width - 1) })?;
            let overflow = self.test_value(expr, BinOp::Eq, lhs, min)?;
            self.assert(expr, overflow, false, AssertKind::Overflow(BinOp::Mul), &[])?;
            self.emit(StmtKind::Goto(join), span)?;
            self.current = Some(division_path);
        }
        let quotient = self.emit_binary(expr, ty, BinOp::Div, result, rhs)?;
        let overflow = self.test_value(expr, BinOp::Ne, quotient, lhs)?;
        self.assert(expr, overflow, false, AssertKind::Overflow(BinOp::Mul), &[])?;
        self.emit(StmtKind::Goto(join), span)?;
        self.begin(join)
    }

    fn cast(
        &mut self,
        expr: ExprId,
        dest: PlaceId,
        operand: Operand,
        ty: AirTy,
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        let span = self.span(expr);
        let mut operand = self.scalar_base_operand(expr, operand)?;
        let mut from = self.node(self.operand_type(operand)?)?;
        let to = self.node(ty)?;
        if let (PNode::Adt(item, _), PNode::Int(_) | PNode::Uint(_)) = (from, to) {
            let source = match operand {
                Operand::Copy(place) => place,
                Operand::Move(_) | Operand::Const(_) => self.materialize(operand, expr)?,
            };
            let operand = self.enum_discriminant(expr, source, item)?;
            return self.assign(dest, Value::Cast { kind: CastKind::IntToInt, operand, ty }, span);
        }
        if matches!(from, PNode::FnDef(..)) && matches!(to, PNode::Int(_) | PNode::Uint(_)) {
            // Reification produces a code address. A thin raw pointer carries it without
            // needing the function signature for a call that will never occur here.
            let unit = self.new_type(PNode::Tuple(List::EMPTY))?;
            from = PNode::Ptr(Mutbl::Not, self.ground_row(unit)?);
            let ptr = self.new_type(from)?;
            operand = self.cast_value(expr, operand, ptr, CastKind::ReifyFnPointer)?;
        }
        let mut kind = self.cast_kind(expr, from, to)?;
        let address = PNode::Uint(blaze_typeck::UintTy::Usize);
        // Stage B's address conversions require pointer-width integers.
        if kind == CastKind::ExposeAddr && to != address {
            let address = self.new_type(address)?;
            operand = self.cast_value(expr, operand, address, kind)?;
            kind = CastKind::IntToInt;
        } else if kind == CastKind::FromExposedAddr && from != address {
            let address = self.new_type(address)?;
            operand = self.cast_value(expr, operand, address, CastKind::IntToInt)?;
        }
        self.assign(dest, Value::Cast { kind, operand, ty }, span)
    }

    fn cast_kind(&self, expr: ExprId, from: PNode, to: PNode) -> Result<CastKind, BuildError> {
        let float = |ty| matches!(ty, PNode::Float(_));
        let integer = |ty| {
            matches!(
                ty,
                PNode::Int(_) | PNode::Uint(_) | PNode::Bool | PNode::Char | PNode::Pat(..)
            )
        };
        let ptr = |ty| matches!(ty, PNode::Ptr(..) | PNode::Ref(..) | PNode::FnPtr(..));
        let kind = match () {
            _ if integer(from) && integer(to) => CastKind::IntToInt,
            _ if integer(from) && float(to) => CastKind::IntToFloat,
            _ if float(from) && integer(to) => CastKind::FloatToInt,
            _ if float(from) && float(to) => CastKind::FloatToFloat,
            _ if matches!(from, PNode::FnDef(..))
                && matches!(to, PNode::FnPtr(..) | PNode::Ptr(..)) =>
            {
                CastKind::ReifyFnPointer
            }
            _ if matches!(from, PNode::FnPtr(..)) && matches!(to, PNode::Ptr(..)) => {
                CastKind::FnPtrToPtr
            }
            _ if ptr(from) && ptr(to) => CastKind::PtrToPtr,
            _ if ptr(from) && integer(to) => CastKind::ExposeAddr,
            _ if integer(from) && ptr(to) => CastKind::FromExposedAddr,
            () => {
                return Err(self
                    .unsupported(expr, "an AIR cast between these source and destination types"));
            }
        };
        Ok(kind)
    }
}

#[cfg(feature = "regex")]
impl<'a, A: Allocator + Copy> Lower<'a, '_, '_, '_, '_, '_, '_, A> {
    // Single-Pass Regex Match Lowering (`CompleteDfa` + `ReverseSuffixTrie`)

    /// Pure type-only check (emits zero AIR) verifying `scrutinee` peels through `<= 256`
    /// references to `PNode::Str`, preventing double evaluation of `scrutinee` on fast-path bailout.
    fn scrutinee_peels_to_str(&mut self, scrutinee: ExprId) -> Result<bool, BuildError>
    using alloc: Alloc<'a> {
        let mut ty = self.adjusted_type(scrutinee)?;
        for _ in 0..256 {
            if matches!(self.node(ty)?, PNode::Str) {
                return Ok(true);
            }
            let Some(inner) = self.pattern_pointee(ty)? else {
                return Ok(false);
            };
            ty = self.air_type(inner)?;
        }
        Ok(false)
    }

    fn regex_str_place(&mut self, mut source: PlaceId) -> Result<Option<PlaceId>, BuildError>
    using alloc: Alloc<'a> {
        for _ in 0..256 {
            let ty = self.place_row(source)?.ty;
            if matches!(self.node(ty)?, PNode::Str) {
                return Ok(Some(source));
            }
            let Some(inner) = self.pattern_pointee(ty)? else {
                return Ok(None);
            };
            let inner = self.air_type(inner)?;
            source = self.project(source, Proj::Deref, inner)?;
        }
        Ok(None)
    }

    /// Lowers a single `Pat::Regex` arm inside a general match / `if let` via the compiled
    /// single-arm [`CompiledMultiDfa`] / [`ReverseSuffixTrie`], branching to `fail` on mismatch.
    pub(super) fn test_regex_pat(
        &mut self,
        pat: PatId,
        first: u32,
        len: u32,
        source: PlaceId,
        fail: Block,
        expr: ExprId,
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        let Some(str_place) = self.regex_str_place(source)? else {
            return Err(BuildError::UnsupportedPat {
                pat,
                what: "a regex pattern with an incompatible non-`str` scrutinee",
            });
        };
        let pattern = self
            .body
            .regex_text_at(first, len)
            .map_err(BuildError::Erasure)?;
        let arms = [RegexArm { pattern }];
        let report = check_regex_match(&arms, true, RegexDfaLimits::SHIPPED, self.backing)
            .map_err(|error| BuildError::UnsupportedPat {
                pat,
                what: match error.kind {
                    RegexDfaErrorKind::Parse { .. } => "a regex pattern that failed to parse",
                    RegexDfaErrorKind::UnsupportedAnchor { .. } => "an unsupported regex anchor",
                    RegexDfaErrorKind::TooManyArms { .. } => "too many regex arms",
                    RegexDfaErrorKind::NfaStateBudgetExceeded { .. } => "a regex exceeding the NFA budget",
                    RegexDfaErrorKind::DfaStateBudgetExceeded { .. } => "a regex exceeding the DFA budget",
                    RegexDfaErrorKind::TooManyMinterms { .. } => "too many regex minterms",
                    RegexDfaErrorKind::Alloc(_) => "allocation failure during regex compilation",
                },
            })?;
        if report.arm_captures.as_slice().iter().any(|ac| !ac.bindings.is_empty()) {
            return Err(BuildError::UnsupportedPat {
                pat,
                what: "named regex captures (`(?<name>...)`) are not yet lowered in AIR",
            });
        }
        let matched = self.block(BlockKind::Normal)?;
        let span = self.pat_span(pat);
        self.emit_compiled_regex_dispatch(&report.compiled, str_place, &[matched], fail, expr, span)?;
        self.begin(matched)
    }

    /// Attempts to lower an entire `Expr::Match` on `&str`/`str` whose arms are unguarded
    /// `Pat::Regex` patterns (plus an optional trailing wildcard/binding arm) into a single-pass
    /// combined DFA or `ReverseSuffixTrie` dispatch plan. Returns `Ok(false)` to fall through to
    /// [`Self::lower_match`] for mixed/guarded/non-regex matches.
    fn try_lower_regex_match(
        &mut self,
        expr: ExprId,
        scrutinee: ExprId,
        arms_list: List,
        dest: PlaceId,
    ) -> Result<bool, BuildError> using alloc: Alloc<'a> {
        let arms = self
            .body
            .arms
            .get(super::list_range(arms_list)?)
            .ok_or(malformed("AIR match arms"))?;
        if arms.is_empty() || !self.scrutinee_peels_to_str(scrutinee)? {
            return Ok(false);
        }

        // Collect all regex arms in source order and verify eligibility before emitting any AIR.
        let mut regex_arms = super::scratch(CapVec::<RegexArm<'_>>::new(), alloc);
        let mut regex_arm_owner = super::scratch(CapVec::<usize>::new(), alloc);
        let mut arm_has_bindings = super::scratch(CapVec::<bool>::with_capacity(arms.len()), alloc);
        let mut wildcard_arm: Option<usize> = None;
        let mut work = super::scratch(CapVec::<PatId>::new(), alloc);

        for (arm_idx, arm) in arms.iter().enumerate() {
            if wildcard_arm.is_some() {
                arm_has_bindings.push(false);
                continue;
            }
            if arm.guard.is_some() {
                return Ok(false);
            }
            let has_binds = !self.pattern_bindings(arm.pat, None)?.0.is_empty();
            arm_has_bindings.push(has_binds);
            work.clear();
            work.push(arm.pat);
            let mut arm_has_regex = false;
            let mut arm_is_wild = false;
            let mut arm_has_or = false;
            let limit = self.body.pats.len().saturating_add(1);
            let mut steps = 0usize;
            while let Some(pid) = work.pop() {
                steps += 1;
                if steps > limit {
                    return Ok(false);
                }
                match self.pat(pid)? {
                    Pat::Regex { first, len } => {
                        let pattern = self
                            .body
                            .regex_text_at(first, len)
                            .map_err(BuildError::Erasure)?;
                        regex_arms.push(RegexArm { pattern });
                        regex_arm_owner.push(arm_idx);
                        arm_has_regex = true;
                    }
                    Pat::Wild | Pat::Bind { sub: None, ty: None, .. } => {
                        arm_is_wild = true;
                    }
                    Pat::Bind { sub: Some(inner), ty: None, .. } | Pat::Ref { inner, .. } => {
                        work.push(inner);
                    }
                    Pat::Or { alts } => {
                        arm_has_or = true;
                        let slice = self
                            .body
                            .pat_lists
                            .get(super::list_range(alts)?)
                            .ok_or(malformed("an AIR or-pattern list"))?;
                        for &alt in slice.iter().rev() {
                            work.push(alt);
                        }
                    }
                    Pat::Missing | Pat::Bind { ty: Some(_), .. } | Pat::Tuple { .. }
                    | Pat::Lit(_) | Pat::NegLit(_) | Pat::Path(_) | Pat::TupleStruct { .. }
                    | Pat::Struct { .. } | Pat::Record { .. } | Pat::Slice { .. }
                    | Pat::Range { .. } => return Ok(false),
                }
            }
            // Or-patterns with bindings need per-alternative binding aliasing handled by `lower_match`.
            if arm_has_or && has_binds {
                return Ok(false);
            }
            if arm_is_wild {
                if arm_has_regex {
                    return Ok(false);
                }
                wildcard_arm = Some(arm_idx);
            } else if !arm_has_regex {
                return Ok(false);
            }
        }

        if regex_arms.is_empty() {
            return Ok(false);
        }

        let report = match check_regex_match(
            regex_arms.as_slice(),
            wildcard_arm.is_some(),
            RegexDfaLimits::SHIPPED,
            self.backing,
        ) {
            Ok(report) => report,
            Err(error) if matches!(error.kind, RegexDfaErrorKind::Alloc(_)) => {
                return Err(self.unsupported(expr, "allocation failure during regex compilation"));
            }
            // A combined DFA can exceed the budget even when each arm fits independently.
            Err(_) => return Ok(false),
        };
        if report.arm_captures.as_slice().iter().any(|ac| !ac.bindings.is_empty()) {
            return Ok(false);
        }

        // All eligibility checks passed before emitting ANY AIR — now lower the scrutinee once.
        let span = self.span(expr);
        let outer = self.work.0.live.len();
        let outer_defers = self.work.0.defers.len();
        let scrutinee_place = self.place_base(scrutinee)?;
        let Some(str_place) = self.regex_str_place(scrutinee_place)? else {
            return Err(malformed("a regex match scrutinee whose type peeled to `str` failed deref"));
        };

        let join = self.block(BlockKind::Normal)?;
        let mut arm_entry_blocks = super::scratch(CapVec::<Option<Block>>::with_capacity(arms.len()), alloc);
        for _ in 0..arms.len() {
            arm_entry_blocks.push(None);
        }
        let mut regex_targets = super::scratch(CapVec::<Block>::with_capacity(regex_arms.len()), alloc);
        for &owner_idx in regex_arm_owner.as_slice() {
            let slot = arm_entry_blocks.get_mut(owner_idx).ok_or(malformed("a regex arm owner"))?;
            let blk = match *slot {
                Some(b) => b,
                None => {
                    let b = self.block(BlockKind::Normal)?;
                    *slot = Some(b);
                    b
                }
            };
            regex_targets.push(blk);
        }
        let fallback_block = if let Some(w_idx) = wildcard_arm {
            let b = self.block(BlockKind::Normal)?;
            *arm_entry_blocks.get_mut(w_idx).ok_or(malformed("a regex wildcard arm"))? = Some(b);
            b
        } else {
            self.block(BlockKind::Normal)?
        };

        self.emit_compiled_regex_dispatch(
            &report.compiled,
            str_place,
            regex_targets.as_slice(),
            fallback_block,
            expr,
            span,
        )?;

        for ((arm, &entry), &has_bindings) in arms.iter().zip(arm_entry_blocks.iter()).zip(arm_has_bindings.iter()) {
            let Some(entry) = entry else {
                continue;
            };
            self.begin(entry)?;
            let mark = self.work.0.live.len();
            let defers = self.work.0.defers.len();
            if has_bindings {
                self.bind_pattern(arm.pat, scrutinee_place)?;
            }
            self.lower_into(arm.body, dest)?;
            if self.current.is_some() {
                self.exit_scope(mark, defers, span)?;
                self.emit(StmtKind::Goto(join), span)?;
            }
            self.work.0.live.truncate(mark);
            self.work.0.defers.truncate(defers);
        }

        if wildcard_arm.is_none() {
            self.begin(fallback_block)?;
            self.emit(StmtKind::Unreachable, span)?;
        }

        if self.has_jump(join)? {
            self.begin(join)?;
            self.exit_scope(outer, outer_defers, span)?;
        }
        self.work.0.live.truncate(outer);
        self.work.0.defers.truncate(outer_defers);
        Ok(true)
    }

    fn emit_compiled_regex_dispatch<B: Allocator>(
        &mut self,
        compiled: &CompiledMultiDfa<B>,
        str_place: PlaceId,
        arm_blocks: &[Block],
        fallback: Block,
        expr: ExprId,
        span: Span,
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        if let Some(trie) = compiled.suffix_fast_path() {
            self.emit_reverse_suffix_trie(trie, str_place, arm_blocks, fallback, expr, span)
        } else {
            self.emit_complete_dfa(
                compiled.dfa(),
                compiled.minterms(),
                str_place,
                arm_blocks,
                fallback,
                expr,
                span,
            )
        }
    }

    /// Emits a zero-loop, `O(max_suffix_len)` backwards byte-switch tree for pure
    /// `re".*<literal>"` dispatch tables ([`ReverseSuffixTrie`]).
    fn emit_reverse_suffix_trie<B: Allocator>(
        &mut self,
        trie: &ReverseSuffixTrie<B>,
        str_place: PlaceId,
        arm_blocks: &[Block],
        fallback: Block,
        expr: ExprId,
        span: Span,
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        let n_nodes = trie.node_count();
        if n_nodes == 0 {
            return self.emit(StmtKind::Goto(fallback), span);
        }
        let len = self.pattern_len(str_place, expr, span)?;
        let usize_ty = self.operand_type(len)?;
        let byte_ty = self.new_type(PNode::Uint(UintTy::U8))?;
        let idx_local = self.local(usize_ty, NonParamLocalKind::Temp(expr.0), true)?;

        let mut node_blocks = super::scratch(CapVec::<Block>::with_capacity(n_nodes), alloc);
        node_blocks.push(Block(0)); // root emits in current block
        for _ in 1..n_nodes {
            node_blocks.push(self.block(BlockKind::Normal)?);
        }

        let target_for = |best: u16| -> Result<Block, BuildError> {
            if best == NO_ARM {
                Ok(fallback)
            } else {
                arm_blocks.get(usize::from(best)).copied().ok_or(malformed("a regex suffix arm"))
            }
        };

        let mut work = super::scratch(CapVec::<(usize, usize, u16)>::new(), alloc);
        work.push((0usize, 0usize, trie.node_best_arm(0)));

        while let Some((node_idx, depth, best_so_far)) = work.pop() {
            if node_idx > 0 {
                self.begin(*node_blocks.get(node_idx).ok_or(malformed("a regex suffix node"))?)?;
            }
            let default_target = target_for(best_so_far)?;
            let edges = trie.node_edges(node_idx);
            if edges.is_empty() {
                self.emit(StmtKind::Goto(default_target), span)?;
                continue;
            }

            let d_const = self.constant(usize_ty, ConstKind::Scalar { bits: Cast::<usize, u128>::widen(depth) })?;
            let has_more = self.test_value(expr, BinOp::Gt, len, d_const)?;
            self.test_switch(has_more, 0, default_target, span)?;

            let next_depth = depth.checked_add(1).ok_or(malformed("regex suffix depth overflow"))?;
            let offset = self.constant(usize_ty, ConstKind::Scalar { bits: Cast::<usize, u128>::widen(next_depth) })?;
            self.assign(idx_local, Value::Binary { op: BinOp::Sub, lhs: len, rhs: offset }, span)?;
            let proj = Proj::Index(self.place_row(idx_local)?.local);
            let elem = self.project(str_place, proj, byte_ty)?;

            let start = ix(self.air.0.cases.len())?;
            for &edge in edges {
                let next_idx = usize::try_from(edge.next).map_err(|_| malformed("a regex suffix index"))?;
                let &target = node_blocks.get(next_idx).ok_or(malformed("a regex suffix edge"))?;
                self.air.0.cases.push(SwitchCase { value: u128::from(edge.byte), target });
                let child_best = best_so_far.min(trie.node_best_arm(next_idx));
                work.push((next_idx, next_depth, child_best));
            }
            let cases = Range { start, end: ix(self.air.0.cases.len())? };
            self.emit(
                StmtKind::SwitchInt { on: Operand::Copy(elem), cases, otherwise: default_target },
                span,
            )?;
        }
        Ok(())
    }

    /// Emits a single-pass UTF-8 state-machine loop for a complete minimal DFA ([`CompleteDfa`])
    /// with O(states + classes) blocks and immediate early-exit on dead absorbing sink states.
    fn emit_complete_dfa<B: Allocator>(
        &mut self,
        dfa: &CompleteDfa<B>,
        minterms: &MintermTable<B>,
        str_place: PlaceId,
        arm_blocks: &[Block],
        fallback: Block,
        expr: ExprId,
        span: Span,
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        let num_states = dfa.state_count();
        let num_classes = dfa.class_count();
        if num_states == 0 || num_classes == 0 {
            return self.emit(StmtKind::Goto(fallback), span);
        }
        let initial = usize::try_from(dfa.start_state()).map_err(|_| malformed("a regex start index"))?;
        if initial >= num_states {
            return Err(malformed("a regex DFA start state"));
        }
        if dfa.is_dead_sink(initial) {
            return self.emit(StmtKind::Goto(fallback), span);
        }

        let len = self.pattern_len(str_place, expr, span)?;
        let usize_ty = self.operand_type(len)?;
        let byte_ty = self.new_type(PNode::Uint(UintTy::U8))?;
        let u32_ty = self.new_type(PNode::Uint(UintTy::U32))?;

        let idx = self.local(usize_ty, NonParamLocalKind::Temp(expr.0), true)?;
        let state = self.local(u32_ty, NonParamLocalKind::Temp(expr.0), true)?;
        let cls = self.local(u32_ty, NonParamLocalKind::Temp(expr.0), true)?;

        let zero_usize = self.constant(usize_ty, ConstKind::Scalar { bits: 0 })?;
        let one_usize = self.constant(usize_ty, ConstKind::Scalar { bits: 1 })?;
        let start_state = self.constant(u32_ty, ConstKind::Scalar { bits: u128::from(dfa.start_state()) })?;
        self.assign(idx, Value::Use(zero_usize), span)?;
        self.assign(state, Value::Use(start_state), span)?;

        let loop_head = self.block(BlockKind::Normal)?;
        let non_ascii_block = self.block(BlockKind::Normal)?;
        let transition_block = self.block(BlockKind::Normal)?;
        let accept_dispatch = self.block(BlockKind::Normal)?;

        self.emit(StmtKind::Goto(loop_head), span)?;

        // 1. Loop head: check `idx < len`, load `b0 = str[idx]`, split ASCII vs non-ASCII.
        self.begin(loop_head)?;
        let more = self.test_value(expr, BinOp::Lt, Operand::Copy(idx), len)?;
        self.test_switch(more, 0, accept_dispatch, span)?;

        let b0_proj = Proj::Index(self.place_row(idx)?.local);
        let b0_place = self.project(str_place, b0_proj, byte_ty)?;
        let b0_local = self.local(byte_ty, NonParamLocalKind::Temp(expr.0), false)?;
        self.assign(b0_local, Value::Use(Operand::Copy(b0_place)), span)?;

        let c_128 = self.constant(byte_ty, ConstKind::Scalar { bits: 128 })?;
        let is_ascii = self.test_value(expr, BinOp::Lt, Operand::Copy(b0_local), c_128)?;
        self.test_switch(is_ascii, 0, non_ascii_block, span)?;

        // 2. ASCII fast path: `idx += 1`, classify `b0` in 1 `SwitchInt`.
        self.assign(
            idx,
            Value::Binary { op: BinOp::Add, lhs: Operand::Copy(idx), rhs: one_usize },
            span,
        )?;
        let ascii_table = minterms.ascii_classes();
        let mut class_freq = super::scratch(CapVec::<u32>::with_capacity(num_classes), alloc);
        for _ in 0..num_classes {
            class_freq.push(0);
        }
        for &c in ascii_table {
            let slot = class_freq.get_mut(usize::from(c)).ok_or(malformed("a regex ASCII class"))?;
            *slot += 1;
        }
        let default_ascii_cls = class_freq
            .iter()
            .enumerate()
            .max_by_key(|&(_, count)| *count)
            .map_or(0usize, |(c, _)| c);

        let mut set_cls_blocks = super::scratch(CapVec::<Option<Block>>::with_capacity(num_classes), alloc);
        for _ in 0..num_classes {
            set_cls_blocks.push(None);
        }
        let default_cls_blk = self.block(BlockKind::Normal)?;
        *set_cls_blocks.get_mut(default_ascii_cls)
            .ok_or(malformed("a default regex ASCII class"))? = Some(default_cls_blk);

        let ascii_cases_start = ix(self.air.0.cases.len())?;
        for (byte_val, &c) in ascii_table.iter().enumerate() {
            let c_idx = usize::from(c);
            if c_idx == default_ascii_cls {
                continue;
            }
            let slot = set_cls_blocks.get_mut(c_idx).ok_or(malformed("a regex ASCII class block"))?;
            let blk = match *slot {
                Some(b) => b,
                None => {
                    let b = self.block(BlockKind::Normal)?;
                    *slot = Some(b);
                    b
                }
            };
            self.air.0.cases.push(SwitchCase { value: Cast::<usize, u128>::widen(byte_val), target: blk });
        }
        let ascii_cases = Range { start: ascii_cases_start, end: ix(self.air.0.cases.len())? };
        self.emit(
            StmtKind::SwitchInt {
                on: Operand::Copy(b0_local),
                cases: ascii_cases,
                otherwise: default_cls_blk,
            },
            span,
        )?;

        for (c_idx, blk) in set_cls_blocks.iter().enumerate() {
            let Some(b) = *blk else { continue };
            self.begin(b)?;
            let c_const = self.constant(u32_ty, ConstKind::Scalar { bits: Cast::<usize, u128>::widen(c_idx) })?;
            self.assign(cls, Value::Use(c_const), span)?;
            self.emit(StmtKind::Goto(transition_block), span)?;
        }

        // 3. Non-ASCII UTF-8 path (`b0 >= 0x80`).
        self.begin(non_ascii_block)?;
        let c_e0 = self.constant(byte_ty, ConstKind::Scalar { bits: 0xE0 })?;
        let c_f0 = self.constant(byte_ty, ConstKind::Scalar { bits: 0xF0 })?;
        let two_usize = self.constant(usize_ty, ConstKind::Scalar { bits: 2 })?;
        let three_usize = self.constant(usize_ty, ConstKind::Scalar { bits: 3 })?;
        let four_usize = self.constant(usize_ty, ConstKind::Scalar { bits: 4 })?;

        if let Some(uniform_cls) = minterms.non_ascii_uniform_class() {
            let b3_or_4 = self.block(BlockKind::Normal)?;
            let b4 = self.block(BlockKind::Normal)?;
            let step_done = self.block(BlockKind::Normal)?;

            let is_2 = self.test_value(expr, BinOp::Lt, Operand::Copy(b0_local), c_e0)?;
            self.test_switch(is_2, 0, b3_or_4, span)?;
            self.assign(
                idx,
                Value::Binary { op: BinOp::Add, lhs: Operand::Copy(idx), rhs: two_usize },
                span,
            )?;
            self.emit(StmtKind::Goto(step_done), span)?;

            self.begin(b3_or_4)?;
            let is_3 = self.test_value(expr, BinOp::Lt, Operand::Copy(b0_local), c_f0)?;
            self.test_switch(is_3, 0, b4, span)?;
            self.assign(
                idx,
                Value::Binary { op: BinOp::Add, lhs: Operand::Copy(idx), rhs: three_usize },
                span,
            )?;
            self.emit(StmtKind::Goto(step_done), span)?;

            self.begin(b4)?;
            self.assign(
                idx,
                Value::Binary { op: BinOp::Add, lhs: Operand::Copy(idx), rhs: four_usize },
                span,
            )?;
            self.emit(StmtKind::Goto(step_done), span)?;

            self.begin(step_done)?;
            let c_const = self.constant(u32_ty, ConstKind::Scalar { bits: u128::from(uniform_cls) })?;
            self.assign(cls, Value::Use(c_const), span)?;
            self.emit(StmtKind::Goto(transition_block), span)?;
        } else {
            // General Unicode non-ASCII scalar decoding -> dense scalar -> minterm range scan.
            let cp = self.local(u32_ty, NonParamLocalKind::Temp(expr.0), true)?;
            let tmp_idx = self.local(usize_ty, NonParamLocalKind::Temp(expr.0), true)?;
            let b0_u32 = self.local(u32_ty, NonParamLocalKind::Temp(expr.0), false)?;
            self.assign(
                b0_u32,
                Value::Cast { kind: CastKind::IntToInt, operand: Operand::Copy(b0_local), ty: u32_ty },
                span,
            )?;
            let c_1f = self.constant(u32_ty, ConstKind::Scalar { bits: 0x1F })?;
            let c_0f = self.constant(u32_ty, ConstKind::Scalar { bits: 0x0F })?;
            let c_07 = self.constant(u32_ty, ConstKind::Scalar { bits: 0x07 })?;
            let c_3f = self.constant(u32_ty, ConstKind::Scalar { bits: 0x3F })?;
            let c_6 = self.constant(u32_ty, ConstKind::Scalar { bits: 6 })?;
            let c_12 = self.constant(u32_ty, ConstKind::Scalar { bits: 12 })?;
            let c_18 = self.constant(u32_ty, ConstKind::Scalar { bits: 18 })?;

            let b3_or_4 = self.block(BlockKind::Normal)?;
            let b4 = self.block(BlockKind::Normal)?;
            let classify_cp = self.block(BlockKind::Normal)?;

            // 2-byte UTF-8: ((b0 & 0x1F) << 6) | (b1 & 0x3F)
            let is_2 = self.test_value(expr, BinOp::Lt, Operand::Copy(b0_local), c_e0)?;
            self.test_switch(is_2, 0, b3_or_4, span)?;
            let m0 = self.local(u32_ty, NonParamLocalKind::Temp(expr.0), false)?;
            self.assign(m0, Value::Binary { op: BinOp::BitAnd, lhs: Operand::Copy(b0_u32), rhs: c_1f }, span)?;
            let s0 = self.local(u32_ty, NonParamLocalKind::Temp(expr.0), false)?;
            self.assign(s0, Value::Binary { op: BinOp::Shl, lhs: Operand::Copy(m0), rhs: c_6 }, span)?;
            let c1 = self.load_utf8_cont(str_place, idx, tmp_idx, one_usize, byte_ty, u32_ty, c_3f, expr, span)?;
            self.assign(cp, Value::Binary { op: BinOp::BitOr, lhs: Operand::Copy(s0), rhs: Operand::Copy(c1) }, span)?;
            self.assign(idx, Value::Binary { op: BinOp::Add, lhs: Operand::Copy(idx), rhs: two_usize }, span)?;
            self.emit(StmtKind::Goto(classify_cp), span)?;

            // 3-byte UTF-8: ((b0 & 0x0F) << 12) | ((b1 & 0x3F) << 6) | (b2 & 0x3F)
            self.begin(b3_or_4)?;
            let is_3 = self.test_value(expr, BinOp::Lt, Operand::Copy(b0_local), c_f0)?;
            self.test_switch(is_3, 0, b4, span)?;
            let m0 = self.local(u32_ty, NonParamLocalKind::Temp(expr.0), false)?;
            self.assign(m0, Value::Binary { op: BinOp::BitAnd, lhs: Operand::Copy(b0_u32), rhs: c_0f }, span)?;
            let s0 = self.local(u32_ty, NonParamLocalKind::Temp(expr.0), false)?;
            self.assign(s0, Value::Binary { op: BinOp::Shl, lhs: Operand::Copy(m0), rhs: c_12 }, span)?;
            let c1 = self.load_utf8_cont(str_place, idx, tmp_idx, one_usize, byte_ty, u32_ty, c_3f, expr, span)?;
            let s1 = self.local(u32_ty, NonParamLocalKind::Temp(expr.0), false)?;
            self.assign(s1, Value::Binary { op: BinOp::Shl, lhs: Operand::Copy(c1), rhs: c_6 }, span)?;
            let p01 = self.local(u32_ty, NonParamLocalKind::Temp(expr.0), false)?;
            self.assign(p01, Value::Binary { op: BinOp::BitOr, lhs: Operand::Copy(s0), rhs: Operand::Copy(s1) }, span)?;
            let c2 = self.load_utf8_cont(str_place, idx, tmp_idx, two_usize, byte_ty, u32_ty, c_3f, expr, span)?;
            self.assign(cp, Value::Binary { op: BinOp::BitOr, lhs: Operand::Copy(p01), rhs: Operand::Copy(c2) }, span)?;
            self.assign(idx, Value::Binary { op: BinOp::Add, lhs: Operand::Copy(idx), rhs: three_usize }, span)?;
            self.emit(StmtKind::Goto(classify_cp), span)?;

            // 4-byte UTF-8: ((b0 & 0x07) << 18) | ((b1 & 0x3F) << 12) | ((b2 & 0x3F) << 6) | (b3 & 0x3F)
            self.begin(b4)?;
            let m0 = self.local(u32_ty, NonParamLocalKind::Temp(expr.0), false)?;
            self.assign(m0, Value::Binary { op: BinOp::BitAnd, lhs: Operand::Copy(b0_u32), rhs: c_07 }, span)?;
            let s0 = self.local(u32_ty, NonParamLocalKind::Temp(expr.0), false)?;
            self.assign(s0, Value::Binary { op: BinOp::Shl, lhs: Operand::Copy(m0), rhs: c_18 }, span)?;
            let c1 = self.load_utf8_cont(str_place, idx, tmp_idx, one_usize, byte_ty, u32_ty, c_3f, expr, span)?;
            let s1 = self.local(u32_ty, NonParamLocalKind::Temp(expr.0), false)?;
            self.assign(s1, Value::Binary { op: BinOp::Shl, lhs: Operand::Copy(c1), rhs: c_12 }, span)?;
            let p01 = self.local(u32_ty, NonParamLocalKind::Temp(expr.0), false)?;
            self.assign(p01, Value::Binary { op: BinOp::BitOr, lhs: Operand::Copy(s0), rhs: Operand::Copy(s1) }, span)?;
            let c2 = self.load_utf8_cont(str_place, idx, tmp_idx, two_usize, byte_ty, u32_ty, c_3f, expr, span)?;
            let s2 = self.local(u32_ty, NonParamLocalKind::Temp(expr.0), false)?;
            self.assign(s2, Value::Binary { op: BinOp::Shl, lhs: Operand::Copy(c2), rhs: c_6 }, span)?;
            let p012 = self.local(u32_ty, NonParamLocalKind::Temp(expr.0), false)?;
            self.assign(p012, Value::Binary { op: BinOp::BitOr, lhs: Operand::Copy(p01), rhs: Operand::Copy(s2) }, span)?;
            let c3 = self.load_utf8_cont(str_place, idx, tmp_idx, three_usize, byte_ty, u32_ty, c_3f, expr, span)?;
            self.assign(cp, Value::Binary { op: BinOp::BitOr, lhs: Operand::Copy(p012), rhs: Operand::Copy(c3) }, span)?;
            self.assign(idx, Value::Binary { op: BinOp::Add, lhs: Operand::Copy(idx), rhs: four_usize }, span)?;
            self.emit(StmtKind::Goto(classify_cp), span)?;

            // Convert `cp` to dense scalar space (`>= 0xE000` subtracts `0x800`), then match minterm.
            self.begin(classify_cp)?;
            let c_surr = self.constant(u32_ty, ConstKind::Scalar { bits: 0xD800 })?;
            let c_surr_len = self.constant(u32_ty, ConstKind::Scalar { bits: 0x800 })?;
            let after_adj = self.block(BlockKind::Normal)?;
            let above_surr = self.test_value(expr, BinOp::Ge, Operand::Copy(cp), c_surr)?;
            self.test_switch(above_surr, 0, after_adj, span)?;
            self.assign(cp, Value::Binary { op: BinOp::Sub, lhs: Operand::Copy(cp), rhs: c_surr_len }, span)?;
            self.emit(StmtKind::Goto(after_adj), span)?;
            self.begin(after_adj)?;

            let mut last_non_ascii_cls = 0usize;
            for c_idx in 0..num_classes {
                let Some((lo, hi)) = minterms.dense_range(c_idx) else { continue };
                if hi < 128 {
                    continue;
                }
                last_non_ascii_cls = c_idx;
                let next_check = self.block(BlockKind::Normal)?;
                let c_lo = self.constant(u32_ty, ConstKind::Scalar { bits: u128::from(lo) })?;
                let c_hi = self.constant(u32_ty, ConstKind::Scalar { bits: u128::from(hi) })?;
                let ge_lo = self.test_value(expr, BinOp::Ge, Operand::Copy(cp), c_lo)?;
                self.test_switch(ge_lo, 0, next_check, span)?;
                let le_hi = self.test_value(expr, BinOp::Le, Operand::Copy(cp), c_hi)?;
                self.test_switch(le_hi, 0, next_check, span)?;
                let c_const = self.constant(u32_ty, ConstKind::Scalar { bits: Cast::<usize, u128>::widen(c_idx) })?;
                self.assign(cls, Value::Use(c_const), span)?;
                self.emit(StmtKind::Goto(transition_block), span)?;
                self.begin(next_check)?;
            }
            let c_const = self.constant(u32_ty, ConstKind::Scalar { bits: Cast::<usize, u128>::widen(last_non_ascii_cls) })?;
            self.assign(cls, Value::Use(c_const), span)?;
            self.emit(StmtKind::Goto(transition_block), span)?;
        }

        // 4. Shared `set_state` landing pads (dead sink states short-circuit directly to `fallback`).
        let mut set_state_blocks = super::scratch(CapVec::<Block>::with_capacity(num_states), alloc);
        let mut state_dispatch_blocks = super::scratch(CapVec::<Block>::with_capacity(num_states), alloc);
        for s in 0..num_states {
            if dfa.is_dead_sink(s) {
                set_state_blocks.push(fallback);
                state_dispatch_blocks.push(fallback);
            } else {
                set_state_blocks.push(self.block(BlockKind::Normal)?);
                state_dispatch_blocks.push(self.block(BlockKind::Normal)?);
            }
        }
        for (s, &block) in set_state_blocks.iter().enumerate() {
            if dfa.is_dead_sink(s) {
                continue;
            }
            self.begin(block)?;
            let s_const = self.constant(u32_ty, ConstKind::Scalar { bits: Cast::<usize, u128>::widen(s) })?;
            self.assign(state, Value::Use(s_const), span)?;
            self.emit(StmtKind::Goto(loop_head), span)?;
        }

        // 5. Transition dispatch on `(state, cls)`.
        self.begin(transition_block)?;
        let st_cases_start = ix(self.air.0.cases.len())?;
        for (s, &target) in state_dispatch_blocks.iter().enumerate() {
            self.air.0.cases.push(SwitchCase { value: Cast::<usize, u128>::widen(s), target });
        }
        let st_cases = Range { start: st_cases_start, end: ix(self.air.0.cases.len())? };
        self.emit(
            StmtKind::SwitchInt { on: Operand::Copy(state), cases: st_cases, otherwise: fallback },
            span,
        )?;

        for (s, &block) in state_dispatch_blocks.iter().enumerate() {
            if dfa.is_dead_sink(s) {
                continue;
            }
            self.begin(block)?;
            let transition = |class| dfa.transition(s, class).map_or(Ok(fallback), |t| {
                let index = usize::try_from(t).map_err(|_| malformed("a regex transition index"))?;
                set_state_blocks.get(index).copied()
                    .ok_or(malformed("a regex DFA transition target"))
            });
            let default_next = transition(0)?;
            let c_start = ix(self.air.0.cases.len())?;
            for c in 1..num_classes {
                let next_blk = transition(c)?;
                if next_blk != default_next {
                    self.air.0.cases.push(SwitchCase { value: Cast::<usize, u128>::widen(c), target: next_blk });
                }
            }
            let c_cases = Range { start: c_start, end: ix(self.air.0.cases.len())? };
            self.emit(
                StmtKind::SwitchInt {
                    on: Operand::Copy(cls),
                    cases: c_cases,
                    otherwise: default_next,
                },
                span,
            )?;
        }

        // 6. End-of-input accepting state dispatch -> winning arm block or `fallback`.
        self.begin(accept_dispatch)?;
        let acc_start = ix(self.air.0.cases.len())?;
        for s in 0..num_states {
            let arm = dfa.accept_arm(s);
            if arm != NO_ARM {
                let &target = arm_blocks.get(usize::from(arm)).ok_or(malformed("a regex DFA arm"))?;
                self.air.0.cases.push(SwitchCase { value: u128::from(ix(s)?), target });
            }
        }
        let acc_cases = Range { start: acc_start, end: ix(self.air.0.cases.len())? };
        self.emit(
            StmtKind::SwitchInt { on: Operand::Copy(state), cases: acc_cases, otherwise: fallback },
            span,
        )
    }

    /// Loads one UTF-8 continuation byte at `str_place[idx + off]` masked to its 6 payload bits.
    fn load_utf8_cont(
        &mut self,
        str_place: PlaceId,
        idx: PlaceId,
        tmp_idx: PlaceId,
        off: Operand,
        byte_ty: AirTy,
        u32_ty: AirTy,
        mask_3f: Operand,
        expr: ExprId,
        span: Span,
    ) -> Result<PlaceId, BuildError> using alloc: Alloc<'a> {
        self.assign(
            tmp_idx,
            Value::Binary { op: BinOp::Add, lhs: Operand::Copy(idx), rhs: off },
            span,
        )?;
        let proj = Proj::Index(self.place_row(tmp_idx)?.local);
        let byte_p = self.project(str_place, proj, byte_ty)?;
        let wide = self.local(u32_ty, NonParamLocalKind::Temp(expr.0), false)?;
        self.assign(
            wide,
            Value::Cast { kind: CastKind::IntToInt, operand: Operand::Copy(byte_p), ty: u32_ty },
            span,
        )?;
        let masked = self.local(u32_ty, NonParamLocalKind::Temp(expr.0), false)?;
        self.assign(
            masked,
            Value::Binary { op: BinOp::BitAnd, lhs: Operand::Copy(wide), rhs: mask_3f },
            span,
        )?;
        Ok(masked)
    }
}

#[cfg(test)]
mod record_multi_spread_tests {
    use super::{
        AggregateKind, BinOp, BuildError, Callee, CapVec, Expr, PNode,
        StmtKind, StructBase, StructField, UintTy, Value, shift_upper_bound, signed_shift_count,
        wrapping_shift_reduction,
    };
    use blaze_own::{DropWith, LinearGuard};
    use blaze_typeck::fixture::{Bb, Fx};
    use blaze_typeck::{InferCtx, IntSuffix, IntTy, Needs, Outcome, PortableTys};
    use crate::test_fixtures::Fixture;
    use crate::Subst;

    #[test]
    fn shift_bounds_fit_the_count_type_and_wrapping_preserves_valid_counts() {
        assert_eq!(shift_upper_bound(128, 8, true), None);
        assert_eq!(shift_upper_bound(128, 8, false), Some(128));
        assert_eq!(shift_upper_bound(8, 3, false), None);
        assert_eq!(shift_upper_bound(7, 3, false), Some(7));
        assert_eq!(shift_upper_bound(128, 128, true), Some(128));
        assert_eq!(wrapping_shift_reduction(3), (BinOp::Rem, 3));
        assert_eq!(wrapping_shift_reduction(24), (BinOp::Rem, 24));
        assert_eq!(wrapping_shift_reduction(128), (BinOp::BitAnd, 127));
    }

    #[test]
    fn negative_wrapping_shift_counts_are_euclidean_for_u7() -> Result<(), BuildError> {
        fn evaluate<T>(op: BinOp, lhs: T, rhs: T) -> Result<T, BuildError>
        where
            T: core::ops::Rem<Output = T> + core::ops::Shr<T, Output = T>
                + core::ops::BitAnd<Output = T> + core::ops::Add<Output = T>,
        {
            if op == BinOp::Rem {
                Ok(lhs % rhs)
            } else if op == BinOp::Shr {
                Ok(lhs >> rhs)
            } else if op == BinOp::BitAnd {
                Ok(lhs & rhs)
            } else {
                assert_eq!(op, BinOp::Add);
                Ok(lhs + rhs)
            }
        }
        for count in [-1i64, -7, -8, i64::MIN, 0, 6, 8] {
            assert_eq!(signed_shift_count(count, 7, 63, evaluate)?, count.rem_euclid(7));
        }
        for count in [-1i128, -7, -8, i128::MIN, 0, 6, 8] {
            assert_eq!(signed_shift_count(count, 7, 127, evaluate)?, count.rem_euclid(7));
        }
        Ok(())
    }

    #[test]
    fn field_index_preserves_declaration_order_across_growth() -> Result<(), BuildError> {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let mut fields = crate::guarded::scratch(CapVec::new(), alloc);
        with alloc = alloc {
            for i in (0..65).rev() {
                fields.push(StructField::new(blaze_typeck::Name::of_index(i)));
            }
        }
        let names = StructField::index(&fields, alloc)?;
        for (i, field) in fields.iter().enumerate() {
            assert_eq!(names.find_by(&fields, field.name.0, |f| f.name == field.name), Some(i));
        }
        let missing = blaze_typeck::Name::of_index(65);
        assert_eq!(names.find_by(&fields, missing.0, |f| f.name == missing), None);
        Ok(())
    }

    fn record_facts(world: &Fx) -> Fixture<&Fx> {
        Fixture::<&Fx> {
            adt: |f, key| f.data.adt_of(key),
            int_lit: |_, _, _| Some(3),
            ..Fixture::new(world)
        }
    }

    #[test]
    fn multi_spread_lowers_to_verified_air_evaluating_each_base_once_left_to_right() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let mut world = Fx::new();
        let i32_t = world.ty(PNode::Int(IntTy::I32));
        let u8_t = world.u8();
        let u16_t = world.ty(PNode::Uint(UintTy::U16));
        let bool_t = world.ty(PNode::Bool);

        let a_ty = world.record(&[("x", i32_t), ("y", u8_t)]);
        let b_ty = world.record(&[("y", bool_t), ("z", u16_t)]);
        let merged_ty = world.record(&[("c", i32_t), ("x", i32_t), ("y", bool_t), ("z", u16_t)]);

        let mk_a = world.func("mk_a", 0, &[], a_ty, Default::default());
        let mk_b = world.func("mk_b", 0, &[], b_ty, Default::default());
        let owner = world.func("merge_calls", 0, &[], merged_ty, Default::default());
        // Case 2: `..mk_a(), ..mk_full()` where `mk_full` overrides ALL fields of `mk_a`.
        let full_ty = world.record(&[("x", i32_t), ("y", bool_t)]);
        let mk_full = world.func("mk_full", 0, &[], full_ty, Default::default());
        let owner_overridden = world.func("merge_overridden", 0, &[], full_ty, Default::default());
        world.finish();

        // Case 1: `.{ ..mk_a(), ..mk_b(), c: 3 }`
        {
            let mut b = Bb::new();
            let p_a = b.path(&["mk_a"]);
            let call_a = b.call(p_a, &[]);
            let p_b = b.path(&["mk_b"]);
            let call_b = b.call(p_b, &[]);
            let spreads_tuple = b.tuple(&[call_a, call_b]);
            let c_val = b.int(Some(IntSuffix::Int(IntTy::I32)));
            let rec = b.record_lit(&[("c", c_val)], false);
            let root = b.block(&[], Some(rec));

            let mut view = b.view(owner, root);
            let mut exprs = view.exprs.to_vec();
            let Expr::Record { fields, .. } = exprs[rec.ix()] else {
                panic!("expected Expr::Record");
            };
            exprs[rec.ix()] = Expr::Record { fields, base: StructBase::Expr(spreads_tuple) };
            view.exprs = &exprs;
            let schemas = [(rec, blaze_typeck::zir::MULTI_SPREAD_RECORD_SCHEMA)];
            view.record_expr_schemas = &schemas;

            let mut infer = InferCtx::new_in(alloc);
            let checked = match blaze_typeck::check(&view, &world, &mut infer, &Needs::new_in(alloc), alloc) {
                Ok(Outcome::Done(checked)) => checked,
                Ok(Outcome::Need(_)) => panic!("check needs facts"),
                Err(err) => panic!("type check: {err:?}"),
            };
            assert!(checked.diags.is_empty(), "{:?}", checked.diags);

            let facts = record_facts(&world);
            let Some(sig) = world.sig_of(owner) else { panic!("missing record fixture signature") };
            let mut ground = PortableTys::new_in(alloc);
            let mut subst = Subst { args: &[], ground: &mut ground, scratch: alloc };
            let air = match crate::lower_checked_to_air(&view, &checked, &sig, &mut subst, &facts, alloc) {
                Ok(air) => air,
                Err(err) => panic!("lower record fixture: {err:?}"),
            };
            let air = LinearGuard::new(air, |air| air.drop_with(alloc));
            let verified_body = match air.body.verify() {
                Ok(body) => body,
                Err(err) => panic!("verify record fixture: {err:?}"),
            };
            let verified = verified_body.view();

            let call_order = verified.statements.iter().filter_map(|stmt| {
                if let StmtKind::CallPoly { callee, .. } = stmt.kind {
                    if let Callee::FnItem { item, .. } = verified.callees[callee.index()] {
                        return Some(air.refs[item.index()]);
                    }
                }
                None
            });
            assert!(
                call_order.eq([mk_a, mk_b]),
                "each spread base must be evaluated exactly once in left-to-right order"
            );
            let has_4_field_agg = verified.statements.iter().any(|stmt| {
                matches!(
                    stmt.kind,
                    StmtKind::Assign { value: Value::Aggregate { kind: AggregateKind::Tuple, operands, .. }, .. }
                        if operands.len() == 4
                )
            });
            assert!(has_4_field_agg, "merged record literal must emit a 4-field Tuple aggregate");
        }

        // Even a fully overridden spread must run before the side effect
        // in the second callee expression: `.{ ..mk_a(), ..{ mk_b(); mk_full }() }`.
        {
            let mut b = Bb::new();
            let p_a = b.path(&["mk_a"]);
            let call_a = b.call(p_a, &[]);
            let p_b = b.path(&["mk_b"]);
            let call_b = b.call(p_b, &[]);
            let effect = b.semi(call_b);
            let p_full = b.path(&["mk_full"]);
            let callee = b.block(&[effect], Some(p_full));
            let call_full = b.call(callee, &[]);
            let spreads_tuple = b.tuple(&[call_a, call_full]);
            let rec = b.record_lit(&[], false);
            let root = b.block(&[], Some(rec));

            let mut view = b.view(owner_overridden, root);
            let mut exprs = view.exprs.to_vec();
            let Expr::Record { fields, .. } = exprs[rec.ix()] else {
                panic!("expected Expr::Record");
            };
            exprs[rec.ix()] = Expr::Record { fields, base: StructBase::Expr(spreads_tuple) };
            view.exprs = &exprs;
            let schemas = [(rec, blaze_typeck::zir::MULTI_SPREAD_RECORD_SCHEMA)];
            view.record_expr_schemas = &schemas;

            let mut infer = InferCtx::new_in(alloc);
            let checked = match blaze_typeck::check(&view, &world, &mut infer, &Needs::new_in(alloc), alloc) {
                Ok(Outcome::Done(checked)) => checked,
                Ok(Outcome::Need(_)) => panic!("check needs facts"),
                Err(err) => panic!("type check: {err:?}"),
            };
            assert!(checked.diags.is_empty(), "{:?}", checked.diags);

            let facts = record_facts(&world);
            let Some(sig) = world.sig_of(owner_overridden) else { panic!("missing record fixture signature") };
            let mut ground = PortableTys::new_in(alloc);
            let mut subst = Subst { args: &[], ground: &mut ground, scratch: alloc };
            let air = match crate::lower_checked_to_air(&view, &checked, &sig, &mut subst, &facts, alloc) {
                Ok(air) => air,
                Err(err) => panic!("lower record fixture: {err:?}"),
            };
            let air = LinearGuard::new(air, |air| air.drop_with(alloc));
            let verified_body = match air.body.verify() {
                Ok(body) => body,
                Err(err) => panic!("verify record fixture: {err:?}"),
            };
            let verified = verified_body.view();

            let call_order = verified.statements.iter().filter_map(|stmt| {
                if let StmtKind::CallPoly { callee, .. } = stmt.kind {
                    if let Callee::FnItem { item, .. } = verified.callees[callee.index()] {
                        return Some(air.refs[item.index()]);
                    }
                }
                None
            });
            assert!(
                call_order.eq([mk_a, mk_b, mk_full]),
                "evaluate overridden spreads and direct callee effects exactly once in order"
            );
        }
    }
}
