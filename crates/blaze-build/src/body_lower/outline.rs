//! Calls from a generic entry body to its shared monomorphic regions.

use blaze_typeck::typed_body::{Range, StmtKind};
use blaze_typeck::{ExprId, PNode, PTy, PTys};

use super::{
    Alloc, Allocator, BuildError, FnSig, Instance, Lower, Operand, PlaceId, malformed,
};
use crate::mono_outline::{MonoRegionKind, OutlineOpts, outline_available, plan_mono_outlines};
use crate::{MonoOutlineTarget, UsingCapList, UsingCapQuery, mono_outline_instance};

/// Mono-outlining only applies to concrete monomorphizations, never to symbolic
/// AIR lowering (such as effect checking in `front2/project.rs`), where outlining
/// would both hide cold-branch effects and leak synthetic `MONO_OUTLINE_ITEM` keys
/// into front-end read tables.
fn subst_has_symbolic_param(tys: PTys<'_>, args: &[PTy]) -> bool {
    args.iter().any(|&ty| matches!(tys.get(ty), Some(PNode::Param(_) | PNode::ConstParam(_))))
}

impl<'a, A: Allocator + Copy> Lower<'a, '_, '_, '_, '_, '_, '_, A> {
    pub(super) fn plan_outlines(
        &mut self,
        exec: &blaze_typeck::CheckedExecBody<'_>,
        sig: &FnSig<'_>,
    ) -> Result<(), BuildError> {
        if self.subst.args.is_empty()
            || subst_has_symbolic_param(self.subst.ground.view(), self.subst.args)
            || !outline_available(self.body, self.checked, sig)
        {
            return Ok(());
        }
        let args = self
            .subst
            .ground
            .intern_list(self.subst.args)
            .map_err(|_| malformed("outline owner arguments past the type table"))?;
        let owner = Instance { item: self.body.owner, args };
        let UsingCapQuery::Known(caps) = self.adts.using_caps(owner, self.subst.ground)? else {
            return Ok(());
        };
        if !matches!(caps, UsingCapList::EMPTY | UsingCapList::CALLER_LOCATION) {
            return Ok(());
        }
        if caps.tracks_caller() {
            self.using_caps = self.using_caps.with_caller_location()?;
        }
        let count = u32::try_from(self.subst.args.len())
            .map_err(|_| malformed("outline owner generic arguments past u32"))?;
        self.outline_plan = plan_mono_outlines(
            exec,
            sig,
            &OutlineOpts::for_generic(count),
            self.backing,
        );
        Ok(())
    }

    pub(super) fn outlined_suffix(&self, block: ExprId) -> Option<(usize, u32)> {
        let index = self.outline_plan.block_suffix(block)?;
        let region = self.outline_plan.regions.get(index)?;
        match region.kind {
            MonoRegionKind::BlockSuffix { split_stmt, .. } => Some((split_stmt, region.index)),
            MonoRegionKind::ColdExpr { .. } => None,
        }
    }

    pub(super) fn outlined_cold_expr(&self, expr: ExprId) -> Option<u32> {
        let index = self.outline_plan.cold_expr(expr)?;
        Some(self.outline_plan.regions.get(index)?.index)
    }

    pub(super) fn emit_outline(
        &mut self,
        region_index: u32,
        dest: Option<PlaceId>,
        expr: ExprId,
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        let region = self
            .outline_plan
            .regions
            .get(region_index as usize)
            .ok_or_else(|| malformed("an outlined call outside its plan"))?;
        let target = MonoOutlineTarget {
            owner: self.body.owner,
            region_index,
            region_key: region.key,
            caps: self.using_caps,
        };
        let mark = self.expr_scratch.operands.len();
        for live in &region.live_ins {
            let place = self.binding(live.pat)?;
            self.expr_scratch.operands.push(if live.is_copy { Operand::Copy(place) } else { Operand::Move(place) });
        }
        let instance = mono_outline_instance(target, self.subst.ground)?;
        let callee = self.direct_callee(instance.item, instance.args, false)?;
        let args = self.commit_operands(mark)?;
        if dest.is_some() {
            return self.emit_call_ranges(callee, args, Range { start: args.end, end: args.end }, dest, expr);
        }
        let span = self.span(expr);
        let unwind = self.unwind(self.live.len(), span)?;
        self.emit(
            StmtKind::CallPoly {
                callee,
                witness_args: Range::EMPTY,
                using_args: Range::EMPTY,
                args,
                dest: None,
                next: None,
                unwind,
            },
            span,
        )
    }
}
