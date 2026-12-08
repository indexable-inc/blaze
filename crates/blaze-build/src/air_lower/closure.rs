use core::alloc::Allocator;

use blaze_air::tys::{AirTy, BlockKind, CalleeId, LocalKind, Operand, PlaceId, Proj};
use blaze_own::{Alloc, Vec};
use blaze_typeck::env_fields::{Cover, Step, cover, use_path};
use blaze_typeck::{CaptureKind, Expr, ExprId, Mutbl, PNode};

use super::{Lower, ix, malformed};
use crate::{BuildError, FnTrait, instance::closure_method_instance};

#[derive(Clone, Copy)]
pub(super) struct CapturePlace {
    field: PlaceId,
    referent: PlaceId,
}

impl<'a, A: Allocator + Copy> Lower<'a, '_, '_, '_, '_, '_, '_, A> {
    pub(super) fn closure(&mut self, expr: ExprId, which: FnTrait) -> Result<(), BuildError>
using alloc: Alloc<'a> {
        let Expr::Closure { body, params, is_async, .. } = self.expr(expr)? else {
            return Err(malformed("an AIR closure entry with a non-closure expression"));
        };
        if is_async {
            return Err(self.unsupported(expr, "an async closure frame in AIR"));
        }
        self.is_closure = true;
        let entry = self.block(BlockKind::Normal)?;
        self.begin(entry)?;
        let output = self.adjusted_type(body)?;
        let ret = self.local(output, LocalKind::Return, true)?;
        self.ret = Some(ret);

        let closure = self.check_type(self.raw_ty(expr)?)?;
        let closure_pty = self.ground_types[closure.index()];
        let mut stored = Vec::new_in(self.backing);
        let mut referents = Vec::new_in(self.backing);
        for field in self.checked.env_fields_by::<crate::layout::BuildEnv>(expr) {
            let ty =
                field.place_ty(self.checked).ok_or(malformed("a closure's captured place type"))?;
            let referent = self.check_type(ty)?;
            let wrapped = self.capture_type(field, referent)?;
            stored.push(self.ground_types[wrapped.index()]);
            referents.push((field, wrapped, referent));
        }
        let fields = self
            .subst
            .ground
            .intern_list(&stored)
            .map_err(|_| malformed("a closure environment type list"))?;
        let storage = self.new_type(PNode::Tuple(fields))?;
        let receiver = match which {
            FnTrait::Fn => self.new_type(PNode::Ref(Mutbl::Not, closure_pty))?,
            FnTrait::FnMut => self.new_type(PNode::Ref(Mutbl::Mut, closure_pty))?,
            FnTrait::FnOnce => closure,
        };
        let receiver = self.local(receiver, LocalKind::Param(0), false)?;
        let pats = self
            .body
            .pat_lists
            .get(params.range())
            .ok_or(malformed("a closure's argument patterns"))?;
        for (i, &pat) in pats.iter().enumerate() {
            let ty = self
                .checked
                .pat_ty
                .get(pat.ix())
                .copied()
                .ok_or(malformed("a closure argument's checked type"))?;
            let ty = self.check_type(ty)?;
            self.local(ty, LocalKind::Param(ix(i + 1)?), false)?;
        }
        if which == FnTrait::FnOnce {
            self.schedule(receiver, false, self.span(expr))?;
        }
        let closure_place = if which == FnTrait::FnOnce {
            receiver
        } else {
            self.project(receiver, Proj::Deref, closure)?
        };
        let storage = self.project(closure_place, Proj::Field(0), storage)?;
        for (i, &(capture, stored, referent)) in referents.iter().enumerate() {
            let field = self.project(storage, Proj::Field(ix(i)?), stored)?;
            let referent = if capture.how == CaptureKind::ByValue {
                field
            } else {
                self.project(field, Proj::Deref, referent)?
            };
            if capture.is_whole() {
                self.bind(capture.base, referent)?;
            }
            self.capture_fields.push(capture);
            self.captures.push(CapturePlace { field, referent });
        }
        for (i, &pat) in pats.iter().enumerate() {
            let src = self.roots[i + 2];
            self.schedule(src, false, self.pat_span(pat))?;
            self.bind_pattern(pat, src)?;
        }
        self.lower_into(body, ret)?;
        if self.current.is_some() {
            self.return_now(self.span(body))?;
        }
        Ok(())
    }

    pub(super) fn capture_type(
        &mut self,
        capture: blaze_typeck::EnvField,
        referent: AirTy,
    ) -> Result<AirTy, BuildError> using alloc: Alloc<'a> {
        if let Some(ty) = capture.stored {
            return self.check_type(ty);
        }
        let ground = self.ground_types[referent.index()];
        match capture.how {
            CaptureKind::ByValue => Ok(referent),
            CaptureKind::ByRef => self.new_type(PNode::Ref(Mutbl::Not, ground)),
            CaptureKind::ByMutRef => self.new_type(PNode::Ref(Mutbl::Mut, ground)),
        }
    }

    pub(super) fn captured_place(
        &self,
        expr: ExprId,
        adjusted: u32,
    ) -> Result<Option<PlaceId>, BuildError> {
        self.capture_projection(expr, adjusted, None)
    }

    pub(super) fn captured_field(
        &self,
        base: ExprId,
        variant: u32,
        field: u32,
    ) -> Result<Option<PlaceId>, BuildError> {
        self.capture_projection(base, u32::MAX, Some(Step::Field { variant, field }))
    }

    fn capture_projection(
        &self,
        expr: ExprId,
        adjusted: u32,
        field: Option<Step>,
    ) -> Result<Option<PlaceId>, BuildError> {
        if self.capture_fields.is_empty() {
            return Ok(None);
        }
        let Some(path) = use_path(self.body, self.checked, expr, adjusted).map_err(|_| {
            self.unsupported(expr, "an AIR upvar place with an invalid projection path")
        })?
        else {
            return Ok(None);
        };
        let path = match field {
            Some(step) => path.with_step(step).map_err(|_| {
                self.unsupported(expr, "an AIR upvar place with an invalid projection path")
            })?,
            None => path,
        };
        Ok(match cover(self.checked, &self.capture_fields, &path) {
            Cover::Exact(index) => Some(self.captures[index].referent),
            Cover::RefOf(index) => Some(self.captures[index].field),
            Cover::Under { .. } | Cover::Above | Cover::NotCaptured => None,
        })
    }

    pub(super) fn closure_callee(
        &mut self,
        expr: ExprId,
        ty: AirTy,
    ) -> Result<(CalleeId, Operand), BuildError>
using alloc: Alloc<'a> {
        let PNode::Closure { owner, ordinal, .. } = self.node(ty)? else {
            return Err(malformed("an AIR closure call with a non-closure callee"));
        };
        let facts = self
            .adts
            .facts()
            .closure(owner, ordinal)
            .ok_or(BuildError::ClosureOwnerUnchecked { owner, ordinal })?;
        let closure = self.ground_types[ty.index()];
        let instance = closure_method_instance(
            closure, facts.kind, self.subst.ground, self.adts, self.subst.scratch,
        )
        .map_err(|error| match error {
            BuildError::NoLangFn { name, .. } => BuildError::NoLangFn { expr: Some(expr), name },
            error => error,
        })?;
        let callee = self.direct_callee(instance.item, instance.args, true)?;
        let place = self.place_base(expr)?;
        let receiver = match facts.kind {
            FnTrait::FnOnce => self.consume(place)?,
            kind => {
                let mutbl = if kind == FnTrait::Fn { Mutbl::Not } else { Mutbl::Mut };
                let ty = self.new_type(PNode::Ref(mutbl, closure))?;
                let dest = self.temp(ty, expr)?;
                self.borrow(dest, place, Self::borrow_kind(mutbl), self.span(expr))?;
                self.consume(dest)?
            }
        };
        Ok((callee, receiver))
    }
}
