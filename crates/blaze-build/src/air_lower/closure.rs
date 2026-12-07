use core::alloc::Allocator;

use blaze_air::tys::{AirTy, BlockKind, CalleeId, LocalKind, Operand, PlaceId, Proj};
use blaze_own::{Alloc, Vec};
use blaze_typeck::env_fields::{Cover, cover, use_path};
use blaze_typeck::{CaptureKind, Expr, ExprId, Mutbl, PNode};

use super::{Lower, ix, malformed};
use crate::{BuildError, FnTrait, ground};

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
        for field in self.checked.env_fields(expr) {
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
        if self.capture_fields.is_empty() {
            return Ok(None);
        }
        let Some(path) = use_path(self.body, self.checked, expr, adjusted).map_err(|_| {
            self.unsupported(expr, "an AIR upvar place with an invalid projection path")
        })?
        else {
            return Ok(None);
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
        let PNode::Closure { owner, ordinal, args } = self.node(ty)? else {
            return Err(malformed("an AIR closure call with a non-closure callee"));
        };
        let facts = self
            .adts
            .facts()
            .closure(owner, ordinal)
            .ok_or(BuildError::ClosureOwnerUnchecked { owner, ordinal })?;
        let method_name = match facts.kind {
            FnTrait::Fn => "call",
            FnTrait::FnMut => "call_mut",
            FnTrait::FnOnce => "call_once",
        };
        let method = self
            .adts
            .fn_trait_method(facts.kind)
            .ok_or(BuildError::NoLangFn { expr: Some(expr), name: method_name })?;
        let PNode::FnPtr(sig, _) =
            facts.types.node(facts.sig).map_err(|_| malformed("a closure's checked signature"))?
        else {
            return Err(malformed("a closure signature that is not a function type"));
        };
        let signature =
            facts.types.list(sig).map_err(|_| malformed("a closure's signature types"))?;
        let (_, inputs) =
            signature.split_last().ok_or(malformed("a closure signature without an output"))?;
        let mut substitutions = Vec::new_in(self.backing);
        substitutions.extend_from_slice(
            self.subst
                .ground
                .view()
                .list(args)
                .map_err(|_| malformed("closure generic arguments"))?,
        );
        let mut arguments = Vec::new_in(self.backing);
        for &input in inputs {
            arguments.push(ground(
                facts.types,
                input,
                &substitutions,
                self.subst.ground,
                self.subst.scratch,
                self.adts.facts(),
            )?);
        }
        let list = self
            .subst
            .ground
            .intern_list(&arguments)
            .map_err(|_| malformed("closure tuple arguments"))?;
        let tuple = self.new_type(PNode::Tuple(list))?;
        let closure = self.ground_types[ty.index()];
        let tuple = self.ground_types[tuple.index()];
        let args = self
            .subst
            .ground
            .intern_list(&[closure, tuple])
            .map_err(|_| malformed("closure instance arguments"))?;
        let callee = self.direct_callee(method, args, true)?;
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
