use core::alloc::Allocator;

use blaze_typeck::typed_body::{AirTy, BlockKind, CalleeId, Local, Operand, PlaceId, Proj, Value};
use blaze_own::{Alloc, cap::Vec};
use blaze_typeck::env_fields::{Cover, PathError, Step, cover, use_path};
use blaze_typeck::{CaptureKind, Expr, ExprId, Mutbl, PNode, Pat, PatId, Stmt, UsingParam};

use super::{
    AbiParamTy, BuildError, FnTrait, Lower, NonParamLocalKind, closure_method_instance, ix, malformed,
};

#[derive(Clone, Copy)]
pub(super) struct CapturePlace {
    pub(super) field: PlaceId,
    pub(super) referent: PlaceId,
}

#[derive(Clone, Copy)]
pub(super) enum OwnerAlloc {
    Signature(PatId),
    None,
    CheckedParams,
}

#[derive(Clone, Copy)]
pub(super) enum CaptureReceiver {
    Closure(FnTrait),
    Coroutine,
}

impl<'a, A: Allocator + Copy> Lower<'a, '_, '_, '_, '_, '_, '_, A> {
    pub(super) fn closure(&mut self, expr: ExprId, which: FnTrait, owner_alloc: OwnerAlloc) -> Result<(), BuildError>
using alloc: Alloc<'a> {
        let Expr::Closure { body, params, is_async, .. } = self.expr(expr)? else {
            return Err(malformed("an AIR closure entry with a non-closure expression"));
        };
        if is_async {
            return Err(self.unsupported(expr, "an async closure frame in AIR"));
        }
        let entry = self.block(BlockKind::Normal)?;
        self.begin(entry)?;
        let output = self.adjusted_type(body)?;
        let ret = self.local(output, NonParamLocalKind::Return, true)?;
        self.ret = Some(ret);

        let closure = self.check_type(self.raw_ty(expr)?)?;
        let closure_pty = self.ground_row(closure)?;
        let mut stored = super::scratch(Vec::new(), alloc);
        let mut referents = super::scratch(Vec::new(), alloc);
        for field in self.checked.env_fields_by::<blaze_typeck::Places>(expr) {
            let ty =
                field.place_ty(self.checked).ok_or(malformed("a closure's captured place type"))?;
            let referent = self.check_type(ty)?;
            let wrapped = self.capture_type(field, referent)?;
            stored.push(self.ground_row(wrapped)?);
            referents.push((field, wrapped, referent));
        }
        let fields = self
            .subst
            .ground
            .intern_list(&stored)
            .map_err(BuildError::Erasure)?;
        let storage = self.new_type(PNode::Tuple(fields))?;
        let receiver = match which {
            FnTrait::Fn => self.new_type(PNode::Ref(Mutbl::Not, closure_pty))?,
            FnTrait::FnMut => self.new_type(PNode::Ref(Mutbl::Mut, closure_pty))?,
            FnTrait::FnOnce => closure,
        };
        let receiver = self.declare_param(AbiParamTy::from_synthetic(receiver), 0, false)?;
        let pats = self
            .body
            .pat_lists
            .get(super::list_range(params)?)
            .ok_or(malformed("a closure's argument patterns"))?;
        let sig_row = self
            .checked
            .closures
            .column::<0>()
            .iter()
            .position(|&e| e == expr)
            .ok_or(malformed("a closure without a checked signature"))?;
        let sig = *self.checked.closures.column::<2>().get(sig_row)
            .ok_or(malformed("a missing closure signature type"))?;
        let sig = self.check_type(sig)?;
        let PNode::FnPtr(sig_items, _) = self.node(sig)? else {
            return Err(malformed("a closure's checked signature is not a function pointer"));
        };
        let mut param_tys = super::scratch(Vec::with_capacity(pats.len()), alloc);
        {
            let list = self
                .subst
                .ground
                .view()
                .list(sig_items)
                .map_err(BuildError::Erasure)?;
            let (_, inputs) = list.split_last().ok_or(malformed("a closure signature without its output"))?;
            if inputs.len() != pats.len() {
                return Err(malformed("a closure's signature arity does not match its parameters"));
            }
            param_tys.extend_from_slice(inputs);
        }
        for (i, &ty) in param_tys.iter().enumerate() {
            let param_ty = self.ground_param_type(ty)?;
            self.declare_param(param_ty, ix(i + 1)?, false)?;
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
                // Explicit reads, implicit using arguments and nested closure construction
                // all look up this same PatId. Never overwrite an earlier environment field.
                if self.work.0.bindings.get(capture.base.ix()).copied().flatten().is_some() {
                    return Err(malformed("a duplicate whole binding in a closure environment"));
                }
                self.bind(capture.base, referent)?;
            }
            self.work.0.capture_fields.push(capture);
            self.work.0.captures.push(CapturePlace { field, referent });
        }
        self.prepare_captures(expr, CaptureReceiver::Closure(which), owner_alloc)?;
        for (i, &pat) in pats.iter().enumerate() {
            let src = self.root_place(Local(ix(i + 2)?))?;
            self.schedule(src, false, self.pat_span(pat))?;
            self.bind_pattern(pat, src)?;
        }
        self.lower_into(body, ret)?;
        if self.current.is_some() {
            self.return_now(self.span(body))?;
        }
        Ok(())
    }

    // The provider may be captured after the owner. Resolve it once all
    // bindings exist, before scheduling either parameters or owned fields.
    pub(super) fn prepare_captures(
        &mut self,
        expr: ExprId,
        receiver: CaptureReceiver,
        owner_alloc: OwnerAlloc,
    ) -> Result<(), BuildError> using alloc: Alloc<'a> {
        let mut provider = None;
        for capture in self.work.0.capture_fields.iter() {
            let pat = capture.base;
            if !capture.is_whole()
                || !matches!(self.pat(pat)?, Pat::Bind { name: UsingParam::ALLOC_NAME, .. })
            {
                continue;
            }
            // Whole captures already carry checked.local_ty[base]. Only consult
            // checked parameters when the owner signature is unavailable.
            // scheduled_drop checks the provider type against the owner's DropWith impl.
            let parameter = match owner_alloc {
                OwnerAlloc::Signature(binding) => binding == pat,
                OwnerAlloc::None => false,
                OwnerAlloc::CheckedParams => self.body.params.contains(&pat),
            };
            if parameter || self.checked.call_using_args.iter().any(|arg| arg.binding == pat)
                || self.body.with_stmts.iter().any(|stmt| {
                    matches!(self.body.stmts.get(stmt.ix()), Some(Stmt::Let { pat: bound, .. }) if *bound == pat)
                })
            {
                if provider.is_some() {
                    return Err(self.unsupported(expr, "ambiguous captured allocator providers"));
                }
                provider = Some(self.binding(pat)?);
            }
        }
        if let Some(source) = provider {
            self.active_alloc = Some(self.captured_alloc_local(source, expr, receiver)?);
        }
        if matches!(receiver, CaptureReceiver::Closure(FnTrait::FnOnce) | CaptureReceiver::Coroutine) {
            // The live stack unwinds in reverse. Match tuple field order.
            for index in (0..self.work.0.capture_fields.len()).rev() {
                let capture = self.work.0.capture_fields.get(index).ok_or(malformed("a capture field"))?;
                if capture.how == CaptureKind::ByValue {
                    let field = self.work.0.captures.get(index).ok_or(malformed("a captured place"))?.field;
                    self.schedule(field, false, self.span(expr))?;
                }
            }
        }
        Ok(())
    }

    // AIR contexts are locals. Materialize only a copyable capability.
    fn captured_alloc_local(
        &mut self,
        source: PlaceId,
        expr: ExprId,
        receiver: CaptureReceiver,
    ) -> Result<PlaceId, BuildError> using alloc: Alloc<'a> {
        let ty = self.place_row(source)?.ty;
        if crate::body_layout::is_canonical_alloc(
            self.adts.type_names(), self.ground_row(ty)?, self.subst.ground.view(),
        )? || matches!(self.consume(source)?, Operand::Copy(_)) {
            let dest = self.local_with_identity(ty, NonParamLocalKind::Temp(expr.0), true, None, None)?;
            match receiver {
                CaptureReceiver::Closure(_) => {
                    // The receiver is initialized here, before any body moves.
                    self.assign(dest, Value::Use(Operand::Copy(source)), self.span(expr))?;
                }
                CaptureReceiver::Coroutine => {
                    let local = self.place_row(dest)?.local;
                    self.work.0.coroutine_provider = Some((local, source));
                }
            }
            Ok(dest)
        } else {
            Ok(source)
        }
    }

    pub(super) fn capture_type(
        &mut self,
        capture: blaze_typeck::EnvField,
        referent: AirTy,
    ) -> Result<AirTy, BuildError> using alloc: Alloc<'a> {
        if let Some(ty) = capture.stored {
            return self.check_type(ty);
        }
        let ground = self.ground_row(referent)?;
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
        if self.work.0.capture_fields.is_empty() {
            return Ok(None);
        }
        let projection_error = |error| match error {
            PathError::TooDeep => self.unsupported(expr, "a capture exceeding the projection depth limit"),
            PathError::NoFieldRow(field) => self.unsupported(field, "a captured field without a field row"),
            PathError::Malformed(at) => self.unsupported(at, "a malformed capture projection"),
        };
        let Some(path) = use_path(self.body, self.checked, expr, adjusted).map_err(projection_error)? else {
            return Ok(None);
        };
        let path = match field {
            Some(step) => path.with_step(step).map_err(projection_error)?,
            None => path,
        };
        let capture = |index: usize| self.work.0.captures.get(index).ok_or(malformed("an AIR closure capture index"));
        Ok(match cover(self.checked, &self.work.0.capture_fields, &path) {
            Cover::Exact(index) => Some(capture(index)?.referent),
            Cover::RefOf(index) => Some(capture(index)?.field),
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
        let closure = self.ground_row(ty)?;
        let instance = closure_method_instance(
            closure, facts.kind, self.subst.ground, self.adts, self.subst.scratch,
        )
        .map_err(|mut error| {
            if let BuildError::NoLangFn { expr: site, .. } = &mut error {
                *site = Some(expr);
            }
            error
        })?;
        let callee = self.direct_callee(instance.item, instance.args, true)?;
        let place = self.place_base(expr)?;
        let receiver = match facts.kind {
            FnTrait::FnOnce => self.consume(place)?,
            FnTrait::Fn | FnTrait::FnMut => {
                let mutbl = if facts.kind == FnTrait::Fn { Mutbl::Not } else { Mutbl::Mut };
                let ty = self.new_type(PNode::Ref(mutbl, closure))?;
                let dest = self.temp(ty, expr)?;
                self.borrow(dest, place, Self::borrow_kind(mutbl), self.span(expr))?;
                self.consume(dest)?
            }
        };
        Ok((callee, receiver))
    }
}
