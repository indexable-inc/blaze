//! Closures: the value a closure expression makes, and a closure's own body with its captures
//! as places.
//!
//! The Reference, "Closure expressions" and "Closure types": a closure is a value holding its
//! captures, each by shared reference, by unique (mutable) reference, or by value
//! (`Checked::captures`, in the record's order). The closure value is one aggregate of them in
//! that order. In the closure's body, argument `_1` is the environment (`&C` for `Fn`, `&mut C`
//! for `FnMut`, `C` for `FnOnce`; `Checked::closures`), then the closure's parameters; a use of
//! captured variable `x` at index `i` is the place `env.i` (by value) or `*env.i` (by
//! reference), where `env` is `*_1` or `_1`.

use core::alloc::Allocator;

use blaze_body::{AggregateKind, Body, BorrowKind, LocalDecl, LocalKind, Operand, Place, Proj, Role, Value};
use blaze_own::{Alloc, Erased};

use crate::guarded::Scratch;
use blaze_typeck::env_fields::{CaptureProj, EnvField};
use blaze_typeck::{BodyView, CaptureKind, Checked, ClosureKind, Expr, ExprId, List, Mutbl, PNode, PTy, PatId};

use crate::scope::Entry;
use crate::{At, BodyFacts, Construct, Lower, LowerError, LoweredBody};

/// Lowers the body of closure expression `closure` of `body` (checked as `ck`) to a [`Body`].
pub fn lower_closure<A: Allocator + Copy, F: BodyFacts>(
    body: &BodyView<'_>,
    ck: &Checked<'_>,
    facts: &F,
    closure: ExprId,
    alloc: A,
) -> Result<Body<A>, LowerError> {
    lower_closure_with_fmt(body, ck, facts, closure, alloc).map(|l| l.body)
}

/// Lowers the body of closure expression `closure` of `body` (checked as `ck`) together with its
/// `format_args!` template table and payload bytes.
pub fn lower_closure_with_fmt<A: Allocator + Copy, F: BodyFacts>(
    body: &BodyView<'_>,
    ck: &Checked<'_>,
    facts: &F,
    closure: ExprId,
    alloc: A,
) -> Result<LoweredBody<A>, LowerError> {
    lower_closure_at_base(body, ck, facts, closure, 0, 0, alloc)
}

/// Lowers closure `closure` with explicit starting ordinals for `fmt_templates` / `fmt_data`
/// (used by [`crate::lower_bundle`] so embedded closures share the unified `BZIR01` tables).
pub(crate) fn lower_closure_at_base<A: Allocator + Copy, F: BodyFacts>(
    body: &BodyView<'_>,
    ck: &Checked<'_>,
    facts: &F,
    closure: ExprId,
    fmt_template_base: u32,
    fmt_data_base: u32,
    alloc: A,
) -> Result<LoweredBody<A>, LowerError> {
    let erased = Erased::new(&alloc);
    let cap_alloc = erased.handle();
    let backing = alloc;
    with alloc = cap_alloc {
        let mut l = Lower::new(body, ck, facts, backing);
        l.fmt_template_base = fmt_template_base;
        l.fmt_data_base = fmt_data_base;
        let Expr::Closure { params, body: cb, is_async, .. } = l.expr(closure)? else {
            return l.refuse(Construct::Malformed, closure);
        };
        if is_async {
            return l.refuse(Construct::AsyncBlock, closure);
        }
        l.closure_frame(closure, params, cb)?;
        l.finish_with_fmt(cb)
    }
}

impl<'a, F: BodyFacts, A: Allocator + Copy> Lower<'a, '_, '_, '_, F, A> {
    /// The captures of closure or async block `c`, in its environment's field order (RFC 2229
    /// `blaze-typeck::env_fields`, supporting both whole-binding and projected place captures).
    pub(crate) fn env_fields_of(&self, c: ExprId) -> Scratch<'a, EnvField> using alloc: Alloc<'a> {
        let mut out = Scratch::new();
        for f in self.ck.env_fields(c) {
            out.push(f);
        }
        out
    }

    /// Projects captured environment field `f` in the enclosing frame, returning `(place, place_ty)`.
    pub(crate) fn project_env_field(&mut self, f: EnvField, e: ExprId) -> Result<(Place, PTy), LowerError> using alloc: Alloc<'a> {
        let at = At::Expr(e);
        let mut place = self.bound(f.base, e)?;
        let mut ty = self.local_ty(f.base)?;
        for i in 0..f.len {
            let Some((proj, next_ty)) = f.proj(self.ck, i) else {
                return self.refuse(Construct::Malformed, e);
            };
            match proj {
                CaptureProj::Deref => {
                    let is_box = f.derefs_box(self.ck, i).unwrap_or(false);
                    place = self.b.project(place, if is_box { Proj::DerefBox } else { Proj::Deref });
                }
                CaptureProj::Field { variant, field } => {
                    let (is_enum, drop_impl) = match self.node(ty, at)? {
                        PNode::Adt(k, _) => {
                            let af = self.adt_facts(k, at)?;
                            (af.is_enum, af.drop_impl)
                        }
                        _ => (false, false),
                    };
                    if is_enum {
                        place = self.b.project(place, Proj::Downcast(variant));
                    }
                    let cty = self.canonical_ty(next_ty, at)?;
                    place = self.b.project_marked(place, Proj::Field { index: field, ty: cty }, drop_impl);
                }
                CaptureProj::Index => return self.refuse(Construct::CapturedPlace, e),
            }
            ty = next_ty;
        }
        Ok((place, ty))
    }

    /// The type of capture of `x` (its place's type `t`) as a field of the closure.
    pub(crate) fn capture_ty(&mut self, kind: CaptureKind, t: PTy, at: At) -> Result<PTy, LowerError> {
        match kind {
            CaptureKind::ByValue => Ok(t),
            CaptureKind::ByRef => self.find_ty(PNode::Ref(Mutbl::Not, t), at),
            CaptureKind::ByMutRef => self.find_ty(PNode::Ref(Mutbl::Mut, t), at),
        }
    }

    /// The closure value of closure expression `e` into `dest`: each capture (whole binding or
    /// RFC 2229 projected place) borrowed or moved in, in the record's order, as one aggregate.
    pub(crate) fn closure_into(&mut self, dest: Place, e: ExprId) -> Result<(), LowerError> using alloc: Alloc<'a> {
        let span = self.span(e);
        let at = At::Expr(e);
        let ty = self.expr_ty(e)?;
        let caps = self.env_fields_of(e);
        let mut ops: Scratch<'a, Operand> = Scratch::new();
        for &f in caps.iter() {
            let (place, vt) = self.project_env_field(f, e)?;
            let op = match f.how {
                CaptureKind::ByValue => {
                    if self.is_copy(vt, at)? {
                        Operand::Copy(place)
                    } else {
                        Operand::Move(place)
                    }
                }
                CaptureKind::ByRef | CaptureKind::ByMutRef => {
                    let rt = match f.stored {
                        Some(st) => self.canonical_ty(st, at)?,
                        None => self.capture_ty(f.how, vt, at)?,
                    };
                    let t = self.temp(e, rt, Role::Borrow)?;
                    let o = self.b.origin(false);
                    if f.how == CaptureKind::ByRef {
                        self.b.borrow(t, BorrowKind::Shared, place, o, span);
                        Operand::Copy(t)
                    } else {
                        self.b.borrow(t, BorrowKind::Mut, place, o, span);
                        Operand::Move(t)
                    }
                }
            };
            ops.push(op);
        }
        let operands = self.b.operands(&ops);
        self.b.assign(dest, Value::Aggregate { kind: AggregateKind::Closure, ty, operands }, span);
        Ok(())
    }

    /// The frame of closure `closure`'s body `cb`: `_0`, the environment `_1`, the parameters,
    /// and each capture's place bound (whole binding or RFC 2229 projected capture table).
    pub(crate) fn closure_frame(&mut self, closure: ExprId, params: List, cb: ExprId) -> Result<(), LowerError> using alloc: Alloc<'a> {
        let at = At::Expr(closure);
        let ret_ty = self.adjusted_ty(cb)?;
        self.return_place(ret_ty);
        let cty = self.expr_ty(closure)?;
        let cols = self.ck.closures.column::<0>();
        let Some(row) = cols.iter().position(|x| *x == closure) else { return self.refuse(Construct::Malformed, closure) };
        let Some(&kind) = self.ck.closures.column::<1>().get(row) else {
            return self.refuse(Construct::Malformed, closure);
        };
        let env_ty = match kind {
            ClosureKind::Fn => self.find_ty(PNode::Ref(Mutbl::Not, cty), at)?,
            ClosureKind::FnMut => self.find_ty(PNode::Ref(Mutbl::Mut, cty), at)?,
            ClosureKind::FnOnce => cty,
        };
        let env = self.b.new_local(LocalDecl { ty: env_ty, kind: LocalKind::Arg(0), mutbl: Mutbl::Not });
        let env_place = self.b.local_place(env);
        let pats = self.exprs_param_pats(params, closure)?;
        let mut args: Scratch<'a, (PatId, blaze_body::Local, Place, PTy)> = Scratch::new();
        for (i, &p) in pats.iter().enumerate() {
            let ty = self.pat_ty(p)?;
            let local = self.b.new_local(LocalDecl { ty, kind: LocalKind::Arg(1 + i as u32), mutbl: Mutbl::Not });
            let place = self.b.local_place(local);
            args.push((p, local, place, ty));
        }
        let base = match kind {
            ClosureKind::FnOnce => env_place,
            _ => self.b.project(env_place, Proj::Deref),
        };
        let caps = self.env_fields_of(closure);
        let has_projected = caps.iter().any(|f| !f.is_whole());
        for (index, &ef) in caps.iter().enumerate() {
            let vt = ef.place_ty(self.ck).ok_or_else(|| self.error_at(Construct::Malformed, at))?;
            let fty = match ef.stored {
                Some(st) => self.canonical_ty(st, at)?,
                None => self.capture_ty(ef.how, vt, at)?,
            };
            let f = self.b.project(base, Proj::Field { index: index as u32, ty: fty });
            let place = match ef.how {
                CaptureKind::ByValue => f,
                _ => self.b.project(f, Proj::Deref),
            };
            if ef.is_whole() {
                self.bind(ef.base, place);
            }
            if has_projected {
                self.env_fields.push(ef);
                self.env_raw_places.push(f);
                self.env_places.push(place);
            }
        }
        let env_drops = kind == ClosureKind::FnOnce && self.needs_drop(cty, at)?;
        self.sched.push(Entry { local: env, place: env_place, drops: env_drops, unwind_only: false, storage: false, cleanup: None });
        for &(p, local, place, ty) in args.iter() {
            let drops = self.needs_drop(ty, At::Pat(p))?;
            self.sched.push(Entry { local, place, drops, unwind_only: false, storage: false, cleanup: None });
            if self.simple_bind(p)? {
                self.bind(p, place);
                continue;
            }
            let mut out = Scratch::new();
            self.bind_irrefutable(p, place, ty, &mut out)?;
            self.schedule(&out);
        }
        Ok(())
    }

    /// A closure's parameter patterns (its `params` list, of `BodyView::pat_lists`).
    fn exprs_param_pats(&self, params: List, closure: ExprId) -> Result<Scratch<'a, PatId>, LowerError> using alloc: Alloc<'a> {
        let mut out = Scratch::new();
        match self.body.pat_lists.get(params.range()) {
            Some(s) => out.extend_from_slice(s),
            None => return self.refuse(Construct::Malformed, closure),
        }
        Ok(out)
    }
}
