//! Closure captures as PLACES in the borrow lowering (stage 2 of RFC 2229, "Closures capture
//! disjoint fields"; the Reference, "Closure types", "Capture modes"): a closure's environment
//! holds one field per captured PLACE (blaze-typeck env_fields.rs `EnvField`), so
//!
//! - creating the closure borrows or moves each place, not its root: `&mut x.a` held by the
//!   closure and a later `&x.b` are disjoint loans, a later use of `x.a` is not
//!   ([`Lower::capture_source`]);
//! - a by-value capture of `x.a` moves `x.a` only: the owner sees `x.a` moved and `x.b` live, and
//!   `x`'s scope end drops what remains as for `let a = x.a;` (the partial move is the owner's
//!   ordinary move of a projected place);
//! - inside the closure, a use of `x.a.b` is field `x.a`'s place projected by `.b`; a use of
//!   `r` whose field is `*r` by shared reference (`truncate_capture_for_optimization`) is the
//!   field's reference itself ([`Lower::place_capture_use`]); a use of a place only partly held
//!   (`x` when `x.a` and `x.b` are the fields) is refused by name.

use blaze_air::borrow::{Local, Place, Proj};
use blaze_typeck::env_fields::{Cover, cover, use_path};
use blaze_typeck::{AdjustKind, CaptureKind, CaptureProj, ClosureKind, EnvField, ExprId, Mutbl, PNode};
use core::alloc::Allocator;

use crate::lower::{Facts, Form, Lower, Refusal, TyD};

impl<F: Facts, A: Allocator + Copy, R: crate::lower::one_call::CallRule> Lower<'_, '_, F, A, R> {
    /// How a closure of `kind` reaches field `how` (closure.rs `run_closure`'s table): owned
    /// (`None`), or through a reference of this mutability, the environment's own when the bool
    /// is set.
    pub(crate) fn field_through(how: CaptureKind, kind: ClosureKind) -> (Option<Mutbl>, bool) {
        match (how, kind) {
            (CaptureKind::ByValue, ClosureKind::FnOnce) => (None, false),
            (CaptureKind::ByValue, ClosureKind::FnMut) => (Some(Mutbl::Mut), true),
            (CaptureKind::ByValue, ClosureKind::Fn) => (Some(Mutbl::Not), true),
            (CaptureKind::ByRef, _) => (Some(Mutbl::Not), false),
            (CaptureKind::ByMutRef, ClosureKind::FnOnce) => (Some(Mutbl::Mut), false),
            (CaptureKind::ByMutRef, _) => (Some(Mutbl::Mut), true),
        }
    }

    /// Whole bindings use the pattern table when owned, or a dereferenced upvar when borrowed.
    pub(super) fn bind_upvar(&mut self, closure: ExprId, k: u32, f: EnvField, through: Option<Mutbl>) -> Result<(), Refusal> {
        if !f.is_whole() {
            return self.place_upvar(closure, k, f, through);
        }
        let p = f.base;
        let Some(&pt) = self.ck.local_ty.get(p.ix()) else { return self.refuse_pat(Form::Malformed, p) };
        let l = Local(1 + k);
        let place = self.upvar_local(closure, l, TyD { wrap: through, ty: pt })?;
        if through.is_some() {
            self.upvar_places.entry(p).or_insert((place, TyD::of(pt)));
        } else if !self.set_pat_local(p, l.0) {
            return self.refuse_pat(Form::Malformed, p);
        }
        Ok(())
    }

    fn upvar_local(&mut self, closure: ExprId, l: Local, ty: TyD) -> Result<Place, Refusal> {
        self.new_local_with(ty, true, Some(l), closure)?;
        let at = self.place_of(l);
        if ty.wrap.is_some() {
            self.project(at, ty, Proj::Deref, TyD::of(ty.ty), false, closure)
        } else {
            Ok(at)
        }
    }

    /// Projected captures live in the field table, indexed by environment position.
    pub(crate) fn place_upvar(&mut self, closure: ExprId, k: u32, f: EnvField, through: Option<Mutbl>) -> Result<(), Refusal> {
        let Some(pt) = f.place_ty(self.ck) else { return self.refuse(Form::Malformed, closure) };
        let place = self.upvar_local(closure, Local(1 + k), TyD { wrap: through, ty: pt })?;
        while self.field_places.len() < k as usize {
            // Whole-binding fields before this one reach their place through `upvar_places`;
            // their slot here is never read (`place_capture_use` matches projected fields only).
            self.field_places.push(None);
        }
        self.field_places.push(Some((place, TyD::of(pt), through)));
        Ok(())
    }

    /// The closure body's use `e` of a captured place, when its root is held by PROJECTED
    /// fields (blaze-typeck env_fields.rs `cover`): `Ok(Some(skip))` with the place pushed and
    /// `skip` leading builtin `AdjustKind::Deref` rows already peeled (for multi-deref
    /// `truncate_capture_for_optimization` captures such as `name: &&str` captured as `&**name`),
    /// `Ok(None)` when the ordinary descent lowers it (a place under a field: the descent meets
    /// the field's own place on its way down; a root held whole; no captured root), a refusal by
    /// name when only parts of the place are held.
    pub(crate) fn place_capture_use(&mut self, e: ExprId) -> Result<Option<u32>, Refusal> {
        if self.field_places.is_empty() {
            return Ok(None);
        }
        let path = match use_path(self.body, self.ck, e, 0) {
            Ok(Some(p)) => p,
            Ok(None) => return Ok(None),
            Err(_) => return self.refuse(Form::Malformed, e),
        };
        if !self.env_now.iter().any(|f| f.base == path.root && !f.is_whole()) {
            return Ok(None);
        }
        let (lo, hi) = self.adjust_rows(e);
        let mut max_derefs = 0u32;
        if let (Some(kinds), Some(targets)) = (self.ck.adjusts.column::<1>().get(lo..hi), self.ck.adjusts.column::<2>().get(lo..hi)) {
            let mut before = self.expr_ty(e)?;
            for (&kind, &target) in kinds.iter().zip(targets.iter()) {
                match kind {
                    AdjustKind::Deref { overloaded: None } => {
                        max_derefs = max_derefs.saturating_add(1);
                    }
                    AdjustKind::Deref { overloaded: Some(_) } => {
                        if matches!(self.node(before, e)?, PNode::Adt(k, _) if self.adt_facts(k, e)?.is_box) {
                            max_derefs = max_derefs.saturating_add(1);
                        } else {
                            break;
                        }
                    }
                    AdjustKind::NeverToAny | AdjustKind::Borrow { .. } | AdjustKind::ReifyFnPointer
                    | AdjustKind::ClosureFnPointer | AdjustKind::UnsafeFnPointer | AdjustKind::MutToConstPointer
                    | AdjustKind::Unsize | AdjustKind::UnionInject { .. } | AdjustKind::UnionWiden
                    | AdjustKind::RecordProject | AdjustKind::UniformityWiden => break,
                }
                before = target;
            }
        }
        for skip in 0..=max_derefs {
            let cur_path = if skip == 0 {
                path
            } else {
                match use_path(self.body, self.ck, e, skip) {
                    Ok(Some(p)) => p,
                    Ok(None) => break,
                    Err(_) => return self.refuse(Form::Malformed, e),
                }
            };
            match cover(self.ck, &self.env_now, &cur_path) {
                Cover::Exact(j) => match self.field_places.get(j).copied().flatten() {
                    Some((place, ty, _)) => {
                        self.push_place(place, ty);
                        return Ok(Some(skip));
                    }
                    None => return self.refuse(Form::Malformed, e),
                },
                Cover::Under { .. } if skip == 0 => return Ok(None),
                Cover::Under { .. } => break,
                // The field is `&*r` or `&mut *r`: `r`'s value is the field's pointer, the
                // argument local itself (`&T` / `&mut T` as the lowering lays a reference, `wrap`).
                Cover::RefOf(j) => match self.field_places.get(j).copied().flatten() {
                    Some((_, ty, Some(m))) => {
                        let Ok(j32) = u32::try_from(j) else { return self.refuse(Form::Malformed, e) };
                        let l = Local(1 + j32);
                        let at = self.place_of(l);
                        self.push_place(at, TyD { wrap: Some(m), ty: ty.ty });
                        return Ok(Some(skip));
                    }
                    Some((_, _, None)) | None => return self.refuse(Form::CapturePlace, e),
                },
                Cover::Above => continue,
                Cover::NotCaptured => return self.refuse(Form::CapturePlace, e),
            }
        }
        self.refuse(Form::CapturePlace, e)
    }

    /// The owner's place of environment field `f` of the closure (or block) made at `e`, and
    /// its type: the root binding's place projected by the field's projections, each as the
    /// owner's own expression would project it (`field_done`, `deref`). What `closure_value`
    /// borrows (by reference) or moves (by value): a by-value field moves THAT place only.
    ///
    /// Refused by name: a root that is itself held by projected fields of the closure being
    /// lowered (a nested closure's place of a place-captured variable), a field of an enum
    /// variant or a union, an index (the analysis truncates at one; a row with one is
    /// malformed).
    pub(crate) fn capture_source(&mut self, f: EnvField, e: ExprId) -> Result<(Place, TyD), Refusal> {
        let ck = self.ck;
        let (mut at, mut ty, start_i) = if self.env_now.iter().any(|g| g.base == f.base && !g.is_whole()) {
            // Inside an outer closure that holds projected fields of `f.base`: find the
            // enclosing projected field (prefix of `f`) or a `RefOf` field (`&*f`), and
            // project any remaining steps from it.
            let mut found = None;
            for (j, g) in self.env_now.iter().enumerate() {
                if g.base != f.base || g.is_whole() {
                    continue;
                }
                let n = g.len as usize;
                let m = f.len as usize;
                let common = (0..n.min(m)).take_while(|&i| g.proj(ck, i as u32).map(|(p, _)| p) == f.proj(ck, i as u32).map(|(p, _)| p)).count();
                if common == n {
                    if let Some((place, pty, _)) = self.field_places.get(j).copied().flatten() {
                        found = Some((place, pty, g.len));
                        break;
                    }
                } else if common == m
                    && n == m + 1
                    && matches!(g.how, CaptureKind::ByRef | CaptureKind::ByMutRef)
                    && g.proj(ck, m as u32).is_some_and(|(p, _)| p == CaptureProj::Deref)
                    && let Some((_, pty, Some(mutbl))) = self.field_places.get(j).copied().flatten()
                {
                    let l = Local(1 + j as u32);
                    found = Some((self.place_of(l), TyD { wrap: Some(mutbl), ty: pty.ty }, f.len));
                    break;
                }
            }
            match found {
                Some(x) => x,
                None => return self.refuse(Form::CapturePlace, e),
            }
        } else {
            let (p, t) = self.binding_place(f.base, e)?;
            (p, t, 0)
        };
        for i in start_i..f.len {
            let Some((proj, after)) = f.proj(ck, i) else { return self.refuse(Form::Malformed, e) };
            let child = TyD::of(after);
            at = match proj {
                CaptureProj::Deref => {
                    if ty.wrap.is_some() {
                        self.project(at, ty, Proj::Deref, child, false, e)?
                    } else {
                        let node = self.node(ty.ty, e)?;
                        if let PNode::Ref(..) | PNode::Ptr(..) = node {
                            self.project(at, ty, Proj::Deref, child, false, e)?
                        } else if let PNode::Adt(k, _) = node
                            && self.adt_facts(k, e)?.is_box {
                            self.project(at, ty, Proj::DerefBox, child, false, e)?
                        } else {
                            return self.refuse(Form::Malformed, e)
                        }
                    }
                }
                CaptureProj::Field { variant, field } => {
                    if ty.wrap.is_some() {
                        return self.refuse(Form::Malformed, e);
                    }
                    let mut is_union = false;
                    let drop_type = match self.node(ty.ty, e)? {
                        PNode::Tuple(_) | PNode::Record(..) if variant == 0 => false,
                        PNode::Adt(k, _) => {
                            let facts = self.adt_facts(k, e)?;
                            if facts.is_enum || variant != 0 {
                                return self.refuse(Form::CapturePlace, e);
                            }
                            is_union = facts.union;
                            facts.drop_impl
                        }
                        PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str
                        | PNode::Never | PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..) | PNode::Ref(..)
                        | PNode::OutRef(..) | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(..) | PNode::Pat(..)
                        | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..)
                        | PNode::Coroutine { .. } | PNode::Param(..) | PNode::Alias { .. } | PNode::Opaque(..)
                        | PNode::Infer | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(..)
                        | PNode::Dynamic(..) | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(..)
                        | PNode::Foreign(..) => return self.refuse(Form::Malformed, e),
                    };
                    let proj = if is_union {
                        Proj::Subslice { from: field, to: field, from_end: false }
                    } else {
                        Proj::Field(field)
                    };
                    self.project(at, ty, proj, child, drop_type, e)?
                }
                CaptureProj::Index => return self.refuse(Form::Malformed, e),
            };
            ty = child;
        }
        Ok((at, ty))
    }
}
