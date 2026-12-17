//! Pattern builders [`Bb`] lacked: a tuple pattern, a tuple-struct or tuple-variant pattern by
//! path, a `mut` binding, and a match whose arms may have guards (piece RB7, the flow lowering's
//! peel under an ADT field; NEVER COMPILED when written, 2026-11-17). Each pattern is placed at
//! 1000 + its id, as [`Bb::bind`] places one.

use super::{Bb, ordinal};
use crate::body::{Arm, BindAnn, BodyPath, Expr, Pat, Segment};
use crate::ids::{ExprId, List, Mutbl, Name, PatId, PathIdx, Range, ScopeId};

impl Bb {
    pub(crate) fn push_pat(&mut self, p: Pat) -> PatId {
        let at = ordinal(self.pats.len());
        self.pats.push(p);
        self.pat_ranges.push(Range { start: 1000 + at, end: 1001 + at });
        PatId(at)
    }

    fn pat_list(&mut self, elems: &[PatId]) -> List {
        let start = ordinal(self.pat_lists.len());
        self.pat_lists.extend_from_slice(elems);
        List { start, len: ordinal(elems.len()) }
    }

    /// `lit` pattern (`true`, `false`, `0`, ...).
    pub fn lit_pat(&mut self, lit: crate::body::Lit) -> PatId {
        self.push_pat(Pat::Lit(lit))
    }

    /// An unsuffixed pattern literal with its magnitude supplied by lowering.
    pub fn int_pat_value(&mut self, value: u128) -> Result<PatId, crate::CheckError> {
        let p = self.lit_pat(crate::body::Lit::Int(None));
        let key = crate::body::pat_int_key(p)?;
        self.call_arg_ints.push((key, value));
        Ok(p)
    }

    /// Unit-variant or const path pattern `segments[0]::segments[1]::..`.
    pub fn path_pat(&mut self, segments: &[&str]) -> PatId {
        let start = ordinal(self.segments.len());
        for s in segments {
            self.segments.push(Segment { name: Name::of(s), generic_args: List::EMPTY, has_args: false });
        }
        let path = ordinal(self.paths.len());
        self.paths.push(BodyPath {
            scope: ScopeId(0),
            segments: List { start, len: ordinal(segments.len()) },
            lang: None,
            anchor: None,
            inferred_enum: false,
        });
        self.push_pat(Pat::Path(PathIdx(path)))
    }

    /// `(elems..)`, no `..`.
    pub fn tuple_pat(&mut self, elems: &[PatId]) -> PatId {
        let elems = self.pat_list(elems);
        self.push_pat(Pat::Tuple { elems, rest: None })
    }

    /// `alts[0] | alts[1] | ..`.
    pub fn or_pat(&mut self, alts: &[PatId]) -> PatId {
        let alts = self.pat_list(alts);
        self.push_pat(Pat::Or { alts })
    }

    /// `[elems..]`, the `..` (a `wild`, or `bind_sub(name, wild)`) at index `rest`.
    pub fn slice_pat(&mut self, elems: &[PatId], rest: Option<u32>) -> PatId {
        let elems = self.pat_list(elems);
        self.push_pat(Pat::Slice { elems, rest })
    }

    /// `segments[0]::segments[1]..(elems..)`: a tuple struct or tuple variant by its path, no
    /// `..`.
    pub fn variant_pat(&mut self, segments: &[&str], elems: &[PatId]) -> PatId {
        self.variant_pat_rest(segments, elems, None)
    }

    /// As in ZIR, `rest` is the insertion point of `..` among the explicit patterns.
    pub(crate) fn variant_pat_rest(&mut self, segments: &[&str], elems: &[PatId], rest: Option<u32>) -> PatId {
        let start = ordinal(self.segments.len());
        for s in segments {
            self.segments.push(Segment { name: Name::of(s), generic_args: List::EMPTY, has_args: false });
        }
        let path = PathIdx(ordinal(self.paths.len()));
        self.paths.push(BodyPath { scope: ScopeId(0), segments: List { start, len: ordinal(segments.len()) }, lang: None, anchor: None, inferred_enum: false });
        let elems = self.pat_list(elems);
        self.push_pat(Pat::TupleStruct { path, elems, rest })
    }

    /// Leading-dot inferred enum unit variant pattern `.Variant`.
    pub fn inferred_variant_pat(&mut self, variant: &str) -> PatId {
        let start = ordinal(self.segments.len());
        self.segments.push(Segment { name: Name::of(variant), generic_args: List::EMPTY, has_args: false });
        let path = PathIdx(ordinal(self.paths.len()));
        self.paths.push(BodyPath { scope: ScopeId(0), segments: List { start, len: 1 }, lang: None, anchor: None, inferred_enum: true });
        self.push_pat(Pat::Path(path))
    }

    /// Leading-dot inferred enum tuple variant pattern `.Variant(elems..)`.
    pub fn inferred_variant_tuple_pat(&mut self, variant: &str, elems: &[PatId]) -> PatId {
        let start = ordinal(self.segments.len());
        self.segments.push(Segment { name: Name::of(variant), generic_args: List::EMPTY, has_args: false });
        let path = PathIdx(ordinal(self.paths.len()));
        self.paths.push(BodyPath { scope: ScopeId(0), segments: List { start, len: 1 }, lang: None, anchor: None, inferred_enum: true });
        let elems = self.pat_list(elems);
        self.push_pat(Pat::TupleStruct { path, elems, rest: None })
    }

    /// Leading-dot inferred enum struct variant pattern `.Variant { fields.., .. }`.
    pub fn inferred_variant_struct_pat(&mut self, variant: &str, fields: &[(&str, PatId)], rest: bool) -> PatId {
        let start = ordinal(self.segments.len());
        self.segments.push(Segment { name: Name::of(variant), generic_args: List::EMPTY, has_args: false });
        let path = PathIdx(ordinal(self.paths.len()));
        self.paths.push(BodyPath { scope: ScopeId(0), segments: List { start, len: 1 }, lang: None, anchor: None, inferred_enum: true });
        let fstart = ordinal(self.field_pats.len());
        for &(name, pat) in fields {
            self.field_pats.push(crate::body::FieldPat { name: Name::of(name), pat });
        }
        let flist = List { start: fstart, len: ordinal(fields.len()) };
        self.push_pat(Pat::Struct { path, fields: flist, rest })
    }

    /// A typed binding that selects a structural union member.
    pub fn bind_typed(&mut self, name: &str, ty: crate::portable::PTy) -> PatId {
        self.bind_typed_sub(name, ty, None)
    }

    /// A union member binding with an optional payload pattern.
    pub fn bind_typed_sub(&mut self, name: &str, ty: crate::portable::PTy, sub: Option<PatId>) -> PatId {
        self.push_pat(Pat::Bind {
            ann: BindAnn { by_ref: None, mutable: false },
            name: Name::of(name),
            sub,
            ty: Some(ty),
        })
    }

    /// A `mut name` binding.
    pub fn bind_mut(&mut self, name: &str) -> PatId {
        self.push_pat(Pat::Bind { ann: BindAnn { by_ref: None, mutable: true }, name: Name::of(name), sub: None, ty: None })
    }

    /// `&inner` (`m` is `Not`) or `&mut inner` (`Mut`).
    pub fn ref_pat(&mut self, m: Mutbl, inner: PatId) -> PatId {
        self.push_pat(Pat::Ref { mutbl: m, inner })
    }

    /// A `ref name` (`m` is `Not`) or `ref mut name` (`Mut`) binding.
    pub fn bind_ref(&mut self, name: &str, m: Mutbl) -> PatId {
        self.push_pat(Pat::Bind { ann: BindAnn { by_ref: Some(m), mutable: false }, name: Name::of(name), sub: None, ty: None })
    }

    /// `match scrutinee { pat if guard => body, .. }`: each arm's guard, if any.
    pub fn match_guarded(&mut self, scrutinee: ExprId, arms: &[(PatId, Option<ExprId>, ExprId)]) -> ExprId {
        let start = ordinal(self.arms.len());
        for &(pat, guard, body) in arms {
            self.arms.push(Arm { pat, guard, body });
        }
        self.e(Expr::Match { scrutinee, arms: List { start, len: ordinal(arms.len()) } })
    }

    /// `*operand`.
    pub fn deref_expr(&mut self, operand: ExprId) -> ExprId {
        self.e(Expr::Unary { op: crate::body::UnOp::Deref, operand })
    }

    /// `base.name`.
    pub fn field_expr(&mut self, base: ExprId, name: &str) -> ExprId {
        self.e(Expr::Field { base, name: Name::of(name) })
    }

    /// `lhs = rhs`.
    pub fn assign_expr(&mut self, lhs: ExprId, rhs: ExprId) -> ExprId {
        self.e(Expr::Assign { lhs, rhs })
    }

    /// Patches the `target` loop/block of an `Expr::Break`.
    pub fn patch_break_target(&mut self, brk: ExprId, target: ExprId) {
        if let Some(Expr::Break { target: t, .. }) = self.exprs.get_mut(brk.ix()) {
            *t = target;
        }
    }
}
