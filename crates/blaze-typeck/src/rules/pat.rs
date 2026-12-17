//! Patterns and default binding modes.
//!
//! Follows rustc_hir_typeck/src/pat.rs (`check_pat_top`, `check_pat`, `calc_adjust_mode`,
//! `calc_default_binding_mode`, `peel_off_references`, `check_pat_ident`, `check_pat_tuple`,
//! `check_pat_ref`, `check_pat_lit`, `check_pat_path`, `check_pat_tuple_struct`,
//! `check_pat_struct`, `check_struct_pat_fields`, `check_pat_slice`); Relax maps them in
//! typeck/pat.rs.
//!
//! A pattern is checked against an expected type with a default binding mode (move, `ref`,
//! `ref mut`). Non-reference patterns (tuples, structs, tuple structs, slices, paths other than
//! constants of a reference type, literals other than string literals) first peel references off the expected type, each `&` making the
//! mode `ref` and each `&mut` making a move mode `ref mut`. Wildcards, bindings, `&` patterns
//! and or-patterns pass the type through. A binding's type is the expected type, behind a
//! reference when its mode is by-reference; an explicit `mut` resets the mode to move, and from
//! edition 2024 an explicit `mut`, `ref` or `&` under a by-reference default mode is an error.
//! A pattern's children are pushed all at once, in reverse so they run left to right; the
//! pattern's type needs no result of theirs.
//!
//! The alternatives of an or-pattern bind the same names, each with the same annotation and
//! type (E0408, E0409, E0308: `unify_or_bindings`).
//!
//! Omitted for now: recording the peeled references (`pat_adjustments`, which MIR building
//! reads), `box` and deref patterns, and the 2024 rule's exact diagnostic split (one code
//! here).

use blaze_own::blaze_int::idx;
use blaze_own::Alloc;

use crate::body::{BindAnn, Lit, Pat};
use crate::diag::{About, At, DiagCode};
use crate::error::{CheckError, Malformed, Stop, table_alloc};
use crate::ids::{Edition, ItemKey, LangItem, Mutbl, Name, PatId};
use crate::machine::{FieldNameSet, Frame, Lower, Machine};
use crate::ty::{Cause, Ty, TyList, TyView, TypeCtx, Var, VarKind};
use crate::world::{Adt, AdtKind, CtorKind, Def, Field, Question, TypeAttrs, World};

/// One binding of an or-pattern's alternative ([`Machine::or_alt_bindings`]): its name, its
/// annotation as written, and its pattern (whose type is `local_ty`'s row).
#[derive(Clone, Copy)]
struct OrBinding {
    name: Name,
    ann: BindAnn,
    pat: PatId,
}

/// The rest pattern occupies a slot in the element list but consumes no fixed element.
fn slice_fixed_count(p: PatId, count: u32, rest: Option<u32>) -> Result<u64, CheckError> {
    match rest {
        Some(index) if index >= count => Err(CheckError::Malformed(Malformed::Pat(p))),
        Some(_) => Ok(u64::from(count) - 1),
        None => Ok(u64::from(count)),
    }
}

/// The mode code a `ref` default gives to a reference of mutability `m` (`peel_off_references`).
fn peeled_mode(mode: u32, m: Mutbl) -> u32 {
    match (m, mode) {
        (Mutbl::Not, _) => 1,
        (Mutbl::Mut, 0) => 2,
        (Mutbl::Mut, other) => other,
    }
}

impl<'w, 'a, W: World, C: TypeCtx> Machine<'_, 'w, '_, 'a, W, C> {
    /// One pattern. `f.expect` holds the expected type, `f.a` the default binding mode.
    pub(crate) fn step_pat(&mut self, f: Frame, p: PatId) -> Result<(), Stop> {
        if f.state == 1 {
            return self.unify_or_bindings(p);
        }
        let pat = self.body.pat(p)?;
        if let Pat::Or { alts } = pat {
            if self.body.pat_list(alts)?.len() >= 2 {
                self.resume(f, 1)?;
            }
        }
        let mut expected = f.expect.to_option().unwrap_or(self.common.err);
        let mut mode = f.a;
        // A path pattern's type is known before it meets the expected type, and a constant of
        // a reference type is no non-reference pattern (the Reference, "Binding modes":
        // "Non-reference patterns include all patterns except bindings, wildcard patterns
        // (`_`), const patterns of reference types, and reference patterns"): it does not
        // peel. jsonwebtoken's `match s.as_str() { ENC_A128GCM => .. }` with `const
        // ENC_A128GCM: &str` (census: `found &str, expected str`).
        let path_ty = if let Pat::Path(path) = pat {
            if self.body.path(path)?.inferred_enum {
                None
            } else {
                Some(self.value_path(At::Pat(p), Cause::Pat(p), path)?)
            }
        } else {
            None
        };
        let peel = match pat {
            Pat::Path(_) => match path_ty {
                Some(t) => {
                    let t = self.try_structurally_resolve(t)?;
                    !matches!(self.view(t), TyView::Ref(..))
                }
                None => true,
            },
            Pat::Tuple { .. }
            | Pat::TupleStruct { .. }
            | Pat::Struct { .. }
            | Pat::Record { .. }
            | Pat::Slice { .. }
            | Pat::Range { .. } => true,
            Pat::Lit(l) | Pat::NegLit(l) => !matches!(l, Lit::Str | Lit::ByteStr(_) | Lit::CStr),
            Pat::Missing | Pat::Wild | Pat::Bind { .. } | Pat::Ref { .. } | Pat::Or { .. } | Pat::Regex { .. } => false,
        };
        if peel {
            (expected, mode) = self.peel_pattern_refs(p, expected, mode)?;
        }
        let ty = self.pat_rule(p, pat, expected, mode, path_ty)?;
        *self.pat_ty.get_mut(p.ix()).ok_or(CheckError::Malformed(Malformed::Pat(p)))? = ty;
        Ok(())
    }

    /// `path_ty`: a path pattern's type, found before the peeling (`step_pat`).
    fn pat_rule(&mut self, p: PatId, pat: Pat, expected: Ty, mode: u32, path_ty: Option<Ty>) -> Result<Ty, Stop> {
        let at = At::Pat(p);
        match pat {
            Pat::Missing => Ok(self.common.err),
            Pat::Wild => Ok(expected),
            Pat::Bind { ann, name, sub, ty: None } => {
                let explicit = ann.mutable || ann.by_ref.is_some();
                // By the edition of the pattern's own words, not the body's (rustc
                // migration.rs `emit`: a hard error when a label's span is
                // `at_least_rust_2024()`): a 2021 macro's `mut x` in a 2024 body is the
                // migration lint's, which says nothing at check.
                if explicit && mode != 0 && self.body.pat_edition(p) >= Edition::E2024 {
                    self.diag(DiagCode::BindingModifier2024, at, About::found_named(expected, name));
                }
                let by_ref = match ann.by_ref {
                    Some(m) => Some(m),
                    None if ann.mutable => None,
                    None => match mode {
                        1 => Some(Mutbl::Not),
                        2 => Some(Mutbl::Mut),
                        0 => None,
                        _ => return Err(CheckError::Malformed(Malformed::Pat(p)).into()),
                    },
                };
                if by_ref == Some(Mutbl::Mut) && self.mode != blaze_zir::FnMode::Exec {
                    self.diag(DiagCode::ModeMutation, at, About::found_named(expected, name));
                }
                let local = match by_ref {
                    Some(m) => self.mk(TyView::Ref(m, expected))?,
                    None => expected,
                };
                *self.local_ty.get_mut(p.ix()).ok_or(CheckError::Malformed(Malformed::Pat(p)))? = local;
                if let Some(sub) = sub {
                    self.push_pat(sub, expected, mode)?;
                }
                Ok(expected)
            }
            Pat::Bind { ann, name, sub, ty: Some(pty) } => {
                let ann_ty = self.lower_body_ty(pty, at)?;
                let mut cur_expected = self.try_structurally_resolve(expected)?;
                let mut cur_mode = mode;
                // Peel references on `expected` when it points to a structural union and the
                // written type annotation itself is not a reference (so matching `&err` with
                // `e: FsError` binds `e: &FsError`).
                if !matches!(self.view(ann_ty), TyView::Ref(..)) {
                    let (base, peeled) = self.peel_pattern_refs(p, cur_expected, mode)?;
                    if matches!(self.view(base), TyView::Union(_)) {
                        cur_expected = base;
                        cur_mode = peeled;
                    }
                }
                let explicit = ann.mutable || ann.by_ref.is_some();
                if explicit && cur_mode != 0 && self.body.pat_edition(p) >= Edition::E2024 {
                    self.diag(DiagCode::BindingModifier2024, at, About::found_named(cur_expected, name));
                }
                let by_ref = match ann.by_ref {
                    Some(m) => Some(m),
                    None if ann.mutable => None,
                    None => match cur_mode {
                        1 => Some(Mutbl::Not),
                        2 => Some(Mutbl::Mut),
                        0 => None,
                        _ => return Err(CheckError::Malformed(Malformed::Pat(p)).into()),
                    },
                };
                if by_ref == Some(Mutbl::Mut) && self.mode != blaze_zir::FnMode::Exec {
                    self.diag(DiagCode::ModeMutation, at, About::found_named(cur_expected, name));
                }
                let resolved = self.try_structurally_resolve(cur_expected)?;
                let narrowed = if let TyView::Union(members) = self.view(resolved) {
                    let n = self.ty.list_len(members);
                    let mut matched: Option<u32> = None;
                    let mut count = 0u32;
                    for v in 0..n {
                        let mv = self.ty.list_get(members, v);
                        if self.probe(|m| m.unify(mv, ann_ty))? {
                            matched = Some(v);
                            count += 1;
                            if count > 1 {
                                break;
                            }
                        }
                    }
                    let unique = match matched {
                        Some(v) if count == 1 && self.unify(self.ty.list_get(members, v), ann_ty)? => Some(v),
                        Some(_) | None => None,
                    };
                    if let Some(v) = unique {
                        // Consteval matches a residual subpattern after remapping the union.
                        self.union_pats.try_push((p, crate::columns::UnionPat::Variant(v)))
                            .map_err(|r| table_alloc(r.why))?;
                        ann_ty
                    } else {
                        self.diag(DiagCode::Mismatch, at, About::types(resolved, ann_ty));
                        self.common.err
                    }
                } else if self.demand_eq(at, cur_expected, ann_ty)? {
                    ann_ty
                } else {
                    self.common.err
                };
                let local = match by_ref {
                    Some(m) if !self.is_err(narrowed) => self.mk(TyView::Ref(m, narrowed))?,
                    Some(_) | None => narrowed,
                };
                *self.local_ty.get_mut(p.ix()).ok_or(CheckError::Malformed(Malformed::Pat(p)))? = local;
                if let Some(sub) = sub {
                    self.push_pat(sub, narrowed, cur_mode)?;
                }
                Ok(expected)
            }
            Pat::Tuple { elems, rest } => {
                let pats = self.body.pat_list(elems)?;
                if rest.is_some_and(|r| idx(r) > pats.len()) {
                    return Err(CheckError::Malformed(Malformed::Pat(p)).into());
                }
                let t = self.try_structurally_resolve(expected)?;
                // A rest can skip an arbitrarily wide tuple. Inspect only the
                // elements actually matched, without allocating fresh variables for skipped fields.
                let len = pats.len();
                if let (Some(_), TyView::Tuple(tys)) = (rest, self.view(t)) {
                    if idx(self.ty.list_len(tys)) >= len {
                        self.push_sub_pats(pats, rest, tys, mode)?;
                        return Ok(expected);
                    }
                }
                let count = crate::table_index(len)?;
                let tys = self.fresh_args(count)?;
                let tuple = self.mk(TyView::Tuple(tys))?;
                let elem_tys = if self.demand_eq(at, expected, tuple)? { tys } else { self.err_list(len)? };
                self.push_sub_pats(pats, rest, elem_tys, mode)?;
                Ok(expected)
            }
            Pat::Ref { mutbl, inner } => {
                if mode != 0 && self.body.pat_edition(p) >= Edition::E2024 {
                    self.diag(DiagCode::BindingModifier2024, at, About::found(expected));
                }
                let t = self.try_structurally_resolve(expected)?;
                let known = if let TyView::Ref(m, inner_ty) = self.view(t) {
                    (m == mutbl).then_some(inner_ty)
                } else {
                    self.is_err(t).then_some(t)
                };
                let inner_ty = if let Some(ty) = known {
                    ty
                } else {
                    let fresh = self.fresh()?;
                    let r = self.mk(TyView::Ref(mutbl, fresh))?;
                    if self.demand_eq(at, expected, r)? { fresh } else { self.common.err }
                };
                self.push_pat(inner, inner_ty, 0)?;
                Ok(expected)
            }
            Pat::Lit(lit) | Pat::NegLit(lit) => {
                let mut lt = self.lit_ty(lit, crate::machine::Expectation::None, At::Pat(p))?;
                // `check_pat_lit`: a byte string against `&[_]` is `&[u8]`, not `&[u8; N]`
                // (`match dir { b"/" => .. }` with `dir: &[u8]`).
                if let Lit::ByteStr(_) = lit {
                    let e = self.try_structurally_resolve(expected)?;
                    if let TyView::Ref(_, inner) = self.view(e) {
                        let inner = self.try_structurally_resolve(inner)?;
                        if let TyView::Slice(_) = self.view(inner) {
                            let s = self.mk(TyView::Slice(self.common.u8_))?;
                            lt = self.mk(TyView::Ref(Mutbl::Not, s))?;
                        }
                    }
                }
                if self.demand_eq(at, expected, lt)? && matches!(pat, Pat::NegLit(_)) {
                    self.check_negative_pattern(p, lt)?;
                }
                Ok(expected)
            }
            Pat::Path(path) => {
                let t = if self.body.path(path)?.inferred_enum {
                    self.inferred_variant_value(at, path, crate::machine::Expectation::HasType(expected))?
                } else {
                    let Some(t) = path_ty else {
                        return Err(crate::error::CheckError::Malformed(crate::error::Malformed::Pat(p)).into());
                    };
                    t
                };
                if !self.is_err(t) {
                    // A constant of ADT type is not a unit constructor. Only the latter
                    // exposes the shape of the type or variant in a bare path pattern.
                    if let Some(&(site, def)) = self.defs.last() {
                        if site == at {
                            if let Def::Ctor { adt, variant, kind: CtorKind::Unit } = def {
                                self.pattern_shape(p, t, adt, variant, false)?;
                            } else if matches!(def, Def::Ctor { .. } | Def::Fn(_) | Def::Static(..)) {
                                self.diag(DiagCode::NotAValue, at, About::found(t));
                            }
                        }
                    }
                    self.demand_eq(at, expected, t)?;
                }
                Ok(expected)
            }
            Pat::TupleStruct { path, elems, rest } => {
                let pats = self.body.pat_list(elems)?;
                let t = if self.body.path(path)?.inferred_enum {
                    self.inferred_variant_value(at, path, crate::machine::Expectation::HasType(expected))?
                } else {
                    self.value_path(at, Cause::Pat(p), path)?
                };
                // Value resolution records the definition at the current site last. A
                // function with a matching signature cannot be used as a pattern.
                let sig = if let (TyView::FnDef(k, args), Some((site, Def::Ctor { adt, variant, kind: CtorKind::Tuple }))) =
                    (self.view(t), self.defs.last().copied())
                {
                    if site == at {
                        self.fn_def_sig(k, args, Cause::Pat(p))?.map(|(inputs, output)| (adt, variant, inputs, output))
                    } else {
                        None
                    }
                } else {
                    None
                };
                let Some((adt_key, variant, inputs, output)) = sig else {
                    if !self.is_err(t) {
                        self.diag(DiagCode::NotAValue, at, About::found(t));
                    }
                    let errs = self.err_list(pats.len())?;
                    self.push_sub_pats(pats, None, errs, mode)?;
                    return Ok(expected);
                };
                self.demand_eq(at, expected, output)?;
                let n = idx(self.ty.list_len(inputs));
                let fits = match rest {
                    Some(r) => idx(r) <= pats.len() && pats.len() <= n,
                    None => pats.len() == n,
                };
                if !fits {
                    let expected_n = self.ty.list_len(inputs);
                    let got = crate::table_index(pats.len())?;
                    self.diag(DiagCode::PatternArity, at, About::Count { expected: expected_n, got, found: Some(output) });
                    let errs = self.err_list(pats.len())?;
                    self.push_sub_pats(pats, None, errs, mode)?;
                    return Ok(expected);
                }
                let (adt, fields) = self.pattern_shape(p, output, adt_key, variant, rest.is_some())?;
                if fields.len() != n {
                    return Err(CheckError::Malformed(Malformed::Pat(p)).into());
                }
                // Tuple syntax resolves the constructor in the value namespace. Its
                // visibility is bounded by every field, including those skipped by `..`.
                if adt.kind == AdtKind::Struct {
                    for field in fields {
                        if !self.reads.member_visible(adt_key, field.name)? {
                            self.diag(DiagCode::PrivateField, at, About::found_named(output, field.name));
                        }
                    }
                }
                self.push_sub_pats(pats, rest, inputs, mode)?;
                Ok(expected)
            }
            Pat::Struct { path, fields, rest } => {
                let fps = self.body.field_pat_list(fields)?;
                let Some((adt_key, variant, args)) =
                    self.struct_path(at, path, crate::machine::Expectation::HasType(expected))?
                else {
                    for fp in fps.iter().rev() {
                        self.push_pat(fp.pat, self.common.err, mode)?;
                    }
                    return Ok(expected);
                };
                let adt_ty = self.mk(TyView::Adt(adt_key, args))?;
                self.demand_eq(at, expected, adt_ty)?;
                let (adt, declared) = self.pattern_shape(p, adt_ty, adt_key, variant, rest)?;
                let (fp_set, duplicate) = FieldNameSet::with_duplicate(fps, self.alloc);
                if let Some(name) = duplicate {
                    self.diag(DiagCode::NoSuchFieldPat, at, About::found_named(adt_ty, name));
                }
                let mut tys = crate::scratch_vec::<Ty>(self.alloc);
                for fp in fps {
                    let field_ty = match self.find_adt_field(adt_key, variant, declared, fp.name)?.and_then(|i| declared.get(idx(i))) {
                        Some(d) => {
                            if adt.kind != AdtKind::Enum && !self.reads.member_visible(adt_key, d.name)? {
                                self.diag(DiagCode::PrivateField, At::Pat(fp.pat), About::found_named(adt_ty, d.name));
                            }
                            self.lower(adt.types, d.ty, Lower::Args(args), Cause::Pat(fp.pat))?
                        }
                        None => {
                            self.diag(DiagCode::NoSuchFieldPat, At::Pat(fp.pat), About::name(fp.name));
                            self.common.err
                        }
                    };
                    with alloc = self.alloc { tys.try_push(field_ty) }.map_err(|r| table_alloc(r.why))?;
                }
                if adt.kind == AdtKind::Union {
                    // The Reference, "Struct patterns": "A struct pattern used to match a union
                    // must specify exactly one field", and it names no other (E0784).
                    if fps.len() != 1 {
                        let got = crate::table_index(fps.len())?;
                        self.diag(DiagCode::UnionPatternFields, at, About::Count { expected: 1, got, found: Some(expected) });
                    }
                } else if !rest {
                    if let Some(missing) = declared.iter().find(|d| !fp_set.contains(d.name)) {
                        self.diag(DiagCode::MissingFieldPats, at, About::found_named(expected, missing.name));
                    }
                }
                for (fp, &t) in fps.iter().zip(tys.iter()).rev() {
                    self.push_pat(fp.pat, t, mode)?;
                }
                Ok(expected)
            }
            Pat::Record { fields, rest } => {
                let fps = self.body.field_pat_list(fields)?;
                let t = self.structurally_resolve(expected, at)?;
                let TyView::Record(schema, field_tys) = self.view(t) else {
                    if !self.is_err(t) {
                        self.diag(DiagCode::Mismatch, at, About::expected(expected));
                    }
                    for fp in fps.iter().rev() {
                        self.push_pat(fp.pat, self.common.err, mode)?;
                    }
                    return Ok(expected);
                };
                let n = self.ty.list_len(field_tys);
                let (fp_set, duplicate) = FieldNameSet::with_duplicate(fps, self.alloc);
                if let Some(name) = duplicate {
                    self.diag(DiagCode::RowLacksViolated, at, About::found_named(t, name));
                }
                let is_open = self.is_open_record(t);
                let explicit_count = match self.record_names(schema) {
                    Some(ns) => crate::table_index(ns.len())?,
                    None => n,
                };
                let mut tys = crate::scratch_vec::<Ty>(self.alloc);
                for fp in fps {
                    let field_ty = match self.record_field_index(schema, fp.name) {
                        Some(idx) if idx < explicit_count && idx < n => self.ty.list_get(field_tys, idx),
                        Some(_) | None => {
                            if let Some((tail_fty, _)) = self.open_record_tail_field(t, fp.name)? {
                                tail_fty
                            } else {
                                self.diag(DiagCode::NoField, At::Pat(fp.pat), About::found_named(t, fp.name));
                                self.common.err
                            }
                        }
                    };
                    with alloc = self.alloc { tys.try_push(field_ty) }.map_err(|r| table_alloc(r.why))?;
                }
                if !rest {
                    let missing = self.record_names(schema).and_then(|names| {
                        names.iter().copied().find(|&nm| !fp_set.contains(nm))
                    });
                    if let Some(nm) = missing {
                        self.diag(DiagCode::MissingFields, at, About::found_named(t, nm));
                    } else if is_open {
                        // Open row `{ a: A, ..R }` has unknown tail fields; destructuring without `..` is non-exhaustive.
                        self.diag(DiagCode::MissingFields, at, About::found_named(t, Name::of("..")));
                    }
                }
                for (fp, &ft) in fps.iter().zip(tys.iter()).rev() {
                    self.push_pat(fp.pat, ft, mode)?;
                }
                Ok(expected)
            }
            Pat::Or { alts } => {
                let pats = self.body.pat_list(alts)?;
                for &alt in pats.iter().rev() {
                    self.push_pat(alt, expected, mode)?;
                }
                Ok(expected)
            }
            Pat::Slice { elems, rest } => {
                // `check_pat_slice`: against `[T; N]` the elements other than `..` number `N`
                // exactly with no `..` and at most `N` with one, which then is `[T; N - k]`;
                // against `[T]`, any number, and the `..` is `[T]`. Each element is `T`.
                let pats = self.body.pat_list(elems)?;
                // After peeling known references, an exact pattern constrains an unknown
                // scrutinee to [T; k]. This supplies the target in `let [a, b] = v.try_into()?`.
                // A rest pattern leaves the length open.
                if rest.is_none() && self.is_ty_var(expected) {
                    let elem = self.fresh()?;
                    let len = self.len_value(u64::from(elems.len))?;
                    let array = self.mk(TyView::Array(elem, len))?;
                    self.demand_eq(at, expected, array)?;
                }
                let t = self.structurally_resolve(expected, at)?;
                let fixed = slice_fixed_count(p, elems.len, rest)?;
                let (elem, rest_ty) = if let TyView::Array(e, len) = self.view(t) {
                    // A length that is no value yet (a variable, a parameter): without `..` the
                    // array must be `[T; k]`, so the length is unified with the count (E0308
                    // when it cannot be, as for a parameter); with `..`, E0730.
                    match (self.len_of(len), rest) {
                        (Some(n), _) if (rest.is_some() && fixed <= n) || fixed == n => {
                            let rest_len = self.len_value(n - fixed)?;
                            (e, self.mk(TyView::Array(e, rest_len))?)
                        }
                        (None, None) => {
                            let count = self.len_value(fixed)?;
                            if !self.unify(len, count)? {
                                self.diag(DiagCode::Mismatch, at, About::expected(expected));
                            }
                            (e, self.common.err)
                        }
                        (None, Some(_)) => {
                            self.diag(DiagCode::ArrayLenUnknown, at, About::found(t));
                            (e, self.common.err)
                        }
                        (Some(_), _) => {
                            self.diag(DiagCode::PatternArity, at, About::found(t));
                            (e, self.common.err)
                        }
                    }
                } else if let TyView::Slice(e) = self.view(t) {
                    (e, t)
                } else if self.is_err(t) {
                    (t, t)
                } else {
                    self.diag(DiagCode::Mismatch, at, About::expected(expected));
                    (self.common.err, self.common.err)
                };
                for (i, &sp) in pats.iter().enumerate().rev() {
                    let ty = if rest.is_some_and(|r| idx(r) == i) { rest_ty } else { elem };
                    self.push_pat(sp, ty, mode)?;
                }
                Ok(expected)
            }
            Pat::Range { lo, hi, inclusive: _ } => {
                // `check_pat_range` (the Reference, "Range patterns"): each end is typed alone
                // (a literal, a negated literal or a path to a constant), must be an integer, a
                // float or a `char` (E0029), and its type is the expected type (both ends one
                // type). `lo <= hi` is a constant's check, made where the pattern is lowered.
                for end in [lo, hi].into_iter().flatten() {
                    let endpoint = self.body.pat(end)?;
                    let end_ty = match endpoint {
                        Pat::Lit(l) | Pat::NegLit(l) => self.lit_ty(l, crate::machine::Expectation::None, At::Pat(end))?,
                        Pat::Path(path) => {
                            let ty = self.value_path(At::Pat(end), Cause::Pat(end), path)?;
                            if matches!(self.defs.last(), Some((site, Def::Static(..))) if *site == At::Pat(end)) {
                                self.diag(DiagCode::NotAValue, At::Pat(end), About::found(ty));
                            }
                            ty
                        }
                        Pat::Missing | Pat::Wild | Pat::Bind { .. } | Pat::Tuple { .. } | Pat::Ref { .. }
                        | Pat::TupleStruct { .. } | Pat::Struct { .. } | Pat::Record { .. } | Pat::Or { .. }
                        | Pat::Slice { .. } | Pat::Range { .. } | Pat::Regex { .. } => {
                            return Err(crate::error::CheckError::Malformed(crate::error::Malformed::Pat(end)).into());
                        }
                    };
                    let r = self.try_structurally_resolve(end_ty)?;
                    let numeric = matches!(
                        self.view(r),
                        TyView::Int(_) | TyView::Uint(_) | TyView::Float(_) | TyView::Char | TyView::Error | TyView::Infer(_)
                    );
                    if !numeric {
                        self.diag(DiagCode::RangePatType, At::Pat(end), About::found(r));
                        *self.pat_ty.get_mut(end.ix()).ok_or(CheckError::Malformed(Malformed::Pat(end)))? = self.common.err;
                        continue;
                    }
                    if self.demand_eq(At::Pat(end), expected, end_ty)? && matches!(endpoint, Pat::NegLit(_)) {
                        self.check_negative_pattern(end, end_ty)?;
                    }
                    *self.pat_ty.get_mut(end.ix()).ok_or(CheckError::Malformed(Malformed::Pat(end)))? = expected;
                }
                Ok(expected)
            }
            #[cfg(not(feature = "regex"))]
            Pat::Regex { .. } => {
                self.diag(
                    DiagCode::InvalidRegexPattern,
                    at,
                    About::Rule { rule: "pat.regex", says: "regex patterns require the `regex` feature" },
                );
                Ok(expected)
            }
            #[cfg(feature = "regex")]
            Pat::Regex { first, len } => {
                // `re"..."` matches `&str` (including nested refs `&mut str`/`&&str`) or bare `str`.
                let (cur, _) = self.peel_pattern_refs(p, expected, mode)?;
                if !matches!(self.view(cur), TyView::Str) {
                    let ref_str = self.mk(TyView::Ref(Mutbl::Not, self.common.str_))?;
                    self.demand_eq(at, expected, ref_str)?;
                }
                // Validate every `re"..."` pattern at its own pattern site (covers guarded arms,
                // arms after `_`, `if let`, `let ... else`, and nested patterns).
                let pattern = self.body.regex_text_at(first, len)?;
                if let Err(err) = crate::regex_dfa::check_regex_match(
                    &[crate::regex_dfa::RegexArm { pattern }],
                    true,
                    crate::regex_dfa::RegexDfaLimits::SHIPPED,
                    self.alloc,
                ) {
                    let says = match err.kind {
                        crate::regex_dfa::RegexDfaErrorKind::Parse { .. } => {
                            "invalid or non-regular `re\"...\"` pattern (backreferences and lookaround are not regular)"
                        }
                        crate::regex_dfa::RegexDfaErrorKind::UnsupportedAnchor { .. } => {
                            "unsupported anchor in full-string `re\"...\"` pattern"
                        }
                        crate::regex_dfa::RegexDfaErrorKind::NfaStateBudgetExceeded { .. } => {
                            "`re\"...\"` pattern exceeded compile-time NFA state budget"
                        }
                        crate::regex_dfa::RegexDfaErrorKind::DfaStateBudgetExceeded { .. } => {
                            "`re\"...\"` pattern exceeded compile-time DFA state budget"
                        }
                        crate::regex_dfa::RegexDfaErrorKind::TooManyMinterms { .. } => {
                            "`re\"...\"` pattern exceeded compile-time character class budget"
                        }
                        crate::regex_dfa::RegexDfaErrorKind::TooManyArms { .. } => {
                            "`re\"...\"` match exceeded maximum arm count"
                        }
                        crate::regex_dfa::RegexDfaErrorKind::Alloc(cause) => return Err(table_alloc(cause).into()),
                    };
                    self.diag(DiagCode::InvalidRegexPattern, at, About::Rule { rule: "pat.regex", says });
                }
                Ok(expected)
            }
        }
    }

    /// The minus belongs to the pattern, not the literal. Check it after
    /// unification so an unsuffixed integer cannot silently become unsigned.
    fn check_negative_pattern(&mut self, p: PatId, ty: Ty) -> Result<(), Stop> {
        let t = self.try_structurally_resolve(ty)?;
        let view = self.view(t);
        if matches!(view, TyView::Infer(Var { kind: VarKind::Int, .. })) {
            // Mirror unary negation for an integer that is still unresolved.
            if let Some(tr) = self.lang(LangItem::Neg)? {
                let args = self.mk_list(&[t])?;
                self.register_trait(tr, args, Cause::Pat(p))?;
            }
        } else if !matches!(view, TyView::Int(_) | TyView::Float(_) | TyView::Infer(_) | TyView::Error) {
            self.diag(DiagCode::UnOp, At::Pat(p), About::found(t));
        }
        Ok(())
    }

    /// All three constructor pattern forms depend on the selected variant's shape.
    /// Only an explicit rest accepts future fields, even when the constructor is unit.
    fn pattern_shape(
        &mut self, p: PatId, ty: Ty, key: ItemKey, variant: u32, rest: bool,
    ) -> Result<(Adt<'w>, &'w [Field]), Stop> {
        let adt = self.reads.adt(key)?.ok_or(CheckError::Malformed(Malformed::NoRecord(Question::Adt(key))))?;
        let v = adt.variants.get(idx(variant)).ok_or(CheckError::Malformed(Malformed::Pat(p)))?;
        // A foreign non-exhaustive tuple struct also hides its constructor.
        let constructor = adt.kind == AdtKind::Struct && matches!(self.body.pat(p)?, Pat::TupleStruct { .. });
        if (!rest || constructor) && self.foreign_non_exhaustive(key, adt.kind, v.key)? {
            self.diag(DiagCode::MissingFieldPats, At::Pat(p), About::found_named(ty, Name::of("..")));
        }
        Ok((adt, adt.checked_fields(v)?))
    }

    /// Never use a partially peeled type as the final binding type or as evidence
    /// that no structural union was found.
    fn peel_pattern_refs(&mut self, p: PatId, mut ty: Ty, mut mode: u32) -> Result<(Ty, u32), Stop> {
        let mut remaining = crate::machine::RECURSION_LIMIT;
        loop {
            let t = self.try_structurally_resolve(ty)?;
            let TyView::Ref(m, inner) = self.view(t) else { return Ok((t, mode)) };
            if remaining == 0 {
                self.diag(DiagCode::RecursionLimit, At::Pat(p), About::found(t));
                return Ok((self.common.err, mode));
            }
            remaining -= 1;
            mode = peeled_mode(mode, m);
            ty = inner;
        }
    }

    /// The bindings of the alternatives of `Pat::Or` `p` agree (the Reference, "Patterns",
    /// "Or-patterns", static semantics: `p | q` is ill-formed if "the same set of bindings are
    /// not introduced in `p` and `q`, or the type of any two bindings with the same name in `p`
    /// and `q` do not unify with respect to types or binding modes"; rustc checks the names in
    /// resolve, `check_consistent_bindings`, and here they are checked where the patterns are):
    /// - a name one alternative binds and another does not is E0408 at the alternative that
    ///   lacks it (once per name and alternative). Without it the arm's body reads a local
    ///   the matched alternative never wrote;
    /// - a name bound with another annotation (`ref`, `ref mut`, `mut`, as written) than in the
    ///   first alternative is E0409 at that binding;
    /// - a name's type in each alternative is the first's (E0308 when they differ, and
    ///   inference across `(Err(e), _) | (_, Err(e))`).
    ///
    /// Nested or-patterns check themselves; here each contributes every name any of its
    /// alternatives binds.
    fn unify_or_bindings(&mut self, p: PatId) -> Result<(), Stop> {
        let Pat::Or { alts } = self.body.pat(p)? else {
            return Ok(());
        };
        let pats = self.body.pat_list(alts)?;
        let Some((&first, rest)) = pats.split_first() else {
            return Ok(());
        };
        if rest.is_empty() {
            return Ok(());
        }
        let mut first_binds = blaze_hash::IndexMap::new_in(self.alloc);
        self.or_alt_bindings(first, &mut first_binds)?;
        let mut alt_binds = blaze_hash::IndexMap::new_in(self.alloc);
        // The names reported missing from the first alternative, each once.
        let mut missing_first = blaze_hash::HashSet::new_in(self.alloc);
        for &alt in rest {
            alt_binds.clear();
            self.or_alt_bindings(alt, &mut alt_binds)?;
            for b in first_binds.values().copied() {
                let Some(&a) = alt_binds.get(&b.name) else {
                    self.diag(DiagCode::OrPatternUnbound, At::Pat(alt), About::name(b.name));
                    continue;
                };
                if a.ann != b.ann {
                    self.diag(DiagCode::OrPatternBindingMode, At::Pat(a.pat), About::name(b.name));
                }
                let &first_ty = self.local_ty.get(b.pat.ix()).ok_or(CheckError::Malformed(Malformed::Pat(b.pat)))?;
                let &alt_ty = self.local_ty.get(a.pat.ix()).ok_or(CheckError::Malformed(Malformed::Pat(a.pat)))?;
                self.demand_eq(At::Pat(a.pat), first_ty, alt_ty)?;
            }
            for a in alt_binds.values().copied() {
                if !first_binds.contains_key(&a.name) && missing_first.insert(a.name) {
                    self.diag(DiagCode::OrPatternUnbound, At::Pat(first), About::name(a.name));
                }
            }
        }
        Ok(())
    }

    /// A binding with a subpattern removes a tag only if it accepts every payload.
    /// A constructor written with braces or parentheses could be an enum variant.
    pub(super) fn irrefutable_payload(&mut self, root: PatId, steps: &mut usize) -> Result<bool, Stop> {
        if matches!(self.body.pat(root)?, Pat::Wild | Pat::Bind { ty: None, sub: None, .. }) {
            return Ok(true);
        }
        let mut matrix_supported = true;
        let mut needs_index = false;
        let covered = self.fold_pattern(root, |m, p, pat| match pat {
            Pat::Wild | Pat::Bind { ty: None, .. } | Pat::Tuple { .. } | Pat::Record { .. }
            | Pat::Ref { .. } | Pat::Range { lo: None, hi: None, .. } => Ok(true),
            Pat::Bind { ty: Some(_), .. } => {
                needs_index = true;
                Ok(m.indexed_union_pat(p, None)?.is_none())
            }
            Pat::Path(_) | Pat::Struct { .. } | Pat::TupleStruct { .. } => {
                needs_index = true;
                let ty = m.checked_pat_ty(p)?;
                let resolved = m.try_structurally_resolve(ty)?;
                let TyView::Adt(key, _) = m.view(resolved) else { return Ok(false) };
                let adt = m.reads.adt(key)?.ok_or(CheckError::Malformed(Malformed::NoRecord(Question::Adt(key))))?;
                let [variant] = adt.variants else { return Ok(false) };
                match adt.kind {
                    AdtKind::Struct => {}
                    AdtKind::Enum => {
                        if m.reads.attrs(key)?.0 & TypeAttrs::NON_EXHAUSTIVE != 0 {
                            return Ok(false);
                        }
                    }
                    AdtKind::Union => return Ok(false),
                }
                if matches!(pat, Pat::Path(_)) {
                    let def = m.indexed_pat_def(p)?;
                    return Ok(matches!(def, Some(Def::Ctor { adt, variant: 0, kind: CtorKind::Unit }) if adt == key)
                        && adt.checked_fields(variant)?.is_empty());
                }
                Ok(true)
            }
            Pat::Or { .. } | Pat::Lit(_) | Pat::NegLit(_) => Ok(false),
            Pat::Slice { elems, rest } => {
                let ty = m.checked_pat_ty(p)?;
                let resolved = m.try_structurally_resolve(ty)?;
                let fixed = slice_fixed_count(p, elems.len, rest)?;
                if matches!(m.view(resolved), TyView::Slice(_)) {
                    return Ok(fixed == 0 && rest.is_some());
                }
                let TyView::Array(_, len) = m.view(resolved) else { return Ok(false) };
                let Some(n) = m.len_of(len) else { return Ok(false) };
                Ok((rest.is_some() && fixed <= n) || fixed == n)
            }
            Pat::Range { lo, hi, .. } => {
                // Bounds are typed separately, outside the payload fold. The matrix
                // needs their resolved definitions to evaluate named constants.
                for bound in [lo, hi].into_iter().flatten() {
                    needs_index |= !matches!(m.body.pat(bound)?, Pat::Lit(_) | Pat::NegLit(_));
                }
                Ok(false)
            }
            Pat::Missing | Pat::Regex { .. } => {
                matrix_supported = false;
                Ok(false)
            }
        })?;
        if covered || !matrix_supported {
            return Ok(covered);
        }
        // A failed syntactic proof leaves coverage undecided. Even one constructor
        // can exhaust an enum when all its siblings have uninhabited fields.
        self.payload_covers_type(root, needs_index, steps)
    }

    /// Every binding of the pattern `alt` into `out`, each name once (its first binding),
    /// through nested or-patterns' every alternative.
    fn or_alt_bindings(
        &mut self,
        alt: PatId,
        out: &mut blaze_hash::IndexMap<Name, OrBinding, Alloc<'a>>,
    ) -> Result<(), Stop> {
        self.fold_pattern(alt, |_, pat, node| {
            if let Pat::Bind { ann, name, .. } = node {
                if !out.contains_key(&name) {
                    out.insert(name, OrBinding { name, ann, pat });
                }
            }
            Ok(true)
        })?;
        Ok(())
    }

    /// Combine each node's initial result with its children by disjunction for
    /// or-patterns and conjunction otherwise. Visit every binding, even in
    /// redundant alternatives. A longer walk than the pattern table is malformed.
    fn fold_pattern(
        &mut self,
        root: PatId,
        mut initial: impl FnMut(&mut Self, PatId, Pat) -> Result<bool, Stop>,
    ) -> Result<bool, Stop> {
        struct Parent {
            base: usize,
            any: bool,
            result: bool,
        }
        let mut parents = crate::scratch_vec::<Parent>(self.alloc);
        let mut work = crate::scratch_vec::<PatId>(self.alloc);
        with alloc = self.alloc { work.try_push(root) }.map_err(|r| table_alloc(r.why))?;
        let mut steps = 0usize;
        while let Some(cur) = work.pop() {
            if steps >= self.body.pats.len() {
                return Err(CheckError::Malformed(Malformed::Pat(cur)).into());
            }
            steps += 1;
            let room = self.body.pats.len().saturating_sub(steps).saturating_sub(work.len());
            let admit = |count: usize| {
                if count > room { Err(CheckError::Malformed(Malformed::Pat(cur))) } else { Ok(()) }
            };
            let pat = self.body.pat(cur)?;
            let mut result = initial(self, cur, pat)?;
            let base = work.len();
            match pat {
                Pat::Bind { sub, .. } => {
                    if let Some(sub) = sub {
                        admit(1)?;
                        with alloc = self.alloc { work.try_push(sub) }.map_err(|r| table_alloc(r.why))?;
                    }
                }
                Pat::Ref { inner, .. } => {
                    admit(1)?;
                    with alloc = self.alloc { work.try_push(inner) }.map_err(|r| table_alloc(r.why))?;
                }
                Pat::Tuple { elems, .. } | Pat::TupleStruct { elems, .. } | Pat::Slice { elems, .. } | Pat::Or { alts: elems } => {
                    let children = self.body.pat_list(elems)?;
                    admit(children.len())?;
                    with alloc = self.alloc { work.try_extend_from_slice(children) }.map_err(table_alloc)?;
                }
                Pat::Struct { fields, .. } | Pat::Record { fields, .. } => {
                    let children = self.body.field_pat_list(fields)?;
                    admit(children.len())?;
                    for fp in children {
                        with alloc = self.alloc { work.try_push(fp.pat) }.map_err(|r| table_alloc(r.why))?;
                    }
                }
                Pat::Missing | Pat::Wild | Pat::Lit(_) | Pat::NegLit(_) | Pat::Path(_) | Pat::Range { .. } | Pat::Regex { .. } => {}
            }
            if work.len() > base {
                let parent = Parent { base, any: matches!(pat, Pat::Or { .. }), result };
                with alloc = self.alloc { parents.try_push(parent) }.map_err(|r| table_alloc(r.why))?;
                continue;
            }
            // Finish every parent whose last child has just returned.
            loop {
                let Some(parent) = parents.last_mut() else { return Ok(result) };
                parent.result = if parent.any { parent.result || result } else { parent.result && result };
                if work.len() > parent.base {
                    break;
                }
                result = parent.result;
                let _ = parents.pop();
            }
        }
        Err(CheckError::Malformed(Malformed::Pat(root)).into())
    }

    /// Pushes `pats` against the element types `tys`, `..` at `rest` skipping the middle
    /// (`check_pat_tuple`'s and `check_pat_tuple_struct`'s index mapping).
    fn push_sub_pats(
        &mut self, pats: &[PatId], rest: Option<u32>, tys: TyList, mode: u32,
    ) -> Result<(), Stop> {
        let n = self.ty.list_len(tys);
        let count = crate::table_index(pats.len())?;
        for (i, &sp) in (0..count).zip(pats.iter()).rev() {
            let at = match rest {
                Some(r) if i >= r => n.checked_sub(count - i).ok_or(CheckError::Malformed(Malformed::Pat(sp)))?,
                Some(_) | None => i,
            };
            if at >= n {
                return Err(CheckError::Malformed(Malformed::Pat(sp)).into());
            }
            self.push_pat(sp, self.ty.list_get(tys, at), mode)?;
        }
        Ok(())
    }
}
