//! F6 Comptime Type-Level Normalization -> `blaze-code-db::nbe` (`blaze-typeck::rules::nbe_norm`).
//!
//! Wires comptime type-level normalization and unification queries in `blaze-typeck` directly into
//! [`blaze_code_db::nbe::NbeEngine`] so beta-, eta-, and alpha-equivalent comptime types and const
//! expressions (e.g. `[u32; (λx. x + 1) 41]` vs `[u32; 42]`, `Π(x: u32). [u8; x]` vs
//! `Π(y: u32). [u8; y]`, `{ b: i64, a: bool }` vs `{ a: bool, b: i64 }`) normalize to bit-identical
//! canonical [`NormalTerm`]s and [`SemanticItemId`]s and unify deterministically.
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, zero stored allocators
//! (`BrandedAlloc` / `LinearGuard`), zero `core::fmt`, zero `as` casts, strictly bounded by
//! [`NbeLimits`] (Rule 18).

#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_code_db::nbe::{
    FieldTag, NbeArena, NbeEngine, NbeError, NbeLimits, NbeTerm, NbeTermField, NormalTerm, TermId,
};
use blaze_code_db::semantic_id::{IntKind, SemanticItemId};
use blaze_own::{Alloc, BrandedAlloc, LinearGuard, UnmanagedVec, with_brand};

use crate::ids::{IntTy, UintTy};
use crate::portable::{PNode, PTy, PTys};

/// Maximum portable type nesting depth lowered into [`NbeArena`] (Rule 18).
const MAX_PTY_LOWER_DEPTH: u32 = 64;

/// Typed error returned by comptime type-level normalization queries.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NbeNormError {
    /// Underlying `blaze-code-db::nbe` engine error (fuel exhausted, depth exceeded, type mismatch,
    /// division by zero, overflow, or allocation failure).
    Nbe(NbeError),
    /// Portable type handle was missing from `PTys`.
    MissingPortableType(PTy),
    /// Portable type node is outside the comptime-normalizable type subset.
    UnsupportedPortableNode(PTy),
    /// Portable type nesting exceeded [`MAX_PTY_LOWER_DEPTH`].
    DepthExceeded,
}

impl From<NbeError> for NbeNormError {
    #[inline]
    fn from(err: NbeError) -> Self {
        Self::Nbe(err)
    }
}

/// Canonical normalized identity of a comptime type or type-level const term.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct NormalizedTypeId {
    semantic_id: SemanticItemId,
    fuel_used: u32,
}

impl NormalizedTypeId {
    /// Deterministic 256-bit BLAKE3 semantic identity of the beta-eta-alpha normal form.
    #[inline]
    pub const fn semantic_id(self) -> SemanticItemId {
        self.semantic_id
    }

    /// NbE evaluation/reification fuel consumed during normalization.
    #[inline]
    pub const fn fuel_used(self) -> u32 {
        self.fuel_used
    }
}

/// Rule-74 proof witness minted when two comptime types or terms unify deterministically under
/// `blaze-code-db::nbe` (both structurally equal normal forms and identical BLAKE3 `SemanticItemId`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct NbeUnifyProof {
    semantic_id: SemanticItemId,
    fuel_used: u32,
}

impl NbeUnifyProof {
    #[inline]
    pub const fn semantic_id(self) -> SemanticItemId {
        self.semantic_id
    }

    #[inline]
    pub const fn fuel_used(self) -> u32 {
        self.fuel_used
    }
}

/// Result of deterministic NbE comptime type unification.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ComptimeUnifyOutcome {
    /// Both sides normalized to structurally identical beta-eta-alpha normal forms.
    Unified(NbeUnifyProof),
    /// Both sides normalized cleanly to distinct canonical types.
    Distinct { lhs_id: SemanticItemId, rhs_id: SemanticItemId },
}

impl ComptimeUnifyOutcome {
    #[inline]
    pub const fn is_unified(self) -> bool {
        matches!(self, ComptimeUnifyOutcome::Unified(_))
    }
}

#[inline]
const fn int_ty_to_kind(ty: IntTy) -> IntKind {
    match ty {
        IntTy::I8 => IntKind::I8,
        IntTy::I16 => IntKind::I16,
        IntTy::I32 => IntKind::I32,
        IntTy::I64 => IntKind::I64,
        IntTy::I128 => IntKind::I128,
        IntTy::Isize => IntKind::Isize,
    }
}

#[inline]
const fn uint_ty_to_kind(ty: UintTy) -> IntKind {
    match ty {
        UintTy::U8 => IntKind::U8,
        UintTy::U16 => IntKind::U16,
        UintTy::U32 => IntKind::U32,
        UintTy::U64 => IntKind::U64,
        UintTy::U128 => IntKind::U128,
        UintTy::Usize => IntKind::Usize,
    }
}

/// Writes a 64-bit hash into a fixed 16-byte lowercase ASCII hex label for structural record
/// field interning without `core::fmt` or heap allocation.
fn format_hex_u64(val: u64) -> [u8; 16] {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut buf = [b'0'; 16];
    let mut i = 0usize;
    while i < 16 {
        let shift = (15 - i) * 4;
        let nibble = usize::from(u8::try_from((val >> shift) & 0xF).unwrap_or(0));
        buf[i] = HEX[nibble];
        i += 1;
    }
    buf
}

#[derive(Clone, Copy)]
enum LowerOp {
    Eval(PTy, u32),
    FinishTuple(usize),
    FinishArray,
    FinishRecord { tag_start: usize, count: usize },
    FinishFnPtr(usize),
}

/// Lowers a `blaze-typeck` portable type [`PTy`] into an [`NbeArena`] type-level [`TermId`].
pub fn lower_pty_to_nbe<'id, A: Allocator>(
    tys: PTys<'_>,
    root: PTy,
    arena: &mut NbeArena<'id>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<TermId, NbeNormError> {
    let mut ops = LinearGuard::new(UnmanagedVec::<LowerOp>::new(), |v| v.free(alloc));
    let mut vals = LinearGuard::new(UnmanagedVec::<TermId>::new(), |v| v.free(alloc));
    let mut tags = LinearGuard::new(UnmanagedVec::<FieldTag>::new(), |v| v.free(alloc));
    let mut nbe_fields = LinearGuard::new(UnmanagedVec::<NbeTermField>::new(), |v| v.free(alloc));

    ops.try_push(alloc, LowerOp::Eval(root, 0)).map_err(|_| NbeError::AllocFailure)?;

    while let Some(op) = ops.pop() {
        match op {
            LowerOp::Eval(ty, depth) => {
                if depth >= MAX_PTY_LOWER_DEPTH {
                    return Err(NbeNormError::DepthExceeded);
                }
                let next_depth = depth.checked_add(1).ok_or(NbeNormError::DepthExceeded)?;
                let node = tys.get(ty).copied().ok_or(NbeNormError::MissingPortableType(ty))?;
                match node {
                    PNode::Bool => {
                        let t = arena.add_term(NbeTerm::TyBool, alloc)?;
                        vals.try_push(alloc, t).map_err(|_| NbeError::AllocFailure)?;
                    }
                    PNode::Int(k) => {
                        let t = arena.add_term(NbeTerm::TyInt(int_ty_to_kind(k)), alloc)?;
                        vals.try_push(alloc, t).map_err(|_| NbeError::AllocFailure)?;
                    }
                    PNode::Uint(k) => {
                        let t = arena.add_term(NbeTerm::TyInt(uint_ty_to_kind(k)), alloc)?;
                        vals.try_push(alloc, t).map_err(|_| NbeError::AllocFailure)?;
                    }
                    PNode::Tuple(list) => {
                        let elems =
                            tys.list(list).map_err(|_| NbeNormError::MissingPortableType(ty))?;
                        if elems.is_empty() {
                            let t = arena.add_term(NbeTerm::TyUnit, alloc)?;
                            vals.try_push(alloc, t).map_err(|_| NbeError::AllocFailure)?;
                        } else {
                            ops.try_push(alloc, LowerOp::FinishTuple(elems.len()))
                                .map_err(|_| NbeError::AllocFailure)?;
                            for &elem in elems.iter().rev() {
                                ops.try_push(alloc, LowerOp::Eval(elem, next_depth))
                                    .map_err(|_| NbeError::AllocFailure)?;
                            }
                        }
                    }
                    PNode::Array(elem, len) => {
                        ops.try_push(alloc, LowerOp::FinishArray)
                            .map_err(|_| NbeError::AllocFailure)?;
                        ops.try_push(alloc, LowerOp::Eval(len, next_depth))
                            .map_err(|_| NbeError::AllocFailure)?;
                        ops.try_push(alloc, LowerOp::Eval(elem, next_depth))
                            .map_err(|_| NbeError::AllocFailure)?;
                    }
                    PNode::Record(schema, fields) => {
                        let field_tys =
                            tys.list(fields).map_err(|_| NbeNormError::MissingPortableType(ty))?;
                        let names_opt = tys.record_names(schema);
                        let tag_start = tags.len();
                        for (idx, &_fty) in field_tys.iter().enumerate() {
                            let hash_val = match names_opt.and_then(|ns| ns.get(idx).copied()) {
                                Some(name) => name.0,
                                None => u64::try_from(idx).unwrap_or(u64::MAX),
                            };
                            let hex = format_hex_u64(hash_val);
                            let label_str =
                                core::str::from_utf8(&hex).map_err(|_| NbeError::InvalidUtf8)?;
                            let tag = arena.intern_field(label_str, alloc)?;
                            tags.try_push(alloc, tag).map_err(|_| NbeError::AllocFailure)?;
                        }
                        ops.try_push(
                            alloc,
                            LowerOp::FinishRecord { tag_start, count: field_tys.len() },
                        )
                        .map_err(|_| NbeError::AllocFailure)?;
                        for &fty in field_tys.iter().rev() {
                            ops.try_push(alloc, LowerOp::Eval(fty, next_depth))
                                .map_err(|_| NbeError::AllocFailure)?;
                        }
                    }
                    PNode::ConstValue { ty: val_ty, bits } => {
                        let t = match tys.get(val_ty).copied() {
                            Some(PNode::Bool) => arena.add_term(NbeTerm::Bool(bits != 0), alloc)?,
                            Some(PNode::Int(_) | PNode::Uint(_)) => {
                                let signed = i64::try_from(bits).unwrap_or(i64::MAX);
                                arena.add_term(NbeTerm::Int(signed), alloc)?
                            }
                            _ => return Err(NbeNormError::UnsupportedPortableNode(ty)),
                        };
                        vals.try_push(alloc, t).map_err(|_| NbeError::AllocFailure)?;
                    }
                    PNode::Param(idx) | PNode::ConstParam(idx) => {
                        let t = arena.add_term(NbeTerm::Var(idx), alloc)?;
                        vals.try_push(alloc, t).map_err(|_| NbeError::AllocFailure)?;
                    }
                    PNode::FnPtr(sig_list, _) => {
                        let items =
                            tys.list(sig_list).map_err(|_| NbeNormError::MissingPortableType(ty))?;
                        let Some((&out_ty, in_tys)) = items.split_last() else {
                            return Err(NbeNormError::MissingPortableType(ty));
                        };
                        ops.try_push(alloc, LowerOp::FinishFnPtr(in_tys.len()))
                            .map_err(|_| NbeError::AllocFailure)?;
                        for &dom_ty in in_tys {
                            ops.try_push(alloc, LowerOp::Eval(dom_ty, next_depth))
                                .map_err(|_| NbeError::AllocFailure)?;
                        }
                        ops.try_push(alloc, LowerOp::Eval(out_ty, next_depth))
                            .map_err(|_| NbeError::AllocFailure)?;
                    }
                    _ => return Err(NbeNormError::UnsupportedPortableNode(ty)),
                }
            }
            LowerOp::FinishTuple(count) => {
                let start = vals.len().checked_sub(count).ok_or(NbeNormError::DepthExceeded)?;
                let slice = vals.as_slice().get(start..).ok_or(NbeNormError::DepthExceeded)?;
                let t = arena.ty_level_tuple(slice, alloc)?;
                vals.truncate(start);
                vals.try_push(alloc, t).map_err(|_| NbeError::AllocFailure)?;
            }
            LowerOp::FinishArray => {
                let l = vals.pop().ok_or(NbeNormError::DepthExceeded)?;
                let e = vals.pop().ok_or(NbeNormError::DepthExceeded)?;
                let t = arena.add_term(NbeTerm::TyArray { elem: e, len: l }, alloc)?;
                vals.try_push(alloc, t).map_err(|_| NbeError::AllocFailure)?;
            }
            LowerOp::FinishRecord { tag_start, count } => {
                let val_start = vals.len().checked_sub(count).ok_or(NbeNormError::DepthExceeded)?;
                let val_slice =
                    vals.as_slice().get(val_start..).ok_or(NbeNormError::DepthExceeded)?;
                let tag_slice = tags
                    .as_slice()
                    .get(tag_start..tag_start.saturating_add(count))
                    .ok_or(NbeNormError::DepthExceeded)?;
                nbe_fields.clear();
                for (&label, &term) in tag_slice.iter().zip(val_slice.iter()) {
                    nbe_fields
                        .try_push(alloc, NbeTermField { label, term })
                        .map_err(|_| NbeError::AllocFailure)?;
                }
                let t = arena.ty_level_record(nbe_fields.as_slice(), alloc)?;
                vals.truncate(val_start);
                tags.truncate(tag_start);
                vals.try_push(alloc, t).map_err(|_| NbeError::AllocFailure)?;
            }
            LowerOp::FinishFnPtr(dom_count) => {
                let total = dom_count.saturating_add(1);
                let start = vals.len().checked_sub(total).ok_or(NbeNormError::DepthExceeded)?;
                let slice = vals.as_slice().get(start..).ok_or(NbeNormError::DepthExceeded)?;
                let Some((&first_cod, doms)) = slice.split_first() else {
                    return Err(NbeNormError::DepthExceeded);
                };
                let mut cod = first_cod;
                for &dom in doms {
                    cod = arena.add_term(NbeTerm::TyPi { domain: dom, codomain_body: cod }, alloc)?;
                }
                vals.truncate(start);
                vals.try_push(alloc, cod).map_err(|_| NbeError::AllocFailure)?;
            }
        }
    }

    vals.pop().ok_or(NbeNormError::DepthExceeded)
}

/// Normalizes two [`NbeTerm`]s inside `arena` through [`NbeEngine`] and unifies them
/// deterministically by checking BOTH structural normal-form equality and canonical BLAKE3
/// [`SemanticItemId`] equality.
pub fn unify_comptime_terms<'id, A: Allocator>(
    arena: &NbeArena<'id>,
    lhs: TermId,
    rhs: TermId,
    limits: NbeLimits,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<ComptimeUnifyOutcome, NbeError> {
    let mut engine = LinearGuard::new(NbeEngine::new(limits), |e: NbeEngine<'id>| e.free(alloc));
    let (norm_lhs, id_lhs) = engine.normalize_to_semantic_id(arena, lhs, alloc)?;
    let fuel_lhs = limits.max_fuel.saturating_sub(engine.fuel_left());
    engine.reset_fuel();
    let (norm_rhs, id_rhs) = engine.normalize_to_semantic_id(arena, rhs, alloc)?;
    let fuel_rhs = limits.max_fuel.saturating_sub(engine.fuel_left());
    let fuel_used = fuel_lhs.saturating_add(fuel_rhs);

    if id_lhs == id_rhs && engine.normal_terms_equal(arena, norm_lhs, norm_rhs)? {
        Ok(ComptimeUnifyOutcome::Unified(NbeUnifyProof { semantic_id: id_lhs, fuel_used }))
    } else {
        Ok(ComptimeUnifyOutcome::Distinct { lhs_id: id_lhs, rhs_id: id_rhs })
    }
}

/// Evaluates and normalizes a comptime type-level array length term (`[T; len_term]`), returning
/// `Ok(Some(n))` when it reduces to a non-negative integer constant `n`, or `Ok(None)` if stuck.
pub fn fold_comptime_array_len<'id, A: Allocator>(
    arena: &NbeArena<'id>,
    len_term: TermId,
    limits: NbeLimits,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<Option<u64>, NbeError> {
    let mut engine = LinearGuard::new(NbeEngine::new(limits), |e: NbeEngine<'id>| e.free(alloc));
    let norm = engine.normalize(arena, len_term, alloc)?;
    match engine.get_normal(norm)? {
        NormalTerm::Int(v) if v >= 0 => Ok(u64::try_from(v).ok()),
        _ => Ok(None),
    }
}

/// Normalizes a single `blaze-typeck` portable type [`PTy`] through `blaze-code-db::nbe` into its
/// canonical [`NormalizedTypeId`].
pub fn normalize_portable_type<'a>(
    tys: PTys<'_>,
    root: PTy,
    limits: NbeLimits,
    alloc: Alloc<'a>,
) -> Result<NormalizedTypeId, NbeNormError> {
    with_brand(|brand| {
        let ba = BrandedAlloc::new(alloc, brand);
        let mut arena = LinearGuard::new(NbeArena::new(), |a: NbeArena<'_>| a.free(&ba));
        let term = lower_pty_to_nbe(tys, root, &mut arena, &ba)?;
        let mut engine = LinearGuard::new(NbeEngine::new(limits), |e: NbeEngine<'_>| e.free(&ba));
        let (_norm, semantic_id) = engine.normalize_to_semantic_id(&arena, term, &ba)?;
        let fuel_used = limits.max_fuel.saturating_sub(engine.fuel_left());
        Ok(NormalizedTypeId { semantic_id, fuel_used })
    })
}

/// Unifies two `blaze-typeck` portable types (potentially from different `PTys` tables) through
/// `blaze-code-db::nbe`, proving deterministic beta-eta-alpha equivalence.
pub fn unify_portable_types<'a>(
    tys_a: PTys<'_>,
    a: PTy,
    tys_b: PTys<'_>,
    b: PTy,
    limits: NbeLimits,
    alloc: Alloc<'a>,
) -> Result<ComptimeUnifyOutcome, NbeNormError> {
    with_brand(|brand| {
        let ba = BrandedAlloc::new(alloc, brand);
        let mut arena = LinearGuard::new(NbeArena::new(), |ar: NbeArena<'_>| ar.free(&ba));
        let term_a = lower_pty_to_nbe(tys_a, a, &mut arena, &ba)?;
        let term_b = lower_pty_to_nbe(tys_b, b, &mut arena, &ba)?;
        Ok(unify_comptime_terms(&arena, term_a, term_b, limits, &ba)?)
    })
}

#[cfg(test)]
mod tests {
    use blaze_code_db::nbe::NbeType;
    use blaze_code_db::semantic_id::BinOp;

    use super::*;
    use crate::ids::{Name, RecordSchema};
    use crate::portable::PortableTys;

    #[test]
    fn nbe_unifies_beta_eta_alpha_equivalent_comptime_types() {
        let h = blaze_own::testing::heap();
        with_brand(|brand| {
            let ba = BrandedAlloc::new(h.alloc(), brand);
            let mut arena = LinearGuard::new(NbeArena::new(), |a: NbeArena<'_>| a.free(&ba));

            // 1. `[u32; (λx: u32. x + 1) 41]` == `[u32; 42]`
            let u32_nbe_ty = arena.add_type(NbeType::Int(IntKind::U32), &ba).expect("ty");
            let v0 = arena.add_term(NbeTerm::Var(0), &ba).expect("v0");
            let one = arena.add_term(NbeTerm::Int(1), &ba).expect("1");
            let add = arena
                .add_term(NbeTerm::BinOp { op: BinOp::Add, lhs: v0, rhs: one }, &ba)
                .expect("add");
            let inc_fn =
                arena.add_term(NbeTerm::Lam { param_ty: u32_nbe_ty, body: add }, &ba).expect("lam");
            let arg_41 = arena.add_term(NbeTerm::Int(41), &ba).expect("41");
            let app_42 = arena.add_term(NbeTerm::App { fun: inc_fn, arg: arg_41 }, &ba).expect("app");
            let lit_42 = arena.add_term(NbeTerm::Int(42), &ba).expect("42");
            let lit_43 = arena.add_term(NbeTerm::Int(43), &ba).expect("43");

            let ty_u32 = arena.add_term(NbeTerm::TyInt(IntKind::U32), &ba).expect("ty_u32");
            let arr_beta =
                arena.add_term(NbeTerm::TyArray { elem: ty_u32, len: app_42 }, &ba).expect("arr1");
            let arr_direct =
                arena.add_term(NbeTerm::TyArray { elem: ty_u32, len: lit_42 }, &ba).expect("arr2");
            let arr_diff =
                arena.add_term(NbeTerm::TyArray { elem: ty_u32, len: lit_43 }, &ba).expect("arr3");

            let unified =
                unify_comptime_terms(&arena, arr_beta, arr_direct, NbeLimits::DEFAULT, &ba)
                    .expect("nbe unify");
            assert!(unified.is_unified(), "beta-equivalent array types must unify");

            let distinct =
                unify_comptime_terms(&arena, arr_beta, arr_diff, NbeLimits::DEFAULT, &ba)
                    .expect("nbe distinct");
            assert!(!distinct.is_unified(), "different array lengths must remain distinct");

            // 2. Comptime array length folding: `(λx. x + 1) 41` -> `Some(42)`.
            let folded = fold_comptime_array_len(&arena, app_42, NbeLimits::DEFAULT, &ba)
                .expect("fold len");
            assert_eq!(folded, Some(42));

            // 3. Structural record types unify regardless of field declaration order.
            let fa = arena.intern_field("a", &ba).expect("a");
            let fb = arena.intern_field("b", &ba).expect("b");
            let ty_bool = arena.add_term(NbeTerm::TyBool, &ba).expect("bool");
            let rec_ab = arena
                .ty_level_record(
                    &[
                        NbeTermField { label: fa, term: ty_u32 },
                        NbeTermField { label: fb, term: ty_bool },
                    ],
                    &ba,
                )
                .expect("rec_ab");
            let rec_ba = arena
                .ty_level_record(
                    &[
                        NbeTermField { label: fb, term: ty_bool },
                        NbeTermField { label: fa, term: ty_u32 },
                    ],
                    &ba,
                )
                .expect("rec_ba");
            let rec_unified =
                unify_comptime_terms(&arena, rec_ab, rec_ba, NbeLimits::DEFAULT, &ba)
                    .expect("rec unify");
            assert!(rec_unified.is_unified(), "reordered structural records must unify");
        });
    }

    #[test]
    fn nbe_unifies_portable_types_across_tables() {
        let h = blaze_own::testing::heap();
        let alloc = h.alloc();

        let schema_a = RecordSchema(1);
        let mut tys_a = PortableTys::new_in(alloc);
        let u32_a = tys_a.intern(PNode::Uint(UintTy::U32)).expect("u32");
        let usize_a = tys_a.intern(PNode::Uint(UintTy::Usize)).expect("usize");
        let len_a = tys_a.intern(PNode::ConstValue { ty: usize_a, bits: 16 }).expect("len");
        let arr_a = tys_a.intern(PNode::Array(u32_a, len_a)).expect("arr");
        let bool_a = tys_a.intern(PNode::Bool).expect("bool");
        tys_a
            .register_record_schema(schema_a, &[Name::of("x"), Name::of("flag")])
            .expect("schema_a");
        let list_a = tys_a.intern_list(&[arr_a, bool_a]).expect("list_a");
        let rec_a = tys_a.intern(PNode::Record(schema_a, list_a)).expect("rec_a");

        let schema_b = RecordSchema(2);
        let mut tys_b = PortableTys::new_in(alloc);
        let bool_b = tys_b.intern(PNode::Bool).expect("bool");
        let u32_b = tys_b.intern(PNode::Uint(UintTy::U32)).expect("u32");
        let usize_b = tys_b.intern(PNode::Uint(UintTy::Usize)).expect("usize");
        let len_b = tys_b.intern(PNode::ConstValue { ty: usize_b, bits: 16 }).expect("len");
        let arr_b = tys_b.intern(PNode::Array(u32_b, len_b)).expect("arr");
        tys_b
            .register_record_schema(schema_b, &[Name::of("flag"), Name::of("x")])
            .expect("schema_b");
        let list_b = tys_b.intern_list(&[bool_b, arr_b]).expect("list_b");
        let rec_b = tys_b.intern(PNode::Record(schema_b, list_b)).expect("rec_b");

        let out = unify_portable_types(
            tys_a.view(),
            rec_a,
            tys_b.view(),
            rec_b,
            NbeLimits::DEFAULT,
            alloc,
        )
        .expect("cross-table portable unification");
        assert!(out.is_unified(), "alpha/order-equivalent portable records must unify");
    }
}
