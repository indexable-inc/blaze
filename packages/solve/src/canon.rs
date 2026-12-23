//! Canonical forms: a goal or a response as `u32` words, with
//! its inference variables replaced by canonical variables numbered by first occurrence
//! (rustc_next_trait_solver canonical/canonicalizer.rs, `Canonicalizer`), and the way back
//! (canonical/mod.rs `instantiate_canonical`, `instantiate_and_apply_query_response`).
//!
//! The words are the record key (rules 21, 25): they hold definitions by their portable keys
//! and terms by structure, never an arena handle or an address. A term is written post-order:
//! its children, then a header word (`tag | arity << 8`), then the kind's payload words. A
//! region slot has its own canonical variable whenever the arena can bind regions.

use blaze_hash::{FixedState, Map, MapOpts};
use blaze_own::{Alloc, DropWith, Vec, cap, replace_linear};
use crate::fold::WorkBuffer;
use crate::guarded::{Guarded, guard};

use crate::assembly::{EnvId, Goal, Via};
use crate::error::{Limit, Malformed, SolveError};
use crate::term::{
    AliasKind, Certainty, Constness, Def, FloatTy, FnPtrHeader, GoalSource, IntTy, List, Mutbl, Polarity, Pred, Rigid, Ty, TyKind,
    TypingMode, UintTy, ValTy, Var, VarKind,
};
use crate::tys::{Relate, Tys};

/// The most words one canonical form holds (rule 18).
pub const MAX_WORDS: usize = 1 << 20;

/// The highest variable index a [`Decode`] accepts (rule 18): its slot table's cap, over every
/// form it decodes until `reset` (a certificate's rows share one numbering).
pub const MAX_VARS: u32 = 1 << 22;

// Term tags.
const T_BOOL: u32 = 1;
const T_CHAR: u32 = 2;
const T_INT: u32 = 3;
const T_UINT: u32 = 4;
const T_FLOAT: u32 = 5;
const T_STR: u32 = 6;
const T_NEVER: u32 = 7;
const T_TUPLE: u32 = 8;
const T_REF: u32 = 9;
const T_PTR: u32 = 10;
const T_ARRAY: u32 = 11;
const T_SLICE: u32 = 12;
const T_ADT: u32 = 13;
const T_FOREIGN: u32 = 14;
const T_FNDEF: u32 = 15;
const T_FNPTR: u32 = 16;
const T_CLOSURE: u32 = 17;
const T_DYN: u32 = 18;
const T_ALIAS: u32 = 19;
const T_PARAM: u32 = 20;
const T_PLACEHOLDER: u32 = 21;
const T_BOUND: u32 = 22;
const T_CANON: u32 = 23;
const T_ERROR: u32 = 24;
const T_RE_STATIC: u32 = 25;
const T_RE_ERASED: u32 = 26;
const T_CONST: u32 = 27;
const T_CONST_PARAM: u32 = 28;
const T_EX_TRAIT: u32 = 29;
const T_EX_PROJ: u32 = 30;
const T_EX_AUTO: u32 = 31;
/// A list of the `arity` terms before it (a predicate's argument list).
const T_LIST: u32 = 32;
const T_COROUTINE: u32 = 33;
const T_PAT: u32 = 34;
const T_RECORD: u32 = 35;
const T_UNION: u32 = 36;
const T_RE_BOUND: u32 = 37;
const T_RE_PLACEHOLDER: u32 = 38;
const T_OUT_REF: u32 = 39;
const T_RE_PARAM: u32 = 40;
const T_RE_LATE: u32 = 41;
// When the raw index itself occupies the sort bit, use a separate tag.
const T_WIDE_BOUND: u32 = 42;
const T_WIDE_PLACEHOLDER: u32 = 43;

// Keep the ABI byte stable. The next eleven bits count declared slots,
// followed by a declared-row flag and ten effect bits.
fn fn_word(h: FnPtrHeader, binder: crate::tys::FnBinder) -> u32 {
    let row = binder.effects.map_or(0, |bits| (1 << 19) | (u32::from(bits) << 20));
    u32::from(h.bits()) | (u32::from(binder.bound_vars) << 8) | row
}

fn fn_parts(word: u32) -> Option<(FnPtrHeader, crate::tys::FnBinder)> {
    if word >> 30 != 0 || (word >> 20 != 0 && word & (1 << 19) == 0) {
        return None;
    }
    let [abi, low, high, top] = word.to_le_bytes();
    let binder = crate::tys::FnBinder {
        bound_vars: u16::from_le_bytes([low, high & 7]),
        effects: (high & 8 != 0).then_some(u16::from_le_bytes([high, top]) >> 4),
    };
    Some((FnPtrHeader::from_bits(abi)?, binder))
}

// Predicate tags.
const P_TRAIT: u32 = 64;
const P_PROJ: u32 = 65;
const P_NORM: u32 = 66;
const P_TOUT: u32 = 68;
const P_ROUT: u32 = 69;
const P_WF: u32 = 70;
const P_CE: u32 = 71;
const P_SUB: u32 = 72;
const P_COERCE: u32 = 73;
const P_DYNC: u32 = 74;
const P_HOST: u32 = 75;
const P_CAHT: u32 = 76;
const P_EQ: u32 = 77;
/// `Pred::ConstHolds`: laid out as `P_TRAIT` (the list, the def, a flag word of 0).
const P_HOLDS: u32 = 78;
/// `Pred::ForFields`: container term, `args_after_self` list, header, then the trait def.
const P_FOR_FIELDS: u32 = 79;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum WordKind {
    Term,
    List,
    Predicate,
}

/// One postfix node's wire layout, shared with the congruence table. A predicate
/// with a list operand always takes that operand last.
pub(crate) struct WordNode {
    pub tag: u32,
    pub kind: WordKind,
    pub arity: usize,
    pub payload_len: usize,
    pub list_operand: bool,
    pub ground: bool,
    pub alias: bool,
    pub projection_alias: bool,
    pub projection_predicate: bool,
    pub first_ty_var: bool,
}

pub(crate) fn word_node(words: &[u32]) -> Option<WordNode> {
    let h = *words.first()?;
    let tag = h & 0xff;
    let arity = crate::index(h >> 8);
    let (fixed_arity, payload_len) = match tag {
        T_BOOL | T_CHAR | T_STR | T_NEVER | T_ERROR | T_RE_STATIC | T_RE_ERASED => (Some(0), 0),
        T_INT | T_UINT | T_FLOAT | T_PARAM | T_CONST_PARAM | T_RE_PARAM => (Some(0), 1),
        T_PLACEHOLDER | T_BOUND | T_CANON | T_RE_BOUND | T_RE_PLACEHOLDER => (Some(0), 2),
        T_RE_LATE => (Some(0), 5),
        T_WIDE_BOUND | T_WIDE_PLACEHOLDER => (Some(0), 3),
        T_CONST => (Some(0), if *words.get(1)? == ValTy::ENUM_CODE { 9 } else { 5 }),
        T_REF => (Some(2), 1),
        T_PTR => (Some(1), 1),
        T_ARRAY | T_OUT_REF => (Some(2), 0),
        T_SLICE | P_WF | P_CE => (Some(1), 0),
        T_FOREIGN | T_EX_AUTO | P_DYNC => (Some(0), 4),
        T_TUPLE | T_UNION | T_LIST => (None, 0),
        T_PAT | T_DYN if arity != 0 => (None, 0),
        T_EX_PROJ if arity != 0 => (None, 4),
        T_ADT | T_FNDEF | T_CLOSURE | T_COROUTINE | T_EX_TRAIT | T_RECORD => (None, 4),
        T_FNPTR if arity != 0 => (None, 1),
        T_ALIAS => (None, 5),
        P_TRAIT | P_HOST | P_HOLDS => (Some(1), 5),
        P_FOR_FIELDS => (Some(2), 4),
        P_PROJ | P_NORM | P_TOUT | P_ROUT | P_SUB | P_COERCE | P_CAHT | P_EQ => (Some(2), 0),
        _ => return None,
    };
    if fixed_arity.is_some_and(|required| arity != required) {
        return None;
    }
    let payload = words.get(1..1 + payload_len)?;
    let first = payload.first().copied();
    let valid = match tag {
        T_INT => IntTy::of_code(first?).is_some(),
        T_UINT => UintTy::of_code(first?).is_some(),
        T_FLOAT => FLOATS.get(crate::index(first?)).is_some(),
        T_REF | T_PTR => first? <= 1,
        T_WIDE_BOUND | T_WIDE_PLACEHOLDER => *payload.get(1)? >= crate::term::CONST_SLOT && *payload.get(2)? <= 1,
        T_FNPTR => fn_parts(first?).is_some(),
        T_ALIAS => ALIASES.get(crate::index(first? >> 1)).is_some(),
        T_CANON => first? <= MAX_VARS && *payload.get(1)? <= var_kind_word(VarKind::Const),
        T_CONST => first? == ValTy::ENUM_CODE || ValTy::from_code(first?).is_some(),
        P_TRAIT | P_HOST => *payload.get(4)? <= 1,
        P_HOLDS => *payload.get(4)? == 0,
        _ => true,
    };
    if !valid {
        return None;
    }
    Some(WordNode {
        tag,
        kind: if tag == T_LIST {
            WordKind::List
        } else if tag >= P_TRAIT {
            WordKind::Predicate
        } else {
            WordKind::Term
        },
        arity,
        payload_len,
        list_operand: matches!(tag, P_TRAIT | P_HOST | P_HOLDS | P_FOR_FIELDS),
        ground: !matches!(
            tag,
            T_PARAM | T_CONST_PARAM | T_PLACEHOLDER | T_BOUND | T_CANON | T_RE_BOUND
                | T_WIDE_BOUND | T_WIDE_PLACEHOLDER | T_RE_PLACEHOLDER | T_RE_PARAM | T_RE_LATE | T_RE_ERASED | T_ERROR | T_CLOSURE | T_COROUTINE
        ),
        alias: tag == T_ALIAS,
        projection_alias: tag == T_ALIAS && first? == AliasKind::Projection.code() << 1,
        projection_predicate: matches!(tag, P_PROJ | P_NORM),
        first_ty_var: tag == T_CANON && payload == [0, var_kind_word(VarKind::Ty)],
    })
}

fn header(tag: u32, arity: u32) -> u32 {
    tag | (arity << 8)
}

fn push_wide<#[blaze::linear] W: WorkBuffer<u32>>(out: &mut W, value: u128) using alloc: Alloc<'_> {
    let [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p] = value.to_le_bytes();
    out.push(u32::from_le_bytes([a, b, c, d]));
    out.push(u32::from_le_bytes([e, f, g, h]));
    out.push(u32::from_le_bytes([i, j, k, l]));
    out.push(u32::from_le_bytes([m, n, o, p]));
}

fn read_wide(w: &[u32], at: usize) -> Result<u128, SolveError> {
    let Some(&[a, b, c, d, ..]) = w.get(at..) else { return Err(bad_word(at)) };
    Ok(u128::from(a) | (u128::from(b) << 32) | (u128::from(c) << 64) | (u128::from(d) << 96))
}

fn bad_word(at: usize) -> SolveError {
    SolveError::Malformed(Malformed::Canonical { at: u32::try_from(at).unwrap_or(u32::MAX) })
}

fn finish_binding(words: &mut [u32], at: usize) -> Result<&[u32], SolveError> {
    let (len, body) = words.get_mut(at..).and_then(|tail| tail.split_first_mut()).ok_or_else(|| bad_word(at))?;
    *len = crate::error::row(body.len())?;
    Ok(body)
}

fn var_kind_word(k: VarKind) -> u32 {
    match k {
        VarKind::Ty => 0,
        VarKind::Int => 1,
        VarKind::Float => 2,
        VarKind::Region => 3,
        VarKind::Const => 4,
    }
}

fn word_var_kind(w: u32) -> VarKind {
    match w {
        1 => VarKind::Int,
        2 => VarKind::Float,
        3 => VarKind::Region,
        4 => VarKind::Const,
        _ => VarKind::Ty,
    }
}

const FLOATS: [FloatTy; 4] = [FloatTy::F16, FloatTy::F32, FloatTy::F64, FloatTy::F128];
const ALIASES: [AliasKind; 5] = [AliasKind::Projection, AliasKind::Inherent, AliasKind::Opaque, AliasKind::Free, AliasKind::Const];

fn mutbl_word(m: Mutbl) -> u32 {
    match m {
        Mutbl::Not => 0,
        Mutbl::Mut => 1,
    }
}

fn word_mutbl(w: u32) -> Mutbl {
    if w == 0 { Mutbl::Not } else { Mutbl::Mut }
}

/// The canonicalizer's state for one form: the variables met so far, in order.
pub struct Canon<'a> {
    /// Arena variable index -> canonical index (`O(1)` lookup, reused across `clear`).
    vars: Map<u32, u32, FixedState, Alloc<'a>>,
    /// The variables' terms in the arena, by canonical index: the form's original values.
    pub orig: Vec<Ty, Alloc<'a>>,
    work: Guarded<'a, cap::Vec<(Ty, bool)>>,
    pub(crate) max_universe: u32,
}

impl<'a> Canon<'a> {
    pub fn new_in(alloc: Alloc<'a>) -> Canon<'a> {
        Canon {
            vars: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            orig: Vec::new_in(alloc),
            work: guard(cap::Vec::new(), alloc),
            max_universe: 0,
        }
    }

    pub fn clear(&mut self) {
        self.vars.clear();
        self.orig.clear();
        self.work.0.clear();
        self.max_universe = 0;
    }

    #[blaze::max_complexity(O(1))]
    fn var(&mut self, v: Var, t: Ty) -> Result<u32, SolveError> {
        if let Some(&c) = self.vars.get(&v.index) {
            return Ok(c);
        }
        let c = crate::error::row(self.orig.len())?;
        self.vars.try_reserve(1).map_err(SolveError::Allocation)?;
        self.orig.try_reserve(1).map_err(SolveError::Allocation)?;
        let _previous: Option<_> = self.vars.insert(v.index, c);
        self.orig.push(t);
        Ok(c)
    }

    /// Writes `root` (resolved) to `out`.
    pub fn term<T: Tys>(&mut self, tys: &T, out: &mut Vec<u32, Alloc<'_>>, root: Ty) -> Result<(), SolveError> {
        with alloc = *out.allocator() { self.term_into(tys, out, root) }
    }

    pub(crate) fn term_into<T: Tys, #[blaze::linear] W: WorkBuffer<u32>>(
        &mut self, tys: &T, out: &mut W, root: Ty,
    ) -> Result<(), SolveError> using alloc: Alloc<'_> {
        with alloc = self.work.1 {
            self.work.0.try_push((root, false)).map_err(|e| SolveError::Allocation(e.why))?;
        }
        while let Some((t, after)) = self.work.0.pop() {
            // Each pending entry must still emit at least one word, including
            // ancestors whose children have not finished yet.
            if out.len().saturating_add(self.work.0.len()) >= MAX_WORDS {
                self.work.0.clear();
                return Err(SolveError::Limit(Limit::CanonicalSize));
            }
            if after {
                if let Err(e) = emit(tys, out, t) {
                    self.work.0.clear();
                    return Err(e);
                }
                continue;
            }
            let t = tys.shallow_resolve(t);
            let k = tys.kind(t);
            if let TyKind::Infer(v) = k {
                if let Err(err) = out.try_reserve(3) {
                    self.work.0.clear();
                    return Err(SolveError::Allocation(err));
                }
                if v.kind == VarKind::Region && !T::REGIONS_BIND {
                    out.push(header(T_RE_ERASED, 0));
                } else {
                    let c = self.var(v, t).map_err(|err| {
                        self.work.0.clear();
                        err
                    })?;
                    out.push(header(T_CANON, 0));
                    out.push(c);
                    out.push(var_kind_word(v.kind));
                }
            } else {
                if let TyKind::Placeholder(u, _) | TyKind::RePlaceholder(u, _) = k {
                    self.max_universe = self.max_universe.max(u);
                }
                if let TyKind::Canonical(i) = k {
                    self.work.0.clear();
                    return Err(SolveError::Malformed(Malformed::Canonical { at: i }));
                }
                // Even a nullary function has an output term.
                if matches!(k, TyKind::FnPtr(io, _) if io.len == 0) {
                    self.work.0.clear();
                    return Err(bad_word(out.len()));
                }
                let c = crate::term::children(k);
                let width = crate::fold::arity(c);
                let batch = crate::index(width).saturating_add(1);
                if batch > MAX_WORDS - self.work.0.len() - out.len() {
                    self.work.0.clear();
                    return Err(SolveError::Limit(Limit::CanonicalSize));
                }
                with alloc = self.work.1 {
                    if let Err(err) = self.work.0.try_reserve(batch) {
                        self.work.0.clear();
                        return Err(SolveError::Allocation(err));
                    }
                    self.work.0.push((t, true));
                    for i in (0..width).rev() {
                        let child = crate::fold::child(c, i, |l, j| tys.list_get(l, j));
                        self.work.0.push((child, false));
                    }
                }
            }
        }
        if out.len() > MAX_WORDS {
            return Err(SolveError::Limit(Limit::CanonicalSize));
        }
        Ok(())
    }

    /// Writes the list `l` as its terms then a `T_LIST` header.
    fn list<T: Tys, #[blaze::linear] W: WorkBuffer<u32>>(
        &mut self, tys: &T, out: &mut W, l: List,
    ) -> Result<(), SolveError> using alloc: Alloc<'_> {
        for i in 0..l.len {
            self.term_into(tys, out, tys.list_get(l, i))?;
        }
        if out.len() >= MAX_WORDS {
            return Err(SolveError::Limit(Limit::CanonicalSize));
        }
        out.try_reserve(1).map_err(SolveError::Allocation)?;
        out.push(header(T_LIST, l.len));
        Ok(())
    }

    /// Writes the predicate `p`.
    pub fn pred<T: Tys>(&mut self, tys: &T, out: &mut Vec<u32, Alloc<'_>>, p: Pred) -> Result<(), SolveError> {
        with alloc = *out.allocator() { self.pred_into(tys, out, p) }
    }

    pub(crate) fn pred_into<T: Tys, #[blaze::linear] W: WorkBuffer<u32>>(
        &mut self, tys: &T, out: &mut W, p: Pred,
    ) -> Result<(), SolveError> using alloc: Alloc<'_> {
        let two = |c: &mut Canon<'a>, out: &mut W, a: Ty, b: Ty, tag: u32| -> Result<(), SolveError> {
            c.term_into(tys, out, a)?;
            c.term_into(tys, out, b)?;
            out.try_reserve(1).map_err(SolveError::Allocation)?;
            out.push(header(tag, 2));
            Ok(())
        };
        match p {
            Pred::Trait { trait_, args, polarity } => {
                self.list(tys, out, args)?;
                out.try_reserve(6).map_err(SolveError::Allocation)?;
                out.push(header(P_TRAIT, 1));
                push_wide(out, trait_.0);
                out.push(match polarity {
                    Polarity::Positive => 0,
                    Polarity::Negative => 1,
                });
            }
            Pred::HostEffect { trait_, args, constness } => {
                self.list(tys, out, args)?;
                out.try_reserve(6).map_err(SolveError::Allocation)?;
                out.push(header(P_HOST, 1));
                push_wide(out, trait_.0);
                out.push(match constness {
                    Constness::Const => 0,
                    Constness::Maybe => 1,
                });
            }
            Pred::ConstHolds { cond, args } => {
                self.list(tys, out, args)?;
                out.try_reserve(6).map_err(SolveError::Allocation)?;
                out.push(header(P_HOLDS, 1));
                push_wide(out, cond.0);
                out.push(0);
            }
            Pred::ForFields { container, trait_, args_after_self } => {
                self.term_into(tys, out, container)?;
                self.list(tys, out, args_after_self)?;
                out.try_reserve(5).map_err(SolveError::Allocation)?;
                out.push(header(P_FOR_FIELDS, 2));
                push_wide(out, trait_.0);
            }
            Pred::Projection { alias, term } => two(self, out, alias, term, P_PROJ)?,
            Pred::NormalizesTo { alias, term } => two(self, out, alias, term, P_NORM)?,
            Pred::TypeOutlives { ty, region } => two(self, out, ty, region, P_TOUT)?,
            Pred::RegionOutlives { a, b } => two(self, out, a, b, P_ROUT)?,
            Pred::Subtype { a, b } => two(self, out, a, b, P_SUB)?,
            Pred::Coerce { a, b } => two(self, out, a, b, P_COERCE)?,
            Pred::ConstArgHasType { ct, ty } => two(self, out, ct, ty, P_CAHT)?,
            Pred::Eq { a, b } => two(self, out, a, b, P_EQ)?,
            Pred::WellFormed(t) => {
                self.term_into(tys, out, t)?;
                out.try_reserve(1).map_err(SolveError::Allocation)?;
                out.push(header(P_WF, 1));
            }
            Pred::ConstEvaluatable(t) => {
                self.term_into(tys, out, t)?;
                out.try_reserve(1).map_err(SolveError::Allocation)?;
                out.push(header(P_CE, 1));
            }
            Pred::DynCompatible(d) => {
                out.try_reserve(5).map_err(SolveError::Allocation)?;
                out.push(header(P_DYNC, 0));
                push_wide(out, d.0);
            }
        }
        if out.len() > MAX_WORDS {
            return Err(SolveError::Limit(Limit::CanonicalSize));
        }
        Ok(())
    }
}

/// Writes one level `k` (its children already written).
fn emit<T: Tys, #[blaze::linear] W: WorkBuffer<u32>>(
    tys: &T, out: &mut W, t: Ty,
) -> Result<(), SolveError> using alloc: Alloc<'_> {
    // The largest record is an enum constant: header, type code, def and value.
    out.try_reserve(2 + 4 + 4).map_err(SolveError::Allocation)?;
    match tys.kind(t) {
        TyKind::Bool => out.push(header(T_BOOL, 0)),
        TyKind::Char => out.push(header(T_CHAR, 0)),
        // Bits is public. Reject widths the decoder cannot read, including
        // oversized signed constants that would decode as unsigned.
        TyKind::Int(IntTy::Bits(w))
        | TyKind::Uint(UintTy::Bits(w))
        | TyKind::ConstValue(ValTy::Int(IntTy::Bits(w)), _)
        | TyKind::ConstValue(ValTy::Uint(UintTy::Bits(w)), _) if !IntTy::is_arbitrary_width(w.get()) => {
            return Err(bad_word(out.len()));
        }
        TyKind::Int(i) => {
            out.push(header(T_INT, 0));
            out.push(i.code());
        }
        TyKind::Uint(u) => {
            out.push(header(T_UINT, 0));
            out.push(u.code());
        }
        TyKind::Float(f) => {
            out.push(header(T_FLOAT, 0));
            out.push(f.code());
        }
        TyKind::Str => out.push(header(T_STR, 0)),
        TyKind::Never => out.push(header(T_NEVER, 0)),
        TyKind::Tuple(l) => out.push(header(T_TUPLE, l.len)),
        TyKind::Record(s, d, l) => {
            out.push(header(T_RECORD, l.len));
            let [b0, b1, b2, b3, b4, b5, b6, b7] = s.to_le_bytes();
            out.push(u32::from_le_bytes([b0, b1, b2, b3]));
            out.push(u32::from_le_bytes([b4, b5, b6, b7]));
            let [d0, d1, d2, d3, d4, d5, d6, d7] = d.to_le_bytes();
            out.push(u32::from_le_bytes([d0, d1, d2, d3]));
            out.push(u32::from_le_bytes([d4, d5, d6, d7]));
        }
        TyKind::Union(l) => out.push(header(T_UNION, l.len)),
        TyKind::Ref(_, _, m) => {
            out.push(header(T_REF, 2));
            out.push(mutbl_word(m));
        }
        TyKind::OutRef(..) => out.push(header(T_OUT_REF, 2)),
        TyKind::RawPtr(_, m) => {
            out.push(header(T_PTR, 1));
            out.push(mutbl_word(m));
        }
        TyKind::Array(..) => out.push(header(T_ARRAY, 2)),
        TyKind::Slice(_) => out.push(header(T_SLICE, 1)),
        // Children as `children` gives them: the ranges' bounds, then the base.
        TyKind::Pat(_, l) => out.push(header(T_PAT, l.len + 1)),
        TyKind::Adt(d, l) => {
            out.push(header(T_ADT, l.len));
            push_wide(out, d.0);
        }
        TyKind::Foreign(d) => {
            out.push(header(T_FOREIGN, 0));
            push_wide(out, d.0);
        }
        TyKind::FnDef(d, l) => {
            out.push(header(T_FNDEF, l.len));
            push_wide(out, d.0);
        }
        TyKind::FnPtr(l, h) => {
            let binder = tys.fn_binder(t);
            if binder.bound_vars > 0x7ff || binder.effects.is_some_and(|bits| bits > 0x3ff) {
                return Err(bad_word(out.len()));
            }
            out.push(header(T_FNPTR, l.len));
            out.push(fn_word(h, binder));
        }
        TyKind::Closure(d, l) => {
            out.push(header(T_CLOSURE, l.len));
            push_wide(out, d.0);
        }
        TyKind::Coroutine(d, l) => {
            out.push(header(T_COROUTINE, l.len));
            push_wide(out, d.0);
        }
        TyKind::Dynamic(l, _) => out.push(header(T_DYN, l.len + 1)),
        TyKind::Alias(r, a, d, l) => {
            out.push(header(T_ALIAS, l.len));
            out.push(match r {
                Rigid::No => 0,
                Rigid::Yes => 1,
            } | (a.code() << 1));
            push_wide(out, d.0);
        }
        TyKind::Param(i) => {
            out.push(header(T_PARAM, 0));
            out.push(i);
        }
        kind @ (TyKind::Placeholder(level, slot) | TyKind::Bound(level, slot)) => {
            let bound = matches!(kind, TyKind::Bound(..));
            let index = tys.slot_index(t, slot);
            let sort = slot & crate::term::CONST_SLOT;
            if index < crate::term::CONST_SLOT {
                out.push(header(if bound { T_BOUND } else { T_PLACEHOLDER }, 0));
                out.push(level);
                out.push(index | sort);
            } else {
                out.push(header(if bound { T_WIDE_BOUND } else { T_WIDE_PLACEHOLDER }, 0));
                out.push(level);
                out.push(index);
                out.push(u32::from(sort != 0));
            }
        }
        TyKind::Canonical(_) | TyKind::Infer(_) => {
            return Err(bad_word(out.len()));
        }
        TyKind::Error => out.push(header(T_ERROR, 0)),
        TyKind::ReStatic => out.push(header(T_RE_STATIC, 0)),
        TyKind::ReParam(i) => {
            let (scope, index) = tys.region_param(t, i);
            if let Some(d) = scope {
                out.push(header(T_RE_LATE, 0));
                push_wide(out, d.0);
            } else {
                out.push(header(T_RE_PARAM, 0));
            }
            out.push(index);
        }
        TyKind::ReErased => out.push(header(T_RE_ERASED, 0)),
        TyKind::ReBound(d, i) => {
            out.push(header(T_RE_BOUND, 0));
            out.push(d);
            out.push(i);
        }
        TyKind::RePlaceholder(u, i) => {
            out.push(header(T_RE_PLACEHOLDER, 0));
            out.push(u);
            out.push(i);
        }
        TyKind::ConstValue(t, v) => {
            out.push(header(T_CONST, 0));
            out.push(t.code());
            if let ValTy::Enum(d) = t {
                push_wide(out, d.0);
            }
            push_wide(out, v);
        }
        TyKind::ConstParam(i) => {
            out.push(header(T_CONST_PARAM, 0));
            out.push(i);
        }
        TyKind::ExTrait(d, l) => {
            out.push(header(T_EX_TRAIT, l.len));
            push_wide(out, d.0);
        }
        TyKind::ExProj(d, l, _) => {
            out.push(header(T_EX_PROJ, l.len + 1));
            push_wide(out, d.0);
        }
        TyKind::ExAuto(d) => {
            out.push(header(T_EX_AUTO, 0));
            push_wide(out, d.0);
        }
    }
    Ok(())
}

fn mode_word(m: TypingMode) -> u32 {
    match m {
        TypingMode::Analysis => 0,
        TypingMode::Coherence => 1,
        TypingMode::PostAnalysis => 2,
    }
}

/// Writes a goal's canonical input: `[mode, env, bound]` then the predicate.
pub(crate) fn goal_input<T: Tys>(
    tys: &T,
    c: &mut Canon<'_>,
    out: &mut cap::Vec<u32>,
    mode: TypingMode,
    goal: Goal,
) -> Result<(), SolveError> using alloc: Alloc<'_> {
    c.clear();
    out.clear();
    out.try_reserve(3).map_err(SolveError::Allocation)?;
    out.push(mode_word(mode));
    out.push(goal.env.0);
    out.push(goal.bound);
    c.pred_into(tys, out, goal.pred)
}

struct DecodeStacks<'a> {
    alloc: Alloc<'a>,
    /// Arena term per canonical variable, or Ty::NONE before its first use.
    slots: cap::Vec<Ty>,
    tys: cap::Vec<Ty>,
    lists: cap::Vec<List>,
    kids: cap::Vec<Ty>,
}

impl Drop for DecodeStacks<'_> {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.slots, cap::Vec::new()).drop_with(self.alloc);
        replace_linear(&mut self.tys, cap::Vec::new()).drop_with(self.alloc);
        replace_linear(&mut self.lists, cap::Vec::new()).drop_with(self.alloc);
        replace_linear(&mut self.kids, cap::Vec::new()).drop_with(self.alloc);
    }
}

/// The decoder's stacks.
pub struct Decode<'a> {
    pub(crate) max_universe: u32,
    // Response application can prefill slots before their first decoded use.
    next_slot: u32,
    stacks: DecodeStacks<'a>,
}

impl<'a> Decode<'a> {
    pub fn new_in(alloc: Alloc<'a>) -> Decode<'a> {
        Decode {
            max_universe: 0,
            next_slot: 0,
            stacks: DecodeStacks {
                alloc,
                slots: cap::Vec::new(),
                tys: cap::Vec::new(),
                lists: cap::Vec::new(),
                kids: cap::Vec::new(),
            },
        }
    }

    pub(crate) fn slots(&self) -> &[Ty] {
        self.stacks.slots.as_slice()
    }

    fn slot<T: Tys>(&mut self, tys: &mut T, i: u32, kind: VarKind) -> Result<Ty, SolveError> {
        // Variables are numbered by first occurrence, and a decoder kept across forms (one
        // certificate's rows, blaze-cert) numbers them across all of them: an index past
        // `MAX_VARS` is malformed input (a fetched certificate's words), refused before the
        // slot table grows to it.
        if i > MAX_VARS || i > self.next_slot || crate::index(i) > self.stacks.slots.len() {
            return Err(SolveError::Malformed(Malformed::Canonical { at: i }));
        }
        if self.stacks.slots.len() == crate::index(i) {
            with alloc = self.stacks.alloc {
                self.stacks.slots.try_push(Ty::NONE).map_err(|e| SolveError::Allocation(e.why))?;
            }
        }
        let slot = self.stacks.slots.get_mut(crate::index(i)).ok_or(SolveError::Malformed(Malformed::Canonical { at: i }))?;
        let s = *slot;
        let value = if s == Ty::NONE {
            let v = tys.fresh(kind)?;
            *slot = v;
            v
        } else if matches!(tys.kind(s), TyKind::Infer(v) if v.kind == kind) {
            s
        } else {
            return Err(SolveError::Malformed(Malformed::Canonical { at: i }));
        };
        if i == self.next_slot {
            self.next_slot += 1;
        }
        Ok(value)
    }

    fn pop_kids(&mut self, n: u32, at: usize) -> Result<(), SolveError> {
        if self.stacks.tys.len() < crate::index(n) {
            return Err(bad_word(at));
        }
        let start = self.stacks.tys.len() - crate::index(n);
        self.stacks.kids.clear();
        with alloc = self.stacks.alloc {
            self.stacks.kids.try_extend_from_slice(self.stacks.tys.get(start..).ok_or_else(|| bad_word(at))?)
                .map_err(SolveError::Allocation)?;
        }
        self.stacks.tys.truncate(start);
        Ok(())
    }

    fn pop_pair(&mut self, at: usize) -> Result<(Ty, Ty), SolveError> {
        self.pop_kids(2, at)?;
        let &[a, b] = self.stacks.kids.as_slice() else { return Err(bad_word(at)) };
        Ok((a, b))
    }

    /// Decodes `w` (terms, lists and at most one predicate, post-order) into the arena;
    /// returns the predicate if one was written last. Terms decoded are left on `self.stacks.tys`.
    pub fn run<T: Tys>(&mut self, tys: &mut T, w: &[u32]) -> Result<Option<Pred>, SolveError> {
        if w.len() > MAX_WORDS {
            return Err(SolveError::Limit(Limit::CanonicalSize));
        }
        let mut i = 0usize;
        while i < w.len() {
            let at = i;
            let node = w.get(at..).ok_or_else(|| bad_word(at))?;
            let spec = word_node(node).ok_or_else(|| bad_word(at))?;
            let word = |offset: usize| node.get(offset).copied().ok_or_else(|| bad_word(at));
            let tag = spec.tag;
            let Ok(n) = u32::try_from(spec.arity) else { return Err(bad_word(at)) };
            i += 1 + spec.payload_len;
            let k = match tag {
                T_BOOL => TyKind::Bool,
                T_CHAR => TyKind::Char,
                T_INT => TyKind::Int(IntTy::of_code(word(1)?).ok_or_else(|| bad_word(at))?),
                T_UINT => TyKind::Uint(UintTy::of_code(word(1)?).ok_or_else(|| bad_word(at))?),
                T_FLOAT => TyKind::Float(*FLOATS.get(crate::index(word(1)?)).ok_or_else(|| bad_word(at))?),
                T_STR => TyKind::Str,
                T_NEVER => TyKind::Never,
                T_TUPLE => {
                    self.pop_kids(n, at)?;
                    TyKind::Tuple(tys.mk_list(&self.stacks.kids)?)
                }
                T_RECORD => {
                    let s = u64::from(word(1)?) | (u64::from(word(2)?) << 32);
                    let d = u64::from(word(3)?) | (u64::from(word(4)?) << 32);
                    self.pop_kids(n, at)?;
                    TyKind::Record(s, d, tys.mk_list(&self.stacks.kids)?)
                }
                T_UNION => {
                    self.pop_kids(n, at)?;
                    TyKind::Union(tys.mk_list(&self.stacks.kids)?)
                }
                T_REF => {
                    let (a, b) = self.pop_pair(at)?;
                    TyKind::Ref(a, b, word_mutbl(word(1)?))
                }
                T_OUT_REF => {
                    let (a, b) = self.pop_pair(at)?;
                    TyKind::OutRef(a, b)
                }
                T_PTR => {
                    self.pop_kids(1, at)?;
                    TyKind::RawPtr(*self.stacks.kids.first().ok_or_else(|| bad_word(at))?, word_mutbl(word(1)?))
                }
                T_ARRAY => {
                    let (a, b) = self.pop_pair(at)?;
                    TyKind::Array(a, b)
                }
                T_SLICE => {
                    self.pop_kids(1, at)?;
                    TyKind::Slice(*self.stacks.kids.first().ok_or_else(|| bad_word(at))?)
                }
                T_ADT | T_FNDEF | T_CLOSURE | T_COROUTINE | T_EX_TRAIT => {
                    let d = Def(read_wide(w, at + 1)?);
                    self.pop_kids(n, at)?;
                    let l = tys.mk_list(&self.stacks.kids)?;
                    match tag {
                        T_ADT => TyKind::Adt(d, l),
                        T_FNDEF => TyKind::FnDef(d, l),
                        T_CLOSURE => TyKind::Closure(d, l),
                        T_COROUTINE => TyKind::Coroutine(d, l),
                        _ => TyKind::ExTrait(d, l),
                    }
                }
                T_FOREIGN | T_EX_AUTO => {
                    let d = Def(read_wide(w, at + 1)?);
                    if tag == T_FOREIGN { TyKind::Foreign(d) } else { TyKind::ExAuto(d) }
                }
                T_FNPTR => {
                    let (h, binder) = fn_parts(word(1)?).ok_or_else(|| bad_word(at))?;
                    self.pop_kids(n, at)?;
                    let io = tys.mk_list(&self.stacks.kids)?;
                    with alloc = self.stacks.alloc { self.stacks.tys.try_push(tys.mk_fn_ptr(io, h, binder)?).map_err(|e| SolveError::Allocation(e.why))?; }
                    continue;
                }
                T_PAT => {
                    self.pop_kids(n, at)?;
                    let (&base, ranges) = self.stacks.kids.split_last().ok_or_else(|| bad_word(at))?;
                    TyKind::Pat(base, tys.mk_list(ranges)?)
                }
                T_DYN | T_EX_PROJ => {
                    self.pop_kids(n, at)?;
                    let (&last, args) = self.stacks.kids.split_last().ok_or_else(|| bad_word(at))?;
                    let l = tys.mk_list(args)?;
                    if tag == T_DYN { TyKind::Dynamic(l, last) } else { TyKind::ExProj(Def(read_wide(w, at + 1)?), l, last) }
                }
                T_ALIAS => {
                    let rk = word(1)?;
                    let r = if rk & 1 == 1 { Rigid::Yes } else { Rigid::No };
                    let a = *ALIASES.get(crate::index(rk >> 1)).ok_or_else(|| bad_word(at))?;
                    let d = Def(read_wide(w, at + 2)?);
                    self.pop_kids(n, at)?;
                    TyKind::Alias(r, a, d, tys.mk_list(&self.stacks.kids)?)
                }
                T_PARAM => TyKind::Param(word(1)?),
                T_PLACEHOLDER | T_BOUND | T_WIDE_PLACEHOLDER | T_WIDE_BOUND => {
                    let level = word(1)?;
                    let slot = word(2)?;
                    let bound = matches!(tag, T_BOUND | T_WIDE_BOUND);
                    if !bound {
                        if crate::index(level) > crate::fold::MAX_WALK {
                            return Err(SolveError::Limit(Limit::Walk));
                        }
                        self.max_universe = self.max_universe.max(level);
                    }
                    let (index, konst) = if matches!(tag, T_WIDE_BOUND | T_WIDE_PLACEHOLDER) {
                        (slot, word(3)? != 0)
                    } else {
                        (slot & !crate::term::CONST_SLOT, slot & crate::term::CONST_SLOT != 0)
                    };
                    with alloc = self.stacks.alloc { self.stacks.tys.try_push(tys.mk_slot(bound, level, index, konst)?).map_err(|e| SolveError::Allocation(e.why))?; }
                    continue;
                }
                T_CANON => {
                    let v = self.slot(tys, word(1)?, word_var_kind(word(2)?))?;
                    with alloc = self.stacks.alloc { self.stacks.tys.try_push(v).map_err(|e| SolveError::Allocation(e.why))?; }
                    continue;
                }
                T_ERROR => TyKind::Error,
                T_RE_STATIC => TyKind::ReStatic,
                T_RE_PARAM | T_RE_LATE => {
                    let scope = if tag == T_RE_LATE { Some(Def(read_wide(w, at + 1)?)) } else { None };
                    with alloc = self.stacks.alloc { self.stacks.tys.try_push(tys.mk_region_param(scope, word(spec.payload_len)?)?).map_err(|e| SolveError::Allocation(e.why))?; }
                    continue;
                }
                T_RE_ERASED => TyKind::ReErased,
                T_RE_BOUND => TyKind::ReBound(word(1)?, word(2)?),
                T_RE_PLACEHOLDER => TyKind::RePlaceholder(word(1)?, word(2)?),
                T_CONST => {
                    // An enum's definition: four words between the code and the bits.
                    let t = if word(1)? == ValTy::ENUM_CODE {
                        ValTy::Enum(Def(read_wide(w, at + 2)?))
                    } else {
                        ValTy::from_code(word(1)?).ok_or_else(|| bad_word(at))?
                    };
                    TyKind::ConstValue(t, read_wide(w, i - 4)?)
                }
                T_CONST_PARAM => TyKind::ConstParam(word(1)?),
                T_LIST => {
                    self.pop_kids(n, at)?;
                    let l = tys.mk_list(&self.stacks.kids)?;
                    with alloc = self.stacks.alloc { self.stacks.lists.try_push(l).map_err(|e| SolveError::Allocation(e.why))?; }
                    continue;
                }
                _ => {
                    if i != w.len() {
                        return Err(bad_word(at));
                    }
                    return self.pred(w, at, tag).map(Some);
                }
            };
            if let TyKind::Placeholder(u, _) | TyKind::RePlaceholder(u, _) = k {
                // Some arenas enter every intervening universe one by one.
                if crate::index(u) > crate::fold::MAX_WALK {
                    return Err(SolveError::Limit(Limit::Walk));
                }
                self.max_universe = self.max_universe.max(u);
            }
            with alloc = self.stacks.alloc { self.stacks.tys.try_push(tys.mk(k)?).map_err(|e| SolveError::Allocation(e.why))?; }
        }
        Ok(None)
    }

    fn pred(&mut self, w: &[u32], at: usize, tag: u32) -> Result<Pred, SolveError> {
        let bad = bad_word(at);

        Ok(match tag {
            P_TRAIT | P_HOST | P_HOLDS => {
                let d = Def(read_wide(w, at + 1)?);
                let flag = *w.get(at + 5).ok_or(bad)?;
                let args = self.stacks.lists.pop().ok_or(bad)?;
                if tag == P_TRAIT {
                    Pred::Trait {
                        trait_: d,
                        args,
                        polarity: if flag == 0 { Polarity::Positive } else { Polarity::Negative },
                    }
                } else if tag == P_HOLDS {
                    Pred::ConstHolds { cond: d, args }
                } else {
                    Pred::HostEffect {
                        trait_: d,
                        args,
                        constness: if flag == 0 { Constness::Const } else { Constness::Maybe },
                    }
                }
            }
            P_PROJ => {
                let (alias, term) = self.pop_pair(at)?;
                Pred::Projection { alias, term }
            }
            P_NORM => {
                let (alias, term) = self.pop_pair(at)?;
                Pred::NormalizesTo { alias, term }
            }
            P_TOUT => {
                let (ty, region) = self.pop_pair(at)?;
                Pred::TypeOutlives { ty, region }
            }
            P_ROUT => {
                let (a, b) = self.pop_pair(at)?;
                Pred::RegionOutlives { a, b }
            }
            P_SUB => {
                let (a, b) = self.pop_pair(at)?;
                Pred::Subtype { a, b }
            }
            P_COERCE => {
                let (a, b) = self.pop_pair(at)?;
                Pred::Coerce { a, b }
            }
            P_CAHT => {
                let (ct, ty) = self.pop_pair(at)?;
                Pred::ConstArgHasType { ct, ty }
            }
            P_EQ => {
                let (a, b) = self.pop_pair(at)?;
                Pred::Eq { a, b }
            }
            P_WF => {
                self.pop_kids(1, at)?;
                Pred::WellFormed(*self.stacks.kids.first().ok_or_else(|| bad_word(at))?)
            }
            P_CE => {
                self.pop_kids(1, at)?;
                Pred::ConstEvaluatable(*self.stacks.kids.first().ok_or_else(|| bad_word(at))?)
            }
            P_DYNC => Pred::DynCompatible(Def(read_wide(w, at + 1)?)),
            P_FOR_FIELDS => {
                let trait_ = Def(read_wide(w, at + 1)?);
                self.pop_kids(1, at)?;
                let container = *self.stacks.kids.first().ok_or_else(|| bad_word(at))?;
                let args_after_self = self.stacks.lists.pop().ok_or(bad)?;
                Pred::ForFields { container, trait_, args_after_self }
            }
            _ => return Err(bad),
        })
    }

    pub fn reset(&mut self) {
        self.max_universe = 0;
        self.next_slot = 0;
        self.stacks.tys.clear();
        self.stacks.lists.clear();
        self.stacks.slots.clear();
    }

    pub fn take_ty(&mut self) -> Option<Ty> {
        self.stacks.tys.pop()
    }
}

/// A goal decoded from its canonical input with fresh variables: what a frame proves.
pub fn instantiate_input<T: Tys>(tys: &mut T, d: &mut Decode<'_>, w: &[u32]) -> Result<(TypingMode, Goal), SolveError> {
    let [mode, env, bound, body @ ..] = w else { return Err(bad_word(0)) };
    d.reset();
    // Exactly the words `mode_word` writes; any other is malformed, never a mode by default.
    let mode = match *mode {
        0 => TypingMode::Analysis,
        1 => TypingMode::Coherence,
        2 => TypingMode::PostAnalysis,
        _ => return Err(SolveError::Malformed(Malformed::Canonical { at: 0 })),
    };
    let env = EnvId(*env);
    let bound = *bound;
    let bad = SolveError::Malformed(Malformed::Canonical { at: 3 });
    let pred = d.run(tys, body)?.ok_or(bad)?;
    if !d.stacks.tys.is_empty() || !d.stacks.lists.is_empty() {
        return Err(bad);
    }
    Ok((mode, Goal { env, pred, bound }))
}

/// A response's id: an index into a [`Responses`] pool; the top bit says which pool (the
/// frames' scratch, or the cache's).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct RespId(pub u32);

impl RespId {
    pub const CACHED: u32 = 1 << 31;

    pub fn is_cached(self) -> bool {
        self.0 & RespId::CACHED != 0
    }
}

/// A response's row.
#[derive(Clone, Copy, Debug)]
struct Row {
    start: u32,
    len: u32,
    certainty: Certainty,
    via: Via,
    identity: bool,
    vars_identity: bool,
}

/// One pool of responses' words.
pub struct Pool<'a> {
    pub(crate) alloc: Alloc<'a>,
    words: cap::Vec<u32>,
    rows: cap::Vec<Row>,
}

impl<'a> Pool<'a> {
    fn new_in(alloc: Alloc<'a>) -> Pool<'a> {
        Pool { alloc, words: cap::Vec::new(), rows: cap::Vec::new() }
    }
}

impl Drop for Pool<'_> {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.words, cap::Vec::new()).drop_with(self.alloc);
        replace_linear(&mut self.rows, cap::Vec::new()).drop_with(self.alloc);
    }
}

/// Responses, in two pools: `scratch`, a stack of candidates' responses the frames truncate as
/// they pop, and `cached`, the append-only answers of the cache.
///
/// A response's words: `[nvals]` (`u32::MAX`: the identity), then per value `[len, words..]`,
/// then `[ngoals]` and per goal `[source, bound, len, words..]`. Certainty and `via` are on
/// the row.
pub struct Responses<'a> {
    pub(crate) scratch: Pool<'a>,
    pub(crate) cached: Pool<'a>,
}

const IDENTITY: u32 = u32::MAX;

fn source_word(s: GoalSource) -> u32 {
    match s {
        GoalSource::Misc => 0,
        GoalSource::ImplWhereBound => 1,
        GoalSource::AliasBoundConstCondition => 2,
        GoalSource::InstantiateHigherRanked => 3,
        GoalSource::AliasWellFormed => 4,
        GoalSource::NormalizeGoal => 5,
        GoalSource::TypeRelating => 6,
    }
}

fn word_source(w: u32) -> Option<GoalSource> {
    Some(match w {
        0 => GoalSource::Misc,
        1 => GoalSource::ImplWhereBound,
        2 => GoalSource::AliasBoundConstCondition,
        3 => GoalSource::InstantiateHigherRanked,
        4 => GoalSource::AliasWellFormed,
        5 => GoalSource::NormalizeGoal,
        6 => GoalSource::TypeRelating,
        _ => return None,
    })
}

/// A nested goal handed back in a response.
#[derive(Clone, Copy, Debug)]
pub struct RespGoal {
    pub source: GoalSource,
    pub bound: u32,
    pub pred: Pred,
}

impl<'a> Responses<'a> {
    pub fn new_in(alloc: Alloc<'a>) -> Responses<'a> {
        Responses { scratch: Pool::new_in(alloc), cached: Pool::new_in(alloc) }
    }

    pub(crate) fn discard_cached(&mut self) {
        self.cached.words.clear();
        self.cached.rows.clear();
    }

    pub(crate) fn identity_words(words: &[u32]) -> bool {
        matches!(words, [IDENTITY, 0])
    }

    fn row(&self, r: RespId) -> Result<Row, SolveError> {
        let pool = if r.is_cached() { &self.cached } else { &self.scratch };
        let index = r.0 & !RespId::CACHED;
        let bad = SolveError::Malformed(Malformed::Canonical { at: index });
        let row = *pool.rows.get(crate::index(index)).ok_or(bad)?;
        // A stale scratch mark may leave a row whose words were truncated.
        if row.start.checked_add(row.len).map_or(true, |end| crate::index(end) > pool.words.len()) {
            return Err(bad);
        }
        Ok(row)
    }

    /// A shared goal's answer taken into the cached pool (share.rs: a hit's response, its
    /// words as the table holds them).
    pub(crate) fn push_cached(&mut self, words: &[u32], certainty: Certainty, via: Via) -> Result<RespId, SolveError> {
        self.push(true, words, certainty, via)
    }

    /// A response's words (what a shared goal's answer holds: share.rs).
    pub(crate) fn words_of(&self, r: RespId) -> &[u32] {
        let Ok(row) = self.row(r) else { return &[] };
        let pool = if r.is_cached() { &self.cached } else { &self.scratch };
        pool.words.get(crate::index(row.start)..crate::index(row.start + row.len)).unwrap_or_default()
    }

    /// The encoded binding of a certain, single-output answer with no residual goals.
    pub(crate) fn single_value(&self, r: RespId) -> Option<&[u32]> {
        if self.certainty(r) != Certainty::Yes {
            return None;
        }
        Self::single_value_words(self.words_of(r))
    }

    pub(crate) fn single_value_words(words: &[u32]) -> Option<&[u32]> {
        let [1, len, tail @ ..] = words else { return None };
        let (&0, value) = tail.split_last()? else { return None };
        (value.len() == crate::index(*len)).then_some(value)
    }

    pub fn certainty(&self, r: RespId) -> Certainty {
        self.row(r).map_or(Certainty::Ambiguous, |row| row.certainty)
    }

    pub fn via(&self, r: RespId) -> Via {
        self.row(r).map_or(Via::None, |row| row.via)
    }

    /// No inference constraints and no goals.
    pub fn is_identity(&self, r: RespId) -> bool {
        self.row(r).is_ok_and(|row| row.identity)
    }

    /// Each value preserves both the index and sort of its input variable.
    pub fn vars_identity(&self, r: RespId) -> bool {
        self.row(r).is_ok_and(|row| row.vars_identity)
    }

    /// Equal certainty and words (`via` aside).
    pub fn equal(&self, a: RespId, b: RespId) -> bool {
        let (Ok(left), Ok(right)) = (self.row(a), self.row(b)) else { return false };
        left.certainty == right.certainty && self.words_of(a) == self.words_of(b)
    }

    /// The scratch pool's marks, to truncate back to.
    pub fn scratch_mark(&self) -> (u32, u32) {
        (
            u32::try_from(self.scratch.rows.len()).unwrap_or(u32::MAX),
            u32::try_from(self.scratch.words.len()).unwrap_or(u32::MAX),
        )
    }

    pub fn truncate_scratch(&mut self, mark: (u32, u32)) {
        self.scratch.rows.truncate(crate::index(mark.0));
        self.scratch.words.truncate(crate::index(mark.1));
    }

    fn push(&mut self, cached: bool, words: &[u32], certainty: Certainty, via: Via) -> Result<RespId, SolveError> {
        let identity = Self::identity_words(words);
        let pool = if cached { &mut self.cached } else { &mut self.scratch };
        let id = crate::error::row(pool.rows.len())?;
        let start = crate::error::row(pool.words.len())?;
        let len = crate::error::row(words.len())?;
        crate::error::row(pool.words.len().saturating_add(words.len()))?;
        with alloc = pool.alloc {
            pool.rows.try_reserve(1).map_err(SolveError::Allocation)?;
            pool.words.try_extend_from_slice(words).map_err(SolveError::Allocation)?;
            pool.rows.push(Row { start, len, certainty, via, identity, vars_identity: identity });
        }
        Ok(RespId(if cached { id | RespId::CACHED } else { id }))
    }

    /// The identity response with `certainty`.
    pub fn no_constraints(&mut self, _vars: u32, certainty: Certainty, via: Via) -> Result<RespId, SolveError> {
        self.push(false, &[IDENTITY, 0], certainty, via)
    }

    /// `r` with `via` set (a copy in scratch).
    pub fn with_via(&mut self, r: RespId, via: Via) -> Result<RespId, SolveError> {
        let row = self.row(r)?;
        if row.via == via {
            return Ok(r);
        }
        let id = crate::error::row(self.scratch.rows.len())?;
        let start = crate::error::row(self.scratch.words.len())?;
        let (s, e) = (crate::index(row.start), crate::index(row.start + row.len));
        crate::error::row(self.scratch.words.len().saturating_add(crate::index(row.len)))?;
        with alloc = self.scratch.alloc {
            self.scratch.rows.try_reserve(1).map_err(SolveError::Allocation)?;
            self.scratch.words.try_reserve(crate::index(row.len)).map_err(SolveError::Allocation)?;
        }
        if r.is_cached() {
            with alloc = self.scratch.alloc { self.scratch.words.extend_from_slice(self.cached.words.get(s..e).ok_or_else(|| bad_word(s))?); }
        } else {
            for k in s..e {
                let w = *self.scratch.words.get(k).ok_or_else(|| bad_word(k))?;
                with alloc = self.scratch.alloc { self.scratch.words.push(w); }
            }
        }
        with alloc = self.scratch.alloc { self.scratch.rows.push(Row { start, via, ..row }); }
        Ok(RespId(id))
    }

    /// Copies `r` into the cached pool (a frame's final answer).
    pub fn keep(&mut self, r: RespId) -> Result<RespId, SolveError> {
        let row = self.row(r)?;
        if r.is_cached() {
            return Ok(r);
        }
        let start = crate::error::row(self.cached.words.len())?;
        let id = crate::error::row(self.cached.rows.len())?;
        let (s, e) = (crate::index(row.start), crate::index(row.start + row.len));
        crate::error::row(self.cached.words.len().saturating_add(crate::index(row.len)))?;
        with alloc = self.cached.alloc {
            self.cached.rows.try_reserve(1).map_err(SolveError::Allocation)?;
            self.cached.words.try_extend_from_slice(self.scratch.words.get(s..e).ok_or_else(|| bad_word(s))?)
                .map_err(SolveError::Allocation)?;
            self.cached.rows.push(Row { start, ..row });
        }
        Ok(RespId(id | RespId::CACHED))
    }

    /// Makes a response: `vals` are the frame's input variables (resolved by the canonicalizer),
    /// `goals` the goals handed back (for `NormalizesTo`).
    pub(crate) fn make_for_input<T: Tys>(
        &mut self,
        tys: &T,
        c: &mut Canon<'_>,
        tmp: &mut cap::Vec<u32>,
        vals: &[Ty],
        goals: &[RespGoal],
        certainty: Certainty,
        via: Via,
        input_universe: u32,
    ) -> Result<RespId, SolveError> using alloc: Alloc<'_> {
        c.clear();
        tmp.clear();
        let values = crate::error::row(vals.len())?;
        tmp.try_push(values).map_err(|e| SolveError::Allocation(e.why))?;
        let mut vars_identity = true;
        for (i, &v) in vals.iter().enumerate() {
            let at = tmp.len();
            tmp.try_push(0).map_err(|e| SolveError::Allocation(e.why))?;
            c.term_into(tys, tmp, v)?;
            let body = finish_binding(tmp, at)?;
            vars_identity &= matches!(body, [T_CANON, index, kind]
                if crate::index(*index) == i && matches!(tys.kind(v), TyKind::Infer(var) if var_kind_word(var.kind) == *kind));
        }
        tmp.try_push(crate::error::row(goals.len())?).map_err(|e| SolveError::Allocation(e.why))?;
        for g in goals {
            tmp.try_reserve(3).map_err(SolveError::Allocation)?;
            tmp.push(source_word(g.source));
            tmp.push(g.bound);
            let at = tmp.len();
            tmp.push(0);
            c.pred_into(tys, tmp, g.pred)?;
            finish_binding(tmp, at)?;
        }
        // Neither bindings nor residual goals may export a binder's local placeholders.
        if c.max_universe > input_universe {
            return self.no_constraints(values, certainty.and(Certainty::Ambiguous), via);
        }
        if vars_identity && goals.is_empty() {
            return self.push(false, &[IDENTITY, 0], certainty, via);
        }
        let r = self.push(false, tmp, certainty, via)?;
        self.scratch.rows.get_mut(crate::index(r.0)).ok_or_else(|| bad_word(crate::index(r.0)))?.vars_identity = vars_identity;
        Ok(r)
    }

    /// Applies `r` in the caller: each original value `orig[i]` is related with the response's
    /// value `i` by structure (canonical/mod.rs `instantiate_and_apply_query_response`,
    /// `unify_query_var_values`), a value that is a bare canonical variable not met before
    /// taking the original term itself (`compute_query_response_instantiation_values`). The
    /// handed-back goals are pushed to `goals`. `Ok(false)`: a value does not relate, which a
    /// correct solver never answers.
    pub(crate) fn apply<T: Tys>(
        &self,
        tys: &mut T,
        d: &mut Decode<'_>,
        deferred: &mut Vec<(Ty, Ty), Alloc<'_>>,
        r: RespId,
        orig: &[Ty],
        goals: &mut cap::Vec<RespGoal>,
    ) -> Result<bool, SolveError> using alloc: Alloc<'_> {
        if self.row(r)?.identity {
            return Ok(true);
        }
        let snapshot = tys.snapshot();
        let old_goals = goals.len();
        let old_deferred = deferred.len();
        let result = self.apply_values(tys, d, deferred, r, orig, goals);
        if matches!(result, Ok(true)) {
            tys.commit(snapshot);
        } else {
            tys.rollback_to(snapshot);
            d.reset();
            goals.truncate(old_goals);
            deferred.truncate(old_deferred);
        }
        result
    }

    fn apply_values<T: Tys>(
        &self,
        tys: &mut T,
        d: &mut Decode<'_>,
        deferred: &mut Vec<(Ty, Ty), Alloc<'_>>,
        r: RespId,
        orig: &[Ty],
        goals: &mut cap::Vec<RespGoal>,
    ) -> Result<bool, SolveError> using alloc: Alloc<'_> {
        let w = self.words_of(r);
        d.reset();
        let n = crate::index(*w.first().ok_or(bad_word(0))?);
        if n != orig.len() {
            return Err(bad_word(0));
        }
        let binding = |at: usize| {
            let (&len, rest) = w.get(at..).and_then(|tail| tail.split_first()).ok_or_else(|| bad_word(at))?;
            rest.get(..crate::index(len)).ok_or_else(|| bad_word(at))
        };
        // First pass: bare canonical variables take the original value.
        let mut at = 1usize;
        for &o in orig {
            let v = binding(at)?;
            if let &[T_CANON, index, kind] = v {
                word_node(v).ok_or_else(|| bad_word(at + 1))?;
                let j = crate::index(index);
                // Every smaller slot must occur earlier in this response,
                // occupying at least three words.
                if j > at / 3 {
                    return Err(bad_word(at));
                }
                if d.stacks.slots.len() <= j {
                    with alloc = d.stacks.alloc {
                        d.stacks.slots.try_resize(j + 1, Ty::NONE).map_err(SolveError::Allocation)?;
                    }
                }
                let slot = d.stacks.slots.get_mut(j).ok_or_else(|| bad_word(at))?;
                if *slot == Ty::NONE && matches!(tys.kind(o), TyKind::Infer(var) if var_kind_word(var.kind) == kind) {
                    *slot = o;
                }
            }
            at += 1 + v.len();
        }
        // Second pass: relate the rest.
        let mut at = 1usize;
        for &o in orig {
            let v = binding(at)?;
            at += 1 + v.len();
            d.stacks.tys.clear();
            d.stacks.lists.clear();
            if d.run(tys, v)?.is_some() || !d.stacks.lists.is_empty() || d.stacks.tys.len() != 1 {
                return Err(bad_word(at));
            }
            let t = d.take_ty().ok_or(bad_word(at))?;
            if t == o {
                continue;
            }
            // Structural unification cannot create a deferred projection. A
            // violated arena contract must not silently discard an obligation.
            let base = deferred.len();
            let ok = tys.unify(o, t, Relate::Structural, deferred)?;
            if deferred.len() != base {
                return Err(bad_word(at));
            }
            if !ok {
                return Ok(false);
            }
        }
        let ng = crate::index(*w.get(at).ok_or(bad_word(at))?);
        at += 1;
        for _ in 0..ng {
            let Some([source, bound, len, tail @ ..]) = w.get(at..) else { return Err(bad_word(at)) };
            let source = word_source(*source).ok_or_else(|| bad_word(at))?;
            let bound = *bound;
            let len = crate::index(*len);
            at += 3;
            let body = tail.get(..len).ok_or_else(|| bad_word(at))?;
            d.stacks.tys.clear();
            d.stacks.lists.clear();
            let pred = d.run(tys, body)?.ok_or_else(|| bad_word(at))?;
            if !d.stacks.tys.is_empty() || !d.stacks.lists.is_empty() {
                return Err(bad_word(at));
            }
            at += len;
            goals.try_push(RespGoal { source, bound, pred }).map_err(|e| SolveError::Allocation(e.why))?;
        }
        if at != w.len() || crate::index(d.next_slot) != d.stacks.slots.len() {
            return Err(bad_word(at));
        }
        Ok(true)
    }
}

#[cfg(test)]
mod tests {
    use blaze_own::{Vec, cap};

    use super::{
        Canon, Decode, MAX_VARS, P_WF, RespGoal, Responses, T_BOOL, T_CANON, T_FNPTR,
        T_RE_PLACEHOLDER, bad_word, header, var_kind_word, word_node,
    };
    use crate::assembly::Via;
    use crate::error::SolveError;
    use crate::guarded::guard;
    use crate::term::{Certainty, Def, FnPtrHeader, GoalSource, Pred, TyKind, VarKind};
    use crate::testing::tys::TestTys;
    use crate::tys::{Relate, Tys};

    #[test]
    fn unused_binders_survive_decode_and_fold() -> Result<(), SolveError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut tys = TestTys::new();
        let mut scratch = crate::fold::Scratch::new_in(alloc);
        let output = tys.mk(TyKind::Bool)?;
        let io = tys.mk_list(&[output])?;
        let plain = tys.mk(TyKind::FnPtr(io, FnPtrHeader::RUST))?;
        let binder = crate::tys::FnBinder { bound_vars: 2, effects: Some(0) };
        let ptr = tys.mk_fn_ptr(io, FnPtrHeader::RUST, binder)?;
        let mut deferred = Vec::new_in(alloc);
        assert!(!tys.unify(plain, ptr, crate::tys::Relate::Structural, &mut deferred)?);
        let mut words = guard(cap::Vec::new(), alloc);
        with alloc = alloc { Canon::new_in(alloc).term_into(&tys, &mut words.0, ptr)?; }
        let mut decoder = Decode::new_in(alloc);
        assert!(decoder.run(&mut tys, &words.0)?.is_none());
        assert_eq!(decoder.take_ty(), Some(ptr));
        let new = tys.mk(TyKind::Char)?;
        let folded = crate::fold::fold(&mut tys, &mut scratch, ptr, |_, t| Ok((t == output).then_some(new)))?;
        assert_ne!(folded, ptr);
        assert_eq!(tys.fn_binder(folded), binder);
        assert!(word_node(&[T_FNPTR, 0]).is_none());
        assert!(word_node(&[header(T_FNPTR, 1), 1 << 20]).is_none());
        Ok(())
    }

    #[test]
    fn canonical_region_slots_preserve_aliasing_and_sort() -> Result<(), SolveError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut tys = TestTys::new();
        let a = tys.fresh(VarKind::Region)?;
        let b = tys.fresh(VarKind::Region)?;
        let param = tys.mk(TyKind::ReParam(7))?;
        let late = tys.mk_region_param(Some(Def(1)), 7)?;
        let other = tys.mk_region_param(Some(Def(2)), 7)?;
        let mut deferred = Vec::new_in(alloc);
        for rhs in [param, other] {
            assert!(!tys.unify(late, rhs, crate::tys::Relate::Structural, &mut deferred)?);
        }
        let mut c = Canon::new_in(alloc);
        let mut words = guard(cap::Vec::new(), alloc);
        for t in [a, b, a, param, late, other] {
            with alloc = alloc { c.term_into(&tys, &mut words.0, t)?; }
        }
        assert_eq!(c.orig.as_slice(), &[a, b]);
        let mut d = Decode::new_in(alloc);
        assert!(d.run(&mut tys, &words.0)?.is_none());
        assert_eq!(d.take_ty(), Some(other));
        assert_eq!(d.take_ty(), Some(late));
        assert_eq!(d.take_ty(), Some(param));
        let last = d.take_ty().ok_or_else(|| bad_word(words.0.len()))?;
        assert_ne!(d.take_ty(), Some(last));
        assert_eq!(d.take_ty(), Some(last));
        assert!(matches!(tys.kind(last), TyKind::Infer(v) if v.kind == VarKind::Region));
        assert!(d.run(&mut tys, &[T_CANON, 0, var_kind_word(VarKind::Const)]).is_err());
        d.reset();
        assert!(d.run(&mut tys, &[T_CANON, MAX_VARS, 0]).is_err());
        assert!(d.stacks.slots.is_empty());
        assert!(d.run(&mut tys, &[T_RE_PLACEHOLDER, u32::MAX, 0]).is_err());
        with alloc = alloc { d.stacks.slots.extend_from_slice(&[a, b]); }
        assert!(d.run(&mut tys, &[T_CANON, 1, var_kind_word(VarKind::Region)]).is_err());
        Ok(())
    }

    #[test]
    fn an_integer_restriction_is_not_an_identity_response() -> Result<(), SolveError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut tys = TestTys::new();
        let x = tys.fresh(VarKind::Ty)?;
        let int = tys.fresh(VarKind::Int)?;
        let mut deferred = Vec::new_in(alloc);
        assert!(tys.unify(x, int, Relate::Structural, &mut deferred)?);
        let mut responses = Responses::new_in(alloc);
        let mut c = Canon::new_in(alloc);
        let mut tmp = guard(cap::Vec::new(), alloc);
        let r = with alloc = alloc { responses.make_for_input(&tys, &mut c, &mut tmp.0, &[x], &[], Certainty::Yes, Via::None, 0)? };
        assert!(!responses.is_identity(r));
        assert!(!responses.vars_identity(r));
        let y = tys.fresh(VarKind::Ty)?;
        let mut d = Decode::new_in(alloc);
        let mut goals = guard(cap::Vec::new(), alloc);
        let result = with alloc = alloc { responses.apply(&mut tys, &mut d, &mut deferred, r, &[y], &mut goals.0) };
        assert!(result?);
        assert!(matches!(tys.kind(tys.shallow_resolve(y)), TyKind::Infer(v) if v.kind == VarKind::Int));
        Ok(())
    }

    #[test]
    fn local_placeholders_cannot_escape_in_values_or_goals() -> Result<(), SolveError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut tys = TestTys::new();
        let p = tys.mk(TyKind::Placeholder(2, 0))?;
        let r = tys.mk(TyKind::RePlaceholder(3, 0))?;
        let mut responses = Responses::new_in(alloc);
        let mut c = Canon::new_in(alloc);
        let mut tmp = guard(cap::Vec::new(), alloc);
        let g = RespGoal { source: GoalSource::Misc, bound: 0, pred: Pred::TypeOutlives { ty: p, region: r } };
        let escaped = with alloc = alloc { responses.make_for_input(&tys, &mut c, &mut tmp.0, &[p], &[], Certainty::Yes, Via::None, 1)? };
        let residual = with alloc = alloc { responses.make_for_input(&tys, &mut c, &mut tmp.0, &[], &[g], Certainty::Yes, Via::None, 2)? };
        for id in [escaped, residual] {
            assert!(responses.is_identity(id));
            assert_eq!(responses.certainty(id), Certainty::Ambiguous);
        }
        let allowed = with alloc = alloc { responses.make_for_input(&tys, &mut c, &mut tmp.0, &[], &[g], Certainty::Yes, Via::None, 3)? };
        assert_eq!(responses.certainty(allowed), Certainty::Yes);
        Ok(())
    }

    #[test]
    fn failed_application_rolls_back_bindings_and_residual_goals() -> Result<(), SolveError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut tys = TestTys::new();
        let x = tys.fresh(VarKind::Ty)?;
        let y = tys.mk(TyKind::Char)?;
        let mut responses = Responses::new_in(alloc);
        let mut d = Decode::new_in(alloc);
        let mut deferred = Vec::new_in(alloc);
        let mut goals = guard(cap::Vec::new(), alloc);
        let mismatch = responses.push_cached(&[2, 1, T_BOOL, 1, T_BOOL, 0], Certainty::Yes, Via::None)?;
        let result = with alloc = alloc { responses.apply(&mut tys, &mut d, &mut deferred, mismatch, &[x, y], &mut goals.0) };
        assert!(!result?);
        assert_eq!(tys.shallow_resolve(x), x);
        let bad = responses.push_cached(
            &[1, 1, T_BOOL, 2, 0, 0, 2, T_BOOL, header(P_WF, 1), 99, 0, 0],
            Certainty::Yes, Via::None,
        )?;
        let result = with alloc = alloc { responses.apply(&mut tys, &mut d, &mut deferred, bad, &[x], &mut goals.0) };
        assert!(result.is_err());
        assert_eq!(tys.shallow_resolve(x), x);
        assert!(goals.0.is_empty());
        Ok(())
    }
}
