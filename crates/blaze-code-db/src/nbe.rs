//! Normalization by Evaluation (NbE) canonicalizer for `#[comptime]` values and type-level
//! constants.
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, **zero stored allocators**
//! (`BrandedAlloc` / `CompactVec` / `DropWith`), **zero `as` casts**.
//!
//! # Pipeline
//!
//! 1. **Evaluate ([`NbeEngine::eval`]):** Evaluates a De Bruijn–indexed [`NbeTerm`] in a lexical
//!    environment [`EnvId`] into a semantic domain value [`Val`] (closures, evaluated tuples,
//!    canonically sorted records, arrays, type-level values, and stuck [`Neu`] neutrals),
//!    performing full beta reduction and constant folding under explicit bounded fuel
//!    ([`NbeLimits`]).
//! 2. **Reify ([`NbeEngine::reify`]):** Reads back a semantic [`Val`] at De Bruijn level `depth`
//!    into a canonical beta-eta [`NormalTerm`], performing type-directed eta-expansion for
//!    functions (`f` <-> `λx. f x`), unit (`u` <-> `()`), tuples (`p` <-> `(p.0, p.1)`), and
//!    records (`r` <-> `{ a: r.a, b: r.b }`), plus canonical ordering for stuck commutative ops
//!    and structural record fields.
//! 3. **Canonical Identity ([`NbeEngine::semantic_id_of_normal`]):** Hashes the canonical
//!    [`NormalTerm`] via BLAKE3 into a [`SemanticItemId`] so beta/eta/alpha-equivalent terms
//!    (e.g. `(λx. x + 1) 41` and `42`, or `[u32; (λx. x + 1) 41]` and `[u32; 42]`) produce the
//!    **exact bit-identical** [`NormalTerm`] and [`SemanticItemId`].

#![blaze::sans_io]

use core::{alloc::Allocator, cmp::Ordering, fmt, marker::PhantomData};

use blaze_blake3::Hasher;
use blaze_own::cap::CompactVec;
use blaze_own::{Alloc, Brand, BrandedAlloc, DropWith, Erased, LinearGuard};

use crate::semantic_id::{
    BinOp, ExprId, IntKind, NameId, SemExpr, SemanticArena, SemanticItemId, UnOp,
};

/// BLAKE3 derive-key domain for canonical NbE [`NormalTerm`] hashing into [`SemanticItemId`].
pub const DOMAIN_NBE_NORMAL_TERM: &str = "blaze-code-db v1 nbe-normal-term";
/// BLAKE3 derive-key domain for canonical NbE type tags inside normal forms.
pub const DOMAIN_NBE_TYPE: &str = "blaze-code-db v1 nbe-type";

// ---------------------------------------------------------------------------
// 1. Limits, Errors & Handle Newtypes
// ---------------------------------------------------------------------------

/// Bounded evaluation & reification budgets (guaranteed termination, Rule 18).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct NbeLimits {
    /// Maximum evaluation + application + reification steps before returning `FuelExhausted`.
    pub max_fuel: u32,
    /// Maximum binder / recursion depth before returning `DepthExceeded`.
    pub max_depth: u32,
    /// Maximum semantic/normal nodes allocated inside an [`NbeEngine`].
    pub max_nodes: u32,
}

impl NbeLimits {
    /// Production default limits for compile-time evaluation and type-level normalization.
    pub const DEFAULT: NbeLimits = NbeLimits { max_fuel: 4096, max_depth: 128, max_nodes: 65_536 };
}

/// Typed failure returned by [`NbeArena`] and [`NbeEngine`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NbeError {
    /// Caller's allocator refused memory.
    AllocFailure,
    /// Bounded evaluation fuel reached zero (prevents divergence / infinite recursion).
    FuelExhausted,
    /// Binder or recursion depth exceeded [`NbeLimits::max_depth`].
    DepthExceeded,
    /// Allocated value/normal node count exceeded [`NbeLimits::max_nodes`].
    NodeBudgetExceeded,
    /// De Bruijn variable index was out of range for the current lexical environment.
    UnboundVar { index: u32 },
    /// Arena handle or slice range was invalid or overflowed `u32`.
    InvalidIndex,
    /// Runtime/evaluation type mismatch (e.g. applying a non-function or branching on an int).
    TypeMismatch,
    /// Array or tuple projection index was out of bounds.
    IndexOutOfBounds,
    /// Structural record did not contain the projected field label.
    MissingField,
    /// Integer division or remainder by zero.
    DivisionByZero,
    /// Checked integer arithmetic overflow.
    ArithmeticOverflow,
    /// UTF-8 validation failed for an interned field label.
    InvalidUtf8,
    /// Lowering from [`SemanticArena`] encountered an unsupported expression or unbound name.
    LoweringFailed,
}

#[inline]
fn to_u32(n: usize) -> Result<u32, NbeError> {
    u32::try_from(n).map_err(|_| NbeError::InvalidIndex)
}

#[inline]
fn to_usize(n: u32) -> Result<usize, NbeError> {
    usize::try_from(n).map_err(|_| NbeError::InvalidIndex)
}

#[inline]
fn slice_range(start: u32, len: u32) -> Result<core::ops::Range<usize>, NbeError> {
    let s = to_usize(start)?;
    let l = to_usize(len)?;
    let e = s.checked_add(l).ok_or(NbeError::InvalidIndex)?;
    Ok(s..e)
}

/// Handle to an interned record field label inside [`NbeArena`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Debug)]
pub struct FieldTag(pub u32);

/// Handle to an [`NbeType`] inside [`NbeArena`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Debug)]
pub struct NbeTypeId(pub u32);

/// Handle to an [`NbeTerm`] inside [`NbeArena`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Debug)]
pub struct TermId(pub u32);

/// Handle to a lexical environment frame inside [`NbeEngine`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Debug)]
pub struct EnvId(pub u32);

impl EnvId {
    /// Empty lexical environment sentinel (`u32::MAX`).
    pub const EMPTY: EnvId = EnvId(u32::MAX);
}

/// Handle to a semantic domain [`Val`] inside [`NbeEngine`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Debug)]
pub struct ValId(pub u32);

/// Handle to a neutral (stuck) term [`Neu`] inside [`NbeEngine`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Debug)]
pub struct NeuId(pub u32);

/// Handle to a beta-eta canonical [`NormalTerm`] inside [`NbeEngine`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Debug)]
pub struct NormalId(pub u32);

// ---------------------------------------------------------------------------
// 2. Surface NbE Types & Terms (`NbeArena`)
// ---------------------------------------------------------------------------

/// Type descriptor guiding type-directed eta-expansion during [`NbeEngine::reify`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NbeType {
    /// Unconstrained / dynamic type (no eta-expansion; allows untyped diverging terms like Omega).
    Any,
    Unit,
    Bool,
    Int(IntKind),
    /// Universe of first-class comptime types (`Type u`).
    Universe(u32),
    Arrow {
        dom: NbeTypeId,
        cod: NbeTypeId,
    },
    Tuple {
        start: u32,
        len: u32,
    },
    Record {
        start: u32,
        len: u32,
    },
    Array {
        elem: NbeTypeId,
    },
}

/// Field `(label, type)` in an [`NbeType::Record`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct NbeTypeField {
    pub label: FieldTag,
    pub ty: NbeTypeId,
}

/// Field `(label, term)` in an [`NbeTerm::Record`] or [`NbeTerm::TyRecord`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct NbeTermField {
    pub label: FieldTag,
    pub term: TermId,
}

/// De Bruijn–indexed surface term over typed lambda / let / tuple / record / int / bool / array /
/// type-level expressions.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NbeTerm {
    /// De Bruijn index (`0` = innermost bound variable).
    Var(u32),
    Unit,
    Bool(bool),
    Int(i64),
    /// Typed lambda `λ(x: param_ty). body`.
    Lam {
        param_ty: NbeTypeId,
        body: TermId,
    },
    /// Function application `fun arg`.
    App {
        fun: TermId,
        arg: TermId,
    },
    /// Let binding `let x: ty = value in body` (beta-reduced during evaluation).
    Let {
        ty: NbeTypeId,
        value: TermId,
        body: TermId,
    },
    UnOp {
        op: UnOp,
        operand: TermId,
    },
    BinOp {
        op: BinOp,
        lhs: TermId,
        rhs: TermId,
    },
    If {
        cond: TermId,
        then_br: TermId,
        else_br: TermId,
    },
    Tuple {
        start: u32,
        len: u32,
    },
    TupleProj {
        base: TermId,
        index: u32,
    },
    Record {
        start: u32,
        len: u32,
    },
    RecordProj {
        base: TermId,
        field: FieldTag,
    },
    Array {
        elem_ty: NbeTypeId,
        start: u32,
        len: u32,
    },
    ArrayIndex {
        base: TermId,
        index: TermId,
    },
    ArrayLen {
        base: TermId,
    },
    // --- First-class comptime / type-level terms ---
    TyUnit,
    TyBool,
    TyInt(IntKind),
    TyUniverse(u32),
    /// Dependent function type `Π(x: domain). codomain_body` (`codomain_body` binds `Var(0)`).
    TyPi {
        domain: TermId,
        codomain_body: TermId,
    },
    TyTuple {
        start: u32,
        len: u32,
    },
    TyRecord {
        start: u32,
        len: u32,
    },
    /// Fixed-length array type `[elem; len]` where `len` is a type-level const term.
    TyArray {
        elem: TermId,
        len: TermId,
    },
    /// Refined type `{ x: base | pred_body }` (`pred_body` binds `Var(0)`).
    TyRefined {
        base: TermId,
        pred_body: TermId,
    },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct LabelSpan {
    off: u32,
    len: u32,
}

/// Arena storing NbE surface terms, types, and interned field labels (**zero stored allocators**).
#[blaze::linear]
pub struct NbeArena<'id> {
    label_bytes: CompactVec<u8>,
    labels: CompactVec<LabelSpan>,
    types: CompactVec<NbeType>,
    ty_list: CompactVec<NbeTypeId>,
    ty_fields: CompactVec<NbeTypeField>,
    terms: CompactVec<NbeTerm>,
    term_list: CompactVec<TermId>,
    term_fields: CompactVec<NbeTermField>,
    _brand: PhantomData<Brand<'id>>,
}

impl fmt::Debug for NbeArena<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("NbeArena")
            .field("label_bytes", &self.label_bytes.as_slice())
            .field("labels", &self.labels.as_slice())
            .field("types", &self.types.as_slice())
            .field("ty_list", &self.ty_list.as_slice())
            .field("ty_fields", &self.ty_fields.as_slice())
            .field("terms", &self.terms.as_slice())
            .field("term_list", &self.term_list.as_slice())
            .field("term_fields", &self.term_fields.as_slice())
            .finish()
    }
}

impl<'id> NbeArena<'id> {
    /// Creates an empty NbE term/type arena.
    #[inline]
    pub const fn new() -> NbeArena<'id> {
        NbeArena {
            label_bytes: CompactVec::new(),
            labels: CompactVec::new(),
            types: CompactVec::new(),
            ty_list: CompactVec::new(),
            ty_fields: CompactVec::new(),
            terms: CompactVec::new(),
            term_list: CompactVec::new(),
            term_fields: CompactVec::new(),
            _brand: PhantomData,
        }
    }

    /// Interns a structural record field label.
    pub fn intern_field<A: Allocator>(
        &mut self,
        name: &str,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<FieldTag, NbeError> {
        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        with alloc = alloc_cap {
            let bytes = name.as_bytes();
            for (idx, span) in self.labels.as_slice().iter().enumerate() {
                if let Ok(r) = slice_range(span.off, span.len) {
                    if self.label_bytes.as_slice().get(r) == Some(bytes) {
                        return Ok(FieldTag(to_u32(idx)?));
                    }
                }
            }
            let off = to_u32(self.label_bytes.len())?;
            let len = to_u32(bytes.len())?;
            self.label_bytes
                .try_extend_from_slice(bytes)
                .map_err(|_| NbeError::AllocFailure)?;
            let id = to_u32(self.labels.len())?;
            self.labels
                .try_push(LabelSpan { off, len })
                .map_err(|_| NbeError::AllocFailure)?;
            Ok(FieldTag(id))
        }
    }

    /// Resolves a [`FieldTag`] to its UTF-8 bytes.
    pub fn field_bytes(&self, tag: FieldTag) -> Result<&[u8], NbeError> {
        let idx = to_usize(tag.0)?;
        let span = self.labels.as_slice().get(idx).ok_or(NbeError::InvalidIndex)?;
        let r = slice_range(span.off, span.len)?;
        self.label_bytes.as_slice().get(r).ok_or(NbeError::InvalidIndex)
    }

    /// Resolves a [`FieldTag`] to `&str`.
    pub fn field_str(&self, tag: FieldTag) -> Result<&str, NbeError> {
        core::str::from_utf8(self.field_bytes(tag)?).map_err(|_| NbeError::InvalidUtf8)
    }

    /// Appends an [`NbeType`] node.
    pub fn add_type<A: Allocator>(
        &mut self,
        ty: NbeType,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<NbeTypeId, NbeError> {
        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        with alloc = alloc_cap {
            let id = to_u32(self.types.len())?;
            self.types.try_push(ty).map_err(|_| NbeError::AllocFailure)?;
            Ok(NbeTypeId(id))
        }
    }

    /// Appends an arrow type `dom -> cod`.
    pub fn ty_arrow<A: Allocator>(
        &mut self,
        dom: NbeTypeId,
        cod: NbeTypeId,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<NbeTypeId, NbeError> {
        self.add_type(NbeType::Arrow { dom, cod }, alloc)
    }

    /// Appends a tuple type `(t0, t1, ...)`.
    pub fn ty_tuple<A: Allocator>(
        &mut self,
        elems: &[NbeTypeId],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<NbeTypeId, NbeError> {
        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        let branded_alloc = alloc;
        with alloc = alloc_cap {
            let start = to_u32(self.ty_list.len())?;
            let len = to_u32(elems.len())?;
            self.ty_list
                .try_extend_from_slice(elems)
                .map_err(|_| NbeError::AllocFailure)?;
            self.add_type(NbeType::Tuple { start, len }, branded_alloc)
        }
    }

    /// Appends a structural record type `{ label: ty, ... }` (sorted canonically by field label).
    pub fn ty_record<A: Allocator>(
        &mut self,
        fields: &[NbeTypeField],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<NbeTypeId, NbeError> {
        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        let branded_alloc = alloc;
        with alloc = alloc_cap {
            let start = to_u32(self.ty_fields.len())?;
            let len = to_u32(fields.len())?;
            self.ty_fields
                .try_extend_from_slice(fields)
                .map_err(|_| NbeError::AllocFailure)?;
            let range = slice_range(start, len)?;
            let label_bytes = self.label_bytes.as_slice();
            let labels = self.labels.as_slice();
            if let Some(slice) = self.ty_fields.as_mut_slice().get_mut(range) {
                slice.sort_unstable_by(|a, b| {
                    let ba = lookup_label_bytes(labels, label_bytes, a.label);
                    let bb = lookup_label_bytes(labels, label_bytes, b.label);
                    ba.cmp(bb)
                });
            }
            self.add_type(NbeType::Record { start, len }, branded_alloc)
        }
    }

    /// Appends an [`NbeTerm`] node.
    pub fn add_term<A: Allocator>(
        &mut self,
        term: NbeTerm,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<TermId, NbeError> {
        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        with alloc = alloc_cap {
            let id = to_u32(self.terms.len())?;
            self.terms.try_push(term).map_err(|_| NbeError::AllocFailure)?;
            Ok(TermId(id))
        }
    }

    /// Appends a tuple term `(e0, e1, ...)`.
    pub fn tuple<A: Allocator>(
        &mut self,
        elems: &[TermId],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<TermId, NbeError> {
        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        let branded_alloc = alloc;
        with alloc = alloc_cap {
            let start = to_u32(self.term_list.len())?;
            let len = to_u32(elems.len())?;
            self.term_list
                .try_extend_from_slice(elems)
                .map_err(|_| NbeError::AllocFailure)?;
            self.add_term(NbeTerm::Tuple { start, len }, branded_alloc)
        }
    }

    /// Appends a record term `{ label: term, ... }`.
    pub fn record<A: Allocator>(
        &mut self,
        fields: &[NbeTermField],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<TermId, NbeError> {
        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        let branded_alloc = alloc;
        with alloc = alloc_cap {
            let start = to_u32(self.term_fields.len())?;
            let len = to_u32(fields.len())?;
            self.term_fields
                .try_extend_from_slice(fields)
                .map_err(|_| NbeError::AllocFailure)?;
            self.add_term(NbeTerm::Record { start, len }, branded_alloc)
        }
    }

    /// Appends an array literal term `[e0, e1, ...]`.
    pub fn array<A: Allocator>(
        &mut self,
        elem_ty: NbeTypeId,
        elems: &[TermId],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<TermId, NbeError> {
        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        let branded_alloc = alloc;
        with alloc = alloc_cap {
            let start = to_u32(self.term_list.len())?;
            let len = to_u32(elems.len())?;
            self.term_list
                .try_extend_from_slice(elems)
                .map_err(|_| NbeError::AllocFailure)?;
            self.add_term(NbeTerm::Array { elem_ty, start, len }, branded_alloc)
        }
    }

    /// Appends a type-level tuple term `(T0, T1, ...)`.
    pub fn ty_level_tuple<A: Allocator>(
        &mut self,
        elems: &[TermId],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<TermId, NbeError> {
        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        let branded_alloc = alloc;
        with alloc = alloc_cap {
            let start = to_u32(self.term_list.len())?;
            let len = to_u32(elems.len())?;
            self.term_list
                .try_extend_from_slice(elems)
                .map_err(|_| NbeError::AllocFailure)?;
            self.add_term(NbeTerm::TyTuple { start, len }, branded_alloc)
        }
    }

    /// Appends a type-level record term `{ label: T, ... }`.
    pub fn ty_level_record<A: Allocator>(
        &mut self,
        fields: &[NbeTermField],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<TermId, NbeError> {
        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        let branded_alloc = alloc;
        with alloc = alloc_cap {
            let start = to_u32(self.term_fields.len())?;
            let len = to_u32(fields.len())?;
            self.term_fields
                .try_extend_from_slice(fields)
                .map_err(|_| NbeError::AllocFailure)?;
            self.add_term(NbeTerm::TyRecord { start, len }, branded_alloc)
        }
    }

    /// Reads an [`NbeType`] node.
    pub fn get_type(&self, id: NbeTypeId) -> Result<NbeType, NbeError> {
        let idx = to_usize(id.0)?;
        self.types.as_slice().get(idx).copied().ok_or(NbeError::InvalidIndex)
    }

    /// Reads an [`NbeTerm`] node.
    pub fn get_term(&self, id: TermId) -> Result<NbeTerm, NbeError> {
        let idx = to_usize(id.0)?;
        self.terms.as_slice().get(idx).copied().ok_or(NbeError::InvalidIndex)
    }

    fn type_slice(&self, start: u32, len: u32) -> Result<&[NbeTypeId], NbeError> {
        let r = slice_range(start, len)?;
        self.ty_list.as_slice().get(r).ok_or(NbeError::InvalidIndex)
    }

    fn type_field_slice(&self, start: u32, len: u32) -> Result<&[NbeTypeField], NbeError> {
        let r = slice_range(start, len)?;
        self.ty_fields.as_slice().get(r).ok_or(NbeError::InvalidIndex)
    }

    fn term_slice(&self, start: u32, len: u32) -> Result<&[TermId], NbeError> {
        let r = slice_range(start, len)?;
        self.term_list.as_slice().get(r).ok_or(NbeError::InvalidIndex)
    }

    fn term_field_slice(&self, start: u32, len: u32) -> Result<&[NbeTermField], NbeError> {
        let r = slice_range(start, len)?;
        self.term_fields.as_slice().get(r).ok_or(NbeError::InvalidIndex)
    }

    /// Lowers a closed named [`SemExpr`] from [`SemanticArena`] into a De Bruijn [`NbeTerm`] in
    /// `self` (bridge between alpha-equivalent semantic AST and NbE canonicalizer).
    pub fn lower_sem_expr<A: Allocator>(
        &mut self,
        sem: &SemanticArena<'id>,
        expr: ExprId,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<TermId, NbeError> {
        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        let any_ty = self.add_type(NbeType::Any, alloc)?;
        let mut scope = LinearGuard::new(CompactVec::<NameId>::new(), move |v| v.drop_with(alloc_cap));
        let branded_alloc = alloc;
        with alloc = alloc_cap {
            self.lower_sem_expr_rec(sem, expr, any_ty, &mut scope, 0, branded_alloc)
        }
    }

    fn lower_sem_expr_rec<A: Allocator>(
        &mut self,
        sem: &SemanticArena<'id>,
        expr: ExprId,
        any_ty: NbeTypeId,
        scope: &mut CompactVec<NameId>,
        depth: u32,
        branded_alloc: &BrandedAlloc<'id, A>,
    ) -> Result<TermId, NbeError>
    using alloc: Alloc<'_> {
        if depth >= 128 {
            return Err(NbeError::DepthExceeded);
        }
        let next_depth = depth.checked_add(1).ok_or(NbeError::DepthExceeded)?;
        let node = sem.expr_node(expr).map_err(|_| NbeError::LoweringFailed)?;
        match node.kind {
            SemExpr::Unit => self.add_term(NbeTerm::Unit, branded_alloc),
            SemExpr::Bool(b) => self.add_term(NbeTerm::Bool(b), branded_alloc),
            SemExpr::Int(v) => self.add_term(NbeTerm::Int(v), branded_alloc),
            SemExpr::Var(name) => {
                let s = scope.as_slice();
                let mut i = s.len();
                let mut db_idx: u32 = 0;
                while i > 0 {
                    i -= 1;
                    if s[i] == name {
                        return self.add_term(NbeTerm::Var(db_idx), branded_alloc);
                    }
                    db_idx = db_idx.checked_add(1).ok_or(NbeError::InvalidIndex)?;
                }
                Err(NbeError::LoweringFailed)
            }
            SemExpr::Unary { op, operand } => {
                let op_t = self.lower_sem_expr_rec(sem, operand, any_ty, scope, next_depth, branded_alloc)?;
                self.add_term(NbeTerm::UnOp { op, operand: op_t }, branded_alloc)
            }
            SemExpr::Binary { op, lhs, rhs } => {
                let l = self.lower_sem_expr_rec(sem, lhs, any_ty, scope, next_depth, branded_alloc)?;
                let r = self.lower_sem_expr_rec(sem, rhs, any_ty, scope, next_depth, branded_alloc)?;
                self.add_term(NbeTerm::BinOp { op, lhs: l, rhs: r }, branded_alloc)
            }
            SemExpr::Let { binder, value, body, .. } => {
                let v = self.lower_sem_expr_rec(sem, value, any_ty, scope, next_depth, branded_alloc)?;
                let saved = scope.len();
                scope.try_push(binder).map_err(|_| NbeError::AllocFailure)?;
                let b_res = self.lower_sem_expr_rec(sem, body, any_ty, scope, next_depth, branded_alloc);
                scope.truncate(saved);
                let b = b_res?;
                self.add_term(NbeTerm::Let { ty: any_ty, value: v, body: b }, branded_alloc)
            }
            SemExpr::Lambda { params_start, params_len, body, .. } => {
                let params = sem
                    .param_slice(params_start, params_len)
                    .map_err(|_| NbeError::LoweringFailed)?;
                let saved = scope.len();
                for p in params {
                    if scope.try_push(p.name).is_err() {
                        scope.truncate(saved);
                        return Err(NbeError::AllocFailure);
                    }
                }
                let b_res = self.lower_sem_expr_rec(sem, body, any_ty, scope, next_depth, branded_alloc);
                scope.truncate(saved);
                let mut cur = b_res?;
                // Multi-arg lambda curried right-to-left: |a, b| body => λa. λb. body
                let mut k = params.len();
                while k > 0 {
                    k -= 1;
                    cur = self.add_term(NbeTerm::Lam { param_ty: any_ty, body: cur }, branded_alloc)?;
                }
                Ok(cur)
            }
            SemExpr::Call { callee, args_start, args_len } => {
                let mut cur =
                    self.lower_sem_expr_rec(sem, callee, any_ty, scope, next_depth, branded_alloc)?;
                let args = sem
                    .expr_slice(args_start, args_len)
                    .map_err(|_| NbeError::LoweringFailed)?;
                for &arg in args {
                    let a = self.lower_sem_expr_rec(sem, arg, any_ty, scope, next_depth, branded_alloc)?;
                    cur = self.add_term(NbeTerm::App { fun: cur, arg: a }, branded_alloc)?;
                }
                Ok(cur)
            }
            SemExpr::If { cond, then_br, else_br } => {
                let c = self.lower_sem_expr_rec(sem, cond, any_ty, scope, next_depth, branded_alloc)?;
                let t = self.lower_sem_expr_rec(sem, then_br, any_ty, scope, next_depth, branded_alloc)?;
                let e = self.lower_sem_expr_rec(sem, else_br, any_ty, scope, next_depth, branded_alloc)?;
                self.add_term(NbeTerm::If { cond: c, then_br: t, else_br: e }, branded_alloc)
            }
            SemExpr::Tuple { start, len } => {
                let elems = sem.expr_slice(start, len).map_err(|_| NbeError::LoweringFailed)?;
                let mut lowered = LinearGuard::new(CompactVec::<TermId>::new(), move |v| {
                    v.drop_with(alloc)
                });
                for &e in elems {
                    let t = self.lower_sem_expr_rec(sem, e, any_ty, scope, next_depth, branded_alloc)?;
                    lowered.try_push(t).map_err(|_| NbeError::AllocFailure)?;
                }
                self.tuple(lowered.as_slice(), branded_alloc)
            }
            SemExpr::TupleProj { base, index } => {
                let b = self.lower_sem_expr_rec(sem, base, any_ty, scope, next_depth, branded_alloc)?;
                self.add_term(NbeTerm::TupleProj { base: b, index }, branded_alloc)
            }
            SemExpr::Record { start, len } => {
                let fields =
                    sem.record_expr_slice(start, len).map_err(|_| NbeError::LoweringFailed)?;
                let mut lowered = LinearGuard::new(CompactVec::<NbeTermField>::new(), move |v| {
                    v.drop_with(alloc)
                });
                for f in fields {
                    let label_s = sem.name_str(f.label).map_err(|_| NbeError::LoweringFailed)?;
                    let tag = self.intern_field(label_s, branded_alloc)?;
                    let v =
                        self.lower_sem_expr_rec(sem, f.value, any_ty, scope, next_depth, branded_alloc)?;
                    lowered
                        .try_push(NbeTermField { label: tag, term: v })
                        .map_err(|_| NbeError::AllocFailure)?;
                }
                self.record(lowered.as_slice(), branded_alloc)
            }
            SemExpr::RecordProj { base, field } => {
                let b = self.lower_sem_expr_rec(sem, base, any_ty, scope, next_depth, branded_alloc)?;
                let label_s = sem.name_str(field).map_err(|_| NbeError::LoweringFailed)?;
                let tag = self.intern_field(label_s, branded_alloc)?;
                self.add_term(NbeTerm::RecordProj { base: b, field: tag }, branded_alloc)
            }
            SemExpr::Array { start, len } => {
                let elems = sem.expr_slice(start, len).map_err(|_| NbeError::LoweringFailed)?;
                let mut lowered = LinearGuard::new(CompactVec::<TermId>::new(), move |v| {
                    v.drop_with(alloc)
                });
                for &e in elems {
                    let t = self.lower_sem_expr_rec(sem, e, any_ty, scope, next_depth, branded_alloc)?;
                    lowered.try_push(t).map_err(|_| NbeError::AllocFailure)?;
                }
                self.array(any_ty, lowered.as_slice(), branded_alloc)
            }
            SemExpr::ArrayIndex { base, index } => {
                let b = self.lower_sem_expr_rec(sem, base, any_ty, scope, next_depth, branded_alloc)?;
                let i = self.lower_sem_expr_rec(sem, index, any_ty, scope, next_depth, branded_alloc)?;
                self.add_term(NbeTerm::ArrayIndex { base: b, index: i }, branded_alloc)
            }
            SemExpr::Seq { first, second } => {
                // `first; second` lowers to `let _ = first in second` (shifting second's free vars).
                let f = self.lower_sem_expr_rec(sem, first, any_ty, scope, next_depth, branded_alloc)?;
                let saved = scope.len();
                // Sentinel binder that won't shadow any real name (`u32::MAX`).
                scope.try_push(NameId(u32::MAX)).map_err(|_| NbeError::AllocFailure)?;
                let s_res =
                    self.lower_sem_expr_rec(sem, second, any_ty, scope, next_depth, branded_alloc);
                scope.truncate(saved);
                let s = s_res?;
                self.add_term(NbeTerm::Let { ty: any_ty, value: f, body: s }, branded_alloc)
            }
            SemExpr::ItemRef(_) => Err(NbeError::LoweringFailed),
        }
    }

    /// Consumes and frees all arena buffers using `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        let NbeArena {
            label_bytes,
            labels,
            types,
            ty_list,
            ty_fields,
            terms,
            term_list,
            term_fields,
            ..
        } = self;
        let _g0 = LinearGuard::new(term_fields, move |v| v.drop_with(alloc_cap));
        let _g1 = LinearGuard::new(term_list, move |v| v.drop_with(alloc_cap));
        let _g2 = LinearGuard::new(terms, move |v| v.drop_with(alloc_cap));
        let _g3 = LinearGuard::new(ty_fields, move |v| v.drop_with(alloc_cap));
        let _g4 = LinearGuard::new(ty_list, move |v| v.drop_with(alloc_cap));
        let _g5 = LinearGuard::new(types, move |v| v.drop_with(alloc_cap));
        let _g6 = LinearGuard::new(labels, move |v| v.drop_with(alloc_cap));
        label_bytes.drop_with(alloc_cap);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for NbeArena<'id> {
    #[inline]
    fn drop_with(self, alloc: &'a BrandedAlloc<'id, A>) {
        self.free(alloc);
    }
}

#[inline]
fn lookup_label_bytes<'a>(labels: &[LabelSpan], bytes: &'a [u8], tag: FieldTag) -> &'a [u8] {
    let Ok(idx) = to_usize(tag.0) else {
        return &[];
    };
    let Some(span) = labels.get(idx) else {
        return &[];
    };
    let Ok(r) = slice_range(span.off, span.len) else {
        return &[];
    };
    bytes.get(r).unwrap_or(&[])
}

// ---------------------------------------------------------------------------
// 3. Semantic Domain (`Val` / `Neu` / `Env`) & Beta-Eta Normal Forms (`NormalTerm`)
// ---------------------------------------------------------------------------

/// Persistent cons-node for lexical evaluation environments (`O(1)` extension & capture).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct EnvNode {
    head: ValId,
    tail: EnvId,
}

/// Evaluated record field `(label, val)`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ValField {
    pub label: FieldTag,
    pub val: ValId,
}

/// Semantic domain value produced by [`NbeEngine::eval`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Val {
    Unit,
    Bool(bool),
    Int(i64),
    Closure {
        param_ty: NbeTypeId,
        env: EnvId,
        body: TermId,
    },
    Tuple {
        start: u32,
        len: u32,
    },
    Record {
        start: u32,
        len: u32,
    },
    Array {
        elem_ty: NbeTypeId,
        start: u32,
        len: u32,
    },
    // --- Evaluated type-level values ---
    TyUnit,
    TyBool,
    TyInt(IntKind),
    TyUniverse(u32),
    TyPi {
        domain: ValId,
        codomain_env: EnvId,
        codomain_body: TermId,
    },
    TyTuple {
        start: u32,
        len: u32,
    },
    TyRecord {
        start: u32,
        len: u32,
    },
    TyArray {
        elem: ValId,
        len: ValId,
    },
    TyRefined {
        base: ValId,
        pred_env: EnvId,
        pred_body: TermId,
    },
    /// Stuck computation on a bound neutral variable, annotated with its [`NbeTypeId`] for
    /// type-directed eta-expansion during reification.
    Neutral {
        ty: NbeTypeId,
        neu: NeuId,
    },
}

/// Neutral (stuck) elimination spine rooted at a De Bruijn level variable.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Neu {
    /// De Bruijn **level** (`0` = outermost binder; reifies at `depth` to index `depth - lvl - 1`).
    Var(u32),
    App {
        fun: NeuId,
        arg: ValId,
    },
    UnOp {
        op: UnOp,
        operand: NeuId,
    },
    BinOp {
        op: BinOp,
        lhs: ValId,
        rhs: ValId,
    },
    If {
        cond: NeuId,
        then_env: EnvId,
        then_br: TermId,
        else_env: EnvId,
        else_br: TermId,
    },
    TupleProj {
        base: NeuId,
        index: u32,
    },
    RecordProj {
        base: NeuId,
        field: FieldTag,
    },
    ArrayIndex {
        base: NeuId,
        index: ValId,
    },
    ArrayLen {
        base: NeuId,
    },
}

/// Field `(label, normal_term)` in a canonical [`NormalTerm::Record`] or [`NormalTerm::TyRecord`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct NormalField {
    pub label: FieldTag,
    pub term: NormalId,
}

/// Canonical beta-eta normal form produced by [`NbeEngine::reify`].
///
/// Uses De Bruijn indices (`Var(u32)`), canonically sorted record fields, and canonically ordered
/// operands for stuck commutative binary operators.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NormalTerm {
    /// De Bruijn index (`0` = innermost lambda/Pi/refinement binder).
    Var(u32),
    Unit,
    Bool(bool),
    Int(i64),
    Lam {
        param_ty: NbeTypeId,
        body: NormalId,
    },
    App {
        fun: NormalId,
        arg: NormalId,
    },
    UnOp {
        op: UnOp,
        operand: NormalId,
    },
    BinOp {
        op: BinOp,
        lhs: NormalId,
        rhs: NormalId,
    },
    If {
        cond: NormalId,
        then_br: NormalId,
        else_br: NormalId,
    },
    Tuple {
        start: u32,
        len: u32,
    },
    TupleProj {
        base: NormalId,
        index: u32,
    },
    Record {
        start: u32,
        len: u32,
    },
    RecordProj {
        base: NormalId,
        field: FieldTag,
    },
    Array {
        elem_ty: NbeTypeId,
        start: u32,
        len: u32,
    },
    ArrayIndex {
        base: NormalId,
        index: NormalId,
    },
    ArrayLen {
        base: NormalId,
    },
    // --- Canonical type-level normal forms ---
    TyUnit,
    TyBool,
    TyInt(IntKind),
    TyUniverse(u32),
    TyPi {
        domain: NormalId,
        codomain_body: NormalId,
    },
    TyTuple {
        start: u32,
        len: u32,
    },
    TyRecord {
        start: u32,
        len: u32,
    },
    TyArray {
        elem: NormalId,
        len: NormalId,
    },
    TyRefined {
        base: NormalId,
        pred_body: NormalId,
    },
}

// ---------------------------------------------------------------------------
// 4. NbE Evaluator & Reifier (`NbeEngine`)
// ---------------------------------------------------------------------------

/// Bounded, `#![no_std]`, zero-unsafe Normalization-by-Evaluation engine with **zero stored
/// allocators** (`BrandedAlloc` / `CompactVec` / `DropWith`).
#[blaze::linear]
pub struct NbeEngine<'id> {
    limits: NbeLimits,
    fuel_left: u32,
    envs: CompactVec<EnvNode>,
    vals: CompactVec<Val>,
    val_list: CompactVec<ValId>,
    val_fields: CompactVec<ValField>,
    neus: CompactVec<Neu>,
    normals: CompactVec<NormalTerm>,
    normal_list: CompactVec<NormalId>,
    normal_fields: CompactVec<NormalField>,
    _brand: PhantomData<Brand<'id>>,
}

impl fmt::Debug for NbeEngine<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("NbeEngine")
            .field("limits", &self.limits)
            .field("fuel_left", &self.fuel_left)
            .field("envs", &self.envs.as_slice())
            .field("vals", &self.vals.as_slice())
            .field("val_list", &self.val_list.as_slice())
            .field("val_fields", &self.val_fields.as_slice())
            .field("neus", &self.neus.as_slice())
            .field("normals", &self.normals.as_slice())
            .field("normal_list", &self.normal_list.as_slice())
            .field("normal_fields", &self.normal_fields.as_slice())
            .finish()
    }
}

impl<'id> NbeEngine<'id> {
    /// Creates a fresh NbE engine with explicit [`NbeLimits`].
    #[inline]
    pub const fn new(limits: NbeLimits) -> NbeEngine<'id> {
        NbeEngine {
            limits,
            fuel_left: limits.max_fuel,
            envs: CompactVec::new(),
            vals: CompactVec::new(),
            val_list: CompactVec::new(),
            val_fields: CompactVec::new(),
            neus: CompactVec::new(),
            normals: CompactVec::new(),
            normal_list: CompactVec::new(),
            normal_fields: CompactVec::new(),
            _brand: PhantomData,
        }
    }

    /// Remaining evaluation/reification fuel.
    #[inline]
    pub const fn fuel_left(&self) -> u32 {
        self.fuel_left
    }

    /// Resets fuel budget to `limits.max_fuel` (useful when normalizing multiple terms in one
    /// engine session).
    #[inline]
    pub fn reset_fuel(&mut self) {
        self.fuel_left = self.limits.max_fuel;
    }

    /// Reads an evaluated [`Val`] by handle.
    pub fn get_val(&self, id: ValId) -> Result<Val, NbeError> {
        let idx = to_usize(id.0)?;
        self.vals.as_slice().get(idx).copied().ok_or(NbeError::InvalidIndex)
    }

    /// Reads a canonical [`NormalTerm`] by handle.
    pub fn get_normal(&self, id: NormalId) -> Result<NormalTerm, NbeError> {
        let idx = to_usize(id.0)?;
        self.normals.as_slice().get(idx).copied().ok_or(NbeError::InvalidIndex)
    }

    #[inline]
    fn burn_fuel(&mut self) -> Result<(), NbeError> {
        match self.fuel_left.checked_sub(1) {
            Some(rem) => {
                self.fuel_left = rem;
                Ok(())
            }
            None => Err(NbeError::FuelExhausted),
        }
    }

    fn check_node_budget(&self) -> Result<(), NbeError> {
        let total = self
            .vals
            .len()
            .saturating_add(self.neus.len())
            .saturating_add(self.normals.len());
        let limit = to_usize(self.limits.max_nodes)?;
        if total >= limit {
            return Err(NbeError::NodeBudgetExceeded);
        }
        Ok(())
    }

    fn extend_env(
        &mut self,
        tail: EnvId,
        head: ValId,
    ) -> Result<EnvId, NbeError>
    using alloc: Alloc<'_> {
        let id = to_u32(self.envs.len())?;
        self.envs
            .try_push(EnvNode { head, tail })
            .map_err(|_| NbeError::AllocFailure)?;
        Ok(EnvId(id))
    }

    fn lookup_env(&self, mut env: EnvId, mut idx: u32) -> Result<ValId, NbeError> {
        loop {
            if env == EnvId::EMPTY {
                return Err(NbeError::UnboundVar { index: idx });
            }
            let node_idx = to_usize(env.0)?;
            let node = self.envs.as_slice().get(node_idx).ok_or(NbeError::InvalidIndex)?;
            if idx == 0 {
                return Ok(node.head);
            }
            idx -= 1;
            env = node.tail;
        }
    }

    fn push_val(&mut self, val: Val) -> Result<ValId, NbeError> using alloc: Alloc<'_> {
        self.check_node_budget()?;
        let id = to_u32(self.vals.len())?;
        self.vals.try_push(val).map_err(|_| NbeError::AllocFailure)?;
        Ok(ValId(id))
    }

    fn push_neu(&mut self, neu: Neu) -> Result<NeuId, NbeError> using alloc: Alloc<'_> {
        self.check_node_budget()?;
        let id = to_u32(self.neus.len())?;
        self.neus.try_push(neu).map_err(|_| NbeError::AllocFailure)?;
        Ok(NeuId(id))
    }

    fn push_normal(&mut self, norm: NormalTerm) -> Result<NormalId, NbeError> using alloc: Alloc<'_> {
        self.check_node_budget()?;
        let id = to_u32(self.normals.len())?;
        self.normals.try_push(norm).map_err(|_| NbeError::AllocFailure)?;
        Ok(NormalId(id))
    }

    /// Evaluates `term` in lexical environment `env` into a semantic domain [`ValId`].
    pub fn eval<A: Allocator>(
        &mut self,
        arena: &NbeArena<'id>,
        env: EnvId,
        term: TermId,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<ValId, NbeError> {
        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        with alloc = alloc_cap {
            self.eval_rec(arena, env, term, 0)
        }
    }

    /// Reifies semantic value `val` at De Bruijn level `depth` into a canonical beta-eta
    /// [`NormalId`].
    pub fn reify<A: Allocator>(
        &mut self,
        arena: &NbeArena<'id>,
        depth: u32,
        val: ValId,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<NormalId, NbeError> {
        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        with alloc = alloc_cap {
            self.reify_rec(arena, depth, val, 0)
        }
    }

    /// Full Normalization by Evaluation: `eval(EnvId::EMPTY, term)` followed by `reify(0, val)`.
    pub fn normalize<A: Allocator>(
        &mut self,
        arena: &NbeArena<'id>,
        term: TermId,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<NormalId, NbeError> {
        let val = self.eval(arena, EnvId::EMPTY, term, alloc)?;
        self.reify(arena, 0, val, alloc)
    }

    /// Evaluates and reifies `term`, then hashes the canonical [`NormalTerm`] into a
    /// [`SemanticItemId`].
    pub fn normalize_to_semantic_id<A: Allocator>(
        &mut self,
        arena: &NbeArena<'id>,
        term: TermId,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(NormalId, SemanticItemId), NbeError> {
        let norm = self.normalize(arena, term, alloc)?;
        let sid = self.semantic_id_of_normal(arena, norm)?;
        Ok((norm, sid))
    }

    fn eval_rec(
        &mut self,
        arena: &NbeArena<'id>,
        env: EnvId,
        term: TermId,
        depth: u32,
    ) -> Result<ValId, NbeError>
    using alloc: Alloc<'_> {
        self.burn_fuel()?;
        if depth >= self.limits.max_depth {
            return Err(NbeError::DepthExceeded);
        }
        let next_depth = depth.checked_add(1).ok_or(NbeError::DepthExceeded)?;
        let node = arena.get_term(term)?;
        match node {
            NbeTerm::Var(idx) => self.lookup_env(env, idx),
            NbeTerm::Unit => self.push_val(Val::Unit),
            NbeTerm::Bool(b) => self.push_val(Val::Bool(b)),
            NbeTerm::Int(v) => self.push_val(Val::Int(v)),
            NbeTerm::Lam { param_ty, body } => {
                self.push_val(Val::Closure { param_ty, env, body })
            }
            NbeTerm::App { fun, arg } => {
                let fv = self.eval_rec(arena, env, fun, next_depth)?;
                let av = self.eval_rec(arena, env, arg, next_depth)?;
                self.apply_val(arena, fv, av, next_depth)
            }
            NbeTerm::Let { value, body, .. } => {
                let vv = self.eval_rec(arena, env, value, next_depth)?;
                let child_env = self.extend_env(env, vv)?;
                self.eval_rec(arena, child_env, body, next_depth)
            }
            NbeTerm::UnOp { op, operand } => {
                let ov = self.eval_rec(arena, env, operand, next_depth)?;
                self.eval_unop(arena, op, ov)
            }
            NbeTerm::BinOp { op, lhs, rhs } => {
                let lv = self.eval_rec(arena, env, lhs, next_depth)?;
                let rv = self.eval_rec(arena, env, rhs, next_depth)?;
                self.eval_binop(op, lv, rv)
            }
            NbeTerm::If { cond, then_br, else_br } => {
                let cv = self.eval_rec(arena, env, cond, next_depth)?;
                match self.get_val(cv)? {
                    Val::Bool(true) => self.eval_rec(arena, env, then_br, next_depth),
                    Val::Bool(false) => self.eval_rec(arena, env, else_br, next_depth),
                    Val::Neutral { neu, .. } => {
                        let if_neu = self.push_neu(
                            Neu::If {
                                cond: neu,
                                then_env: env,
                                then_br,
                                else_env: env,
                                else_br,
                            },
                        )?;
                        let any_ty = self.find_any_or_first_type(arena);
                        self.push_val(Val::Neutral { ty: any_ty, neu: if_neu })
                    }
                    _ => Err(NbeError::TypeMismatch),
                }
            }
            NbeTerm::Tuple { start, len } => {
                let elems = arena.term_slice(start, len)?;
                let mut tmp =
                    LinearGuard::new(CompactVec::<ValId>::new(), move |v| v.drop_with(alloc));
                for &e in elems {
                    let v = self.eval_rec(arena, env, e, next_depth)?;
                    tmp.try_push(v).map_err(|_| NbeError::AllocFailure)?;
                }
                let v_start = to_u32(self.val_list.len())?;
                let v_len = to_u32(tmp.len())?;
                self.val_list
                    .try_extend_from_slice(tmp.as_slice())
                    .map_err(|_| NbeError::AllocFailure)?;
                self.push_val(Val::Tuple { start: v_start, len: v_len })
            }
            NbeTerm::TupleProj { base, index } => {
                let bv = self.eval_rec(arena, env, base, next_depth)?;
                self.project_tuple(arena, bv, index)
            }
            NbeTerm::Record { start, len } => {
                let fields = arena.term_field_slice(start, len)?;
                let mut tmp =
                    LinearGuard::new(CompactVec::<ValField>::new(), move |v| v.drop_with(alloc));
                for f in fields {
                    let v = self.eval_rec(arena, env, f.term, next_depth)?;
                    tmp.try_push(ValField { label: f.label, val: v })
                        .map_err(|_| NbeError::AllocFailure)?;
                }
                tmp.as_mut_slice().sort_unstable_by(|a, b| {
                    let ba = arena.field_bytes(a.label).unwrap_or(&[]);
                    let bb = arena.field_bytes(b.label).unwrap_or(&[]);
                    ba.cmp(bb)
                });
                let f_start = to_u32(self.val_fields.len())?;
                let f_len = to_u32(tmp.len())?;
                self.val_fields
                    .try_extend_from_slice(tmp.as_slice())
                    .map_err(|_| NbeError::AllocFailure)?;
                self.push_val(Val::Record { start: f_start, len: f_len })
            }
            NbeTerm::RecordProj { base, field } => {
                let bv = self.eval_rec(arena, env, base, next_depth)?;
                self.project_record(arena, bv, field)
            }
            NbeTerm::Array { elem_ty, start, len } => {
                let elems = arena.term_slice(start, len)?;
                let mut tmp =
                    LinearGuard::new(CompactVec::<ValId>::new(), move |v| v.drop_with(alloc));
                for &e in elems {
                    let v = self.eval_rec(arena, env, e, next_depth)?;
                    tmp.try_push(v).map_err(|_| NbeError::AllocFailure)?;
                }
                let v_start = to_u32(self.val_list.len())?;
                let v_len = to_u32(tmp.len())?;
                self.val_list
                    .try_extend_from_slice(tmp.as_slice())
                    .map_err(|_| NbeError::AllocFailure)?;
                self.push_val(Val::Array { elem_ty, start: v_start, len: v_len })
            }
            NbeTerm::ArrayIndex { base, index } => {
                let bv = self.eval_rec(arena, env, base, next_depth)?;
                let iv = self.eval_rec(arena, env, index, next_depth)?;
                self.index_array(arena, bv, iv)
            }
            NbeTerm::ArrayLen { base } => {
                let bv = self.eval_rec(arena, env, base, next_depth)?;
                match self.get_val(bv)? {
                    Val::Array { len, .. } => self.push_val(Val::Int(i64::from(len))),
                    Val::Neutral { neu, .. } => {
                        let ln = self.push_neu(Neu::ArrayLen { base: neu })?;
                        let any_ty = self.find_any_or_first_type(arena);
                        self.push_val(Val::Neutral { ty: any_ty, neu: ln })
                    }
                    _ => Err(NbeError::TypeMismatch),
                }
            }
            NbeTerm::TyUnit => self.push_val(Val::TyUnit),
            NbeTerm::TyBool => self.push_val(Val::TyBool),
            NbeTerm::TyInt(k) => self.push_val(Val::TyInt(k)),
            NbeTerm::TyUniverse(u) => self.push_val(Val::TyUniverse(u)),
            NbeTerm::TyPi { domain, codomain_body } => {
                let dom_v = self.eval_rec(arena, env, domain, next_depth)?;
                self.push_val(
                    Val::TyPi { domain: dom_v, codomain_env: env, codomain_body },
                )
            }
            NbeTerm::TyTuple { start, len } => {
                let elems = arena.term_slice(start, len)?;
                let mut tmp =
                    LinearGuard::new(CompactVec::<ValId>::new(), move |v| v.drop_with(alloc));
                for &e in elems {
                    let v = self.eval_rec(arena, env, e, next_depth)?;
                    tmp.try_push(v).map_err(|_| NbeError::AllocFailure)?;
                }
                let v_start = to_u32(self.val_list.len())?;
                let v_len = to_u32(tmp.len())?;
                self.val_list
                    .try_extend_from_slice(tmp.as_slice())
                    .map_err(|_| NbeError::AllocFailure)?;
                self.push_val(Val::TyTuple { start: v_start, len: v_len })
            }
            NbeTerm::TyRecord { start, len } => {
                let fields = arena.term_field_slice(start, len)?;
                let mut tmp =
                    LinearGuard::new(CompactVec::<ValField>::new(), move |v| v.drop_with(alloc));
                for f in fields {
                    let v = self.eval_rec(arena, env, f.term, next_depth)?;
                    tmp.try_push(ValField { label: f.label, val: v })
                        .map_err(|_| NbeError::AllocFailure)?;
                }
                tmp.as_mut_slice().sort_unstable_by(|a, b| {
                    let ba = arena.field_bytes(a.label).unwrap_or(&[]);
                    let bb = arena.field_bytes(b.label).unwrap_or(&[]);
                    ba.cmp(bb)
                });
                let f_start = to_u32(self.val_fields.len())?;
                let f_len = to_u32(tmp.len())?;
                self.val_fields
                    .try_extend_from_slice(tmp.as_slice())
                    .map_err(|_| NbeError::AllocFailure)?;
                self.push_val(Val::TyRecord { start: f_start, len: f_len })
            }
            NbeTerm::TyArray { elem, len } => {
                let ev = self.eval_rec(arena, env, elem, next_depth)?;
                let lv = self.eval_rec(arena, env, len, next_depth)?;
                self.push_val(Val::TyArray { elem: ev, len: lv })
            }
            NbeTerm::TyRefined { base, pred_body } => {
                let bv = self.eval_rec(arena, env, base, next_depth)?;
                self.push_val(Val::TyRefined { base: bv, pred_env: env, pred_body })
            }
        }
    }

    fn apply_val(
        &mut self,
        arena: &NbeArena<'id>,
        fun: ValId,
        arg: ValId,
        depth: u32,
    ) -> Result<ValId, NbeError>
    using alloc: Alloc<'_> {
        self.burn_fuel()?;
        match self.get_val(fun)? {
            Val::Closure { env, body, .. } => {
                let child_env = self.extend_env(env, arg)?;
                self.eval_rec(arena, child_env, body, depth)
            }
            Val::Neutral { ty, neu } => {
                let result_ty = match arena.get_type(ty)? {
                    NbeType::Arrow { cod, .. } => cod,
                    NbeType::Any => ty,
                    _ => return Err(NbeError::TypeMismatch),
                };
                let app_neu = self.push_neu(Neu::App { fun: neu, arg })?;
                self.push_val(Val::Neutral { ty: result_ty, neu: app_neu })
            }
            _ => Err(NbeError::TypeMismatch),
        }
    }

    fn eval_unop(
        &mut self,
        arena: &NbeArena<'id>,
        op: UnOp,
        operand: ValId,
    ) -> Result<ValId, NbeError>
    using alloc: Alloc<'_> {
        match (op, self.get_val(operand)?) {
            (UnOp::Neg, Val::Int(v)) => {
                let r = v.checked_neg().ok_or(NbeError::ArithmeticOverflow)?;
                self.push_val(Val::Int(r))
            }
            (UnOp::BitNot, Val::Int(v)) => self.push_val(Val::Int(!v)),
            (UnOp::Not, Val::Bool(b)) => self.push_val(Val::Bool(!b)),
            (_, Val::Neutral { ty, neu }) => {
                let n = self.push_neu(Neu::UnOp { op, operand: neu })?;
                let _ = arena;
                self.push_val(Val::Neutral { ty, neu: n })
            }
            _ => Err(NbeError::TypeMismatch),
        }
    }

    fn eval_binop(
        &mut self,
        op: BinOp,
        lhs: ValId,
        rhs: ValId,
    ) -> Result<ValId, NbeError>
    using alloc: Alloc<'_> {
        let lv = self.get_val(lhs)?;
        let rv = self.get_val(rhs)?;
        match (op, lv, rv) {
            (BinOp::Add, Val::Int(a), Val::Int(b)) => {
                let r = a.checked_add(b).ok_or(NbeError::ArithmeticOverflow)?;
                self.push_val(Val::Int(r))
            }
            (BinOp::Sub, Val::Int(a), Val::Int(b)) => {
                let r = a.checked_sub(b).ok_or(NbeError::ArithmeticOverflow)?;
                self.push_val(Val::Int(r))
            }
            (BinOp::Mul, Val::Int(a), Val::Int(b)) => {
                let r = a.checked_mul(b).ok_or(NbeError::ArithmeticOverflow)?;
                self.push_val(Val::Int(r))
            }
            (BinOp::Div, Val::Int(a), Val::Int(b)) => {
                if b == 0 {
                    return Err(NbeError::DivisionByZero);
                }
                let r = a.checked_div(b).ok_or(NbeError::ArithmeticOverflow)?;
                self.push_val(Val::Int(r))
            }
            (BinOp::Rem, Val::Int(a), Val::Int(b)) => {
                if b == 0 {
                    return Err(NbeError::DivisionByZero);
                }
                let r = a.checked_rem(b).ok_or(NbeError::ArithmeticOverflow)?;
                self.push_val(Val::Int(r))
            }
            (BinOp::BitAnd, Val::Int(a), Val::Int(b)) => self.push_val(Val::Int(a & b)),
            (BinOp::BitOr, Val::Int(a), Val::Int(b)) => self.push_val(Val::Int(a | b)),
            (BinOp::BitXor, Val::Int(a), Val::Int(b)) => self.push_val(Val::Int(a ^ b)),
            (BinOp::Shl, Val::Int(a), Val::Int(b)) => {
                let shift = u32::try_from(b).map_err(|_| NbeError::ArithmeticOverflow)?;
                let r = a.checked_shl(shift).ok_or(NbeError::ArithmeticOverflow)?;
                self.push_val(Val::Int(r))
            }
            (BinOp::Shr, Val::Int(a), Val::Int(b)) => {
                let shift = u32::try_from(b).map_err(|_| NbeError::ArithmeticOverflow)?;
                let r = a.checked_shr(shift).ok_or(NbeError::ArithmeticOverflow)?;
                self.push_val(Val::Int(r))
            }
            (BinOp::And, Val::Bool(a), Val::Bool(b)) => self.push_val(Val::Bool(a && b)),
            (BinOp::Or, Val::Bool(a), Val::Bool(b)) => self.push_val(Val::Bool(a || b)),
            (BinOp::Eq, Val::Int(a), Val::Int(b)) => self.push_val(Val::Bool(a == b)),
            (BinOp::Ne, Val::Int(a), Val::Int(b)) => self.push_val(Val::Bool(a != b)),
            (BinOp::Eq, Val::Bool(a), Val::Bool(b)) => self.push_val(Val::Bool(a == b)),
            (BinOp::Ne, Val::Bool(a), Val::Bool(b)) => self.push_val(Val::Bool(a != b)),
            (BinOp::Lt, Val::Int(a), Val::Int(b)) => self.push_val(Val::Bool(a < b)),
            (BinOp::Le, Val::Int(a), Val::Int(b)) => self.push_val(Val::Bool(a <= b)),
            (BinOp::Gt, Val::Int(a), Val::Int(b)) => self.push_val(Val::Bool(a > b)),
            (BinOp::Ge, Val::Int(a), Val::Int(b)) => self.push_val(Val::Bool(a >= b)),
            (_, Val::Neutral { ty, .. }, _) | (_, _, Val::Neutral { ty, .. }) => {
                let n = self.push_neu(Neu::BinOp { op, lhs, rhs })?;
                self.push_val(Val::Neutral { ty, neu: n })
            }
            _ => Err(NbeError::TypeMismatch),
        }
    }

    fn project_tuple(
        &mut self,
        arena: &NbeArena<'id>,
        base: ValId,
        index: u32,
    ) -> Result<ValId, NbeError>
    using alloc: Alloc<'_> {
        match self.get_val(base)? {
            Val::Tuple { start, len } => {
                let slice = self
                    .val_list
                    .as_slice()
                    .get(slice_range(start, len)?)
                    .ok_or(NbeError::InvalidIndex)?;
                let idx = to_usize(index)?;
                slice.get(idx).copied().ok_or(NbeError::IndexOutOfBounds)
            }
            Val::Neutral { ty, neu } => {
                let proj_ty = match arena.get_type(ty)? {
                    NbeType::Tuple { start, len } => {
                        let tys = arena.type_slice(start, len)?;
                        let idx = to_usize(index)?;
                        tys.get(idx).copied().ok_or(NbeError::IndexOutOfBounds)?
                    }
                    NbeType::Any => ty,
                    _ => return Err(NbeError::TypeMismatch),
                };
                let n = self.push_neu(Neu::TupleProj { base: neu, index })?;
                self.push_val(Val::Neutral { ty: proj_ty, neu: n })
            }
            _ => Err(NbeError::TypeMismatch),
        }
    }

    fn project_record(
        &mut self,
        arena: &NbeArena<'id>,
        base: ValId,
        field: FieldTag,
    ) -> Result<ValId, NbeError>
    using alloc: Alloc<'_> {
        let target_bytes = arena.field_bytes(field)?;
        match self.get_val(base)? {
            Val::Record { start, len } => {
                let slice = self
                    .val_fields
                    .as_slice()
                    .get(slice_range(start, len)?)
                    .ok_or(NbeError::InvalidIndex)?;
                for f in slice {
                    if arena.field_bytes(f.label)? == target_bytes {
                        return Ok(f.val);
                    }
                }
                Err(NbeError::MissingField)
            }
            Val::Neutral { ty, neu } => {
                let proj_ty = match arena.get_type(ty)? {
                    NbeType::Record { start, len } => {
                        let fields = arena.type_field_slice(start, len)?;
                        let mut found = None;
                        for f in fields {
                            if arena.field_bytes(f.label)? == target_bytes {
                                found = Some(f.ty);
                                break;
                            }
                        }
                        found.ok_or(NbeError::MissingField)?
                    }
                    NbeType::Any => ty,
                    _ => return Err(NbeError::TypeMismatch),
                };
                let n = self.push_neu(Neu::RecordProj { base: neu, field })?;
                self.push_val(Val::Neutral { ty: proj_ty, neu: n })
            }
            _ => Err(NbeError::TypeMismatch),
        }
    }

    fn index_array(
        &mut self,
        arena: &NbeArena<'id>,
        base: ValId,
        index: ValId,
    ) -> Result<ValId, NbeError>
    using alloc: Alloc<'_> {
        match (self.get_val(base)?, self.get_val(index)?) {
            (Val::Array { start, len, .. }, Val::Int(idx_i64)) => {
                let idx = usize::try_from(idx_i64).map_err(|_| NbeError::IndexOutOfBounds)?;
                let slice = self
                    .val_list
                    .as_slice()
                    .get(slice_range(start, len)?)
                    .ok_or(NbeError::InvalidIndex)?;
                slice.get(idx).copied().ok_or(NbeError::IndexOutOfBounds)
            }
            (Val::Neutral { ty, neu }, _) => {
                let elem_ty = match arena.get_type(ty)? {
                    NbeType::Array { elem } => elem,
                    NbeType::Any => ty,
                    _ => return Err(NbeError::TypeMismatch),
                };
                let n = self.push_neu(Neu::ArrayIndex { base: neu, index })?;
                self.push_val(Val::Neutral { ty: elem_ty, neu: n })
            }
            _ => Err(NbeError::TypeMismatch),
        }
    }

    fn find_any_or_first_type(&self, arena: &NbeArena<'id>) -> NbeTypeId {
        for (i, t) in arena.types.as_slice().iter().enumerate() {
            if matches!(t, NbeType::Any) {
                if let Ok(id) = to_u32(i) {
                    return NbeTypeId(id);
                }
            }
        }
        NbeTypeId(0)
    }

    fn reify_rec(
        &mut self,
        arena: &NbeArena<'id>,
        depth: u32,
        val: ValId,
        rec_depth: u32,
    ) -> Result<NormalId, NbeError>
    using alloc: Alloc<'_> {
        self.burn_fuel()?;
        if rec_depth >= self.limits.max_depth {
            return Err(NbeError::DepthExceeded);
        }
        let next_rec = rec_depth.checked_add(1).ok_or(NbeError::DepthExceeded)?;
        match self.get_val(val)? {
            Val::Unit => self.push_normal(NormalTerm::Unit),
            Val::Bool(b) => self.push_normal(NormalTerm::Bool(b)),
            Val::Int(v) => self.push_normal(NormalTerm::Int(v)),
            Val::Closure { param_ty, .. } => {
                let var_neu = self.push_neu(Neu::Var(depth))?;
                let var_val = self.push_val(Val::Neutral { ty: param_ty, neu: var_neu })?;
                let body_val = self.apply_val(arena, val, var_val, next_rec)?;
                let child_depth = depth.checked_add(1).ok_or(NbeError::DepthExceeded)?;
                let body_nf = self.reify_rec(arena, child_depth, body_val, next_rec)?;
                self.push_normal(NormalTerm::Lam { param_ty, body: body_nf })
            }
            Val::Tuple { start, len } => {
                let mut vals_copy =
                    LinearGuard::new(CompactVec::<ValId>::new(), move |v| v.drop_with(alloc));
                let slice = self
                    .val_list
                    .as_slice()
                    .get(slice_range(start, len)?)
                    .ok_or(NbeError::InvalidIndex)?;
                vals_copy
                    .try_extend_from_slice(slice)
                    .map_err(|_| NbeError::AllocFailure)?;

                let mut norms =
                    LinearGuard::new(CompactVec::<NormalId>::new(), move |v| v.drop_with(alloc));
                for &v in vals_copy.as_slice() {
                    let nf = self.reify_rec(arena, depth, v, next_rec)?;
                    norms.try_push(nf).map_err(|_| NbeError::AllocFailure)?;
                }
                let n_start = to_u32(self.normal_list.len())?;
                let n_len = to_u32(norms.len())?;
                self.normal_list
                    .try_extend_from_slice(norms.as_slice())
                    .map_err(|_| NbeError::AllocFailure)?;
                self.push_normal(NormalTerm::Tuple { start: n_start, len: n_len })
            }
            Val::Record { start, len } => {
                let mut fields_copy =
                    LinearGuard::new(CompactVec::<ValField>::new(), move |v| v.drop_with(alloc));
                let slice = self
                    .val_fields
                    .as_slice()
                    .get(slice_range(start, len)?)
                    .ok_or(NbeError::InvalidIndex)?;
                fields_copy
                    .try_extend_from_slice(slice)
                    .map_err(|_| NbeError::AllocFailure)?;

                let mut norms =
                    LinearGuard::new(CompactVec::<NormalField>::new(), move |v| v.drop_with(alloc));
                for f in fields_copy.as_slice() {
                    let nf = self.reify_rec(arena, depth, f.val, next_rec)?;
                    norms
                        .try_push(NormalField { label: f.label, term: nf })
                        .map_err(|_| NbeError::AllocFailure)?;
                }
                norms.as_mut_slice().sort_unstable_by(|a, b| {
                    let ba = arena.field_bytes(a.label).unwrap_or(&[]);
                    let bb = arena.field_bytes(b.label).unwrap_or(&[]);
                    ba.cmp(bb)
                });
                let n_start = to_u32(self.normal_fields.len())?;
                let n_len = to_u32(norms.len())?;
                self.normal_fields
                    .try_extend_from_slice(norms.as_slice())
                    .map_err(|_| NbeError::AllocFailure)?;
                self.push_normal(NormalTerm::Record { start: n_start, len: n_len })
            }
            Val::Array { elem_ty, start, len } => {
                let mut vals_copy =
                    LinearGuard::new(CompactVec::<ValId>::new(), move |v| v.drop_with(alloc));
                let slice = self
                    .val_list
                    .as_slice()
                    .get(slice_range(start, len)?)
                    .ok_or(NbeError::InvalidIndex)?;
                vals_copy
                    .try_extend_from_slice(slice)
                    .map_err(|_| NbeError::AllocFailure)?;

                let mut norms =
                    LinearGuard::new(CompactVec::<NormalId>::new(), move |v| v.drop_with(alloc));
                for &v in vals_copy.as_slice() {
                    let nf = self.reify_rec(arena, depth, v, next_rec)?;
                    norms.try_push(nf).map_err(|_| NbeError::AllocFailure)?;
                }
                let n_start = to_u32(self.normal_list.len())?;
                let n_len = to_u32(norms.len())?;
                self.normal_list
                    .try_extend_from_slice(norms.as_slice())
                    .map_err(|_| NbeError::AllocFailure)?;
                self.push_normal(
                    NormalTerm::Array { elem_ty, start: n_start, len: n_len },
                )
            }
            Val::TyUnit => self.push_normal(NormalTerm::TyUnit),
            Val::TyBool => self.push_normal(NormalTerm::TyBool),
            Val::TyInt(k) => self.push_normal(NormalTerm::TyInt(k)),
            Val::TyUniverse(u) => self.push_normal(NormalTerm::TyUniverse(u)),
            Val::TyPi { domain, codomain_env, codomain_body } => {
                let dom_nf = self.reify_rec(arena, depth, domain, next_rec)?;
                let any_ty = self.find_any_or_first_type(arena);
                let var_neu = self.push_neu(Neu::Var(depth))?;
                let var_val = self.push_val(Val::Neutral { ty: any_ty, neu: var_neu })?;
                let child_env = self.extend_env(codomain_env, var_val)?;
                let cod_val = self.eval_rec(arena, child_env, codomain_body, next_rec)?;
                let child_depth = depth.checked_add(1).ok_or(NbeError::DepthExceeded)?;
                let cod_nf = self.reify_rec(arena, child_depth, cod_val, next_rec)?;
                self.push_normal(
                    NormalTerm::TyPi { domain: dom_nf, codomain_body: cod_nf },
                )
            }
            Val::TyTuple { start, len } => {
                let mut vals_copy =
                    LinearGuard::new(CompactVec::<ValId>::new(), move |v| v.drop_with(alloc));
                let slice = self
                    .val_list
                    .as_slice()
                    .get(slice_range(start, len)?)
                    .ok_or(NbeError::InvalidIndex)?;
                vals_copy
                    .try_extend_from_slice(slice)
                    .map_err(|_| NbeError::AllocFailure)?;

                let mut norms =
                    LinearGuard::new(CompactVec::<NormalId>::new(), move |v| v.drop_with(alloc));
                for &v in vals_copy.as_slice() {
                    let nf = self.reify_rec(arena, depth, v, next_rec)?;
                    norms.try_push(nf).map_err(|_| NbeError::AllocFailure)?;
                }
                let n_start = to_u32(self.normal_list.len())?;
                let n_len = to_u32(norms.len())?;
                self.normal_list
                    .try_extend_from_slice(norms.as_slice())
                    .map_err(|_| NbeError::AllocFailure)?;
                self.push_normal(NormalTerm::TyTuple { start: n_start, len: n_len })
            }
            Val::TyRecord { start, len } => {
                let mut fields_copy =
                    LinearGuard::new(CompactVec::<ValField>::new(), move |v| v.drop_with(alloc));
                let slice = self
                    .val_fields
                    .as_slice()
                    .get(slice_range(start, len)?)
                    .ok_or(NbeError::InvalidIndex)?;
                fields_copy
                    .try_extend_from_slice(slice)
                    .map_err(|_| NbeError::AllocFailure)?;

                let mut norms =
                    LinearGuard::new(CompactVec::<NormalField>::new(), move |v| v.drop_with(alloc));
                for f in fields_copy.as_slice() {
                    let nf = self.reify_rec(arena, depth, f.val, next_rec)?;
                    norms
                        .try_push(NormalField { label: f.label, term: nf })
                        .map_err(|_| NbeError::AllocFailure)?;
                }
                norms.as_mut_slice().sort_unstable_by(|a, b| {
                    let ba = arena.field_bytes(a.label).unwrap_or(&[]);
                    let bb = arena.field_bytes(b.label).unwrap_or(&[]);
                    ba.cmp(bb)
                });
                let n_start = to_u32(self.normal_fields.len())?;
                let n_len = to_u32(norms.len())?;
                self.normal_fields
                    .try_extend_from_slice(norms.as_slice())
                    .map_err(|_| NbeError::AllocFailure)?;
                self.push_normal(NormalTerm::TyRecord { start: n_start, len: n_len })
            }
            Val::TyArray { elem, len } => {
                let elem_nf = self.reify_rec(arena, depth, elem, next_rec)?;
                let len_nf = self.reify_rec(arena, depth, len, next_rec)?;
                self.push_normal(NormalTerm::TyArray { elem: elem_nf, len: len_nf })
            }
            Val::TyRefined { base, pred_env, pred_body } => {
                let base_nf = self.reify_rec(arena, depth, base, next_rec)?;
                let any_ty = self.find_any_or_first_type(arena);
                let var_neu = self.push_neu(Neu::Var(depth))?;
                let var_val = self.push_val(Val::Neutral { ty: any_ty, neu: var_neu })?;
                let child_env = self.extend_env(pred_env, var_val)?;
                let pred_val = self.eval_rec(arena, child_env, pred_body, next_rec)?;
                let child_depth = depth.checked_add(1).ok_or(NbeError::DepthExceeded)?;
                let pred_nf = self.reify_rec(arena, child_depth, pred_val, next_rec)?;
                self.push_normal(
                    NormalTerm::TyRefined { base: base_nf, pred_body: pred_nf },
                )
            }
            // --- Type-directed eta-expansion on Neutrals! ---
            Val::Neutral { ty, neu } => {
                let ty_node = arena.get_type(ty).unwrap_or(NbeType::Any);
                match ty_node {
                    NbeType::Unit => self.push_normal(NormalTerm::Unit),
                    NbeType::Arrow { dom, cod } => {
                        let var_neu = self.push_neu(Neu::Var(depth))?;
                        let var_val =
                            self.push_val(Val::Neutral { ty: dom, neu: var_neu })?;
                        let app_neu =
                            self.push_neu(Neu::App { fun: neu, arg: var_val })?;
                        let app_val =
                            self.push_val(Val::Neutral { ty: cod, neu: app_neu })?;
                        let child_depth = depth.checked_add(1).ok_or(NbeError::DepthExceeded)?;
                        let body_nf =
                            self.reify_rec(arena, child_depth, app_val, next_rec)?;
                        self.push_normal(NormalTerm::Lam { param_ty: dom, body: body_nf })
                    }
                    NbeType::Tuple { start, len } => {
                        let elem_tys = arena.type_slice(start, len)?;
                        let mut norms = LinearGuard::new(
                            CompactVec::<NormalId>::new(),
                            move |v| v.drop_with(alloc),
                        );
                        for (i, &elem_ty) in elem_tys.iter().enumerate() {
                            let idx = to_u32(i)?;
                            let proj_neu =
                                self.push_neu(Neu::TupleProj { base: neu, index: idx })?;
                            let proj_val = self
                                .push_val(Val::Neutral { ty: elem_ty, neu: proj_neu })?;
                            let nf = self.reify_rec(arena, depth, proj_val, next_rec)?;
                            norms.try_push(nf).map_err(|_| NbeError::AllocFailure)?;
                        }
                        let n_start = to_u32(self.normal_list.len())?;
                        let n_len = to_u32(norms.len())?;
                        self.normal_list
                            .try_extend_from_slice(norms.as_slice())
                            .map_err(|_| NbeError::AllocFailure)?;
                        self.push_normal(NormalTerm::Tuple { start: n_start, len: n_len })
                    }
                    NbeType::Record { start, len } => {
                        let rec_fields = arena.type_field_slice(start, len)?;
                        let mut norms = LinearGuard::new(
                            CompactVec::<NormalField>::new(),
                            move |v| v.drop_with(alloc),
                        );
                        for f in rec_fields {
                            let proj_neu = self
                                .push_neu(Neu::RecordProj { base: neu, field: f.label })?;
                            let proj_val = self
                                .push_val(Val::Neutral { ty: f.ty, neu: proj_neu })?;
                            let nf = self.reify_rec(arena, depth, proj_val, next_rec)?;
                            norms
                                .try_push(NormalField { label: f.label, term: nf })
                                .map_err(|_| NbeError::AllocFailure)?;
                        }
                        norms.as_mut_slice().sort_unstable_by(|a, b| {
                            let ba = arena.field_bytes(a.label).unwrap_or(&[]);
                            let bb = arena.field_bytes(b.label).unwrap_or(&[]);
                            ba.cmp(bb)
                        });
                        let n_start = to_u32(self.normal_fields.len())?;
                        let n_len = to_u32(norms.len())?;
                        self.normal_fields
                            .try_extend_from_slice(norms.as_slice())
                            .map_err(|_| NbeError::AllocFailure)?;
                        self.push_normal(NormalTerm::Record { start: n_start, len: n_len })
                    }
                    NbeType::Any
                    | NbeType::Bool
                    | NbeType::Int(_)
                    | NbeType::Universe(_)
                    | NbeType::Array { .. } => self.reify_neu(arena, depth, neu, next_rec),
                }
            }
        }
    }

    fn reify_neu(
        &mut self,
        arena: &NbeArena<'id>,
        depth: u32,
        neu_id: NeuId,
        rec_depth: u32,
    ) -> Result<NormalId, NbeError>
    using alloc: Alloc<'_> {
        self.burn_fuel()?;
        if rec_depth >= self.limits.max_depth {
            return Err(NbeError::DepthExceeded);
        }
        let next_rec = rec_depth.checked_add(1).ok_or(NbeError::DepthExceeded)?;
        let idx = to_usize(neu_id.0)?;
        let neu = self.neus.as_slice().get(idx).copied().ok_or(NbeError::InvalidIndex)?;
        match neu {
            Neu::Var(lvl) => {
                // Convert De Bruijn level `lvl` to De Bruijn index `depth - lvl - 1`.
                let db_idx = depth
                    .checked_sub(lvl)
                    .and_then(|d| d.checked_sub(1))
                    .ok_or(NbeError::InvalidIndex)?;
                self.push_normal(NormalTerm::Var(db_idx))
            }
            Neu::App { fun, arg } => {
                let fun_nf = self.reify_neu(arena, depth, fun, next_rec)?;
                let arg_nf = self.reify_rec(arena, depth, arg, next_rec)?;
                self.push_normal(NormalTerm::App { fun: fun_nf, arg: arg_nf })
            }
            Neu::UnOp { op, operand } => {
                let op_nf = self.reify_neu(arena, depth, operand, next_rec)?;
                self.push_normal(NormalTerm::UnOp { op, operand: op_nf })
            }
            Neu::BinOp { op, lhs, rhs } => {
                let l_nf = self.reify_rec(arena, depth, lhs, next_rec)?;
                let r_nf = self.reify_rec(arena, depth, rhs, next_rec)?;
                let (a_nf, b_nf) = if op.is_commutative() {
                    let ord = self.cmp_normal(arena, l_nf, r_nf, 0)?;
                    if ord == Ordering::Greater { (r_nf, l_nf) } else { (l_nf, r_nf) }
                } else {
                    (l_nf, r_nf)
                };
                self.push_normal(NormalTerm::BinOp { op, lhs: a_nf, rhs: b_nf })
            }
            Neu::If { cond, then_env, then_br, else_env, else_br } => {
                let c_nf = self.reify_neu(arena, depth, cond, next_rec)?;
                let t_val = self.eval_rec(arena, then_env, then_br, next_rec)?;
                let e_val = self.eval_rec(arena, else_env, else_br, next_rec)?;
                let t_nf = self.reify_rec(arena, depth, t_val, next_rec)?;
                let e_nf = self.reify_rec(arena, depth, e_val, next_rec)?;
                self.push_normal(
                    NormalTerm::If { cond: c_nf, then_br: t_nf, else_br: e_nf },
                )
            }
            Neu::TupleProj { base, index } => {
                let b_nf = self.reify_neu(arena, depth, base, next_rec)?;
                self.push_normal(NormalTerm::TupleProj { base: b_nf, index })
            }
            Neu::RecordProj { base, field } => {
                let b_nf = self.reify_neu(arena, depth, base, next_rec)?;
                self.push_normal(NormalTerm::RecordProj { base: b_nf, field })
            }
            Neu::ArrayIndex { base, index } => {
                let b_nf = self.reify_neu(arena, depth, base, next_rec)?;
                let i_nf = self.reify_rec(arena, depth, index, next_rec)?;
                self.push_normal(NormalTerm::ArrayIndex { base: b_nf, index: i_nf })
            }
            Neu::ArrayLen { base } => {
                let b_nf = self.reify_neu(arena, depth, base, next_rec)?;
                self.push_normal(NormalTerm::ArrayLen { base: b_nf })
            }
        }
    }

    /// Structural equality check between two canonical [`NormalTerm`] trees.
    pub fn normal_terms_equal(
        &self,
        arena: &NbeArena<'id>,
        a: NormalId,
        b: NormalId,
    ) -> Result<bool, NbeError> {
        Ok(self.cmp_normal(arena, a, b, 0)? == Ordering::Equal)
    }

    fn cmp_normal(
        &self,
        arena: &NbeArena<'id>,
        a: NormalId,
        b: NormalId,
        depth: u32,
    ) -> Result<Ordering, NbeError> {
        if depth >= self.limits.max_depth {
            return Err(NbeError::DepthExceeded);
        }
        let next_depth = depth.checked_add(1).ok_or(NbeError::DepthExceeded)?;
        let na = self.get_normal(a)?;
        let nb = self.get_normal(b)?;
        let tag_ord = normal_tag(na).cmp(&normal_tag(nb));
        if tag_ord != Ordering::Equal {
            return Ok(tag_ord);
        }
        match (na, nb) {
            (NormalTerm::Var(x), NormalTerm::Var(y)) => Ok(x.cmp(&y)),
            (NormalTerm::Unit, NormalTerm::Unit) => Ok(Ordering::Equal),
            (NormalTerm::Bool(x), NormalTerm::Bool(y)) => Ok(x.cmp(&y)),
            (NormalTerm::Int(x), NormalTerm::Int(y)) => Ok(x.cmp(&y)),
            (
                NormalTerm::Lam { param_ty: ta, body: ba },
                NormalTerm::Lam { param_ty: tb, body: bb },
            ) => {
                let to = self.cmp_nbe_type(arena, ta, tb, next_depth)?;
                if to != Ordering::Equal {
                    return Ok(to);
                }
                self.cmp_normal(arena, ba, bb, next_depth)
            }
            (NormalTerm::App { fun: fa, arg: aa }, NormalTerm::App { fun: fb, arg: ab }) => {
                let fo = self.cmp_normal(arena, fa, fb, next_depth)?;
                if fo != Ordering::Equal {
                    return Ok(fo);
                }
                self.cmp_normal(arena, aa, ab, next_depth)
            }
            (
                NormalTerm::UnOp { op: oa, operand: xa },
                NormalTerm::UnOp { op: ob, operand: xb },
            ) => {
                let oo = oa.tag().cmp(&ob.tag());
                if oo != Ordering::Equal {
                    return Ok(oo);
                }
                self.cmp_normal(arena, xa, xb, next_depth)
            }
            (
                NormalTerm::BinOp { op: oa, lhs: la, rhs: ra },
                NormalTerm::BinOp { op: ob, lhs: lb, rhs: rb },
            ) => {
                let oo = oa.tag().cmp(&ob.tag());
                if oo != Ordering::Equal {
                    return Ok(oo);
                }
                let lo = self.cmp_normal(arena, la, lb, next_depth)?;
                if lo != Ordering::Equal {
                    return Ok(lo);
                }
                self.cmp_normal(arena, ra, rb, next_depth)
            }
            (
                NormalTerm::If { cond: ca, then_br: ta, else_br: ea },
                NormalTerm::If { cond: cb, then_br: tb, else_br: eb },
            ) => {
                let co = self.cmp_normal(arena, ca, cb, next_depth)?;
                if co != Ordering::Equal {
                    return Ok(co);
                }
                let to = self.cmp_normal(arena, ta, tb, next_depth)?;
                if to != Ordering::Equal {
                    return Ok(to);
                }
                self.cmp_normal(arena, ea, eb, next_depth)
            }
            (
                NormalTerm::Tuple { start: sa, len: la },
                NormalTerm::Tuple { start: sb, len: lb },
            )
            | (
                NormalTerm::TyTuple { start: sa, len: la },
                NormalTerm::TyTuple { start: sb, len: lb },
            ) => self.cmp_normal_list(arena, sa, la, sb, lb, next_depth),
            (
                NormalTerm::TupleProj { base: ba, index: ia },
                NormalTerm::TupleProj { base: bb, index: ib },
            ) => {
                let bo = self.cmp_normal(arena, ba, bb, next_depth)?;
                if bo != Ordering::Equal {
                    return Ok(bo);
                }
                Ok(ia.cmp(&ib))
            }
            (
                NormalTerm::Record { start: sa, len: la },
                NormalTerm::Record { start: sb, len: lb },
            )
            | (
                NormalTerm::TyRecord { start: sa, len: la },
                NormalTerm::TyRecord { start: sb, len: lb },
            ) => self.cmp_normal_fields(arena, sa, la, sb, lb, next_depth),
            (
                NormalTerm::RecordProj { base: ba, field: fa },
                NormalTerm::RecordProj { base: bb, field: fb },
            ) => {
                let bo = self.cmp_normal(arena, ba, bb, next_depth)?;
                if bo != Ordering::Equal {
                    return Ok(bo);
                }
                Ok(arena.field_bytes(fa)?.cmp(arena.field_bytes(fb)?))
            }
            (
                NormalTerm::Array { elem_ty: ta, start: sa, len: la },
                NormalTerm::Array { elem_ty: tb, start: sb, len: lb },
            ) => {
                let to = self.cmp_nbe_type(arena, ta, tb, next_depth)?;
                if to != Ordering::Equal {
                    return Ok(to);
                }
                self.cmp_normal_list(arena, sa, la, sb, lb, next_depth)
            }
            (
                NormalTerm::ArrayIndex { base: ba, index: ia },
                NormalTerm::ArrayIndex { base: bb, index: ib },
            ) => {
                let bo = self.cmp_normal(arena, ba, bb, next_depth)?;
                if bo != Ordering::Equal {
                    return Ok(bo);
                }
                self.cmp_normal(arena, ia, ib, next_depth)
            }
            (NormalTerm::ArrayLen { base: ba }, NormalTerm::ArrayLen { base: bb }) => {
                self.cmp_normal(arena, ba, bb, next_depth)
            }
            (NormalTerm::TyUnit, NormalTerm::TyUnit)
            | (NormalTerm::TyBool, NormalTerm::TyBool) => Ok(Ordering::Equal),
            (NormalTerm::TyInt(ka), NormalTerm::TyInt(kb)) => Ok(ka.tag().cmp(&kb.tag())),
            (NormalTerm::TyUniverse(ua), NormalTerm::TyUniverse(ub)) => Ok(ua.cmp(&ub)),
            (
                NormalTerm::TyPi { domain: da, codomain_body: ca },
                NormalTerm::TyPi { domain: db, codomain_body: cb },
            ) => {
                let do_ = self.cmp_normal(arena, da, db, next_depth)?;
                if do_ != Ordering::Equal {
                    return Ok(do_);
                }
                self.cmp_normal(arena, ca, cb, next_depth)
            }
            (
                NormalTerm::TyArray { elem: ea, len: la },
                NormalTerm::TyArray { elem: eb, len: lb },
            ) => {
                let eo = self.cmp_normal(arena, ea, eb, next_depth)?;
                if eo != Ordering::Equal {
                    return Ok(eo);
                }
                self.cmp_normal(arena, la, lb, next_depth)
            }
            (
                NormalTerm::TyRefined { base: ba, pred_body: pa },
                NormalTerm::TyRefined { base: bb, pred_body: pb },
            ) => {
                let bo = self.cmp_normal(arena, ba, bb, next_depth)?;
                if bo != Ordering::Equal {
                    return Ok(bo);
                }
                self.cmp_normal(arena, pa, pb, next_depth)
            }
            _ => Ok(Ordering::Equal),
        }
    }

    fn cmp_normal_list(
        &self,
        arena: &NbeArena<'id>,
        sa: u32,
        la: u32,
        sb: u32,
        lb: u32,
        depth: u32,
    ) -> Result<Ordering, NbeError> {
        let len_ord = la.cmp(&lb);
        if len_ord != Ordering::Equal {
            return Ok(len_ord);
        }
        let slice_a = self
            .normal_list
            .as_slice()
            .get(slice_range(sa, la)?)
            .ok_or(NbeError::InvalidIndex)?;
        let slice_b = self
            .normal_list
            .as_slice()
            .get(slice_range(sb, lb)?)
            .ok_or(NbeError::InvalidIndex)?;
        for (&xa, &xb) in slice_a.iter().zip(slice_b.iter()) {
            let o = self.cmp_normal(arena, xa, xb, depth)?;
            if o != Ordering::Equal {
                return Ok(o);
            }
        }
        Ok(Ordering::Equal)
    }

    fn cmp_normal_fields(
        &self,
        arena: &NbeArena<'id>,
        sa: u32,
        la: u32,
        sb: u32,
        lb: u32,
        depth: u32,
    ) -> Result<Ordering, NbeError> {
        let len_ord = la.cmp(&lb);
        if len_ord != Ordering::Equal {
            return Ok(len_ord);
        }
        let slice_a = self
            .normal_fields
            .as_slice()
            .get(slice_range(sa, la)?)
            .ok_or(NbeError::InvalidIndex)?;
        let slice_b = self
            .normal_fields
            .as_slice()
            .get(slice_range(sb, lb)?)
            .ok_or(NbeError::InvalidIndex)?;
        for (fa, fb) in slice_a.iter().zip(slice_b.iter()) {
            let lo = arena.field_bytes(fa.label)?.cmp(arena.field_bytes(fb.label)?);
            if lo != Ordering::Equal {
                return Ok(lo);
            }
            let to = self.cmp_normal(arena, fa.term, fb.term, depth)?;
            if to != Ordering::Equal {
                return Ok(to);
            }
        }
        Ok(Ordering::Equal)
    }

    fn cmp_nbe_type(
        &self,
        arena: &NbeArena<'id>,
        a: NbeTypeId,
        b: NbeTypeId,
        depth: u32,
    ) -> Result<Ordering, NbeError> {
        if depth >= self.limits.max_depth {
            return Err(NbeError::DepthExceeded);
        }
        let next_depth = depth.checked_add(1).ok_or(NbeError::DepthExceeded)?;
        let ta = arena.get_type(a)?;
        let tb = arena.get_type(b)?;
        let tag_ord = nbe_type_tag(ta).cmp(&nbe_type_tag(tb));
        if tag_ord != Ordering::Equal {
            return Ok(tag_ord);
        }
        match (ta, tb) {
            (NbeType::Int(ka), NbeType::Int(kb)) => Ok(ka.tag().cmp(&kb.tag())),
            (NbeType::Universe(ua), NbeType::Universe(ub)) => Ok(ua.cmp(&ub)),
            (NbeType::Arrow { dom: da, cod: ca }, NbeType::Arrow { dom: db, cod: cb }) => {
                let do_ = self.cmp_nbe_type(arena, da, db, next_depth)?;
                if do_ != Ordering::Equal {
                    return Ok(do_);
                }
                self.cmp_nbe_type(arena, ca, cb, next_depth)
            }
            (NbeType::Tuple { start: sa, len: la }, NbeType::Tuple { start: sb, len: lb }) => {
                let len_ord = la.cmp(&lb);
                if len_ord != Ordering::Equal {
                    return Ok(len_ord);
                }
                let slice_a = arena.type_slice(sa, la)?;
                let slice_b = arena.type_slice(sb, lb)?;
                for (&xa, &xb) in slice_a.iter().zip(slice_b.iter()) {
                    let o = self.cmp_nbe_type(arena, xa, xb, next_depth)?;
                    if o != Ordering::Equal {
                        return Ok(o);
                    }
                }
                Ok(Ordering::Equal)
            }
            (NbeType::Record { start: sa, len: la }, NbeType::Record { start: sb, len: lb }) => {
                let len_ord = la.cmp(&lb);
                if len_ord != Ordering::Equal {
                    return Ok(len_ord);
                }
                let slice_a = arena.type_field_slice(sa, la)?;
                let slice_b = arena.type_field_slice(sb, lb)?;
                for (fa, fb) in slice_a.iter().zip(slice_b.iter()) {
                    let lo = arena.field_bytes(fa.label)?.cmp(arena.field_bytes(fb.label)?);
                    if lo != Ordering::Equal {
                        return Ok(lo);
                    }
                    let to = self.cmp_nbe_type(arena, fa.ty, fb.ty, next_depth)?;
                    if to != Ordering::Equal {
                        return Ok(to);
                    }
                }
                Ok(Ordering::Equal)
            }
            (NbeType::Array { elem: ea }, NbeType::Array { elem: eb }) => {
                self.cmp_nbe_type(arena, ea, eb, next_depth)
            }
            _ => Ok(Ordering::Equal),
        }
    }

    /// Quotes a canonical [`NormalTerm`] back into a surface [`NbeTerm`] inside `arena`.
    ///
    /// Used to verify soundness (`eval(e) == eval(normal_to_term(nbe(e)))`) and idempotence
    /// (`nbe(normal_to_term(nbe(e))) == nbe(e)`).
    pub fn normal_to_term<A: Allocator>(
        &self,
        arena: &mut NbeArena<'id>,
        norm: NormalId,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<TermId, NbeError> {
        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        let branded_alloc = alloc;
        with alloc = alloc_cap {
            self.normal_to_term_rec(arena, norm, 0, branded_alloc)
        }
    }

    fn normal_to_term_rec<A: Allocator>(
        &self,
        arena: &mut NbeArena<'id>,
        norm: NormalId,
        depth: u32,
        branded_alloc: &BrandedAlloc<'id, A>,
    ) -> Result<TermId, NbeError>
    using alloc: Alloc<'_> {
        if depth >= self.limits.max_depth {
            return Err(NbeError::DepthExceeded);
        }
        let next_depth = depth.checked_add(1).ok_or(NbeError::DepthExceeded)?;
        match self.get_normal(norm)? {
            NormalTerm::Var(i) => arena.add_term(NbeTerm::Var(i), branded_alloc),
            NormalTerm::Unit => arena.add_term(NbeTerm::Unit, branded_alloc),
            NormalTerm::Bool(b) => arena.add_term(NbeTerm::Bool(b), branded_alloc),
            NormalTerm::Int(v) => arena.add_term(NbeTerm::Int(v), branded_alloc),
            NormalTerm::Lam { param_ty, body } => {
                let b = self.normal_to_term_rec(arena, body, next_depth, branded_alloc)?;
                arena.add_term(NbeTerm::Lam { param_ty, body: b }, branded_alloc)
            }
            NormalTerm::App { fun, arg } => {
                let f = self.normal_to_term_rec(arena, fun, next_depth, branded_alloc)?;
                let a = self.normal_to_term_rec(arena, arg, next_depth, branded_alloc)?;
                arena.add_term(NbeTerm::App { fun: f, arg: a }, branded_alloc)
            }
            NormalTerm::UnOp { op, operand } => {
                let x = self.normal_to_term_rec(arena, operand, next_depth, branded_alloc)?;
                arena.add_term(NbeTerm::UnOp { op, operand: x }, branded_alloc)
            }
            NormalTerm::BinOp { op, lhs, rhs } => {
                let l = self.normal_to_term_rec(arena, lhs, next_depth, branded_alloc)?;
                let r = self.normal_to_term_rec(arena, rhs, next_depth, branded_alloc)?;
                arena.add_term(NbeTerm::BinOp { op, lhs: l, rhs: r }, branded_alloc)
            }
            NormalTerm::If { cond, then_br, else_br } => {
                let c = self.normal_to_term_rec(arena, cond, next_depth, branded_alloc)?;
                let t = self.normal_to_term_rec(arena, then_br, next_depth, branded_alloc)?;
                let e = self.normal_to_term_rec(arena, else_br, next_depth, branded_alloc)?;
                arena.add_term(NbeTerm::If { cond: c, then_br: t, else_br: e }, branded_alloc)
            }
            NormalTerm::Tuple { start, len } => {
                let slice = self
                    .normal_list
                    .as_slice()
                    .get(slice_range(start, len)?)
                    .ok_or(NbeError::InvalidIndex)?;
                let mut tmp =
                    LinearGuard::new(CompactVec::<TermId>::new(), move |v| v.drop_with(alloc));
                for &n in slice {
                    let t = self.normal_to_term_rec(arena, n, next_depth, branded_alloc)?;
                    tmp.try_push(t).map_err(|_| NbeError::AllocFailure)?;
                }
                arena.tuple(tmp.as_slice(), branded_alloc)
            }
            NormalTerm::TupleProj { base, index } => {
                let b = self.normal_to_term_rec(arena, base, next_depth, branded_alloc)?;
                arena.add_term(NbeTerm::TupleProj { base: b, index }, branded_alloc)
            }
            NormalTerm::Record { start, len } => {
                let slice = self
                    .normal_fields
                    .as_slice()
                    .get(slice_range(start, len)?)
                    .ok_or(NbeError::InvalidIndex)?;
                let mut tmp =
                    LinearGuard::new(CompactVec::<NbeTermField>::new(), move |v| v.drop_with(alloc));
                for f in slice {
                    let t = self.normal_to_term_rec(arena, f.term, next_depth, branded_alloc)?;
                    tmp.try_push(NbeTermField { label: f.label, term: t })
                        .map_err(|_| NbeError::AllocFailure)?;
                }
                arena.record(tmp.as_slice(), branded_alloc)
            }
            NormalTerm::RecordProj { base, field } => {
                let b = self.normal_to_term_rec(arena, base, next_depth, branded_alloc)?;
                arena.add_term(NbeTerm::RecordProj { base: b, field }, branded_alloc)
            }
            NormalTerm::Array { elem_ty, start, len } => {
                let slice = self
                    .normal_list
                    .as_slice()
                    .get(slice_range(start, len)?)
                    .ok_or(NbeError::InvalidIndex)?;
                let mut tmp =
                    LinearGuard::new(CompactVec::<TermId>::new(), move |v| v.drop_with(alloc));
                for &n in slice {
                    let t = self.normal_to_term_rec(arena, n, next_depth, branded_alloc)?;
                    tmp.try_push(t).map_err(|_| NbeError::AllocFailure)?;
                }
                arena.array(elem_ty, tmp.as_slice(), branded_alloc)
            }
            NormalTerm::ArrayIndex { base, index } => {
                let b = self.normal_to_term_rec(arena, base, next_depth, branded_alloc)?;
                let i = self.normal_to_term_rec(arena, index, next_depth, branded_alloc)?;
                arena.add_term(NbeTerm::ArrayIndex { base: b, index: i }, branded_alloc)
            }
            NormalTerm::ArrayLen { base } => {
                let b = self.normal_to_term_rec(arena, base, next_depth, branded_alloc)?;
                arena.add_term(NbeTerm::ArrayLen { base: b }, branded_alloc)
            }
            NormalTerm::TyUnit => arena.add_term(NbeTerm::TyUnit, branded_alloc),
            NormalTerm::TyBool => arena.add_term(NbeTerm::TyBool, branded_alloc),
            NormalTerm::TyInt(k) => arena.add_term(NbeTerm::TyInt(k), branded_alloc),
            NormalTerm::TyUniverse(u) => arena.add_term(NbeTerm::TyUniverse(u), branded_alloc),
            NormalTerm::TyPi { domain, codomain_body } => {
                let d = self.normal_to_term_rec(arena, domain, next_depth, branded_alloc)?;
                let c = self.normal_to_term_rec(arena, codomain_body, next_depth, branded_alloc)?;
                arena.add_term(NbeTerm::TyPi { domain: d, codomain_body: c }, branded_alloc)
            }
            NormalTerm::TyTuple { start, len } => {
                let slice = self
                    .normal_list
                    .as_slice()
                    .get(slice_range(start, len)?)
                    .ok_or(NbeError::InvalidIndex)?;
                let mut tmp =
                    LinearGuard::new(CompactVec::<TermId>::new(), move |v| v.drop_with(alloc));
                for &n in slice {
                    let t = self.normal_to_term_rec(arena, n, next_depth, branded_alloc)?;
                    tmp.try_push(t).map_err(|_| NbeError::AllocFailure)?;
                }
                arena.ty_level_tuple(tmp.as_slice(), branded_alloc)
            }
            NormalTerm::TyRecord { start, len } => {
                let slice = self
                    .normal_fields
                    .as_slice()
                    .get(slice_range(start, len)?)
                    .ok_or(NbeError::InvalidIndex)?;
                let mut tmp =
                    LinearGuard::new(CompactVec::<NbeTermField>::new(), move |v| v.drop_with(alloc));
                for f in slice {
                    let t = self.normal_to_term_rec(arena, f.term, next_depth, branded_alloc)?;
                    tmp.try_push(NbeTermField { label: f.label, term: t })
                        .map_err(|_| NbeError::AllocFailure)?;
                }
                arena.ty_level_record(tmp.as_slice(), branded_alloc)
            }
            NormalTerm::TyArray { elem, len } => {
                let e = self.normal_to_term_rec(arena, elem, next_depth, branded_alloc)?;
                let l = self.normal_to_term_rec(arena, len, next_depth, branded_alloc)?;
                arena.add_term(NbeTerm::TyArray { elem: e, len: l }, branded_alloc)
            }
            NormalTerm::TyRefined { base, pred_body } => {
                let b = self.normal_to_term_rec(arena, base, next_depth, branded_alloc)?;
                let p = self.normal_to_term_rec(arena, pred_body, next_depth, branded_alloc)?;
                arena.add_term(NbeTerm::TyRefined { base: b, pred_body: p }, branded_alloc)
            }
        }
    }

    /// Computes the canonical BLAKE3 [`SemanticItemId`] of a beta-eta [`NormalTerm`].
    pub fn semantic_id_of_normal(
        &self,
        arena: &NbeArena<'id>,
        root: NormalId,
    ) -> Result<SemanticItemId, NbeError> {
        let digest = self.hash_normal_rec(arena, root, 0)?;
        Ok(SemanticItemId::from_bytes(digest))
    }

    fn hash_normal_rec(
        &self,
        arena: &NbeArena<'id>,
        id: NormalId,
        depth: u32,
    ) -> Result<[u8; 32], NbeError> {
        if depth >= self.limits.max_depth {
            return Err(NbeError::DepthExceeded);
        }
        let next_depth = depth.checked_add(1).ok_or(NbeError::DepthExceeded)?;
        let node = self.get_normal(id)?;
        let mut h = Hasher::new_derive_key(DOMAIN_NBE_NORMAL_TERM);
        h.update(&[normal_tag(node)]);
        match node {
            NormalTerm::Var(i) => {
                h.update(&i.to_le_bytes());
            }
            NormalTerm::Unit | NormalTerm::TyUnit | NormalTerm::TyBool => {}
            NormalTerm::Bool(b) => {
                h.update(&[u8::from(b)]);
            }
            NormalTerm::Int(v) => {
                h.update(&v.to_le_bytes());
            }
            NormalTerm::Lam { param_ty, body } => {
                let td = self.hash_nbe_type(arena, param_ty, next_depth)?;
                let bd = self.hash_normal_rec(arena, body, next_depth)?;
                h.update(&td);
                h.update(&bd);
            }
            NormalTerm::App { fun, arg } => {
                let fd = self.hash_normal_rec(arena, fun, next_depth)?;
                let ad = self.hash_normal_rec(arena, arg, next_depth)?;
                h.update(&fd);
                h.update(&ad);
            }
            NormalTerm::UnOp { op, operand } => {
                h.update(&[op.tag()]);
                let xd = self.hash_normal_rec(arena, operand, next_depth)?;
                h.update(&xd);
            }
            NormalTerm::BinOp { op, lhs, rhs } => {
                h.update(&[op.tag()]);
                let ld = self.hash_normal_rec(arena, lhs, next_depth)?;
                let rd = self.hash_normal_rec(arena, rhs, next_depth)?;
                if op.is_commutative() && rd < ld {
                    h.update(&rd);
                    h.update(&ld);
                } else {
                    h.update(&ld);
                    h.update(&rd);
                }
            }
            NormalTerm::If { cond, then_br, else_br } => {
                let cd = self.hash_normal_rec(arena, cond, next_depth)?;
                let td = self.hash_normal_rec(arena, then_br, next_depth)?;
                let ed = self.hash_normal_rec(arena, else_br, next_depth)?;
                h.update(&cd);
                h.update(&td);
                h.update(&ed);
            }
            NormalTerm::Tuple { start, len } | NormalTerm::TyTuple { start, len } => {
                h.update(&len.to_le_bytes());
                let slice = self
                    .normal_list
                    .as_slice()
                    .get(slice_range(start, len)?)
                    .ok_or(NbeError::InvalidIndex)?;
                for &e in slice {
                    let ed = self.hash_normal_rec(arena, e, next_depth)?;
                    h.update(&ed);
                }
            }
            NormalTerm::TupleProj { base, index } => {
                let bd = self.hash_normal_rec(arena, base, next_depth)?;
                h.update(&bd);
                h.update(&index.to_le_bytes());
            }
            NormalTerm::Record { start, len } | NormalTerm::TyRecord { start, len } => {
                h.update(&len.to_le_bytes());
                let slice = self
                    .normal_fields
                    .as_slice()
                    .get(slice_range(start, len)?)
                    .ok_or(NbeError::InvalidIndex)?;
                for f in slice {
                    let fb = arena.field_bytes(f.label)?;
                    hash_len_bytes(&mut h, fb);
                    let td = self.hash_normal_rec(arena, f.term, next_depth)?;
                    h.update(&td);
                }
            }
            NormalTerm::RecordProj { base, field } => {
                let bd = self.hash_normal_rec(arena, base, next_depth)?;
                h.update(&bd);
                hash_len_bytes(&mut h, arena.field_bytes(field)?);
            }
            NormalTerm::Array { elem_ty, start, len } => {
                let td = self.hash_nbe_type(arena, elem_ty, next_depth)?;
                h.update(&td);
                h.update(&len.to_le_bytes());
                let slice = self
                    .normal_list
                    .as_slice()
                    .get(slice_range(start, len)?)
                    .ok_or(NbeError::InvalidIndex)?;
                for &e in slice {
                    let ed = self.hash_normal_rec(arena, e, next_depth)?;
                    h.update(&ed);
                }
            }
            NormalTerm::ArrayIndex { base, index } => {
                let bd = self.hash_normal_rec(arena, base, next_depth)?;
                let id_d = self.hash_normal_rec(arena, index, next_depth)?;
                h.update(&bd);
                h.update(&id_d);
            }
            NormalTerm::ArrayLen { base } => {
                let bd = self.hash_normal_rec(arena, base, next_depth)?;
                h.update(&bd);
            }
            NormalTerm::TyInt(k) => {
                h.update(&[k.tag()]);
            }
            NormalTerm::TyUniverse(u) => {
                h.update(&u.to_le_bytes());
            }
            NormalTerm::TyPi { domain, codomain_body } => {
                let dd = self.hash_normal_rec(arena, domain, next_depth)?;
                let cd = self.hash_normal_rec(arena, codomain_body, next_depth)?;
                h.update(&dd);
                h.update(&cd);
            }
            NormalTerm::TyArray { elem, len } => {
                let ed = self.hash_normal_rec(arena, elem, next_depth)?;
                let ld = self.hash_normal_rec(arena, len, next_depth)?;
                h.update(&ed);
                h.update(&ld);
            }
            NormalTerm::TyRefined { base, pred_body } => {
                let bd = self.hash_normal_rec(arena, base, next_depth)?;
                let pd = self.hash_normal_rec(arena, pred_body, next_depth)?;
                h.update(&bd);
                h.update(&pd);
            }
        }
        Ok(h.finalize())
    }

    fn hash_nbe_type(
        &self,
        arena: &NbeArena<'id>,
        id: NbeTypeId,
        depth: u32,
    ) -> Result<[u8; 32], NbeError> {
        if depth >= self.limits.max_depth {
            return Err(NbeError::DepthExceeded);
        }
        let next_depth = depth.checked_add(1).ok_or(NbeError::DepthExceeded)?;
        let node = arena.get_type(id)?;
        let mut h = Hasher::new_derive_key(DOMAIN_NBE_TYPE);
        h.update(&[nbe_type_tag(node)]);
        match node {
            NbeType::Any | NbeType::Unit | NbeType::Bool => {}
            NbeType::Int(k) => {
                h.update(&[k.tag()]);
            }
            NbeType::Universe(u) => {
                h.update(&u.to_le_bytes());
            }
            NbeType::Arrow { dom, cod } => {
                let dd = self.hash_nbe_type(arena, dom, next_depth)?;
                let cd = self.hash_nbe_type(arena, cod, next_depth)?;
                h.update(&dd);
                h.update(&cd);
            }
            NbeType::Tuple { start, len } => {
                h.update(&len.to_le_bytes());
                for &t in arena.type_slice(start, len)? {
                    let td = self.hash_nbe_type(arena, t, next_depth)?;
                    h.update(&td);
                }
            }
            NbeType::Record { start, len } => {
                h.update(&len.to_le_bytes());
                for f in arena.type_field_slice(start, len)? {
                    hash_len_bytes(&mut h, arena.field_bytes(f.label)?);
                    let td = self.hash_nbe_type(arena, f.ty, next_depth)?;
                    h.update(&td);
                }
            }
            NbeType::Array { elem } => {
                let ed = self.hash_nbe_type(arena, elem, next_depth)?;
                h.update(&ed);
            }
        }
        Ok(h.finalize())
    }

    /// Consumes and frees all engine buffers using `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        let NbeEngine {
            envs,
            vals,
            val_list,
            val_fields,
            neus,
            normals,
            normal_list,
            normal_fields,
            ..
        } = self;
        let _g0 = LinearGuard::new(normal_fields, move |v| v.drop_with(alloc_cap));
        let _g1 = LinearGuard::new(normal_list, move |v| v.drop_with(alloc_cap));
        let _g2 = LinearGuard::new(normals, move |v| v.drop_with(alloc_cap));
        let _g3 = LinearGuard::new(neus, move |v| v.drop_with(alloc_cap));
        let _g4 = LinearGuard::new(val_fields, move |v| v.drop_with(alloc_cap));
        let _g5 = LinearGuard::new(val_list, move |v| v.drop_with(alloc_cap));
        let _g6 = LinearGuard::new(vals, move |v| v.drop_with(alloc_cap));
        envs.drop_with(alloc_cap);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for NbeEngine<'id> {
    #[inline]
    fn drop_with(self, alloc: &'a BrandedAlloc<'id, A>) {
        self.free(alloc);
    }
}

#[inline]
const fn normal_tag(n: NormalTerm) -> u8 {
    match n {
        NormalTerm::Var(_) => 0,
        NormalTerm::Unit => 1,
        NormalTerm::Bool(_) => 2,
        NormalTerm::Int(_) => 3,
        NormalTerm::Lam { .. } => 4,
        NormalTerm::App { .. } => 5,
        NormalTerm::UnOp { .. } => 6,
        NormalTerm::BinOp { .. } => 7,
        NormalTerm::If { .. } => 8,
        NormalTerm::Tuple { .. } => 9,
        NormalTerm::TupleProj { .. } => 10,
        NormalTerm::Record { .. } => 11,
        NormalTerm::RecordProj { .. } => 12,
        NormalTerm::Array { .. } => 13,
        NormalTerm::ArrayIndex { .. } => 14,
        NormalTerm::ArrayLen { .. } => 15,
        NormalTerm::TyUnit => 16,
        NormalTerm::TyBool => 17,
        NormalTerm::TyInt(_) => 18,
        NormalTerm::TyUniverse(_) => 19,
        NormalTerm::TyPi { .. } => 20,
        NormalTerm::TyTuple { .. } => 21,
        NormalTerm::TyRecord { .. } => 22,
        NormalTerm::TyArray { .. } => 23,
        NormalTerm::TyRefined { .. } => 24,
    }
}

#[inline]
const fn nbe_type_tag(t: NbeType) -> u8 {
    match t {
        NbeType::Any => 0,
        NbeType::Unit => 1,
        NbeType::Bool => 2,
        NbeType::Int(_) => 3,
        NbeType::Universe(_) => 4,
        NbeType::Arrow { .. } => 5,
        NbeType::Tuple { .. } => 6,
        NbeType::Record { .. } => 7,
        NbeType::Array { .. } => 8,
    }
}

#[inline]
fn hash_len_bytes(hasher: &mut Hasher, bytes: &[u8]) {
    let len_u64 = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
    hasher.update(&len_u64.to_le_bytes());
    hasher.update(bytes);
}
