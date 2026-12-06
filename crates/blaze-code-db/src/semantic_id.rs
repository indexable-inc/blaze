//! Alpha-equivalent De Bruijn canonical semantic identity ([`SemanticItemId`]) and
//! zero-invalidation refactor preservation index ([`RenamePreservationIndex`]).
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, **zero stored allocators**
//! (`BrandedAlloc` / `CompactVec` / `DropWith`), **zero `as` casts**.
//!
//! # Key Guarantees
//!
//! - **Alpha-equivalence:** Bound value variables, function parameters, `let` binders, lambda
//!   parameters, and bound type parameters are canonicalized to De Bruijn `(depth, slot)` indices
//!   before BLAKE3 hashing. Renaming `fn add(a, b) { a + b }` to `fn sum(x, y) { x + y }`
//!   produces the **exact bit-identical** [`SemanticItemId`].
//! - **Move-, path-, span-, comment-, and whitespace-invariance:** [`SourceOrigin`] (file path,
//!   module path, human item name, doc comments, byte spans) is never hashed into
//!   [`SemanticItemId`].
//! - **Commutative operand & effect-row / refinement canonicalization:** Commutative binary
//!   operators (`+`, `*`, `&`, `|`, `^`, `&&`, `||`, `==`, `!=`) sort operand digests; effect
//!   rows (`{Alloc, Fs}` == `{Fs, Alloc}`) and refinement clauses are canonically sorted and
//!   deduplicated before hashing; structural record fields are sorted by label name.
//! - **Merkle DAG over semantic bodies:** Cross-item references carry the callee's
//!   [`SemanticItemId`]. Renaming or moving a helper function never invalidates callers,
//!   proof certificates, `.blzpgo` profiles, or `WarmCodeImage` slots.

#![blaze::sans_io]

use core::{alloc::Allocator, fmt, marker::PhantomData};

use blaze_blake3::Hasher;
use blaze_own::planted::{NoPlant, Planted};
use blaze_own::cap::CompactVec;
use blaze_own::{Alloc, Brand, BrandedAlloc, DropWith, Erased, LinearGuard, UnmanagedVec};

use crate::plant::CodeDbPlant;

/// BLAKE3 derive-key domain for canonical [`SemanticItemId`] item hashing.
pub const DOMAIN_SEMANTIC_ITEM_ID: &str = "blaze-code-db v1 semantic-item-id";
/// BLAKE3 derive-key domain for canonical sub-expression Merkle nodes.
pub const DOMAIN_SEMANTIC_EXPR: &str = "blaze-code-db v1 semantic-expr";
/// BLAKE3 derive-key domain for canonical type Merkle nodes.
pub const DOMAIN_SEMANTIC_TYPE: &str = "blaze-code-db v1 semantic-type";
/// BLAKE3 derive-key domain for canonical refinement clause Merkle nodes.
pub const DOMAIN_SEMANTIC_REFINEMENT: &str = "blaze-code-db v1 semantic-refinement";

/// Maximum AST nesting depth accepted during canonical hashing (bounded progress, Rule 18).
pub const MAX_SEMANTIC_DEPTH: u32 = 256;

// ---------------------------------------------------------------------------
// 1. Content-Addressed Semantic Identity & Artifact Digest Newtypes
// ---------------------------------------------------------------------------

/// Alpha-equivalent, move-invariant, De Bruijn canonical BLAKE3 semantic identity of an item or
/// normalized term.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Debug)]
pub struct SemanticItemId(pub [u8; 32]);

impl SemanticItemId {
    /// All-zero sentinel semantic id.
    pub const EMPTY: SemanticItemId = SemanticItemId([0u8; 32]);

    /// Constructs from raw 32-byte BLAKE3 digest.
    #[inline]
    pub const fn from_bytes(bytes: [u8; 32]) -> SemanticItemId {
        SemanticItemId(bytes)
    }

    /// Raw 32-byte BLAKE3 digest.
    #[inline]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    /// Whether this id is the all-zero sentinel.
    #[inline]
    pub const fn is_empty(&self) -> bool {
        is_all_zero(&self.0)
    }
}

/// Content-addressed digest of a verified proof certificate (`ProofDb`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Debug)]
pub struct ProofCertDigest(pub [u8; 32]);

impl ProofCertDigest {
    pub const EMPTY: ProofCertDigest = ProofCertDigest([0u8; 32]);

    #[inline]
    pub const fn from_bytes(bytes: [u8; 32]) -> ProofCertDigest {
        ProofCertDigest(bytes)
    }

    #[inline]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    #[inline]
    pub const fn is_empty(&self) -> bool {
        is_all_zero(&self.0)
    }
}

/// Content-addressed `.blzpgo` profile key bound to a [`SemanticItemId`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Debug)]
pub struct BlzPgoKey(pub [u8; 32]);

impl BlzPgoKey {
    pub const EMPTY: BlzPgoKey = BlzPgoKey([0u8; 32]);

    #[inline]
    pub const fn from_bytes(bytes: [u8; 32]) -> BlzPgoKey {
        BlzPgoKey(bytes)
    }

    #[inline]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    #[inline]
    pub const fn is_empty(&self) -> bool {
        is_all_zero(&self.0)
    }
}

/// Content-addressed `WarmCodeImage` slot key bound to a [`SemanticItemId`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Debug)]
pub struct WarmCodeKey(pub [u8; 32]);

impl WarmCodeKey {
    pub const EMPTY: WarmCodeKey = WarmCodeKey([0u8; 32]);

    #[inline]
    pub const fn from_bytes(bytes: [u8; 32]) -> WarmCodeKey {
        WarmCodeKey(bytes)
    }

    #[inline]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    #[inline]
    pub const fn is_empty(&self) -> bool {
        is_all_zero(&self.0)
    }
}

#[inline]
const fn is_all_zero(bytes: &[u8; 32]) -> bool {
    let mut i = 0usize;
    while i < 32 {
        if bytes[i] != 0 {
            return false;
        }
        i += 1;
    }
    true
}

/// Typed failure returned by semantic identity hashing and [`RenamePreservationIndex`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SemanticError {
    /// Caller's allocator refused memory.
    AllocFailure,
    /// Arena index or slice range was out of bounds or overflowed `u32`.
    InvalidIndex,
    /// Expression referenced an unbound local variable name.
    UnboundVariable(NameId),
    /// Type referenced an unbound type parameter name.
    UnboundTypeVariable(NameId),
    /// Nesting depth exceeded [`MAX_SEMANTIC_DEPTH`].
    DepthExceeded,
    /// Human path was empty.
    EmptyPath,
    /// UTF-8 validation failed for a stored path slice.
    InvalidUtf8,
}

#[inline]
fn to_u32(n: usize) -> Result<u32, SemanticError> {
    u32::try_from(n).map_err(|_| SemanticError::InvalidIndex)
}

#[inline]
fn to_usize(n: u32) -> Result<usize, SemanticError> {
    usize::try_from(n).map_err(|_| SemanticError::InvalidIndex)
}

#[inline]
fn slice_range(start: u32, len: u32) -> Result<core::ops::Range<usize>, SemanticError> {
    let s = to_usize(start)?;
    let l = to_usize(len)?;
    let e = s.checked_add(l).ok_or(SemanticError::InvalidIndex)?;
    Ok(s..e)
}

// ---------------------------------------------------------------------------
// 2. Typed Semantic IR (Arena-Indexed, Zero Stored Allocators)
// ---------------------------------------------------------------------------

/// Byte span in source text (recorded on AST nodes, NEVER hashed into [`SemanticItemId`]
/// unless [`CodeDbPlant::HashSourceSpans`] is planted).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Debug)]
pub struct Span {
    pub start: u32,
    pub end: u32,
}

impl Span {
    pub const ZERO: Span = Span { start: 0, end: 0 };

    #[inline]
    pub const fn new(start: u32, end: u32) -> Span {
        Span { start, end }
    }
}

/// Interned UTF-8 identifier/path/comment handle inside a [`SemanticArena`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Debug)]
pub struct NameId(pub u32);

/// Handle to a [`SemType`] node inside a [`SemanticArena`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Debug)]
pub struct TyId(pub u32);

/// Handle to an [`ExprNode`] inside a [`SemanticArena`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Debug)]
pub struct ExprId(pub u32);

/// Handle to a [`SemanticItemDesc`] inside a [`SemanticArena`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Debug)]
pub struct ItemId(pub u32);

/// Non-semantic human presentation metadata attached to an item.
///
/// Completely ignored when computing [`SemanticItemId`] in production.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SourceOrigin {
    pub human_name: NameId,
    pub module_path: NameId,
    pub file_path: NameId,
    pub comment: NameId,
    pub span: Span,
}

/// Kind of semantic item.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum SemanticItemKind {
    Fn = 0,
    Const = 1,
    TypeAlias = 2,
    Struct = 3,
    Enum = 4,
    ComptimeFn = 5,
}

impl SemanticItemKind {
    #[inline]
    pub const fn tag(self) -> u8 {
        match self {
            SemanticItemKind::Fn => 0,
            SemanticItemKind::Const => 1,
            SemanticItemKind::TypeAlias => 2,
            SemanticItemKind::Struct => 3,
            SemanticItemKind::Enum => 4,
            SemanticItemKind::ComptimeFn => 5,
        }
    }
}

/// Primitive integer type kinds.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum IntKind {
    I8 = 0,
    I16 = 1,
    I32 = 2,
    I64 = 3,
    I128 = 4,
    Isize = 5,
    U8 = 6,
    U16 = 7,
    U32 = 8,
    U64 = 9,
    U128 = 10,
    Usize = 11,
    ConstInt = 12,
}

impl IntKind {
    #[inline]
    pub const fn tag(self) -> u8 {
        match self {
            IntKind::I8 => 0,
            IntKind::I16 => 1,
            IntKind::I32 => 2,
            IntKind::I64 => 3,
            IntKind::I128 => 4,
            IntKind::Isize => 5,
            IntKind::U8 => 6,
            IntKind::U16 => 7,
            IntKind::U32 => 8,
            IntKind::U64 => 9,
            IntKind::U128 => 10,
            IntKind::Usize => 11,
            IntKind::ConstInt => 12,
        }
    }
}

/// Effect row atom. Canonically sorted & deduplicated when hashed (`{Alloc, Fs} == {Fs, Alloc}`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum EffectAtom {
    Alloc,
    Fs,
    Net,
    Clock,
    Rng,
    Env,
    Panic,
    Block,
    Diverge,
    Io,
    Custom(SemanticItemId),
}

impl EffectAtom {
    fn hash_into(self, hasher: &mut Hasher) {
        match self {
            EffectAtom::Alloc => {
                hasher.update(&[0]);
            }
            EffectAtom::Fs => {
                hasher.update(&[1]);
            }
            EffectAtom::Net => {
                hasher.update(&[2]);
            }
            EffectAtom::Clock => {
                hasher.update(&[3]);
            }
            EffectAtom::Rng => {
                hasher.update(&[4]);
            }
            EffectAtom::Env => {
                hasher.update(&[5]);
            }
            EffectAtom::Panic => {
                hasher.update(&[6]);
            }
            EffectAtom::Block => {
                hasher.update(&[7]);
            }
            EffectAtom::Diverge => {
                hasher.update(&[8]);
            }
            EffectAtom::Io => {
                hasher.update(&[9]);
            }
            EffectAtom::Custom(id) => {
                hasher.update(&[10]);
                hasher.update(id.as_bytes());
            }
        }
    }
}

/// Unary operator in typed semantic expressions.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum UnOp {
    Neg = 0,
    Not = 1,
    BitNot = 2,
}

impl UnOp {
    #[inline]
    pub const fn tag(self) -> u8 {
        match self {
            UnOp::Neg => 0,
            UnOp::Not => 1,
            UnOp::BitNot => 2,
        }
    }
}

/// Binary operator in typed semantic expressions.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum BinOp {
    Add = 0,
    Sub = 1,
    Mul = 2,
    Div = 3,
    Rem = 4,
    BitAnd = 5,
    BitOr = 6,
    BitXor = 7,
    Shl = 8,
    Shr = 9,
    And = 10,
    Or = 11,
    Eq = 12,
    Ne = 13,
    Lt = 14,
    Le = 15,
    Gt = 16,
    Ge = 17,
}

impl BinOp {
    #[inline]
    pub const fn tag(self) -> u8 {
        match self {
            BinOp::Add => 0,
            BinOp::Sub => 1,
            BinOp::Mul => 2,
            BinOp::Div => 3,
            BinOp::Rem => 4,
            BinOp::BitAnd => 5,
            BinOp::BitOr => 6,
            BinOp::BitXor => 7,
            BinOp::Shl => 8,
            BinOp::Shr => 9,
            BinOp::And => 10,
            BinOp::Or => 11,
            BinOp::Eq => 12,
            BinOp::Ne => 13,
            BinOp::Lt => 14,
            BinOp::Le => 15,
            BinOp::Gt => 16,
            BinOp::Ge => 17,
        }
    }

    /// Whether `lhs op rhs` is semantically equivalent to `rhs op lhs` for operand canonicalization.
    #[inline]
    pub const fn is_commutative(self) -> bool {
        matches!(
            self,
            BinOp::Add
                | BinOp::Mul
                | BinOp::BitAnd
                | BinOp::BitOr
                | BinOp::BitXor
                | BinOp::And
                | BinOp::Or
                | BinOp::Eq
                | BinOp::Ne
        )
    }
}

/// Parameter `(name, type)` where `name` is alpha-renamable (canonicalized to De Bruijn slot).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Param {
    pub name: NameId,
    pub ty: TyId,
}

/// Structural record type field `(label, ty)`. Sorted canonically by `label` UTF-8 bytes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RecordTyField {
    pub label: NameId,
    pub ty: TyId,
}

/// Structural record expression field `(label, value)`. Sorted canonically by `label` UTF-8 bytes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RecordExprField {
    pub label: NameId,
    pub value: ExprId,
}

/// Refinement / contract clause attached to an item.
///
/// Clauses are individually canonicalized via De Bruijn indexing and then canonically sorted &
/// deduplicated as a set before hashing.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RefinementClause {
    /// Parameter integer interval constraint (`lo <= param <= hi`).
    IntRange { param_name: NameId, lo: i64, hi: i64 },
    /// Parameter non-zero constraint (`param != 0`).
    NonZero { param_name: NameId },
    /// Arbitrary boolean refinement expression evaluated in the item's parameter scope.
    Predicate(ExprId),
}

/// Typed semantic type node.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SemType {
    Unit,
    Bool,
    Int(IntKind),
    Str,
    /// Bound type parameter name (canonicalized to De Bruijn `(depth, slot)`).
    TyVar(NameId),
    Tuple {
        start: u32,
        len: u32,
    },
    Array {
        elem: TyId,
        len: u64,
    },
    Record {
        start: u32,
        len: u32,
    },
    Fn {
        params_start: u32,
        params_len: u32,
        ret: TyId,
        effects_start: u32,
        effects_len: u32,
    },
    Ref {
        mutable: bool,
        inner: TyId,
    },
    /// Merkle DAG reference to another nominal type item by its [`SemanticItemId`].
    ItemRef(SemanticItemId),
    Applied {
        base: TyId,
        args_start: u32,
        args_len: u32,
    },
}

/// Typed semantic expression paired with its non-semantic source [`Span`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ExprNode {
    pub span: Span,
    pub kind: SemExpr,
}

/// Typed semantic expression node.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SemExpr {
    Unit,
    Bool(bool),
    Int(i64),
    /// Bound local or parameter name (canonicalized to De Bruijn `(depth, slot)`).
    Var(NameId),
    /// Cross-item Merkle DAG reference to another item's [`SemanticItemId`].
    ItemRef(SemanticItemId),
    Unary {
        op: UnOp,
        operand: ExprId,
    },
    Binary {
        op: BinOp,
        lhs: ExprId,
        rhs: ExprId,
    },
    Let {
        binder: NameId,
        ty: Option<TyId>,
        value: ExprId,
        body: ExprId,
    },
    Lambda {
        params_start: u32,
        params_len: u32,
        ret_ty: Option<TyId>,
        body: ExprId,
    },
    Call {
        callee: ExprId,
        args_start: u32,
        args_len: u32,
    },
    If {
        cond: ExprId,
        then_br: ExprId,
        else_br: ExprId,
    },
    Tuple {
        start: u32,
        len: u32,
    },
    TupleProj {
        base: ExprId,
        index: u32,
    },
    Record {
        start: u32,
        len: u32,
    },
    RecordProj {
        base: ExprId,
        field: NameId,
    },
    Array {
        start: u32,
        len: u32,
    },
    ArrayIndex {
        base: ExprId,
        index: ExprId,
    },
    Seq {
        first: ExprId,
        second: ExprId,
    },
}

/// Complete semantic description of one item inside a [`SemanticArena`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SemanticItemDesc {
    pub kind: SemanticItemKind,
    pub origin: SourceOrigin,
    pub type_params_start: u32,
    pub type_params_len: u32,
    pub params_start: u32,
    pub params_len: u32,
    pub ret_ty: TyId,
    pub effects_start: u32,
    pub effects_len: u32,
    pub refinements_start: u32,
    pub refinements_len: u32,
    pub body: ExprId,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct StrSpan {
    off: u32,
    len: u32,
}

/// Arena-allocated typed semantic IR pool with **zero stored allocators** (`CompactVec` +
/// `BrandedAlloc` + `DropWith`).
#[blaze::linear]
pub struct SemanticArena<'id> {
    str_bytes: CompactVec<u8>,
    names: CompactVec<StrSpan>,
    types: CompactVec<SemType>,
    ty_list: CompactVec<TyId>,
    record_ty_fields: CompactVec<RecordTyField>,
    exprs: CompactVec<ExprNode>,
    expr_list: CompactVec<ExprId>,
    record_expr_fields: CompactVec<RecordExprField>,
    name_list: CompactVec<NameId>,
    params: CompactVec<Param>,
    effects: CompactVec<EffectAtom>,
    refinements: CompactVec<RefinementClause>,
    items: CompactVec<SemanticItemDesc>,
    _brand: PhantomData<Brand<'id>>,
}

impl fmt::Debug for SemanticArena<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SemanticArena")
            .field("str_bytes", &self.str_bytes.as_slice())
            .field("names", &self.names.as_slice())
            .field("types", &self.types.as_slice())
            .field("ty_list", &self.ty_list.as_slice())
            .field("record_ty_fields", &self.record_ty_fields.as_slice())
            .field("exprs", &self.exprs.as_slice())
            .field("expr_list", &self.expr_list.as_slice())
            .field("record_expr_fields", &self.record_expr_fields.as_slice())
            .field("name_list", &self.name_list.as_slice())
            .field("params", &self.params.as_slice())
            .field("effects", &self.effects.as_slice())
            .field("refinements", &self.refinements.as_slice())
            .field("items", &self.items.as_slice())
            .finish()
    }
}

impl<'id> SemanticArena<'id> {
    /// Creates an empty semantic IR arena.
    #[inline]
    pub const fn new() -> SemanticArena<'id> {
        SemanticArena {
            str_bytes: CompactVec::new(),
            names: CompactVec::new(),
            types: CompactVec::new(),
            ty_list: CompactVec::new(),
            record_ty_fields: CompactVec::new(),
            exprs: CompactVec::new(),
            expr_list: CompactVec::new(),
            record_expr_fields: CompactVec::new(),
            name_list: CompactVec::new(),
            params: CompactVec::new(),
            effects: CompactVec::new(),
            refinements: CompactVec::new(),
            items: CompactVec::new(),
            _brand: PhantomData,
        }
    }

    /// Interns a UTF-8 identifier, path, or comment string into the arena.
    pub fn intern_name<A: Allocator>(
        &mut self,
        s: &str,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<NameId, SemanticError> {
        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        with alloc = alloc_cap {
            let bytes = s.as_bytes();
            for (idx, span) in self.names.as_slice().iter().enumerate() {
                if let Ok(r) = slice_range(span.off, span.len) {
                    if self.str_bytes.as_slice().get(r) == Some(bytes) {
                        return Ok(NameId(to_u32(idx)?));
                    }
                }
            }
            let off = to_u32(self.str_bytes.len())?;
            let len = to_u32(bytes.len())?;
            self.str_bytes
                .try_extend_from_slice(bytes)
                .map_err(|_| SemanticError::AllocFailure)?;
            let id = to_u32(self.names.len())?;
            self.names
                .try_push(StrSpan { off, len })
                .map_err(|_| SemanticError::AllocFailure)?;
            Ok(NameId(id))
        }
    }

    /// Resolves an interned [`NameId`] back to its UTF-8 bytes.
    pub fn name_bytes(&self, id: NameId) -> Result<&[u8], SemanticError> {
        let idx = to_usize(id.0)?;
        let span = self.names.as_slice().get(idx).ok_or(SemanticError::InvalidIndex)?;
        let range = slice_range(span.off, span.len)?;
        self.str_bytes.as_slice().get(range).ok_or(SemanticError::InvalidIndex)
    }

    /// Resolves an interned [`NameId`] back to `&str`.
    pub fn name_str(&self, id: NameId) -> Result<&str, SemanticError> {
        core::str::from_utf8(self.name_bytes(id)?).map_err(|_| SemanticError::InvalidUtf8)
    }

    /// Appends a [`SemType`] node and returns its handle.
    pub fn add_ty<A: Allocator>(
        &mut self,
        ty: SemType,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<TyId, SemanticError> {
        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        with alloc = alloc_cap {
            let id = to_u32(self.types.len())?;
            self.types.try_push(ty).map_err(|_| SemanticError::AllocFailure)?;
            Ok(TyId(id))
        }
    }

    /// Appends a tuple type `(T0, T1, ...)`.
    pub fn add_tuple_ty<A: Allocator>(
        &mut self,
        elems: &[TyId],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<TyId, SemanticError> {
        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        let branded_alloc = alloc;
        with alloc = alloc_cap {
            let start = to_u32(self.ty_list.len())?;
            let len = to_u32(elems.len())?;
            self.ty_list
                .try_extend_from_slice(elems)
                .map_err(|_| SemanticError::AllocFailure)?;
            self.add_ty(SemType::Tuple { start, len }, branded_alloc)
        }
    }

    /// Appends a structural record type `{ label: Ty, ... }`.
    pub fn add_record_ty<A: Allocator>(
        &mut self,
        fields: &[RecordTyField],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<TyId, SemanticError> {
        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        let branded_alloc = alloc;
        with alloc = alloc_cap {
            let start = to_u32(self.record_ty_fields.len())?;
            let len = to_u32(fields.len())?;
            self.record_ty_fields
                .try_extend_from_slice(fields)
                .map_err(|_| SemanticError::AllocFailure)?;
            self.add_ty(SemType::Record { start, len }, branded_alloc)
        }
    }

    /// Appends a function type `fn(params...) -> ret ! effects`.
    pub fn add_fn_ty<A: Allocator>(
        &mut self,
        param_tys: &[TyId],
        ret: TyId,
        effects: &[EffectAtom],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<TyId, SemanticError> {
        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        let branded_alloc = alloc;
        with alloc = alloc_cap {
            let params_start = to_u32(self.ty_list.len())?;
            let params_len = to_u32(param_tys.len())?;
            self.ty_list
                .try_extend_from_slice(param_tys)
                .map_err(|_| SemanticError::AllocFailure)?;
            let effects_start = to_u32(self.effects.len())?;
            let effects_len = to_u32(effects.len())?;
            self.effects
                .try_extend_from_slice(effects)
                .map_err(|_| SemanticError::AllocFailure)?;
            self.add_ty(
                SemType::Fn { params_start, params_len, ret, effects_start, effects_len },
                branded_alloc,
            )
        }
    }

    /// Appends a generic type application `Base<Arg0, Arg1, ...>`.
    pub fn add_applied_ty<A: Allocator>(
        &mut self,
        base: TyId,
        args: &[TyId],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<TyId, SemanticError> {
        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        let branded_alloc = alloc;
        with alloc = alloc_cap {
            let args_start = to_u32(self.ty_list.len())?;
            let args_len = to_u32(args.len())?;
            self.ty_list
                .try_extend_from_slice(args)
                .map_err(|_| SemanticError::AllocFailure)?;
            self.add_ty(SemType::Applied { base, args_start, args_len }, branded_alloc)
        }
    }

    /// Appends an expression with [`Span::ZERO`].
    pub fn add_expr<A: Allocator>(
        &mut self,
        kind: SemExpr,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<ExprId, SemanticError> {
        self.add_expr_with_span(Span::ZERO, kind, alloc)
    }

    /// Appends an expression with an explicit source [`Span`].
    pub fn add_expr_with_span<A: Allocator>(
        &mut self,
        span: Span,
        kind: SemExpr,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<ExprId, SemanticError> {
        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        with alloc = alloc_cap {
            let id = to_u32(self.exprs.len())?;
            self.exprs
                .try_push(ExprNode { span, kind })
                .map_err(|_| SemanticError::AllocFailure)?;
            Ok(ExprId(id))
        }
    }

    /// Appends a lambda expression `|params...| -> ret_ty { body }`.
    pub fn add_lambda<A: Allocator>(
        &mut self,
        span: Span,
        params: &[Param],
        ret_ty: Option<TyId>,
        body: ExprId,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<ExprId, SemanticError> {
        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        let branded_alloc = alloc;
        with alloc = alloc_cap {
            let params_start = to_u32(self.params.len())?;
            let params_len = to_u32(params.len())?;
            self.params
                .try_extend_from_slice(params)
                .map_err(|_| SemanticError::AllocFailure)?;
            self.add_expr_with_span(
                span,
                SemExpr::Lambda { params_start, params_len, ret_ty, body },
                branded_alloc,
            )
        }
    }

    /// Appends a call expression `callee(args...)`.
    pub fn add_call<A: Allocator>(
        &mut self,
        span: Span,
        callee: ExprId,
        args: &[ExprId],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<ExprId, SemanticError> {
        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        let branded_alloc = alloc;
        with alloc = alloc_cap {
            let args_start = to_u32(self.expr_list.len())?;
            let args_len = to_u32(args.len())?;
            self.expr_list
                .try_extend_from_slice(args)
                .map_err(|_| SemanticError::AllocFailure)?;
            self.add_expr_with_span(span, SemExpr::Call { callee, args_start, args_len }, branded_alloc)
        }
    }

    /// Appends a tuple expression `(e0, e1, ...)`.
    pub fn add_tuple<A: Allocator>(
        &mut self,
        span: Span,
        elems: &[ExprId],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<ExprId, SemanticError> {
        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        let branded_alloc = alloc;
        with alloc = alloc_cap {
            let start = to_u32(self.expr_list.len())?;
            let len = to_u32(elems.len())?;
            self.expr_list
                .try_extend_from_slice(elems)
                .map_err(|_| SemanticError::AllocFailure)?;
            self.add_expr_with_span(span, SemExpr::Tuple { start, len }, branded_alloc)
        }
    }

    /// Appends a structural record literal `{ label: value, ... }`.
    pub fn add_record<A: Allocator>(
        &mut self,
        span: Span,
        fields: &[RecordExprField],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<ExprId, SemanticError> {
        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        let branded_alloc = alloc;
        with alloc = alloc_cap {
            let start = to_u32(self.record_expr_fields.len())?;
            let len = to_u32(fields.len())?;
            self.record_expr_fields
                .try_extend_from_slice(fields)
                .map_err(|_| SemanticError::AllocFailure)?;
            self.add_expr_with_span(span, SemExpr::Record { start, len }, branded_alloc)
        }
    }

    /// Appends an array literal `[e0, e1, ...]`.
    pub fn add_array<A: Allocator>(
        &mut self,
        span: Span,
        elems: &[ExprId],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<ExprId, SemanticError> {
        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        let branded_alloc = alloc;
        with alloc = alloc_cap {
            let start = to_u32(self.expr_list.len())?;
            let len = to_u32(elems.len())?;
            self.expr_list
                .try_extend_from_slice(elems)
                .map_err(|_| SemanticError::AllocFailure)?;
            self.add_expr_with_span(span, SemExpr::Array { start, len }, branded_alloc)
        }
    }

    /// Appends a complete semantic item descriptor to the arena.
    #[allow(clippy::too_many_arguments)]
    pub fn add_item<A: Allocator>(
        &mut self,
        kind: SemanticItemKind,
        origin: SourceOrigin,
        type_params: &[NameId],
        params: &[Param],
        ret_ty: TyId,
        effects: &[EffectAtom],
        refinements: &[RefinementClause],
        body: ExprId,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<ItemId, SemanticError> {
        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        with alloc = alloc_cap {
            let type_params_start = to_u32(self.name_list.len())?;
            let type_params_len = to_u32(type_params.len())?;
            self.name_list
                .try_extend_from_slice(type_params)
                .map_err(|_| SemanticError::AllocFailure)?;

            let params_start = to_u32(self.params.len())?;
            let params_len = to_u32(params.len())?;
            self.params
                .try_extend_from_slice(params)
                .map_err(|_| SemanticError::AllocFailure)?;

            let effects_start = to_u32(self.effects.len())?;
            let effects_len = to_u32(effects.len())?;
            self.effects
                .try_extend_from_slice(effects)
                .map_err(|_| SemanticError::AllocFailure)?;

            let refinements_start = to_u32(self.refinements.len())?;
            let refinements_len = to_u32(refinements.len())?;
            self.refinements
                .try_extend_from_slice(refinements)
                .map_err(|_| SemanticError::AllocFailure)?;

            let id = to_u32(self.items.len())?;
            self.items
                .try_push(SemanticItemDesc {
                    kind,
                    origin,
                    type_params_start,
                    type_params_len,
                    params_start,
                    params_len,
                    ret_ty,
                    effects_start,
                    effects_len,
                    refinements_start,
                    refinements_len,
                    body,
                })
                .map_err(|_| SemanticError::AllocFailure)?;
            Ok(ItemId(id))
        }
    }

    /// Reads an [`ExprNode`] by handle.
    pub fn expr_node(&self, id: ExprId) -> Result<ExprNode, SemanticError> {
        let idx = to_usize(id.0)?;
        self.exprs.as_slice().get(idx).copied().ok_or(SemanticError::InvalidIndex)
    }

    /// Reads a [`SemType`] by handle.
    pub fn ty_node(&self, id: TyId) -> Result<SemType, SemanticError> {
        let idx = to_usize(id.0)?;
        self.types.as_slice().get(idx).copied().ok_or(SemanticError::InvalidIndex)
    }

    /// Reads a [`SemanticItemDesc`] by handle.
    pub fn item_desc(&self, id: ItemId) -> Result<SemanticItemDesc, SemanticError> {
        let idx = to_usize(id.0)?;
        self.items.as_slice().get(idx).copied().ok_or(SemanticError::InvalidIndex)
    }

    /// Slice of expression children in the flat pool.
    pub fn expr_slice(&self, start: u32, len: u32) -> Result<&[ExprId], SemanticError> {
        let r = slice_range(start, len)?;
        self.expr_list.as_slice().get(r).ok_or(SemanticError::InvalidIndex)
    }

    /// Slice of type children in the flat pool.
    pub fn ty_slice(&self, start: u32, len: u32) -> Result<&[TyId], SemanticError> {
        let r = slice_range(start, len)?;
        self.ty_list.as_slice().get(r).ok_or(SemanticError::InvalidIndex)
    }

    /// Slice of parameters in the flat pool.
    pub fn param_slice(&self, start: u32, len: u32) -> Result<&[Param], SemanticError> {
        let r = slice_range(start, len)?;
        self.params.as_slice().get(r).ok_or(SemanticError::InvalidIndex)
    }

    /// Slice of record expression fields in the flat pool.
    pub fn record_expr_slice(
        &self,
        start: u32,
        len: u32,
    ) -> Result<&[RecordExprField], SemanticError> {
        let r = slice_range(start, len)?;
        self.record_expr_fields.as_slice().get(r).ok_or(SemanticError::InvalidIndex)
    }

    /// Slice of record type fields in the flat pool.
    pub fn record_ty_slice(&self, start: u32, len: u32) -> Result<&[RecordTyField], SemanticError> {
        let r = slice_range(start, len)?;
        self.record_ty_fields.as_slice().get(r).ok_or(SemanticError::InvalidIndex)
    }

    /// Computes the production alpha-equivalent, move-invariant [`SemanticItemId`] for `item`.
    pub fn compute_semantic_id<A: Allocator>(
        &self,
        item: ItemId,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<SemanticItemId, SemanticError> {
        self.compute_semantic_id_planted(item, alloc, NoPlant)
    }

    /// Computes [`SemanticItemId`] for `item` with optional [`Planted<CodeDbPlant>`] controls.
    pub fn compute_semantic_id_planted<A: Allocator>(
        &self,
        item: ItemId,
        alloc: &BrandedAlloc<'id, A>,
        plant: impl Planted<CodeDbPlant>,
    ) -> Result<SemanticItemId, SemanticError> {
        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        with alloc = alloc_cap {
            let desc = self.item_desc(item)?;
            let type_params = self
                .name_list
                .as_slice()
                .get(slice_range(desc.type_params_start, desc.type_params_len)?)
                .ok_or(SemanticError::InvalidIndex)?;
            let params = self.param_slice(desc.params_start, desc.params_len)?;
            let effects = self
                .effects
                .as_slice()
                .get(slice_range(desc.effects_start, desc.effects_len)?)
                .ok_or(SemanticError::InvalidIndex)?;
            let refinements = self
                .refinements
                .as_slice()
                .get(slice_range(desc.refinements_start, desc.refinements_len)?)
                .ok_or(SemanticError::InvalidIndex)?;

            let mut ty_scopes = LinearGuard::new(
                CompactVec::<ScopeEntry>::new(),
                move |v| v.drop_with(alloc_cap),
            );
            let mut val_scopes = LinearGuard::new(
                CompactVec::<ScopeEntry>::new(),
                move |v| v.drop_with(alloc_cap),
            );

            // Bind type parameters at type scope depth 0, slots 0..type_params.len().
            for (slot_idx, &tp_name) in type_params.iter().enumerate() {
                let slot = to_u32(slot_idx)?;
                ty_scopes
                    .try_push(ScopeEntry { scope_depth: 0, slot, name: tp_name })
                    .map_err(|_| SemanticError::AllocFailure)?;
            }

            // Bind value parameters at value scope depth 0, slots 0..params.len().
            for (slot_idx, param) in params.iter().enumerate() {
                let slot = to_u32(slot_idx)?;
                val_scopes
                    .try_push(ScopeEntry { scope_depth: 0, slot, name: param.name })
                    .map_err(|_| SemanticError::AllocFailure)?;
            }

            let mut hasher = Hasher::new_derive_key(DOMAIN_SEMANTIC_ITEM_ID);
            hasher.update(&[desc.kind.tag()]);

            // Planted-bug control: hash source origin (name/path/comment/span) -> breaks move-invariance!
            if plant.has(CodeDbPlant::HashSourceSpans) {
                hash_len_bytes(&mut hasher, self.name_bytes(desc.origin.human_name)?);
                hash_len_bytes(&mut hasher, self.name_bytes(desc.origin.module_path)?);
                hash_len_bytes(&mut hasher, self.name_bytes(desc.origin.file_path)?);
                hash_len_bytes(&mut hasher, self.name_bytes(desc.origin.comment)?);
                hasher.update(&desc.origin.span.start.to_le_bytes());
                hasher.update(&desc.origin.span.end.to_le_bytes());
            }

            // Type parameter arity (and raw names ONLY when `HashRawIdentifiers` is planted!).
            hasher.update(&to_u32(type_params.len())?.to_le_bytes());
            if plant.has(CodeDbPlant::HashRawIdentifiers) {
                for &tp_name in type_params {
                    hash_len_bytes(&mut hasher, self.name_bytes(tp_name)?);
                }
            }

            // Value parameter count and canonical parameter types (NOT parameter names!).
            hasher.update(&to_u32(params.len())?.to_le_bytes());
            for param in params {
                if plant.has(CodeDbPlant::HashRawIdentifiers) {
                    hash_len_bytes(&mut hasher, self.name_bytes(param.name)?);
                }
                let ty_digest = self.hash_ty_planted(
                    param.ty,
                    ty_scopes.as_slice(),
                    0,
                    0,
                    plant,
                )?;
                hasher.update(&ty_digest);
            }

            // Return type.
            let ret_digest =
                self.hash_ty_planted(desc.ret_ty, ty_scopes.as_slice(), 0, 0, plant)?;
            hasher.update(&ret_digest);

            // Canonical sorted & deduplicated effect row (skipped ONLY when `SkipEffectRowHash` planted!).
            if !plant.has(CodeDbPlant::SkipEffectRowHash) {
                self.hash_canonical_effects(effects, &mut hasher)?;
            }

            // Canonical sorted & deduplicated refinement clauses.
            self.hash_canonical_refinements(
                refinements,
                val_scopes.as_slice(),
                0,
                ty_scopes.as_slice(),
                0,
                &mut hasher,
                plant,
            )?;

            // Canonical De Bruijn expression body.
            let body_digest = self.hash_expr_planted(
                desc.body,
                &mut val_scopes,
                0,
                ty_scopes.as_slice(),
                0,
                0,
                plant,
            )?;
            hasher.update(&body_digest);

            Ok(SemanticItemId::from_bytes(hasher.finalize()))
        }
    }

    /// Computes a canonical [`SemanticItemId`] directly for a closed expression `expr`.
    pub fn compute_expr_semantic_id<A: Allocator>(
        &self,
        expr: ExprId,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<SemanticItemId, SemanticError> {
        self.compute_expr_semantic_id_planted(expr, alloc, NoPlant)
    }

    /// Computes a canonical [`SemanticItemId`] for a closed expression with planted controls.
    pub fn compute_expr_semantic_id_planted<A: Allocator>(
        &self,
        expr: ExprId,
        alloc: &BrandedAlloc<'id, A>,
        plant: impl Planted<CodeDbPlant>,
    ) -> Result<SemanticItemId, SemanticError> {
        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        with alloc = alloc_cap {
            let mut val_scopes = LinearGuard::new(
                CompactVec::<ScopeEntry>::new(),
                move |v| v.drop_with(alloc_cap),
            );
            let digest =
                self.hash_expr_planted(expr, &mut val_scopes, 0, &[], 0, 0, plant)?;
            Ok(SemanticItemId::from_bytes(digest))
        }
    }

    fn hash_canonical_effects(
        &self,
        effects: &[EffectAtom],
        hasher: &mut Hasher,
    ) -> Result<(), SemanticError>
    using alloc: Alloc<'_> {
        let mut sorted = LinearGuard::new(
            CompactVec::<EffectAtom>::new(),
            move |v| v.drop_with(alloc),
        );
        sorted
            .try_extend_from_slice(effects)
            .map_err(|_| SemanticError::AllocFailure)?;
        sorted.as_mut_slice().sort_unstable();

        // Count unique effects after sorting.
        let mut unique_count: u32 = 0;
        let mut prev: Option<EffectAtom> = None;
        for &eff in sorted.as_slice() {
            if prev != Some(eff) {
                unique_count = unique_count.checked_add(1).ok_or(SemanticError::InvalidIndex)?;
                prev = Some(eff);
            }
        }
        hasher.update(&unique_count.to_le_bytes());
        prev = None;
        for &eff in sorted.as_slice() {
            if prev != Some(eff) {
                eff.hash_into(hasher);
                prev = Some(eff);
            }
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn hash_canonical_refinements(
        &self,
        clauses: &[RefinementClause],
        val_scopes: &[ScopeEntry],
        val_depth: u32,
        ty_scopes: &[ScopeEntry],
        ty_depth: u32,
        hasher: &mut Hasher,
        plant: impl Planted<CodeDbPlant>,
    ) -> Result<(), SemanticError>
    using alloc: Alloc<'_> {
        let mut clause_digests = LinearGuard::new(
            CompactVec::<[u8; 32]>::new(),
            move |v| v.drop_with(alloc),
        );
        let mut scratch_val_scopes = LinearGuard::new(
            CompactVec::<ScopeEntry>::new(),
            move |v| v.drop_with(alloc),
        );
        for &clause in clauses {
            let mut ch = Hasher::new_derive_key(DOMAIN_SEMANTIC_REFINEMENT);
            match clause {
                RefinementClause::IntRange { param_name, lo, hi } => {
                    ch.update(&[0]);
                    self.hash_var_ref(param_name, val_scopes, val_depth, &mut ch, plant)?;
                    ch.update(&lo.to_le_bytes());
                    ch.update(&hi.to_le_bytes());
                }
                RefinementClause::NonZero { param_name } => {
                    ch.update(&[1]);
                    self.hash_var_ref(param_name, val_scopes, val_depth, &mut ch, plant)?;
                }
                RefinementClause::Predicate(expr_id) => {
                    ch.update(&[2]);
                    scratch_val_scopes.clear();
                    scratch_val_scopes
                        .try_extend_from_slice(val_scopes)
                        .map_err(|_| SemanticError::AllocFailure)?;
                    let ed = self.hash_expr_planted(
                        expr_id,
                        &mut scratch_val_scopes,
                        val_depth,
                        ty_scopes,
                        ty_depth,
                        0,
                        plant,
                    )?;
                    ch.update(&ed);
                }
            }
            clause_digests
                .try_push(ch.finalize())
                .map_err(|_| SemanticError::AllocFailure)?;
        }
        clause_digests.as_mut_slice().sort_unstable();

        let mut unique_count: u32 = 0;
        let mut prev: Option<[u8; 32]> = None;
        for &d in clause_digests.as_slice() {
            if prev != Some(d) {
                unique_count = unique_count.checked_add(1).ok_or(SemanticError::InvalidIndex)?;
                prev = Some(d);
            }
        }
        hasher.update(&unique_count.to_le_bytes());
        prev = None;
        for &d in clause_digests.as_slice() {
            if prev != Some(d) {
                hasher.update(&d);
                prev = Some(d);
            }
        }
        Ok(())
    }

    fn hash_var_ref(
        &self,
        name: NameId,
        scopes: &[ScopeEntry],
        cur_depth: u32,
        hasher: &mut Hasher,
        plant: impl Planted<CodeDbPlant>,
    ) -> Result<(), SemanticError> {
        let (rel_depth, slot) = lookup_debruijn(scopes, cur_depth, name)
            .ok_or(SemanticError::UnboundVariable(name))?;
        if plant.has(CodeDbPlant::HashRawIdentifiers) {
            hash_len_bytes(hasher, self.name_bytes(name)?);
        } else {
            hasher.update(&rel_depth.to_le_bytes());
            hasher.update(&slot.to_le_bytes());
        }
        Ok(())
    }

    fn hash_ty_var_ref(
        &self,
        name: NameId,
        ty_scopes: &[ScopeEntry],
        ty_depth: u32,
        hasher: &mut Hasher,
        plant: impl Planted<CodeDbPlant>,
    ) -> Result<(), SemanticError> {
        let (rel_depth, slot) = lookup_debruijn(ty_scopes, ty_depth, name)
            .ok_or(SemanticError::UnboundTypeVariable(name))?;
        if plant.has(CodeDbPlant::HashRawIdentifiers) {
            hash_len_bytes(hasher, self.name_bytes(name)?);
        } else {
            hasher.update(&rel_depth.to_le_bytes());
            hasher.update(&slot.to_le_bytes());
        }
        Ok(())
    }

    fn hash_ty_planted(
        &self,
        ty_id: TyId,
        ty_scopes: &[ScopeEntry],
        ty_depth: u32,
        rec_depth: u32,
        plant: impl Planted<CodeDbPlant>,
    ) -> Result<[u8; 32], SemanticError>
    using alloc: Alloc<'_> {
        if rec_depth >= MAX_SEMANTIC_DEPTH {
            return Err(SemanticError::DepthExceeded);
        }
        let next_rec = rec_depth.checked_add(1).ok_or(SemanticError::DepthExceeded)?;
        let node = self.ty_node(ty_id)?;
        let mut h = Hasher::new_derive_key(DOMAIN_SEMANTIC_TYPE);
        match node {
            SemType::Unit => {
                h.update(&[0]);
            }
            SemType::Bool => {
                h.update(&[1]);
            }
            SemType::Int(kind) => {
                h.update(&[2, kind.tag()]);
            }
            SemType::Str => {
                h.update(&[3]);
            }
            SemType::TyVar(name) => {
                h.update(&[4]);
                self.hash_ty_var_ref(name, ty_scopes, ty_depth, &mut h, plant)?;
            }
            SemType::Tuple { start, len } => {
                h.update(&[5]);
                let elems = self.ty_slice(start, len)?;
                h.update(&to_u32(elems.len())?.to_le_bytes());
                for &elem in elems {
                    let d = self.hash_ty_planted(elem, ty_scopes, ty_depth, next_rec, plant)?;
                    h.update(&d);
                }
            }
            SemType::Array { elem, len } => {
                h.update(&[6]);
                let d = self.hash_ty_planted(elem, ty_scopes, ty_depth, next_rec, plant)?;
                h.update(&d);
                h.update(&len.to_le_bytes());
            }
            SemType::Record { start, len } => {
                h.update(&[7]);
                let fields = self.record_ty_slice(start, len)?;
                let mut sorted = LinearGuard::new(
                    CompactVec::<RecordTyField>::new(),
                    move |v| v.drop_with(alloc),
                );
                sorted
                    .try_extend_from_slice(fields)
                    .map_err(|_| SemanticError::AllocFailure)?;
                sorted.as_mut_slice().sort_unstable_by(|a, b| {
                    let ba = self.name_bytes(a.label).unwrap_or(&[]);
                    let bb = self.name_bytes(b.label).unwrap_or(&[]);
                    ba.cmp(bb)
                });
                h.update(&to_u32(sorted.len())?.to_le_bytes());
                for f in sorted.as_slice() {
                    hash_len_bytes(&mut h, self.name_bytes(f.label)?);
                    let d = self.hash_ty_planted(f.ty, ty_scopes, ty_depth, next_rec, plant)?;
                    h.update(&d);
                }
            }
            SemType::Fn { params_start, params_len, ret, effects_start, effects_len } => {
                h.update(&[8]);
                let p_tys = self.ty_slice(params_start, params_len)?;
                h.update(&to_u32(p_tys.len())?.to_le_bytes());
                for &pt in p_tys {
                    let d = self.hash_ty_planted(pt, ty_scopes, ty_depth, next_rec, plant)?;
                    h.update(&d);
                }
                let rd = self.hash_ty_planted(ret, ty_scopes, ty_depth, next_rec, plant)?;
                h.update(&rd);
                if !plant.has(CodeDbPlant::SkipEffectRowHash) {
                    let effs = self
                        .effects
                        .as_slice()
                        .get(slice_range(effects_start, effects_len)?)
                        .ok_or(SemanticError::InvalidIndex)?;
                    self.hash_canonical_effects(effs, &mut h)?;
                }
            }
            SemType::Ref { mutable, inner } => {
                h.update(&[9, u8::from(mutable)]);
                let d = self.hash_ty_planted(inner, ty_scopes, ty_depth, next_rec, plant)?;
                h.update(&d);
            }
            SemType::ItemRef(id) => {
                h.update(&[10]);
                h.update(id.as_bytes());
            }
            SemType::Applied { base, args_start, args_len } => {
                h.update(&[11]);
                let bd = self.hash_ty_planted(base, ty_scopes, ty_depth, next_rec, plant)?;
                h.update(&bd);
                let args = self.ty_slice(args_start, args_len)?;
                h.update(&to_u32(args.len())?.to_le_bytes());
                for &arg in args {
                    let d = self.hash_ty_planted(arg, ty_scopes, ty_depth, next_rec, plant)?;
                    h.update(&d);
                }
            }
        }
        Ok(h.finalize())
    }

    #[allow(clippy::too_many_arguments)]
    fn hash_expr_planted(
        &self,
        expr_id: ExprId,
        val_scopes: &mut CompactVec<ScopeEntry>,
        val_depth: u32,
        ty_scopes: &[ScopeEntry],
        ty_depth: u32,
        rec_depth: u32,
        plant: impl Planted<CodeDbPlant>,
    ) -> Result<[u8; 32], SemanticError>
    using alloc: Alloc<'_> {
        if rec_depth >= MAX_SEMANTIC_DEPTH {
            return Err(SemanticError::DepthExceeded);
        }
        let next_rec = rec_depth.checked_add(1).ok_or(SemanticError::DepthExceeded)?;
        let node = self.expr_node(expr_id)?;
        let mut h = Hasher::new_derive_key(DOMAIN_SEMANTIC_EXPR);

        // Planted-bug control: hash AST source spans -> breaks move/whitespace invariance!
        if plant.has(CodeDbPlant::HashSourceSpans) {
            h.update(&node.span.start.to_le_bytes());
            h.update(&node.span.end.to_le_bytes());
        }

        match node.kind {
            SemExpr::Unit => {
                h.update(&[0]);
            }
            SemExpr::Bool(b) => {
                h.update(&[1, u8::from(b)]);
            }
            SemExpr::Int(v) => {
                h.update(&[2]);
                h.update(&v.to_le_bytes());
            }
            SemExpr::Var(name) => {
                h.update(&[3]);
                self.hash_var_ref(name, val_scopes.as_slice(), val_depth, &mut h, plant)?;
            }
            SemExpr::ItemRef(callee_id) => {
                h.update(&[4]);
                h.update(callee_id.as_bytes());
            }
            SemExpr::Unary { op, operand } => {
                h.update(&[5, op.tag()]);
                let d = self.hash_expr_planted(
                    operand, val_scopes, val_depth, ty_scopes, ty_depth, next_rec, plant,
                )?;
                h.update(&d);
            }
            SemExpr::Binary { op, lhs, rhs } => {
                h.update(&[6, op.tag()]);
                let d_lhs = self.hash_expr_planted(
                    lhs, val_scopes, val_depth, ty_scopes, ty_depth, next_rec, plant,
                )?;
                let d_rhs = self.hash_expr_planted(
                    rhs, val_scopes, val_depth, ty_scopes, ty_depth, next_rec, plant,
                )?;
                if op.is_commutative() && d_rhs < d_lhs {
                    h.update(&d_rhs);
                    h.update(&d_lhs);
                } else {
                    h.update(&d_lhs);
                    h.update(&d_rhs);
                }
            }
            SemExpr::Let { binder, ty, value, body } => {
                h.update(&[7]);
                if plant.has(CodeDbPlant::HashRawIdentifiers) {
                    hash_len_bytes(&mut h, self.name_bytes(binder)?);
                }
                match ty {
                    Some(ty_id) => {
                        h.update(&[1]);
                        let td =
                            self.hash_ty_planted(ty_id, ty_scopes, ty_depth, next_rec, plant)?;
                        h.update(&td);
                    }
                    None => {
                        h.update(&[0]);
                    }
                }
                let vd = self.hash_expr_planted(
                    value, val_scopes, val_depth, ty_scopes, ty_depth, next_rec, plant,
                )?;
                h.update(&vd);

                let saved_len = val_scopes.len();
                let child_depth = val_depth.checked_add(1).ok_or(SemanticError::DepthExceeded)?;
                val_scopes
                    .try_push(ScopeEntry { scope_depth: child_depth, slot: 0, name: binder })
                    .map_err(|_| SemanticError::AllocFailure)?;
                let bd_res = self.hash_expr_planted(
                    body,
                    val_scopes,
                    child_depth,
                    ty_scopes,
                    ty_depth,
                    next_rec,
                    plant,
                );
                val_scopes.truncate(saved_len);
                let bd = bd_res?;
                h.update(&bd);
            }
            SemExpr::Lambda { params_start, params_len, ret_ty, body } => {
                h.update(&[8]);
                let params = self.param_slice(params_start, params_len)?;
                h.update(&to_u32(params.len())?.to_le_bytes());
                for p in params {
                    if plant.has(CodeDbPlant::HashRawIdentifiers) {
                        hash_len_bytes(&mut h, self.name_bytes(p.name)?);
                    }
                    let td =
                        self.hash_ty_planted(p.ty, ty_scopes, ty_depth, next_rec, plant)?;
                    h.update(&td);
                }
                match ret_ty {
                    Some(rt) => {
                        h.update(&[1]);
                        let rtd =
                            self.hash_ty_planted(rt, ty_scopes, ty_depth, next_rec, plant)?;
                        h.update(&rtd);
                    }
                    None => {
                        h.update(&[0]);
                    }
                }

                let saved_len = val_scopes.len();
                let child_depth = val_depth.checked_add(1).ok_or(SemanticError::DepthExceeded)?;
                for (slot_idx, p) in params.iter().enumerate() {
                    let slot = to_u32(slot_idx)?;
                    if val_scopes
                        .try_push(ScopeEntry { scope_depth: child_depth, slot, name: p.name })
                        .is_err()
                    {
                        val_scopes.truncate(saved_len);
                        return Err(SemanticError::AllocFailure);
                    }
                }
                let bd_res = self.hash_expr_planted(
                    body,
                    val_scopes,
                    child_depth,
                    ty_scopes,
                    ty_depth,
                    next_rec,
                    plant,
                );
                val_scopes.truncate(saved_len);
                let bd = bd_res?;
                h.update(&bd);
            }
            SemExpr::Call { callee, args_start, args_len } => {
                h.update(&[9]);
                let cd = self.hash_expr_planted(
                    callee, val_scopes, val_depth, ty_scopes, ty_depth, next_rec, plant,
                )?;
                h.update(&cd);
                let args = self.expr_slice(args_start, args_len)?;
                h.update(&to_u32(args.len())?.to_le_bytes());
                for &arg in args {
                    let ad = self.hash_expr_planted(
                        arg, val_scopes, val_depth, ty_scopes, ty_depth, next_rec, plant,
                    )?;
                    h.update(&ad);
                }
            }
            SemExpr::If { cond, then_br, else_br } => {
                h.update(&[10]);
                let cd = self.hash_expr_planted(
                    cond, val_scopes, val_depth, ty_scopes, ty_depth, next_rec, plant,
                )?;
                let td = self.hash_expr_planted(
                    then_br, val_scopes, val_depth, ty_scopes, ty_depth, next_rec, plant,
                )?;
                let ed = self.hash_expr_planted(
                    else_br, val_scopes, val_depth, ty_scopes, ty_depth, next_rec, plant,
                )?;
                h.update(&cd);
                h.update(&td);
                h.update(&ed);
            }
            SemExpr::Tuple { start, len } => {
                h.update(&[11]);
                let elems = self.expr_slice(start, len)?;
                h.update(&to_u32(elems.len())?.to_le_bytes());
                for &e in elems {
                    let ed = self.hash_expr_planted(
                        e, val_scopes, val_depth, ty_scopes, ty_depth, next_rec, plant,
                    )?;
                    h.update(&ed);
                }
            }
            SemExpr::TupleProj { base, index } => {
                h.update(&[12]);
                let bd = self.hash_expr_planted(
                    base, val_scopes, val_depth, ty_scopes, ty_depth, next_rec, plant,
                )?;
                h.update(&bd);
                h.update(&index.to_le_bytes());
            }
            SemExpr::Record { start, len } => {
                h.update(&[13]);
                let fields = self.record_expr_slice(start, len)?;
                let mut sorted = LinearGuard::new(
                    CompactVec::<RecordExprField>::new(),
                    move |v| v.drop_with(alloc),
                );
                sorted
                    .try_extend_from_slice(fields)
                    .map_err(|_| SemanticError::AllocFailure)?;
                sorted.as_mut_slice().sort_unstable_by(|a, b| {
                    let ba = self.name_bytes(a.label).unwrap_or(&[]);
                    let bb = self.name_bytes(b.label).unwrap_or(&[]);
                    ba.cmp(bb)
                });
                h.update(&to_u32(sorted.len())?.to_le_bytes());
                for f in sorted.as_slice() {
                    hash_len_bytes(&mut h, self.name_bytes(f.label)?);
                    let vd = self.hash_expr_planted(
                        f.value, val_scopes, val_depth, ty_scopes, ty_depth, next_rec, plant,
                    )?;
                    h.update(&vd);
                }
            }
            SemExpr::RecordProj { base, field } => {
                h.update(&[14]);
                let bd = self.hash_expr_planted(
                    base, val_scopes, val_depth, ty_scopes, ty_depth, next_rec, plant,
                )?;
                h.update(&bd);
                hash_len_bytes(&mut h, self.name_bytes(field)?);
            }
            SemExpr::Array { start, len } => {
                h.update(&[15]);
                let elems = self.expr_slice(start, len)?;
                h.update(&to_u32(elems.len())?.to_le_bytes());
                for &e in elems {
                    let ed = self.hash_expr_planted(
                        e, val_scopes, val_depth, ty_scopes, ty_depth, next_rec, plant,
                    )?;
                    h.update(&ed);
                }
            }
            SemExpr::ArrayIndex { base, index } => {
                h.update(&[16]);
                let bd = self.hash_expr_planted(
                    base, val_scopes, val_depth, ty_scopes, ty_depth, next_rec, plant,
                )?;
                let id = self.hash_expr_planted(
                    index, val_scopes, val_depth, ty_scopes, ty_depth, next_rec, plant,
                )?;
                h.update(&bd);
                h.update(&id);
            }
            SemExpr::Seq { first, second } => {
                h.update(&[17]);
                let fd = self.hash_expr_planted(
                    first, val_scopes, val_depth, ty_scopes, ty_depth, next_rec, plant,
                )?;
                let sd = self.hash_expr_planted(
                    second, val_scopes, val_depth, ty_scopes, ty_depth, next_rec, plant,
                )?;
                h.update(&fd);
                h.update(&sd);
            }
        }
        Ok(h.finalize())
    }

    /// Consumes and frees every arena pool using `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        let SemanticArena {
            str_bytes,
            names,
            types,
            ty_list,
            record_ty_fields,
            exprs,
            expr_list,
            record_expr_fields,
            name_list,
            params,
            effects,
            refinements,
            items,
            ..
        } = self;
        let _g0 = LinearGuard::new(items, move |v| v.drop_with(alloc_cap));
        let _g1 = LinearGuard::new(refinements, move |v| v.drop_with(alloc_cap));
        let _g2 = LinearGuard::new(effects, move |v| v.drop_with(alloc_cap));
        let _g3 = LinearGuard::new(params, move |v| v.drop_with(alloc_cap));
        let _g4 = LinearGuard::new(name_list, move |v| v.drop_with(alloc_cap));
        let _g5 = LinearGuard::new(record_expr_fields, move |v| v.drop_with(alloc_cap));
        let _g6 = LinearGuard::new(expr_list, move |v| v.drop_with(alloc_cap));
        let _g7 = LinearGuard::new(exprs, move |v| v.drop_with(alloc_cap));
        let _g8 = LinearGuard::new(record_ty_fields, move |v| v.drop_with(alloc_cap));
        let _g9 = LinearGuard::new(ty_list, move |v| v.drop_with(alloc_cap));
        let _g10 = LinearGuard::new(types, move |v| v.drop_with(alloc_cap));
        let _g11 = LinearGuard::new(names, move |v| v.drop_with(alloc_cap));
        str_bytes.drop_with(alloc_cap);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for SemanticArena<'id> {
    #[inline]
    fn drop_with(self, alloc: &'a BrandedAlloc<'id, A>) {
        self.free(alloc);
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct ScopeEntry {
    scope_depth: u32,
    slot: u32,
    name: NameId,
}

#[inline]
fn lookup_debruijn(scopes: &[ScopeEntry], cur_depth: u32, name: NameId) -> Option<(u32, u32)> {
    let mut i = scopes.len();
    while i > 0 {
        i -= 1;
        let entry = scopes[i];
        if entry.name == name {
            let rel_depth = cur_depth.checked_sub(entry.scope_depth)?;
            return Some((rel_depth, entry.slot));
        }
    }
    None
}

#[inline]
fn hash_len_bytes(hasher: &mut Hasher, bytes: &[u8]) {
    let len_u64 = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
    hasher.update(&len_u64.to_le_bytes());
    hasher.update(bytes);
}

// ---------------------------------------------------------------------------
// 3. RenamePreservationIndex (Zero-Invalidation Proof / PGO / WarmCode Index)
// ---------------------------------------------------------------------------

/// Stored artifact binding row keyed by [`SemanticItemId`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct SemanticBindingRow {
    semantic_id: SemanticItemId,
    proof_cert_digest: ProofCertDigest,
    blzpgo_key: BlzPgoKey,
    warm_code_key: WarmCodeKey,
}

/// Stored human path row pointing into `RenamePreservationIndex::path_arena`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct HumanPathRow {
    semantic_id: SemanticItemId,
    off: u32,
    len: u32,
}

/// Zero-copy view returned by [`RenamePreservationIndex::query_by_semantic_id`].
#[derive(Clone, Copy, Debug)]
pub struct SemanticBindingView<'a> {
    pub semantic_id: SemanticItemId,
    pub proof_cert_digest: ProofCertDigest,
    pub blzpgo_key: BlzPgoKey,
    pub warm_code_key: WarmCodeKey,
    paths: &'a [HumanPathRow],
    path_arena: &'a [u8],
}

impl<'a> SemanticBindingView<'a> {
    /// Number of human paths currently bound to this [`SemanticItemId`].
    #[inline]
    pub fn human_path_count(&self) -> usize {
        self.paths.len()
    }

    /// Returns the `idx`-th human path bound to this [`SemanticItemId`].
    pub fn human_path(&self, idx: usize) -> Option<&'a str> {
        let row = self.paths.get(idx)?;
        let r = slice_range(row.off, row.len).ok()?;
        let bytes = self.path_arena.get(r)?;
        core::str::from_utf8(bytes).ok()
    }

    /// Whether `path` is currently registered as a human path for this [`SemanticItemId`].
    pub fn contains_human_path(&self, path: &str) -> bool {
        let target = path.as_bytes();
        for row in self.paths {
            if let Ok(r) = slice_range(row.off, row.len) {
                if self.path_arena.get(r) == Some(target) {
                    return true;
                }
            }
        }
        false
    }
}

/// One group of alpha-equivalent duplicate definitions sharing a single [`SemanticItemId`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct AlphaDuplicateGroup {
    pub semantic_id: SemanticItemId,
    pub path_count: u32,
}

/// Linear result of [`RenamePreservationIndex::find_alpha_duplicates`] (zero stored allocators).
#[blaze::linear]
#[derive(Debug)]
pub struct AlphaDuplicates<'id> {
    pub groups: UnmanagedVec<'id, AlphaDuplicateGroup>,
}

impl<'id> AlphaDuplicates<'id> {
    #[inline]
    pub fn as_slice(&self) -> &[AlphaDuplicateGroup] {
        self.groups.as_slice()
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.groups.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.groups.is_empty()
    }

    #[inline]
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.groups.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for AlphaDuplicates<'id> {
    #[inline]
    fn drop_with(self, alloc: &'a BrandedAlloc<'id, A>) {
        self.free(alloc);
    }
}

/// Summary of [`RenamePreservationIndex::verify_refactor_preserves_proofs`].
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct RefactorProofReport {
    pub checked_count: u32,
    pub preserved_count: u32,
    pub missing_items: u32,
    pub invalidated_proofs: u32,
    pub invalidated_pgo: u32,
    pub invalidated_warm_code: u32,
}

impl RefactorProofReport {
    /// True iff every checked [`SemanticItemId`] survived with 0 proof/PGO/WarmCode invalidations.
    #[inline]
    pub const fn is_zero_invalidation(&self) -> bool {
        self.missing_items == 0
            && self.invalidated_proofs == 0
            && self.invalidated_pgo == 0
            && self.invalidated_warm_code == 0
            && self.preserved_count == self.checked_count
    }
}

/// Maps `SemanticItemId -> { proof_cert_digest, blzpgo_key, warm_code_key, human_paths[] }` with
/// **zero stored allocators** (`CompactVec` + `BrandedAlloc` + `DropWith`).
///
/// Renaming a function, alpha-renaming its locals/parameters, or moving it across files/modules
/// updates only `human_paths` while preserving `proof_cert_digest`, `blzpgo_key`, and
/// `warm_code_key` with **0 invalidations**.
#[blaze::linear]
pub struct RenamePreservationIndex<'id> {
    /// Sorted by `semantic_id` (unique).
    bindings: CompactVec<SemanticBindingRow>,
    /// Sorted by `(semantic_id, path_bytes)` (unique per `(semantic_id, path)`).
    human_paths: CompactVec<HumanPathRow>,
    /// Contiguous UTF-8 storage for all human paths.
    path_arena: CompactVec<u8>,
    _brand: PhantomData<Brand<'id>>,
}

impl fmt::Debug for RenamePreservationIndex<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RenamePreservationIndex")
            .field("bindings", &self.bindings.as_slice())
            .field("human_paths", &self.human_paths.as_slice())
            .field("path_arena", &self.path_arena.as_slice())
            .finish()
    }
}

impl<'id> RenamePreservationIndex<'id> {
    /// Creates an empty [`RenamePreservationIndex`].
    #[inline]
    pub const fn new() -> RenamePreservationIndex<'id> {
        RenamePreservationIndex {
            bindings: CompactVec::new(),
            human_paths: CompactVec::new(),
            path_arena: CompactVec::new(),
            _brand: PhantomData,
        }
    }

    /// Number of distinct [`SemanticItemId`] entries indexed.
    #[inline]
    pub fn item_count(&self) -> usize {
        self.bindings.len()
    }

    /// Registers a `SemanticItemId` with its proof/PGO/WarmCode artifact bindings and human path.
    ///
    /// If `semantic_id` already exists in the index, non-empty artifact digests are preserved
    /// (unless updated from `EMPTY`) and `human_path` is added as an alias (enabling alpha-duplicate
    /// detection without invalidating existing bindings).
    pub fn register_item<A: Allocator>(
        &mut self,
        semantic_id: SemanticItemId,
        human_path: &str,
        proof_cert_digest: ProofCertDigest,
        blzpgo_key: BlzPgoKey,
        warm_code_key: WarmCodeKey,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), SemanticError> {
        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        with alloc = alloc_cap {
            if human_path.is_empty() {
                return Err(SemanticError::EmptyPath);
            }

            match self.bindings.as_slice().binary_search_by_key(&semantic_id, |r| r.semantic_id) {
                Ok(pos) => {
                    if let Some(slot) = self.bindings.as_mut_slice().get_mut(pos) {
                        if slot.proof_cert_digest.is_empty() && !proof_cert_digest.is_empty() {
                            slot.proof_cert_digest = proof_cert_digest;
                        }
                        if slot.blzpgo_key.is_empty() && !blzpgo_key.is_empty() {
                            slot.blzpgo_key = blzpgo_key;
                        }
                        if slot.warm_code_key.is_empty() && !warm_code_key.is_empty() {
                            slot.warm_code_key = warm_code_key;
                        }
                    }
                }
                Err(_) => {
                    self.bindings
                        .try_push(SemanticBindingRow {
                            semantic_id,
                            proof_cert_digest,
                            blzpgo_key,
                            warm_code_key,
                        })
                        .map_err(|_| SemanticError::AllocFailure)?;
                    self.bindings.as_mut_slice().sort_unstable_by_key(|r| r.semantic_id);
                }
            }

            self.insert_human_path(semantic_id, human_path)
        }
    }

    /// Renames or relocates `old_path` to `new_path` for `semantic_id` while keeping
    /// `proof_cert_digest`, `blzpgo_key`, and `warm_code_key` intact (0 invalidations).
    ///
    /// Returns `Ok(true)` if `old_path` was found and updated, `Ok(false)` if `old_path` was not
    /// present for `semantic_id`.
    pub fn rename_human_path<A: Allocator>(
        &mut self,
        semantic_id: SemanticItemId,
        old_path: &str,
        new_path: &str,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<bool, SemanticError> {
        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        with alloc = alloc_cap {
            if old_path.is_empty() || new_path.is_empty() {
                return Err(SemanticError::EmptyPath);
            }
            let target = old_path.as_bytes();
            let mut found_idx: Option<usize> = None;
            for (idx, row) in self.human_paths.as_slice().iter().enumerate() {
                if row.semantic_id == semantic_id {
                    if let Ok(r) = slice_range(row.off, row.len) {
                        if self.path_arena.as_slice().get(r) == Some(target) {
                            found_idx = Some(idx);
                            break;
                        }
                    }
                }
            }
            let Some(idx) = found_idx else {
                return Ok(false);
            };

            let off = to_u32(self.path_arena.len())?;
            let len = to_u32(new_path.len())?;
            self.path_arena
                .try_extend_from_slice(new_path.as_bytes())
                .map_err(|_| SemanticError::AllocFailure)?;

            if let Some(slot) = self.human_paths.as_mut_slice().get_mut(idx) {
                slot.off = off;
                slot.len = len;
            }
            self.sort_and_dedup_human_paths();
            Ok(true)
        }
    }

    /// O(log N) lookup by [`SemanticItemId`].
    pub fn query_by_semantic_id(&self, semantic_id: SemanticItemId) -> Option<SemanticBindingView<'_>> {
        let pos = self
            .bindings
            .as_slice()
            .binary_search_by_key(&semantic_id, |r| r.semantic_id)
            .ok()?;
        let row = *self.bindings.as_slice().get(pos)?;

        let paths_slice = self.human_paths.as_slice();
        let start = paths_slice.partition_point(|p| p.semantic_id < semantic_id);
        let mut end = start;
        while let Some(p) = paths_slice.get(end) {
            if p.semantic_id != semantic_id {
                break;
            }
            end += 1;
        }

        Some(SemanticBindingView {
            semantic_id: row.semantic_id,
            proof_cert_digest: row.proof_cert_digest,
            blzpgo_key: row.blzpgo_key,
            warm_code_key: row.warm_code_key,
            paths: paths_slice.get(start..end).unwrap_or(&[]),
            path_arena: self.path_arena.as_slice(),
        })
    }

    /// Finds every [`SemanticItemId`] with two or more distinct human paths (alpha-equivalent
    /// duplicate definitions across the codebase).
    pub fn find_alpha_duplicates<A: Allocator>(
        &self,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<AlphaDuplicates<'id>, SemanticError> {
        let mut groups = LinearGuard::new(
            UnmanagedVec::<AlphaDuplicateGroup>::new(),
            move |v| v.free(alloc),
        );
        let slice = self.human_paths.as_slice();
        let mut i = 0usize;
        while i < slice.len() {
            let sid = slice[i].semantic_id;
            let mut j = i + 1;
            while j < slice.len() && slice[j].semantic_id == sid {
                j += 1;
            }
            let count = j - i;
            if count >= 2 {
                groups
                    .try_push(
                        alloc,
                        AlphaDuplicateGroup { semantic_id: sid, path_count: to_u32(count)? },
                    )
                    .map_err(|_| SemanticError::AllocFailure)?;
            }
            i = j;
        }
        Ok(AlphaDuplicates { groups: LinearGuard::dismiss(groups) })
    }

    /// Verifies that refactoring/renaming preserved proof certificates, `.blzpgo` profiles, and
    /// `WarmCodeImage` bindings across `before` and `after` for every `SemanticItemId` in
    /// `checked_ids` (with 0 invalidations).
    pub fn verify_refactor_preserves_proofs(
        before: &RenamePreservationIndex<'id>,
        after: &RenamePreservationIndex<'id>,
        checked_ids: &[SemanticItemId],
    ) -> RefactorProofReport {
        let mut report = RefactorProofReport::default();
        for &sid in checked_ids {
            report.checked_count = report.checked_count.saturating_add(1);
            let Some(pre) = before.query_by_semantic_id(sid) else {
                report.missing_items = report.missing_items.saturating_add(1);
                continue;
            };
            let Some(post) = after.query_by_semantic_id(sid) else {
                report.missing_items = report.missing_items.saturating_add(1);
                continue;
            };
            let mut ok = true;
            if pre.proof_cert_digest != post.proof_cert_digest {
                report.invalidated_proofs = report.invalidated_proofs.saturating_add(1);
                ok = false;
            }
            if pre.blzpgo_key != post.blzpgo_key {
                report.invalidated_pgo = report.invalidated_pgo.saturating_add(1);
                ok = false;
            }
            if pre.warm_code_key != post.warm_code_key {
                report.invalidated_warm_code = report.invalidated_warm_code.saturating_add(1);
                ok = false;
            }
            if ok {
                report.preserved_count = report.preserved_count.saturating_add(1);
            }
        }
        report
    }

    /// Deep-clones the index in `alloc` (useful for before/after refactor verification).
    pub fn clone_in<A: Allocator>(
        &self,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<RenamePreservationIndex<'id>, SemanticError> {
        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        with alloc = alloc_cap {
            let mut bindings = LinearGuard::new(
                CompactVec::<SemanticBindingRow>::new(),
                move |v| v.drop_with(alloc_cap),
            );
            bindings
                .try_extend_from_slice(self.bindings.as_slice())
                .map_err(|_| SemanticError::AllocFailure)?;
            let mut human_paths = LinearGuard::new(
                CompactVec::<HumanPathRow>::new(),
                move |v| v.drop_with(alloc_cap),
            );
            human_paths
                .try_extend_from_slice(self.human_paths.as_slice())
                .map_err(|_| SemanticError::AllocFailure)?;
            let mut path_arena = LinearGuard::new(
                CompactVec::<u8>::new(),
                move |v| v.drop_with(alloc_cap),
            );
            path_arena
                .try_extend_from_slice(self.path_arena.as_slice())
                .map_err(|_| SemanticError::AllocFailure)?;
            Ok(RenamePreservationIndex {
                bindings: LinearGuard::dismiss(bindings),
                human_paths: LinearGuard::dismiss(human_paths),
                path_arena: LinearGuard::dismiss(path_arena),
                _brand: PhantomData,
            })
        }
    }

    fn insert_human_path(
        &mut self,
        semantic_id: SemanticItemId,
        human_path: &str,
    ) -> Result<(), SemanticError> using alloc: Alloc<'_> {
        let target = human_path.as_bytes();
        for row in self.human_paths.as_slice() {
            if row.semantic_id == semantic_id {
                if let Ok(r) = slice_range(row.off, row.len) {
                    if self.path_arena.as_slice().get(r) == Some(target) {
                        return Ok(());
                    }
                }
            }
        }
        let off = to_u32(self.path_arena.len())?;
        let len = to_u32(target.len())?;
        self.path_arena
            .try_extend_from_slice(target)
            .map_err(|_| SemanticError::AllocFailure)?;
        self.human_paths
            .try_push(HumanPathRow { semantic_id, off, len })
            .map_err(|_| SemanticError::AllocFailure)?;
        self.sort_and_dedup_human_paths();
        Ok(())
    }

    fn sort_and_dedup_human_paths(&mut self) {
        let arena = self.path_arena.as_slice();
        self.human_paths.as_mut_slice().sort_unstable_by(|a, b| {
            let ord = a.semantic_id.cmp(&b.semantic_id);
            if ord != core::cmp::Ordering::Equal {
                return ord;
            }
            let ba = slice_range(a.off, a.len)
                .ok()
                .and_then(|r| arena.get(r))
                .unwrap_or(&[]);
            let bb = slice_range(b.off, b.len)
                .ok()
                .and_then(|r| arena.get(r))
                .unwrap_or(&[]);
            ba.cmp(bb)
        });
        // Dedup adjacent identical `(semantic_id, path_bytes)` rows in place.
        let total = self.human_paths.len();
        if total <= 1 {
            return;
        }
        let mut write = 1usize;
        for read in 1..total {
            let prev = self.human_paths.as_slice()[write - 1];
            let curr = self.human_paths.as_slice()[read];
            let same = prev.semantic_id == curr.semantic_id && {
                let pa = slice_range(prev.off, prev.len)
                    .ok()
                    .and_then(|r| self.path_arena.as_slice().get(r));
                let pb = slice_range(curr.off, curr.len)
                    .ok()
                    .and_then(|r| self.path_arena.as_slice().get(r));
                pa == pb
            };
            if !same {
                if write != read {
                    self.human_paths.as_mut_slice()[write] = curr;
                }
                write += 1;
            }
        }
        self.human_paths.truncate(write);
    }

    /// Consumes and frees all index allocations using `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        let RenamePreservationIndex { bindings, human_paths, path_arena, .. } = self;
        let _g0 = LinearGuard::new(path_arena, move |v| v.drop_with(alloc_cap));
        let _g1 = LinearGuard::new(human_paths, move |v| v.drop_with(alloc_cap));
        bindings.drop_with(alloc_cap);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for RenamePreservationIndex<'id> {
    #[inline]
    fn drop_with(self, alloc: &'a BrandedAlloc<'id, A>) {
        self.free(alloc);
    }
}
