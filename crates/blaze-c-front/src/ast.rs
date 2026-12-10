//! Compact branded Struct-of-Arrays (SoA) AST for C11/C23/GNU (with C++ hooks) with
//! **zero stored allocators** and iterative depth-bounded traversal (`<= MOST_DEPTH`).
//!
//! Follows the Aro / Zig / `blaze-lir` columnar layout:
//! - Hot per-node columns: `tags` (`1 B`), `flags` (`2 B`), `lhs` (`4 B`), `rhs` (`4 B`) = `11 B`
//! - Cold per-node column: `spans` (`12 B`)
//! - Flat CSR side tables: `extra` (`u32` words), `node_lists` (`NodeId`s), `roots` (`NodeId`s)
//!
//! Every node is addressed by a `4 B` [`NodeId`] handle; every buffer is a branded
//! [`UnmanagedVec`] freed via [`DropWith`] / [`Ast::free`].
//! In parsed rows, omitted flags are zero and `NONE` denotes an absent operand or symbol.
//! A layout written as `extra[...]` stores the starting [`ExtraIdx`] of those words.

#![blaze::sans_io]

use core::alloc::Allocator;
use core::fmt;

use blaze_c::{CSafetyMode, NONE};
use blaze_own::{AllocFailure, BrandedAlloc, DropWith, LinearGuard, Refused, UnmanagedVec};

use crate::pp::Sym;
use crate::source::Span;

/// Maximum AST nesting depth enforced by builders and iterative traversals (Rule 18).
pub const MOST_DEPTH: usize = 256;

/// Handle to a node in [`Ast`] (`4 B`, `Copy`). [`NodeId::NONE`] denotes an absent child.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct NodeId(pub u32);

impl NodeId {
    pub const NONE: NodeId = NodeId(NONE);

    #[inline]
    pub const fn is_none(self) -> bool {
        self.0 == NONE
    }

    #[inline]
    pub const fn is_some(self) -> bool {
        self.0 != NONE
    }
}

/// Handle into [`Ast::extra`] (`4 B`, `Copy`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ExtraIdx(pub u32);

impl ExtraIdx {
    pub const NONE: ExtraIdx = ExtraIdx(NONE);
}

/// Contiguous CSR range inside [`Ast::node_lists`] (`8 B`, `Copy`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct NodeRange {
    pub start: u32,
    pub len: u32,
}

impl NodeRange {
    pub const EMPTY: NodeRange = NodeRange { start: 0, len: 0 };

    #[inline]
    pub const fn is_empty(self) -> bool {
        self.len == 0
    }
}

/// Compact `1 B` AST node tag (`#[repr(u8)]`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u8)]
pub enum NodeKind {
    // Declarations
    /// `lhs = declarations.start`, `rhs = declarations.len`.
    TranslationUnit = 0,
    /// `lhs = name Sym`, `rhs = type NodeId`.
    TypedefDecl = 1,
    /// `lhs = name Sym`, `rhs = extra[type, initializer-or-NONE]`, `flags = DeclFlags` bits.
    VarDecl = 2,
    /// `lhs = name Sym`, `rhs = extra[return type, params.start, params.len, body-or-NONE]`.
    /// `flags` is the safety override: 0 inherits, 1 checked, 2 raw, 3 SFI.
    FnDecl = 3,
    /// `lhs = name Sym or NONE`, `rhs = type NodeId`. For an ellipsis, both are NONE and
    /// `flags = 1`.
    ParamDecl = 4,
    /// `flags = is_union`, `lhs = tag Sym or NONE`, `rhs = extra[fields.start, fields.len]`.
    RecordDecl = 5,
    /// `lhs = name Sym or NONE`, `rhs = type NodeId` for `flags = 0`, or
    /// `rhs = extra[type, bit-field width]` for `flags = 1`.
    FieldDecl = 6,
    EnumDecl = 7,
    EnumeratorDecl = 8,
    StaticAssert = 9,
    AsmDecl = 10,
    /// Translation-unit marker for an explicitly packed record definition.
    /// `lhs = alignment in bytes`, `rhs = NONE` and the span identifies the affected record.
    PragmaPack = 11,
    NamespaceDecl = 12,

    // Type specifiers / declarators
    /// `flags = BuiltinTyKind` in the low byte and qualifiers in the high byte.
    /// `lhs = bit width or NONE`, `rhs = NONE`.
    TyBuiltin = 20,
    /// `flags = qualifiers`, `lhs = pointee type`, `rhs = NONE`.
    TyPointer = 21,
    TyReference = 22,
    /// `lhs = element type`, `rhs = length expression-or-NONE`.
    TyArray = 23,
    /// `lhs = return type`, `rhs = extra[params.start, params.len]`, `flags = variadic`.
    TyFunction = 24,
    /// `lhs = name Sym`, `rhs = NONE`.
    TyNamed = 25,
    /// `flags = is_union`, `lhs = tag Sym or NONE`, `rhs = record declaration-or-NONE`.
    TyRecord = 26,
    TyEnum = 27,
    TyTypeof = 28,
    TyAtomic = 29,
    TyComplex = 30,
    /// `lhs = qualified type`, `rhs = NONE`, `flags = qualifier bits`.
    TyAttributed = 31,

    // Statements
    /// `lhs = statements.start`, `rhs = statements.len`.
    StmtCompound = 40,
    /// `lhs = expression`, `rhs = NONE`.
    StmtExpr = 41,
    /// `lhs = condition`, `rhs = extra[then statement, else statement-or-NONE]`.
    StmtIf = 42,
    StmtSwitch = 43,
    StmtCase = 44,
    StmtDefault = 45,
    /// `lhs = condition`, `rhs = body`.
    StmtWhile = 46,
    /// `lhs = body`, `rhs = condition`.
    StmtDoWhile = 47,
    /// `lhs = initializer-or-NONE`, `rhs = extra[condition-or-NONE, step-or-NONE, body]`.
    StmtFor = 48,
    /// `lhs = expression-or-NONE`, `rhs = NONE`.
    StmtReturn = 49,
    /// No payload. Both operands are NONE.
    StmtBreak = 50,
    /// No payload. Both operands are NONE.
    StmtContinue = 51,
    StmtGoto = 52,
    StmtLabel = 53,
    /// Inline assembly marker. Both operands are NONE and the span covers the statement.
    StmtAsm = 54,
    /// No payload. Both operands are NONE.
    StmtEmpty = 55,

    // Expressions
    /// `flags` stores unsigned in bit 0 and LP64 wide integer rank in bit 1.
    /// `lhs = low 32 bits`, `rhs = high 32 bits`.
    ExprIntLit = 60,
    ExprFloatLit = 61,
    /// `lhs = character value as u32`, `rhs = NONE`.
    ExprCharLit = 62,
    ExprStrLit = 63,
    /// `lhs = boolean value (0 or 1)`, `rhs = NONE`.
    ExprBoolLit = 64,
    /// `lhs = 0`, `rhs = NONE`.
    ExprNullptr = 65,
    /// `lhs = name Sym`, `rhs = NONE`.
    ExprIdent = 66,
    /// `flags = UnaryOp`, `lhs = operand`, `rhs = NONE`.
    ExprUnary = 67,
    /// `flags = BinaryOp`, `lhs = left expression`, `rhs = right expression`.
    ExprBinary = 68,
    /// `lhs = condition`, `rhs = extra[then expression, else expression]`.
    ExprTernary = 69,
    /// `lhs = callee`, `rhs = extra[args.start, args.len]`.
    ExprCall = 70,
    /// `lhs = base expression`, `rhs = index expression`.
    ExprIndex = 71,
    /// `flags = is_arrow`, `lhs = base expression`, `rhs = field name Sym`.
    ExprMember = 72,
    /// `lhs = target type`, `rhs = expression`.
    ExprCast = 73,
    ExprCompoundLit = 74,
    /// `lhs = initializers.start`, `rhs = initializers.len`.
    ExprInitList = 75,
    ExprDesignatedInit = 76,
    /// `lhs = operand expression`, `rhs = NONE`.
    ExprSizeofExpr = 77,
    /// `lhs = operand type`, `rhs = NONE`.
    ExprSizeofType = 78,
    ExprAlignofType = 79,
    ExprOffsetof = 80,
    ExprGeneric = 81,
    ExprStmtExpr = 82,
    ExprVaArg = 83,
}

/// Unary operator subkind stored in `flags` for [`NodeKind::ExprUnary`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u16)]
pub enum UnaryOp {
    Plus = 0,
    Neg = 1,
    BitNot = 2,
    LogNot = 3,
    Deref = 4,
    AddrOf = 5,
    PreInc = 6,
    PreDec = 7,
    PostInc = 8,
    PostDec = 9,
    Extension = 10,
}

/// Binary operator subkind stored in `flags` for [`NodeKind::ExprBinary`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u16)]
pub enum BinaryOp {
    Mul = 0,
    Div = 1,
    Rem = 2,
    Add = 3,
    Sub = 4,
    Shl = 5,
    Shr = 6,
    Lt = 7,
    Le = 8,
    Gt = 9,
    Ge = 10,
    Eq = 11,
    Ne = 12,
    BitAnd = 13,
    BitXor = 14,
    BitOr = 15,
    LogAnd = 16,
    LogOr = 17,
    Assign = 18,
    MulAssign = 19,
    DivAssign = 20,
    RemAssign = 21,
    AddAssign = 22,
    SubAssign = 23,
    ShlAssign = 24,
    ShrAssign = 25,
    AndAssign = 26,
    XorAssign = 27,
    OrAssign = 28,
    Comma = 29,
}

/// Builtin C scalar type subkind stored in `flags` for [`NodeKind::TyBuiltin`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u16)]
pub enum BuiltinTyKind {
    Void = 0,
    Bool = 1,
    Char = 2,
    SChar = 3,
    UChar = 4,
    Short = 5,
    UShort = 6,
    Int = 7,
    UInt = 8,
    Long = 9,
    ULong = 10,
    LongLong = 11,
    ULongLong = 12,
    Int128 = 13,
    UInt128 = 14,
    Float = 15,
    Double = 16,
    LongDouble = 17,
    Float16 = 18,
    Float128 = 19,
    BitIntSigned = 20,
    BitIntUnsigned = 21,
}

/// Typed AST construction / traversal errors.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AstError {
    Alloc(AllocFailure),
    TooManyNodes,
    DepthExceeded { max_depth: usize },
    InvalidNode { id: NodeId },
}

impl From<AllocFailure> for AstError {
    #[inline]
    fn from(err: AllocFailure) -> AstError {
        AstError::Alloc(err)
    }
}

impl<T> From<Refused<T>> for AstError {
    #[inline]
    fn from(err: Refused<T>) -> AstError {
        AstError::Alloc(err.why)
    }
}

impl fmt::Display for AstError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            AstError::Alloc(e) => write!(f, "AST allocation failed: {e}"),
            AstError::TooManyNodes => write!(f, "AST node or extra pool exceeded u32 limit"),
            AstError::DepthExceeded { max_depth } => {
                write!(f, "AST nesting depth exceeded maximum {max_depth}")
            }
            AstError::InvalidNode { id } => write!(f, "invalid AST node handle {:?}", id),
        }
    }
}

/// Borrowed view of one node row in [`Ast`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct NodeRow {
    pub id: NodeId,
    pub kind: NodeKind,
    pub flags: u16,
    pub lhs: u32,
    pub rhs: u32,
    pub span: Span,
}

/// Qualifier and storage bits for variable declarations. The low qualifier bits also
/// describe pointer and attributed types, and occupy the high byte of builtin type flags.
pub struct DeclFlags;

impl DeclFlags {
    pub const CONST: u16 = 1 << 0;
    pub const VOLATILE: u16 = 1 << 1;
    pub const RESTRICT: u16 = 1 << 2;
    pub const STATIC: u16 = 1 << 3;
    pub const EXTERN: u16 = 1 << 4;
    pub const INLINE: u16 = 1 << 5;
}

/// Decoded function declaration. A prototype has a NONE body.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FnDecl {
    pub name: Sym,
    pub safety: Option<CSafetyMode>,
    pub ret_ty: NodeId,
    pub params: NodeRange,
    pub body: NodeId,
}

/// Decoded function type.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FunctionTy {
    pub ret_ty: NodeId,
    pub params: NodeRange,
    pub variadic: bool,
}

/// Decoded variable declaration.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct VarDecl {
    pub name: Sym,
    pub flags: u16,
    pub ty: NodeId,
    pub init: NodeId,
}

/// Decoded branches of an if statement. An absent else branch is NONE.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct IfArms {
    pub then_stmt: NodeId,
    pub else_stmt: NodeId,
}

/// Decoded for statement. Omitted initializer, condition, and step are NONE.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ForStmt {
    pub init: NodeId,
    pub cond: NodeId,
    pub step: NodeId,
    pub body: NodeId,
}

pub(crate) struct AstCheckpoint {
    nodes: usize,
    extra: usize,
    lists: usize,
    roots: usize,
}

struct Children<'a> {
    before: [NodeId; 3],
    list: &'a [NodeId],
    after: NodeId,
}

/// Compact Struct-of-Arrays AST arena with **zero stored allocators** (`128 B` header).
///
/// Every column is an [`UnmanagedVec`] freed via [`Ast::free`] or [`DropWith::drop_with`].
#[blaze::linear]
pub struct Ast<'id> {
    tags: UnmanagedVec<'id, NodeKind>,
    flags: UnmanagedVec<'id, u16>,
    lhs: UnmanagedVec<'id, u32>,
    rhs: UnmanagedVec<'id, u32>,
    spans: UnmanagedVec<'id, Span>,
    extra: UnmanagedVec<'id, u32>,
    node_lists: UnmanagedVec<'id, NodeId>,
    roots: UnmanagedVec<'id, NodeId>,
}

impl<'id> Ast<'id> {
    /// Creates an empty AST arena with zero allocations.
    #[inline]
    pub const fn new() -> Ast<'id> {
        Ast {
            tags: UnmanagedVec::new(),
            flags: UnmanagedVec::new(),
            lhs: UnmanagedVec::new(),
            rhs: UnmanagedVec::new(),
            spans: UnmanagedVec::new(),
            extra: UnmanagedVec::new(),
            node_lists: UnmanagedVec::new(),
            roots: UnmanagedVec::new(),
        }
    }

    /// Total number of nodes stored in this arena.
    #[inline]
    pub fn len(&self) -> usize {
        self.tags.len()
    }

    /// True if no nodes have been pushed.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.tags.is_empty()
    }

    /// Top-level declaration handles in translation-unit order.
    #[inline]
    pub fn roots(&self) -> &[NodeId] {
        self.roots.as_slice()
    }

    pub(crate) fn checkpoint(&self) -> AstCheckpoint {
        AstCheckpoint {
            nodes: self.len(),
            extra: self.extra.len(),
            lists: self.node_lists.len(),
            roots: self.roots.len(),
        }
    }

    pub(crate) fn rollback(&mut self, checkpoint: AstCheckpoint) {
        self.tags.truncate(checkpoint.nodes);
        self.flags.truncate(checkpoint.nodes);
        self.lhs.truncate(checkpoint.nodes);
        self.rhs.truncate(checkpoint.nodes);
        self.spans.truncate(checkpoint.nodes);
        self.extra.truncate(checkpoint.extra);
        self.node_lists.truncate(checkpoint.lists);
        self.roots.truncate(checkpoint.roots);
    }

    /// Extra payload words slice.
    #[inline]
    pub fn extra(&self) -> &[u32] {
        self.extra.as_slice()
    }

    /// Flat child node list slice for `range`.
    #[inline]
    pub fn list(&self, range: NodeRange) -> &[NodeId] {
        let s = range.start as usize;
        let e = s.saturating_add(range.len as usize);
        self.node_lists.as_slice().get(s..e).unwrap_or(&[])
    }

    /// Fetches a node row by [`NodeId`].
    #[inline]
    pub fn get(&self, id: NodeId) -> Option<NodeRow> {
        if id.is_none() {
            return None;
        }
        let i = id.0 as usize;
        let &kind = self.tags.get(i)?;
        Some(NodeRow {
            id,
            kind,
            flags: self.flags[i],
            lhs: self.lhs[i],
            rhs: self.rhs[i],
            span: self.spans[i],
        })
    }

    /// Pushes a raw SoA node row and returns its [`NodeId`].
    pub fn push_node<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        kind: NodeKind,
        flags: u16,
        lhs: u32,
        rhs: u32,
        span: Span,
    ) -> Result<NodeId, AstError> {
        let idx = u32::try_from(self.tags.len())
            .ok()
            .filter(|&n| n < NONE)
            .ok_or(AstError::TooManyNodes)?;
        // Reserve all 5 parallel columns before pushing so an OOM leaves every column in lockstep.
        self.tags.try_reserve(alloc, 1)?;
        self.flags.try_reserve(alloc, 1)?;
        self.lhs.try_reserve(alloc, 1)?;
        self.rhs.try_reserve(alloc, 1)?;
        self.spans.try_reserve(alloc, 1)?;

        let _ = self.tags.try_push(alloc, kind);
        let _ = self.flags.try_push(alloc, flags);
        let _ = self.lhs.try_push(alloc, lhs);
        let _ = self.rhs.try_push(alloc, rhs);
        let _ = self.spans.try_push(alloc, span);
        Ok(NodeId(idx))
    }

    /// Appends a top-level declaration node to [`Self::roots`].
    pub fn push_root<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        node: NodeId,
    ) -> Result<(), AstError> {
        self.roots.try_push(alloc, node)?;
        Ok(())
    }

    /// Appends a contiguous slice of child [`NodeId`]s to [`Ast::node_lists`].
    pub fn push_list<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        items: &[NodeId],
    ) -> Result<NodeRange, AstError> {
        let start = u32::try_from(self.node_lists.len())
            .ok()
            .filter(|&n| n < NONE)
            .ok_or(AstError::TooManyNodes)?;
        let len = u32::try_from(items.len())
            .ok()
            .filter(|&n| start.checked_add(n).is_some_and(|e| e < NONE))
            .ok_or(AstError::TooManyNodes)?;
        self.node_lists.try_extend_from_slice(alloc, items)?;
        Ok(NodeRange { start, len })
    }

    /// Appends extra payload `u32` words and returns the starting [`ExtraIdx`].
    pub fn push_extra<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        words: &[u32],
    ) -> Result<ExtraIdx, AstError> {
        let start = u32::try_from(self.extra.len())
            .ok()
            .filter(|&n| n < NONE)
            .ok_or(AstError::TooManyNodes)?;
        let _end = u32::try_from(words.len())
            .ok()
            .and_then(|n| start.checked_add(n))
            .filter(|&e| e < NONE)
            .ok_or(AstError::TooManyNodes)?;
        self.extra.try_extend_from_slice(alloc, words)?;
        Ok(ExtraIdx(start))
    }

    // -----------------------------------------------------------------------------------------
    // Typed Builder Helpers
    // -----------------------------------------------------------------------------------------

    /// Pushes a 64-bit integer literal node (packs bits into `lhs`/`rhs`, unsigned in `flags` bit 0).
    pub fn push_int_lit<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        value: u64,
        unsigned: bool,
        span: Span,
    ) -> Result<NodeId, AstError> {
        let lo = value as u32;
        let hi = (value >> 32) as u32;
        self.push_node(alloc, NodeKind::ExprIntLit, u16::from(unsigned), lo, hi, span)
    }

    /// Decodes a 64-bit integer literal node back into `(bits, unsigned)`.
    #[inline]
    pub fn int_lit_value(&self, id: NodeId) -> Option<(u64, bool)> {
        let row = self.get(id)?;
        if row.kind != NodeKind::ExprIntLit {
            return None;
        }
        let bits = (row.lhs as u64) | ((row.rhs as u64) << 32);
        Some((bits, (row.flags & 1) != 0))
    }

    /// Pushes an identifier expression referencing interned [`Sym`].
    pub fn push_ident<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        sym: Sym,
        span: Span,
    ) -> Result<NodeId, AstError> {
        self.push_node(alloc, NodeKind::ExprIdent, 0, sym.0, NONE, span)
    }

    /// Pushes a unary expression node.
    pub fn push_unary<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        op: UnaryOp,
        operand: NodeId,
        span: Span,
    ) -> Result<NodeId, AstError> {
        self.push_node(alloc, NodeKind::ExprUnary, op as u16, operand.0, NONE, span)
    }

    /// Pushes a binary expression node.
    pub fn push_binary<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        op: BinaryOp,
        lhs: NodeId,
        rhs: NodeId,
        span: Span,
    ) -> Result<NodeId, AstError> {
        self.push_node(alloc, NodeKind::ExprBinary, op as u16, lhs.0, rhs.0, span)
    }

    /// Pushes a ternary `cond ? then_e : else_e` expression (`lhs = cond`, `rhs = extra[then, else]`).
    pub fn push_ternary<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        cond: NodeId,
        then_expr: NodeId,
        else_expr: NodeId,
        span: Span,
    ) -> Result<NodeId, AstError> {
        let extra = self.push_extra(alloc, &[then_expr.0, else_expr.0])?;
        self.push_node(alloc, NodeKind::ExprTernary, 0, cond.0, extra.0, span)
    }

    /// Pushes a builtin scalar type node (optional bit width in `lhs` for `_BitInt(N)`).
    pub fn push_builtin_ty<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        ty: BuiltinTyKind,
        quals: u8,
        bit_width: u32,
        span: Span,
    ) -> Result<NodeId, AstError> {
        let flags = (ty as u16) | ((quals as u16) << 8);
        self.push_node(alloc, NodeKind::TyBuiltin, flags, bit_width, NONE, span)
    }

    /// Pushes a pointer type node (`lhs = pointee`, `flags = quals`).
    pub fn push_pointer_ty<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        pointee: NodeId,
        quals: u8,
        span: Span,
    ) -> Result<NodeId, AstError> {
        self.push_node(alloc, NodeKind::TyPointer, quals as u16, pointee.0, NONE, span)
    }

    /// Pushes a struct/union record declaration (`lhs = name Sym`, `rhs = NodeRange` via `extra[start, len]`).
    pub fn push_record_decl<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        is_union: bool,
        name: Sym,
        fields: NodeRange,
        span: Span,
    ) -> Result<NodeId, AstError> {
        let extra = self.push_extra(alloc, &[fields.start, fields.len])?;
        self.push_node(alloc, NodeKind::RecordDecl, u16::from(is_union), name.0, extra.0, span)
    }

    /// Pushes a record field declaration (`lhs = name Sym`, `rhs = ty NodeId`, `flags = has_bitfield`).
    pub fn push_field_decl<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        name: Sym,
        ty: NodeId,
        bitfield_expr: NodeId,
        span: Span,
    ) -> Result<NodeId, AstError> {
        if bitfield_expr.is_none() {
            self.push_node(alloc, NodeKind::FieldDecl, 0, name.0, ty.0, span)
        } else {
            let extra = self.push_extra(alloc, &[ty.0, bitfield_expr.0])?;
            self.push_node(alloc, NodeKind::FieldDecl, 1, name.0, extra.0, span)
        }
    }

    /// Pushes a compound statement (`{ stmt... }`, `lhs = list.start`, `rhs = list.len`).
    pub fn push_compound_stmt<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        stmts: NodeRange,
        span: Span,
    ) -> Result<NodeId, AstError> {
        self.push_node(alloc, NodeKind::StmtCompound, 0, stmts.start, stmts.len, span)
    }

    /// Pushes a [`NodeKind::TranslationUnit`] row.
    pub fn push_translation_unit<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        declarations: NodeRange,
        span: Span,
    ) -> Result<NodeId, AstError> {
        self.push_node(alloc, NodeKind::TranslationUnit, 0, declarations.start, declarations.len, span)
    }

    /// Pushes a [`NodeKind::TypedefDecl`] row.
    pub fn push_typedef_decl<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        name: Sym,
        ty: NodeId,
        span: Span,
    ) -> Result<NodeId, AstError> {
        self.push_node(alloc, NodeKind::TypedefDecl, 0, name.0, ty.0, span)
    }

    /// Pushes a [`NodeKind::ParamDecl`] row.
    pub fn push_param_decl<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        name: Sym,
        ty: NodeId,
        span: Span,
    ) -> Result<NodeId, AstError> {
        self.push_node(alloc, NodeKind::ParamDecl, 0, name.0, ty.0, span)
    }

    /// Pushes a [`NodeKind::ParamDecl`] row marking an ellipsis.
    pub fn push_variadic_param<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        span: Span,
    ) -> Result<NodeId, AstError> {
        self.push_node(alloc, NodeKind::ParamDecl, 1, NONE, NONE, span)
    }

    /// Pushes a [`NodeKind::TyArray`] row.
    pub fn push_array_ty<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        elem: NodeId,
        len: NodeId,
        span: Span,
    ) -> Result<NodeId, AstError> {
        self.push_node(alloc, NodeKind::TyArray, 0, elem.0, len.0, span)
    }

    /// Pushes a [`NodeKind::TyRecord`] row.
    pub fn push_record_ty<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        is_union: bool,
        name: Sym,
        decl: NodeId,
        span: Span,
    ) -> Result<NodeId, AstError> {
        self.push_node(alloc, NodeKind::TyRecord, u16::from(is_union), name.0, decl.0, span)
    }

    /// Pushes a [`NodeKind::TyNamed`] row.
    pub fn push_named_ty<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        name: Sym,
        span: Span,
    ) -> Result<NodeId, AstError> {
        self.push_node(alloc, NodeKind::TyNamed, 0, name.0, NONE, span)
    }

    /// Pushes a [`NodeKind::TyAttributed`] row.
    pub fn push_qualified_ty<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        ty: NodeId,
        quals: u8,
        span: Span,
    ) -> Result<NodeId, AstError> {
        self.push_node(alloc, NodeKind::TyAttributed, u16::from(quals), ty.0, NONE, span)
    }

    /// Pushes a [`NodeKind::StmtExpr`] row.
    pub fn push_expr_stmt<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        expr: NodeId,
        span: Span,
    ) -> Result<NodeId, AstError> {
        self.push_node(alloc, NodeKind::StmtExpr, 0, expr.0, NONE, span)
    }

    /// Pushes a [`NodeKind::StmtWhile`] row.
    pub fn push_while_stmt<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        cond: NodeId,
        body: NodeId,
        span: Span,
    ) -> Result<NodeId, AstError> {
        self.push_node(alloc, NodeKind::StmtWhile, 0, cond.0, body.0, span)
    }

    /// Pushes a [`NodeKind::StmtDoWhile`] row.
    pub fn push_do_while_stmt<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        body: NodeId,
        cond: NodeId,
        span: Span,
    ) -> Result<NodeId, AstError> {
        self.push_node(alloc, NodeKind::StmtDoWhile, 0, body.0, cond.0, span)
    }

    /// Pushes a [`NodeKind::StmtReturn`] row.
    pub fn push_return_stmt<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        expr: NodeId,
        span: Span,
    ) -> Result<NodeId, AstError> {
        self.push_node(alloc, NodeKind::StmtReturn, 0, expr.0, NONE, span)
    }

    /// Pushes a [`NodeKind::StmtBreak`] row.
    pub fn push_break_stmt<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        span: Span,
    ) -> Result<NodeId, AstError> {
        self.push_node(alloc, NodeKind::StmtBreak, 0, NONE, NONE, span)
    }

    /// Pushes a [`NodeKind::StmtContinue`] row.
    pub fn push_continue_stmt<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        span: Span,
    ) -> Result<NodeId, AstError> {
        self.push_node(alloc, NodeKind::StmtContinue, 0, NONE, NONE, span)
    }

    /// Pushes a [`NodeKind::StmtAsm`] row.
    pub fn push_asm_stmt<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        span: Span,
    ) -> Result<NodeId, AstError> {
        self.push_node(alloc, NodeKind::StmtAsm, 0, NONE, NONE, span)
    }

    /// Pushes a [`NodeKind::StmtEmpty`] row.
    pub fn push_empty_stmt<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        span: Span,
    ) -> Result<NodeId, AstError> {
        self.push_node(alloc, NodeKind::StmtEmpty, 0, NONE, NONE, span)
    }

    /// Pushes a [`NodeKind::ExprIndex`] row.
    pub fn push_index<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        base: NodeId,
        index: NodeId,
        span: Span,
    ) -> Result<NodeId, AstError> {
        self.push_node(alloc, NodeKind::ExprIndex, 0, base.0, index.0, span)
    }

    /// Pushes a [`NodeKind::ExprMember`] row.
    pub fn push_member<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        base: NodeId,
        field: Sym,
        is_arrow: bool,
        span: Span,
    ) -> Result<NodeId, AstError> {
        self.push_node(alloc, NodeKind::ExprMember, u16::from(is_arrow), base.0, field.0, span)
    }

    /// Pushes a [`NodeKind::ExprCast`] row.
    pub fn push_cast<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        target: NodeId,
        expr: NodeId,
        span: Span,
    ) -> Result<NodeId, AstError> {
        self.push_node(alloc, NodeKind::ExprCast, 0, target.0, expr.0, span)
    }

    /// Pushes a [`NodeKind::ExprSizeofType`] row.
    pub fn push_sizeof_type<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        ty: NodeId,
        span: Span,
    ) -> Result<NodeId, AstError> {
        self.push_node(alloc, NodeKind::ExprSizeofType, 0, ty.0, NONE, span)
    }

    /// Pushes a [`NodeKind::ExprSizeofExpr`] row.
    pub fn push_sizeof_expr<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        expr: NodeId,
        span: Span,
    ) -> Result<NodeId, AstError> {
        self.push_node(alloc, NodeKind::ExprSizeofExpr, 0, expr.0, NONE, span)
    }

    /// Pushes a [`NodeKind::ExprInitList`] row.
    pub fn push_init_list<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        items: NodeRange,
        span: Span,
    ) -> Result<NodeId, AstError> {
        self.push_node(alloc, NodeKind::ExprInitList, 0, items.start, items.len, span)
    }

    /// Pushes a [`NodeKind::ExprCharLit`] row.
    pub fn push_char_lit<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        ch: u32,
        span: Span,
    ) -> Result<NodeId, AstError> {
        self.push_node(alloc, NodeKind::ExprCharLit, 0, ch, NONE, span)
    }

    /// Pushes a [`NodeKind::ExprBoolLit`] row.
    pub fn push_bool_lit<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        value: bool,
        span: Span,
    ) -> Result<NodeId, AstError> {
        self.push_node(alloc, NodeKind::ExprBoolLit, 0, u32::from(value), NONE, span)
    }

    /// Pushes a [`NodeKind::ExprNullptr`] row.
    pub fn push_nullptr<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        span: Span,
    ) -> Result<NodeId, AstError> {
        self.push_node(alloc, NodeKind::ExprNullptr, 0, 0, NONE, span)
    }

    /// Pushes a function definition or prototype (NONE body).
    pub fn push_fn_decl<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        name: Sym,
        safety: Option<CSafetyMode>,
        ret_ty: NodeId,
        params: NodeRange,
        body: NodeId,
        span: Span,
    ) -> Result<NodeId, AstError> {
        let flags = safety.map_or(0, |mode| u16::from(mode.tag_byte()) + 1);
        let extra = self.push_extra(alloc, &[ret_ty.0, params.start, params.len, body.0])?;
        self.push_node(alloc, NodeKind::FnDecl, flags, name.0, extra.0, span)
    }

    /// Pushes a [`NodeKind::TyFunction`] row.
    pub fn push_function_ty<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        ret_ty: NodeId,
        params: NodeRange,
        variadic: bool,
        span: Span,
    ) -> Result<NodeId, AstError> {
        let extra = self.push_extra(alloc, &[params.start, params.len])?;
        self.push_node(alloc, NodeKind::TyFunction, u16::from(variadic), ret_ty.0, extra.0, span)
    }

    /// Pushes a [`NodeKind::VarDecl`] row.
    pub fn push_var_decl<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        name: Sym,
        flags: u16,
        ty: NodeId,
        init: NodeId,
        span: Span,
    ) -> Result<NodeId, AstError> {
        let extra = self.push_extra(alloc, &[ty.0, init.0])?;
        self.push_node(alloc, NodeKind::VarDecl, flags, name.0, extra.0, span)
    }

    /// Pushes a [`NodeKind::StmtIf`] row.
    pub fn push_if_stmt<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        cond: NodeId,
        then_stmt: NodeId,
        else_stmt: NodeId,
        span: Span,
    ) -> Result<NodeId, AstError> {
        let extra = self.push_extra(alloc, &[then_stmt.0, else_stmt.0])?;
        self.push_node(alloc, NodeKind::StmtIf, 0, cond.0, extra.0, span)
    }

    /// Pushes a [`NodeKind::StmtFor`] row.
    pub fn push_for_stmt<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        init: NodeId,
        cond: NodeId,
        step: NodeId,
        body: NodeId,
        span: Span,
    ) -> Result<NodeId, AstError> {
        let extra = self.push_extra(alloc, &[cond.0, step.0, body.0])?;
        self.push_node(alloc, NodeKind::StmtFor, 0, init.0, extra.0, span)
    }

    /// Pushes a [`NodeKind::ExprCall`] row.
    pub fn push_call<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        callee: NodeId,
        args: NodeRange,
        span: Span,
    ) -> Result<NodeId, AstError> {
        let extra = self.push_extra(alloc, &[args.start, args.len])?;
        self.push_node(alloc, NodeKind::ExprCall, 0, callee.0, extra.0, span)
    }

    /// Reads an exact extra payload beginning at `idx`.
    pub fn extra_words<const N: usize>(&self, idx: ExtraIdx) -> Option<[u32; N]> {
        let start = idx.0 as usize;
        self.extra().get(start..start.checked_add(N)?)?.try_into().ok()
    }

    /// Reads the function declaration at `id`.
    pub fn fn_decl(&self, id: NodeId) -> Option<FnDecl> {
        let row = self.get(id)?;
        if row.kind != NodeKind::FnDecl {
            return None;
        }
        let safety = match row.flags {
            0 => None,
            1 => Some(CSafetyMode::CheckedPointers),
            2 => Some(CSafetyMode::RawC),
            3 => Some(CSafetyMode::LeanSfi),
            _ => return None,
        };
        let [ret_ty, start, len, body] = self.extra_words(ExtraIdx(row.rhs))?;
        Some(FnDecl {
            name: Sym(row.lhs),
            safety,
            ret_ty: NodeId(ret_ty),
            params: NodeRange { start, len },
            body: NodeId(body),
        })
    }

    /// Reads the function type at `id`.
    pub fn function_ty(&self, id: NodeId) -> Option<FunctionTy> {
        let row = self.get(id)?;
        if row.kind != NodeKind::TyFunction {
            return None;
        }
        let [start, len] = self.extra_words(ExtraIdx(row.rhs))?;
        Some(FunctionTy {
            ret_ty: NodeId(row.lhs),
            params: NodeRange { start, len },
            variadic: row.flags != 0,
        })
    }

    /// Reads the variable declaration at `id`.
    pub fn var_decl(&self, id: NodeId) -> Option<VarDecl> {
        let row = self.get(id)?;
        if row.kind != NodeKind::VarDecl {
            return None;
        }
        let [ty, init] = self.extra_words(ExtraIdx(row.rhs))?;
        Some(VarDecl {
            name: Sym(row.lhs),
            flags: row.flags,
            ty: NodeId(ty),
            init: NodeId(init),
        })
    }

    /// Reads the child list of a translation unit, block, initializer, record, or call.
    pub fn node_range(&self, id: NodeId) -> Option<NodeRange> {
        let row = self.get(id)?;
        match row.kind {
            NodeKind::TranslationUnit | NodeKind::StmtCompound | NodeKind::ExprInitList => {
                Some(NodeRange { start: row.lhs, len: row.rhs })
            }
            NodeKind::RecordDecl | NodeKind::ExprCall => {
                let [start, len] = self.extra_words(ExtraIdx(row.rhs))?;
                Some(NodeRange { start, len })
            }
            _ => None,
        }
    }

    /// Reads the branch children of an if statement at `id`.
    pub fn if_arms(&self, id: NodeId) -> Option<IfArms> {
        let row = self.get(id)?;
        if row.kind != NodeKind::StmtIf {
            return None;
        }
        let [then_stmt, else_stmt] = self.extra_words(ExtraIdx(row.rhs))?;
        Some(IfArms { then_stmt: NodeId(then_stmt), else_stmt: NodeId(else_stmt) })
    }

    /// Reads the for statement at `id`.
    pub fn for_stmt(&self, id: NodeId) -> Option<ForStmt> {
        let row = self.get(id)?;
        if row.kind != NodeKind::StmtFor {
            return None;
        }
        let [cond, step, body] = self.extra_words(ExtraIdx(row.rhs))?;
        Some(ForStmt {
            init: NodeId(row.lhs),
            cond: NodeId(cond),
            step: NodeId(step),
            body: NodeId(body),
        })
    }

    // -----------------------------------------------------------------------------------------
    // Iterative, Depth-Bounded Traversal (Zero Call-Stack Recursion)
    // -----------------------------------------------------------------------------------------

    fn children(&self, row: NodeRow) -> Children<'_> {
        let mut children = Children { before: [NodeId::NONE; 3], list: &[], after: NodeId::NONE };
        let lhs = NodeId(row.lhs);
        let rhs = NodeId(row.rhs);
        let extra = ExtraIdx(row.rhs);
        match row.kind {
            NodeKind::ExprUnary
            | NodeKind::ExprMember
            | NodeKind::ExprSizeofType
            | NodeKind::ExprSizeofExpr
            | NodeKind::TyPointer
            | NodeKind::TyReference
            | NodeKind::TyAtomic
            | NodeKind::TyAttributed
            | NodeKind::StmtExpr
            | NodeKind::StmtReturn => {
                children.before[0] = lhs;
            }
            NodeKind::TyRecord | NodeKind::TypedefDecl | NodeKind::ParamDecl => {
                children.before[0] = rhs;
            }
            NodeKind::ExprBinary
            | NodeKind::ExprIndex
            | NodeKind::ExprCast
            | NodeKind::TyArray
            | NodeKind::StmtWhile
            | NodeKind::StmtDoWhile => {
                children.before[0] = lhs;
                children.before[1] = rhs;
            }
            NodeKind::ExprTernary | NodeKind::StmtIf => {
                children.before[0] = lhs;
                if let Some([then_node, else_node]) = self.extra_words(extra) {
                    children.before[1] = NodeId(then_node);
                    children.before[2] = NodeId(else_node);
                }
            }
            NodeKind::StmtFor => {
                children.before[0] = lhs;
                if let Some([cond, step, body]) = self.extra_words(extra) {
                    children.before[1] = NodeId(cond);
                    children.before[2] = NodeId(step);
                    children.after = NodeId(body);
                }
            }
            NodeKind::FnDecl => {
                if let Some([ret_ty, start, len, body]) = self.extra_words(extra) {
                    children.before[0] = NodeId(ret_ty);
                    children.list = self.list(NodeRange { start, len });
                    children.after = NodeId(body);
                }
            }
            NodeKind::TyFunction | NodeKind::ExprCall | NodeKind::RecordDecl => {
                if row.kind != NodeKind::RecordDecl {
                    children.before[0] = lhs;
                }
                if let Some([start, len]) = self.extra_words(extra) {
                    children.list = self.list(NodeRange { start, len });
                }
            }
            NodeKind::FieldDecl if row.flags == 0 => {
                children.before[0] = rhs;
            }
            NodeKind::FieldDecl | NodeKind::VarDecl => {
                if let Some([ty, expression]) = self.extra_words(extra) {
                    children.before[0] = NodeId(ty);
                    children.before[1] = NodeId(expression);
                }
            }
            NodeKind::StmtCompound | NodeKind::ExprInitList | NodeKind::TranslationUnit => {
                children.list = self.list(NodeRange { start: row.lhs, len: row.rhs });
            }
            _ => {}
        }
        children
    }

    /// Visits `root` and all descendants in preorder using an explicit branded work stack,
    /// enforcing `depth <= MOST_DEPTH` (`AstError::DepthExceeded`).
    pub fn walk_preorder<A: Allocator, F: FnMut(NodeRow, usize)>(
        &self,
        alloc: &BrandedAlloc<'id, A>,
        root: NodeId,
        mut visit: F,
    ) -> Result<usize, AstError> {
        if self.get(root).is_none() {
            return Err(AstError::InvalidNode { id: root });
        }
        let mut stack = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, (NodeId, u16)>| v.free(alloc),
        );
        stack.try_push(alloc, (root, 0u16))?;
        let mut visited: usize = 0;

        while let Some((id, depth)) = stack.pop() {
            if (depth as usize) > MOST_DEPTH {
                return Err(AstError::DepthExceeded { max_depth: MOST_DEPTH });
            }
            let Some(row) = self.get(id) else {
                return Err(AstError::InvalidNode { id });
            };
            visit(row, depth as usize);
            visited += 1;

            let next_depth = depth.saturating_add(1);
            let children = self.children(row);
            // Reverse the push order so preorder visits children left to right.
            for child in core::iter::once(children.after)
                .chain(children.list.iter().rev().copied())
                .chain(children.before.into_iter().rev())
                .filter(|child| child.is_some())
            {
                stack.try_push(alloc, (child, next_depth))?;
            }
        }
        Ok(visited)
    }

    /// Computes the maximum nesting depth of `root` iteratively (failing past [`MOST_DEPTH`]).
    pub fn max_depth<A: Allocator>(
        &self,
        alloc: &BrandedAlloc<'id, A>,
        root: NodeId,
    ) -> Result<usize, AstError> {
        let mut max_d = 0usize;
        self.walk_preorder(alloc, root, |_row, depth| {
            if depth > max_d {
                max_d = depth;
            }
        })?;
        Ok(max_d)
    }

    /// Releases every SoA column back to `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.tags.free(alloc);
        self.flags.free(alloc);
        self.lhs.free(alloc);
        self.rhs.free(alloc);
        self.spans.free(alloc);
        self.extra.free(alloc);
        self.node_lists.free(alloc);
        self.roots.free(alloc);
    }
}

impl<'id, A: Allocator> DropWith<&BrandedAlloc<'id, A>> for Ast<'id> {
    #[inline]
    fn drop_with(self, alloc: &BrandedAlloc<'id, A>) {
        self.free(alloc);
    }
}
