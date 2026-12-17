//! Compact Struct-of-Arrays (SoA) AST for C11/C23/GNU (with C++ hooks) with
//! **zero stored allocators** and iterative depth-bounded traversal (`<= MOST_DEPTH`).
//!
//! Follows the Aro / Zig / `blaze-lir` columnar layout:
//! - Hot per-node columns: `tags` (`1 B`), `flags` (`2 B`), `lhs` (`4 B`), `rhs` (`4 B`) = `11 B`
//! - Cold per-node column: `spans` (`12 B`)
//! - Flat CSR side tables: `extra` (`u32` words), `node_lists` (`NodeId`s), `roots` (`NodeId`s)
//!
//! Every node is addressed by a `4 B` [`NodeId`] handle; every buffer is a
//! [`CompactVec`] freed via [`DropWith`] / [`Ast::free`].
//! In parsed rows, omitted flags are zero and `NONE` denotes an absent operand or symbol.
//! A layout written as `extra[...]` stores the starting [`ExtraIdx`] of those words.

#![blaze::sans_io]

use core::fmt;

use blaze_own::cap::CompactVec;
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, Refused};

use super::pp::Sym;
use super::source::Span;
use crate::model::{join, split};
use crate::{CSafetyMode, NONE, at};

/// Maximum AST nesting depth enforced by builders and iterative traversals (Rule 18).
pub const MOST_DEPTH: usize = 256;

// Bound storage before reserving any column. A declaration can share a type
// with many siblings, so preorder also needs a separate bound on repeated work.
const MAX_NODES: u32 = 2 * 1024 * 1024;
const MAX_SIDE_WORDS: u32 = 4 * MAX_NODES;
const MAX_WALK_WORK: u32 = 8 * MAX_NODES;

/// Handle to a node in [`Ast`] (`4 B`, `Copy`). [`NodeId::NONE`] denotes an absent child.
#[derive(PartialOrd, Ord)]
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
#[derive(PartialOrd, Ord)]
pub struct ExtraIdx(pub u32);

impl ExtraIdx {
    pub const NONE: ExtraIdx = ExtraIdx(NONE);
}

/// Contiguous CSR range inside [`Ast::node_lists`] (`8 B`, `Copy`).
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
    /// `flags` stores unsigned in bit 0 and 64-bit width in bit 1.
    /// `lhs = low 32 bits`, `rhs = high 32 bits`.
    ExprIntLit = 60,
    ExprFloatLit = 61,
    /// `lhs = u32 character value`, `rhs = NONE`.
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

impl UnaryOp {
    /// Encoding in the AST flags column.
    pub const fn code(self) -> u16 {
        match self {
            Self::Plus => 0,
            Self::Neg => 1,
            Self::BitNot => 2,
            Self::LogNot => 3,
            Self::Deref => 4,
            Self::AddrOf => 5,
            Self::PreInc => 6,
            Self::PreDec => 7,
            Self::PostInc => 8,
            Self::PostDec => 9,
            Self::Extension => 10,
        }
    }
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

impl BinaryOp {
    /// Encoding in the AST flags column.
    pub const fn code(self) -> u16 {
        match self {
            Self::Mul => 0,
            Self::Div => 1,
            Self::Rem => 2,
            Self::Add => 3,
            Self::Sub => 4,
            Self::Shl => 5,
            Self::Shr => 6,
            Self::Lt => 7,
            Self::Le => 8,
            Self::Gt => 9,
            Self::Ge => 10,
            Self::Eq => 11,
            Self::Ne => 12,
            Self::BitAnd => 13,
            Self::BitXor => 14,
            Self::BitOr => 15,
            Self::LogAnd => 16,
            Self::LogOr => 17,
            Self::Assign => 18,
            Self::MulAssign => 19,
            Self::DivAssign => 20,
            Self::RemAssign => 21,
            Self::AddAssign => 22,
            Self::SubAssign => 23,
            Self::ShlAssign => 24,
            Self::ShrAssign => 25,
            Self::AndAssign => 26,
            Self::XorAssign => 27,
            Self::OrAssign => 28,
            Self::Comma => 29,
        }
    }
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

impl BuiltinTyKind {
    /// Encoding in the AST flags column.
    pub const fn code(self) -> u16 {
        match self {
            Self::Void => 0,
            Self::Bool => 1,
            Self::Char => 2,
            Self::SChar => 3,
            Self::UChar => 4,
            Self::Short => 5,
            Self::UShort => 6,
            Self::Int => 7,
            Self::UInt => 8,
            Self::Long => 9,
            Self::ULong => 10,
            Self::LongLong => 11,
            Self::ULongLong => 12,
            Self::Int128 => 13,
            Self::UInt128 => 14,
            Self::Float => 15,
            Self::Double => 16,
            Self::LongDouble => 17,
            Self::Float16 => 18,
            Self::Float128 => 19,
            Self::BitIntSigned => 20,
            Self::BitIntUnsigned => 21,
        }
    }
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

impl<T: Copy> From<Refused<T>> for AstError {
    #[inline]
    fn from(err: Refused<T>) -> AstError {
        AstError::Alloc(err.why)
    }
}

impl fmt::Display for AstError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            AstError::Alloc(e) => write!(f, "AST allocation failed: {e}"),
            AstError::TooManyNodes => write!(f, "AST storage or traversal limit exceeded"),
            AstError::DepthExceeded { max_depth } => {
                write!(f, "AST nesting depth exceeded maximum {max_depth}")
            }
            AstError::InvalidNode { id } => write!(f, "invalid AST node handle {:?}", id),
        }
    }
}

/// Borrowed view of one node row in [`Ast`].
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
pub struct FnDecl {
    pub name: Sym,
    pub safety: Option<CSafetyMode>,
    pub ret_ty: NodeId,
    pub params: NodeRange,
    pub body: NodeId,
}

/// Decoded function type.
pub struct FunctionTy {
    pub ret_ty: NodeId,
    pub params: NodeRange,
    pub variadic: bool,
}

/// Decoded variable declaration.
pub struct VarDecl {
    pub name: Sym,
    pub flags: u16,
    pub ty: NodeId,
    pub init: NodeId,
}

/// Decoded branches of an if statement. An absent else branch is NONE.
pub struct IfArms {
    pub then_stmt: NodeId,
    pub else_stmt: NodeId,
}

/// Decoded for statement. Omitted initializer, condition, and step are NONE.
pub struct ForStmt {
    pub init: NodeId,
    pub cond: NodeId,
    pub step: NodeId,
    pub body: NodeId,
}

pub(super) struct AstCheckpoint {
    nodes: u32,
    extra: u32,
    lists: u32,
    roots: u32,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<AstCheckpoint>() == 16);

struct Children<'a> {
    list: &'a [NodeId],
    before: [NodeId; 3],
    after: NodeId,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Children<'_>>() == 32);

/// Compact Struct-of-Arrays AST arena with **zero stored allocators** (`128 B` header).
///
/// Every column is a [`CompactVec`] freed via [`Ast::free`] or [`DropWith::drop_with`].
#[blaze::linear]
pub struct Ast {
    tags: CompactVec<NodeKind>,
    flags: CompactVec<u16>,
    lhs: CompactVec<u32>,
    rhs: CompactVec<u32>,
    spans: CompactVec<Span>,
    extra: CompactVec<u32>,
    node_lists: CompactVec<NodeId>,
    roots: CompactVec<NodeId>,
}

impl Ast {
    /// Creates an empty AST arena with zero allocations.
    #[inline]
    pub const fn new() -> Ast {
        Ast {
            tags: CompactVec::new(),
            flags: CompactVec::new(),
            lhs: CompactVec::new(),
            rhs: CompactVec::new(),
            spans: CompactVec::new(),
            extra: CompactVec::new(),
            node_lists: CompactVec::new(),
            roots: CompactVec::new(),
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

    pub(super) fn checkpoint(&self) -> Result<AstCheckpoint, AstError> {
        Ok(AstCheckpoint {
            nodes: u32::try_from(self.len()).map_err(|_| AstError::TooManyNodes)?,
            extra: u32::try_from(self.extra.len()).map_err(|_| AstError::TooManyNodes)?,
            lists: u32::try_from(self.node_lists.len()).map_err(|_| AstError::TooManyNodes)?,
            roots: u32::try_from(self.roots.len()).map_err(|_| AstError::TooManyNodes)?,
        })
    }

    pub(super) fn rollback(&mut self, checkpoint: AstCheckpoint) {
        let nodes = at(checkpoint.nodes);
        self.tags.truncate(nodes);
        self.flags.truncate(nodes);
        self.lhs.truncate(nodes);
        self.rhs.truncate(nodes);
        self.spans.truncate(nodes);
        self.extra.truncate(at(checkpoint.extra));
        self.node_lists.truncate(at(checkpoint.lists));
        self.roots.truncate(at(checkpoint.roots));
    }

    /// Extra payload words slice.
    #[inline]
    pub fn extra(&self) -> &[u32] {
        self.extra.as_slice()
    }

    /// Flat child node list slice for `range`.
    #[inline]
    pub fn list(&self, range: NodeRange) -> &[NodeId] {
        self.checked_list(range).unwrap_or(&[])
    }

    fn checked_list(&self, range: NodeRange) -> Option<&[NodeId]> {
        let end = range.start.checked_add(range.len)?;
        self.node_lists.as_slice().get(at(range.start)..at(end))
    }

    /// Fetches a node row by [`NodeId`].
    #[inline]
    pub fn get(&self, id: NodeId) -> Option<NodeRow> {
        if id.is_none() {
            return None;
        }
        let i = at(id.0);
        let &kind = self.tags.get(i)?;
        Some(NodeRow {
            id,
            kind,
            flags: *self.flags.get(i)?,
            lhs: *self.lhs.get(i)?,
            rhs: *self.rhs.get(i)?,
            span: *self.spans.get(i)?,
        })
    }

    /// Pushes a raw SoA node row and returns its [`NodeId`].
    pub fn push_node(
        &mut self,
        kind: NodeKind,
        flags: u16,
        lhs: u32,
        rhs: u32,
        span: Span,
    ) -> Result<NodeId, AstError> using alloc: Alloc<'_> {
        let Ok(idx) = u32::try_from(self.tags.len()) else {
            return Err(AstError::TooManyNodes);
        };
        if idx >= MAX_NODES {
            return Err(AstError::TooManyNodes);
        }
        // Reserve all 5 parallel columns before pushing so an OOM leaves every column in lockstep.
        self.tags.try_reserve(1)?;
        self.flags.try_reserve(1)?;
        self.lhs.try_reserve(1)?;
        self.rhs.try_reserve(1)?;
        self.spans.try_reserve(1)?;

        self.tags.push(kind);
        self.flags.push(flags);
        self.lhs.push(lhs);
        self.rhs.push(rhs);
        self.spans.push(span);
        Ok(NodeId(idx))
    }

    /// Appends a top-level declaration node to [`Self::roots`].
    pub fn push_root(&mut self, node: NodeId) -> Result<(), AstError> using alloc: Alloc<'_> {
        if self.get(node).is_none() {
            return Err(AstError::InvalidNode { id: node });
        }
        if self.roots.len() >= at(MAX_NODES) {
            return Err(AstError::TooManyNodes);
        }
        self.roots.try_push(node)?;
        Ok(())
    }

    /// Appends a contiguous slice of child [`NodeId`]s to [`Ast::node_lists`].
    pub fn push_list(
        &mut self,
        items: &[NodeId],
    ) -> Result<NodeRange, AstError> using alloc: Alloc<'_> {
        let Ok(start) = u32::try_from(self.node_lists.len()) else {
            return Err(AstError::TooManyNodes);
        };
        let Ok(len) = u32::try_from(items.len()) else {
            return Err(AstError::TooManyNodes);
        };
        if start.checked_add(len).ok_or(AstError::TooManyNodes)? > MAX_SIDE_WORDS {
            return Err(AstError::TooManyNodes);
        }
        self.node_lists.try_extend_from_slice(items)?;
        Ok(NodeRange { start, len })
    }

    /// Appends extra payload `u32` words and returns the starting [`ExtraIdx`].
    pub fn push_extra(
        &mut self,
        words: &[u32],
    ) -> Result<ExtraIdx, AstError> using alloc: Alloc<'_> {
        let Ok(start) = u32::try_from(self.extra.len()) else {
            return Err(AstError::TooManyNodes);
        };
        let Ok(len) = u32::try_from(words.len()) else {
            return Err(AstError::TooManyNodes);
        };
        if start.checked_add(len).ok_or(AstError::TooManyNodes)? > MAX_SIDE_WORDS {
            return Err(AstError::TooManyNodes);
        }
        self.extra.try_extend_from_slice(words)?;
        Ok(ExtraIdx(start))
    }

    // -----------------------------------------------------------------------------------------
    // Typed Builder Helpers
    // -----------------------------------------------------------------------------------------

    /// Pushes a literal without a suffix, selecting the smallest fitting 32/64-bit width.
    pub fn push_int_lit(
        &mut self,
        value: u64,
        unsigned: bool,
        span: Span,
    ) -> Result<NodeId, AstError> using alloc: Alloc<'_> {
        self.push_typed_int_lit(value, unsigned, super::lex::needs_wide_int(value, unsigned), span)
    }

    pub(super) fn push_typed_int_lit(
        &mut self,
        value: u64,
        unsigned: bool,
        wide: bool,
        span: Span,
    ) -> Result<NodeId, AstError> using alloc: Alloc<'_> {
        let flags = u16::from(unsigned) | (u16::from(wide) << 1);
        let (lo, hi) = split(value);
        self.push_node(NodeKind::ExprIntLit, flags, lo, hi, span)
    }

    /// Decodes a 64-bit integer literal node back into `(bits, unsigned)`.
    #[inline]
    pub fn int_lit_value(&self, id: NodeId) -> Option<(u64, bool)> {
        let row = self.get(id)?;
        if row.kind != NodeKind::ExprIntLit {
            return None;
        }
        let bits = join(row.lhs, row.rhs);
        Some((bits, (row.flags & 1) != 0))
    }

    /// Pushes an identifier expression referencing interned [`Sym`].
    pub fn push_ident(
        &mut self,
        sym: Sym,
        span: Span,
    ) -> Result<NodeId, AstError> using alloc: Alloc<'_> {
        self.push_node(NodeKind::ExprIdent, 0, sym.0, NONE, span)
    }

    /// Pushes a unary expression node.
    pub fn push_unary(
        &mut self,
        op: UnaryOp,
        operand: NodeId,
        span: Span,
    ) -> Result<NodeId, AstError> using alloc: Alloc<'_> {
        self.push_node(NodeKind::ExprUnary, op.code(), operand.0, NONE, span)
    }

    /// Pushes a binary expression node.
    pub fn push_binary(
        &mut self,
        op: BinaryOp,
        lhs: NodeId,
        rhs: NodeId,
        span: Span,
    ) -> Result<NodeId, AstError> using alloc: Alloc<'_> {
        self.push_node(NodeKind::ExprBinary, op.code(), lhs.0, rhs.0, span)
    }

    /// Pushes a ternary `cond ? then_e : else_e` expression (`lhs = cond`, `rhs = extra[then, else]`).
    pub fn push_ternary(
        &mut self,
        cond: NodeId,
        then_expr: NodeId,
        else_expr: NodeId,
        span: Span,
    ) -> Result<NodeId, AstError> using alloc: Alloc<'_> {
        let extra = self.push_extra(&[then_expr.0, else_expr.0])?;
        self.push_node(NodeKind::ExprTernary, 0, cond.0, extra.0, span)
    }

    /// Pushes a builtin scalar type node (optional bit width in `lhs` for `_BitInt(N)`).
    pub fn push_builtin_ty(
        &mut self,
        ty: BuiltinTyKind,
        quals: u8,
        bit_width: u32,
        span: Span,
    ) -> Result<NodeId, AstError> using alloc: Alloc<'_> {
        let flags = ty.code() | (u16::from(quals) << 8);
        self.push_node(NodeKind::TyBuiltin, flags, bit_width, NONE, span)
    }

    /// Pushes a pointer type node (`lhs = pointee`, `flags = quals`).
    pub fn push_pointer_ty(
        &mut self,
        pointee: NodeId,
        quals: u8,
        span: Span,
    ) -> Result<NodeId, AstError> using alloc: Alloc<'_> {
        self.push_node(NodeKind::TyPointer, u16::from(quals), pointee.0, NONE, span)
    }

    /// Pushes a struct/union record declaration (`lhs = name Sym`, `rhs = NodeRange` via `extra[start, len]`).
    pub fn push_record_decl(
        &mut self,
        is_union: bool,
        name: Sym,
        fields: NodeRange,
        span: Span,
    ) -> Result<NodeId, AstError> using alloc: Alloc<'_> {
        let extra = self.push_extra(&[fields.start, fields.len])?;
        self.push_node(NodeKind::RecordDecl, u16::from(is_union), name.0, extra.0, span)
    }

    /// Pushes a record field declaration (`lhs = name Sym`, `rhs = ty NodeId`, `flags = has_bitfield`).
    pub fn push_field_decl(
        &mut self,
        name: Sym,
        ty: NodeId,
        bitfield_expr: NodeId,
        span: Span,
    ) -> Result<NodeId, AstError> using alloc: Alloc<'_> {
        if bitfield_expr.is_none() {
            self.push_node(NodeKind::FieldDecl, 0, name.0, ty.0, span)
        } else {
            let extra = self.push_extra(&[ty.0, bitfield_expr.0])?;
            self.push_node(NodeKind::FieldDecl, 1, name.0, extra.0, span)
        }
    }

    /// Pushes a compound statement (`{ stmt... }`, `lhs = list.start`, `rhs = list.len`).
    pub fn push_compound_stmt(
        &mut self,
        stmts: NodeRange,
        span: Span,
    ) -> Result<NodeId, AstError> using alloc: Alloc<'_> {
        self.push_node(NodeKind::StmtCompound, 0, stmts.start, stmts.len, span)
    }

    /// Pushes a [`NodeKind::TranslationUnit`] row.
    pub fn push_translation_unit(
        &mut self,
        declarations: NodeRange,
        span: Span,
    ) -> Result<NodeId, AstError> using alloc: Alloc<'_> {
        self.push_node(NodeKind::TranslationUnit, 0, declarations.start, declarations.len, span)
    }

    /// Pushes a [`NodeKind::TypedefDecl`] row.
    pub fn push_typedef_decl(
        &mut self,
        name: Sym,
        ty: NodeId,
        span: Span,
    ) -> Result<NodeId, AstError> using alloc: Alloc<'_> {
        self.push_node(NodeKind::TypedefDecl, 0, name.0, ty.0, span)
    }

    /// Pushes a [`NodeKind::ParamDecl`] row.
    pub fn push_param_decl(
        &mut self,
        name: Sym,
        ty: NodeId,
        span: Span,
    ) -> Result<NodeId, AstError> using alloc: Alloc<'_> {
        self.push_node(NodeKind::ParamDecl, 0, name.0, ty.0, span)
    }

    /// Pushes a [`NodeKind::ParamDecl`] row marking an ellipsis.
    pub fn push_variadic_param(
        &mut self,
        span: Span,
    ) -> Result<NodeId, AstError> using alloc: Alloc<'_> {
        self.push_node(NodeKind::ParamDecl, 1, NONE, NONE, span)
    }

    /// Pushes a [`NodeKind::TyArray`] row.
    pub fn push_array_ty(
        &mut self,
        elem: NodeId,
        len: NodeId,
        span: Span,
    ) -> Result<NodeId, AstError> using alloc: Alloc<'_> {
        self.push_node(NodeKind::TyArray, 0, elem.0, len.0, span)
    }

    /// Pushes a [`NodeKind::TyRecord`] row.
    pub fn push_record_ty(
        &mut self,
        is_union: bool,
        name: Sym,
        decl: NodeId,
        span: Span,
    ) -> Result<NodeId, AstError> using alloc: Alloc<'_> {
        self.push_node(NodeKind::TyRecord, u16::from(is_union), name.0, decl.0, span)
    }

    /// Pushes a [`NodeKind::TyNamed`] row.
    pub fn push_named_ty(
        &mut self,
        name: Sym,
        span: Span,
    ) -> Result<NodeId, AstError> using alloc: Alloc<'_> {
        self.push_node(NodeKind::TyNamed, 0, name.0, NONE, span)
    }

    /// Pushes a [`NodeKind::TyAttributed`] row.
    pub fn push_qualified_ty(
        &mut self,
        ty: NodeId,
        quals: u8,
        span: Span,
    ) -> Result<NodeId, AstError> using alloc: Alloc<'_> {
        self.push_node(NodeKind::TyAttributed, u16::from(quals), ty.0, NONE, span)
    }

    /// Pushes a [`NodeKind::StmtExpr`] row.
    pub fn push_expr_stmt(
        &mut self,
        expr: NodeId,
        span: Span,
    ) -> Result<NodeId, AstError> using alloc: Alloc<'_> {
        self.push_node(NodeKind::StmtExpr, 0, expr.0, NONE, span)
    }

    /// Pushes a [`NodeKind::StmtWhile`] row.
    pub fn push_while_stmt(
        &mut self,
        cond: NodeId,
        body: NodeId,
        span: Span,
    ) -> Result<NodeId, AstError> using alloc: Alloc<'_> {
        self.push_node(NodeKind::StmtWhile, 0, cond.0, body.0, span)
    }

    /// Pushes a [`NodeKind::StmtDoWhile`] row.
    pub fn push_do_while_stmt(
        &mut self,
        body: NodeId,
        cond: NodeId,
        span: Span,
    ) -> Result<NodeId, AstError> using alloc: Alloc<'_> {
        self.push_node(NodeKind::StmtDoWhile, 0, body.0, cond.0, span)
    }

    /// Pushes a [`NodeKind::StmtReturn`] row.
    pub fn push_return_stmt(
        &mut self,
        expr: NodeId,
        span: Span,
    ) -> Result<NodeId, AstError> using alloc: Alloc<'_> {
        self.push_node(NodeKind::StmtReturn, 0, expr.0, NONE, span)
    }

    /// Pushes a [`NodeKind::StmtBreak`] row.
    pub fn push_break_stmt(
        &mut self,
        span: Span,
    ) -> Result<NodeId, AstError> using alloc: Alloc<'_> {
        self.push_node(NodeKind::StmtBreak, 0, NONE, NONE, span)
    }

    /// Pushes a [`NodeKind::StmtContinue`] row.
    pub fn push_continue_stmt(
        &mut self,
        span: Span,
    ) -> Result<NodeId, AstError> using alloc: Alloc<'_> {
        self.push_node(NodeKind::StmtContinue, 0, NONE, NONE, span)
    }

    /// Pushes a [`NodeKind::StmtAsm`] row.
    pub fn push_asm_stmt(&mut self, span: Span) -> Result<NodeId, AstError> using alloc: Alloc<'_> {
        self.push_node(NodeKind::StmtAsm, 0, NONE, NONE, span)
    }

    /// Pushes a [`NodeKind::StmtEmpty`] row.
    pub fn push_empty_stmt(
        &mut self,
        span: Span,
    ) -> Result<NodeId, AstError> using alloc: Alloc<'_> {
        self.push_node(NodeKind::StmtEmpty, 0, NONE, NONE, span)
    }

    /// Pushes a [`NodeKind::ExprIndex`] row.
    pub fn push_index(
        &mut self,
        base: NodeId,
        index: NodeId,
        span: Span,
    ) -> Result<NodeId, AstError> using alloc: Alloc<'_> {
        self.push_node(NodeKind::ExprIndex, 0, base.0, index.0, span)
    }

    /// Pushes a [`NodeKind::ExprMember`] row.
    pub fn push_member(
        &mut self,
        base: NodeId,
        field: Sym,
        is_arrow: bool,
        span: Span,
    ) -> Result<NodeId, AstError> using alloc: Alloc<'_> {
        self.push_node(NodeKind::ExprMember, u16::from(is_arrow), base.0, field.0, span)
    }

    /// Pushes a [`NodeKind::ExprCast`] row.
    pub fn push_cast(
        &mut self,
        target: NodeId,
        expr: NodeId,
        span: Span,
    ) -> Result<NodeId, AstError> using alloc: Alloc<'_> {
        self.push_node(NodeKind::ExprCast, 0, target.0, expr.0, span)
    }

    /// Pushes a [`NodeKind::ExprSizeofType`] row.
    pub fn push_sizeof_type(
        &mut self,
        ty: NodeId,
        span: Span,
    ) -> Result<NodeId, AstError> using alloc: Alloc<'_> {
        self.push_node(NodeKind::ExprSizeofType, 0, ty.0, NONE, span)
    }

    /// Pushes a [`NodeKind::ExprSizeofExpr`] row.
    pub fn push_sizeof_expr(
        &mut self,
        expr: NodeId,
        span: Span,
    ) -> Result<NodeId, AstError> using alloc: Alloc<'_> {
        self.push_node(NodeKind::ExprSizeofExpr, 0, expr.0, NONE, span)
    }

    /// Pushes a [`NodeKind::ExprInitList`] row.
    pub fn push_init_list(
        &mut self,
        items: NodeRange,
        span: Span,
    ) -> Result<NodeId, AstError> using alloc: Alloc<'_> {
        self.push_node(NodeKind::ExprInitList, 0, items.start, items.len, span)
    }

    /// Pushes a [`NodeKind::ExprCharLit`] row.
    pub fn push_char_lit(
        &mut self,
        ch: u32,
        span: Span,
    ) -> Result<NodeId, AstError> using alloc: Alloc<'_> {
        self.push_node(NodeKind::ExprCharLit, 0, ch, NONE, span)
    }

    /// Pushes a [`NodeKind::ExprBoolLit`] row.
    pub fn push_bool_lit(
        &mut self,
        value: bool,
        span: Span,
    ) -> Result<NodeId, AstError> using alloc: Alloc<'_> {
        self.push_node(NodeKind::ExprBoolLit, 0, u32::from(value), NONE, span)
    }

    /// Pushes a [`NodeKind::ExprNullptr`] row.
    pub fn push_nullptr(&mut self, span: Span) -> Result<NodeId, AstError> using alloc: Alloc<'_> {
        self.push_node(NodeKind::ExprNullptr, 0, 0, NONE, span)
    }

    /// Pushes a function definition or prototype (NONE body).
    pub fn push_fn_decl(
        &mut self,
        name: Sym,
        safety: Option<CSafetyMode>,
        ret_ty: NodeId,
        params: NodeRange,
        body: NodeId,
        span: Span,
    ) -> Result<NodeId, AstError> using alloc: Alloc<'_> {
        let flags = safety.map_or(0, |mode| u16::from(mode.tag_byte()) + 1);
        let extra = self.push_extra(&[ret_ty.0, params.start, params.len, body.0])?;
        self.push_node(NodeKind::FnDecl, flags, name.0, extra.0, span)
    }

    /// Pushes a [`NodeKind::TyFunction`] row.
    pub fn push_function_ty(
        &mut self,
        ret_ty: NodeId,
        params: NodeRange,
        variadic: bool,
        span: Span,
    ) -> Result<NodeId, AstError> using alloc: Alloc<'_> {
        let extra = self.push_extra(&[params.start, params.len])?;
        self.push_node(NodeKind::TyFunction, u16::from(variadic), ret_ty.0, extra.0, span)
    }

    /// Pushes a [`NodeKind::VarDecl`] row.
    pub fn push_var_decl(
        &mut self,
        name: Sym,
        flags: u16,
        ty: NodeId,
        init: NodeId,
        span: Span,
    ) -> Result<NodeId, AstError> using alloc: Alloc<'_> {
        let extra = self.push_extra(&[ty.0, init.0])?;
        self.push_node(NodeKind::VarDecl, flags, name.0, extra.0, span)
    }

    /// Pushes a [`NodeKind::StmtIf`] row.
    pub fn push_if_stmt(
        &mut self,
        cond: NodeId,
        then_stmt: NodeId,
        else_stmt: NodeId,
        span: Span,
    ) -> Result<NodeId, AstError> using alloc: Alloc<'_> {
        let extra = self.push_extra(&[then_stmt.0, else_stmt.0])?;
        self.push_node(NodeKind::StmtIf, 0, cond.0, extra.0, span)
    }

    /// Pushes a [`NodeKind::StmtFor`] row.
    pub fn push_for_stmt(
        &mut self,
        init: NodeId,
        cond: NodeId,
        step: NodeId,
        body: NodeId,
        span: Span,
    ) -> Result<NodeId, AstError> using alloc: Alloc<'_> {
        let extra = self.push_extra(&[cond.0, step.0, body.0])?;
        self.push_node(NodeKind::StmtFor, 0, init.0, extra.0, span)
    }

    /// Pushes a [`NodeKind::ExprCall`] row.
    pub fn push_call(
        &mut self,
        callee: NodeId,
        args: NodeRange,
        span: Span,
    ) -> Result<NodeId, AstError> using alloc: Alloc<'_> {
        let extra = self.push_extra(&[args.start, args.len])?;
        self.push_node(NodeKind::ExprCall, 0, callee.0, extra.0, span)
    }

    /// Reads an exact extra payload beginning at `idx`.
    pub fn extra_words<const N: usize>(&self, idx: ExtraIdx) -> Option<[u32; N]> {
        let start = at(idx.0);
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
        let params = NodeRange { start, len };
        self.checked_list(params)?;
        Some(FnDecl {
            name: Sym(row.lhs),
            safety,
            ret_ty: NodeId(ret_ty),
            params,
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
        let params = NodeRange { start, len };
        self.checked_list(params)?;
        Some(FunctionTy {
            ret_ty: NodeId(row.lhs),
            params,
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
        let range = match row.kind {
            NodeKind::TranslationUnit | NodeKind::StmtCompound | NodeKind::ExprInitList => {
                NodeRange { start: row.lhs, len: row.rhs }
            }
            NodeKind::RecordDecl | NodeKind::ExprCall => {
                let [start, len] = self.extra_words(ExtraIdx(row.rhs))?;
                NodeRange { start, len }
            }
            NodeKind::TypedefDecl | NodeKind::VarDecl | NodeKind::FnDecl | NodeKind::ParamDecl
            | NodeKind::FieldDecl | NodeKind::EnumDecl | NodeKind::EnumeratorDecl
            | NodeKind::StaticAssert | NodeKind::AsmDecl | NodeKind::PragmaPack
            | NodeKind::NamespaceDecl | NodeKind::TyBuiltin | NodeKind::TyPointer
            | NodeKind::TyReference | NodeKind::TyArray | NodeKind::TyFunction
            | NodeKind::TyNamed | NodeKind::TyRecord | NodeKind::TyEnum | NodeKind::TyTypeof
            | NodeKind::TyAtomic | NodeKind::TyComplex | NodeKind::TyAttributed
            | NodeKind::StmtExpr | NodeKind::StmtIf | NodeKind::StmtSwitch | NodeKind::StmtCase
            | NodeKind::StmtDefault | NodeKind::StmtWhile | NodeKind::StmtDoWhile
            | NodeKind::StmtFor | NodeKind::StmtReturn | NodeKind::StmtBreak
            | NodeKind::StmtContinue | NodeKind::StmtGoto | NodeKind::StmtLabel
            | NodeKind::StmtAsm | NodeKind::StmtEmpty | NodeKind::ExprIntLit
            | NodeKind::ExprFloatLit | NodeKind::ExprCharLit | NodeKind::ExprStrLit
            | NodeKind::ExprBoolLit | NodeKind::ExprNullptr | NodeKind::ExprIdent
            | NodeKind::ExprUnary | NodeKind::ExprBinary | NodeKind::ExprTernary
            | NodeKind::ExprIndex | NodeKind::ExprMember | NodeKind::ExprCast
            | NodeKind::ExprCompoundLit | NodeKind::ExprDesignatedInit
            | NodeKind::ExprSizeofExpr | NodeKind::ExprSizeofType | NodeKind::ExprAlignofType
            | NodeKind::ExprOffsetof | NodeKind::ExprGeneric | NodeKind::ExprStmtExpr
            | NodeKind::ExprVaArg => return None,
        };
        self.checked_list(range)?;
        Some(range)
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

    fn children(&self, row: NodeRow) -> Option<Children<'_>> {
        let mut children = Children { list: &[], before: [NodeId::NONE; 3], after: NodeId::NONE };
        let [first, second, third] = &mut children.before;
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
                *first = lhs;
            }
            NodeKind::TyRecord | NodeKind::TypedefDecl | NodeKind::ParamDecl => {
                *first = rhs;
            }
            NodeKind::ExprBinary
            | NodeKind::ExprIndex
            | NodeKind::ExprCast
            | NodeKind::TyArray
            | NodeKind::StmtWhile
            | NodeKind::StmtDoWhile => {
                *first = lhs;
                *second = rhs;
            }
            NodeKind::ExprTernary | NodeKind::StmtIf => {
                *first = lhs;
                let [then_node, else_node] = self.extra_words(extra)?;
                *second = NodeId(then_node);
                *third = NodeId(else_node);
            }
            NodeKind::StmtFor => {
                *first = lhs;
                let [cond, step, body] = self.extra_words(extra)?;
                *second = NodeId(cond);
                *third = NodeId(step);
                children.after = NodeId(body);
            }
            NodeKind::FnDecl => {
                let [ret_ty, start, len, body] = self.extra_words(extra)?;
                *first = NodeId(ret_ty);
                children.list = self.checked_list(NodeRange { start, len })?;
                children.after = NodeId(body);
            }
            NodeKind::TyFunction | NodeKind::ExprCall | NodeKind::RecordDecl => {
                if row.kind != NodeKind::RecordDecl {
                    *first = lhs;
                }
                let [start, len] = self.extra_words(extra)?;
                children.list = self.checked_list(NodeRange { start, len })?;
            }
            NodeKind::FieldDecl if row.flags == 0 => {
                *first = rhs;
            }
            NodeKind::FieldDecl | NodeKind::VarDecl => {
                let [ty, expression] = self.extra_words(extra)?;
                *first = NodeId(ty);
                *second = NodeId(expression);
            }
            NodeKind::StmtCompound | NodeKind::ExprInitList | NodeKind::TranslationUnit => {
                children.list = self.checked_list(NodeRange { start: row.lhs, len: row.rhs })?;
            }
            NodeKind::EnumDecl | NodeKind::EnumeratorDecl | NodeKind::StaticAssert
            | NodeKind::AsmDecl | NodeKind::PragmaPack | NodeKind::NamespaceDecl
            | NodeKind::TyBuiltin | NodeKind::TyNamed | NodeKind::TyEnum | NodeKind::TyTypeof
            | NodeKind::TyComplex | NodeKind::StmtSwitch | NodeKind::StmtCase
            | NodeKind::StmtDefault | NodeKind::StmtBreak | NodeKind::StmtContinue
            | NodeKind::StmtGoto | NodeKind::StmtLabel | NodeKind::StmtAsm | NodeKind::StmtEmpty
            | NodeKind::ExprIntLit | NodeKind::ExprFloatLit | NodeKind::ExprCharLit
            | NodeKind::ExprStrLit | NodeKind::ExprBoolLit | NodeKind::ExprNullptr
            | NodeKind::ExprIdent | NodeKind::ExprCompoundLit | NodeKind::ExprDesignatedInit
            | NodeKind::ExprAlignofType | NodeKind::ExprOffsetof | NodeKind::ExprGeneric
            | NodeKind::ExprStmtExpr | NodeKind::ExprVaArg => {}
        }
        Some(children)
    }

    /// Visits `root` and all descendants in preorder using an explicit work stack,
    /// enforcing `depth <= MOST_DEPTH` (`AstError::DepthExceeded`).
    pub fn walk_preorder<F: FnMut(NodeRow, usize)>(
        &self,
        root: NodeId,
        mut visit: F,
    ) -> Result<usize, AstError> using alloc: Alloc<'_> {
        if self.get(root).is_none() {
            return Err(AstError::InvalidNode { id: root });
        }
        let mut stack = LinearGuard::new(
            CompactVec::new(),
            move |v: CompactVec<(NodeId, u16)>| v.drop_with(alloc),
        );
        stack.try_push((root, 0u16))?;
        let mut visited: usize = 0;
        let mut remaining = at(MAX_WALK_WORK);

        while let Some((id, depth)) = stack.pop() {
            if usize::from(depth) > MOST_DEPTH {
                return Err(AstError::DepthExceeded { max_depth: MOST_DEPTH });
            }
            let Some(row) = self.get(id) else {
                return Err(AstError::InvalidNode { id });
            };
            let children = self.children(row).ok_or(AstError::InvalidNode { id })?;
            // Charge every list slot, even absent children, before scanning
            // or pushing it. Fixed operands cost constant work per visit.
            remaining = remaining.checked_sub(1 + children.list.len()).ok_or(AstError::TooManyNodes)?;
            visited += 1;
            visit(row, usize::from(depth));

            let next_depth = depth.saturating_add(1);
            // Reverse the push order so preorder visits children left to right.
            for child in core::iter::once(children.after)
                .chain(children.list.iter().rev().copied())
                .chain(children.before.into_iter().rev())
                .filter(|child| child.is_some())
            {
                stack.try_push((child, next_depth))?;
            }
        }
        Ok(visited)
    }

    /// Computes the maximum nesting depth of `root` iteratively (failing past [`MOST_DEPTH`]).
    pub fn max_depth(&self, root: NodeId) -> Result<usize, AstError> using alloc: Alloc<'_> {
        let mut max_d = 0usize;
        self.walk_preorder(root, |_row, depth| {
            if depth > max_d {
                max_d = depth;
            }
        })?;
        Ok(max_d)
    }

    /// Releases every SoA column back to `alloc`.
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.tags.free();
        self.flags.free();
        self.lhs.free();
        self.rhs.free();
        self.spans.free();
        self.extra.free();
        self.node_lists.free();
        self.roots.free();
    }
}

impl<'a> DropWith<Alloc<'a>> for Ast {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        with alloc = cx { self.free() }
    }
}
