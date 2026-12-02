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

#![blaze::sans_io]

use core::alloc::Allocator;
use core::fmt;

use blaze_c::NONE;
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
    TranslationUnit = 0,
    TypedefDecl = 1,
    VarDecl = 2,
    FnDecl = 3,
    ParamDecl = 4,
    RecordDecl = 5,
    FieldDecl = 6,
    EnumDecl = 7,
    EnumeratorDecl = 8,
    StaticAssert = 9,
    AsmDecl = 10,
    PragmaPack = 11,
    NamespaceDecl = 12,

    // Type specifiers / declarators
    TyBuiltin = 20,
    TyPointer = 21,
    TyReference = 22,
    TyArray = 23,
    TyFunction = 24,
    TyNamed = 25,
    TyRecord = 26,
    TyEnum = 27,
    TyTypeof = 28,
    TyAtomic = 29,
    TyComplex = 30,
    TyAttributed = 31,

    // Statements
    StmtCompound = 40,
    StmtExpr = 41,
    StmtIf = 42,
    StmtSwitch = 43,
    StmtCase = 44,
    StmtDefault = 45,
    StmtWhile = 46,
    StmtDoWhile = 47,
    StmtFor = 48,
    StmtReturn = 49,
    StmtBreak = 50,
    StmtContinue = 51,
    StmtGoto = 52,
    StmtLabel = 53,
    StmtAsm = 54,
    StmtEmpty = 55,

    // Expressions
    ExprIntLit = 60,
    ExprFloatLit = 61,
    ExprCharLit = 62,
    ExprStrLit = 63,
    ExprBoolLit = 64,
    ExprNullptr = 65,
    ExprIdent = 66,
    ExprUnary = 67,
    ExprBinary = 68,
    ExprTernary = 69,
    ExprCall = 70,
    ExprIndex = 71,
    ExprMember = 72,
    ExprCast = 73,
    ExprCompoundLit = 74,
    ExprInitList = 75,
    ExprDesignatedInit = 76,
    ExprSizeofExpr = 77,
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

    // -----------------------------------------------------------------------------------------
    // Iterative, Depth-Bounded Traversal (Zero Call-Stack Recursion)
    // -----------------------------------------------------------------------------------------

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
            // Push children in reverse order so preorder visits left-to-right!
            match row.kind {
                NodeKind::ExprUnary | NodeKind::TyPointer | NodeKind::TyReference | NodeKind::TyAtomic => {
                    let child = NodeId(row.lhs);
                    if child.is_some() {
                        stack.try_push(alloc, (child, next_depth))?;
                    }
                }
                NodeKind::ExprBinary
                | NodeKind::ExprIndex
                | NodeKind::ExprCast
                | NodeKind::TyArray => {
                    let right = NodeId(row.rhs);
                    let left = NodeId(row.lhs);
                    if right.is_some() {
                        stack.try_push(alloc, (right, next_depth))?;
                    }
                    if left.is_some() {
                        stack.try_push(alloc, (left, next_depth))?;
                    }
                }
                NodeKind::ExprTernary => {
                    let base = row.rhs as usize;
                    if let Some(&else_raw) = self.extra.get(base + 1)
                        && else_raw != NONE
                    {
                        stack.try_push(alloc, (NodeId(else_raw), next_depth))?;
                    }
                    if let Some(&then_raw) = self.extra.get(base)
                        && then_raw != NONE
                    {
                        stack.try_push(alloc, (NodeId(then_raw), next_depth))?;
                    }
                    let cond = NodeId(row.lhs);
                    if cond.is_some() {
                        stack.try_push(alloc, (cond, next_depth))?;
                    }
                }
                NodeKind::RecordDecl => {
                    let base = row.rhs as usize;
                    if let (Some(&start), Some(&len)) = (self.extra.get(base), self.extra.get(base + 1)) {
                        let range = NodeRange { start, len };
                        for &child in self.list(range).iter().rev() {
                            if child.is_some() {
                                stack.try_push(alloc, (child, next_depth))?;
                            }
                        }
                    }
                }
                NodeKind::FieldDecl => {
                    if row.flags == 0 {
                        let ty = NodeId(row.rhs);
                        if ty.is_some() {
                            stack.try_push(alloc, (ty, next_depth))?;
                        }
                    } else {
                        let base = row.rhs as usize;
                        if let Some(&bf) = self.extra.get(base + 1)
                            && bf != NONE
                        {
                            stack.try_push(alloc, (NodeId(bf), next_depth))?;
                        }
                        if let Some(&ty) = self.extra.get(base)
                            && ty != NONE
                        {
                            stack.try_push(alloc, (NodeId(ty), next_depth))?;
                        }
                    }
                }
                NodeKind::StmtCompound | NodeKind::ExprInitList | NodeKind::TranslationUnit => {
                    let range = NodeRange { start: row.lhs, len: row.rhs };
                    for &child in self.list(range).iter().rev() {
                        if child.is_some() {
                            stack.try_push(alloc, (child, next_depth))?;
                        }
                    }
                }
                _ => {}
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
