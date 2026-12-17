//! The body the driver walks: flat arrays of expressions, patterns and statements, every child by
//! `u32` index, child lists and other variable data in side columns (typeck.md, "The walk").
//! Built by the body's lowering from `FileItems`' body range; borrowed here, never copied.
//!
//! Locals are resolved by the lowering (`Expr::Local`), as rustc's resolver does before typeck;
//! every other path is a `BodyPath` the driver resolves through the world. Desugarings (`for`,
//! `while`, `?`, `async`) arrive as the lowering gives them, in terms of these nodes.

#![deny(blaze::std_use)]

use blaze_own::blaze_int::idx;
use blaze_own::Alloc;
use crate::error::table_alloc;

use crate::error::{CheckError, Malformed};
use crate::ids::{
    Edition, ExprId, FloatTy, ItemKey, LangItem, List, Mutbl, Name, PatId, PathIdx, Range, ScopeId, StmtId,
};
use crate::portable::{PTy, PTys};

pub use blaze_zir::body::form::{BinOp, BindAnn, IntSuffix, LoopCost, UnOp};

/// When a binary expression evaluates its right operand after its left operand.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RhsEvaluation {
    Always,
    WhenTrue,
    WhenFalse,
}

#[inline]
pub const fn rhs_evaluation(op: BinOp) -> RhsEvaluation {
    match op {
        BinOp::And => RhsEvaluation::WhenTrue,
        BinOp::Or => RhsEvaluation::WhenFalse,
        BinOp::Add
        | BinOp::Sub
        | BinOp::Mul
        | BinOp::Div
        | BinOp::Rem
        | BinOp::BitAnd
        | BinOp::BitOr
        | BinOp::BitXor
        | BinOp::Shl
        | BinOp::Shr
        | BinOp::Eq
        | BinOp::Ne
        | BinOp::Lt
        | BinOp::Le
        | BinOp::Gt
        | BinOp::Ge => RhsEvaluation::Always,
    }
}

/// Checks a body with an independent analysis context. The result lives in
/// `alloc` and stays valid after this worker starts its next body.
pub fn check_body<'a, W: crate::World>(
    body: &BodyView<'_>,
    world: &W,
    hints: &crate::Needs<'_>,
    alloc: Alloc<'a>,
) -> Result<crate::Outcome<'a>, CheckError> {
    crate::infer::with_worker(alloc, |cx| crate::check(body, world, cx, hints, alloc))
}

/// Like [`check_body`], with storage the caller can reuse across checks.
/// Keep the allocator alive for the stretch of bodies using this scratch.
/// To rewind a result frame between bodies, use [`crate::InferScratch::check_body_in`].
pub fn check_body_with_scratch<'a, W: crate::World>(
    body: &BodyView<'_>,
    world: &W,
    hints: &crate::Needs<'_>,
    alloc: Alloc<'a>,
    scratch: &mut crate::infer::InferScratch<'a>,
) -> Result<crate::Outcome<'a>, CheckError> {
    scratch.check_body_in(body, world, hints, alloc, alloc)
}

/// A literal.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Lit {
    Bool(bool),
    Char,
    /// A string literal: `&'static str`.
    Str,
    /// A byte string literal of `len` bytes: `&'static [u8; len]`.
    ByteStr(u64),
    /// A C string literal (`c"..."`, `cr#"..."#`): `&'static core::ffi::CStr` (the Reference,
    /// "Literal expressions": "C string literal expressions"), `CStr` found by its lang item.
    CStr,
    /// An integer literal and its suffix, if any.
    Int(Option<IntSuffix>),
    /// A float literal and its suffix, if any.
    Float(Option<FloatTy>),
}

/// An expression. Children by index; lists into `BodyView`'s side columns.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Expr {
    /// Lowering could not make an expression: typed as the error type, no diagnostic.
    Missing,
    Lit(Lit),
    /// A local binding, resolved by the lowering to its binding pattern.
    Local(PatId),
    /// A value path resolved by the driver through the world.
    Path(PathIdx),
    Paren(ExprId),
    /// `{ stmts; tail }`; `stmts` in `BodyView::stmt_lists`.
    Block { stmts: List, tail: Option<ExprId>, scope: ScopeId },
    If { cond: ExprId, then: ExprId, else_: Option<ExprId> },
    /// `let pat = init` in a condition (`if let`, `while let`, a let chain's operand): `bool`,
    /// `pat`'s bindings in scope in the branch the condition guards (rustc's `ExprKind::Let`).
    Let { pat: PatId, init: ExprId },
    /// `arms` in `BodyView::arms`.
    Match { scrutinee: ExprId, arms: List },
    Loop { body: ExprId },
    /// `target` is the loop or labelled block it leaves.
    Break { value: Option<ExprId>, target: ExprId },
    Continue { target: ExprId },
    Return { value: Option<ExprId> },
    /// `become value` (RFC 3407 explicit tail call): type-checks `value` against the enclosing
    /// function's return type and diverges (`!`).
    Become { value: ExprId },
    /// `args` in `BodyView::expr_lists`.
    Call { callee: ExprId, args: List },
    /// `generic_args` in `BodyView::type_lists`, `args` in `expr_lists`.
    MethodCall { receiver: ExprId, name: Name, generic_args: List, args: List, scope: ScopeId },
    Field { base: ExprId, name: Name },
    TupleField { base: ExprId, index: u32 },
    Unary { op: UnOp, operand: ExprId },
    Binary { op: BinOp, lhs: ExprId, rhs: ExprId },
    Assign { lhs: ExprId, rhs: ExprId },
    AssignOp { op: BinOp, lhs: ExprId, rhs: ExprId },
    Ref { mutbl: Mutbl, operand: ExprId },
    /// `ty` in `BodyView::types`.
    Cast { operand: ExprId, ty: PTy },
    Tuple { elems: List },
    Array { elems: List },
    /// `[elem; len]`: `len` in `BodyView::types`, a const term of `usize` (a `ConstValue`, a
    /// `ConstParam`, or an `Infer` hole for `_`). `count` is the length's own expression when
    /// the body holds one (`[0; HELD]`'s `HELD`, `[0; 4]`'s `4`; none for `_`): it is checked
    /// as an expression of type `usize` (the Reference, "Array expressions": "`len` ... a
    /// constant expression ... of type `usize`") and its type recorded like any other's. It is
    /// a constant context: it captures nothing.
    Repeat { elem: ExprId, len: PTy, count: Option<ExprId> },
    /// `fields` in `BodyView::field_inits`; what the fields it does not write are taken from
    /// in `base` ([`StructBase`]).
    Struct { path: PathIdx, fields: List, base: StructBase },
    /// Anonymous structural record literal `{ a: 1, b: 2 }` or `{ a: 9, ..base }`.
    /// `fields` in `BodyView::field_inits` in written order.
    Record { fields: List, base: StructBase },
    Index { base: ExprId, index: ExprId },
    /// `params` in `pat_lists`; `param_tys` in `BodyView::opt_types`, one per param.
    /// `is_async`: `async |..| body`, whose call returns a future of `body` (and `ret`, when
    /// written, is that future's output).
    /// `is_move`: written `move` (every capture by value: the Reference, "Capture modes").
    Closure { params: List, param_tys: List, ret: Option<PTy>, body: ExprId, is_async: bool, is_move: bool },
    /// `format_args!(..)`, not desugared: `core::fmt::Arguments`. `args` in `expr_lists`;
    /// `uses` in `BodyView::fmt_uses`, one per placeholder that reads an argument (an argument
    /// used twice has two).
    FormatArgs { args: List, uses: List },
    /// `operand.await`: `<T as IntoFuture>::Output`; only in an async body.
    Await(ExprId),
    /// `operand.do`: `<T as Request>::Answer`; one-shot lexical algebraic effect suspension.
    Do(ExprId),
    /// `defer { body }`: lexical scope-exit cleanup block, type `()`.
    Defer(ExprId),
    /// `async { body }` / `async move { body }`.
    AsyncBlock { body: ExprId, capture: Capture },
    /// `_`: only the left side of an assignment (`_ = f()`), where it discards the value.
    Underscore,
    /// `builtin # offset_of(ty, a.0.b)` (`core::mem::offset_of!`): a `usize`, each step of the
    /// field path (in `BodyView::segments`, no arguments) a field of the type before it; a
    /// tuple's or a tuple struct's field named by its digits ([`Name::of_index`]); an enum's step names a variant, the next one its field
    /// (`offset_of_enum`). Its value is the layout's, not this crate's.
    OffsetOf { ty: PTy, fields: List },
    /// `&raw const place` / `&raw mut place`: `*const T` / `*mut T`, no reference made.
    RawRef { mutbl: Mutbl, operand: ExprId },
    /// `&out place`: write-only definite-initialization output reference borrow.
    OutRef { operand: ExprId },
    /// `const { stmts; tail }`: an inline constant, a block typed in this body's inference (as
    /// rustc types it with its typeck root) that sees no local of the body.
    ConstBlock { stmts: List, tail: Option<ExprId>, scope: ScopeId },
    /// `asm!` (blaze-zir's `AsmForm`, body/asm.rs): `pieces` in `BodyView::asm_pieces`,
    /// `operands` in `asm_operands`, `clobber_abis` in `asm_clobbers` (ranges of `asm_text`),
    /// `options` the `AsmForm` bits (`ASM_NORETURN` ..), `arch` the target's, which the
    /// lowering read as `cfg` atoms at the `asm!`. `()`, or `!` with `noreturn`.
    Asm { pieces: List, operands: List, options: u16, clobber_abis: List, arch: crate::asm::AsmArch },
}

/// How a closure or an async block captures what it names.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Capture {
    /// By the least the use needs (a reference where one does).
    Ref,
    /// `move`: by value.
    Move,
}

/// What kind of coroutine a body is.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CoroutineKind {
    /// An `async fn`: the body is checked against `output`, the written return type (in
    /// `BodyView::types`); the fn's signature gives callers `impl Future<Output = output>`.
    Async { output: PTy },
}

/// One placeholder's use of a `format_args!` argument.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FmtUse {
    /// The argument's index in `Expr::FormatArgs::args`.
    pub arg: u32,
    pub trait_: FmtTrait,
}

/// What a placeholder asks of its argument: a formatting trait, or `usize` for a width or
/// precision (`{:w$}`, `{:.p$}`, `{:.*}`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FmtTrait {
    Display,
    Debug,
    LowerHex,
    UpperHex,
    Octal,
    Binary,
    LowerExp,
    UpperExp,
    Pointer,
    Count,
}

impl FmtTrait {
    /// The trait's lang item; `None` for `Count`.
    pub const fn lang(self) -> Option<LangItem> {
        Some(match self {
            FmtTrait::Display => LangItem::FmtDisplay,
            FmtTrait::Debug => LangItem::FmtDebug,
            FmtTrait::LowerHex => LangItem::FmtLowerHex,
            FmtTrait::UpperHex => LangItem::FmtUpperHex,
            FmtTrait::Octal => LangItem::FmtOctal,
            FmtTrait::Binary => LangItem::FmtBinary,
            FmtTrait::LowerExp => LangItem::FmtLowerExp,
            FmtTrait::UpperExp => LangItem::FmtUpperExp,
            FmtTrait::Pointer => LangItem::FmtPointer,
            FmtTrait::Count => return None,
        })
    }
}

/// A pattern.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pat {
    Missing,
    Wild,
    Bind { ann: BindAnn, name: Name, sub: Option<PatId>, ty: Option<PTy> },
    /// `rest` is the position of `..`, if any.
    Tuple { elems: List, rest: Option<u32> },
    Ref { mutbl: Mutbl, inner: PatId },
    Lit(Lit),
    /// `-lit`.
    NegLit(Lit),
    /// A unit struct, unit variant or const.
    Path(PathIdx),
    TupleStruct { path: PathIdx, elems: List, rest: Option<u32> },
    /// `fields` in `BodyView::field_pats`.
    Struct { path: PathIdx, fields: List, rest: bool },
    /// Structural record pattern `{ a, b: p, .. }`; `fields` in `BodyView::field_pats`.
    Record { fields: List, rest: bool },
    Or { alts: List },
    /// `elems` holds the `..` (a `Wild`, or `x @ ..`) at `rest`, if any.
    Slice { elems: List, rest: Option<u32> },
    /// `lo..=hi`, `lo..hi`, `lo..`, `..=hi`: each end a `Lit`, `NegLit` or `Path` pattern.
    Range { lo: Option<PatId>, hi: Option<PatId>, inclusive: bool },
    /// `re"..."` / `re#"..."#`: raw regex pattern bytes stored at `asm_text[first..first + len]`.
    Regex { first: u32, len: u32 },
}

/// A statement.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stmt {
    /// `let pat: ty = init else { else_ };`
    Let { pat: PatId, ty: Option<PTy>, init: Option<ExprId>, else_: Option<ExprId> },
    /// `expr;` (`semi`) or a block-like expression statement without one.
    Expr { expr: ExprId, semi: bool },
    /// An item: checked as its own body.
    Item,
}

/// A match arm.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Arm {
    pub pat: PatId,
    pub guard: Option<ExprId>,
    pub body: ExprId,
}

/// Where a struct expression's unwritten fields come from (the Reference, "Struct
/// expressions"; RFC 3681 for `Defaults`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StructBase {
    /// `S { a: 1 }`: every field is written.
    None,
    /// `S { a: 1, ..base }`: each unwritten field is moved or copied out of `base`
    /// (`Checked::fru_fields`).
    Expr(ExprId),
    /// `S { a: 1, .. }` (`default_field_values`): each unwritten field is its default, the
    /// field's anonymous constant at the expression's type arguments
    /// (`Checked::default_fields`).
    Defaults,
}

impl StructBase {
    /// The base expression of a struct update, if this is one.
    pub fn expr(self) -> Option<ExprId> {
        match self {
            StructBase::Expr(b) => Some(b),
            StructBase::None | StructBase::Defaults => None,
        }
    }
}

/// `name: expr` in a struct expression.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FieldInit {
    pub name: Name,
    pub expr: ExprId,
}

/// `name: pat` in a struct pattern.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FieldPat {
    pub name: Name,
    pub pat: PatId,
}

/// One segment of a path: its name and explicit generic arguments (in `type_lists`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Segment {
    pub name: Name,
    pub generic_args: List,
    /// Whether `::<>` was written (an empty list then still means "explicitly none").
    pub has_args: bool,
}

/// A path written in the body: its block scope and its segments (in `BodyView::segments`), or
/// the lang item a desugaring names (`lang`, with no segments: rustc's `QPath::LangItem`),
/// resolved by `World::lang_path` instead of by name. When `inferred_enum` is true, `segments`
/// holds the single variant name of a Blaze inferred enum literal/pattern (`.Variant`), resolved
/// bidirectionally from the expected enum type rather than lexical scope.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BodyPath {
    pub scope: ScopeId,
    pub segments: List,
    pub lang: Option<LangItem>,
    /// A qualified path's anchor (`<T as Tr>::x`, `<T>::x`): `segments` then follow it.
    pub anchor: Option<Anchor>,
    /// Leading-dot inferred enum variant (`.Variant`, `.Variant(..)`, `.Variant { .. }`).
    pub inferred_enum: bool,
}

/// The `<T as Tr>` or `<T>` that starts a qualified path (the Reference, "Qualified paths").
/// `ty` is in `BodyView::types`; `trait_` is the trait's own path, which has no anchor.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Anchor {
    pub ty: PTy,
    pub trait_: Option<PathIdx>,
    /// Where `ty` is written (a site, as `expr_ranges`); empty when not known.
    pub ty_range: Range,
}

/// The sparse integer column uses the low half for expressions and the high
/// half for patterns. Both halves retain node order through body compaction.
pub(crate) const PAT_INT_BASE: u32 = 1 << 31;

pub(crate) fn pat_int_key(p: PatId) -> Result<ExprId, CheckError> {
    PAT_INT_BASE.checked_add(p.0).map(ExprId).ok_or(CheckError::Limit(crate::Limit::Table))
}

/// One body, borrowed from its lowering.
#[derive(Clone, Copy, Debug)]
pub struct BodyView<'b> {
    /// The item whose body this is.
    pub owner: ItemKey,
    /// The owner's mode before entering clauses or nested verification blocks.
    pub fn_mode: blaze_zir::FnMode,
    pub edition: Edition,
    /// The package edition, where it opts into Blaze's clean-core rules.
    pub blaze_edition: Option<edition::BlazeEdition>,
    /// The fn's parameter patterns, in order (empty for a const or static).
    pub params: &'b [PatId],
    /// The body's expression.
    pub root: ExprId,
    pub exprs: &'b [Expr],
    /// Dense execution ids to original ZIR ids. Empty means identity.
    pub source_exprs: &'b [ExprId],
    pub expr_ranges: &'b [Range],
    pub pats: &'b [Pat],
    /// As `source_exprs`, for patterns.
    pub source_pats: &'b [PatId],
    pub pat_ranges: &'b [Range],
    pub stmts: &'b [Stmt],
    pub expr_lists: &'b [ExprId],
    pub pat_lists: &'b [PatId],
    pub stmt_lists: &'b [StmtId],
    pub arms: &'b [Arm],
    pub field_inits: &'b [FieldInit],
    pub field_pats: &'b [FieldPat],
    pub paths: &'b [BodyPath],
    pub segments: &'b [Segment],
    /// Where each segment is written, by index into `segments`. Shorter than `segments`, or an
    /// empty range, means no range is known: the finding falls back to the whole expression.
    pub segment_ranges: &'b [Range],
    /// Written types (let annotations, casts, turbofish, closure params), with `Infer` holes.
    pub types: PTys<'b>,
    /// Lists of written types (turbofish arguments).
    pub type_lists: &'b [PTy],
    /// Where each turbofish argument is written, by index into `type_lists`; short or empty as
    /// `segment_ranges`.
    pub type_list_ranges: &'b [Range],
    /// Where a method call's name is written, ascending by the call's id; a call missing here has
    /// no range known.
    pub method_name_ranges: &'b [(ExprId, Range)],
    /// A closure parameter's written type, if any.
    pub opt_types: &'b [Option<PTy>],
    /// `Expr::FormatArgs`' uses.
    pub fmt_uses: &'b [FmtUse],
    /// `Some` for an `async fn`'s body.
    pub coroutine: Option<CoroutineKind>,
    /// The `let` statements written `super let` (the library's `pin!`), in ascending order: each
    /// binding is owned by the scope a temporary of its block's value would be (async plan P11).
    pub super_lets: &'b [StmtId],
    /// Verification-only bindings in ascending statement order.
    pub ghost_lets: &'b [StmtId],
    /// Blocks checked in spec mode, in ascending expression order.
    pub ghost_blocks: &'b [ExprId],
    /// Blocks checked in proof mode, in ascending expression order.
    pub proof_blocks: &'b [ExprId],
    /// `Expr::Asm`'s template pieces.
    pub asm_pieces: &'b [crate::asm::AsmPiece],
    /// `Expr::Asm`'s operands.
    pub asm_operands: &'b [crate::asm::AsmOperand],
    /// `Expr::Asm`'s `clobber_abi` names, each a range `(first, len)` of `asm_text`.
    pub asm_clobbers: &'b [(u32, u32)],
    /// Every text an `asm!` names: templates (cooked), class and register names, ABI names.
    pub asm_text: &'b str,
    /// Integer magnitudes and character pattern code points in key order. Expression IDs
    /// precede pattern keys. Missing rows give no evidence for range coverage.
    pub call_arg_ints: &'b [(ExprId, u128)],
    /// The const term of each call argument that is an anonymous constant at a
    /// `#[rustc_legacy_const_generics]` position (`f(a, 32 - 12)`'s `32 - 12`), keyed by the
    /// argument as written, ascending by its id: valued by the lowering's caller at the
    /// parameter's type (`crate::zir` `Types::legacy_term`); a hole (`PNode::Infer`) where it
    /// left a gap, which `const_gaps` lists (rules/legacy_const.rs).
    pub legacy_args: &'b [(ExprId, PTy)],
    /// Every block written `unsafe { .. }` (or made so by a desugaring the lowering owns, as
    /// `.await`'s), ascending by id: the unsafety check's contexts (rules/unsafety.rs). A block
    /// written by a macro's expansion is here as any other: an operation inside the expanded
    /// block is inside it, whoever wrote either (the Reference, "Unsafe blocks").
    pub unsafe_blocks: &'b [ExprId],
    /// Desugared or macro-expanded matches, sorted ascending by [`ExprId`].
    pub synthetic_matches: &'b [ExprId],
    /// The edition of each expression's first word (rustc's `expr.span.edition()`), as runs over
    /// ascending ids: a row `(first, ed)` gives `ed` to `first` and every later id up to the
    /// next row; an id before the first row has the body's `edition`. A word a macro wrote has
    /// its defining crate's edition (blaze-expand's mark), any other the body's. Canonical:
    /// ids strictly ascending, each row's edition other than the one before it (the first
    /// row's other than `edition`), so equal text gives equal bytes. Runs, not one row per
    /// expression: inside a 2018 crate's expansion nearly every expression is 2018, and a row
    /// is paid only where the edition changes in id order; no contiguity of an expansion's
    /// ids is assumed, only that fewer changes cost fewer rows. Read by [`Self::expr_edition`]:
    /// a block's tail temporaries (rustc region.rs `resolve_block`: `blk.span.edition()`), an
    /// `if let`'s scrutinee scope and a closure's capture precision follow it.
    pub expr_editions: &'b [(ExprId, Edition)],
    /// The edition of each pattern's first word, as [`Self::expr_editions`] over pattern ids:
    /// the edition 2024 binding-mode errors are by it (rules/pat.rs).
    pub pat_editions: &'b [(PatId, Edition)],
    /// Canonical lexicographically-sorted [`crate::ids::RecordSchema`] for each anonymous
    /// `Expr::Record` literal, ascending by [`ExprId`].
    pub record_expr_schemas: &'b [(ExprId, crate::ids::RecordSchema)],
    /// Explicit written non-elided lifetimes in closure parameter type annotations
    /// (`|lock: &'static str|`, `|t: Typed<'c>|`, `|buf: &mut Vec<(A, B), Alloc<'a>>|`), sorted
    /// ascending by `(closure, param, path, own)`.
    pub closure_param_regions: &'b [ClosureParamRegion],
    /// Loop cost marks (`#[blaze::cost(bounded | amortized | reset)]`) on `Expr::Loop` nodes,
    /// sorted ascending by [`ExprId`] (rules/cost.rs). Unlisted loops are [`LoopCost::Normal`].
    pub loop_marks: &'b [(ExprId, LoopCost)],
    /// `for pat in col_root.indices()` loop descriptors lowered from `LoopSource::ForIndices`,
    /// sorted ascending by `loop_expr` (rules/control.rs & rules/soa_bounds.rs).
    pub for_indices_loops: &'b [ForIndicesLoop],
    /// For method calls named `<field>_mut`, maps `ExprId -> Name::of("<field>")` (sorted
    /// ascending by `ExprId`) so `Soa` virtual mutable column accessors resolve.
    pub mut_method_bases: &'b [(ExprId, Name)],
    /// `requires(...)` precondition predicates checked in parameter scope.
    pub requires: &'b [ExprId],
    /// Termination measures in declaration order.
    pub decreases: &'b [ExprId],
    /// Recommended preconditions in declaration order.
    pub recommends: &'b [ExprId],
    /// `ensures(...)` postcondition boolean expressions checked in parameter + return scope.
    pub ensures: &'b [ExprId],
    /// Return-value binding pattern for `ensures` (`-> (r: T)` or synthetic `result`), if any.
    pub ensures_ret: Option<PatId>,
    /// `let` statements written `region [mut] r = expr;`, sorted ascending by [`StmtId`].
    pub region_stmts: &'b [StmtId],
    /// Synthetic `let` statements introduced by `with name = expr { ... }`, sorted ascending by [`StmtId`].
    pub with_stmts: &'b [StmtId],
    /// `Expr::Block` nodes introduced by `with name = expr { ... }`, sorted ascending by [`ExprId`].
    pub with_blocks: &'b [ExprId],
    /// Explicit `T in r` region tags attached to `let` / pattern type annotations, sorted by `(PatId, Name)`.
    pub pat_regions: &'b [(PatId, Name)],
    /// Explicit `T in r` region tags attached to expression type annotations, sorted by `(ExprId, Name)`.
    pub expr_regions: &'b [(ExprId, Name)],
}

/// A `for pat in col_root.indices() { .. }` loop descriptor preserved by `blaze-zir` so
/// `blaze-typeck` binds `pat: Idx<col_root>` directly in lexical scope without rank-2 closures.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ForIndicesLoop {
    pub loop_expr: ExprId,
    pub pat: PatId,
    pub col_root: PatId,
}

/// What kind of explicit non-elided lifetime a closure parameter type wrote at a region slot.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum WrittenRegion {
    /// Explicitly `'static`.
    Static,
    /// An explicitly named lifetime from the enclosing item (not `'static`, not `'_`).
    Named,
    /// A shared elided lifetime group within one closure parameter type (for example a defaulted
    /// type argument referencing an elided parameter lifetime: `|r: &Records<'_, '_>|` where
    /// `S = &'n Names<'n>` repeats `'n`'s elided id across multiple slots).
    Elided(u32),
    /// A type inference placeholder (`_`) written inside a closure parameter annotation
    /// (e.g. `|v: Value<_>|`): any lifetime introduced by inferring `_` is an existential owner
    /// region (`SigSlot::Owner`), never a higher-ranked late-bound region.
    Inferred,
    /// A shared late-bound lifetime group within a closure parameter's inner binder (for example
    /// `|pick: fn(&Pair) -> &Item|` or `|f: for<'a> fn(&'a T) -> &'a U|`, where input and output
    /// share `SlotKind::Late { binder: 0, var }`).
    Late(u32),
}

/// One explicit non-elided lifetime written in a closure parameter type annotation, located by
/// structural child-index path from the parameter's root type (4 bits per step, depth in low 4
/// bits) and the node's own lifetime index (`0` for `&`, `0..n` for an ADT's lifetime args).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct ClosureParamRegion {
    pub closure: ExprId,
    pub param: u32,
    pub path: u64,
    pub own: u32,
    pub kind: WrittenRegion,
}

impl ClosureParamRegion {
    /// The root structural path (depth 0).
    pub const ROOT: u64 = 0;

    /// Sentinel `param` slot for whole callable written-type region records on a `let` initializer
    /// (`let m: Box<dyn Fn(&mut Doc)> = init;`) or single-type-arg method turbofish
    /// (`arg.cast::<&mut dyn FnMut(&Frame) -> bool>()`). Distinct from closure parameter indices
    /// (`0..`) and `let`-expected closure records (`u32::MAX`).
    pub const WRITTEN_CALLABLE: u32 = u32::MAX - 1;

    /// Appends child index `child` (0..16) to structural path `path` (depth 0..15).
    pub fn push_step(path: u64, child: u32) -> Option<u64> {
        let depth = path & 0xf;
        if depth >= 15 || child >= 16 {
            return None;
        }
        let shift = 4 + (depth << 2);
        Some(((path & !0xf) | (u64::from(child) << shift)) | (depth + 1))
    }
}

/// The edition at `id` in the runs `runs` (rows `(first, edition)`, ascending), `body`
/// before the first row.
fn edition_in<I: Ord + Copy>(runs: &[(I, Edition)], id: I, body: Edition) -> Edition {
    let n = runs.partition_point(|&(first, _)| first <= id);
    match n.checked_sub(1).and_then(|i| runs.get(i)) {
        Some(&(_, ed)) => ed,
        None => body,
    }
}

pub(crate) fn slice<'b, T>(column: &'static str, all: &'b [T], l: List) -> Result<&'b [T], CheckError> {
    l.start.checked_add(l.len)
        .and_then(|end| all.get(idx(l.start)..idx(end)))
        .ok_or(CheckError::Malformed(Malformed::List { column, start: l.start, len: l.len }))
}

impl<'b> BodyView<'b> {
    /// Package gates follow the enclosing body independently of macro marks.
    pub fn package_edition(&self) -> edition::PackageEdition {
        let syntax = match self.edition {
            Edition::E2015 => edition::Edition::Edition2015,
            Edition::E2018 => edition::Edition::Edition2018,
            Edition::E2021 => edition::Edition::Edition2021,
            Edition::E2024 => edition::Edition::Edition2024,
        };
        edition::PackageEdition { syntax, blaze: self.blaze_edition }
    }

    /// Legacy hand-built bodies supply only the unsafe block IDs.
    pub fn block_hazards(&self, e: ExprId) -> Option<blaze_zir::UnsafeHazards> {
        if !self.is_unsafe_block(e) {
            return None;
        }
        match self.types.block_hazards.binary_search_by_key(&e, |row| row.0) {
            Ok(i) => self.types.block_hazards.get(i).map(|row| row.1),
            Err(_) => Some(blaze_zir::UnsafeHazards::Unscoped),
        }
    }

    /// The unsafe declaration on the enclosing function, if present.
    pub fn fn_hazards(&self) -> Option<blaze_zir::UnsafeHazards> {
        self.types.fn_hazards
    }

    /// Written operands and condition-chain provenance of a validated `is` test.
    pub fn is_pattern_expr(&self, e: ExprId) -> Option<blaze_zir::body::view::IsPatternExpr> {
        let rows = self.types.is_patterns;
        let Ok(i) = rows.binary_search_by_key(&e, |row| row.0) else { return None };
        rows.get(i).map(|row| row.1)
    }

    /// Whether the body contains logical syntax, independently of its owner's mode.
    pub(crate) fn needs_erasure(&self) -> bool {
        !self.ghost_lets.is_empty() || !self.ghost_blocks.is_empty() || !self.proof_blocks.is_empty()
            || !self.requires.is_empty() || !self.ensures.is_empty() || self.ensures_ret.is_some()
            || !self.decreases.is_empty() || !self.recommends.is_empty()
    }

    pub(crate) fn verification_block(&self, e: ExprId) -> bool {
        self.ghost_blocks.binary_search(&e).is_ok() || self.proof_blocks.binary_search(&e).is_ok()
    }

    pub(crate) fn ghost_let(&self, s: StmtId) -> bool {
        self.ghost_lets.binary_search(&s).is_ok()
    }

    /// Resolve a projected expression before reading original ZIR columns.
    pub fn source_expr(&self, id: ExprId) -> ExprId {
        self.source_exprs.get(id.ix()).copied().unwrap_or(id)
    }

    /// Resolve a projected pattern before reading original ZIR columns.
    pub fn source_pat(&self, id: PatId) -> PatId {
        self.source_pats.get(id.ix()).copied().unwrap_or(id)
    }

    /// The written non-elided lifetime at `(closure, param, path, own)`, if any.
    pub fn closure_param_region(&self, closure: ExprId, param: u32, path: u64, own: u32) -> Option<WrittenRegion> {
        let key = (closure.0, param, path, own);
        let at = self
            .closure_param_regions
            .binary_search_by_key(&key, |r| (r.closure.0, r.param, r.path, r.own))
            .ok()?;
        self.closure_param_regions.get(at).map(|r| r.kind)
    }

    pub(crate) fn expr(&self, e: ExprId) -> Result<Expr, CheckError> {
        self.exprs.get(e.ix()).copied().ok_or(CheckError::Malformed(Malformed::Expr(e)))
    }

    pub(crate) fn pat(&self, p: PatId) -> Result<Pat, CheckError> {
        self.pats.get(p.ix()).copied().ok_or(CheckError::Malformed(Malformed::Pat(p)))
    }

    pub(crate) fn stmt(&self, s: StmtId) -> Result<Stmt, CheckError> {
        self.stmts.get(s.ix()).copied().ok_or(CheckError::Malformed(Malformed::Stmt(s)))
    }

    pub(crate) fn expr_list(&self, l: List) -> Result<&'b [ExprId], CheckError> {
        slice("expr_lists", self.expr_lists, l)
    }

    pub(crate) fn fmt_use_list(&self, l: List) -> Result<&'b [FmtUse], CheckError> {
        slice("fmt_uses", self.fmt_uses, l)
    }

    pub(crate) fn asm_operand_list(&self, l: List) -> Result<&'b [crate::asm::AsmOperand], CheckError> {
        slice("asm_operands", self.asm_operands, l)
    }

    /// The `len` bytes of `asm_text` at `first`.
    pub(crate) fn asm_text_at(&self, first: u32, len: u32) -> Result<&'b str, CheckError> {
        let end = first.checked_add(len);
        end.and_then(|end| self.asm_text.get(idx(first)..idx(end))).ok_or(CheckError::Malformed(Malformed::List {
            column: "asm_text",
            start: first,
            len,
        }))
    }

    /// The `len` bytes of a `Pat::Regex` pattern at `first` in the body's text buffer.
    pub fn regex_text_at(&self, first: u32, len: u32) -> Result<&'b str, CheckError> {
        self.asm_text_at(first, len)
    }

    pub(crate) fn pat_list(&self, l: List) -> Result<&'b [PatId], CheckError> {
        slice("pat_lists", self.pat_lists, l)
    }

    pub(crate) fn stmt_list(&self, l: List) -> Result<&'b [StmtId], CheckError> {
        slice("stmt_lists", self.stmt_lists, l)
    }

    pub(crate) fn arm_list(&self, l: List) -> Result<&'b [Arm], CheckError> {
        slice("arms", self.arms, l)
    }

    pub(crate) fn field_init_list(&self, l: List) -> Result<&'b [FieldInit], CheckError> {
        slice("field_inits", self.field_inits, l)
    }

    pub(crate) fn field_pat_list(&self, l: List) -> Result<&'b [FieldPat], CheckError> {
        slice("field_pats", self.field_pats, l)
    }

    pub(crate) fn type_list(&self, l: List) -> Result<&'b [PTy], CheckError> {
        slice("type_lists", self.type_lists, l)
    }

    pub(crate) fn opt_type_list(&self, l: List) -> Result<&'b [Option<PTy>], CheckError> {
        slice("opt_types", self.opt_types, l)
    }

    pub(crate) fn path(&self, p: PathIdx) -> Result<BodyPath, CheckError> {
        self.paths.get(p.ix()).copied().ok_or(CheckError::Malformed(Malformed::List {
            column: "paths",
            start: p.0,
            len: 1,
        }))
    }

    pub(crate) fn segment_list(&self, l: List) -> Result<&'b [Segment], CheckError> {
        slice("segments", self.segments, l)
    }

    pub(crate) fn expr_range(&self, e: ExprId) -> Range {
        self.expr_ranges.get(e.ix()).copied().unwrap_or_default()
    }

    pub(crate) fn pat_range(&self, p: PatId) -> Range {
        self.pat_ranges.get(p.ix()).copied().unwrap_or_default()
    }

    /// Where `type_lists[i]` is written, when known (not empty).
    pub(crate) fn type_arg_range(&self, i: u32) -> Option<Range> {
        self.type_list_ranges.get(idx(i)).copied().filter(|r| r.end > r.start)
    }

    /// Where `segments[i]` is written, when known (not empty).
    pub(crate) fn segment_range(&self, i: u32) -> Option<Range> {
        self.segment_ranges.get(idx(i)).copied().filter(|r| r.end > r.start)
    }

    /// Where the method call `e`'s name is written, when known (not empty).
    pub(crate) fn method_name_range(&self, e: ExprId) -> Option<Range> {
        let i = self.method_name_ranges.binary_search_by_key(&e, |&(x, _)| x).ok()?;
        self.method_name_ranges.get(i).map(|&(_, r)| r).filter(|r| r.end > r.start)
    }

    pub(crate) fn pat_int(&self, p: PatId) -> Result<Option<u128>, CheckError> {
        Ok(self.call_arg_int(pat_int_key(p)?))
    }

    /// The integer magnitude or character code point at an expression or pattern key.
    pub(crate) fn call_arg_int(&self, e: ExprId) -> Option<u128> {
        let i = self.call_arg_ints.binary_search_by_key(&e, |&(x, _)| x).ok()?;
        self.call_arg_ints.get(i).map(|&(_, v)| v)
    }

    /// The const term of the legacy const generic argument `e`, when the lowering gave it
    /// (`legacy_args`).
    pub(crate) fn legacy_arg(&self, e: ExprId) -> Option<PTy> {
        let i = self.legacy_args.binary_search_by_key(&e, |&(x, _)| x).ok()?;
        self.legacy_args.get(i).map(|&(_, t)| t)
    }

    /// Whether the block `e` is written `unsafe` ([`BodyView::unsafe_blocks`]).
    pub(crate) fn is_unsafe_block(&self, e: ExprId) -> bool {
        self.unsafe_blocks.binary_search(&e).is_ok()
    }

    /// The cost mark of loop `e` ([`BodyView::loop_marks`]), or [`LoopCost::Normal`] when unmarked.
    pub(crate) fn loop_cost(&self, e: ExprId) -> LoopCost {
        match self.loop_marks.binary_search_by_key(&e, |&(x, _)| x) {
            Ok(i) => self.loop_marks.get(i).map_or(LoopCost::Normal, |row| row.1),
            Err(_) => LoopCost::Normal,
        }
    }

    /// Returns the [`ForIndicesLoop`] descriptor if loop `e` was lowered from `for pat in col_root.indices()`.
    pub(crate) fn for_indices_of(&self, e: ExprId) -> Option<ForIndicesLoop> {
        let i = self.for_indices_loops.binary_search_by_key(&e, |r| r.loop_expr).ok()?;
        self.for_indices_loops.get(i).copied()
    }

    /// Returns `Name::of("<field>")` if method call `e` was written as `<field>_mut`.
    pub(crate) fn mut_method_base(&self, e: ExprId) -> Option<Name> {
        let i = self.mut_method_bases.binary_search_by_key(&e, |&(x, _)| x).ok()?;
        self.mut_method_bases.get(i).map(|&(_, base)| base)
    }

    /// Whether statement `s` was written `region [mut] r = expr;`.
    #[inline]
    pub fn is_region_stmt(&self, s: StmtId) -> bool {
        self.region_stmts.binary_search(&s).is_ok()
    }

    /// Whether statement `s` is a synthetic `let` introduced by `with name = expr { ... }`.
    #[inline]
    pub fn is_with_stmt(&self, s: StmtId) -> bool {
        self.with_stmts.binary_search(&s).is_ok()
    }

    /// Whether expression `e` is a scoped `with name = expr { ... }` block.
    #[inline]
    pub fn is_with_block(&self, e: ExprId) -> bool {
        self.with_blocks.binary_search(&e).is_ok()
    }

    /// Explicit `T in r` region tags recorded for pattern `p`.
    #[inline]
    pub fn pat_regions_of(&self, p: PatId) -> &'b [(PatId, Name)] {
        let lo = self.pat_regions.partition_point(|&(x, _)| x < p);
        let hi = self.pat_regions.partition_point(|&(x, _)| x <= p);
        self.pat_regions.get(lo..hi).unwrap_or_default()
    }

    /// Explicit `T in r` region tags recorded for expression `e`.
    #[inline]
    pub fn expr_regions_of(&self, e: ExprId) -> &'b [(ExprId, Name)] {
        let lo = self.expr_regions.partition_point(|&(x, _)| x < e);
        let hi = self.expr_regions.partition_point(|&(x, _)| x <= e);
        self.expr_regions.get(lo..hi).unwrap_or_default()
    }

    /// The edition the expression `e`'s first word was written in ([`BodyView::expr_editions`]):
    /// for a block its `{` (or the `unsafe`, `async`, `const` or label before it).
    pub fn expr_edition(&self, e: ExprId) -> Edition {
        edition_in(self.expr_editions, e, self.edition)
    }

    /// The edition the pattern `p`'s first word was written in ([`BodyView::pat_editions`]).
    pub fn pat_edition(&self, p: PatId) -> Edition {
        edition_in(self.pat_editions, p, self.edition)
    }

    /// The canonical [`crate::ids::RecordSchema`] recorded for anonymous record literal `e`.
    pub(crate) fn record_expr_schema(&self, e: ExprId) -> Option<crate::ids::RecordSchema> {
        let i = self.record_expr_schemas.binary_search_by_key(&e, |&(x, _)| x).ok()?;
        self.record_expr_schemas.get(i).map(|&(_, s)| s)
    }

    /// The expressions directly under `e`, pushed onto `out` in source order: a block's
    /// statements' initialisers and `else`s and its tail, a match's guards and arm bodies, a
    /// struct literal's field values and base, an `asm!`'s operand expressions. Patterns,
    /// types and items are not expressions and are not pushed.
    pub(crate) fn children(&self, e: Expr, out: &mut blaze_own::cap::Vec<ExprId>, alloc: Alloc<'_>) -> Result<(), CheckError> {
        with alloc = alloc {
            match e {
                Expr::Missing
                | Expr::Lit(_)
                | Expr::Local(_)
                | Expr::Path(_)
                | Expr::Continue { .. }
                | Expr::Underscore
                | Expr::OffsetOf { .. } => {}
                Expr::Paren(x)
                | Expr::Await(x)
                | Expr::Do(x)
                | Expr::Defer(x)
                | Expr::Loop { body: x }
                | Expr::Field { base: x, .. }
                | Expr::TupleField { base: x, .. }
                | Expr::Unary { operand: x, .. }
                | Expr::Ref { operand: x, .. }
                | Expr::RawRef { operand: x, .. }
                | Expr::OutRef { operand: x }
                | Expr::Cast { operand: x, .. }
                | Expr::AsyncBlock { body: x, .. }
                | Expr::Closure { body: x, .. }
                | Expr::Let { init: x, .. } => out.try_push(x).map_err(|r| table_alloc(r.why))?,
                Expr::Block { stmts, tail, .. } | Expr::ConstBlock { stmts, tail, .. } => {
                    for &s in self.stmt_list(stmts)? {
                        match self.stmt(s)? {
                            Stmt::Let { init, else_, .. } => out.try_extend_from_iter(init.into_iter().chain(else_)).map_err(table_alloc)?,
                            Stmt::Expr { expr, .. } => out.try_push(expr).map_err(|r| table_alloc(r.why))?,
                            Stmt::Item => {}
                        }
                    }
                    out.try_extend_from_iter(tail).map_err(table_alloc)?;
                }
                Expr::If { cond, then, else_ } => out.try_extend_from_iter([cond, then].into_iter().chain(else_)).map_err(table_alloc)?,
                Expr::Match { scrutinee, arms } => {
                    out.try_push(scrutinee).map_err(|r| table_alloc(r.why))?;
                    for arm in self.arm_list(arms)? {
                        out.try_extend_from_iter(arm.guard.into_iter().chain([arm.body])).map_err(table_alloc)?;
                    }
                }
                Expr::Break { value, .. } | Expr::Return { value } => out.try_extend_from_iter(value).map_err(table_alloc)?,
                Expr::Become { value } => out.try_push(value).map_err(|r| table_alloc(r.why))?,
                Expr::Call { callee, args } => {
                    out.try_push(callee).map_err(|r| table_alloc(r.why))?;
                    out.try_extend_from_slice(self.expr_list(args)?).map_err(table_alloc)?;
                }
                Expr::MethodCall { receiver, args, .. } => {
                    out.try_push(receiver).map_err(|r| table_alloc(r.why))?;
                    out.try_extend_from_slice(self.expr_list(args)?).map_err(table_alloc)?;
                }
                Expr::Binary { lhs, rhs, .. } | Expr::Assign { lhs, rhs } | Expr::AssignOp { lhs, rhs, .. } => {
                    out.try_extend_from_iter([lhs, rhs]).map_err(table_alloc)?;
                }
                Expr::Index { base, index } => out.try_extend_from_iter([base, index]).map_err(table_alloc)?,
                Expr::Tuple { elems } | Expr::Array { elems } | Expr::FormatArgs { args: elems, .. } => {
                    out.try_extend_from_slice(self.expr_list(elems)?).map_err(table_alloc)?;
                }
                Expr::Asm { operands, .. } => {
                    for o in self.asm_operand_list(operands)? {
                        out.try_push(o.expr).map_err(|r| table_alloc(r.why))?;
                        out.try_extend_from_iter(o.out_expr).map_err(table_alloc)?;
                    }
                }
                Expr::Repeat { elem, count, .. } => out.try_extend_from_iter([elem].into_iter().chain(count)).map_err(table_alloc)?,
                Expr::Struct { fields, base, .. } | Expr::Record { fields, base } => {
                    for f in self.field_init_list(fields)? {
                        out.try_push(f.expr).map_err(|r| table_alloc(r.why))?;
                    }
                    out.try_extend_from_iter(base.expr()).map_err(table_alloc)?;
                }
            }
        }
        Ok(())
    }

    /// The number of nodes, which sizes the frame column.
    pub(crate) fn nodes(&self) -> usize {
        self.exprs.len() + self.pats.len() + self.stmts.len()
    }
}
