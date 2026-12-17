//! The machine: the parser's events in, columns out, with no tree between.
//!
//! Two stacks: the frames of the nodes open (their kind, where they start, where their
//! children's values begin, the marks of what they opened), and the values the closed
//! children left (a token, an expression's id, an unplaced row). A node's handler runs when
//! it closes: it reads its children's values, writes its own row into its column and leaves
//! one value (or none) for its parent. Expressions, patterns, types and paths are written at
//! once; list elements (arms, fields, segments, arguments) ride on the stack as rows and are
//! written together when their list closes, so a list is a contiguous run of its column.
//!
//! Scopes are resolved on the way: a pattern's bindings wait in `pending` until their
//! binder says they are in scope (a `let` at its end, an arm after its pattern, a `for`
//! at its body, a closure or fn after its parameters, a `let` expression at its end), then
//! sit in `locals` with a map from name to the innermost one, until their scope closes.
//! A barrier hides the body's locals from an anonymous constant. Loops, labelled blocks,
//! `try` blocks and closures push entries; a `break` or `continue` names its entry, and its
//! target is patched when the entry's node closes, its id known only then.
//!
//! What a node of the source is skipped wholesale (a token tree, a const argument, a local
//! item, a fn's body in a signature) is a depth count: its events are counted, not read.
//! A false `cfg` on a node skips the rest of the node the same way, and the node leaves
//! nothing.

use blaze_hash::cap::Map;
use blaze_own::{Alloc, DropWith, cap};
use crate::scratch::{Guarded, guard};
use blaze_surface::{Edition, Range};
use parser::SyntaxKind::{
    self, ABI, AMP, AMP2, AMPEQ, ARG_LIST, ARRAY_EXPR, ARRAY_TYPE, ASM_CLOBBER_ABI, ASM_EXPR,
    ASM_OPERAND_NAMED, ASM_OPTIONS, ASSOC_ITEM_LIST, ASSOC_TYPE_ARG, ASYNC_KW, ATTR, AUTO_KW,
    AWAIT_EXPR, BANG, BECOME_EXPR, BIN_EXPR, BLOCK_EXPR, BOX_PAT, BREAK_EXPR, CALL_EXPR, CARET,
    CARETEQ, CAST_EXPR, CFG_ATOM, CFG_ATTR_META, CFG_COMPOSITE, CFG_META, CFG_PRED_PAT,
    CLOSURE_EXPR, COLON, COLON2, COMMA, COMPTIME_KW, CONST, CONST_ARG, CONST_BLOCK_PAT, CONST_KW,
    CONST_PARAM, CONTINUE_EXPR, CRATE_KW, DECREASES_KW, DEFAULT_KW, DEFER_EXPR, DEREF_PAT,
    DOC_COMMENT, DOT, DOT2, DOT2EQ, DOT3, DO_EXPR, DYN_TRAIT_TYPE, EFFECT_ROW, ENSURES_KW, EQ, EQ2,
    ERRDEFER_EXPR, ERROR, EXPR_STMT, EXTERN_ITEM_LIST, FALSE_KW, FAT_ARROW, FIELD_EXPR,
    FLOAT_NUMBER, FN, FN_KW, FN_PTR_TYPE, FORMAT_ARGS_ARG, FORMAT_ARGS_EXPR, FOR_BINDER, FOR_EXPR, FOR_KW,
    FOR_TYPE, F_STRING, GENERIC_ARG_LIST, GENERIC_PARAM_LIST, GEN_KW, GHOST_KW, GTEQ, GUARD_PAT,
    IDENT, IDENT_PAT, IF_EXPR, IF_KW, IMPL_DELEGATE, IMPL_TRAIT_TYPE, INCLUDE_BYTES_EXPR,
    INDEX_EXPR, INFER_TYPE, INLINE_KW, INT_NUMBER, IN_KW, IN_REGION_TYPE, ITEM_LIST, KEY_VALUE_META,
    LABEL, LET_ELSE, LET_EXPR, LET_STMT, LIFETIME, LIFETIME_ARG, LIFETIME_PARAM, LITERAL,
    LITERAL_PAT, LOOP_EXPR, LTEQ, L_ANGLE, L_BRACK, L_CURLY, L_PAREN, MACHINE_DEF, MACHINE_STATE,
    MACHINE_TRANSITION, MACRO_CALL, MACRO_DEF, MACRO_EXPR, MACRO_ITEMS, MACRO_PAT, MACRO_RULES,
    MACRO_STMTS, MACRO_TYPE, MATCH_ARM, MATCH_ARM_LIST, MATCH_EXPR, MATCH_GUARD, METHOD_CALL_EXPR,
    MINUS, MINUSEQ, MOVE_KW, MUT_KW, NAME, NAME_REF, NEQ, NEVER_TYPE, NOT_NULL, OFFSET_OF_EXPR,
    OR_PAT, OUT_KW, PARAM, PARAM_LIST, PARENTHESIZED_ARG_LIST, PAREN_EXPR, PAREN_PAT, PAREN_TYPE,
    PATH, PATH_EXPR, PATH_META, PATH_PAT, PATH_SEGMENT, PATH_TYPE, PATTERN_TYPE, PERCENT, PERCENTEQ,
    PIPE, PIPE2, PIPEEQ, PIPE_GT, PLUS, PLUSEQ, PREFIX_EXPR, PROOF_KW, PTR_TYPE, PURE_KW, QUESTION,
    QUESTION_COLON, RANGE_EXPR, RANGE_PAT, RAW_KW, RECOMMENDS_KW, RECORD_EXPR, RECORD_EXPR_FIELD,
    RECORD_EXPR_FIELD_LIST, RECORD_FIELD, RECORD_FIELD_LIST, RECORD_PAT, RECORD_PAT_FIELD,
    RECORD_PAT_FIELD_LIST, RECORD_TYPE, REFINED_TYPE, REF_EXPR, REF_KW, REF_PAT, REF_TYPE,
    REGEX_PAT, REGEX_STRING, REGION_STMT, REQUIRES_KW, REST_PAT, RETURN_EXPR, RETURN_TYPE_SYNTAX,
    RET_TYPE, R_ANGLE, R_CURLY, SAFE_KW, SELF_KW, SELF_PARAM, SELF_TYPE_KW, SEMICOLON, SHL, SHLEQ,
    SHR, SHREQ, SLASH, SLASHEQ, SLICE_PAT, SLICE_TYPE, SOURCE_FILE, SPEC_CLAUSE, STAR,
    STAREQ, STATIC, STATIC_KW, STMT_LIST, STRING, SUPER_KW, THIN_ARROW, TILDE, TOKEN_TREE,
    TOKEN_TREE_META, TRUE_KW, TRY_BLOCK_MODIFIER, TRY_EXPR, TUPLE_EXPR, TUPLE_FIELD,
    TUPLE_FIELD_LIST, TUPLE_PAT, TUPLE_STRUCT_PAT, TUPLE_TYPE, TYPE_ANCHOR, TYPE_ARG, TYPE_BOUND,
    TYPE_BOUND_LIST, TYPE_PARAM, UNDERSCORE, UNDERSCORE_EXPR, UNION_TYPE, UNIQ_KW,
    UNSAFE_BINDER_CAST_EXPR, UNSAFE_BINDER_TYPE, UNSAFE_KW, UNSAFE_META, USE_BOUND_GENERIC_ARGS,
    USE_TREE, USING_CLAUSE, USING_PARAM, VARIANT, VARIANT_LIST, VISIBILITY, VISIBILITY_INNER,
    WHERE_CLAUSE, WHERE_KW, WHERE_PRED, WHILE_EXPR, WILDCARD_PAT, WITH_BINDING, WITH_EXPR,
    YEET_EXPR, YIELD_EXPR,
};

use crate::body::view::{Columns, Head, Lens, head};
use crate::{ItemKind, SYNTAX_KINDS, syntax_table};
use crate::body::form::{
    Arm, Attr, AttrMeta, BinOp, BindAnn, BlockKind, BodyRange, Bound, BoundMods, CallArgLabel,
    CallableCapture, CfgRead, Closure, ConstIdx, CoroutineKind, CoroutineSource, Diag, DiagKind, EffectEntry,
    EffectEntryKind, EffectRowRef, Expr, ExprId, Field, FieldInit, FieldPat, FmtArg, FnMode,
    GenericArg, GenericParam, InferredVariantPat, LangItem, List, Lit, LocalItem, LoopCost,
    LoopSource, MachineItem, MachineState, MachineTransition, MacroCall, MacroPlace, MatchSource,
    MethodCall, Mutbl, NONE, Name, NameIdx, Node, Param, ParamFlags, Pat, PatId, PathIdx, PathRef,
    ROW_ARG, ROW_ARM, ROW_ASSOC, ROW_ATTR, ROW_BOUND, ROW_FIELD, ROW_FIELD_INIT, ROW_FIELD_PAT,
    ROW_FMT_ARG, ROW_GENERIC_PARAM, ROW_LOCAL_ITEM, ROW_MACHINE_STATE, ROW_MACHINE_TRANSITION,
    ROW_PARAM, ROW_UNION_LITERAL, ROW_VARIANT, ROW_WHERE, RefinementPred, RowIdx, Scope, ScopeId, SegKind, Segment,
    SelfKind, Shape, Stmt, StmtId, StructBase, TyPat, TypeId, TypeParamVariance, TypeRef,
    UnOp, Unhandled, UnionLiteral, UnsafeHazards, Variant,
    ViewClause, ViewField, ViewFieldKind, Vis, WherePred, Why, opt, shape_bits, u32_to_usize, unopt,
};
use crate::body::{Cfg, CfgAnswer, ZirBody, Need, ValueName, ValueNames, lit};

// A second loan cannot borrow the live cfg. A zero-length array can be
// borrowed for any lifetime and answers every query with an unresolved need.
struct MissingCfg;

impl Cfg for [MissingCfg; 0] {
    fn atom(&mut self, _: &str, _: Option<&str>) -> CfgAnswer {
        CfgAnswer::Need
    }
}

/// Where a body-local `macro_rules!` template's locals and labels resolve: at its definition.
mod def_site;
/// `asm!`'s `target_arch`, read as `cfg` atoms at the `asm!` (INTRINSICS.md P9b).
mod asm_arch;

/// Runtime capability spellings shared by row diagnostics and signature decoding.
pub enum CapabilityWord {
    Alloc,
    Fs,
    Net,
}

impl CapabilityWord {
    pub fn parse(raw: &str) -> Option<Self> {
        let word = raw.strip_prefix("r#").unwrap_or(raw);
        if word.eq_ignore_ascii_case("alloc") {
            Some(Self::Alloc)
        } else if word.eq_ignore_ascii_case("fs") {
            Some(Self::Fs)
        } else if word.eq_ignore_ascii_case("net") {
            Some(Self::Net)
        } else {
            None
        }
    }
}

/// Parses the parenthesized arguments of `#[blaze::cost(..)]` on a loop expression:
/// `bounded`, `amortized`, or `reset`, each optionally followed by `= "non-empty reason"`.
fn parse_loop_cost(args: &str) -> LoopCost {
    let Some(inner) = args.trim().strip_prefix('(').and_then(|s| s.strip_suffix(')')) else {
        return LoopCost::Invalid;
    };
    let inner = inner.trim();
    let kind = match inner.split_once('=') {
        Some((lhs, rhs)) => {
            if !is_nonempty_quoted_str(rhs.trim()) {
                return LoopCost::Invalid;
            }
            lhs.trim()
        }
        None => inner,
    };
    match kind {
        "bounded" => LoopCost::Bounded,
        "amortized" => LoopCost::Amortized,
        "reset" => LoopCost::Reset,
        _ => LoopCost::Invalid,
    }
}

/// Whether `s` is a single Rust double-quoted string literal with non-whitespace content.
fn is_nonempty_quoted_str(s: &str) -> bool {
    let bytes = s.as_bytes();
    if bytes.len() < 2 || bytes.first() != Some(&b'"') {
        return false;
    }
    let mut i = 1usize;
    let mut has_non_ws = false;
    while let Some(&byte) = bytes.get(i) {
        match byte {
            b'\\' => {
                i += 1;
                if i >= bytes.len() {
                    return false;
                }
                has_non_ws = true;
                i += 1;
            }
            b'"' => return i + 1 == bytes.len() && has_non_ws,
            b => {
                if !b.is_ascii_whitespace() {
                    has_non_ws = true;
                }
                i += 1;
            }
        }
    }
    false
}

/// What a lowering makes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    /// An item's signature: its body (a fn's block, a const's value) is skipped.
    Signature,
    /// A fn's body or a const's or static's value: the signature's parts outside its
    /// parameters are skipped.
    Body,
    /// An anonymous constant's expression.
    AnonConst,
    /// One type alone, from its text ([`crate::body::lower_type_text`]): lowered as a signature's
    /// types are (paths with no body scope), its root at [`head::TY`].
    Type,
}

/// A signature's flags, in the head's `FLAGS` word.
pub mod sig {
    use crate::FnMode;

    pub const CONST: u32 = 1;
    pub const ASYNC: u32 = 1 << 1;
    pub const UNSAFE: u32 = 1 << 2;
    pub const EXTERN: u32 = 1 << 3;
    pub const DEFAULT: u32 = 1 << 4;
    pub const SAFE: u32 = 1 << 5;
    pub const GEN: u32 = 1 << 6;
    pub const AUTO: u32 = 1 << 7;
    /// `impl !Trait for T`
    pub const NEGATIVE: u32 = 1 << 8;
    pub const HAS_BODY: u32 = 1 << 9;
    /// `static mut`
    pub const MUT: u32 = 1 << 10;
    /// `const _`
    pub const UNDERSCORE: u32 = 1 << 11;
    /// `trait A = B;`
    pub const TRAIT_ALIAS: u32 = 1 << 12;
    /// A parameter list ending in `...`.
    pub const VARIADIC: u32 = 1 << 13;
    /// Explicitly empty capability clause (`using {}`: pure / no ambient capabilities).
    pub const EXPLICIT_EMPTY_USING: u32 = 1 << 14;
    /// Contextual `pure fn ...` qualifier.
    pub const PURE: u32 = 1 << 15;
    /// Contextual `comptime fn ...` qualifier.
    pub const COMPTIME: u32 = 1 << 16;
    pub const FN_MODE_SHIFT: u32 = 17;
    pub const FN_MODE_MASK: u32 = 3 << FN_MODE_SHIFT;
    pub(crate) const HAZARD_SHIFT: u32 = 19;
    pub(crate) const HAZARD_MASK: u32 = 0x3ff << HAZARD_SHIFT;

    pub const fn with_fn_mode(flags: u32, mode: FnMode) -> u32 {
        let code: u32 = match mode {
            FnMode::Exec => 0,
            FnMode::Proof => 1,
            FnMode::Spec => 2,
        };
        (flags & !FN_MODE_MASK) | (code << FN_MODE_SHIFT)
    }

    pub const fn fn_mode(flags: u32) -> FnMode {
        let code = (flags & FN_MODE_MASK) >> FN_MODE_SHIFT;
        match (code & 2 != 0, code & 1 != 0) {
            (false, false) => FnMode::Exec,
            (false, true) => FnMode::Proof,
            (true, false) => FnMode::Spec,
            // Preserve the reserved wire code's existing interpretation.
            (true, true) => FnMode::Exec,
        }
    }
}

// Frame flags.
const F_DEAD: u32 = 1;
const F_LOCALS: u32 = 1 << 1;
const F_BARRIER: u32 = 1 << 2;
const F_LOOP: u32 = 1 << 3;
const F_CORO: u32 = 1 << 4;
const F_SCOPE: u32 = 1 << 5;
const F_EQ: u32 = 1 << 6;
pub(crate) const F_ASYNC: u32 = 1 << 7;
pub(crate) const F_GEN: u32 = 1 << 8;
const F_CONST: u32 = 1 << 9;
const F_UNSAFE: u32 = 1 << 10;
pub(crate) const F_MOVE: u32 = 1 << 11;
const F_TRY: u32 = 1 << 12;
const F_STATIC: u32 = 1 << 13;
const F_SEMI: u32 = 1 << 14;
const F_ACTIVE: u32 = 1 << 15;
const F_SKIP: u32 = 1 << 16;
const F_FOR: u32 = 1 << 17;
const F_POPPED: u32 = 1 << 18;
/// An item of a block whose outer attributes are being read (`Machine::enter`): a false `cfg`
/// among them removes the item, as it removes a statement; at its first other child or token
/// the rest of it is skipped wholesale (`Machine::attrs_read`).
const F_ATTRS: u32 = 1 << 19;
/// Comptime field-unrolling `inline for pat in iter { body }` / `for const pat in iter { body }`:
/// preserved as `Expr::InlineFor` instead of desugared to `IntoIterator`.
const F_INLINE: u32 = 1 << 20;
/// The root FN has consumed its direct `fn` keyword.
const F_SEEN_FN_KW: u32 = 1 << 21;
/// The restriction's identifier carries its own Blaze syntax mark.
const F_MARKED_VIS: u32 = 1 << 22;
/// Past `where` in `REFINED_TYPE`/`PATTERN_TYPE`/`SPEC_CLAUSE`, or past `if` before `=>`/`->` in `MACHINE_TRANSITION`.
const F_WHERE: u32 = 1 << 23;
const F_BLAZE_ROW: u32 = 1 << 24;
/// Still on the positive spine of an if/while condition or a match guard.
const F_CONDITION: u32 = 1 << 25;
/// A binary ancestor on the condition spine has not seen its operator yet.
const F_DEFERRED: u32 = 1 << 26;
/// Parser recovery after a parameter's '=' invalidates its captured source.
const F_INVALID_DEFAULT: u32 = 1 << 27;

const NO_RANGE: Range = Range::new(NONE, NONE);

/// A plain closure or constant expression hides the coroutine around it.
pub(crate) const NOT_CORO: u32 = NONE - 1;

/// An open node.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Frame {
    pub(crate) kind: SyntaxKind,
    /// Its first token's start, once it has one.
    pub(crate) start: u32,
    /// Where its children's values start on the value stack.
    pub(crate) base: u32,
    /// The locals and pending bindings when it opened.
    pub(crate) locals: u32,
    pub(crate) pending: u32,
    pub(crate) saved_barrier: u32,
    /// Kind-specific state. On PATH, the end of its compacted segment prefix, or NONE.
    /// On condition roots and binary operators, the start of the deferred condition.
    pub(crate) aux: u32,
    pub(crate) flags: u32,
}

impl Frame {
    fn coroutine_kind(&self) -> CoroutineKind {
        match (self.flags & F_ASYNC != 0, self.flags & F_GEN != 0) {
            (true, true) => CoroutineKind::AsyncGen,
            (true, false) => CoroutineKind::Async,
            (false, true) => CoroutineKind::Gen,
            (false, false) => CoroutineKind::None,
        }
    }
}

/// What a closed child left.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum V {
    Tok(SyntaxKind),
    /// An executable expression, or (only on a condition spine) id NONE
    /// with a deferred condition index in node.a.
    Expr,
    Pat,
    Type,
    Stmt,
    Name,
    NameRef(SyntaxKind),
    Lifetime,
    /// A literal in a pattern: the node holds its encoding.
    Lit,
    /// A path segment, unplaced; `node.f` is 1 after a leading `::`.
    Seg,
    Path,
    /// An unplaced row of `tag`.
    Row(u16),
    /// A placed list: `id` its start, `node.a` its length, `node.b`/`node.c` its extra.
    List(L),
    /// A node skipped wholesale; `node.a..node.b` the range of its name, when it has one.
    Skipped(SyntaxKind),
    CfgFalse,
    Pred(CfgAnswer),
    /// A bare string literal argument inside `CFG_COMPOSITE` (`#[cfg(version("1.76"))]`).
    CfgStr,
    /// A malformed non-predicate argument inside `CFG_COMPOSITE` (`version(123)`, `any(1)`).
    CfgBad,
    Ret,
    /// `node.a` 1 with an ABI string, at the value's range.
    Abi,
    /// `node.flags` the visibility's code, `node.a` its path.
    Vis,
    Else,
    Guard,
    /// `node.a`/`node.b` the statements, `node.c` the tail, `node.d` the scope.
    StmtList,
    /// `for<F in fields(T)>`: `id` the bound parameter's `NameIdx`, `node.a` the container's `TypeId`.
    ForFields,
    /// Named return pattern `-> (r: T)` on a function in `Mode::Body`: `id` is `PatId`.
    RetPat,
    /// `requires(...)` expression list in `ids`: `id` is start, `node.a` is len.
    SpecRequires,
    /// `ensures(...)` expression list in `ids`: `id` is start, `node.a` is len.
    SpecEnsures,
    SpecDecreases,
    SpecRecommends,
    /// `using {}`: explicitly empty capability clause on a function signature.
    EmptyUsing,
    /// ZirBody effect row (`RowIdx` of `ROW_EFFECT_ROW`).
    EffectRow,
    /// ZirBody inline refinement predicate (`RowIdx` of `ROW_REFINEMENT_PRED`).
    RefinementPred,
}

/// What a placed list holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum L {
    Exprs,
    Arms,
    Params,
    UsingParams,
    GArgs,
    Bounds,
    GParams,
    Where,
    Fields(Shape),
    Variants,
    Inits,
    PatFields,
    Items,
    Names,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct Val {
    pub(crate) v: V,
    pub(crate) id: u32,
    pub(crate) node: Node,
    pub(crate) range: Range,
}

impl Val {
    fn operand(self) -> ConditionOperand {
        if self.id == NONE {
            ConditionOperand::Deferred(self.node.a)
        } else {
            ConditionOperand::Ready(ExprId(self.id))
        }
    }

    fn token(self) -> Option<SyntaxKind> {
        if let V::Tok(kind) = self.v { Some(kind) } else { None }
    }

    fn of(v: V, id: u32, range: Range) -> Val {
        Val { v, id, node: Node::of(0), range }
    }
}

/// Keep the first child of each kind, including on recovered input. The two
/// type slots are positional (trait and self type for a trait impl).
#[derive(Default)]
struct SignatureFacts {
    vis: Option<(u16, u32)>,
    name: Option<u32>,
    generics: Option<List>,
    where_: Option<List>,
    params: Option<List>,
    using_params: Option<List>,
    ret: Option<u32>,
    effect_row: Option<u32>,
    abi: Option<Val>,
    fields: Option<(List, Option<Shape>)>,
    bounds: Option<List>,
    items: Option<List>,
    t0: Option<u32>,
    t1: Option<u32>,
    block: Option<Range>,
    delegate: Option<Range>,
    has_for: bool,
    flags: u32,
}

/// An identifier pattern as written: its `Pat::Bind`, the block it is in, and whether it is a
/// bare name (no `ref`, `mut` or `@`), the one form a path pattern can take.
#[derive(Clone, Copy)]
struct Ident {
    pat: u32,
    scope: u32,
    bare: bool,
}

/// A binding in scope.
#[derive(Clone, Copy)]
struct Local {
    name: u64,
    pat: u32,
    /// The binding of the same name it hides, an index of `locals`.
    prev: u32,
}

/// What a `break` or `continue` can leave.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Jk {
    Loop,
    Block,
    Try,
    /// A closure, a coroutine or an anonymous constant: nothing outside is reachable.
    Barrier,
}

#[derive(Clone, Copy)]
pub(crate) struct Entry {
    pub(crate) kind: Jk,
    /// The label's name hash, 0 with none.
    pub(crate) label: u64,
    /// Where its jumps start in `jumps`.
    pub(crate) jumps: u32,
    /// The scope stack depth when this entry was pushed (for disarming `errdefer` on break/continue).
    pub(crate) scope_depth: u32,
}

/// The machine. `'t` the item's text, `'c` the cfg set, `'a` the allocator of its output, `'s`
/// the allocator of its temporary stacks (dropped on [`Machine::finish`]).
pub struct Machine<'t, 'c, 'a, 's> {
    text: &'t str,
    pub(crate) mode: Mode,
    pub(crate) edition: Edition,
    pub(super) extensions: parser::Extensions,
    /// The cfg set; `None` only while it is lent to the expander for one call
    /// ([`Machine::lend_cfg`]), when no step runs.
    cfg: Option<&'c mut dyn Cfg>,
    /// What a name is at the body's module, for identifier patterns; `None` for a signature
    /// or a type, whose patterns (a signature's parameters) no check reads.
    values: Option<&'c mut dyn ValueNames>,
    /// Any nonempty block item list, including unnamed items such as glob imports.
    has_local_items: bool,
    pub(crate) out: Columns<'a>,
    pub(crate) vals: crate::scratch::Storage<'s, cap::Vec<Val>>,
    pub(super) last_end: u32,
    /// Inside a node skipped wholesale: the depth below it, 0 outside.
    skip: u32,
    skip_name: Range,
    skip_arm: bool,
    /// The frame of the item lowered; `usize::MAX` for an anonymous constant.
    root_depth: usize,
    /// Locals below it are hidden.
    barrier: u32,
    needs: Need<'a>,
    /// The expression a closing frame's entry targets, set by its handler.
    pub(crate) loop_target: u32,
    alloc: Alloc<'a>,
    scratch: Alloc<'s>,
    buffers: crate::scratch::Storage<'s, MachineBuffers>,
    /// The item's text and, past its end, each expansion lowered in place, one after another:
    /// made at the first expansion; until then the item's text is read where it is.
    grown: Option<Guarded<'a, cap::String>>,
    /// A body's macro call the feed is to expand, set when the call's node closes.
    request: Option<Request>,
    /// Whether the feed has an expander: without one a call stays a macro call node.
    pub(crate) expanding: bool,
}

/// A binary operator follows its entire left subtree. Delay only the `is`
/// tests and the parentheses and conjunctions that depend on them, so an
/// enclosing `||` can still select a boolean match in strict postorder.
#[derive(Clone, Copy, Debug)]
enum Condition {
    Is { pat: PatId, init: ExprId },
    Paren(u32),
    And(ConditionOperand, ConditionOperand),
    Emitted(ExprId),
}

#[derive(Clone, Copy, Debug)]
enum ConditionOperand {
    Ready(ExprId),
    Deferred(u32),
}

impl ConditionOperand {
    fn resolve(self, nodes: &[(Condition, Range)]) -> Option<ExprId> {
        match self {
            Self::Ready(id) => Some(id),
            Self::Deferred(index) => {
                let (Condition::Emitted(id), _) = nodes.get(u32_to_usize(index))? else { return None };
                Some(*id)
            }
        }
    }
}

#[blaze::linear]
struct MachineBuffers {
    format_depth: u32,
    frames: cap::Vec<Frame>,
    /// Every identifier pattern, settled by [`Machine::settle_patterns`] at the end.
    idents: cap::Vec<Ident>,
    locals: cap::Vec<Local>,
    top: Map<u64, u32>,
    pending: cap::Vec<(u64, u32)>,
    condition_tests: cap::Vec<(Condition, Range)>,
    entries: cap::Vec<Entry>,
    /// (entry, break or continue expression) waiting for the entry's node to close.
    jumps: cap::Vec<(u32, u32)>,
    /// The bodies open that `.await` and `yield` see: each a coroutine's kind (its `F_ASYNC`
    /// and `F_GEN` flags), or [`NOT_CORO`] for a closure or constant that hides the coroutine
    /// around it.
    coros: cap::Vec<u32>,
    scopes: cap::Vec<u32>,
    /// The words of the expansions in `grown`, in order: where each starts, its local
    /// hygiene ([`blaze_expand::local_hygiene`]), and which expansion and token it is.
    words: cap::Vec<ExpWord>,
    /// The `macro_rules!` the body has defined so far, in textual order, each with the depth
    /// of `scopes` it was written at: the Reference's textual scope ("Macros By Example",
    /// Scoping): visible after its statement, in nested blocks too, until its block ends.
    local_macros: cap::Vec<LocalMacroAt>,
    /// Each local hygiene an expansion's words carry, keyed by hygiene id for O(1) lookup, with
    /// the definition its template resolves locals and labels at (def_site.rs).
    template_sites: Map<u64, def_site::TemplateSite>,
    /// Active `errdefer` armed flags `(scope_depth, pat)`, with `(depth, PatId(NONE))` as a
    /// closure/async/const barrier matching `Jk::Barrier`.
    errdefers: cap::Vec<(u32, PatId)>,
}

impl DropWith<Alloc<'_>> for MachineBuffers {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        let Self { format_depth: _, frames, idents, locals, top, pending, condition_tests, entries, jumps, coros, scopes, words, local_macros, template_sites, errdefers } = self;
        condition_tests.drop_with(alloc);
        frames.drop_with(alloc);
        idents.drop_with(alloc);
        locals.drop_with(alloc);
        top.drop_with(alloc);
        pending.drop_with(alloc);
        entries.drop_with(alloc);
        jumps.drop_with(alloc);
        coros.drop_with(alloc);
        scopes.drop_with(alloc);
        words.drop_with(alloc);
        local_macros.drop_with(alloc);
        template_sites.drop_with(alloc);
        errdefers.drop_with(alloc);
    }
}

/// One word of an expansion lowered in place.
#[derive(Clone, Copy, Debug)]
pub(crate) struct ExpWord {
    /// The word's byte range in the machine's text, excluding inter-word spacing.
    pub(crate) text: Range,
    pub(crate) hygiene: u64,
    pub(crate) expansion: u32,
    pub(crate) token: u32,
    /// One past the word's last token: `token + 2` for a lifetime (`'` and its name).
    pub(crate) end: u32,
}

/// A `macro_rules!` a body defines: its name's range and the definition body's, and the depth of the
/// machine's `scopes` (the blocks open) where it is written.
#[derive(Clone, Copy, Debug)]
struct LocalMacroAt {
    name: Range,
    body: MacroBody,
    depth: u32,
    /// How many `locals` were bound and `entries` open where it is written: the locals and
    /// labels its template sees (def_site.rs).
    locals: u32,
    entries: u32,
    /// A `macro` (2.0) item, not a `macro_rules!`.
    macro2: bool,
}

#[derive(Clone, Copy, Debug)]
enum MacroBody {
    Written(Range),
    Generated { expansion: u32, start: u32, end: u32 },
}

/// A body's macro call waiting for its expansion: the call's range, its path's and its
/// input's (delimiters included), and the fragment its position takes.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Request {
    pub(crate) range: Range,
    pub(crate) path: PathIdx,
    pub(crate) path_range: Range,
    pub(crate) input: Range,
    pub(crate) place: MacroPlace,
    pub(crate) fragment: blaze_expand::Fragment,
}

pub(crate) fn idx(len: usize) -> u32 {
    u32::try_from(len).unwrap_or(NONE)
}

// Offsets come exclusively from view::head. Select both words of a pair before
// writing either, so a range or list cannot be partially updated.
fn set_word(h: &mut Head, word: usize, value: u32) {
    if let Some(slot) = h.get_mut(word) {
        *slot = value;
    }
}

fn set_pair(h: &mut Head, word: usize, first: u32, second: u32) {
    if let Some([a, b, ..]) = h.get_mut(word..) {
        *a = first;
        *b = second;
    }
}

/// Bound the explicit lowering stack, including left-nested paths and binary expressions.
pub(super) const MAX_FRAME_DEPTH: usize = 4096;

// Scope hooks share the same distinction between binding and control-flow nodes.
#[derive(Clone, Copy)]
enum ScopeNode {
    Arm,
    If,
    For,
    Array,
    Block,
    With,
    Statements,
    Spec,
    Loop,
    Closure,
    Function,
    Other,
}

static SCOPE_NODE: [ScopeNode; SYNTAX_KINDS] = syntax_table(ScopeNode::Other, &[
    (MATCH_ARM, ScopeNode::Arm),
    (IF_EXPR, ScopeNode::If),
    (FOR_EXPR, ScopeNode::For),
    (ARRAY_EXPR, ScopeNode::Array),
    (BLOCK_EXPR, ScopeNode::Block),
    (WITH_EXPR, ScopeNode::With),
    (STMT_LIST, ScopeNode::Statements),
    (SPEC_CLAUSE, ScopeNode::Spec),
    (LOOP_EXPR, ScopeNode::Loop),
    (WHILE_EXPR, ScopeNode::Loop),
    (CLOSURE_EXPR, ScopeNode::Closure),
    (FN, ScopeNode::Function),
]);

fn scope_node(kind: SyntaxKind) -> ScopeNode {
    SCOPE_NODE.get(usize::from(u16::from(kind))).copied().unwrap_or(ScopeNode::Other)
}

// The parser also emits transparent nodes. Only the forms dispatched by lower_in
// reach the expression and pattern handlers.
#[derive(Clone, Copy, PartialEq, Eq)]
enum ExprNode {
    PathExpr,
    ParenExpr,
    TupleExpr,
    ArrayExpr,
    ArgList,
    CallExpr,
    MethodCallExpr,
    FieldExpr,
    IndexExpr,
    PrefixExpr,
    RefExpr,
    BinExpr,
    CastExpr,
    RangeExpr,
    RecordExpr,
    RecordExprFieldList,
    RecordExprField,
    IfExpr,
    LetExpr,
    MatchExpr,
    MatchArmList,
    MatchArm,
    LoopExpr,
    WhileExpr,
    ForExpr,
    BreakExpr,
    ContinueExpr,
    ReturnExpr,
    BecomeExpr,
    YieldExpr,
    TryExpr,
    AwaitExpr,
    DoExpr,
    DeferExpr,
    ErrdeferExpr,
    ClosureExpr,
    FormatArgsExpr,
    UnderscoreExpr,
    AsmExpr,
    OffsetOfExpr,
    IncludeBytesExpr,
    YeetExpr,
    UnsafeBinderCastExpr,
    Error,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PatNode {
    IdentPat,
    WildcardPat,
    RestPat,
    TuplePat,
    TupleStructPat,
    ParenPat,
    RefPat,
    BoxPat,
    LiteralPat,
    RegexPat,
    PathPat,
    RecordPat,
    RecordPatFieldList,
    RecordPatField,
    OrPat,
    SlicePat,
    RangePat,
    NotNull,
    ConstBlockPat,
    DerefPat,
    GuardPat,
    CfgPredPat,
}

#[derive(Clone, Copy)]
enum NodeDispatch {
    Name,
    NameRef,
    Lifetime,
    Literal,
    PathSegment,
    TypeAnchor,
    Path,
    GenericArgList,
    ParenthesizedArgList,
    ReturnTypeSyntax,
    RetType,
    SpecClause,
    TypeArg,
    LifetimeArg,
    AssocTypeArg,
    PathType,
    RefType,
    PtrType,
    TupleType,
    ParenType,
    ArrayType,
    SliceType,
    FnPtrType,
    ForType,
    ImplOrDynTraitType,
    NeverOrInferType,
    MacroExpansion,
    PatternType,
    RefinedType,
    EffectRow,
    RecordType,
    UnionType,
    InRegionType,
    UnsafeBinderType,
    Abi,
    TypeBoundList,
    TypeBound,
    UseBoundGenericArgs,
    VisibilityInner,
    ForBinder,
    GenericParamList,
    LifetimeParam,
    TypeParam,
    ConstParam,
    WhereClause,
    WherePred,
    FormatArgsArg,
    ParamList,
    Param,
    UsingClause,
    UsingParam,
    SelfParam,
    Attr,
    PathMeta,
    KeyValueMeta,
    TokenTreeMeta,
    UnsafeMeta,
    CfgMeta,
    CfgAttrMeta,
    CfgAtom,
    CfgComposite,
    Visibility,
    FieldList,
    Field,
    VariantList,
    Variant,
    AssocItemList,
    MachineTransition,
    MachineState,
    StmtList,
    BlockExpr,
    TryBlockModifier,
    Label,
    LetStmt,
    RegionStmt,
    WithBinding,
    WithExpr,
    LetElse,
    ExprStmt,
    MatchGuard,
    AsmOperandNamed,
    AsmClobberAbi,
    AsmOptions,
    MacroCall,
    Expr(ExprNode),
    Pat(PatNode),
    Transparent,
}

static NODE_DISPATCH: [NodeDispatch; SYNTAX_KINDS] = syntax_table(NodeDispatch::Transparent, &[
    (NAME, NodeDispatch::Name),
    (NAME_REF, NodeDispatch::NameRef),
    (LIFETIME, NodeDispatch::Lifetime),
    (LITERAL, NodeDispatch::Literal),
    (PATH_SEGMENT, NodeDispatch::PathSegment),
    (TYPE_ANCHOR, NodeDispatch::TypeAnchor),
    (PATH, NodeDispatch::Path),
    (GENERIC_ARG_LIST, NodeDispatch::GenericArgList),
    (PARENTHESIZED_ARG_LIST, NodeDispatch::ParenthesizedArgList),
    (RETURN_TYPE_SYNTAX, NodeDispatch::ReturnTypeSyntax),
    (RET_TYPE, NodeDispatch::RetType),
    (SPEC_CLAUSE, NodeDispatch::SpecClause),
    (TYPE_ARG, NodeDispatch::TypeArg),
    (LIFETIME_ARG, NodeDispatch::LifetimeArg),
    (ASSOC_TYPE_ARG, NodeDispatch::AssocTypeArg),
    (PATH_TYPE, NodeDispatch::PathType),
    (REF_TYPE, NodeDispatch::RefType),
    (PTR_TYPE, NodeDispatch::PtrType),
    (TUPLE_TYPE, NodeDispatch::TupleType),
    (PAREN_TYPE, NodeDispatch::ParenType),
    (ARRAY_TYPE, NodeDispatch::ArrayType),
    (SLICE_TYPE, NodeDispatch::SliceType),
    (FN_PTR_TYPE, NodeDispatch::FnPtrType),
    (FOR_TYPE, NodeDispatch::ForType),
    (IMPL_TRAIT_TYPE, NodeDispatch::ImplOrDynTraitType),
    (DYN_TRAIT_TYPE, NodeDispatch::ImplOrDynTraitType),
    (NEVER_TYPE, NodeDispatch::NeverOrInferType),
    (INFER_TYPE, NodeDispatch::NeverOrInferType),
    (MACRO_TYPE, NodeDispatch::MacroExpansion),
    (MACRO_EXPR, NodeDispatch::MacroExpansion),
    (MACRO_PAT, NodeDispatch::MacroExpansion),
    (MACRO_STMTS, NodeDispatch::MacroExpansion),
    (PATTERN_TYPE, NodeDispatch::PatternType),
    (REFINED_TYPE, NodeDispatch::RefinedType),
    (EFFECT_ROW, NodeDispatch::EffectRow),
    (RECORD_TYPE, NodeDispatch::RecordType),
    (UNION_TYPE, NodeDispatch::UnionType),
    (IN_REGION_TYPE, NodeDispatch::InRegionType),
    (UNSAFE_BINDER_TYPE, NodeDispatch::UnsafeBinderType),
    (ABI, NodeDispatch::Abi),
    (TYPE_BOUND_LIST, NodeDispatch::TypeBoundList),
    (TYPE_BOUND, NodeDispatch::TypeBound),
    (USE_BOUND_GENERIC_ARGS, NodeDispatch::UseBoundGenericArgs),
    (VISIBILITY_INNER, NodeDispatch::VisibilityInner),
    (FOR_BINDER, NodeDispatch::ForBinder),
    (GENERIC_PARAM_LIST, NodeDispatch::GenericParamList),
    (LIFETIME_PARAM, NodeDispatch::LifetimeParam),
    (TYPE_PARAM, NodeDispatch::TypeParam),
    (CONST_PARAM, NodeDispatch::ConstParam),
    (WHERE_CLAUSE, NodeDispatch::WhereClause),
    (WHERE_PRED, NodeDispatch::WherePred),
    (FORMAT_ARGS_ARG, NodeDispatch::FormatArgsArg),
    (PARAM_LIST, NodeDispatch::ParamList),
    (PARAM, NodeDispatch::Param),
    (USING_CLAUSE, NodeDispatch::UsingClause),
    (USING_PARAM, NodeDispatch::UsingParam),
    (SELF_PARAM, NodeDispatch::SelfParam),
    (ATTR, NodeDispatch::Attr),
    (PATH_META, NodeDispatch::PathMeta),
    (KEY_VALUE_META, NodeDispatch::KeyValueMeta),
    (TOKEN_TREE_META, NodeDispatch::TokenTreeMeta),
    (UNSAFE_META, NodeDispatch::UnsafeMeta),
    (CFG_META, NodeDispatch::CfgMeta),
    (CFG_ATTR_META, NodeDispatch::CfgAttrMeta),
    (CFG_ATOM, NodeDispatch::CfgAtom),
    (CFG_COMPOSITE, NodeDispatch::CfgComposite),
    (VISIBILITY, NodeDispatch::Visibility),
    (RECORD_FIELD_LIST, NodeDispatch::FieldList),
    (TUPLE_FIELD_LIST, NodeDispatch::FieldList),
    (RECORD_FIELD, NodeDispatch::Field),
    (TUPLE_FIELD, NodeDispatch::Field),
    (VARIANT_LIST, NodeDispatch::VariantList),
    (VARIANT, NodeDispatch::Variant),
    (ASSOC_ITEM_LIST, NodeDispatch::AssocItemList),
    (MACHINE_TRANSITION, NodeDispatch::MachineTransition),
    (MACHINE_STATE, NodeDispatch::MachineState),
    (STMT_LIST, NodeDispatch::StmtList),
    (BLOCK_EXPR, NodeDispatch::BlockExpr),
    (TRY_BLOCK_MODIFIER, NodeDispatch::TryBlockModifier),
    (LABEL, NodeDispatch::Label),
    (LET_STMT, NodeDispatch::LetStmt),
    (REGION_STMT, NodeDispatch::RegionStmt),
    (WITH_BINDING, NodeDispatch::WithBinding),
    (WITH_EXPR, NodeDispatch::WithExpr),
    (LET_ELSE, NodeDispatch::LetElse),
    (EXPR_STMT, NodeDispatch::ExprStmt),
    (MATCH_GUARD, NodeDispatch::MatchGuard),
    (ASM_OPERAND_NAMED, NodeDispatch::AsmOperandNamed),
    (ASM_CLOBBER_ABI, NodeDispatch::AsmClobberAbi),
    (ASM_OPTIONS, NodeDispatch::AsmOptions),
    (MACRO_CALL, NodeDispatch::MacroCall),
    (PATH_EXPR, NodeDispatch::Expr(ExprNode::PathExpr)),
    (PAREN_EXPR, NodeDispatch::Expr(ExprNode::ParenExpr)),
    (TUPLE_EXPR, NodeDispatch::Expr(ExprNode::TupleExpr)),
    (ARRAY_EXPR, NodeDispatch::Expr(ExprNode::ArrayExpr)),
    (ARG_LIST, NodeDispatch::Expr(ExprNode::ArgList)),
    (CALL_EXPR, NodeDispatch::Expr(ExprNode::CallExpr)),
    (METHOD_CALL_EXPR, NodeDispatch::Expr(ExprNode::MethodCallExpr)),
    (FIELD_EXPR, NodeDispatch::Expr(ExprNode::FieldExpr)),
    (INDEX_EXPR, NodeDispatch::Expr(ExprNode::IndexExpr)),
    (PREFIX_EXPR, NodeDispatch::Expr(ExprNode::PrefixExpr)),
    (REF_EXPR, NodeDispatch::Expr(ExprNode::RefExpr)),
    (BIN_EXPR, NodeDispatch::Expr(ExprNode::BinExpr)),
    (CAST_EXPR, NodeDispatch::Expr(ExprNode::CastExpr)),
    (RANGE_EXPR, NodeDispatch::Expr(ExprNode::RangeExpr)),
    (RECORD_EXPR, NodeDispatch::Expr(ExprNode::RecordExpr)),
    (RECORD_EXPR_FIELD_LIST, NodeDispatch::Expr(ExprNode::RecordExprFieldList)),
    (RECORD_EXPR_FIELD, NodeDispatch::Expr(ExprNode::RecordExprField)),
    (IF_EXPR, NodeDispatch::Expr(ExprNode::IfExpr)),
    (LET_EXPR, NodeDispatch::Expr(ExprNode::LetExpr)),
    (MATCH_EXPR, NodeDispatch::Expr(ExprNode::MatchExpr)),
    (MATCH_ARM_LIST, NodeDispatch::Expr(ExprNode::MatchArmList)),
    (MATCH_ARM, NodeDispatch::Expr(ExprNode::MatchArm)),
    (LOOP_EXPR, NodeDispatch::Expr(ExprNode::LoopExpr)),
    (WHILE_EXPR, NodeDispatch::Expr(ExprNode::WhileExpr)),
    (FOR_EXPR, NodeDispatch::Expr(ExprNode::ForExpr)),
    (BREAK_EXPR, NodeDispatch::Expr(ExprNode::BreakExpr)),
    (CONTINUE_EXPR, NodeDispatch::Expr(ExprNode::ContinueExpr)),
    (RETURN_EXPR, NodeDispatch::Expr(ExprNode::ReturnExpr)),
    (BECOME_EXPR, NodeDispatch::Expr(ExprNode::BecomeExpr)),
    (YIELD_EXPR, NodeDispatch::Expr(ExprNode::YieldExpr)),
    (TRY_EXPR, NodeDispatch::Expr(ExprNode::TryExpr)),
    (AWAIT_EXPR, NodeDispatch::Expr(ExprNode::AwaitExpr)),
    (DO_EXPR, NodeDispatch::Expr(ExprNode::DoExpr)),
    (DEFER_EXPR, NodeDispatch::Expr(ExprNode::DeferExpr)),
    (ERRDEFER_EXPR, NodeDispatch::Expr(ExprNode::ErrdeferExpr)),
    (CLOSURE_EXPR, NodeDispatch::Expr(ExprNode::ClosureExpr)),
    (FORMAT_ARGS_EXPR, NodeDispatch::Expr(ExprNode::FormatArgsExpr)),
    (UNDERSCORE_EXPR, NodeDispatch::Expr(ExprNode::UnderscoreExpr)),
    (ASM_EXPR, NodeDispatch::Expr(ExprNode::AsmExpr)),
    (OFFSET_OF_EXPR, NodeDispatch::Expr(ExprNode::OffsetOfExpr)),
    (INCLUDE_BYTES_EXPR, NodeDispatch::Expr(ExprNode::IncludeBytesExpr)),
    (YEET_EXPR, NodeDispatch::Expr(ExprNode::YeetExpr)),
    (UNSAFE_BINDER_CAST_EXPR, NodeDispatch::Expr(ExprNode::UnsafeBinderCastExpr)),
    (ERROR, NodeDispatch::Expr(ExprNode::Error)),
    (IDENT_PAT, NodeDispatch::Pat(PatNode::IdentPat)),
    (WILDCARD_PAT, NodeDispatch::Pat(PatNode::WildcardPat)),
    (REST_PAT, NodeDispatch::Pat(PatNode::RestPat)),
    (TUPLE_PAT, NodeDispatch::Pat(PatNode::TuplePat)),
    (TUPLE_STRUCT_PAT, NodeDispatch::Pat(PatNode::TupleStructPat)),
    (PAREN_PAT, NodeDispatch::Pat(PatNode::ParenPat)),
    (REF_PAT, NodeDispatch::Pat(PatNode::RefPat)),
    (BOX_PAT, NodeDispatch::Pat(PatNode::BoxPat)),
    (LITERAL_PAT, NodeDispatch::Pat(PatNode::LiteralPat)),
    (REGEX_PAT, NodeDispatch::Pat(PatNode::RegexPat)),
    (PATH_PAT, NodeDispatch::Pat(PatNode::PathPat)),
    (RECORD_PAT, NodeDispatch::Pat(PatNode::RecordPat)),
    (RECORD_PAT_FIELD_LIST, NodeDispatch::Pat(PatNode::RecordPatFieldList)),
    (RECORD_PAT_FIELD, NodeDispatch::Pat(PatNode::RecordPatField)),
    (OR_PAT, NodeDispatch::Pat(PatNode::OrPat)),
    (SLICE_PAT, NodeDispatch::Pat(PatNode::SlicePat)),
    (RANGE_PAT, NodeDispatch::Pat(PatNode::RangePat)),
    (NOT_NULL, NodeDispatch::Pat(PatNode::NotNull)),
    (CONST_BLOCK_PAT, NodeDispatch::Pat(PatNode::ConstBlockPat)),
    (DEREF_PAT, NodeDispatch::Pat(PatNode::DerefPat)),
    (GUARD_PAT, NodeDispatch::Pat(PatNode::GuardPat)),
    (CFG_PRED_PAT, NodeDispatch::Pat(PatNode::CfgPredPat)),
]);

fn root_kind(kind: SyntaxKind) -> Option<ItemKind> {
    let item = crate::lower::item_kind(kind, None)?;
    match item {
        ItemKind::Fn | ItemKind::Struct | ItemKind::Enum | ItemKind::Union | ItemKind::Trait
        | ItemKind::Impl | ItemKind::Mod | ItemKind::Use | ItemKind::Const | ItemKind::Static
        | ItemKind::Type | ItemKind::MacroDef | ItemKind::ExternBlock | ItemKind::ExternCrate
        | ItemKind::MacroRules | ItemKind::Machine => Some(item),
        ItemKind::MacroCall | ItemKind::Variant | ItemKind::Field | ItemKind::TraitAlias => None,
    }
}

fn is_item(kind: SyntaxKind) -> bool {
    root_kind(kind).is_some()
}

fn is_type(kind: SyntaxKind) -> bool {
    matches!(
        kind,
        ARRAY_TYPE
            | DYN_TRAIT_TYPE
            | FN_PTR_TYPE
            | FOR_TYPE
            | IMPL_TRAIT_TYPE
            | INFER_TYPE
            | MACRO_TYPE
            | NEVER_TYPE
            | PAREN_TYPE
            | PATH_TYPE
            | PTR_TYPE
            | REF_TYPE
            | SLICE_TYPE
            | TUPLE_TYPE
            | PATTERN_TYPE
            | RECORD_TYPE
            | UNION_TYPE
            | IN_REGION_TYPE
            | REFINED_TYPE
            | UNSAFE_BINDER_TYPE
    )
}

fn is_binder(kind: SyntaxKind) -> bool {
    matches!(
        kind,
        LET_STMT
            | REGION_STMT
            | MATCH_ARM
            | PARAM_LIST
            | USING_CLAUSE
            | WITH_EXPR
            | FOR_EXPR
            | LET_EXPR
            | RET_TYPE
    )
}

static BIN_OP: [Option<(BinOp, bool)>; SYNTAX_KINDS] = syntax_table(None, &[
    (PLUS, Some((BinOp::Add, false))),
    (MINUS, Some((BinOp::Sub, false))),
    (STAR, Some((BinOp::Mul, false))),
    (SLASH, Some((BinOp::Div, false))),
    (PERCENT, Some((BinOp::Rem, false))),
    (AMP, Some((BinOp::BitAnd, false))),
    (PIPE, Some((BinOp::BitOr, false))),
    (CARET, Some((BinOp::BitXor, false))),
    (SHL, Some((BinOp::Shl, false))),
    (SHR, Some((BinOp::Shr, false))),
    (EQ2, Some((BinOp::Eq, false))),
    (NEQ, Some((BinOp::Ne, false))),
    (L_ANGLE, Some((BinOp::Lt, false))),
    (LTEQ, Some((BinOp::Le, false))),
    (R_ANGLE, Some((BinOp::Gt, false))),
    (GTEQ, Some((BinOp::Ge, false))),
    (AMP2, Some((BinOp::And, false))),
    (PIPE2, Some((BinOp::Or, false))),
    (PLUSEQ, Some((BinOp::Add, true))),
    (MINUSEQ, Some((BinOp::Sub, true))),
    (STAREQ, Some((BinOp::Mul, true))),
    (SLASHEQ, Some((BinOp::Div, true))),
    (PERCENTEQ, Some((BinOp::Rem, true))),
    (AMPEQ, Some((BinOp::BitAnd, true))),
    (PIPEEQ, Some((BinOp::BitOr, true))),
    (CARETEQ, Some((BinOp::BitXor, true))),
    (SHLEQ, Some((BinOp::Shl, true))),
    (SHREQ, Some((BinOp::Shr, true))),
]);

fn bin_op(kind: SyntaxKind) -> Option<(BinOp, bool)> {
    BIN_OP.get(usize::from(u16::from(kind))).copied().flatten()
}

static SIG_FLAGS: [u32; SYNTAX_KINDS] = syntax_table(0, &[
    (CONST_KW, sig::CONST),
    (UNSAFE_KW, sig::UNSAFE),
    (DEFAULT_KW, sig::DEFAULT),
    (SAFE_KW, sig::SAFE),
    (AUTO_KW, sig::AUTO),
    (BANG, sig::NEGATIVE),
    (MUT_KW, sig::MUT),
    (UNDERSCORE, sig::UNDERSCORE),
]);

impl<'t, 'c, 'a, 's> Machine<'t, 'c, 'a, 's> {
    pub(crate) fn new(
        text: &'t str,
        mode: Mode,
        edition: Edition,
        extensions: parser::Extensions,
        cfg: &'c mut dyn Cfg,
        values: Option<&'c mut dyn ValueNames>,
        alloc: Alloc<'a>,
    ) -> Machine<'t, 'c, 'a, 'a> {
        Machine::new_with_scratch(text, mode, edition, extensions, cfg, values, alloc, alloc)
    }

    pub(crate) fn new_with_scratch(
        text: &'t str,
        mode: Mode,
        edition: Edition,
        extensions: parser::Extensions,
        cfg: &'c mut dyn Cfg,
        values: Option<&'c mut dyn ValueNames>,
        alloc: Alloc<'a>,
        scratch: Alloc<'s>,
    ) -> Machine<'t, 'c, 'a, 's> {
        let mut out = Columns::new_in(alloc);
        let mode_code = match mode {
            Mode::Signature => 0,
            Mode::Body => 1,
            Mode::AnonConst => 2,
            Mode::Type => 3,
        };
        set_word(&mut out.head, head::MODE, mode_code);
        set_word(&mut out.head, head::EDITION, u32::from(edition.byte()));
        set_word(&mut out.head, head::FLAGS, 0);
        set_word(&mut out.head, head::VERIFICATION, u32::from(super::verification(text, cfg).is_enabled()));
        set_word(&mut out.head, head::CFG_OUT, 0);
        set_word(&mut out.head, head::ITEM_LEN, idx(text.len()));
        for word in [head::GENERICS, head::WHERE, head::ATTRS, head::PARAMS, head::FIELDS, head::BOUNDS, head::ITEMS] {
            set_pair(&mut out.head, word, 0, 0);
        }
        let buffers = MachineBuffers {
            format_depth: 0,
            frames: cap::Vec::new(),
            idents: cap::Vec::new(),
            locals: cap::Vec::new(),
            top: Map::new(),
            pending: cap::Vec::new(),
            condition_tests: cap::Vec::new(),
            entries: cap::Vec::new(),
            jumps: cap::Vec::new(),
            coros: cap::Vec::new(),
            scopes: cap::Vec::new(),
            words: cap::Vec::new(),
            local_macros: cap::Vec::new(),
            template_sites: Map::new(),
            errdefers: cap::Vec::new(),
        };
        let mut m = Machine {
            text,
            mode,
            edition,
            extensions,
            cfg: Some(cfg),
            values,
            has_local_items: false,
            out,
            vals: crate::scratch::storage(cap::Vec::<Val>::new(), scratch),
            last_end: 0,
            skip: 0,
            skip_name: NO_RANGE,
            skip_arm: false,
            root_depth: usize::MAX,
            barrier: 0,
            needs: Need { atoms: crate::scratch::vector::<Range>(alloc).freeze() },
            loop_target: NONE,
            alloc,
            scratch,
            buffers: crate::scratch::storage(buffers, scratch),
            grown: None,
            request: None,
            expanding: false,
        };
        if matches!(mode, Mode::Body | Mode::AnonConst) {
            // The body's outermost scope: its parameters' and its module's.
            with alloc = alloc { m.out.buffers.0.scopes.push(Scope { parent: None, items: List { start: 0, len: 0 } }.encode()) };
            with alloc = m.scratch { m.buffers.0.scopes.push(0) };
        }
        m
    }

    /// The text every range is of: the item's, then the expansions lowered in place.
    pub(crate) fn text(&self) -> &str {
        match &self.grown {
            Some(grown) => grown.as_str(),
            None => self.text,
        }
    }

    pub(crate) fn allocator(&self) -> Alloc<'a> {
        self.alloc
    }

    pub(crate) fn scratch_allocator(&self) -> Alloc<'s> {
        self.scratch
    }

    /// Which text wrote the block whose `{` is at `open` of the machine's text
    /// (crate::body::scope_origin): the item's own, or the expansion whose word the `{` is. Every byte
    /// past the item's text is a word of an expansion or the space before one
    /// (`append_expansion`), and a `{` is a word, which carries its expansion's index; the
    /// words are appended in text order.
    fn origin_of_block(&self, open: u32) -> crate::body::scope_origin::ScopeOrigin {
        use crate::body::scope_origin::ScopeOrigin;
        let item = idx(self.text.len());
        if open < item {
            return ScopeOrigin::Item { open };
        }
        let Ok(at) = self.buffers.0.words.binary_search_by_key(&open, |w| w.text.start) else {
            return ScopeOrigin::Unwritten;
        };
        let Some(word) = self.buffers.0.words.get(at) else { return ScopeOrigin::Unwritten };
        let expansion = word.expansion;
        let Some(&start) = self.out.buffers.0.expansion_starts.get(u32_to_usize(expansion)) else {
            return ScopeOrigin::Unwritten;
        };
        let Some(open) = (open - item).checked_sub(start) else { return ScopeOrigin::Unwritten };
        ScopeOrigin::Expansion { expansion, open }
    }

    /// The local hygiene of the word containing this byte. An implicit format capture
    /// names a substring of a string token and inherits the hygiene of that literal.
    fn hygiene_at(&self, byte: u32) -> u64 {
        if u32_to_usize(byte) < self.text.len() {
            return self.mark_at(byte).map_or(0, blaze_expand::origin_column::TextMark::local_hygiene);
        }
        let i = self.buffers.0.words.partition_point(|w| w.text.end <= byte);
        self.buffers.0.words.get(i).filter(|w| w.text.start <= byte).map_or(0, |w| w.hygiene)
    }

    /// The key a local or a label of name `name` is bound and looked up by: its name's hash,
    /// and its local hygiene when an expansion's own tokens wrote it (blaze-expand's `body`
    /// module states the rule).
    pub(crate) fn local_key(&self, name: NameIdx) -> u64 {
        let Some(&hash) = self.out.buffers.0.names.get(u32_to_usize(name.0)) else { return 0 };
        let Some(range) = self.out.buffers.0.name_ranges.get(u32_to_usize(name.0)) else { return 0 };
        def_site::keyed(hash, self.hygiene_at(range.start))
    }

    /// The cfg set, lent to the expander for one call: a `cfg!` in the body is answered by the
    /// set its `#[cfg]`s are, never by a host's own answer. Given back by [`Machine::return_cfg`]
    /// before the next step.
    pub(crate) fn lend_cfg(&mut self) -> &'c mut dyn Cfg {
        match self.cfg.take() {
            Some(cfg) => cfg,
            None => {
                self.parse_error();
                let missing: &mut [MissingCfg; 0] = &mut [];
                missing
            }
        }
    }

    pub(crate) fn return_cfg(&mut self, cfg: &'c mut dyn Cfg) {
        self.cfg = Some(cfg);
    }

    /// The call the feed is to expand, once.
    pub(crate) fn take_request(&mut self) -> Option<Request> {
        self.request.take()
    }

    pub(super) fn local_macro_count(&self) -> usize {
        self.buffers.0.local_macros.len()
    }

    /// The marks of the words starting inside `r`, as [`Machine::mark_at`] reads them.
    pub(super) fn marks_in(&self, r: Range) -> crate::body::expand::InputMarks<'_> {
        use blaze_expand::origin_column::MARK;
        let starts = &self.out.buffers.0.mark_starts;
        let first = starts.partition_point(|&s| s < r.start);
        let past = starts.partition_point(|&s| s < r.end);
        let Some(starts) = starts.get(first..past) else { return crate::body::InputMarks::NONE };
        let Some(bytes) = self.out.buffers.0.mark_bytes.get(first.saturating_mul(MARK)..past.saturating_mul(MARK)) else {
            return crate::body::InputMarks::NONE;
        };
        crate::body::expand::InputMarks::new(r.start, starts, bytes)
    }

    /// The marks of `request`'s input's words, as [`Machine::mark_at`] reads them: the rows
    /// whose start is inside the input (the item's own words', or an expansion's when the input
    /// text spans one; [`Machine::call_input`]).
    pub(crate) fn input_marks(&self, request: &Request) -> crate::body::expand::InputMarks<'_> {
        self.marks_in(request.input)
    }

    /// Where `request`'s input is: the item's text, or tokens of an expansion lowered here.
    pub(crate) fn call_input(&self, request: &Request) -> crate::body::expand::CallInput<'_> {
        let r = request.input;
        if u32_to_usize(r.end) <= self.text.len() {
            return crate::body::expand::CallInput::Text(r.get(self.text).unwrap_or(""));
        }
        let first = self.buffers.0.words.partition_point(|w| w.text.start < r.start);
        let past = self.buffers.0.words.partition_point(|w| w.text.start < r.end);
        if first >= past {
            return crate::body::expand::CallInput::Text(r.get(self.text()).unwrap_or(""));
        }
        let last = past - 1;
        match (self.buffers.0.words.get(first), self.buffers.0.words.get(last)) {
            (Some(a), Some(b)) if a.expansion == b.expansion => crate::body::expand::CallInput::Expanded {
                expansion: a.expansion,
                start: a.token,
                end: b.end,
            },
            (Some(_), Some(_)) | (None, _) | (Some(_), None) => crate::body::expand::CallInput::Text(r.get(self.text()).unwrap_or("")),
        }
    }

    /// Puts the marks of the item's own words beside its text (drive.md, "A token keeps its
    /// mark"): the item a macro wrote keeps each word's mark at the word's start, before any
    /// expansion's (whose starts are past the item's text), so the starts ascend. Called once,
    /// before the feed. `marks` is of this machine's text: [`ItemMarks::of`] proved it a slice
    /// of the expansion's text, and the lowering takes its text from it.
    ///
    /// [`ItemMarks::of`]: crate::body::mark_site::ItemMarks::of
    pub(crate) fn mark_item(&mut self, marks: crate::body::mark_site::ItemMarks<'_>) {
        if !core::ptr::eq(marks.text(), self.text) {
            self.parse_error();
            return;
        }
        self.mark_item_words(marks.marked());
    }

    pub(crate) fn mark_item_words(&mut self, marks: impl Iterator<Item = (u32, crate::body::mark_site::TextMark)>) {
        if !self.out.buffers.0.mark_starts.is_empty() {
            self.parse_error();
            return;
        }
        for (start, mark) in marks {
            with alloc = self.alloc {
                let columns = &mut self.out.buffers.0;
                columns.mark_starts.reserve(1);
                columns.mark_bytes.reserve(blaze_expand::origin_column::MARK);
                columns.mark_starts.push(start);
                columns.mark_bytes.extend_from_slice(&mark.to_bytes());
            }
        }
    }

    /// The call written in the item's own text that `range` is in: `range` itself when it is
    /// there, else the call whose expansion holds it, followed out to the text (an expansion is
    /// appended after every one before it, so each step lands on an earlier call, and the walk
    /// ends). A path the call's expansion reads at the call site (no `$crate`, no opaque mark:
    /// the Reference, "Macros By Example", Hygiene) is read where that written call is: in the
    /// innermost block of the item's text around it.
    pub(crate) fn written_call(&self, range: Range) -> Range {
        let base = idx(self.text.len());
        let mut at = range;
        while at.start >= base {
            let offset = at.start - base;
            let after = self.out.buffers.0.expansion_starts.partition_point(|s| *s <= offset);
            let Some(e) = after.checked_sub(1) else { break };
            let Some(&call) = self.out.buffers.0.expansion_calls.get(e) else { break };
            // An expansion's call is written before its expansion is appended: each step goes
            // to an earlier start.
            if call.start >= at.start { break }
            at = call;
        }
        at
    }

    /// The expansions appended so far, each one's text and call (the driver's
    /// [`crate::body::expand::Expansions`]): a resolver reads a call's block in them.
    pub(crate) fn expansions(&self) -> crate::body::expand::Expansions<'_> {
        crate::body::expand::Expansions { text: self.text(), item_len: idx(self.text.len()), starts: &self.out.buffers.0.expansion_starts, calls: &self.out.buffers.0.expansion_calls }
    }

    /// The mark of the word that starts at `start` (the item's own text or an expansion lowered
    /// in place): `None` for a word no macro wrote.
    pub(crate) fn mark_at(&self, start: u32) -> Option<crate::body::mark_site::TextMark> {
        use blaze_expand::origin_column::MARK;
        let i = self.out.buffers.0.mark_starts.binary_search(&start).ok()?;
        let begin = i.checked_mul(MARK)?;
        let bytes = self.out.buffers.0.mark_bytes.get(begin..begin.checked_add(MARK)?)?;
        // The machine wrote these bytes with `TextMark::to_bytes`, and only it.
        crate::body::mark_site::TextMark::from_bytes(bytes)
    }

    /// Appends an expansion's words to the text: each word's text, its first token and its
    /// local hygiene; records the call's read (its range and the expansion's key). Gives each
    /// word's range, for the feed.
    pub(crate) fn append_expansion(
        &mut self, request: &Request, local: Option<usize>, out: &crate::body::expand::BodyOut<'_>,
    ) -> Guarded<'s, cap::Vec<Range>> {
        let alloc = self.alloc;
        let item = self.text;
        let grown = self.grown.get_or_insert_with(|| {
            guard(with alloc = alloc { cap::String::from_str(item) }, alloc)
        });
        // Reserve the related columns before publishing any part of this expansion.
        let expansion = idx(self.out.buffers.0.expansion_calls.len());
        let offset = idx(grown.len().saturating_sub(self.text.len()));
        let word_count = out.words.words.len();
        let mut marks = 0usize;
        let mut bytes = Some(grown.len());
        let mut text_end = 0u32;
        let mut sites = 0usize;
        let mut last = 0u64;
        for w in out.words.words.iter() {
            // BodyWords spells each word once in order. Overlapping spans
            // could otherwise multiply a small text buffer into a huge reserve.
            bytes = bytes.and_then(|len| {
                if w.text.0 < text_end {
                    return None;
                }
                let word = out.words.text.get(u32_to_usize(w.text.0)..u32_to_usize(w.text.1))?;
                len.checked_add(word.len())?.checked_add(usize::from(w.space_before))
            });
            text_end = w.text.1;
            if w.mark.is_some() {
                marks += 1;
            }
            if w.hygiene != 0 && w.hygiene != last && w.parent_hygiene.is_some() {
                sites += 1;
                last = w.hygiene;
            }
        }
        let Some(total) = bytes.filter(|&len| idx(len) != NONE) else {
            self.diag(DiagKind::Syntax, request.range);
            return guard(cap::Vec::<Range>::new(), self.scratch);
        };
        let additional = total.saturating_sub(grown.len());
        with alloc = alloc {
            grown.reserve(additional);
            let columns = &mut self.out.buffers.0;
            columns.expansion_calls.reserve(1);
            columns.expansion_keys.reserve(1);
            columns.expansion_starts.reserve(1);
            columns.mark_starts.reserve(marks);
            columns.mark_bytes.reserve(marks.saturating_mul(blaze_expand::origin_column::MARK));
        }
        let mut ranges = guard(cap::Vec::<Range>::new(), self.scratch);
        with alloc = self.scratch {
            ranges.reserve(word_count);
            self.buffers.0.words.reserve(word_count);
            self.buffers.0.template_sites.reserve(sites);
        }
        with alloc = alloc {
            self.out.buffers.0.expansion_calls.push(request.range);
            self.out.buffers.0.expansion_keys.push(out.key);
            self.out.buffers.0.expansion_starts.push(offset);
        }
        for w in out.words.words.iter() {
            // A space before each word that may take one: two words lex again as they were
            // (`a b` stays two, `::` stays one), as `format_args!` reads its input's text.
            if w.space_before {
                with alloc = alloc { grown.push(' ') };
            }
            let start = idx(grown.len());
            with alloc = alloc { grown.push_str(out.words.text.get(u32_to_usize(w.text.0)..u32_to_usize(w.text.1)).unwrap_or("")) };
            let end = idx(grown.len());
            let text = Range::new(start, end);
            with alloc = self.scratch { ranges.push(text) };
            // The word's mark beside the text (drive.md, "A token keeps its mark"): starts
            // ascend, as the words are appended in order.
            if let Some(mark) = w.mark {
                with alloc = self.alloc {
                    self.out.buffers.0.mark_starts.push(start);
                    self.out.buffers.0.mark_bytes.extend_from_slice(&mark.to_bytes());
                }
            }
            with alloc = self.scratch { self.buffers.0.words.push(ExpWord { text, hygiene: w.hygiene, expansion, token: w.token, end: w.end }) };
        }
        self.note_templates(local, &out.words.words);
        ranges
    }

    /// A call not expanded: kept as a macro call node, counted as unhandled with `why`.
    pub(crate) fn unexpanded(&mut self, request: Request, why: Why) {
        let r = request.range;
        self.unhandled(MACRO_CALL, r, why);
        let row = self.put_row(MacroCall { path: request.path, input: BodyRange::building(request.input), place: request.place }.encode(), r);
        match request.place {
            MacroPlace::Pat => {
                let p = self.put_pat(Pat::MacroCall { row }, r);
                self.push(V::Pat, p.0, r);
            }
            MacroPlace::Type => {
                let t = self.put_type(TypeRef::Macro(row), r);
                self.push(V::Type, t.0, r);
            }
            MacroPlace::Expr | MacroPlace::Stmt => {
                let e = self.put_expr(Expr::MacroCall { row }, r);
                self.push(V::Expr, e.0, r);
            }
            MacroPlace::Item => {}
        }
    }

    pub(crate) fn finish(mut self) -> Result<ZirBody<'a, 't>, Need<'a>> {
        if let Some(grown) = &self.grown {
            with alloc = self.alloc { self.out.buffers.0.expanded.extend_from_slice(grown.as_bytes().get(self.text.len()..).unwrap_or_default()) };
        }
        self.settle_patterns();
        if !self.needs.atoms.is_empty() {
            return Err(self.needs);
        }
        if self.mode == Mode::AnonConst {
            if let Some(v) = self.vals.0.iter().rev().find(|v| v.v == V::Expr) {
                set_word(&mut self.out.head, head::ROOT, v.id);
            }
        }
        // A lone type's root: the last type made, as an anonymous constant's is its last
        // expression (each inner type's value is taken by its parent).
        if self.mode == Mode::Type {
            if let Some(v) = self.vals.0.iter().rev().find(|v| v.v == V::Type) {
                set_word(&mut self.out.head, head::TY, v.id);
            }
        }
        Ok(ZirBody { columns: self.out, item: self.text })
    }

    /// Settles every identifier pattern by what its name is where it is written, innermost
    /// first: an item declared in one of the body's blocks, else the world's answer at the
    /// body's module ([`ValueNames`], each answer kept in the read list `value_reads`). The
    /// Reference, "Identifier patterns": "Path patterns take precedence over identifier
    /// patterns", so a bare name of a constant, a unit struct or a unit variant is a
    /// [`Pat::Path`], and each use its binding was given becomes that path; a binding of a
    /// static, a tuple struct or a tuple variant, or a `ref`, `mut` or `@` binding of any of
    /// those, is [`DiagKind::PatternShadows`] at the name (E0530). Run once, at the end, when
    /// every block's items are known; one pass over the patterns, one over what names a binding.
    fn settle_patterns(&mut self) {
        with alloc = self.scratch { self.settle_patterns_in() }
    }

    fn settle_patterns_in(&mut self) using alloc: Alloc<'_> {
        let Some(values) = self.values.as_deref_mut() else { return };
        // Each pattern's settling: (pattern, name, block, answer).
        let mut settled = crate::scratch::vector::<(u32, u32, u32, ValueName)>(alloc);
        let mut reads = crate::scratch::vector::<Node>(alloc);
        let mut malformed = false;
        {
            let v = self.out.view(self.text);
            let mut blocks = crate::body::block_uses::Lookup::new(alloc);
            for id in self.buffers.0.idents.iter() {
                let Ok(Pat::Bind { name, .. }) = v.pat(PatId(id.pat)) else {
                    malformed = true;
                    break;
                };
                let scoped = if self.has_local_items {
                    // Inner imports precede an outer item. See the order in block_uses.
                    let scope = ScopeId(id.scope);
                    let Ok((local, asked)) = blocks.resolve(&v, scope, name, &mut *values) else {
                        malformed = true;
                        break;
                    };
                    if let Some(row) = crate::body::block_uses::read_row(name, scope, local.is_some(), asked) {
                        reads.push(row);
                    }
                    match asked {
                        crate::body::block_uses::Asked::Bound(a) => Some(a),
                        crate::body::block_uses::Asked::NoUses | crate::body::block_uses::Asked::Unbound => local,
                    }
                } else {
                    // Every scope is empty, so neither walk can answer or record a read.
                    None
                };
                let answer = match scoped {
                    Some(a) => a,
                    None => {
                        let Ok(text) = v.name_text(name) else {
                            malformed = true;
                            break;
                        };
                        let a = values.value_name(text);
                        reads.push(Node { a: name.0, ..Node::of(a.code()) });
                        a
                    }
                };
                if answer != ValueName::Nothing {
                    settled.push((id.pat, name.0, if id.bare { id.scope } else { NONE }, answer));
                }
            }
        }
        if malformed {
            self.parse_error();
            return;
        }
        with alloc = self.alloc { self.out.buffers.0.value_reads.extend_from_slice(&reads) };
        // (pattern made a path, the binding it hid), in pattern order.
        let mut moved = crate::scratch::vector::<(u32, Option<PatId>)>(alloc);
        for &(pat, name, scope, answer) in settled.iter() {
            let Some(&at) = self.out.buffers.0.name_ranges.get(u32_to_usize(name)) else { self.parse_error(); return };
            if answer == ValueName::Need {
                with alloc = self.alloc { self.needs.atoms.value_mut().push(at) };
                continue;
            }
            if !answer.is_path() || scope == NONE {
                self.diag(DiagKind::PatternShadows, at);
                continue;
            }
            let seg = Segment {
                kind: SegKind::Ident,
                name: Some(NameIdx(name)),
                args: List { start: 0, len: 0 },
                has_args: false,
                parenthesized: false,
                return_notation: false,
                ty: None,
                trait_: None,
            };
            let segments = self.put_rows_of(&[(seg.encode(), at)]);
            let path = self.put_path(PathRef { segments, absolute: false, scope: Some(ScopeId(scope)), lang: None }, at);
            let Some(row) = self.out.buffers.0.pats.get_mut(u32_to_usize(pat)) else { self.parse_error(); return };
            let Ok(Pat::Bind { shadows, .. }) = Pat::decode(*row) else {
                self.diag(DiagKind::Syntax, at);
                return;
            };
            *row = Pat::Path(path).encode();
            moved.push((pat, shadows));
        }
        if moved.is_empty() {
            return;
        }
        let find = |p: PatId| moved.binary_search_by_key(&p.0, |m| m.0).ok().and_then(|i| moved.get(i)).map(|m| m.1);
        for e in self.out.buffers.0.exprs.iter_mut() {
            if let Ok(Expr::Local { pat, path }) = Expr::decode(*e) {
                if find(pat).is_some() {
                    *e = Expr::Path(path).encode();
                }
            }
        }
        for p in self.out.buffers.0.pats.iter_mut() {
            if let Ok(Pat::Bind { ann, name, sub, shadows: Some(s), ty }) = Pat::decode(*p) {
                if let Some(hid) = find(s) {
                    *p = Pat::Bind { ann, name, sub, shadows: hid, ty }.encode();
                }
            }
        }
    }

    // -----------------------------------------------------------------------------------------
    // Events

    pub(crate) fn enter(&mut self, kind: SyntaxKind) {
        if self.skip == 0 && !matches!(kind, ATTR | DOC_COMMENT) && self.buffers.0.frames.last().is_some_and(|f| f.flags & F_ATTRS != 0) {
            self.attrs_read();
        }
        if self.skip > 0 {
            self.skip = self.skip.saturating_add(1);
            if self.skip == 2 && kind == NAME && self.skip_name.start == NONE {
                self.skip_arm = true;
            }
            return;
        }
        if self.buffers.0.frames.is_empty() && self.root_depth == usize::MAX && self.mode != Mode::AnonConst {
            self.root_depth = if matches!(kind, SOURCE_FILE | MACRO_ITEMS) { 1 } else { 0 };
        }
        // Keep one dead frame to consume the matching exit. Descendants use only
        // the skip counter, and no scope or binding is opened for the rejected node.
        let too_deep = self.buffers.0.frames.len() >= MAX_FRAME_DEPTH;
        let skip = too_deep || self.should_skip(kind);
        // An item of a block is skipped wholesale (its own lowering reads it), but its outer
        // attributes first, as a statement's: the Reference, "Conditional compilation"
        // [cfg.attr.behavior]: "If the predicate is false, the thing the attribute is attached to
        // is removed from the source code". A `#[cfg(..)] use libc::open64 as open;` false for
        // the target (the pinned std's `sanitize_standard_fds`) leaves no row of the block's
        // scope, so no reader (the block's imports and traits, its values) sees it.
        let attrs_first = skip && is_item(kind) && self.buffers.0.frames.last().is_some_and(|p| matches!(p.kind, STMT_LIST | MACRO_STMTS));
        if !skip {
            self.before_child(kind);
        }
        let mut condition = 0;
        if matches!(kind, BIN_EXPR | PAREN_EXPR | LET_EXPR) {
            if let Some(parent) = self.buffers.0.frames.last() {
                if matches!(parent.kind, IF_EXPR | WHILE_EXPR | MATCH_GUARD) && self.first(parent, V::Expr).is_none() {
                    condition = F_CONDITION;
                } else if matches!(parent.kind, BIN_EXPR | PAREN_EXPR) && parent.flags & F_CONDITION != 0 {
                    condition = F_CONDITION | (parent.flags & F_DEFERRED);
                    if parent.kind == BIN_EXPR && parent.flags & F_ACTIVE == 0 {
                        condition |= F_DEFERRED;
                    }
                }
            }
        }
        let frame = Frame {
            kind,
            start: NONE,
            base: idx(self.vals.0.len()),
            locals: idx(self.buffers.0.locals.len()),
            pending: idx(self.buffers.0.pending.len()),
            saved_barrier: self.barrier,
            aux: if matches!(kind, IF_EXPR | WHILE_EXPR | MATCH_GUARD | BIN_EXPR) {
                idx(self.buffers.0.condition_tests.len())
            } else {
                NONE
            },
            flags: match (attrs_first, skip) {
                (true, _) => F_ATTRS,
                (false, true) => F_SKIP,
                (false, false) => condition,
            },
        };
        with alloc = self.scratch { self.buffers.0.frames.push(frame) };
        if too_deep {
            self.parse_error();
            self.set_frame_flags(F_DEAD);
            self.skip = 1;
            return;
        }
        if attrs_first {
            return;
        }
        if skip {
            self.skip = 1;
            self.skip_name = NO_RANGE;
            self.skip_arm = false;
            return;
        }
        self.on_enter(kind);
    }

    pub(crate) fn token(&mut self, kind: SyntaxKind, range: Range, word: Option<u32>) {
        if range.get(self.text()).is_none() {
            self.parse_error();
            return;
        }
        for f in self.buffers.0.frames.iter_mut().rev() {
            if f.start != NONE {
                break;
            }
            f.start = range.start;
        }
        self.last_end = range.end;
        if self.skip == 0 && self.buffers.0.frames.last().is_some_and(|f| f.flags & F_ATTRS != 0) {
            self.attrs_read();
        }
        if self.skip > 0 {
            if self.skip_arm {
                self.skip_name = range;
                self.skip_arm = false;
            }
            return;
        }
        // A macro can supply a Blaze visibility path in plain Rust. Keep
        // the identifier's marks on its visibility until the path closes.
        if kind == IDENT && self.extensions.is_none()
            && word.and_then(super::word_extensions).is_some_and(|marks| !marks.is_none())
        {
            if let [.., vis, inner, path, segment, name] = self.buffers.0.frames.as_mut_slice() {
                if (vis.kind, inner.kind, path.kind, segment.kind, name.kind)
                    == (VISIBILITY, VISIBILITY_INNER, PATH, PATH_SEGMENT, NAME_REF)
                {
                    vis.flags |= F_MARKED_VIS;
                }
            }
        }
        // Each macro token keeps its writer's syntax. Only this row's slash
        // can add extensions to the enclosing item's defaults.
        if kind == SLASH && self.buffers.0.frames.last().is_some_and(|f| f.kind == EFFECT_ROW) {
            let mut extensions = self.extensions;
            if let Some(raw) = word {
                let Some(marks) = super::word_extensions(raw) else { self.parse_error(); return };
                extensions = extensions.with(marks);
            }
            if extensions == parser::Extensions::ALL_BLAZE {
                self.set_frame_flags(F_BLAZE_ROW);
            }
        }
        self.on_token(kind, range);
        if kind == ENSURES_KW
            && self.mode == Mode::Body
            && self.buffers.0.frames.last().is_some_and(|f| f.kind == SPEC_CLAUSE)
        {
            self.bind_ensures_ret(range);
        }
        with alloc = self.scratch { self.vals.0.push(Val::of(V::Tok(kind), NONE, range)) };
    }

    pub(crate) fn exit(&mut self) {
        if self.skip > 0 {
            self.skip -= 1;
            if self.skip > 0 {
                return;
            }
            let Some(&top) = self.buffers.0.frames.last() else { self.parse_error(); return };
            if top.flags & F_DEAD == 0 {
                self.buffers.0.frames.pop();
                let range = self.range_of(&top);
                // The parser can recover from a missing default by closing an
                // empty CONST_ARG. Its parse error was suppressed while skipping.
                if top.kind == CONST_ARG && range.start == range.end {
                    self.diag(DiagKind::Syntax, range);
                    return;
                }
                let mut node = Node::of(0);
                node.a = self.skip_name.start;
                node.b = self.skip_name.end;
                with alloc = self.scratch { self.vals.0.push(Val { v: V::Skipped(top.kind), id: NONE, node, range }) };
                // A `macro` item is in scope in its whole block (path-based scope, the
                // Reference's "Macros By Example", Scoping), a `macro_rules!` from here on; the
                // events come in text order, so a call written above a `macro` of its block is
                // resolved as if the block had none (a gap: it needs the block's items first).
                if matches!(top.kind, MACRO_RULES | MACRO_DEF) && self.skip_name.start != NONE {
                    let depth = idx(self.buffers.0.scopes.len());
                    let (locals, entries) = (idx(self.buffers.0.locals.len()), idx(self.buffers.0.entries.len()));
                    let macro2 = top.kind == MACRO_DEF;
                    if let Some(body) = self.macro_body(self.skip_name, range, macro2) {
                        with alloc = self.scratch {
                            self.buffers.0.local_macros.push(LocalMacroAt { name: self.skip_name, body, depth, locals, entries, macro2 });
                        }
                    } else {
                        self.diag(DiagKind::Syntax, range);
                    }
                }
                self.after_child();
                return;
            }
        }
        let Some(f) = self.buffers.0.frames.pop() else { self.parse_error(); return };
        let range = self.range_of(&f);
        if f.flags & F_DEAD == 0 {
            self.lower(&f, range);
        } else {
            self.vals.0.truncate(u32_to_usize(f.base));
            if self.buffers.0.frames.len() == self.root_depth {
                set_word(&mut self.out.head, head::CFG_OUT, 1);
            }
        }
        self.cleanup(&f);
        self.after_child();
    }

    /// A lazy node of an outline: a fn's body, never parsed.
    pub(crate) fn lazy(&mut self, kind: SyntaxKind, range: Range) {
        for f in self.buffers.0.frames.iter_mut().rev() {
            if f.start != NONE {
                break;
            }
            f.start = range.start;
        }
        self.last_end = range.end;
        if self.skip == 0 && self.buffers.0.frames.last().is_some_and(|f| f.flags & F_ATTRS != 0) {
            self.attrs_read();
        }
        if self.skip > 0 {
            return;
        }
        let mut val = Val::of(V::Skipped(kind), NONE, range);
        val.node.a = NONE;
        val.node.b = NONE;
        with alloc = self.scratch { self.vals.0.push(val) };
    }

    pub(crate) fn parse_error(&mut self) {
        let frames = self.buffers.0.frames.as_mut_slice();
        let (owner, skipped_guard) = if self.skip > 0 {
            // Only the skipped root has a frame. Defaults and pattern guards
            // have no separate lowering to report errors in their descendants.
            let Some((root, parents)) = frames.split_last_mut() else { return };
            if root.flags & F_DEAD != 0 {
                return;
            }
            (parents.last_mut(), root.kind == MATCH_GUARD)
        } else {
            (frames.last_mut(), false)
        };
        if let Some(param) = owner.filter(|f| f.kind == PARAM && f.flags & F_EQ != 0) {
            param.flags |= F_INVALID_DEFAULT;
        } else if self.skip > 0 && !skipped_guard {
            // Other skipped nodes report errors in their own lowering.
            return;
        }
        let at = self.last_end;
        with alloc = self.alloc { self.out.buffers.0.diags.push(Diag { kind: DiagKind::Syntax, range: BodyRange::building(Range::new(at, at)) }.encode()) };
    }

    fn range_of(&self, f: &Frame) -> Range {
        let start = if f.start == NONE { self.last_end } else { f.start };
        Range::new(start, self.last_end.max(start))
    }

    fn cleanup(&mut self, f: &Frame) {
        if matches!(f.kind, IF_EXPR | WHILE_EXPR | MATCH_GUARD) {
            self.buffers.0.condition_tests.truncate(u32_to_usize(f.aux));
        }
        if f.flags & F_LOCALS != 0 {
            self.pop_locals(f.locals);
        }
        if f.flags & F_BARRIER != 0 {
            self.barrier = f.saved_barrier;
        }
        if f.flags & F_LOOP != 0 {
            let target = core::mem::replace(&mut self.loop_target, NONE);
            self.pop_entry(target);
        }
        if f.flags & F_CORO != 0 {
            self.buffers.0.coros.pop();
        }
        if f.flags & F_SCOPE != 0 {
            self.buffers.0.scopes.pop();
            // Drop any `errdefer` flags scoped to a block that exited via cfg-out/error cleanup.
            let cur_depth = idx(self.buffers.0.scopes.len());
            while self.buffers.0.errdefers.last().is_some_and(|&(d, p)| p.0 != NONE && d > cur_depth) {
                self.buffers.0.errdefers.pop();
            }
            // The block's own `macro_rules!` go out of scope with it.
            while self.buffers.0.local_macros.last().is_some_and(|l| u32_to_usize(l.depth) > self.buffers.0.scopes.len()) {
                self.buffers.0.local_macros.pop();
            }
        }
        let deferred = f.kind == LET_EXPR && f.flags & F_CONDITION != 0
            && self.vals.0.last().is_some_and(|v| v.v == V::Expr && v.id == NONE);
        if is_binder(f.kind) && !deferred {
            self.buffers.0.pending.truncate(u32_to_usize(f.pending));
        }
    }

    fn set_frame_flags(&mut self, flags: u32) {
        if let Some(top) = self.buffers.0.frames.last_mut() {
            top.flags |= flags;
        } else {
            self.parse_error();
        }
    }

    fn after_child(&mut self) {
        let Some(p) = self.buffers.0.frames.last().copied() else { return };
        let Some(last) = self.vals.0.last().copied() else { return };
        if ((last.v == V::CfgFalse && !matches!(p.kind, ATTR | CFG_ATTR_META | UNSAFE_META))
            || (p.kind == CFG_ATTR_META && last.v == V::Pred(CfgAnswer::No)))
            && p.flags & F_SKIP == 0
        {
            self.vals.0.truncate(u32_to_usize(p.base));
            self.set_frame_flags(F_DEAD);
            self.skip = 1;
            return;
        }
        match scope_node(p.kind) {
            ScopeNode::Arm if p.flags & F_ACTIVE == 0 && last.v == V::Pat => {
                self.activate(p.pending);
                self.set_frame_flags(F_ACTIVE);
            }
            ScopeNode::If if p.flags & F_POPPED == 0 && self.count(&p, |v| v == V::Expr) == 2 => {
                // The condition's `let` bindings are out of scope in the `else`.
                self.pop_locals(p.locals);
                self.set_frame_flags(F_POPPED);
            }
            ScopeNode::Arm | ScopeNode::If | ScopeNode::For | ScopeNode::Array
            | ScopeNode::Block | ScopeNode::With | ScopeNode::Statements | ScopeNode::Spec
            | ScopeNode::Loop | ScopeNode::Closure | ScopeNode::Function | ScopeNode::Other => {}
        }
    }

    fn before_child(&mut self, kind: SyntaxKind) {
        let depth = self.buffers.0.frames.len();
        let Some(p) = self.buffers.0.frames.last().copied() else { return };
        match scope_node(p.kind) {
            ScopeNode::For if p.flags & F_FOR == 0 && self.count(&p, |v| matches!(v, V::Pat | V::Expr)) == 2 => {
                // The body: the pattern's bindings come into scope, and the loop opens.
                self.activate(p.pending);
                if p.flags & F_INLINE != 0 {
                    self.set_frame_flags(F_FOR);
                } else {
                    let label = match p.aux {
                        NONE => 0,
                        name => self.local_key(NameIdx(name)),
                    };
                    self.push_entry(Jk::Loop, label);
                    self.set_frame_flags(F_FOR | F_LOOP);
                }
            }
            ScopeNode::Array if p.flags & F_SEMI != 0 => {
                // A repeat's length is an anonymous constant: no local of the body.
                let barrier = idx(self.buffers.0.locals.len());
                let saved = self.barrier;
                self.barrier = barrier;
                self.push_entry(Jk::Barrier, 0);
                with alloc = self.scratch { self.buffers.0.coros.push(NOT_CORO) };
                let Some(top) = self.buffers.0.frames.last_mut() else { return };
                top.saved_barrier = saved;
                top.flags = (top.flags & !F_SEMI) | F_BARRIER | F_LOOP | F_CORO;
            }
            ScopeNode::Block if kind == STMT_LIST => {
                if p.flags & (F_ASYNC | F_GEN) != 0 {
                    with alloc = self.scratch { self.buffers.0.coros.push(p.flags & (F_ASYNC | F_GEN)) };
                    self.push_entry(Jk::Barrier, 0);
                    self.set_frame_flags(F_CORO | F_LOOP);
                } else if p.flags & F_CONST != 0 {
                    let saved = self.barrier;
                    self.barrier = idx(self.buffers.0.locals.len());
                    self.push_entry(Jk::Barrier, 0);
                    with alloc = self.scratch { self.buffers.0.coros.push(NOT_CORO) };
                    let Some(top) = self.buffers.0.frames.last_mut() else { return };
                    top.saved_barrier = saved;
                    top.flags |= F_BARRIER | F_LOOP | F_CORO;
                } else if p.flags & F_TRY != 0 && p.flags & F_LOOP == 0 {
                    self.push_entry(Jk::Try, 0);
                    self.set_frame_flags(F_LOOP);
                }
            }
            ScopeNode::Function if depth == self.root_depth.saturating_add(1)
                && self.mode == Mode::Body
                && kind == BLOCK_EXPR
                && p.flags & (F_ASYNC | F_GEN) != 0 =>
            {
                with alloc = self.scratch { self.buffers.0.coros.push(p.flags & (F_ASYNC | F_GEN)) };
                self.set_frame_flags(F_CORO);
            }
            ScopeNode::With if kind == BLOCK_EXPR => {
                self.activate(p.pending);
            }
            ScopeNode::Arm | ScopeNode::If | ScopeNode::For | ScopeNode::Array
            | ScopeNode::Block | ScopeNode::With | ScopeNode::Statements | ScopeNode::Spec
            | ScopeNode::Loop | ScopeNode::Closure | ScopeNode::Function | ScopeNode::Other => {}
        }
    }

    fn on_enter(&mut self, kind: SyntaxKind) {
        let Some(depth) = self.buffers.0.frames.len().checked_sub(1) else { return };
        match scope_node(kind) {
            ScopeNode::Statements | ScopeNode::With => {
                let parent = self.buffers.0.scopes.last().copied();
                let id = idx(self.out.buffers.0.scopes.len());
                with alloc = self.alloc { self.out.buffers.0.scopes.push(Scope { parent: parent.map(ScopeId), items: List { start: 0, len: 0 } }.encode()) };
                with alloc = self.scratch { self.buffers.0.scopes.push(id) };
                self.set_frame_flags(F_SCOPE | F_LOCALS);
            }
            ScopeNode::Arm | ScopeNode::If | ScopeNode::For | ScopeNode::Spec => self.set_frame_flags(F_LOCALS),
            ScopeNode::Loop => {
                self.push_entry(Jk::Loop, 0);
                self.set_frame_flags(F_LOOP | F_LOCALS);
            }
            ScopeNode::Closure => {
                self.push_entry(Jk::Barrier, 0);
                self.set_frame_flags(F_LOOP | F_LOCALS);
            }
            ScopeNode::Function if depth == self.root_depth && self.mode == Mode::Body => self.set_frame_flags(F_LOCALS),
            ScopeNode::Array | ScopeNode::Block | ScopeNode::Function | ScopeNode::Other => {}
        }
    }

    pub(crate) fn verification(&self) -> parser::VerificationEnabled {
        parser::VerificationEnabled::from_bool(self.out.head.get(head::VERIFICATION) == Some(&1))
    }

    fn on_token(&mut self, kind: SyntaxKind, range: Range) {
        let depth = self.buffers.0.frames.len();
        let mode = self.mode;
        let root = self.root_depth.saturating_add(1);
        let Some(top) = self.buffers.0.frames.last_mut() else { return };
        let parent = top.kind;
        if parent == BIN_EXPR && top.flags & F_CONDITION != 0 {
            let (start, locals, pending) = (top.aux, top.locals, top.pending);
            if kind == AMP2 {
                top.flags |= F_ACTIVE;
                let resolved = top.flags & F_DEFERRED == 0;
                self.activate(pending);
                if resolved && self.buffers.0.condition_tests.len() > u32_to_usize(start)
                    && self.emit_condition(start, true).is_none()
                {
                    self.parse_error();
                }
            } else {
                top.flags &= !(F_CONDITION | F_DEFERRED);
                self.buffers.0.pending.truncate(u32_to_usize(pending));
                self.boolean_left_operand(start, locals);
            }
        } else if kind == EQ && matches!(parent, PARAM | VARIANT | RECORD_FIELD | KEY_VALUE_META) {
            top.flags |= F_EQ;
        } else if kind == EQ && matches!(parent, CONST | STATIC) && depth == root && mode == Mode::Signature {
            top.flags |= F_EQ;
            if parent == STATIC {
                set_word(&mut self.out.head, head::FN_TEXT_PREFIX, range.start);
            }
        } else if parent == FN && depth == root && top.flags & F_SEEN_FN_KW == 0 {
            // Coroutine scope must be known before entering the return type and body.
            if kind == FN_KW {
                top.flags |= F_SEEN_FN_KW;
            } else {
                let qualifier = parser::FnQualifier::from_kind(kind);
                if qualifier == Some(parser::FnQualifier::Async) {
                    top.flags |= F_ASYNC;
                } else if qualifier == Some(parser::FnQualifier::Gen) {
                    top.flags |= F_GEN;
                }
            }
        } else if matches!(parent, BLOCK_EXPR | CLOSURE_EXPR) {
            if kind == ASYNC_KW {
                top.flags |= F_ASYNC;
            } else if kind == GEN_KW {
                top.flags |= F_GEN;
            } else if kind == CONST_KW {
                top.flags |= F_CONST;
            } else if kind == UNSAFE_KW && parent == BLOCK_EXPR {
                top.flags |= F_UNSAFE;
            } else if kind == MOVE_KW {
                top.flags |= F_MOVE;
            } else if kind == STATIC_KW && parent == CLOSURE_EXPR {
                top.flags |= F_STATIC;
            }
        } else if kind == WHERE_KW && matches!(parent, REFINED_TYPE | PATTERN_TYPE | SPEC_CLAUSE) {
            top.flags |= F_WHERE;
        } else if parent == MACHINE_TRANSITION {
            if kind == IF_KW {
                top.flags |= F_WHERE;
            } else if matches!(kind, FAT_ARROW | THIN_ARROW) {
                top.flags &= !F_WHERE;
            }
        } else if parent == ARRAY_EXPR && kind == SEMICOLON {
            top.flags |= F_SEMI;
        } else if parent == FOR_EXPR && matches!(kind, INLINE_KW | CONST_KW) {
            top.flags |= F_INLINE;
        }
    }

    fn should_skip(&self, kind: SyntaxKind) -> bool {
        // Only an arm consumes a guard and scopes its positive bindings.
        // Skip a GUARD_PAT's guard before entering any condition expressions.
        if kind == MATCH_GUARD && !self.buffers.0.frames.last().is_some_and(|p| p.kind == MATCH_ARM) {
            return true;
        }
        if matches!(kind, TOKEN_TREE | CONST_ARG | USE_TREE | ITEM_LIST | EXTERN_ITEM_LIST | DOC_COMMENT | IMPL_DELEGATE) {
            return true;
        }
        let Some(p) = self.buffers.0.frames.last() else { return false };
        if p.flags & F_EQ != 0 && matches!(p.kind, PARAM | VARIANT | RECORD_FIELD | KEY_VALUE_META) {
            return true;
        }
        if p.flags & F_WHERE != 0 && matches!(p.kind, REFINED_TYPE | PATTERN_TYPE | SPEC_CLAUSE) {
            return true;
        }
        if p.kind == MACHINE_TRANSITION
            && (kind == BLOCK_EXPR || (p.flags & F_WHERE != 0 && !matches!(kind, NAME | NAME_REF | ATTR)))
        {
            return true;
        }
        if p.kind == MACHINE_DEF && is_item(kind) {
            return true;
        }
        if matches!(p.kind, STMT_LIST | MACRO_STMTS) && is_item(kind)
            || p.kind == ASSOC_ITEM_LIST && (is_item(kind) || kind == MACRO_CALL || kind == FOR_EXPR)
        {
            return true;
        }
        // A fn pointer type's parameter name (`fn(_: u8)`, `fn(x: u8)`; the Reference, "Function
        // pointer types", `MaybeNamedParam`) is no pattern and binds nothing: never a pattern
        // of the body (quickcheck_macros' `p as fn(_: T) -> bool` left PatId(0) untyped). The
        // `PARAM` then reads no `V::Pat` (its `pat` is `None`), as a fn pointer's unnamed one.
        // The nodes nest FN_PTR_TYPE > PARAM_LIST > PARAM > pattern (parser params.rs
        // `Flavor::FnPointer`).
        if p.kind == PARAM
            && matches!(kind, WILDCARD_PAT | IDENT_PAT)
            && self.buffers.0.frames.len().checked_sub(3).and_then(|i| self.buffers.0.frames.get(i)).is_some_and(|g| g.kind == FN_PTR_TYPE)
        {
            return true;
        }
        let depth = self.buffers.0.frames.len();
        let parent_is_root = depth == self.root_depth.saturating_add(1);
        // Preserve the kind of every other header subtree for fold_header.
        // Normal recovery can discard ERROR entirely or flatten its children.
        if p.kind == ABI || (parent_is_root && p.kind == FN && p.flags & F_SEEN_FN_KW == 0
            && !matches!(kind, ATTR | VISIBILITY | ABI))
        {
            return true;
        }
        match self.mode {
            Mode::Signature => {
                parent_is_root
                    && (matches!(kind, BLOCK_EXPR | SPEC_CLAUSE)
                        || p.flags & F_EQ != 0 && matches!(p.kind, CONST | STATIC))
                    // A `where const { .. }` condition is an anonymous constant, lowered on its own.
                    || p.kind == WHERE_PRED && kind == BLOCK_EXPR
            }
            Mode::Body => {
                if parent_is_root {
                    // Keep named returns and coroutine return types. Ordinary functions
                    // skip the inner type node below.
                    if kind == RET_TYPE && p.kind == FN {
                        return false;
                    }
                    return matches!(kind, GENERIC_PARAM_LIST | WHERE_CLAUSE | RET_TYPE | VISIBILITY | EFFECT_ROW)
                        || kind == ABI && p.kind != FN
                        || matches!(p.kind, CONST | STATIC) && is_type(kind);
                }
                if p.kind == RET_TYPE
                    && is_type(kind)
                    && depth == self.root_depth.saturating_add(2)
                    && self.buffers.0.frames.get(self.root_depth).is_some_and(|r| r.kind == FN && r.flags & (F_ASYNC | F_GEN) == 0)
                {
                    return true;
                }
                depth == self.root_depth.saturating_add(3)
                    && matches!(p.kind, PARAM | SELF_PARAM | USING_PARAM)
                    && is_type(kind)
                    && self.buffers.0.frames.get(self.root_depth).is_some_and(|r| r.kind == FN)
            }
            Mode::AnonConst | Mode::Type => false,
        }
    }

    // -----------------------------------------------------------------------------------------
    // Locals, entries, scopes

    fn activate(&mut self, from: u32) {
        let start = u32_to_usize(from);
        let batch = self.buffers.0.locals.len();
        let mut i = start;
        while i < self.buffers.0.pending.len() {
            let Some(&(name, pat)) = self.buffers.0.pending.get(i) else { break };
            // No pops in this batch: a top at or above the mark is the first
            // alternative's binding. Older bindings still need to be shadowed.
            let prev = self.buffers.0.top.get(&name).copied().unwrap_or(NONE);
            if prev == NONE || u32_to_usize(prev) < batch {
                self.push_local(name, pat, prev);
            }
            i += 1;
        }
        self.buffers.0.pending.truncate(start);
    }

    fn push_local(&mut self, name: u64, pat: u32, prev: u32) {
        if prev != NONE {
            let Some(local) = self.buffers.0.locals.get(u32_to_usize(prev)) else { self.parse_error(); return };
            let Some(row) = self.out.buffers.0.pats.get_mut(u32_to_usize(pat)) else { self.parse_error(); return };
            row.c = local.pat;
        }
        let at = idx(self.buffers.0.locals.len());
        with alloc = self.scratch { self.buffers.0.locals.push(Local { name, pat, prev }) };
        with alloc = self.scratch { self.buffers.0.top.insert(name, at) };
    }

    fn pop_locals(&mut self, to: u32) {
        while self.buffers.0.locals.len() > u32_to_usize(to) {
            let Some(l) = self.buffers.0.locals.pop() else { break };
            if l.prev == NONE {
                self.buffers.0.top.remove(&l.name);
            } else {
                with alloc = self.scratch { self.buffers.0.top.insert(l.name, l.prev) };
            }
        }
    }

    pub(crate) fn push_pending(&mut self, name: u64, pat: PatId) {
        with alloc = self.scratch { self.buffers.0.pending.push((name, pat.0)) };
    }

    fn push_entry(&mut self, kind: Jk, label: u64) {
        let jumps = idx(self.buffers.0.jumps.len());
        let scope_depth = idx(self.buffers.0.scopes.len());
        with alloc = self.scratch { self.buffers.0.entries.push(Entry { kind, label, jumps, scope_depth }) };
        if kind == Jk::Barrier {
            with alloc = self.scratch { self.buffers.0.errdefers.push((scope_depth, PatId(NONE))) };
        }
    }

    fn pop_entry(&mut self, target: u32) {
        let Some(e) = self.buffers.0.entries.pop() else { return };
        if e.kind == Jk::Barrier {
            while let Some((_, pat)) = self.buffers.0.errdefers.pop() {
                if pat.0 == NONE {
                    break;
                }
            }
        }
        let me = idx(self.buffers.0.entries.len());
        let mut keep = u32_to_usize(e.jumps);
        for i in u32_to_usize(e.jumps)..self.buffers.0.jumps.len() {
            let Some(&(entry, expr)) = self.buffers.0.jumps.get(i) else { break };
            if entry == me {
                if target != NONE {
                    if let Some(row) = self.out.buffers.0.exprs.get_mut(u32_to_usize(expr)) {
                        row.b = target;
                    }
                }
            } else {
                let Some(slot) = self.buffers.0.jumps.get_mut(keep) else { break };
                *slot = (entry, expr);
                keep += 1;
            }
        }
        self.buffers.0.jumps.truncate(keep);
    }

    /// The entry a `break` (`want_loop` false) or `continue` (true) with `label` leaves.
    /// The entry a `break`/`continue` of label key `label` (0: none) leaves; a label is
    /// matched only among the first `below` entries (def_site.rs `find_label`).
    fn find_entry(&self, label: u64, want_loop: bool, below: usize) -> Result<usize, DiagKind> {
        for (i, e) in self.buffers.0.entries.iter().enumerate().rev() {
            match e.kind {
                Jk::Barrier => break,
                Jk::Block | Jk::Loop | Jk::Try if label != 0 => {
                    if e.label == label && i < below {
                        return if e.kind == Jk::Block && want_loop {
                            Err(DiagKind::ContinueToBlock)
                        } else {
                            Ok(i)
                        };
                    }
                }
                Jk::Loop => return Ok(i),
                Jk::Block | Jk::Try => {}
            }
        }
        Err(if label != 0 { DiagKind::UndeclaredLabel } else { DiagKind::BreakOutsideLoop })
    }

    /// The innermost `try` block a `?` breaks to, inside the closest barrier.
    pub(crate) fn try_entry(&self) -> Option<usize> {
        for (i, e) in self.buffers.0.entries.iter().enumerate().rev() {
            match e.kind {
                Jk::Barrier => return None,
                Jk::Try => return Some(i),
                Jk::Block | Jk::Loop => {}
            }
        }
        None
    }

    /// Inside an `async` or `gen` body, with no plain closure between.
    pub(crate) fn in_coroutine(&self) -> bool {
        self.buffers.0.coros.last().is_some_and(|c| *c != NOT_CORO)
    }

    /// Inside an `async` body (an `async gen` one too), with no plain closure between.
    pub(crate) fn in_async(&self) -> bool {
        self.buffers.0.coros.last().is_some_and(|c| *c != NOT_CORO && c & F_ASYNC != 0)
    }

    pub(crate) fn add_jump(&mut self, entry: usize, expr: ExprId) {
        with alloc = self.scratch { self.buffers.0.jumps.push((idx(entry), expr.0)) };
    }

    pub(crate) fn scope(&self) -> ScopeId {
        ScopeId(self.buffers.0.scopes.last().copied().unwrap_or(0))
    }

    // -----------------------------------------------------------------------------------------
    // Writing

    pub(crate) fn put_expr(&mut self, e: Expr, r: Range) -> ExprId {
        let id = idx(self.out.buffers.0.exprs.len());
        with alloc = self.alloc {
            self.out.buffers.0.exprs.push(e.encode());
            self.out.buffers.0.expr_ranges.push(r);
        }
        ExprId(id)
    }

    pub(crate) fn put_pat(&mut self, p: Pat, r: Range) -> PatId {
        let id = idx(self.out.buffers.0.pats.len());
        with alloc = self.alloc {
            self.out.buffers.0.pats.push(p.encode());
            self.out.buffers.0.pat_ranges.push(r);
        }
        PatId(id)
    }

    pub(crate) fn put_stmt(&mut self, s: Stmt) -> StmtId {
        let id = idx(self.out.buffers.0.stmts.len());
        with alloc = self.alloc { self.out.buffers.0.stmts.push(s.encode()) };
        StmtId(id)
    }

    pub(crate) fn put_type(&mut self, t: TypeRef, r: Range) -> TypeId {
        self.put_type_node(t.encode(), r)
    }

    fn put_type_node(&mut self, node: Node, r: Range) -> TypeId {
        let id = idx(self.out.buffers.0.types.len());
        // Only bodies start with the synthetic parameter scope. Any further
        // scope is a lexical block, including the caller's during expansion.
        let scope = if matches!(self.mode, Mode::Body | Mode::AnonConst) && self.buffers.0.scopes.len() > 1 {
            self.scope().0
        } else {
            NONE
        };
        with alloc = self.alloc {
            self.out.buffers.0.types.push(node);
            self.out.buffers.0.type_ranges.push(r);
            self.out.buffers.0.type_scopes.push(scope);
        }
        TypeId(id)
    }

    pub(crate) fn put_path(&mut self, p: PathRef, r: Range) -> PathIdx {
        let id = idx(self.out.buffers.0.paths.len());
        with alloc = self.alloc {
            self.out.buffers.0.paths.reserve(1);
            self.out.buffers.0.path_ranges.reserve(1);
        }
        with alloc = self.alloc {
            self.out.buffers.0.paths.push(p.encode());
            self.out.buffers.0.path_ranges.push(r);
        }
        PathIdx(id)
    }

    pub(crate) fn put_row(&mut self, n: Node, r: Range) -> RowIdx {
        let id = idx(self.out.buffers.0.rows.len());
        with alloc = self.alloc {
            self.out.buffers.0.rows.push(n);
            self.out.buffers.0.row_ranges.push(r);
        }
        RowIdx(id)
    }

    pub(crate) fn put_rows_of(&mut self, nodes: &[(Node, Range)]) -> List {
        let start = idx(self.out.buffers.0.rows.len());
        // One growth for the list, not one per doubling the rows pass on the way.
        with alloc = self.alloc {
            self.out.buffers.0.rows.reserve(nodes.len());
            self.out.buffers.0.row_ranges.reserve(nodes.len());
        }
        for (n, r) in nodes {
            with alloc = self.alloc {
                self.out.buffers.0.rows.push(*n);
                self.out.buffers.0.row_ranges.push(*r);
            }
        }
        List { start, len: idx(nodes.len()) }
    }

    pub(crate) fn put_ids_of(&mut self, ids: &[u32]) -> List {
        let start = idx(self.out.buffers.0.ids.len());
        with alloc = self.alloc { self.out.buffers.0.ids.extend_from_slice(ids) };
        List { start, len: idx(ids.len()) }
    }

    /// The ids of the children of `f` of kind `v`, as a list of `ids`.
    fn put_ids(&mut self, f: &Frame, v: V) -> List {
        let start = idx(self.out.buffers.0.ids.len());
        for value in self.vals.0.iter().skip(u32_to_usize(f.base)) {
            if value.v == v {
                with alloc = self.alloc { self.out.buffers.0.ids.push(value.id) };
            }
        }
        List { start, len: idx(self.out.buffers.0.ids.len()).saturating_sub(start) }
    }

    /// The unplaced rows of `tag` among the children of `f`, placed.
    fn put_rows(&mut self, f: &Frame, tag: u16) -> List {
        let start = idx(self.out.buffers.0.rows.len());
        let count = self.vals.0.get(u32_to_usize(f.base)..).unwrap_or_default().iter().filter(|v| v.v == V::Row(tag)).count();
        with alloc = self.alloc {
            self.out.buffers.0.rows.reserve(count);
            self.out.buffers.0.row_ranges.reserve(count);
        }
        for i in u32_to_usize(f.base)..self.vals.0.len() {
            let Some(&v) = self.vals.0.get(i) else { break };
            if v.v == V::Row(tag) {
                with alloc = self.alloc {
                    self.out.buffers.0.rows.push(v.node);
                    self.out.buffers.0.row_ranges.push(v.range);
                }
            }
        }
        List { start, len: idx(self.out.buffers.0.rows.len()).saturating_sub(start) }
    }

    pub(crate) fn name(&mut self, r: Range) -> NameIdx {
        let text = r.get(self.text()).unwrap_or("");
        let text = text.strip_prefix("r#").unwrap_or(text);
        let name = Name::of(text).0;
        let id = idx(self.out.buffers.0.names.len());
        with alloc = self.alloc {
            self.out.buffers.0.names.push(name);
            self.out.buffers.0.name_ranges.push(r);
        }
        NameIdx(id)
    }

    pub(crate) fn synth_name(&mut self, text: &str, r: Range) -> NameIdx {
        let id = idx(self.out.buffers.0.names.len());
        with alloc = self.alloc {
            self.out.buffers.0.names.push(Name::of(text).0);
            self.out.buffers.0.name_ranges.push(Range::new(r.start, r.start));
            let start = self.out.buffers.0.synthetic_text.len();
            self.out.buffers.0.synthetic_text.extend_from_slice(text.as_bytes());
            let end = self.out.buffers.0.synthetic_text.len();
            self.out.buffers.0.synthetic_names.push((NameIdx(id), start, end));
        }
        NameIdx(id)
    }

    /// Shorthand names the unqualified capability type with its initial
    /// capitalized. Use normal path resolution and lifetime elision, keeping
    /// the binding's source range for diagnostics and hygiene.
    fn using_type(&mut self, r: Range) -> Option<TypeId> {
        let raw = r.get(self.text())?;
        let binding = raw.strip_prefix("r#").unwrap_or(raw);
        let mut buffer = [0u8; "automation".len()];
        let bytes = buffer.get_mut(..binding.len())?;
        if !binding.bytes().all(|b| b.is_ascii_lowercase()) { return None; }
        bytes.copy_from_slice(binding.as_bytes());
        bytes.first_mut()?.make_ascii_uppercase();
        let Ok(spelling) = core::str::from_utf8(bytes) else { return None };
        let name = self.synth_name(spelling, r);
        let segment = Segment {
            kind: SegKind::Ident,
            name: Some(name),
            args: List { start: 0, len: 0 },
            has_args: false,
            parenthesized: false,
            return_notation: false,
            ty: None,
            trait_: None,
        };
        let segments = self.put_rows_of(&[(segment.encode(), r)]);
        let path = self.put_path(PathRef { segments, absolute: false, scope: None, lang: None }, r);
        Some(self.put_type(TypeRef::Path(path), r))
    }

    /// The ordinary type ids and the singleton rows are independent contiguous
    /// lists. Only a singleton needs its original position to merge the lists.
    fn union_type(&mut self, f: &Frame, r: Range) {
        let start = idx(self.out.buffers.0.ids.len());
        let literals = idx(self.out.buffers.0.rows.len());
        let mut position = 0u32;
        for i in u32_to_usize(f.base)..self.vals.0.len() {
            let Some(&v) = self.vals.0.get(i) else { break };
            if v.v == V::Type {
                with alloc = self.alloc { self.out.buffers.0.ids.push(v.id) };
                position = position.saturating_add(1);
            } else if v.v == V::Row(ROW_UNION_LITERAL) {
                self.put_row(Node { c: position, ..v.node }, v.range);
                position = position.saturating_add(1);
            }
        }
        self.done(f);
        let ids = List { start, len: idx(self.out.buffers.0.ids.len()).saturating_sub(start) };
        let mut node = TypeRef::Union(ids).encode();
        node.c = literals;
        node.d = idx(self.out.buffers.0.rows.len()).saturating_sub(literals);
        let t = self.put_type_node(node, r);
        self.push(V::Type, t.0, r);
    }

    pub(crate) fn unhandled(&mut self, kind: SyntaxKind, r: Range, why: Why) {
        with alloc = self.alloc { self.out.buffers.0.unhandled.push(Unhandled { syntax: u16::from(kind), range: BodyRange::building(r), why }.encode()) };
    }

    pub(crate) fn diag(&mut self, kind: DiagKind, r: Range) {
        with alloc = self.alloc { self.out.buffers.0.diags.push(Diag { kind, range: BodyRange::building(r) }.encode()) };
    }

    fn push(&mut self, v: V, id: u32, r: Range) {
        with alloc = self.scratch { self.vals.0.push(Val::of(v, id, r)) };
    }

    fn push_node(&mut self, v: V, node: Node, r: Range) {
        with alloc = self.scratch { self.vals.0.push(Val { v, id: NONE, node, range: r }) };
    }

    fn done(&mut self, f: &Frame) {
        self.vals.0.truncate(u32_to_usize(f.base));
    }

    // -----------------------------------------------------------------------------------------
    // Reading a node's children

    fn kid(&self, f: &Frame, n: usize, pred: impl Fn(V) -> bool) -> Option<Val> {
        self.vals.0.get(u32_to_usize(f.base)..).unwrap_or_default().iter().filter(|v| pred(v.v)).nth(n).copied()
    }

    fn first(&self, f: &Frame, v: V) -> Option<Val> {
        self.kid(f, 0, |x| x == v)
    }

    fn has_tok(&self, f: &Frame, k: SyntaxKind) -> bool {
        self.vals.0.get(u32_to_usize(f.base)..).unwrap_or_default().iter().any(|v| v.v == V::Tok(k))
    }

    fn count(&self, f: &Frame, pred: impl Fn(V) -> bool) -> usize {
        self.vals.0.get(u32_to_usize(f.base)..).unwrap_or_default().iter().filter(|v| pred(v.v)).count()
    }

    fn list_of(&self, f: &Frame, l: L) -> Option<(List, Val)> {
        self.first(f, V::List(l)).map(|v| (List { start: v.id, len: v.node.a }, v))
    }

    fn parent_kind(&self) -> Option<SyntaxKind> {
        self.buffers.0.frames.last().map(|f| f.kind)
    }

    fn is_root_frame(&self) -> bool {
        self.buffers.0.frames.len() == self.root_depth
    }

    // -----------------------------------------------------------------------------------------
    // Handlers

    fn lower(&mut self, f: &Frame, r: Range) {
        with alloc = self.scratch { self.lower_in(f, r) }
    }

    fn lower_in(&mut self, f: &Frame, r: Range) using alloc: Alloc<'_> {
        if self.is_root_frame() {
            if let Some(item) = root_kind(f.kind) {
                return match self.mode {
                    Mode::Signature => self.signature_root(f, item),
                    Mode::Body | Mode::AnonConst | Mode::Type => self.body_root(f, r, item),
                };
            }
        }
        match NODE_DISPATCH.get(usize::from(u16::from(f.kind))).copied().unwrap_or(NodeDispatch::Transparent) {
            NodeDispatch::Name => {
                let t = self.kid(f, 0, |v| matches!(v, V::Tok(_))).map_or(Range::new(r.start, r.start), |v| v.range);
                self.done(f);
                let n = self.name(t);
                self.push(V::Name, n.0, r);
            }
            NodeDispatch::NameRef => {
                let t = self.kid(f, 0, |v| matches!(v, V::Tok(_)));
                let (kind, range) = t.map_or((ERROR, Range::new(r.start, r.start)), |v| {
                    (v.token().unwrap_or(ERROR), v.range)
                });
                let n = if matches!(self.parent_kind(), Some(SELF_PARAM | PARAM | REF_TYPE))
                    && (matches!(kind, INT_NUMBER | FLOAT_NUMBER) || self.has_tok(f, DOT))
                {
                    // Canonicalize a dotted view projection without trivia between its tokens.
                    let mut path = crate::scratch::string(alloc);
                    let Some(parts) = self.vals.0.get(u32_to_usize(f.base)..) else {
                        self.parse_error();
                        return;
                    };
                    for part in parts {
                        let Some(text) = part.range.get(self.text()) else {
                            self.parse_error();
                            return;
                        };
                        // Split both tuple indices for validation, retaining the dot in
                        // the canonical path. A trailing dot can precede a trivia gap.
                        if (part.v == V::Tok(INT_NUMBER) && text.parse::<u32>().is_err())
                            || (part.v == V::Tok(FLOAT_NUMBER)
                                && !text.split_once('.').is_some_and(|(left, right)| {
                                    left.parse::<u32>().is_ok() && (right.is_empty() || right.parse::<u32>().is_ok())
                                }))
                        {
                            self.diag(DiagKind::Syntax, part.range);
                            self.done(f);
                            return;
                        }
                        path.push_str(text.strip_prefix("r#").unwrap_or(text));
                    }
                    self.synth_name(path.as_str(), r)
                } else {
                    self.name(range)
                };
                self.done(f);
                self.push(V::NameRef(kind), n.0, r);
            }
            NodeDispatch::Lifetime => {
                let t = self.kid(f, 0, |v| matches!(v, V::Tok(_))).map_or(r, |v| v.range);
                self.done(f);
                let n = self.name(t);
                self.push(V::Lifetime, n.0, r);
            }
            NodeDispatch::Literal => self.literal(f, r),
            NodeDispatch::PathSegment => self.path_segment(f, r),
            NodeDispatch::TypeAnchor => {
                let ty = self.kid(f, 0, |v| v == V::Type).map(|v| TypeId(v.id));
                let tr = self.kid(f, 1, |v| v == V::Type).map(|v| TypeId(v.id));
                self.done(f);
                let seg = Segment {
                    kind: SegKind::Anchor,
                    name: None,
                    args: List { start: 0, len: 0 },
                    has_args: false,
                    parenthesized: false,
                    return_notation: false,
                    ty,
                    trait_: tr,
                };
                self.push_node(V::Seg, seg.encode(), r);
            }
            NodeDispatch::Path => self.path(f, r),
            NodeDispatch::GenericArgList => self.generic_args(f, r),
            NodeDispatch::ParenthesizedArgList => {
                let mut nodes = crate::scratch::vector::<(Node, Range)>(alloc);
                for i in u32_to_usize(f.base)..self.vals.0.len() {
                    let Some(&v) = self.vals.0.get(i) else { break };
                    match v.v {
                        V::Type => nodes.push((GenericArg::Type(TypeId(v.id)).encode(), v.range)),
                        V::Row(ROW_ARG) => nodes.push((v.node, v.range)),
                        V::Tok(_) | V::Expr | V::Pat | V::Stmt | V::Name | V::NameRef(_) | V::Lifetime | V::Lit
                        | V::Seg | V::Path | V::Row(_) | V::List(_) | V::Skipped(_) | V::CfgFalse | V::Pred(_)
                        | V::CfgStr | V::CfgBad | V::Ret | V::Abi | V::Vis | V::Else | V::Guard | V::StmtList
                        | V::ForFields | V::RetPat | V::SpecRequires | V::SpecEnsures | V::SpecDecreases
                        | V::SpecRecommends | V::EmptyUsing | V::EffectRow | V::RefinementPred => {}
                    }
                }
                self.done(f);
                let l = self.put_rows_of(&nodes);
                let mut node = Node::of(0);
                node.a = l.len;
                node.b = 1;
                with alloc = self.scratch { self.vals.0.push(Val { v: V::List(L::GArgs), id: l.start, node, range: r }) };
            }
            NodeDispatch::ReturnTypeSyntax => {
                self.done(f);
                let mut node = Node::of(0);
                node.a = 0;
                node.b = 2;
                with alloc = self.scratch { self.vals.0.push(Val { v: V::List(L::GArgs), id: idx(self.out.buffers.0.rows.len()), node, range: r }) };
            }
            NodeDispatch::RetType => {
                let t = self.first(f, V::Type);
                let p = self.first(f, V::Pat);
                let refinement = self.first(f, V::RefinementPred);
                self.done(f);
                if let Some(t) = t {
                    let tid = match refinement {
                        Some(rp) => self.put_type(TypeRef::Refined { base: TypeId(t.id), pred: RowIdx(rp.id) }, r).0,
                        None => t.id,
                    };
                    self.push(V::Ret, tid, r);
                }
                if let (Mode::Body, Some(p)) = (self.mode, p) {
                    self.push(V::RetPat, p.id, p.range);
                }
            }
            NodeDispatch::SpecClause => {
                if matches!(self.parent_kind(), Some(LOOP_EXPR | WHILE_EXPR | FOR_EXPR)) {
                    // Loop rows have no contract slots. Never discard a proof obligation
                    // or mistake the loop's postcondition for the function's.
                    self.done(f);
                    self.unhandled(f.kind, r, Why::Kind);
                } else if self.has_tok(f, WHERE_KW) {
                    let pred_range = self.kid(f, 0, |v| matches!(v, V::Skipped(_))).map_or(r, |v| v.range);
                    self.done(f);
                    let row = self.put_row(RefinementPred { pred: BodyRange::building(pred_range) }.encode(), pred_range);
                    self.push(V::RefinementPred, row.0, pred_range);
                } else {
                    let kind = if self.has_tok(f, REQUIRES_KW) {
                        Some(V::SpecRequires)
                    } else if self.has_tok(f, ENSURES_KW) {
                        Some(V::SpecEnsures)
                    } else if self.has_tok(f, DECREASES_KW) {
                        Some(V::SpecDecreases)
                    } else if self.has_tok(f, RECOMMENDS_KW) {
                        Some(V::SpecRecommends)
                    } else {
                        None
                    };
                    let clause = kind.filter(|_| self.mode == Mode::Body).map(|k| (k, self.put_ids(f, V::Expr)));
                    self.done(f);
                    if let Some((kind, l)) = clause {
                        let mut node = Node::of(0);
                        node.a = l.len;
                        with alloc = self.scratch { self.vals.0.push(Val { v: kind, id: l.start, node, range: r }) };
                    }
                }
            }
            NodeDispatch::TypeArg => {
                let t = self.first(f, V::Type);
                self.done(f);
                let t = t.map_or_else(|| self.put_type(TypeRef::Error, r), |v| TypeId(v.id));
                self.push_node(V::Row(ROW_ARG), GenericArg::Type(t).encode(), r);
            }
            NodeDispatch::LifetimeArg => {
                let l = self.first(f, V::Lifetime);
                self.done(f);
                if let Some(l) = l {
                    self.push_node(V::Row(ROW_ARG), GenericArg::Lifetime(NameIdx(l.id)).encode(), r);
                }
            }
            NodeDispatch::AssocTypeArg => self.assoc_type_arg(f, r),
            // Types.
            NodeDispatch::PathType => {
                let p = self.first(f, V::Path);
                self.done(f);
                let t = match p {
                    Some(p) => TypeRef::Path(PathIdx(p.id)),
                    None => TypeRef::Error,
                };
                let t = self.put_type(t, r);
                self.push(V::Type, t.0, r);
            }
            NodeDispatch::RefType => {
                let lifetime = self.first(f, V::Lifetime).map(|v| NameIdx(v.id));
                let is_out = self.has_tok_before_view(f, OUT_KW);
                let mutbl = if self.has_tok_before_view(f, MUT_KW) || self.has_tok_before_view(f, UNIQ_KW) {
                    Mutbl::Mut
                } else {
                    Mutbl::Not
                };
                let inner = self.first(f, V::Type);
                let view = self.extract_view(f);
                self.done(f);
                if is_out {
                    self.type_of(inner, r, |inner| TypeRef::OutRef { lifetime, inner });
                } else {
                    self.type_of(inner, r, |inner| TypeRef::Ref { mutbl, lifetime, inner, view });
                }
            }
            NodeDispatch::PtrType => {
                let mutbl = if self.has_tok(f, MUT_KW) { Mutbl::Mut } else { Mutbl::Not };
                let inner = self.first(f, V::Type);
                self.done(f);
                self.type_of(inner, r, |inner| TypeRef::Ptr { mutbl, inner });
            }
            NodeDispatch::TupleType => {
                let l = self.put_ids(f, V::Type);
                self.done(f);
                let t = self.put_type(TypeRef::Tuple(l), r);
                self.push(V::Type, t.0, r);
            }
            NodeDispatch::ParenType => {
                // `(T)` is `T`.
                let inner = self.first(f, V::Type);
                self.done(f);
                match inner {
                    Some(inner) => self.push(V::Type, inner.id, r),
                    None => self.type_of(None, r, |_| TypeRef::Error),
                }
            }
            NodeDispatch::ArrayType => {
                let elem = self.first(f, V::Type);
                let len = self.first(f, V::Skipped(CONST_ARG));
                self.done(f);
                let t = match (elem, len) {
                    (Some(elem), Some(len)) => {
                        let c = self.put_const(len.range);
                        TypeRef::Array { elem: TypeId(elem.id), len: c }
                    }
                    (None, _) | (Some(_), None) => TypeRef::Error,
                };
                let t = self.put_type(t, r);
                self.push(V::Type, t.0, r);
            }
            NodeDispatch::SliceType => {
                let inner = self.first(f, V::Type);
                self.done(f);
                self.type_of(inner, r, TypeRef::Slice);
            }
            NodeDispatch::FnPtrType => {
                let capture = if self.has_tok(f, MOVE_KW) {
                    CallableCapture::Move
                } else if !self.has_tok(f, AMP) {
                    CallableCapture::None
                } else if self.has_tok(f, MUT_KW) {
                    CallableCapture::RefMut
                } else {
                    CallableCapture::Ref
                };
                let abi = self.first(f, V::Abi);
                let unsafety = self.has_tok(f, UNSAFE_KW);
                let pure = self.has_tok(f, PURE_KW);
                let params = self.list_of(f, L::Params);
                let ret = self.first(f, V::Ret).map(|v| TypeId(v.id));
                let effects = self.first(f, V::EffectRow).map(|v| RowIdx(v.id));
                self.done(f);
                let params = params.map_or(List { start: 0, len: 0 }, |p| p.0);
                let variadic = self.variadic(params);
                let t = TypeRef::FnPtr {
                    params,
                    ret,
                    abi: abi.and_then(|a| (a.node.a == 1).then_some(BodyRange::building(a.range))),
                    unsafety,
                    extern_: abi.is_some(),
                    variadic,
                    pure,
                    effects,
                };
                let mut node = t.encode();
                node.flags |= capture.bits();
                let t = self.put_type_node(node, r);
                self.push(V::Type, t.0, r);
            }
            NodeDispatch::ForType => {
                let binder = self.list_of(f, L::GParams).map_or(List { start: 0, len: 0 }, |l| l.0);
                let inner = self.first(f, V::Type);
                self.done(f);
                self.type_of(inner, r, |inner| TypeRef::For { binder, inner });
            }
            NodeDispatch::ImplOrDynTraitType => {
                let bounds = self.list_of(f, L::Bounds).map_or(List { start: 0, len: 0 }, |l| l.0);
                self.done(f);
                let t = if f.kind == IMPL_TRAIT_TYPE { TypeRef::Impl(bounds) } else { TypeRef::Dyn(bounds) };
                let t = self.put_type(t, r);
                self.push(V::Type, t.0, r);
            }
            NodeDispatch::NeverOrInferType => {
                self.done(f);
                let t = self.put_type(if f.kind == NEVER_TYPE { TypeRef::Never } else { TypeRef::Infer }, r);
                self.push(V::Type, t.0, r);
            }
            NodeDispatch::MacroExpansion => {
                // The macro call left the value of the place it is in: unexpanded, its node;
                // expanded, its expansion's, lowered in place (statements stay in their
                // block's values, each one of its statements).
            }
            // `builtin # pattern_type(base is pat)`, `base is pat`, `base is in CONST_EXPR`, or `base is where EXPR`.
            NodeDispatch::PatternType => {
                if self.first(f, V::Row(ROW_UNION_LITERAL)).is_some() {
                    // Leave the singleton row for the enclosing union. A bare
                    // singleton has no UNION_TYPE wrapper in the parser.
                    if self.parent_kind() != Some(UNION_TYPE) {
                        self.union_type(f, r);
                    }
                    return;
                }
                let pat = self.first(f, V::Pat);
                let base = self.first(f, V::Type).map(|v| TypeId(v.id));
                let not_null = self.has_tok(f, NOT_NULL);
                let is_where = self.has_tok(f, WHERE_KW);
                let const_set = self.first(f, V::Skipped(CONST_ARG)).map(|v| v.range);
                let where_pred = self.kid(f, 0, |v| matches!(v, V::Skipped(k) if k != CONST_ARG)).map(|v| v.range);
                let pat_id = pat.map(|v| PatId(v.id));
                self.done(f);
                let t = if is_where {
                    match (base, where_pred) {
                        (Some(base), Some(pred_range)) => {
                            let pred =
                                self.put_row(RefinementPred { pred: BodyRange::building(pred_range) }.encode(), pred_range);
                            TypeRef::Refined { base, pred }
                        }
                        (None, _) | (Some(_), None) => {
                            self.unhandled(f.kind, r, Why::Kind);
                            TypeRef::Error
                        }
                    }
                } else {
                    let pat = if not_null {
                        Some(TyPat::NotNull)
                    } else if let Some(range) = const_set {
                        Some(TyPat::In(self.put_const(range)))
                    } else {
                        pat_id.map(TyPat::Of)
                    };
                    match (base, pat) {
                        (Some(base), Some(pat)) => TypeRef::Pat { base, pat },
                        (None, _) | (Some(_), None) => {
                            self.unhandled(f.kind, r, Why::Kind);
                            TypeRef::Error
                        }
                    }
                };
                let t = self.put_type(t, r);
                self.push(V::Type, t.0, r);
            }
            NodeDispatch::RefinedType => {
                let base = self.first(f, V::Type).map(|v| TypeId(v.id));
                let pred_range = self.kid(f, 0, |v| matches!(v, V::Skipped(_))).map(|v| v.range);
                self.done(f);
                let t = match (base, pred_range) {
                    (Some(base), Some(pred_range)) => {
                        let pred =
                            self.put_row(RefinementPred { pred: BodyRange::building(pred_range) }.encode(), pred_range);
                        TypeRef::Refined { base, pred }
                    }
                    (None, _) | (Some(_), None) => TypeRef::Error,
                };
                let t = self.put_type(t, r);
                self.push(V::Type, t.0, r);
            }
            NodeDispatch::EffectRow => {
                let braced = self.has_tok(f, L_CURLY);
                let is_slash = self.has_tok(f, SLASH);
                let check_capabilities = f.flags & F_BLAZE_ROW != 0;
                let mut entries = crate::scratch::vector::<(Node, Range)>(alloc);
                let mut after_tail = !braced;
                for i in usize::try_from(f.base).unwrap_or(0)..self.vals.0.len() {
                    let Some(&v) = self.vals.0.get(i) else { break };
                    match v.v {
                        V::Tok(PIPE) | V::Tok(DOT2) => after_tail = true,
                        V::NameRef(_) => {
                            let kind = if after_tail { EffectEntryKind::RowVar } else { EffectEntryKind::Concrete };
                            if check_capabilities && kind == EffectEntryKind::Concrete {
                                match v.range.get(self.text()) {
                                    Some(raw) if CapabilityWord::parse(raw).is_some() => {
                                        self.diag(DiagKind::CapabilityInEffectRow, v.range);
                                    }
                                    Some(_) => {}
                                    None => self.parse_error(),
                                }
                            }
                            entries.push((EffectEntry { name: NameIdx(v.id), kind }.encode(), v.range));
                        }
                        V::Tok(_) | V::Expr | V::Pat | V::Type | V::Stmt | V::Name | V::Lifetime | V::Lit | V::Seg
                        | V::Path | V::Row(_) | V::List(_) | V::Skipped(_) | V::CfgFalse | V::Pred(_) | V::CfgStr
                        | V::CfgBad | V::Ret | V::Abi | V::Vis | V::Else | V::Guard | V::StmtList | V::ForFields
                        | V::RetPat | V::SpecRequires | V::SpecEnsures | V::SpecDecreases | V::SpecRecommends
                        | V::EmptyUsing | V::EffectRow | V::RefinementPred => {}
                    }
                }
                self.done(f);
                let entries = self.put_rows_of(&entries);
                let row = self.put_row(EffectRowRef { entries, is_var: !braced, is_slash }.encode(), r);
                self.push(V::EffectRow, row.0, r);
            }
            NodeDispatch::RecordType => {
                let fields = self.list_of(f, L::Fields(Shape::Record)).map_or(List { start: 0, len: 0 }, |l| l.0);
                self.done(f);
                let t = self.put_type(TypeRef::Record(fields), r);
                self.push(V::Type, t.0, r);
            }
            NodeDispatch::UnionType => self.union_type(f, r),
            NodeDispatch::InRegionType => {
                let ty = self.first(f, V::Type).map(|v| TypeId(v.id));
                let region = self.first(f, V::Name).map(|v| NameIdx(v.id));
                self.done(f);
                let t = match (ty, region) {
                    (Some(ty), Some(region)) => TypeRef::InRegion { ty, region },
                    (None, _) | (Some(_), None) => TypeRef::Error,
                };
                let t = self.put_type(t, r);
                self.push(V::Type, t.0, r);
            }
            NodeDispatch::UnsafeBinderType => {
                self.done(f);
                self.unhandled(f.kind, r, Why::Kind);
                let t = self.put_type(TypeRef::Error, r);
                self.push(V::Type, t.0, r);
            }
            NodeDispatch::Abi => {
                // Validate before reducing the subtree to its optional string span.
                if self.parent_kind() == Some(FN) && !self.valid_fn_abi(f) {
                    self.done(f);
                    self.push(V::Skipped(ERROR), NONE, r);
                    return;
                }
                let s = self.kid(f, 0, |v| matches!(v, V::Tok(STRING)));
                self.done(f);
                let mut node = Node::of(0);
                node.a = u32::from(s.is_some());
                with alloc = self.scratch { self.vals.0.push(Val { v: V::Abi, id: NONE, node, range: s.map_or(r, |s| s.range) }) };
            }
            // Bounds and generics.
            NodeDispatch::TypeBoundList => {
                let l = self.put_rows(f, ROW_BOUND);
                self.done(f);
                self.push_list(L::Bounds, l, r);
            }
            NodeDispatch::TypeBound => self.type_bound(f, r),
            NodeDispatch::UseBoundGenericArgs => {
                let start = idx(self.out.buffers.0.ids.len());
                for i in u32_to_usize(f.base)..self.vals.0.len() {
                    let Some(&v) = self.vals.0.get(i) else { break };
                    if matches!(v.v, V::Lifetime | V::NameRef(_)) {
                        with alloc = self.alloc { self.out.buffers.0.ids.push(v.id) };
                    }
                }
                let l = List { start, len: idx(self.out.buffers.0.ids.len()).saturating_sub(start) };
                self.done(f);
                self.push_list(L::Names, l, r);
            }
            // Read through: their children's values are their parent's.
            NodeDispatch::VisibilityInner => {}
            NodeDispatch::ForBinder => {
                if self.has_tok(f, IN_KW) {
                    let param = self.first(f, V::Name);
                    let kind = self.first(f, V::Tok(IDENT));
                    let container = self.first(f, V::Type);
                    let is_fields = kind.is_some_and(|k| k.range.get(self.text()).unwrap_or("") == "fields");
                    self.done(f);
                    if let (true, Some(param), Some(container)) = (is_fields, param, container) {
                        let mut node = Node::of(0);
                        node.a = container.id;
                        with alloc = self.scratch { self.vals.0.push(Val { v: V::ForFields, id: param.id, node, range: r }) };
                    } else {
                        self.diag(DiagKind::Syntax, r);
                    }
                }
            }
            NodeDispatch::GenericParamList => {
                let l = self.put_rows(f, ROW_GENERIC_PARAM);
                self.done(f);
                self.push_list(L::GParams, l, r);
            }
            NodeDispatch::LifetimeParam => {
                let name = self.first(f, V::Lifetime);
                let mut nodes = crate::scratch::vector::<(Node, Range)>(alloc);
                for i in u32_to_usize(f.base)..self.vals.0.len() {
                    let Some(&v) = self.vals.0.get(i) else { break };
                    if v.v == V::Lifetime && Some(v.id) != name.map(|n| n.id) {
                        nodes.push((Bound::Lifetime(NameIdx(v.id)).encode(), v.range));
                    }
                }
                let listed = self.list_of(f, L::Bounds).map(|l| l.0);
                self.done(f);
                let bounds = match listed {
                    Some(l) => l,
                    None => self.put_rows_of(&nodes),
                };
                if let Some(name) = name {
                    let p = GenericParam::Lifetime { name: NameIdx(name.id), bounds };
                    self.push_node(V::Row(ROW_GENERIC_PARAM), p.encode(TypeParamVariance::Inferred), r);
                }
            }
            NodeDispatch::TypeParam => {
                let modifier = self.kid(f, 0, |v| matches!(v, V::Tok(IDENT | IN_KW)));
                let variance = match modifier.map(|m| m.range.get(self.text())) {
                    None => TypeParamVariance::Inferred,
                    Some(Some("out")) => TypeParamVariance::Covariant,
                    Some(Some("in")) => TypeParamVariance::Contravariant,
                    Some(Some("inv")) => TypeParamVariance::Invariant,
                    Some(Some(_) | None) => {
                        self.diag(DiagKind::Syntax, r);
                        self.done(f);
                        return;
                    }
                };
                let attrs = self.put_rows(f, ROW_ATTR);
                let name = self.first(f, V::Name);
                let bounds = self.list_of(f, L::Bounds).map_or(List { start: 0, len: 0 }, |l| l.0);
                let default = self.first(f, V::Type).map(|v| TypeId(v.id));
                self.done(f);
                if let Some(name) = name {
                    let p = GenericParam::Type { name: NameIdx(name.id), bounds, default, attrs };
                    self.push_node(V::Row(ROW_GENERIC_PARAM), p.encode(variance), r);
                }
            }
            NodeDispatch::ConstParam => {
                let name = self.first(f, V::Name);
                let ty = self.first(f, V::Type);
                let default = self.first(f, V::Skipped(CONST_ARG));
                self.done(f);
                let ty = ty.map_or_else(|| self.put_type(TypeRef::Error, r), |v| TypeId(v.id));
                let default = default.map(|d| self.put_const(d.range));
                if let Some(name) = name {
                    let p = GenericParam::Const { name: NameIdx(name.id), ty, default };
                    self.push_node(V::Row(ROW_GENERIC_PARAM), p.encode(TypeParamVariance::Inferred), r);
                }
            }
            NodeDispatch::WhereClause => {
                let l = self.put_rows(f, ROW_WHERE);
                self.done(f);
                self.push_list(L::Where, l, r);
            }
            NodeDispatch::WherePred => {
                let for_fields = self.first(f, V::ForFields);
                let binder = self.list_of(f, L::GParams).map_or(List { start: 0, len: 0 }, |l| l.0);
                let ty = self.first(f, V::Type);
                let lifetime = self.first(f, V::Lifetime);
                let bounds = self.list_of(f, L::Bounds).map_or(List { start: 0, len: 0 }, |l| l.0);
                let cond = self.first(f, V::Skipped(BLOCK_EXPR));
                self.done(f);
                let p = match (for_fields, ty, lifetime) {
                    (Some(ff), Some(t), _) => WherePred::ForFields {
                        param: NameIdx(ff.id),
                        container: TypeId(ff.node.a),
                        subject: TypeId(t.id),
                        bounds,
                    },
                    (None, Some(t), _) => WherePred::Type { binder, ty: TypeId(t.id), bounds },
                    (None, None, Some(l)) => WherePred::Lifetime { name: NameIdx(l.id), bounds },
                    (None, None, None) => match cond {
                        Some(c) => WherePred::Const { cond: self.put_const(c.range) },
                        None => return,
                    },
                    (Some(_), None, _) => return,
                };
                self.push_node(V::Row(ROW_WHERE), p.encode(), r);
            }
            // `name = expr` or `expr`, an argument of `builtin # format_args(..)`.
            NodeDispatch::FormatArgsArg => {
                let name = self.first(f, V::Name).map(|v| NameIdx(v.id));
                let expr = self.first(f, V::Expr);
                self.done(f);
                let expr = expr.map_or_else(|| self.put_expr(Expr::Missing, r), |v| ExprId(v.id));
                self.push_node(V::Row(ROW_FMT_ARG), FmtArg { name, expr, captured: false }.encode(), r);
            }
            // Parameters.
            NodeDispatch::ParamList => self.param_list(f, r),
            NodeDispatch::Param => {
                let attrs = self.put_rows(f, ROW_ATTR);
                let pat = self.first(f, V::Pat).map(|v| PatId(v.id));
                let mut ty = self.first(f, V::Type).map(|v| TypeId(v.id));
                let variadic = self.has_tok(f, DOT3);
                let is_comptime = self.has_tok(f, COMPTIME_KW);
                // Body replay also skips the parameter type. Only the subtree
                // following the direct '=' belongs to the default.
                let default = self.vals.0.get(u32_to_usize(f.base)..).unwrap_or_default().iter()
                    .skip_while(|v| v.v != V::Tok(EQ))
                    .find(|v| matches!(v.v, V::Skipped(k) if k != DOC_COMMENT))
                    .filter(|_| f.flags & F_INVALID_DEFAULT == 0)
                    .map(|v| v.range);
                let refinement = self.first(f, V::RefinementPred);
                let view = self.extract_view(f);
                let view_mut = self.has_tok_before_view(f, MUT_KW) || self.has_tok_before_view(f, UNIQ_KW);
                self.done(f);
                if let (Some(v), Some(i)) = (view, ty.and_then(|tid| usize::try_from(tid.0).ok())) {
                    if let Some(node) = self.out.buffers.0.types.get_mut(i) {
                        if let Ok(TypeRef::Ref { mutbl, lifetime, inner, view: None }) = TypeRef::decode(*node, Lens::BUILDING) {
                            let merged_mutbl = if view_mut { Mutbl::Mut } else { mutbl };
                            *node = TypeRef::Ref { mutbl: merged_mutbl, lifetime, inner, view: Some(v) }.encode();
                        }
                    }
                }
                if let (Some(rp), Some(base)) = (refinement, ty) {
                    ty = Some(self.put_type(TypeRef::Refined { base, pred: RowIdx(rp.id) }, r));
                }
                let p = Param {
                    pat,
                    ty,
                    self_kind: SelfKind::No,
                    lifetime: None,
                    variadic,
                    attrs,
                    is_using: false,
                    using_name: None,
                    using_mut: false,
                    view,
                    flags: if is_comptime { ParamFlags::COMPTIME } else { ParamFlags::NONE },
                };
                let default = default.map(|range| self.put_const(range));
                self.push_node(V::Row(ROW_PARAM), p.encode(default), r);
            }
            NodeDispatch::UsingClause => {
                let has_empty_delim = self.has_tok(f, L_CURLY) || self.has_tok(f, L_PAREN);
                let l = self.put_rows(f, ROW_PARAM);
                self.done(f);
                let parent = self.buffers.0.frames.last().copied();
                if matches!(parent.map(|p| p.kind), Some(FN))
                    && self.mode == Mode::Body
                    && self.buffers.0.frames.len() == self.root_depth.saturating_add(1)
                {
                    self.activate(f.pending);
                } else {
                    self.buffers.0.pending.truncate(u32_to_usize(f.pending));
                }
                if l.len == 0 && has_empty_delim {
                    self.push(V::EmptyUsing, NONE, r);
                } else if l.len > 0 {
                    self.push_list(L::UsingParams, l, r);
                }
            }
            NodeDispatch::UsingParam => {
                let name_val = self.first(f, V::Name);
                let mut ty = self.first(f, V::Type).map(|v| TypeId(v.id));
                // As for explicit types, only the signature owns this path.
                if self.mode == Mode::Signature && ty.is_none() && name_val.is_some_and(|name| name.range == r)
                    && self.buffers.0.frames.last().is_some_and(|parent|
                        parent.kind == USING_CLAUSE && self.has_tok(parent, L_PAREN))
                {
                    ty = self.using_type(r);
                    if ty.is_none() { self.diag(DiagKind::Syntax, r); }
                }
                let is_mut = self.has_tok(f, MUT_KW);
                self.done(f);
                let using_name = name_val.map(|v| NameIdx(v.id));
                let pat = if self.mode == Mode::Body {
                    if let Some(nv) = name_val {
                        let nidx = NameIdx(nv.id);
                        let ann = BindAnn { by_ref: None, mutable: is_mut };
                        let p = self.put_pat(Pat::Bind { ann, name: nidx, sub: None, shadows: None, ty: None }, nv.range);
                        let hash = self.local_key(nidx);
                        self.push_pending(hash, p);
                        Some(p)
                    } else {
                        None
                    }
                } else {
                    None
                };
                let p = Param {
                    pat,
                    ty,
                    self_kind: SelfKind::No,
                    lifetime: None,
                    variadic: false,
                    attrs: List { start: 0, len: 0 },
                    is_using: true,
                    using_name,
                    using_mut: is_mut,
                    view: None,
                    flags: ParamFlags::NONE,
                };
                self.push_node(V::Row(ROW_PARAM), p.encode(None), r);
            }
            NodeDispatch::SelfParam => self.self_param(f, r),
            // Attributes.
            NodeDispatch::Attr => {
                // Attribute rows keep only the meta span, and cfg can erase them
                // entirely. Check the complete header attribute before reduction.
                if self.buffers.0.frames.last().is_some_and(|p| p.kind == FN && p.flags & F_SEEN_FN_KW == 0)
                    && self.fn_decoration(ATTR, r) == ERROR
                {
                    self.done(f);
                    self.push(V::Skipped(ERROR), NONE, r);
                    return;
                }
                self.attr(f, r);
            }
            NodeDispatch::PathMeta => self.attr_meta(f, r, AttrMeta::Path),
            NodeDispatch::KeyValueMeta => self.attr_meta(f, r, AttrMeta::KeyValue),
            NodeDispatch::TokenTreeMeta => self.attr_meta(f, r, AttrMeta::Tokens),
            NodeDispatch::UnsafeMeta => {
                for value in self.vals.0.iter_mut().skip(u32_to_usize(f.base)) {
                    if value.v == V::Row(ROW_ATTR) {
                        value.node.flags = (value.node.flags & !3) | 3;
                    }
                }
                self.keep(f.base, |v| matches!(v, V::Row(ROW_ATTR) | V::CfgFalse));
            }
            NodeDispatch::CfgMeta => {
                let p = self.first_pred(f);
                self.done(f);
                if p == CfgAnswer::No {
                    self.push(V::CfgFalse, NONE, r);
                }
            }
            NodeDispatch::CfgAttrMeta => {
                let p = self.first_pred(f);
                if p == CfgAnswer::No {
                    self.done(f);
                } else {
                    self.keep(f.base, |v| matches!(v, V::Row(ROW_ATTR) | V::CfgFalse));
                }
            }
            NodeDispatch::CfgAtom => self.cfg_atom(f, r),
            NodeDispatch::CfgComposite => self.cfg_composite(f, r),
            NodeDispatch::Visibility => {
                // Check the exact spelling before any raw-identifier normalization.
                // In particular `pub(in pkg)` is an ordinary restricted path.
                let path = self.first(f, V::Path);
                let package = (!self.extensions.is_none() || f.flags & F_MARKED_VIS != 0)
                    && !self.has_tok(f, IN_KW)
                    && self.has_tok(f, L_PAREN) && self.has_tok(f, SyntaxKind::R_PAREN)
                    && path.is_some_and(|p| p.range.get(self.text()) == Some("pkg"));
                let vis = match path {
                    None if self.has_tok(f, L_PAREN) => Vis::Private,
                    None => Vis::Pub,
                    Some(_) if package => Vis::Crate,
                    Some(p) if self.has_tok(f, IN_KW) => Vis::In(PathIdx(p.id)),
                    Some(p) => match self.single_segment(PathIdx(p.id)).map(|s| s.kind) {
                        Some(SegKind::Crate) => Vis::Crate,
                        Some(SegKind::SelfMod) => Vis::SelfMod,
                        Some(SegKind::Super) => Vis::Super,
                        Some(SegKind::Ident | SegKind::SelfTy | SegKind::DollarCrate | SegKind::Anchor)
                        | None => Vis::In(PathIdx(p.id)),
                    },
                };
                self.done(f);
                let mut node = Node::of(0);
                (node.flags, node.a) = vis.encode(package);
                self.push_node(V::Vis, node, r);
            }
            // Fields, variants, associated items.
            NodeDispatch::FieldList => {
                let l = self.put_rows(f, ROW_FIELD);
                self.done(f);
                let shape = if f.kind == RECORD_FIELD_LIST { Shape::Record } else { Shape::Tuple };
                self.push_list(L::Fields(shape), l, r);
            }
            NodeDispatch::Field => {
                let attrs = self.put_rows(f, ROW_ATTR);
                let (vis, package) = self.vis_of(f);
                let name = self.first(f, V::Name).map(|v| NameIdx(v.id));
                let ty = self.first(f, V::Type);
                let omitted = f.kind == RECORD_FIELD && self.has_tok(f, MINUS) && ty.is_none();
                // The default is the node after `=`, skipped; a doc comment is skipped too and is
                // no anonymous constant.
                let default = self.kid(f, 0, |v| matches!(v, V::Skipped(k) if k != DOC_COMMENT));
                self.done(f);
                let ty = ty.map_or_else(|| self.put_type(TypeRef::Error, r), |v| TypeId(v.id));
                let default = default.map(|d| self.put_const(d.range));
                let field = Field { name, vis, ty, attrs, default, omitted };
                self.push_node(V::Row(ROW_FIELD), field.encode(package), r);
            }
            NodeDispatch::VariantList => {
                let l = self.put_rows(f, ROW_VARIANT);
                self.done(f);
                self.push_list(L::Variants, l, r);
            }
            NodeDispatch::Variant => {
                let attrs = self.put_rows(f, ROW_ATTR);
                let name = self.first(f, V::Name);
                let (fields, shape) = self.vals.0.get(u32_to_usize(f.base)..).unwrap_or_default().iter().find_map(|v| {
                    let V::List(L::Fields(shape)) = v.v else { return None };
                    Some((List { start: v.id, len: v.node.a }, shape))
                }).unwrap_or((List { start: 0, len: 0 }, Shape::Unit));
                let disc = self.kid(f, 0, |v| matches!(v, V::Skipped(k) if k != DOC_COMMENT));
                self.done(f);
                let discriminant = disc.map(|d| self.put_const(d.range));
                if let Some(name) = name {
                    let v = Variant { name: NameIdx(name.id), shape, fields, discriminant, attrs };
                    self.push_node(V::Row(ROW_VARIANT), v.encode(), r);
                }
            }
            NodeDispatch::AssocItemList => {
                let start = idx(self.out.buffers.0.rows.len());
                let count = self.count(f, |v| matches!(v, V::Skipped(_)));
                with alloc = self.alloc {
                    self.out.buffers.0.rows.reserve(count);
                    self.out.buffers.0.row_ranges.reserve(count);
                }
                for i in u32_to_usize(f.base)..self.vals.0.len() {
                    let Some(&v) = self.vals.0.get(i) else { break };
                    let V::Skipped(kind) = v.v else { continue };
                    let n = v.node;
                    let name = (n.a != NONE).then(|| self.name(Range::new(n.a, n.b)));
                    // Its range only in the side column: an edit of its body leaves the
                    // trait's or impl's rows equal.
                    let item = LocalItem { syntax: u16::from(kind), name, range: BodyRange::building(Range::new(0, 0)), scope: None };
                    self.put_row(item.encode(ROW_ASSOC), v.range);
                }
                self.done(f);
                self.push_list(L::Items, List { start, len: idx(count) }, r);
            }
            NodeDispatch::MachineTransition => {
                let attrs = self.put_rows(f, ROW_ATTR);
                let event = self.first(f, V::Name);
                let target = self.kid(f, 0, |v| matches!(v, V::NameRef(_)));
                let has_guard = self.has_tok(f, IF_KW);
                // A guard can itself be a block. Only a block after the target
                // is the transition's action.
                let has_body = self.vals.0.get(u32_to_usize(f.base)..).unwrap_or_default().iter()
                    .skip_while(|v| !matches!(v.v, V::NameRef(_)))
                    .any(|v| v.v == V::Skipped(BLOCK_EXPR));
                self.done(f);
                if let (Some(event), Some(target)) = (event, target) {
                    let tr = MachineTransition {
                        event: NameIdx(event.id),
                        target: NameIdx(target.id),
                        attrs,
                        has_guard,
                        has_body,
                    };
                    self.push_node(V::Row(ROW_MACHINE_TRANSITION), tr.encode(), r);
                }
            }
            NodeDispatch::MachineState => {
                let attrs = self.put_rows(f, ROW_ATTR);
                let name = self.first(f, V::Name);
                let transitions = self.put_rows(f, ROW_MACHINE_TRANSITION);
                let is_terminal = self.has_tok(f, SEMICOLON) || transitions.len == 0;
                self.done(f);
                if let Some(name) = name {
                    let st = MachineState { name: NameIdx(name.id), transitions, attrs, is_terminal };
                    self.push_node(V::Row(ROW_MACHINE_STATE), st.encode(), r);
                }
            }
            // Statements and blocks.
            NodeDispatch::StmtList => self.stmt_list(f, r),
            NodeDispatch::BlockExpr => self.block(f, r),
            NodeDispatch::TryBlockModifier => {
                self.done(f);
                self.set_frame_flags(F_TRY);
            }
            NodeDispatch::Label => {
                let l = self.first(f, V::Lifetime);
                self.done(f);
                if let Some(l) = l {
                    let hash = self.local_key(NameIdx(l.id));
                    match self.parent_kind().map_or(ScopeNode::Other, scope_node) {
                        ScopeNode::Loop => {
                            if let Some(e) = self.buffers.0.entries.last_mut() {
                                e.label = hash;
                            }
                        }
                        ScopeNode::For => {
                            if let Some(top) = self.buffers.0.frames.last_mut() {
                                top.aux = l.id;
                            }
                        }
                        ScopeNode::Block => {
                            self.push_entry(Jk::Block, hash);
                            self.set_frame_flags(F_LOOP);
                        }
                        ScopeNode::Arm | ScopeNode::If | ScopeNode::Array | ScopeNode::With
                        | ScopeNode::Statements | ScopeNode::Spec | ScopeNode::Closure | ScopeNode::Function
                        | ScopeNode::Other => {}
                    }
                }
            }
            NodeDispatch::LetStmt => {
                let pat = self.first(f, V::Pat).map(|v| PatId(v.id));
                let ty = self.first(f, V::Type).map(|v| TypeId(v.id));
                let init = self.first(f, V::Expr).map(|v| ExprId(v.id));
                let else_ = self.first(f, V::Else).map(|v| ExprId(v.id));
                // `super let` (parser grammar/expressions.rs `let_stmt` eats the `super` as a
                // token of this node): kept as a bit of the row (super_let.rs).
                let is_super = self.has_tok(f, SUPER_KW);
                let is_ghost = self.has_tok(f, GHOST_KW);
                self.done(f);
                let pat = pat.unwrap_or_else(|| self.put_pat(Pat::Missing, r));
                let s = self.put_stmt(Stmt::Let { pat, ty, init, else_ });
                let Some(row) = self.out.buffers.0.stmts.get_mut(u32_to_usize(s.0)) else { self.parse_error(); return };
                if is_super {
                    row.flags |= crate::body::super_let::LET_SUPER;
                }
                if is_ghost {
                    row.flags |= crate::body::super_let::LET_GHOST;
                }
                self.activate(f.pending);
                self.push(V::Stmt, s.0, r);
            }
            NodeDispatch::RegionStmt => {
                let pat = self.first(f, V::Pat).map(|v| PatId(v.id));
                let ty = self.first(f, V::Type).map(|v| TypeId(v.id));
                let init = self.first(f, V::Expr).map(|v| ExprId(v.id));
                self.done(f);
                let pat = pat.unwrap_or_else(|| self.put_pat(Pat::Missing, r));
                let s = self.put_stmt(Stmt::Let { pat, ty, init, else_: None });
                if let Some(row) = self.out.buffers.0.stmts.get_mut(u32_to_usize(s.0)) {
                    row.flags |= crate::body::super_let::LET_REGION;
                }
                self.activate(f.pending);
                self.push(V::Stmt, s.0, r);
            }
            NodeDispatch::WithBinding => {
                let name_val = self.first(f, V::Name);
                let init = self.first(f, V::Expr).map(|v| ExprId(v.id));
                let is_mut = self.has_tok(f, MUT_KW);
                self.done(f);
                let pat = if let Some(nv) = name_val {
                    let nidx = NameIdx(nv.id);
                    let ann = BindAnn { by_ref: None, mutable: is_mut };
                    let p = self.put_pat(Pat::Bind { ann, name: nidx, sub: None, shadows: None, ty: None }, nv.range);
                    let hash = self.local_key(nidx);
                    self.push_pending(hash, p);
                    p
                } else {
                    self.put_pat(Pat::Missing, r)
                };
                let s = self.put_stmt(Stmt::Let { pat, ty: None, init, else_: None });
                if let Some(row) = self.out.buffers.0.stmts.get_mut(u32_to_usize(s.0)) {
                    row.flags |= crate::body::super_let::LET_WITH;
                }
                self.push(V::Stmt, s.0, r);
            }
            NodeDispatch::WithExpr => {
                let scope = ScopeId(self.buffers.0.scopes.last().copied().unwrap_or(0));
                // This scope holds the binding initializers and has no opening brace.
                // The child STMT_LIST records the source block's own brace and items.
                let mut ids = crate::scratch::vector::<u32>(alloc);
                let mut tail = None;
                for v in self.vals.0.get(u32_to_usize(f.base)..).unwrap_or_default() {
                    match v.v {
                        V::Stmt => ids.push(v.id),
                        V::Expr => tail = Some(ExprId(v.id)),
                        V::Tok(_) | V::Pat | V::Type | V::Name | V::NameRef(_) | V::Lifetime | V::Lit | V::Seg
                        | V::Path | V::Row(_) | V::List(_) | V::Skipped(_) | V::CfgFalse | V::Pred(_) | V::CfgStr
                        | V::CfgBad | V::Ret | V::Abi | V::Vis | V::Else | V::Guard | V::StmtList | V::ForFields
                        | V::RetPat | V::SpecRequires | V::SpecEnsures | V::SpecDecreases | V::SpecRecommends
                        | V::EmptyUsing | V::EffectRow | V::RefinementPred => {}
                    }
                }
                self.done(f);
                let stmts = self.put_ids_of(&ids);
                let e = self.put_expr(Expr::Block { stmts, tail, scope, kind: BlockKind::Plain }, r);
                if let Some(row) = self.out.buffers.0.exprs.get_mut(u32_to_usize(e.0)) {
                    row.flags |= crate::body::super_let::BLOCK_WITH;
                }
                self.push(V::Expr, e.0, r);
            }
            NodeDispatch::LetElse => {
                let e = self.first(f, V::Expr);
                self.done(f);
                if let Some(e) = e {
                    self.push(V::Else, e.id, r);
                }
            }
            NodeDispatch::ExprStmt
                if self.vals.0.get(u32_to_usize(f.base)..).unwrap_or_default()
                    .iter()
                    .any(|v| v.v == V::Stmt || matches!(v.v, V::Skipped(k) if is_item(k)))
                    || self.count(f, |v| v == V::Expr) > 1 =>
            {
                // A macro call's statements, lowered in place: they stay the block's, and a
                // last expression is a statement of its own when a `;` follows the call.
                // (More than one expression: an expansion of block-like statements, each left
                // a `V::Expr` by the arm below; `stmt_list` decides which one is the tail.)
                let semi = self.has_tok(f, SEMICOLON);
                let last = self.vals.0.get(u32_to_usize(f.base)..).unwrap_or_default().iter().rposition(|v| v.v == V::Expr);
                if let (true, Some(at)) = (semi, last) {
                    let Some(at) = u32_to_usize(f.base).checked_add(at) else { return };
                    let Some(&v) = self.vals.0.get(at) else { return };
                    let s = self.put_stmt(Stmt::Expr { expr: ExprId(v.id), semi: true });
                    let Some(slot) = self.vals.0.get_mut(at) else { return };
                    *slot = Val { v: V::Stmt, id: s.0, ..v };
                }
            }
            NodeDispatch::ExprStmt => {
                let stmt_cost = self.loop_cost_attr(f);
                let e = self.first(f, V::Expr);
                let semi = self.has_tok(f, SEMICOLON);
                self.done(f);
                if let Some(e) = e {
                    if let Some(cost) = stmt_cost {
                        self.apply_stmt_loop_cost(ExprId(e.id), cost);
                    }
                    if semi {
                        let s = self.put_stmt(Stmt::Expr { expr: ExprId(e.id), semi: true });
                        self.push(V::Stmt, s.0, r);
                    } else {
                        // A block-like expression with no `;` (the parser's EXPR_STMT for one
                        // that is not followed by `}`) is not yet a statement: whether it is the
                        // block's final operand is known only after cfg stripping, when a later
                        // `#[cfg(..)]`-false statement has left nothing (the Reference,
                        // "Conditional compilation": "If any predicate is false, the form is
                        // removed from the source code"). `stmt_list` makes the last expression
                        // with nothing after it the tail and every other one a
                        // `Stmt::Expr { semi: false }`.
                        with alloc = self.scratch { self.vals.0.push(e) };
                    }
                }
            }
            NodeDispatch::MatchGuard => {
                let e = self.first(f, V::Expr);
                self.done(f);
                // A recovered `if =>` must never become an unconditional arm.
                let guard = e.map_or_else(|| self.put_expr(Expr::Missing, r), |e| ExprId(e.id));
                self.push(V::Guard, guard.0, r);
            }
            // `asm!`'s parts, each packed into one value its `ASM_EXPR` reads (`asm.rs`).
            NodeDispatch::AsmOperandNamed => self.asm_part(f, r, super::asm::AsmPart::Operand),
            NodeDispatch::AsmClobberAbi => self.asm_part(f, r, super::asm::AsmPart::ClobberAbi),
            NodeDispatch::AsmOptions => self.asm_part(f, r, super::asm::AsmPart::Options),
            NodeDispatch::MacroCall => self.macro_call(f, r),
            NodeDispatch::Expr(node) => self.expression(f, r, node),
            NodeDispatch::Pat(node) => self.pattern(f, r, node),
            // A transparent node leaves its children for the parent.
            NodeDispatch::Transparent => {}
        }
    }

    fn expression(&mut self, f: &Frame, r: Range, node: ExprNode) using alloc: Alloc<'_> {
        let e = match node {
            ExprNode::PathExpr => {
                let p = self.first(f, V::Path);
                let name = self.kid(f, 0, |v| matches!(v, V::NameRef(_)));
                self.done(f);
                match (p, name) {
                    (Some(p), _) => self.path_expr(PathIdx(p.id)),
                    (None, Some(n)) => Expr::InferredVariant {
                        name: NameIdx(n.id),
                        fields: None,
                        base: StructBase::None,
                    },
                    (None, None) => Expr::Missing,
                }
            }
            ExprNode::ParenExpr => {
                let e = self.first(f, V::Expr);
                self.done(f);
                if let Some(ConditionOperand::Deferred(index)) = e.map(Val::operand) {
                    self.defer_condition(Condition::Paren(index), r);
                    return;
                }
                e.map_or(Expr::Missing, |e| Expr::Paren(ExprId(e.id)))
            }
            ExprNode::TupleExpr => {
                let l = self.put_ids(f, V::Expr);
                self.done(f);
                Expr::Tuple { elems: l }
            }
            ExprNode::ArrayExpr => {
                if self.has_tok(f, SEMICOLON) {
                    let elem = self.kid(f, 0, |v| v == V::Expr);
                    let len = self.kid(f, 1, |v| v == V::Expr);
                    self.done(f);
                    match (elem, len) {
                        (Some(a), Some(b)) => Expr::Repeat { elem: ExprId(a.id), len: ExprId(b.id) },
                        (None, _) | (Some(_), None) => Expr::Missing,
                    }
                } else {
                    let l = self.put_ids(f, V::Expr);
                    self.done(f);
                    Expr::Array { elems: l }
                }
            }
            ExprNode::ArgList => {
                let start = idx(self.out.buffers.0.ids.len());
                let mut labels = crate::scratch::vector::<(Node, Range)>(alloc);
                // Only surviving arguments advance the index. A cfg-disabled field
                // leaves no value, and a field without an expression leaves no row.
                for i in u32_to_usize(f.base)..self.vals.0.len() {
                    let Some(&v) = self.vals.0.get(i) else { break };
                    if v.v == V::Expr {
                        with alloc = self.alloc { self.out.buffers.0.ids.push(v.id) };
                    } else if v.v == V::Row(ROW_FIELD_INIT) {
                        match FieldInit::decode(v.node) {
                            Ok(init) => {
                                let arg_index = idx(self.out.buffers.0.ids.len()).saturating_sub(start);
                                labels.push((CallArgLabel { arg_index, name: init.name }.encode(), v.range));
                                with alloc = self.alloc { self.out.buffers.0.ids.push(init.expr.0) };
                            }
                            Err(_) => self.parse_error(),
                        }
                    }
                }
                let l = List { start, len: idx(self.out.buffers.0.ids.len()).saturating_sub(start) };
                if !labels.is_empty() {
                    let rows = self.put_rows_of(&labels);
                    // A labelled list always appends at least one id, so keys strictly increase.
                    with alloc = self.alloc { self.out.buffers.0.call_arg_labels.push((start, rows)) };
                }
                self.done(f);
                self.push_list(L::Exprs, l, r);
                return;
            }
            ExprNode::CallExpr => {
                let callee = self.first(f, V::Expr);
                let args = self.list_of(f, L::Exprs).map_or(List { start: 0, len: 0 }, |l| l.0);
                self.done(f);
                callee.map_or(Expr::Missing, |c| Expr::Call { callee: ExprId(c.id), args })
            }
            ExprNode::MethodCallExpr => {
                let receiver = self.first(f, V::Expr);
                let name = self.kid(f, 0, |v| matches!(v, V::NameRef(_)));
                let gargs = self.list_of(f, L::GArgs);
                let args = self.list_of(f, L::Exprs).map_or(List { start: 0, len: 0 }, |l| l.0);
                self.done(f);
                match (receiver, name) {
                    (Some(recv), Some(name)) => {
                        let m = MethodCall {
                            receiver: ExprId(recv.id),
                            name: NameIdx(name.id),
                            generic_args: gargs.map_or(List { start: 0, len: 0 }, |g| g.0),
                            has_args: gargs.is_some(),
                            args,
                        };
                        let row = self.put_row(m.encode(), r);
                        Expr::MethodCall { row, scope: self.scope() }
                    }
                    (None, _) | (Some(_), None) => Expr::Missing,
                }
            }
            ExprNode::FieldExpr => {
                let base = self.first(f, V::Expr);
                let name = self.kid(f, 0, |v| matches!(v, V::NameRef(_)));
                self.done(f);
                match (base, name) {
                    (Some(b), Some(n)) if n.v == V::NameRef(INT_NUMBER) => {
                        let Some(&at) = self.out.buffers.0.name_ranges.get(u32_to_usize(n.id)) else { self.parse_error(); return };
                        match at.get(self.text()).unwrap_or("").parse::<u32>() {
                            Ok(index) => Expr::TupleField { base: ExprId(b.id), index },
                            // A tuple index that is no plain decimal `u32` (a suffix as in
                            // `t.0u8`, a radix prefix, past `u32::MAX`): no field of any tuple.
                            // A diagnostic at the index, never a hole with nothing said.
                            Err(_) => {
                                self.diag(DiagKind::Syntax, at);
                                Expr::Missing
                            }
                        }
                    }
                    (Some(b), Some(n)) => Expr::Field { base: ExprId(b.id), name: NameIdx(n.id) },
                    (None, _) | (Some(_), None) => Expr::Missing,
                }
            }
            ExprNode::IndexExpr => {
                let reflected = self.has_tok(f, DOT);
                let a = self.kid(f, 0, |v| v == V::Expr);
                let b = self.kid(f, 1, |v| v == V::Expr);
                self.done(f);
                match (a, b) {
                    (Some(a), Some(b)) if reflected => {
                        Expr::ReflectedField { base: ExprId(a.id), field: ExprId(b.id) }
                    }
                    (Some(a), Some(b)) => Expr::Index { base: ExprId(a.id), index: ExprId(b.id) },
                    (None, _) | (Some(_), None) => Expr::Missing,
                }
            }
            ExprNode::PrefixExpr => {
                let op = self.kid(f, 0, |v| matches!(v, V::Tok(_)));
                let e = self.first(f, V::Expr);
                self.done(f);
                let op = match op.and_then(Val::token) {
                    Some(MINUS) => UnOp::Neg,
                    Some(BANG) => UnOp::Not,
                    Some(_) | None => UnOp::Deref,
                };
                e.map_or(Expr::Missing, |e| Expr::Unary { op, operand: ExprId(e.id) })
            }
            ExprNode::RefExpr => {
                let raw = self.has_tok(f, RAW_KW);
                let is_out = self.has_tok(f, OUT_KW);
                let mutbl = if self.has_tok(f, MUT_KW) || self.has_tok(f, UNIQ_KW) { Mutbl::Mut } else { Mutbl::Not };
                let e = self.first(f, V::Expr);
                self.done(f);
                e.map_or(Expr::Missing, |e| {
                    if is_out && !raw {
                        Expr::OutRef { operand: ExprId(e.id) }
                    } else {
                        Expr::Ref { mutbl, raw, operand: ExprId(e.id) }
                    }
                })
            }
            ExprNode::BinExpr => {
                if f.flags & F_CONDITION != 0 && self.has_tok(f, AMP2) {
                    let lhs = self.first(f, V::Expr);
                    let rhs = self.kid(f, 1, |v| v == V::Expr);
                    if let (Some(lhs), Some(rhs)) = (lhs, rhs) {
                        if lhs.id == NONE || rhs.id == NONE {
                            self.done(f);
                            self.defer_condition(Condition::And(lhs.operand(), rhs.operand()), r);
                            return;
                        }
                    }
                }
                self.binary(f, r)
            }
            ExprNode::CastExpr => {
                let e = self.first(f, V::Expr);
                let t = self.first(f, V::Type);
                self.done(f);
                match (e, t) {
                    (Some(e), Some(t)) => Expr::Cast { operand: ExprId(e.id), ty: TypeId(t.id) },
                    (None, _) | (Some(_), None) => Expr::Missing,
                }
            }
            ExprNode::RangeExpr => {
                let base = u32_to_usize(f.base);
                let op = self.vals.0.get(base..).unwrap_or_default().iter().position(|v| matches!(v.v, V::Tok(DOT2 | DOT2EQ | DOT3)));
                let inclusive = self.has_tok(f, DOT2EQ) || self.has_tok(f, DOT3);
                let mut lo = None;
                let mut hi = None;
                for (i, v) in self.vals.0.get(base..).unwrap_or_default().iter().enumerate() {
                    if v.v == V::Expr {
                        if op.is_some_and(|op| i < op) {
                            lo = Some(ExprId(v.id));
                        } else {
                            hi = Some(ExprId(v.id));
                        }
                    }
                }
                self.done(f);
                let e = self.range_expr(lo, hi, inclusive, r);
                self.push(V::Expr, e.0, r);
                return;
            }
            ExprNode::RecordExpr => {
                // A leading dot disambiguates anonymous record syntax (`.{ .. }`) and inferred
                // enum struct variants (`.Variant { .. }`) from nominal struct literals.
                let path = self.first(f, V::Path);
                let name = self.kid(f, 0, |v| matches!(v, V::NameRef(_)));
                let fields = self.first(f, V::List(L::Inits));
                self.done(f);
                let decode_base = |l: Val| match l.node.b {
                    1 => StructBase::Expr(ExprId(l.node.c)),
                    2 => StructBase::Defaults,
                    3 => StructBase::Spreads(List { start: l.node.c, len: l.node.d }),
                    _ => StructBase::None,
                };
                match (path, name, fields) {
                    (Some(p), _, Some(l)) => {
                        let base = decode_base(l);
                        Expr::Struct { path: PathIdx(p.id), fields: List { start: l.id, len: l.node.a }, base }
                    }
                    (None, Some(n), Some(l)) => {
                        let base = decode_base(l);
                        Expr::InferredVariant {
                            name: NameIdx(n.id),
                            fields: Some(List { start: l.id, len: l.node.a }),
                            base,
                        }
                    }
                    (None, None, Some(l)) => {
                        let base = decode_base(l);
                        Expr::Record { fields: List { start: l.id, len: l.node.a }, base }
                    }
                    (_, _, None) => Expr::Missing,
                }
            }
            ExprNode::RecordExprFieldList => {
                let l = self.put_rows(f, ROW_FIELD_INIT);
                let mut had_bare_dots = false;
                let base_start = idx(self.out.buffers.0.ids.len());
                let vals_len = self.vals.0.len();
                let mut i = usize::try_from(f.base).unwrap_or(vals_len);
                let mut first_spread: Option<u32> = None;
                let mut spread_count: u32 = 0;
                while i < vals_len {
                    if self.vals.0.get(i).is_some_and(|v| v.v == V::Tok(DOT2)) {
                        let mut found = None;
                        let mut j = i + 1;
                        while let Some(value) = self.vals.0.get(j) {
                            match value.v {
                                V::Expr => {
                                    found = Some(value.id);
                                    i = j;
                                    break;
                                }
                                V::Tok(COMMA | R_CURLY | DOT2) | V::Row(ROW_FIELD_INIT) => break,
                                V::Tok(_) | V::Pat | V::Type | V::Stmt | V::Name | V::NameRef(_) | V::Lifetime
                                | V::Lit | V::Seg | V::Path | V::Row(_) | V::List(_) | V::Skipped(_) | V::CfgFalse
                                | V::Pred(_) | V::CfgStr | V::CfgBad | V::Ret | V::Abi | V::Vis | V::Else
                                | V::Guard | V::StmtList | V::ForFields | V::RetPat | V::SpecRequires
                                | V::SpecEnsures | V::SpecDecreases | V::SpecRecommends | V::EmptyUsing
                                | V::EffectRow | V::RefinementPred => j += 1,
                            }
                        }
                        match found {
                            Some(id) => {
                                if spread_count == 0 {
                                    first_spread = Some(id);
                                } else {
                                    if let (1, Some(first_id)) = (spread_count, first_spread) {
                                        with alloc = self.alloc { self.out.buffers.0.ids.push(first_id) };
                                    }
                                    with alloc = self.alloc { self.out.buffers.0.ids.push(id) };
                                }
                                spread_count = spread_count.saturating_add(1);
                            }
                            None => had_bare_dots = true,
                        }
                    }
                    i += 1;
                }
                self.done(f);
                if had_bare_dots && spread_count > 0 {
                    self.diag(DiagKind::Syntax, r);
                }
                let mut node = Node::of(0);
                node.a = l.len;
                (node.b, node.c, node.d) = if spread_count >= 2 {
                    (3, base_start, spread_count)
                } else if let Some(first_id) = first_spread {
                    (1, first_id, 0)
                } else if had_bare_dots {
                    (2, NONE, 0)
                } else {
                    (0, NONE, 0)
                };
                with alloc = self.scratch { self.vals.0.push(Val { v: V::List(L::Inits), id: l.start, node, range: r }) };
                return;
            }
            ExprNode::RecordExprField => {
                let name = self.kid(f, 0, |v| matches!(v, V::NameRef(_)));
                let e = self.first(f, V::Expr);
                self.done(f);
                let Some(e) = e else { return };
                let (name, shorthand) = match name {
                    Some(n) => (NameIdx(n.id), false),
                    None => (self.name(e.range), true),
                };
                let init = FieldInit { name, expr: ExprId(e.id), shorthand };
                self.push_node(V::Row(ROW_FIELD_INIT), init.encode(), r);
                return;
            }
            ExprNode::IfExpr => {
                let c = self.kid(f, 0, |v| v == V::Expr);
                let t = self.kid(f, 1, |v| v == V::Expr);
                let e = self.kid(f, 2, |v| v == V::Expr);
                self.done(f);
                match (c, t) {
                    (Some(c), Some(t)) => {
                        Expr::If { cond: ExprId(c.id), then: ExprId(t.id), else_: e.map(|e| ExprId(e.id)) }
                    }
                    (None, _) | (Some(_), None) => Expr::Missing,
                }
            }
            ExprNode::LetExpr => {
                let p = self.first(f, V::Pat);
                let e = self.first(f, V::Expr);
                let is_pattern = self.has_tok(f, SyntaxKind::IS_KW);
                self.done(f);
                if let (Some(p), Some(e)) = (p, e) {
                    if is_pattern {
                        let (pat, init) = (PatId(p.id), ExprId(e.id));
                        if f.flags & F_DEFERRED != 0 {
                            self.defer_condition(Condition::Is { pat, init }, r);
                        } else {
                            let positive = f.flags & F_CONDITION != 0;
                            if positive {
                                self.activate(f.pending);
                            }
                            let id = self.put_is(pat, init, r, positive);
                            self.push(V::Expr, id.0, r);
                        }
                        return;
                    }
                    self.activate(f.pending);
                    Expr::Let { pat: PatId(p.id), init: ExprId(e.id) }
                } else {
                    Expr::Missing
                }
            }
            ExprNode::MatchExpr => {
                // Prefix, dot and pipe matches have the same two semantic children.
                // A missing arm list after parser recovery is distinct from written `{}`.
                let scrutinee = self.first(f, V::Expr);
                let arms = self.list_of(f, L::Arms);
                self.done(f);
                match (scrutinee, arms) {
                    (Some(s), Some((arms, _))) => Expr::Match { scrutinee: ExprId(s.id), arms, source: MatchSource::Normal },
                    (None, _) | (Some(_), None) => Expr::Missing,
                }
            }
            ExprNode::MatchArmList => {
                let l = self.put_rows(f, ROW_ARM);
                self.done(f);
                self.push_list(L::Arms, l, r);
                return;
            }
            ExprNode::MatchArm => {
                let p = self.first(f, V::Pat);
                let g = self.first(f, V::Guard).map(|v| ExprId(v.id));
                let b = self.first(f, V::Expr);
                self.done(f);
                // Keep incomplete arms distinct from a written empty match.
                let pat = p.map_or_else(|| self.put_pat(Pat::Missing, r), |p| PatId(p.id));
                let body = b.map_or_else(|| self.put_expr(Expr::Missing, r), |b| ExprId(b.id));
                self.push_node(V::Row(ROW_ARM), Arm { pat, guard: g, body }.encode(), r);
                return;
            }
            ExprNode::LoopExpr => {
                let cost = self.loop_cost_attr(f).unwrap_or(LoopCost::Normal);
                let b = self.first(f, V::Expr);
                self.done(f);
                let body = b.map_or_else(|| self.put_expr(Expr::Missing, r), |b| ExprId(b.id));
                let e = self.put_expr(Expr::Loop { body, source: LoopSource::Loop, cost }, r);
                self.loop_target = e.0;
                self.push(V::Expr, e.0, r);
                return;
            }
            ExprNode::WhileExpr => {
                let cost = self.loop_cost_attr(f).unwrap_or(LoopCost::Normal);
                let cond = self.kid(f, 0, |v| v == V::Expr).map(|v| ExprId(v.id));
                let body = self.kid(f, 1, |v| v == V::Expr).map(|v| ExprId(v.id));
                self.done(f);
                let cond = cond.unwrap_or_else(|| self.put_expr(Expr::Missing, r));
                let body = body.unwrap_or_else(|| self.put_expr(Expr::Missing, r));
                let e = self.while_loop(cond, body, cost, r);
                self.loop_target = e.0;
                self.push(V::Expr, e.0, r);
                return;
            }
            ExprNode::ForExpr => {
                let cost = self.loop_cost_attr(f).unwrap_or(LoopCost::Normal);
                let pat = self.first(f, V::Pat).map(|v| PatId(v.id));
                let head = self.kid(f, 0, |v| v == V::Expr).map(|v| ExprId(v.id));
                let body = self.kid(f, 1, |v| v == V::Expr).map(|v| ExprId(v.id));
                self.done(f);
                let pat = pat.unwrap_or_else(|| self.put_pat(Pat::Missing, r));
                let head = head.unwrap_or_else(|| self.put_expr(Expr::Missing, r));
                let body = body.unwrap_or_else(|| self.put_expr(Expr::Missing, r));
                if f.flags & F_INLINE != 0 {
                    let e = self.put_expr(Expr::InlineFor { pat, iter: head, body }, r);
                    self.push(V::Expr, e.0, r);
                    return;
                }
                let e = self.for_loop(pat, head, body, cost, r);
                if f.flags & F_LOOP != 0 {
                    self.loop_target = e.inner_loop.0;
                }
                self.push(V::Expr, e.outer.0, r);
                return;
            }
            ExprNode::BreakExpr | ExprNode::ContinueExpr => {
                let label = self.first(f, V::Lifetime).map(|l| NameIdx(l.id));
                let value = self.first(f, V::Expr).map(|v| ExprId(v.id));
                self.done(f);
                let want_loop = node == ExprNode::ContinueExpr;
                let found = match label {
                    Some(name) => self.find_label(name, want_loop),
                    None => self.find_entry(0, want_loop, usize::MAX),
                };
                let (outer, jump) = match found {
                    Ok(entry) => {
                        let Some(target) = self.buffers.0.entries.get(entry) else { self.parse_error(); return };
                        let target_depth = target.scope_depth;
                        let mut exited = crate::scratch::vector::<PatId>(alloc);
                        for &(d, pat) in self.buffers.0.errdefers.iter().rev() {
                            if pat.0 == NONE || d <= target_depth {
                                break;
                            }
                            exited.push(pat);
                        }
                        if exited.is_empty() {
                            let j = if want_loop {
                                self.put_expr(Expr::Continue { target: None }, r)
                            } else {
                                self.put_expr(Expr::Break { value, target: None }, r)
                            };
                            (j, j)
                        } else {
                            self.errdefer_wrap_jump(want_loop, value, exited.as_slice(), r)
                        }
                    }
                    Err(_) => {
                        let j = if want_loop {
                            self.put_expr(Expr::Continue { target: None }, r)
                        } else {
                            self.put_expr(Expr::Break { value, target: None }, r)
                        };
                        (j, j)
                    }
                };
                match found {
                    Ok(entry) => self.add_jump(entry, jump),
                    Err(kind) => self.diag(kind, r),
                }
                self.push(V::Expr, outer.0, r);
                return;
            }
            ExprNode::ReturnExpr => {
                let v = self.first(f, V::Expr).map(|v| ExprId(v.id));
                self.done(f);
                let mut active = crate::scratch::vector::<PatId>(alloc);
                for &(_, pat) in self.buffers.0.errdefers.iter().rev() {
                    if pat.0 == NONE {
                        break;
                    }
                    active.push(pat);
                }
                if active.is_empty() {
                    Expr::Return { value: v }
                } else {
                    self.errdefer_wrap_return(v, active.as_slice(), r)
                }
            }
            ExprNode::BecomeExpr => {
                let v = self.first(f, V::Expr);
                self.done(f);
                v.map_or(Expr::Missing, |v| Expr::Become { value: ExprId(v.id) })
            }
            ExprNode::YieldExpr => {
                let v = self.first(f, V::Expr).map(|v| ExprId(v.id));
                self.done(f);
                if !self.in_coroutine() {
                    self.diag(DiagKind::YieldOutsideCoroutine, r);
                }
                Expr::Yield { value: v }
            }
            ExprNode::TryExpr => {
                let e = self.first(f, V::Expr);
                self.done(f);
                let e = e.map_or_else(|| self.put_expr(Expr::Missing, r), |e| ExprId(e.id));
                let e = self.try_op(e, r);
                self.push(V::Expr, e.0, r);
                return;
            }
            ExprNode::AwaitExpr => {
                let e = self.first(f, V::Expr);
                self.done(f);
                let e = e.map_or_else(|| self.put_expr(Expr::Missing, r), |e| ExprId(e.id));
                let e = self.await_op(e, r);
                self.push(V::Expr, e.0, r);
                return;
            }
            ExprNode::DoExpr => {
                let e = self.first(f, V::Expr);
                self.done(f);
                let e = e.map_or_else(|| self.put_expr(Expr::Missing, r), |e| ExprId(e.id));
                let e = self.do_op(e, r);
                self.push(V::Expr, e.0, r);
                return;
            }
            ExprNode::DeferExpr => {
                let e = self.first(f, V::Expr);
                self.done(f);
                let e = e.map_or_else(|| self.put_expr(Expr::Missing, r), |e| ExprId(e.id));
                let e = self.defer_op(e, r);
                self.push(V::Expr, e.0, r);
                return;
            }
            ExprNode::ErrdeferExpr => {
                let e = self.first(f, V::Expr);
                self.done(f);
                if !matches!(self.parent_kind(), Some(EXPR_STMT | STMT_LIST)) {
                    self.diag(DiagKind::Syntax, r);
                    let m = self.put_expr(Expr::Missing, r);
                    self.push(V::Expr, m.0, r);
                    return;
                }
                let body = e.map_or_else(|| self.put_expr(Expr::Missing, r), |e| ExprId(e.id));
                let is_block = self.out.buffers.0.exprs.get(body.ix()).is_some_and(|&row| matches!(Expr::decode(row), Ok(Expr::Block { .. })));
                let (armed, init_stmt, defer_stmt) = self.errdefer_arm(body, is_block, r);
                let scope_depth = idx(self.buffers.0.scopes.len());
                with alloc = self.scratch { self.buffers.0.errdefers.push((scope_depth, armed)) };
                self.push(V::Stmt, init_stmt.0, r);
                self.push(V::Stmt, defer_stmt.0, r);
                return;
            }
            ExprNode::ClosureExpr => self.closure(f, r),
            // `builtin # format_args("..", args)`, the expander's `format_args!` once its
            // template is expanded: its arguments lowered here as any expression (from the
            // expansion's own words, `$crate` paths and hygiene kept), the template read.
            ExprNode::FormatArgsExpr => {
                let template = self.first(f, V::Expr).map(|v| (ExprId(v.id), v.range));
                let mut args = crate::scratch::vector::<(Node, Range)>(alloc);
                for v in self.vals.0.get(u32_to_usize(f.base)..).unwrap_or_default() {
                    if v.v == V::Row(ROW_FMT_ARG) {
                        args.push((v.node, v.range));
                    }
                }
                self.done(f);
                let e = match self.builtin_format_args(template, &args, r) {
                    Ok(e) => e,
                    Err(why) => {
                        self.unhandled(f.kind, r, why);
                        self.put_expr(Expr::Missing, r)
                    }
                };
                // Only the template's text is read (fmt.rs `builtin_format_args`): its lowered
                // literal is held by no node, so its slot becomes a hole the checker and the
                // writeback skip, never an expression left untyped.
                if let Some((t, _)) = template {
                    if let Some(row) = self.out.buffers.0.exprs.get_mut(u32_to_usize(t.0)) {
                        *row = Expr::Missing.encode();
                    } else {
                        self.diag(DiagKind::Syntax, r);
                    }
                }
                self.push(V::Expr, e.0, r);
                return;
            }
            ExprNode::UnderscoreExpr => {
                self.done(f);
                Expr::Underscore
            }
            // `builtin # asm(..)` and `builtin # naked_asm(..)`, the forms blaze-expand writes
            // for `asm!` and `naked_asm!`: their templates parsed and their operands placed
            // (`asm.rs`, which clears the frame's values); `builtin # global_asm(..)` is
            // refused there (`Why::Asm`).
            ExprNode::AsmExpr => self.asm_expr(f, r),
            ExprNode::OffsetOfExpr => {
                // `builtin # offset_of(Ty, a.b.0)`: the type, then the field path's names; the
                // lexer makes `0.1` one float, split here at its dot.
                let ty = self.first(f, V::Type).map(|v| TypeId(v.id));
                let start = idx(self.out.buffers.0.ids.len());
                for i in u32_to_usize(f.base)..self.vals.0.len() {
                    let Some(&v) = self.vals.0.get(i) else { break };
                    match v.v {
                        V::NameRef(FLOAT_NUMBER) => {
                            let Some(&nr) = self.out.buffers.0.name_ranges.get(u32_to_usize(v.id)) else { self.parse_error(); return };
                            let dot = nr.get(self.text()).unwrap_or("").find('.');
                            match dot {
                                Some(dot) => {
                                    let dot = idx(dot);
                                    let a = self.name(Range::new(nr.start, nr.start.saturating_add(dot)));
                                    let b = self.name(Range::new(nr.start.saturating_add(dot).saturating_add(1), nr.end));
                                    with alloc = self.alloc { self.out.buffers.0.ids.extend_from_slice(&[a.0, b.0]) };
                                }
                                None => with alloc = self.alloc { self.out.buffers.0.ids.push(v.id) },
                            }
                        }
                        V::NameRef(_) => with alloc = self.alloc { self.out.buffers.0.ids.push(v.id) },
                        V::Tok(_) | V::Expr | V::Pat | V::Type | V::Stmt | V::Name | V::Lifetime | V::Lit | V::Seg
                        | V::Path | V::Row(_) | V::List(_) | V::Skipped(_) | V::CfgFalse | V::Pred(_) | V::CfgStr
                        | V::CfgBad | V::Ret | V::Abi | V::Vis | V::Else | V::Guard | V::StmtList | V::ForFields
                        | V::RetPat | V::SpecRequires | V::SpecEnsures | V::SpecDecreases | V::SpecRecommends
                        | V::EmptyUsing | V::EffectRow | V::RefinementPred => {}
                    }
                }
                self.done(f);
                let fields = List { start, len: idx(self.out.buffers.0.ids.len()).saturating_sub(start) };
                match ty {
                    Some(ty) if fields.len > 0 => Expr::OffsetOf { ty, fields },
                    Some(_) | None => Expr::Missing,
                }
            }
            ExprNode::IncludeBytesExpr | ExprNode::YeetExpr | ExprNode::UnsafeBinderCastExpr => {
                self.done(f);
                self.unhandled(f.kind, r, Why::Kind);
                Expr::Missing
            }
            ExprNode::Error => {
                self.done(f);
                self.diag(DiagKind::Syntax, r);
                if matches!(self.parent_kind(), Some(STMT_LIST | ARG_LIST | BIN_EXPR)) {
                    Expr::Missing
                } else {
                    return;
                }
            }
        };
        let id = self.put_expr(e, r);
        self.push(V::Expr, id.0, r);
    }

    fn pattern(&mut self, f: &Frame, r: Range, node: PatNode) {
        let p = match node {
            PatNode::IdentPat => {
                let by_ref = self.has_tok(f, REF_KW);
                let mutable = self.has_tok(f, MUT_KW) || (by_ref && self.has_tok(f, UNIQ_KW));
                let name = self.first(f, V::Name);
                let sub = self.first(f, V::Pat).map(|v| PatId(v.id));
                let ty = self.first(f, V::Type).map(|v| TypeId(v.id));
                self.done(f);
                let Some(name) = name else { return };
                let ann = BindAnn { by_ref: by_ref.then_some(if mutable { Mutbl::Mut } else { Mutbl::Not }), mutable: mutable && !by_ref };
                let name = NameIdx(name.id);
                let p = self.put_pat(Pat::Bind { ann, name, sub, shadows: None, ty }, r);
                // Settled at the end, when every block's items are known: a bare name that
                // is a constant, a unit struct or a unit variant becomes a path pattern.
                let bare = !by_ref && !mutable && sub.is_none() && ty.is_none();
                let scope = self.scope().0;
                with alloc = self.scratch { self.buffers.0.idents.push(Ident { pat: p.0, scope, bare }) };
                let hash = self.local_key(name);
                self.push_pending(hash, p);
                self.push(V::Pat, p.0, r);
                return;
            }
            PatNode::WildcardPat => {
                // The parser owns the colon here only for a union member pattern.
                // A parameter or let annotation belongs to the enclosing node.
                let typed = self.has_tok(f, COLON);
                self.done(f);
                if typed {
                    self.unhandled(f.kind, r, Why::Kind);
                    Pat::Missing
                } else {
                    Pat::Wild
                }
            }
            PatNode::RestPat => {
                self.done(f);
                Pat::Rest
            }
            PatNode::TuplePat | PatNode::TupleStructPat => {
                let path = self.first(f, V::Path);
                let name = self.kid(f, 0, |v| matches!(v, V::NameRef(_)));
                let (elems, rest) = self.pats_without_rest(f);
                self.done(f);
                match (node == PatNode::TuplePat, path, name) {
                    (true, _, _) => Pat::Tuple { elems, rest },
                    (false, Some(p), _) => Pat::TupleStruct { path: PathIdx(p.id), elems, rest },
                    (false, None, Some(n)) => Pat::InferredVariant {
                        name: NameIdx(n.id),
                        kind: InferredVariantPat::Tuple { elems, rest },
                    },
                    (false, None, None) => Pat::Missing,
                }
            }
            PatNode::ParenPat => {
                let p = self.first(f, V::Pat);
                self.done(f);
                if let Some(p) = p {
                    self.push(V::Pat, p.id, r);
                }
                return;
            }
            PatNode::RefPat => {
                let mutbl = if self.has_tok(f, MUT_KW) || self.has_tok(f, UNIQ_KW) { Mutbl::Mut } else { Mutbl::Not };
                let p = self.first(f, V::Pat);
                self.done(f);
                p.map_or(Pat::Missing, |p| Pat::Ref { mutbl, inner: PatId(p.id) })
            }
            PatNode::BoxPat => {
                let p = self.first(f, V::Pat);
                self.done(f);
                p.map_or(Pat::Missing, |p| Pat::Box(PatId(p.id)))
            }
            PatNode::LiteralPat => {
                let neg = self.has_tok(f, MINUS);
                let l = self.first(f, V::Lit);
                self.done(f);
                let lit = l.and_then(|l| Lit::decode(l.node.flags, l.node.a, l.node.b));
                // A literal alone in PATTERN_TYPE is type metadata. An explicit
                // `T is 1` has a preceding base and still needs its pattern.
                if self.buffers.0.frames.last().is_some_and(|p| p.kind == PATTERN_TYPE && p.base == f.base) {
                    if let Some(lit) = lit {
                        let member = UnionLiteral {
                            position: 0, lit, negative: neg, range: BodyRange::building(r),
                        };
                        self.push_node(V::Row(ROW_UNION_LITERAL), member.encode(), r);
                    }
                    return;
                }
                match lit {
                    Some(l) if neg => Pat::NegLit(l),
                    Some(l) => Pat::Lit(l),
                    None => Pat::Missing,
                }
            }
            PatNode::RegexPat => {
                let tok = self.first(f, V::Tok(REGEX_STRING));
                self.done(f);
                match tok.and_then(|t| parse_regex_lit_range(self.text(), t.range)) {
                    Some((inner, hashes)) => {
                        let pattern = self.name(inner);
                        Pat::Regex { pattern, hashes }
                    }
                    None => Pat::Missing,
                }
            }
            PatNode::PathPat => {
                let p = self.first(f, V::Path);
                let name = self.kid(f, 0, |v| matches!(v, V::NameRef(_)));
                self.done(f);
                match (p, name) {
                    (Some(p), _) => Pat::Path(PathIdx(p.id)),
                    (None, Some(n)) => Pat::InferredVariant {
                        name: NameIdx(n.id),
                        kind: InferredVariantPat::Unit,
                    },
                    (None, None) => Pat::Missing,
                }
            }
            PatNode::RecordPat => {
                let path = self.first(f, V::Path);
                let name = self.kid(f, 0, |v| matches!(v, V::NameRef(_)));
                let fields = self.first(f, V::List(L::PatFields));
                self.done(f);
                match (path, name, fields) {
                    (Some(p), _, Some(l)) => Pat::Struct {
                        path: PathIdx(p.id),
                        fields: List { start: l.id, len: l.node.a },
                        rest: l.node.b == 1,
                    },
                    (None, Some(n), Some(l)) => Pat::InferredVariant {
                        name: NameIdx(n.id),
                        kind: InferredVariantPat::Struct {
                            fields: List { start: l.id, len: l.node.a },
                            rest: l.node.b == 1,
                        },
                    },
                    (None, None, Some(l)) => Pat::Record {
                        fields: List { start: l.id, len: l.node.a },
                        rest: l.node.b == 1,
                    },
                    (_, _, None) => Pat::Missing,
                }
            }
            PatNode::RecordPatFieldList => {
                let l = self.put_rows(f, ROW_FIELD_PAT);
                let rest = self.vals.0.get(u32_to_usize(f.base)..).unwrap_or_default()
                    .iter()
                    .any(|v| v.v == V::Pat && self.out.buffers.0.pats.get(u32_to_usize(v.id)).is_some_and(|&row| Pat::decode(row) == Ok(Pat::Rest)));
                self.done(f);
                let mut node = Node::of(0);
                node.a = l.len;
                node.b = u32::from(rest);
                with alloc = self.scratch { self.vals.0.push(Val { v: V::List(L::PatFields), id: l.start, node, range: r }) };
                return;
            }
            PatNode::RecordPatField => {
                let name = self.kid(f, 0, |v| matches!(v, V::NameRef(_)));
                let p = self.first(f, V::Pat);
                self.done(f);
                let Some(p) = p else { return };
                if name.is_none() && self.out.buffers.0.pats.get(u32_to_usize(p.id)).is_some_and(|&row| Pat::decode(row) == Ok(Pat::Rest)) {
                    // `S { a, .. }`: the rest, for the field list.
                    self.push(V::Pat, p.id, r);
                    return;
                }
                let (name, shorthand) = match name {
                    Some(n) => (NameIdx(n.id), false),
                    None => match self.bound_name(PatId(p.id)) {
                        Some(n) => (n, true),
                        None => return,
                    },
                };
                let fp = FieldPat { name, pat: PatId(p.id), shorthand };
                self.push_node(V::Row(ROW_FIELD_PAT), fp.encode(), r);
                return;
            }
            PatNode::OrPat => {
                let l = self.put_ids(f, V::Pat);
                self.done(f);
                Pat::Or { alts: l }
            }
            PatNode::SlicePat => {
                let start = idx(self.out.buffers.0.ids.len());
                let mut rest = None;
                for i in u32_to_usize(f.base)..self.vals.0.len() {
                    let Some(&v) = self.vals.0.get(i) else { break };
                    if v.v != V::Pat {
                        continue;
                    }
                    let Some(&node) = self.out.buffers.0.pats.get(u32_to_usize(v.id)) else { self.parse_error(); return };
                    let pat = Pat::decode(node);
                    let is_rest = if let Ok(Pat::Bind { sub: Some(s), .. }) = pat {
                        self.out.buffers.0.pats.get(u32_to_usize(s.0)).is_some_and(|&row| Pat::decode(row) == Ok(Pat::Rest))
                    } else {
                        pat == Ok(Pat::Rest)
                    };
                    if is_rest {
                        rest = Some(idx(self.out.buffers.0.ids.len()).saturating_sub(start));
                    }
                    with alloc = self.alloc { self.out.buffers.0.ids.push(v.id) };
                }
                let elems = List { start, len: idx(self.out.buffers.0.ids.len()).saturating_sub(start) };
                self.done(f);
                Pat::Slice { elems, rest }
            }
            PatNode::RangePat => {
                let op = self.vals.0.get(u32_to_usize(f.base)..).unwrap_or_default()
                    .iter()
                    .position(|v| matches!(v.v, V::Tok(DOT2 | DOT2EQ | DOT3)));
                let inclusive = self.has_tok(f, DOT2EQ) || self.has_tok(f, DOT3);
                let mut lo = None;
                let mut hi = None;
                for (i, v) in self.vals.0.get(u32_to_usize(f.base)..).unwrap_or_default().iter().enumerate() {
                    if v.v == V::Pat {
                        if op.is_some_and(|op| i < op) {
                            lo = Some(PatId(v.id));
                        } else {
                            hi = Some(PatId(v.id));
                        }
                    }
                }
                self.done(f);
                Pat::Range { lo, hi, inclusive }
            }
            // `!null`, only a pattern type's pattern: its `null` is no binding; the parent
            // `PATTERN_TYPE` reads this token value.
            PatNode::NotNull => {
                self.done(f);
                self.push(V::Tok(NOT_NULL), 0, r);
                return;
            }
            PatNode::ConstBlockPat | PatNode::DerefPat | PatNode::GuardPat | PatNode::CfgPredPat => {
                self.done(f);
                self.unhandled(f.kind, r, Why::Kind);
                Pat::Missing
            }
        };
        let id = self.put_pat(p, r);
        self.push(V::Pat, id.0, r);
    }

    // -----------------------------------------------------------------------------------------
    // Pieces

    fn attr_meta(&mut self, f: &Frame, r: Range, meta: AttrMeta) {
        let path = self.first(f, V::Path);
        let args = self.kid(f, 0, |v| matches!(v, V::Skipped(_)));
        self.done(f);
        let path = path.map_or(Range::new(r.start, r.start), |p| p.range);
        let args = args.map_or(Range::new(r.end, r.end), |a| a.range);
        let a = Attr { path: BodyRange::building(path), args: BodyRange::building(args), meta, inner: false };
        self.push_node(V::Row(ROW_ATTR), a.encode(), r);
    }

    fn push_list(&mut self, l: L, list: List, r: Range) {
        let mut node = Node::of(0);
        node.a = list.len;
        with alloc = self.scratch { self.vals.0.push(Val { v: V::List(l), id: list.start, node, range: r }) };
    }

    /// Compacts just the suffix from `base`, preserving the order of retained values.
    fn keep(&mut self, base: u32, pred: impl Fn(V) -> bool) {
        let base = u32_to_usize(base);
        let mut to = base;
        for i in base..self.vals.0.len() {
            let Some(&value) = self.vals.0.get(i) else { break };
            if pred(value.v) {
                if to != i {
                    let Some(slot) = self.vals.0.get_mut(to) else { break };
                    *slot = value;
                }
                to += 1;
            }
        }
        self.vals.0.truncate(to);
    }

    fn type_of(&mut self, inner: Option<Val>, r: Range, make: impl FnOnce(TypeId) -> TypeRef) {
        let t = match inner {
            Some(inner) => make(TypeId(inner.id)),
            None => TypeRef::Error,
        };
        let t = self.put_type(t, r);
        self.push(V::Type, t.0, r);
    }

    pub(crate) fn put_const(&mut self, range: Range) -> ConstIdx {
        let id = idx(self.out.buffers.0.consts.len());
        with alloc = self.alloc { self.out.buffers.0.consts.push(range) };
        ConstIdx(id)
    }

    fn vis_of(&mut self, f: &Frame) -> (Vis, bool) {
        let Some(v) = self.first(f, V::Vis) else { return (Vis::Private, false) };
        let Some(parts) = Vis::decode(v.node.flags, v.node.a) else {
            self.parse_error();
            return (Vis::Private, false);
        };
        parts
    }

    fn variadic(&self, params: List) -> bool {
        let start = u32_to_usize(params.start);
        self.out.buffers.0.rows.get(start..start.saturating_add(u32_to_usize(params.len))).unwrap_or_default()
            .iter()
            .any(|n| Param::decode(*n).is_ok_and(|p| p.variadic))
    }

    fn bound_name(&self, mut p: PatId) -> Option<NameIdx> {
        loop {
            let pat = Pat::decode(*self.out.buffers.0.pats.get(u32_to_usize(p.0))?).ok()?;
            if let Pat::Bind { name, .. } = pat {
                return Some(name);
            }
            let Pat::Box(inner) = pat else { return None };
            if inner.0 >= p.0 { return None }
            p = inner;
        }
    }

    fn pats_without_rest(&mut self, f: &Frame) -> (List, Option<u32>) {
        let start = idx(self.out.buffers.0.ids.len());
        let mut rest = None;
        for i in u32_to_usize(f.base)..self.vals.0.len() {
            let Some(&v) = self.vals.0.get(i) else { break };
            if v.v != V::Pat {
                continue;
            }
            if self.out.buffers.0.pats.get(u32_to_usize(v.id)).is_some_and(|&row| Pat::decode(row) == Ok(Pat::Rest)) {
                rest = Some(idx(self.out.buffers.0.ids.len()).saturating_sub(start));
            } else {
                with alloc = self.alloc { self.out.buffers.0.ids.push(v.id) };
            }
        }
        (List { start, len: idx(self.out.buffers.0.ids.len()).saturating_sub(start) }, rest)
    }

    fn literal(&mut self, f: &Frame, r: Range) {
        let t = self.kid(f, 0, |v| matches!(v, V::Tok(_)));
        self.done(f);
        if self.parent_kind() == Some(CFG_ATOM) {
            if let Some(t) = t {
                with alloc = self.scratch { self.vals.0.push(t) };
            }
            return;
        }
        if let Some(t) = t.filter(|t| t.v == V::Tok(F_STRING) && self.parent_kind() != Some(LITERAL_PAT)) {
            let e = self.f_string_expr(t.range, t.range);
            self.push(V::Expr, e.0, t.range);
            return;
        }
        let lit = t.and_then(|t| lit::lit_of(t.token()?, t.range.get(self.text()).unwrap_or("")).map(|l| (l, t.range)));
        let in_pat = self.parent_kind() == Some(LITERAL_PAT);
        match (lit, in_pat) {
            (Some((l, tr)), true) => {
                let (k, a, b) = l.encode();
                let mut node = Node::of(0);
                node.flags = k;
                node.a = a;
                node.b = b;
                self.push_node(V::Lit, node, tr);
            }
            (Some((l, tr)), false) => {
                // `r` includes any outer attributes on the expression (e.g. `#[cfg(..)] "s"`),
                // while every literal reader takes the token's text at `expr_range(e)`.
                let e = self.put_expr(Expr::Lit(l), tr);
                self.push(V::Expr, e.0, tr);
            }
            (None, _) => {
                self.unhandled(LITERAL, r, Why::Kind);
                if !in_pat {
                    let e = self.put_expr(Expr::Missing, r);
                    self.push(V::Expr, e.0, r);
                }
            }
        }
    }

    fn path_segment(&mut self, f: &Frame, r: Range) {
        if let Some(anchor) = self.first(f, V::Seg) {
            // `<T as Trait>`: the anchor is the segment.
            self.done(f);
            with alloc = self.scratch { self.vals.0.push(anchor) };
            return;
        }
        let absolute = self.vals.0.get(u32_to_usize(f.base)).is_some_and(|v| v.v == V::Tok(COLON2));
        let name = self.kid(f, 0, |v| matches!(v, V::NameRef(_)));
        let args = self.list_of(f, L::GArgs);
        let ret = self.first(f, V::Ret).map(|v| TypeId(v.id));
        let effects = self.first(f, V::EffectRow).map(|v| v.id);
        self.done(f);
        let kind = match name.and_then(|n| if let V::NameRef(k) = n.v { Some(k) } else { None }) {
            Some(SELF_KW) => SegKind::SelfMod,
            Some(SUPER_KW) => SegKind::Super,
            Some(CRATE_KW) => SegKind::Crate,
            Some(SELF_TYPE_KW) => SegKind::SelfTy,
            Some(_) | None => SegKind::Ident,
        };
        let seg = Segment {
            kind,
            name: name.map(|n| NameIdx(n.id)),
            args: args.map_or(List { start: 0, len: 0 }, |a| a.0),
            has_args: args.is_some(),
            parenthesized: args.is_some_and(|a| a.1.node.b == 1),
            return_notation: args.is_some_and(|a| a.1.node.b == 2),
            ty: ret,
            trait_: None,
        };
        let mut node = seg.encode();
        node.f = opt(effects);
        // Keep the temporary path qualifier off the persistent segment row.
        let segment = Val { v: V::Seg, id: u32::from(absolute), node, range: r };
        with alloc = self.scratch { self.vals.0.push(segment) };
    }

    fn path(&mut self, f: &Frame, r: Range) {
        if self.parent_kind() == Some(PATH) {
            // A qualifier leaves only segments. Its parent can skip that whole prefix
            // when both frames start at the same value, even for an empty qualifier.
            // If recovery left earlier siblings, they still need the parent's filter.
            self.keep(if f.aux == NONE { f.base } else { f.aux }, |v| v == V::Seg);
            let end = idx(self.vals.0.len());
            let Some(parent) = self.buffers.0.frames.last_mut() else { return };
            if parent.base == f.base {
                parent.aux = end;
            }
            return;
        }
        let absolute = self.first(f, V::Seg).is_some_and(|s| s.id == 1);
        let segments = self.vals.0.get(u32_to_usize(f.base)..).unwrap_or_default().iter().filter(|v| v.v == V::Seg).count();
        with alloc = self.alloc {
            self.out.buffers.0.rows.reserve(segments);
            self.out.buffers.0.row_ranges.reserve(segments);
        }
        let start = idx(self.out.buffers.0.rows.len());
        for i in u32_to_usize(f.base)..self.vals.0.len() {
            let Some(&v) = self.vals.0.get(i) else { break };
            if v.v == V::Seg {
                with alloc = self.alloc {
                    self.out.buffers.0.rows.push(v.node);
                    self.out.buffers.0.row_ranges.push(v.range);
                }
            }
        }
        let segments = List { start, len: idx(self.out.buffers.0.rows.len()).saturating_sub(start) };
        self.done(f);
        // A signature's paths and a lone type's have no body scope.
        let scope = matches!(self.mode, Mode::Body | Mode::AnonConst).then(|| self.scope());
        let p = self.put_path(PathRef { segments, absolute, scope, lang: None }, r);
        self.push(V::Path, p.0, r);
    }

    pub(super) fn format_depth(&self) -> u32 {
        self.buffers.0.format_depth
    }

    /// Opens a frame no parser node made, to hold the values of what is fed inside it (a
    /// format argument's expression): its parent sees none of them. Returns its values' base.
    pub(crate) fn open_container(&mut self) -> usize {
        self.buffers.0.format_depth = self.buffers.0.format_depth.saturating_add(1);
        let base = self.vals.0.len();
        let frame = Frame {
            kind: TOKEN_TREE,
            start: NONE,
            base: idx(base),
            locals: idx(self.buffers.0.locals.len()),
            pending: idx(self.buffers.0.pending.len()),
            saved_barrier: self.barrier,
            // Where the source was: what is fed inside is earlier text, re-read.
            aux: self.last_end,
            flags: 0,
        };
        with alloc = self.scratch { self.buffers.0.frames.push(frame) };
        base
    }

    /// Closes the frame [`Machine::open_container`] opened, dropping its values.
    pub(crate) fn close_container(&mut self, base: usize) {
        if !self.buffers.0.frames.last().is_some_and(|f| f.kind == TOKEN_TREE && u32_to_usize(f.base) == base) {
            self.parse_error();
            return;
        }
        let Some(f) = self.buffers.0.frames.pop() else { return };
        self.buffers.0.format_depth = self.buffers.0.format_depth.saturating_sub(1);
        self.vals.0.truncate(base);
        self.buffers.0.pending.truncate(u32_to_usize(f.pending));
        self.last_end = f.aux;
    }

    /// A path in expression position: a local when it is one name in scope.
    pub(crate) fn path_expr(&mut self, p: PathIdx) -> Expr {
        let local = self.single_segment(p)
            .filter(|seg| matches!(seg.kind, SegKind::Ident | SegKind::SelfMod) && !seg.has_args)
            .and_then(|seg| seg.name)
            .and_then(|name| self.lookup_name(name));
        if let Some(pat) = local {
            return Expr::Local { pat, path: p };
        }
        Expr::Path(p)
    }

    /// The segment of a relative path of one segment.
    fn single_segment(&self, p: PathIdx) -> Option<Segment> {
        let path = PathRef::decode(*self.out.buffers.0.paths.get(u32_to_usize(p.0))?).ok()?;
        if path.segments.len != 1 || path.absolute {
            return None;
        }
        Segment::decode(*self.out.buffers.0.rows.get(u32_to_usize(path.segments.start))?).ok()
    }

    fn generic_args(&mut self, f: &Frame, r: Range) {
        with alloc = self.scratch { self.generic_args_in(f, r) }
    }

    fn generic_args_in(&mut self, f: &Frame, r: Range) using alloc: Alloc<'_> {
        let mut nodes = crate::scratch::vector::<(Node, Range)>(alloc);
        for i in u32_to_usize(f.base)..self.vals.0.len() {
            let Some(&v) = self.vals.0.get(i) else { break };
            match v.v {
                V::Row(ROW_ARG) => nodes.push((v.node, v.range)),
                V::Skipped(CONST_ARG) => {
                    let c = self.put_const(v.range);
                    nodes.push((GenericArg::Const(c).encode(), v.range));
                }
                V::Tok(_) | V::Expr | V::Pat | V::Type | V::Stmt | V::Name | V::NameRef(_) | V::Lifetime | V::Lit
                | V::Seg | V::Path | V::Row(_) | V::List(_) | V::Skipped(_) | V::CfgFalse | V::Pred(_) | V::CfgStr
                | V::CfgBad | V::Ret | V::Abi | V::Vis | V::Else | V::Guard | V::StmtList | V::ForFields
                | V::RetPat | V::SpecRequires | V::SpecEnsures | V::SpecDecreases | V::SpecRecommends
                | V::EmptyUsing | V::EffectRow | V::RefinementPred => {}
            }
        }
        self.done(f);
        let l = self.put_rows_of(&nodes);
        self.push_list(L::GArgs, l, r);
    }

    fn assoc_type_arg(&mut self, f: &Frame, r: Range) {
        let name = self.kid(f, 0, |v| matches!(v, V::NameRef(_)));
        let args = self.list_of(f, L::GArgs).map_or(List { start: 0, len: 0 }, |l| l.0);
        let ty = self.first(f, V::Type);
        let value = self.first(f, V::Skipped(CONST_ARG));
        let bounds = self.list_of(f, L::Bounds).map(|l| l.0);
        self.done(f);
        let Some(name) = name else { return };
        let name = NameIdx(name.id);
        let arg = match (ty, value, bounds) {
            (Some(t), _, _) => GenericArg::AssocType { name, args, ty: TypeId(t.id) },
            (None, Some(c), _) => GenericArg::AssocConst { name, args, value: self.put_const(c.range) },
            (None, None, Some(bounds)) => GenericArg::AssocBound { name, args, bounds },
            (None, None, None) => return,
        };
        self.push_node(V::Row(ROW_ARG), arg.encode(), r);
    }

    fn type_bound(&mut self, f: &Frame, r: Range) {
        let lifetime = self.first(f, V::Lifetime);
        let ty = self.first(f, V::Type);
        let binder = self.list_of(f, L::GParams).map_or(List { start: 0, len: 0 }, |l| l.0);
        let names = self.list_of(f, L::Names).map(|l| l.0);
        let tilde = self.has_tok(f, TILDE) || self.has_tok(f, L_BRACK);
        let mods = BoundMods {
            maybe: self.has_tok(f, QUESTION),
            negative: self.has_tok(f, BANG),
            konst: self.has_tok(f, CONST_KW) && !tilde,
            maybe_const: self.has_tok(f, CONST_KW) && tilde,
            asyncness: self.has_tok(f, ASYNC_KW),
        };
        self.done(f);
        let b = match (ty, lifetime, names) {
            (Some(t), _, _) => Bound::Trait { ty: TypeId(t.id), binder, mods },
            (None, Some(l), _) => Bound::Lifetime(NameIdx(l.id)),
            (None, None, Some(names)) => Bound::Use(names),
            (None, None, None) => return,
        };
        self.push_node(V::Row(ROW_BOUND), b.encode(), r);
    }

    fn param_list(&mut self, f: &Frame, r: Range) {
        let l = self.put_rows(f, ROW_PARAM);
        self.done(f);
        let parent = self.buffers.0.frames.last().copied();
        match parent.map_or(ScopeNode::Other, |p| scope_node(p.kind)) {
            ScopeNode::Closure => {
                self.activate(f.pending);
                // A plain closure is no coroutine: `.await` and `yield` in it are refused, as
                // rustc does, though it sits in one.
                let kind = parent.map_or(0, |p| p.flags & (F_ASYNC | F_GEN));
                with alloc = self.scratch { self.buffers.0.coros.push(if kind != 0 { kind } else { NOT_CORO }) };
                self.set_frame_flags(F_CORO);
            }
            // The root fn's own parameters (the root's frame is still open above this list).
            ScopeNode::Function if self.mode == Mode::Body && self.buffers.0.frames.len() == self.root_depth.saturating_add(1) => {
                self.activate(f.pending)
            }
            // A fn pointer's names, a signature's patterns: bound nowhere.
            ScopeNode::Arm | ScopeNode::If | ScopeNode::For | ScopeNode::Array
            | ScopeNode::Block | ScopeNode::With | ScopeNode::Statements | ScopeNode::Spec
            | ScopeNode::Loop | ScopeNode::Function | ScopeNode::Other => self.buffers.0.pending.truncate(u32_to_usize(f.pending)),
        }
        self.push_list(L::Params, l, r);
    }

    /// Whether frame `f` has token `k` BEFORE any `.{...}` or prefix `{...}` view clause (so per-field
    /// `mut` inside `&self.{a, mut b}`, `&{a, mut b} self`, or `&T.{a, mut b}` never makes the outer
    /// reference `Mut`).
    fn has_tok_before_view(&self, f: &Frame, k: SyntaxKind) -> bool {
        let vals = self.vals.0.get(u32_to_usize(f.base)..).unwrap_or_default();
        for v in vals {
            if v.v == V::Tok(L_CURLY) {
                break;
            }
            if v.v == V::Tok(k) {
                return true;
            }
        }
        false
    }

    /// Extracts an optional postfix `.{...}` or prefix `{...}` view clause (`&self.{a, mut b}`,
    /// `&mut {pos} self`, `&{vel} Body`, `&{vel} other: &Body`) from frame `f`'s child values,
    /// writing `ViewField` rows and one `ViewClause` row.
    fn extract_view(&mut self, f: &Frame) -> Option<RowIdx> {
        with alloc = self.scratch { self.extract_view_in(f) }
    }

    fn extract_view_in(&mut self, f: &Frame) -> Option<RowIdx> using alloc: Alloc<'_> {
        let values = self.vals.0.get(u32_to_usize(f.base)..)?;
        let curly = values.iter().position(|v| v.v == V::Tok(L_CURLY))?;
        let brace = values.get(curly)?.range;
        let clause_start = curly.checked_sub(1).and_then(|i| values.get(i))
            .filter(|v| v.v == V::Tok(DOT)).map_or(brace.start, |v| v.range.start);
        let mut clause_end = brace.end;
        let mut exclude = false;
        let mut pending_minus = false;
        let mut pending_mut = false;
        let mut entries = crate::scratch::vector::<(Node, Range)>(alloc);
        for v in values.iter().skip(curly.checked_add(1)?) {
            match v.v {
                V::Tok(R_CURLY) => {
                    clause_end = v.range.end;
                    break;
                }
                V::Tok(DOT2) => {
                    exclude = true;
                    pending_minus = false;
                    pending_mut = false;
                }
                V::Tok(MINUS) => {
                    pending_minus = true;
                    pending_mut = false;
                }
                V::Tok(MUT_KW) | V::Tok(UNIQ_KW) => {
                    pending_mut = true;
                    pending_minus = false;
                }
                V::Tok(COMMA) => {
                    pending_minus = false;
                    pending_mut = false;
                }
                V::NameRef(_) => {
                    let kind = if pending_minus {
                        ViewFieldKind::Exclude
                    } else if pending_mut {
                        ViewFieldKind::Mut
                    } else {
                        ViewFieldKind::Default
                    };
                    entries.push((ViewField { name: NameIdx(v.id), kind }.encode(), v.range));
                    pending_minus = false;
                    pending_mut = false;
                }
                V::Tok(_) | V::Expr | V::Pat | V::Type | V::Stmt | V::Name | V::Lifetime | V::Lit | V::Seg
                | V::Path | V::Row(_) | V::List(_) | V::Skipped(_) | V::CfgFalse | V::Pred(_) | V::CfgStr
                | V::CfgBad | V::Ret | V::Abi | V::Vis | V::Else | V::Guard | V::StmtList | V::ForFields
                | V::RetPat | V::SpecRequires | V::SpecEnsures | V::SpecDecreases | V::SpecRecommends
                | V::EmptyUsing | V::EffectRow | V::RefinementPred => {}
            }
        }
        let fields = self.put_rows_of(&entries);
        let clause = ViewClause { fields, exclude };
        Some(self.put_row(clause.encode(), Range::new(clause_start, clause_end)))
    }

    fn self_param(&mut self, f: &Frame, r: Range) {
        let attrs = self.put_rows(f, ROW_ATTR);
        let amp = self.has_tok_before_view(f, AMP);
        let mutable = self.has_tok_before_view(f, MUT_KW) || (amp && self.has_tok_before_view(f, UNIQ_KW));
        let lifetime = self.first(f, V::Lifetime).map(|v| NameIdx(v.id));
        let name = self.first(f, V::Name);
        let ty = self.first(f, V::Type).map(|v| TypeId(v.id));
        let view = self.extract_view(f);
        self.done(f);
        let self_kind = match (amp, ty) {
            (true, _) => SelfKind::Ref(if mutable { Mutbl::Mut } else { Mutbl::Not }),
            (false, Some(_)) => SelfKind::Typed,
            (false, None) => SelfKind::Value,
        };
        let name = match name {
            Some(n) => NameIdx(n.id),
            None => self.synth_name("self", r),
        };
        let ann = BindAnn { by_ref: None, mutable: mutable && !amp };
        let pat = self.put_pat(Pat::Bind { ann, name, sub: None, shadows: None, ty: None }, r);
        let hash = self.local_key(name);
        self.push_pending(hash, pat);
        let p = Param {
            pat: Some(pat),
            ty,
            self_kind,
            lifetime,
            variadic: false,
            attrs,
            is_using: false,
            using_name: None,
            using_mut: false,
            view,
            flags: ParamFlags::NONE,
        };
        self.push_node(V::Row(ROW_PARAM), p.encode(None), r);
    }

    /// The open item of a block ([`F_ATTRS`]) has no false `cfg` among its outer attributes:
    /// the rest of it is skipped wholesale from here, as [`Self::should_skip`] skips it, its
    /// attributes' values dropped (its own lowering reads them). Its exit leaves
    /// `V::Skipped(kind)` over its whole range, attributes included, as before.
    fn attrs_read(&mut self) {
        let Some(top) = self.buffers.0.frames.last_mut() else { return };
        top.flags = (top.flags & !F_ATTRS) | F_SKIP;
        let base = u32_to_usize(top.base);
        self.vals.0.truncate(base);
        self.skip = 1;
        self.skip_name = NO_RANGE;
        self.skip_arm = false;
    }

    fn attr(&mut self, f: &Frame, r: Range) {
        if self.count(f, |v| v == V::CfgFalse) > 0 {
            self.done(f);
            self.push(V::CfgFalse, NONE, r);
            return;
        }
        let inner = self.has_tok(f, BANG);
        for value in self.vals.0.iter_mut().skip(u32_to_usize(f.base)) {
            if inner && value.v == V::Row(ROW_ATTR) {
                value.node.flags |= 4;
            }
        }
        self.keep(f.base, |v| v == V::Row(ROW_ATTR));
    }

    /// Reads outer `#[blaze::cost(..)]` attributes attached to a loop frame (`LOOP_EXPR`,
    /// `WHILE_EXPR`, `FOR_EXPR`, or an `EXPR_STMT` wrapping one). Duplicate or malformed cost
    /// attributes yield `Some(LoopCost::Invalid)` (Rule 3: never silently ignored).
    fn loop_cost_attr(&self, f: &Frame) -> Option<LoopCost> {
        let mut found: Option<LoopCost> = None;
        let text = self.text();
        for v in self.vals.0.get(u32_to_usize(f.base)..).unwrap_or_default() {
            if v.v != V::Row(ROW_ATTR) {
                continue;
            }
            let Ok(a) = Attr::decode(v.node, Lens::BUILDING) else { continue };
            if a.inner {
                continue;
            }
            let path = a.path.raw().get(text).unwrap_or("").trim();
            if !path.split_once("::").is_some_and(|(tool, rest)| tool.trim() == "blaze" && rest.trim() == "cost") {
                continue;
            }
            let parsed = if a.meta == AttrMeta::Tokens {
                parse_loop_cost(a.args.raw().get(text).unwrap_or(""))
            } else {
                LoopCost::Invalid
            };
            found = Some(if found.is_some() { LoopCost::Invalid } else { parsed });
        }
        found
    }

    /// Propagates a `#[blaze::cost(..)]` attribute attached to an `EXPR_STMT` onto its wrapped
    /// `Expr::Loop` (or the `inner_loop` of a desugared `for` loop).
    fn apply_stmt_loop_cost(&mut self, e: ExprId, cost: LoopCost) {
        let Some(&node) = self.out.buffers.0.exprs.get(u32_to_usize(e.0)) else { return };
        let expr = Expr::decode(node);
        let (target, expr) = if let Ok(Expr::Match { arms, source: MatchSource::ForLoop, .. }) = expr {
            let Some(&arm_node) = self.out.buffers.0.rows.get(u32_to_usize(arms.start)) else { return };
            let Ok(arm) = Arm::decode(arm_node) else { return };
            let Some(&lp_node) = self.out.buffers.0.exprs.get(u32_to_usize(arm.body.0)) else { return };
            (arm.body, Expr::decode(lp_node))
        } else {
            (e, expr)
        };
        let Ok(Expr::Loop { body, source, cost: existing }) = expr else { return };
        let merged = if existing == LoopCost::Normal { cost } else { LoopCost::Invalid };
        if let Some(row) = self.out.buffers.0.exprs.get_mut(u32_to_usize(target.0)) {
            *row = Expr::Loop { body, source, cost: merged }.encode();
        }
    }

    fn first_pred(&self, f: &Frame) -> CfgAnswer {
        self.vals.0.get(u32_to_usize(f.base)..).unwrap_or_default().iter().find_map(|v| {
            if let V::Pred(answer) = v.v { Some(answer) } else { None }
        }).unwrap_or(CfgAnswer::Yes)
    }

    fn cfg_atom(&mut self, f: &Frame, r: Range) {
        let first = self.kid(f, 0, |v| matches!(v, V::Tok(_)));
        let has_eq = self.has_tok(f, EQ);
        let value = self.kid(f, 0, |v| matches!(v, V::Tok(STRING)));
        self.done(f);
        let parent = self.buffers.0.frames.last().copied();
        let in_composite = parent.is_some_and(|p| p.kind == CFG_COMPOSITE);
        let in_version = parent.is_some_and(|p| {
            p.kind == CFG_COMPOSITE
                && self
                    .kid(&p, 0, |v| matches!(v, V::Tok(IDENT)))
                    .is_some_and(|t| t.range.get(self.text()).unwrap_or("") == "version")
        });
        match first.and_then(|t| Some((t.token()?, t.range))) {
            Some((STRING, sr)) => {
                if in_composite {
                    self.push(V::CfgStr, NONE, sr);
                } else {
                    self.diag(DiagKind::Syntax, r);
                    self.push(V::Pred(CfgAnswer::No), NONE, r);
                }
            }
            Some((TRUE_KW, _)) if !in_version => {
                self.push(V::Pred(CfgAnswer::Yes), NONE, r);
            }
            Some((FALSE_KW, _)) if !in_version => {
                self.push(V::Pred(CfgAnswer::No), NONE, r);
            }
            Some((IDENT, name_range)) if !in_version => {
                if has_eq && value.is_none() {
                    self.push(V::Pred(CfgAnswer::No), NONE, r);
                    return;
                }
                // Copied out of the text, which an expansion lowered here may have grown.
                let alloc = self.alloc;
                let name = guard(
                    with alloc = alloc { cap::String::from_str(name_range.get(self.text()).unwrap_or("")) },
                    alloc,
                );
                let mut value_buf = crate::scratch::string(alloc);
                let mut has_value = false;
                if let Some(v) = value {
                    let t = v.range.get(self.text()).unwrap_or("");
                    if !lit::decode_str_lit(t, &mut *value_buf, alloc) {
                        self.diag(DiagKind::Syntax, v.range);
                        self.push(V::Pred(CfgAnswer::No), NONE, r);
                        return;
                    }
                    has_value = true;
                }
                let name = name.as_str();
                let name = name.strip_prefix("r#").unwrap_or(name);
                let value_text = has_value.then(|| value_buf.as_str());
                let answer = self.cfg.as_deref_mut().map_or(CfgAnswer::Need, |cfg| cfg.atom(name, value_text));
                let read = CfgRead {
                    name: Name::of(name).0,
                    value: value_text.map_or(0, |v| Name::of(v).0),
                    answer: answer == CfgAnswer::Yes,
                };
                match answer {
                    CfgAnswer::Need => with alloc = self.alloc { self.needs.atoms.value_mut().push(r) },
                    CfgAnswer::Yes | CfgAnswer::No => with alloc = self.alloc { self.out.buffers.0.cfg.push(read.encode()) },
                }
                self.push(V::Pred(answer), NONE, r);
            }
            Some((_, _)) => {
                if in_composite {
                    self.push(V::CfgBad, NONE, r);
                } else {
                    self.diag(DiagKind::Syntax, r);
                    self.push(V::Pred(CfgAnswer::No), NONE, r);
                }
            }
            None => {
                self.push(V::Pred(CfgAnswer::No), NONE, r);
            }
        }
    }

    fn cfg_composite(&mut self, f: &Frame, r: Range) {
        let op: Option<&'static str> = self.kid(f, 0, |v| matches!(v, V::Tok(IDENT))).map(|t| {
            ["all", "any", "not", "version"].into_iter().find(|it| *it == t.range.get(self.text()).unwrap_or("")).unwrap_or("")
        });
        let mut all = CfgAnswer::Yes;
        let mut any = CfgAnswer::No;
        let mut count = 0u32;
        let mut total_args = 0u32;
        let mut bad = false;
        let mut version_str: Option<Range> = None;
        let mut only = CfgAnswer::Yes;
        for v in self.vals.0.get(u32_to_usize(f.base)..).unwrap_or_default() {
            match v.v {
                V::Pred(a) => {
                    total_args = total_args.saturating_add(1);
                    count = count.saturating_add(1);
                    only = a;
                    all = match (all, a) {
                        (CfgAnswer::No, _) | (_, CfgAnswer::No) => CfgAnswer::No,
                        (CfgAnswer::Need, _) | (_, CfgAnswer::Need) => CfgAnswer::Need,
                        (CfgAnswer::Yes, CfgAnswer::Yes) => CfgAnswer::Yes,
                    };
                    any = match (any, a) {
                        (CfgAnswer::Yes, _) | (_, CfgAnswer::Yes) => CfgAnswer::Yes,
                        (CfgAnswer::Need, _) | (_, CfgAnswer::Need) => CfgAnswer::Need,
                        (CfgAnswer::No, CfgAnswer::No) => CfgAnswer::No,
                    };
                }
                V::CfgStr => {
                    total_args = total_args.saturating_add(1);
                    version_str = Some(v.range);
                }
                V::CfgBad => {
                    total_args = total_args.saturating_add(1);
                    bad = true;
                }
                V::Tok(_) | V::Expr | V::Pat | V::Type | V::Stmt | V::Name | V::NameRef(_) | V::Lifetime | V::Lit
                | V::Seg | V::Path | V::Row(_) | V::List(_) | V::Skipped(_) | V::CfgFalse | V::Ret | V::Abi
                | V::Vis | V::Else | V::Guard | V::StmtList | V::ForFields | V::RetPat | V::SpecRequires
                | V::SpecEnsures | V::SpecDecreases | V::SpecRecommends | V::EmptyUsing | V::EffectRow
                | V::RefinementPred => {}
            }
        }
        self.done(f);
        let answer = match op {
            Some("all") if !bad && version_str.is_none() => all,
            Some("any") if !bad && version_str.is_none() => any,
            Some("not") if !bad && version_str.is_none() && count == 1 => match only {
                CfgAnswer::Yes => CfgAnswer::No,
                CfgAnswer::No => CfgAnswer::Yes,
                CfgAnswer::Need => CfgAnswer::Need,
            },
            Some("version") if !bad && total_args == 1 => {
                match version_str.and_then(|sr| blaze_expand::eval_cfg_version_literal(sr.get(self.text()).unwrap_or(""))) {
                    Some(holds) => {
                        if !self.cfg.as_deref().is_some_and(Cfg::cfg_version_enabled) {
                            self.diag(DiagKind::UnstableCfgVersion, r);
                            CfgAnswer::No
                        } else if holds {
                            CfgAnswer::Yes
                        } else {
                            CfgAnswer::No
                        }
                    }
                    None => {
                        self.diag(DiagKind::Syntax, r);
                        CfgAnswer::No
                    }
                }
            }
            Some(_) | None => {
                // rustc refuses an unknown or malformed predicate; so does the lowering, by a diagnostic.
                self.diag(DiagKind::Syntax, r);
                CfgAnswer::No
            }
        };
        self.push(V::Pred(answer), NONE, r);
    }

    fn defer_condition(&mut self, op: Condition, r: Range) {
        let mut node = Node::of(0);
        node.a = idx(self.buffers.0.condition_tests.len());
        with alloc = self.scratch { self.buffers.0.condition_tests.push((op, r)) };
        self.push_node(V::Expr, node, r);
    }

    fn emit_condition(&mut self, start: u32, positive: bool) -> Option<()> {
        let start = u32_to_usize(start);
        for i in start..self.buffers.0.condition_tests.len() {
            let nodes = &self.buffers.0.condition_tests;
            let &(op, r) = nodes.get(i)?;
            let id = match op {
                Condition::Is { pat, init } => self.put_is(pat, init, r, positive),
                Condition::Paren(index) => {
                    let child = ConditionOperand::Deferred(index).resolve(nodes)?;
                    self.put_expr(Expr::Paren(child), r)
                }
                Condition::And(lhs, rhs) => {
                    let (lhs, rhs) = (lhs.resolve(nodes)?, rhs.resolve(nodes)?);
                    self.put_expr(Expr::Binary { op: BinOp::And, lhs, rhs }, r)
                }
                Condition::Emitted(_) => return None,
            };
            self.buffers.0.condition_tests.get_mut(i)?.0 = Condition::Emitted(id);
        }
        let value = self.vals.0.last_mut()?;
        value.id = value.operand().resolve(&self.buffers.0.condition_tests)?.0;
        self.buffers.0.condition_tests.truncate(start);
        Some(())
    }

    fn put_is(&mut self, pat: PatId, init: ExprId, r: Range, positive: bool) -> ExprId {
        let value = if positive {
            Expr::Let { pat, init }
        } else {
            self.boolean_match(pat, init, r)
        };
        let id = self.put_expr(value, r);
        if let Some(row) = self.out.buffers.0.exprs.get_mut(u32_to_usize(id.0)) {
            row.flags |= super::form::IS_PATTERN;
        } else {
            self.parse_error();
        }
        id
    }

    fn boolean_match(&mut self, pat: PatId, scrutinee: ExprId, r: Range) -> Expr {
        let yes = self.put_expr(Expr::Lit(Lit::Bool(true)), r);
        let no = self.put_expr(Expr::Lit(Lit::Bool(false)), r);
        let wild = self.put_pat(Pat::Wild, r);
        let arms = self.put_rows_of(&[
            (Arm { pat, guard: None, body: yes }.encode(), r),
            (Arm { pat: wild, guard: None, body: no }.encode(), r),
        ]);
        // Like Elvis, this selects a value with a generated fallback arm. Type checking
        // excludes synthetic matches from the wildcard-enum-match diagnostic.
        Expr::Match { scrutinee, arms, source: MatchSource::Elvis }
    }

    /// A non-`&&` operator closes a boolean operand. Its left spine may
    /// already have provisionally activated bindings, as in `x is A(v) &&
    /// check(v) || b`. Restore any outer bindings before reading the RHS.
    fn boolean_left_operand(&mut self, start: u32, locals: u32) {
        let Some(&(Condition::Is { init, .. }, _)) = self.buffers.0.condition_tests.get(u32_to_usize(start))
            else { return };
        if self.buffers.0.locals.len() > u32_to_usize(locals) {
            self.restore_condition_reads(u32_to_usize(init.0).saturating_add(1), locals);
            self.pop_locals(locals);
        }
        if self.emit_condition(start, false).is_none() {
            self.parse_error();
        }
    }

    fn restore_condition_reads(&mut self, first: usize, locals: u32) {
        let mut hidden = guard(Map::<u32, u32>::new(), self.scratch);
        let active = &self.buffers.0.locals;
        let mut first_pat = NONE;
        for local in active.get(u32_to_usize(locals)..).unwrap_or_default() {
            let prev = active.get(u32_to_usize(local.prev)).map_or(NONE, |p| p.pat);
            let original = hidden.get(&prev).copied().unwrap_or(prev);
            with alloc = self.scratch { hidden.insert(local.pat, original) };
            first_pat = first_pat.min(local.pat);
        }
        if first_pat != NONE {
            for row in self.out.buffers.0.exprs.iter_mut().skip(first) {
                if let Ok(Expr::Local { pat, path }) = Expr::decode(*row) {
                    if let Some(&outer) = hidden.get(&pat.0) {
                        *row = if outer == NONE {
                            Expr::Path(path)
                        } else {
                            Expr::Local { pat: PatId(outer), path }
                        }.encode();
                    }
                }
            }
            for row in self.out.buffers.0.pats.iter_mut().skip(u32_to_usize(first_pat)) {
                if let Ok(Pat::Bind { shadows: Some(pat), .. }) = Pat::decode(*row) {
                    if let Some(&outer) = hidden.get(&pat.0) {
                        row.c = outer;
                    }
                }
            }
        }
    }

    fn binary(&mut self, f: &Frame, r: Range) -> Expr {
        let lhs = self.kid(f, 0, |v| v == V::Expr);
        let rhs = self.kid(f, 1, |v| v == V::Expr);
        let op = self.vals.0.get(u32_to_usize(f.base)..).unwrap_or_default().iter().find_map(|v| {
            let k = v.token()?;
            (matches!(k, EQ | QUESTION_COLON | PIPE_GT) || bin_op(k).is_some()).then_some(k)
        });
        self.done(f);
        let (Some(lhs), Some(rhs), Some(op)) = (lhs, rhs, op) else { return Expr::Missing };
        let (lhs, rhs) = (ExprId(lhs.id), ExprId(rhs.id));
        if op == QUESTION_COLON {
            return self.elvis_op(lhs, rhs, r);
        }
        if op == PIPE_GT {
            return self.pipe_op(lhs, rhs, r);
        }
        if op == EQ {
            // An assignee that is a tuple, a slice, a tuple struct or a struct (in parentheses
            // or not) destructures; `..` alone and `_` alone stay one assignment.
            let mut place = lhs;
            for _ in 0..=self.out.buffers.0.exprs.len() {
                let Some(&row) = self.out.buffers.0.exprs.get(u32_to_usize(place.0)) else { return Expr::Missing };
                let expr = Expr::decode(row);
                if let Ok(Expr::Paren(inner)) = expr {
                    place = inner;
                    continue;
                }
                if let Ok(Expr::Struct { path, fields, .. }) = expr {
                    let Some(&path_row) = self.out.buffers.0.paths.get(u32_to_usize(path.0)) else { return Expr::Missing };
                    let range_full = PathRef::decode(path_row)
                        .is_ok_and(|p| p.lang == Some(LangItem::RangeFull));
                    if range_full && fields.len == 0 {
                        break;
                    }
                    return self.destructuring_assign(lhs, rhs);
                }
                if matches!(expr, Ok(Expr::Tuple { .. } | Expr::Array { .. } | Expr::Call { .. })) {
                    return self.destructuring_assign(lhs, rhs);
                }
                break;
            }
            return Expr::Assign { lhs, rhs };
        }
        match bin_op(op) {
            Some((op, true)) => Expr::AssignOp { op, lhs, rhs },
            Some((op, false)) => Expr::Binary { op, lhs, rhs },
            None => Expr::Missing,
        }
    }

    fn closure(&mut self, f: &Frame, r: Range) -> Expr {
        let params = self.list_of(f, L::Params).map_or(List { start: 0, len: 0 }, |l| l.0);
        let ret = self.first(f, V::Ret).map(|v| TypeId(v.id));
        let effects = self.first(f, V::EffectRow).map(|v| RowIdx(v.id));
        let body = self.first(f, V::Expr);
        self.done(f);
        let body = body.map_or_else(|| self.put_expr(Expr::Missing, r), |b| ExprId(b.id));
        let c = Closure {
            params,
            ret,
            effects,
            body,
            kind: f.coroutine_kind(),
            source: CoroutineSource::Closure,
            capture_by_value: f.flags & F_MOVE != 0,
            konst: f.flags & F_CONST != 0,
            immovable: f.flags & F_STATIC != 0,
        };
        let row = self.put_row(c.encode(), r);
        Expr::Closure { row }
    }

    fn stmt_list(&mut self, f: &Frame, r: Range) {
        with alloc = self.scratch { self.stmt_list_in(f, r) }
    }

    fn stmt_list_in(&mut self, f: &Frame, r: Range) using alloc: Alloc<'_> {
        // The items declared in the block: rows of the scope, in order.
        let mut items = crate::scratch::vector::<(Node, Range)>(alloc);
        let scope = self.scope();
        for i in u32_to_usize(f.base)..self.vals.0.len() {
            let Some(&v) = self.vals.0.get(i) else { break };
            if let V::Skipped(kind) = v.v {
                if !is_item(kind) {
                    continue;
                }
                let mut n = v.node;
                n.tag = u16::from(kind);
                items.push((n, v.range));
            }
        }
        let mut rows = crate::scratch::vector::<(Node, Range)>(alloc);
        for (n, range) in items.iter() {
            let name = (n.a != NONE).then(|| self.name(Range::new(n.a, n.b)));
            let item = LocalItem { syntax: n.tag, name, range: BodyRange::building(*range), scope: Some(scope) };
            rows.push((item.encode(ROW_LOCAL_ITEM), *range));
        }
        let item_rows = self.put_rows_of(&rows);
        self.has_local_items |= item_rows.len != 0;
        // Which text wrote the block (crate::body::scope_origin): `r` starts at its `{`.
        let origin = self.origin_of_block(r.start);
        let Some(s) = self.out.buffers.0.scopes.get_mut(u32_to_usize(scope.0)) else { self.parse_error(); return };
        s.b = item_rows.start;
        s.c = item_rows.len;
        origin.write(s);
        // The statements, and the tail: the last expression with nothing after it.
        let last_stmt = self.vals.0.get(u32_to_usize(f.base)..).unwrap_or_default()
            .iter()
            .rposition(|v| matches!(v.v, V::Stmt | V::Expr) || matches!(v.v, V::Skipped(k) if is_item(k)));
        let mut tail = None;
        let mut ids = crate::scratch::vector::<u32>(alloc);
        let mut item_at = 0u32;
        for (i, v) in self.vals.0.get(u32_to_usize(f.base)..).unwrap_or_default().iter().enumerate() {
            match v.v {
                V::Stmt => ids.push(v.id),
                V::Expr if Some(i) == last_stmt => tail = Some(ExprId(v.id)),
                V::Expr => {
                    let id = idx(self.out.buffers.0.stmts.len());
                    with alloc = self.alloc { self.out.buffers.0.stmts.push(Stmt::Expr { expr: ExprId(v.id), semi: false }.encode()) };
                    ids.push(id);
                }
                V::Skipped(k) if is_item(k) => {
                    let id = idx(self.out.buffers.0.stmts.len());
                    with alloc = self.alloc { self.out.buffers.0.stmts.push(Stmt::Item { row: RowIdx(item_rows.start.saturating_add(item_at)) }.encode()) };
                    item_at = item_at.saturating_add(1);
                    ids.push(id);
                }
                V::Tok(_) | V::Pat | V::Type | V::Name | V::NameRef(_) | V::Lifetime | V::Lit | V::Seg | V::Path
                | V::Row(_) | V::List(_) | V::Skipped(_) | V::CfgFalse | V::Pred(_) | V::CfgStr | V::CfgBad
                | V::Ret | V::Abi | V::Vis | V::Else | V::Guard | V::StmtList | V::ForFields | V::RetPat
                | V::SpecRequires | V::SpecEnsures | V::SpecDecreases | V::SpecRecommends | V::EmptyUsing
                | V::EffectRow | V::RefinementPred => {}
            }
        }
        self.done(f);
        // Pop any `errdefer` flags scoped to this block and disarm them on normal completion
        // (or conditionally on `Try::branch(tail)` at a return boundary).
        let scope_depth = idx(self.buffers.0.scopes.len());
        let mut local_errdefers = crate::scratch::vector::<PatId>(alloc);
        while self.buffers.0.errdefers.last().is_some_and(|&(d, p)| p.0 != NONE && d == scope_depth) {
            if let Some((_, pat)) = self.buffers.0.errdefers.pop() {
                local_errdefers.push(pat);
            }
        }
        if !local_errdefers.is_empty() {
            // An async block owns its return value. For an async closure the async
            // flag lives on the closure, and its body is an ordinary block.
            let return_boundary = self.buffers.0.frames.as_slice().split_last().is_some_and(|(block, outer)| {
                if block.kind != BLOCK_EXPR || block.flags & (F_TRY | F_GEN | F_CONST) != 0 {
                    return false;
                }
                block.flags & F_ASYNC != 0 || outer.split_last().is_some_and(|(owner, ancestors)| {
                    (owner.kind == CLOSURE_EXPR
                        && owner.flags & (F_GEN | F_CONST) == 0
                        && (self.mode == Mode::Body || owner.flags & F_ASYNC != 0))
                        || (owner.kind == FN && self.mode == Mode::Body && ancestors.len() == self.root_depth)
                })
            });
            match tail {
                Some(t) => {
                    tail = Some(self.errdefer_wrap_tail(t, local_errdefers.as_slice(), return_boundary, r));
                }
                None => {
                    self.errdefer_disarm_stmts(local_errdefers.as_slice(), r, &mut *ids);
                }
            }
        }
        let stmts = self.put_ids_of(&ids);
        let mut node = Node::of(0);
        node.a = stmts.start;
        node.b = stmts.len;
        node.c = opt(tail.map(|t| t.0));
        node.d = scope.0;
        self.push_node(V::StmtList, node, r);
    }

    /// Inspect only immediate children after the unsafe keyword. An attribute,
    /// nested body or function parameter cannot contribute hazard names.
    fn unsafe_hazards(&self, f: &Frame) -> UnsafeHazards {
        let Some(values) = self.vals.0.get(u32_to_usize(f.base)..) else {
            return UnsafeHazards::Invalid;
        };
        let mut children = values.iter().take_while(|v| v.v != V::Tok(FN_KW));
        if !children.any(|v| v.v == V::Tok(UNSAFE_KW)) {
            return UnsafeHazards::Unscoped;
        }
        let Some(open) = children.next().filter(|v| v.v == V::Tok(L_PAREN)) else {
            return UnsafeHazards::Unscoped;
        };
        if open.range.get(self.text()) != Some("(") {
            return UnsafeHazards::Invalid;
        }
        let mut hazards = parser::UnsafeHazardSet::EMPTY;
        loop {
            let Some(hazard) = children.next().filter(|v| v.v == V::Tok(IDENT))
                .and_then(|v| v.range.get(self.text())).and_then(parser::UnsafeHazard::from_name)
            else { return UnsafeHazards::Invalid };
            hazards = hazards.insert(hazard);
            let Some(delimiter) = children.next() else { return UnsafeHazards::Invalid };
            let Some(kind) = delimiter.token() else { return UnsafeHazards::Invalid };
            if delimiter.range.get(self.text()) != kind.fixed_text() {
                return UnsafeHazards::Invalid;
            }
            if kind == SyntaxKind::R_PAREN {
                return UnsafeHazards::Scoped(hazards);
            }
            if !matches!(kind, PIPE | COMMA) {
                return UnsafeHazards::Invalid;
            }
        }
    }

    fn block(&mut self, f: &Frame, r: Range) {
        let list = self.first(f, V::StmtList);
        let is_ghost = self.has_tok(f, GHOST_KW);
        let is_proof = self.has_tok(f, PROOF_KW);
        let hazards = if f.flags & F_UNSAFE != 0 {
            self.unsafe_hazards(f)
        } else {
            UnsafeHazards::Unscoped
        };
        self.done(f);
        let Some(list) = list else {
            let e = self.put_expr(Expr::Missing, r);
            self.push(V::Expr, e.0, r);
            return;
        };
        let stmts = List { start: list.node.a, len: list.node.b };
        let tail = unopt(list.node.c).map(ExprId);
        let scope = ScopeId(list.node.d);
        if f.flags & (F_ASYNC | F_GEN) != 0 {
            let body = self.put_expr(Expr::Block { stmts, tail, scope, kind: BlockKind::Plain }, r);
            let c = Closure {
                params: List { start: 0, len: 0 },
                ret: None,
                effects: None,
                body,
                kind: f.coroutine_kind(),
                source: CoroutineSource::Block,
                capture_by_value: f.flags & F_MOVE != 0,
                konst: false,
                immovable: false,
            };
            let row = self.put_row(c.encode(), r);
            let e = self.put_expr(Expr::Closure { row }, r);
            self.push(V::Expr, e.0, r);
            return;
        }
        let kind = if is_ghost {
            BlockKind::Ghost
        } else if is_proof {
            BlockKind::Proof
        } else if f.flags & F_UNSAFE != 0 {
            BlockKind::Unsafe
        } else if f.flags & F_CONST != 0 {
            BlockKind::Const
        } else if f.flags & F_TRY != 0 {
            BlockKind::Try
        } else {
            BlockKind::Plain
        };
        let tail = if kind == BlockKind::Try { Some(self.try_block_tail(tail, r)) } else { tail };
        let e = self.put_expr(Expr::Block { stmts, tail, scope, kind }, r);
        if hazards != UnsafeHazards::Unscoped {
            if hazards == UnsafeHazards::Invalid {
                self.diag(DiagKind::Syntax, r);
            }
            let Some(row) = self.out.buffers.0.exprs.get_mut(e.ix()) else { self.parse_error(); return };
            row.e = hazards.code();
        }
        if f.flags & F_LOOP != 0 {
            self.loop_target = e.0;
        }
        self.push(V::Expr, e.0, r);
    }

    fn macro_call(&mut self, f: &Frame, r: Range) {
        let path = self.first(f, V::Path);
        let input = self.first(f, V::Skipped(TOKEN_TREE)).map_or(Range::new(r.end, r.end), |v| v.range);
        self.done(f);
        let Some(path) = path else { return };
        let path = PathIdx(path.id);
        let place = match self.parent_kind() {
            Some(MACRO_PAT) => MacroPlace::Pat,
            Some(MACRO_TYPE) => MacroPlace::Type,
            Some(STMT_LIST | MACRO_STMTS) => MacroPlace::Stmt,
            Some(MACRO_EXPR) => MacroPlace::Expr,
            Some(_) | None => MacroPlace::Item,
        };
        let mut why = Why::Kind;
        // `format_args!` and its kin stay one node, their template parsed here (`fmt`): by
        // name, written plainly or through `$crate`, `core` or `std` as the library's own
        // macros write it. While expanding, the expander's `format_args!` gives
        // `builtin # format_args(..)` (its template expanded first), whose arguments are then
        // lowered from the expansion's words like any expression: an argument written in an
        // expansion (`$crate::format_args!(..)`) is never read again from text.
        if !self.expanding && matches!(place, MacroPlace::Expr | MacroPlace::Stmt) {
            if let Some(name) = self.format_args_name(path) {
                match self.format_args(name == "format_args_nl", input, r) {
                    Ok(e) => {
                        self.push(V::Expr, e.0, r);
                        return;
                    }
                    Err(w) => why = w,
                }
            }
        }
        // `asm!`, `naked_asm!` and `global_asm!` are decided by what the call's path resolves
        // to, never by its spelling: the expander writes the builtin's form (`builtin # asm(..)`
        // and its kin) only when the path names the library's builtin, and `asm.rs` lowers it or,
        // for `global_asm`, refuses it (`Why::Asm`). A user macro of the same name expands as
        // itself.
        // A statement of a block, `m!(..);` among them, expands to statements (Rust's rule
        // for a call in statement position); every other place to its own fragment.
        // A BRACED call that is its block's tail (`fn f() -> T { m! { .. } }`, the parser's
        // `MACRO_EXPR` straight under the statement list, std's `current_os_id` on
        // `cfg_select!`) is a statement too: the Reference, "Macros": "When used as an item or
        // a statement, the MacroInvocationSemi form is used where a semicolon is required at
        // the end when not using curly braces", so a braced call needs no `;` to be one; its
        // expansion is statements whose last expression, with nothing after it, is the block's
        // tail (`stmt_list`). A tail call in parentheses or brackets stays an expression in a
        // block, while ANY direct call inside `MACRO_STMTS` (already inside a statement-position
        // macro expansion, e.g. `cmov`'s `cseleq64!();` expanding to unbraced `cseleq!(...)` with
        // no trailing `;`) remains in statement position.
        let grand = self.buffers.0.frames.iter().rev().nth(1).map(|f| f.kind);
        let braced_tail = place == MacroPlace::Expr
            && grand == Some(STMT_LIST)
            && input.get(self.text()).unwrap_or("").starts_with('{');
        let in_stmt = place == MacroPlace::Stmt
            || braced_tail
            || place == MacroPlace::Expr && matches!(grand, Some(EXPR_STMT | MACRO_STMTS));
        let fragment = match place {
            MacroPlace::Pat => blaze_expand::Fragment::Pat,
            MacroPlace::Type => blaze_expand::Fragment::Type,
            MacroPlace::Expr | MacroPlace::Stmt | MacroPlace::Item => {
                if in_stmt { blaze_expand::Fragment::Stmts } else { blaze_expand::Fragment::Expr }
            }
        };
        let path_range = self.path_range(path, r);
        let request = Request { range: r, path, path_range, input, place, fragment };
        if !self.expanding || place == MacroPlace::Item || why != Why::Kind {
            self.request = None;
            self.unexpanded(request, why);
            return;
        }
        self.request = Some(request);
    }

    /// The range of a path's text: from the call's start to its last segment's name.
    fn path_range(&self, p: PathIdx, call: Range) -> Range {
        let end = self
            .segment_name(p, usize::MAX)
            .and_then(|name| self.out.buffers.0.name_ranges.get(u32_to_usize(name.0)))
            .map_or(call.start, |range| range.end);
        Range::new(call.start, end.max(call.start))
    }

    /// The name of segment `i` of a path (`usize::MAX` for the last).
    /// Invalid rows and unnamed segments cannot resolve to a library macro.
    fn segment_name(&self, p: PathIdx, i: usize) -> Option<NameIdx> {
        let path = PathRef::decode(*self.out.buffers.0.paths.get(u32_to_usize(p.0))?).ok()?;
        let len = u32_to_usize(path.segments.len);
        let i = if i == usize::MAX { len.checked_sub(1)? } else { i };
        if i >= len {
            return None;
        }
        let row = u32_to_usize(path.segments.start).checked_add(i)?;
        Segment::decode(*self.out.buffers.0.rows.get(row)?).ok()?.name
    }

    /// `format_args`, `format_args_nl` or `const_format_args` when the path names one of
    /// them.
    fn format_args_name(&self, p: PathIdx) -> Option<&'static str> {
        self.library_macro(p, &["format_args", "format_args_nl", "const_format_args"])
    }

    /// The one of `names` the path names as the library's macro: one plain segment, or a path
    /// from `$crate`, `core` or `std` (`core::arch::asm`).
    ///
    /// KNOWN GAP (rule 4): this reads the path's SPELLING. It is asked only when the machine has
    /// no expander (`!self.expanding`, [`Self::macro_call`]): an expanding lowering hands every
    /// call to the expander, which resolves the path in the macro namespace and writes
    /// `builtin # format_args(..)` only for the library's builtin. Without an expander the
    /// machine holds no macro-namespace answer ([`crate::body::Cfg`] and [`crate::body::ValueNames`] are
    /// its only queries), so a user `macro_rules! format_args` or a `use .. as format_args`
    /// is read as the builtin here. The answer belongs to blaze-scope's
    /// `Names::macro_definition` (resolve.rs), reached through [`crate::body::by_name::MacroNames`].
    fn library_macro(&self, p: PathIdx, names: &[&'static str]) -> Option<&'static str> {
        let path = PathRef::decode(*self.out.buffers.0.paths.get(u32_to_usize(p.0))?).ok()?;
        let text = |name: NameIdx| self.out.buffers.0.name_ranges.get(u32_to_usize(name.0))?.get(self.text());
        match path.segments.len {
            1 => {}
            // An expansion's body word keeps `$crate` as written, its crate in its mark
            // (blaze-expand's `body_words`); a macro-written item's text writes another crate's
            // `$crate` as `crate`, its crate in that word's mark (blaze-scope crate_roots
            // `root_mark`, read by the one rule `root_by_mark`).
            2 | 3 => {
                let first = self.segment_name(p, 0)?;
                let word = text(first)?;
                let root_of_a_crate = word == "crate"
                    && matches!(
                        crate::body::mark_site::root_by_mark(word, self.mark_at(self.out.buffers.0.name_ranges.get(u32_to_usize(first.0))?.start)),
                        crate::body::mark_site::Root::Crate(_)
                    );
                if !(matches!(word, "$crate" | "core" | "std") || root_of_a_crate) {
                    return None;
                }
            }
            _ => return None,
        }
        let name = text(self.segment_name(p, usize::MAX)?)?;
        names.iter().copied().find(|it| *it == name)
    }

    fn valid_fn_abi(&self, f: &Frame) -> bool {
        let Some((keyword, tail)) = self.vals.0.get(u32_to_usize(f.base)..).and_then(|vs| vs.split_first()) else {
            return false;
        };
        if keyword.v != V::Tok(SyntaxKind::EXTERN_KW) || keyword.range.get(self.text()) != Some("extern") {
            return false;
        }
        let [abi] = tail else { return tail.is_empty() };
        abi.v == V::Tok(STRING) && abi.range.start >= keyword.range.end
            && abi.range.get(self.text()).is_some_and(|text| {
                matches!(parser::LexedStr::single_token(crate::parser_edition(self.edition), text), Some((STRING, None)))
            })
    }

    fn fn_decoration(&self, kind: SyntaxKind, range: Range) -> SyntaxKind {
        if range.get(self.text()).is_some_and(|text| {
            parser::valid_fn_decoration(kind, crate::parser_edition(self.edition), text)
        }) {
            kind
        } else {
            ERROR
        }
    }

    fn fn_header_flags(&mut self, f: &Frame) -> Option<u32> {
        use parser::FnQualifier;
        let hazards = self.unsafe_hazards(f);
        let values = self.vals.0.get(u32_to_usize(f.base)..)?;
        // Preserve Invalid even for a recovered empty list. Only skip the
        // malformed list; the surrounding header must still pass fold_header.
        let mut rejected = 0..0;
        if hazards == UnsafeHazards::Invalid {
            let start = values.iter().position(|v| v.v == V::Tok(UNSAFE_KW))?.checked_add(1)?;
            let (open, tail) = values.get(start..)?.split_first()?;
            if open.v != V::Tok(L_PAREN) || open.range.get(self.text()) != Some("(") {
                return None;
            }
            let edition = crate::parser_edition(self.edition);
            let mut end = start.checked_add(1)?;
            for v in tail {
                let Some(kind) = v.token() else { break };
                let word = v.range.get(self.text())?;
                if kind == IDENT {
                    // A replayed qualifier must never disappear into an unclosed list.
                    if FnQualifier::from_word(word, edition).is_some()
                        || !matches!(parser::LexedStr::single_token(edition, word), Some((IDENT, None)))
                    {
                        return None;
                    }
                } else if !matches!(kind, PIPE | COMMA | SyntaxKind::R_PAREN)
                    || kind.fixed_text() != Some(word)
                {
                    break;
                }
                end = end.checked_add(1)?;
                if kind == SyntaxKind::R_PAREN {
                    break;
                }
            }
            rejected = start..end;
        }
        let children = values.iter().enumerate().filter(|(i, _)| !rejected.contains(i)).map(|(_, v)| {
            if let V::Skipped(kind @ (ATTR | VISIBILITY | DOC_COMMENT | SyntaxKind::IMPL_RESTRICTION)) = v.v {
                self.fn_decoration(kind, v.range)
            } else if v.v == V::Abi {
                ABI
            } else if v.v == V::Vis {
                self.fn_decoration(VISIBILITY, v.range)
            } else if v.v == V::Row(ROW_ATTR) {
                ATTR
            } else if let V::Tok(kind) = v.v {
                if kind == IDENT || ((FnQualifier::is_header_keyword(kind) || FnQualifier::is_hazard_token(kind))
                    && kind.fixed_text().is_some_and(|word| v.range.get(self.text()) == Some(word)))
                {
                    kind
                } else {
                    ERROR
                }
            } else {
                ERROR
            }
        });
        let flags = FnQualifier::fold_header(children, sig::with_fn_mode(0, FnMode::Exec), |flags, q| {
            match q {
                FnQualifier::Ghost | FnQualifier::Spec => sig::with_fn_mode(flags, FnMode::Spec),
                FnQualifier::Proof => sig::with_fn_mode(flags, FnMode::Proof),
                FnQualifier::Pure => flags | sig::PURE,
                FnQualifier::Comptime => flags | sig::COMPTIME,
                FnQualifier::Default => flags | sig::DEFAULT,
                FnQualifier::Final => flags,
                FnQualifier::Const => flags | sig::CONST,
                FnQualifier::Async => flags | sig::ASYNC,
                FnQualifier::Gen => flags | sig::GEN,
                FnQualifier::Unsafe => flags | sig::UNSAFE,
                FnQualifier::Safe => flags | sig::SAFE,
                FnQualifier::Extern => flags | sig::EXTERN,
            }
        })?;
        if flags & sig::UNSAFE == 0 {
            return Some(flags);
        }
        if hazards == UnsafeHazards::Invalid {
            let first = values.get(rejected.start)?;
            let last = values.get(rejected.end.checked_sub(1)?)?;
            self.diag(DiagKind::Syntax, Range::new(first.range.start, last.range.end));
        }
        Some(flags | (hazards.code() << sig::HAZARD_SHIFT))
    }

    fn signature_root(&mut self, f: &Frame, item: ItemKind) {
        with alloc = self.scratch { self.signature_root_in(f, item) }
    }

    fn signature_root_in(&mut self, f: &Frame, item: ItemKind) using alloc: Alloc<'_> {
        let mut root = SignatureFacts::default();
        let attr_start = idx(self.out.buffers.0.rows.len());
        // Only attributes can be placed immediately. Machine states follow any
        // duplicated parameters, then the helpers, regardless of child order.
        let mut states = crate::scratch::vector::<usize>(alloc);
        let mut helpers = crate::scratch::vector::<(usize, SyntaxKind)>(alloc);
        for i in u32_to_usize(f.base)..self.vals.0.len() {
            let Some(&v) = self.vals.0.get(i) else { break };
            match v.v {
                V::Row(ROW_ATTR) => {
                    self.put_row(v.node, v.range);
                }
                V::Row(ROW_MACHINE_STATE) if item == ItemKind::Machine => states.push(i),
                V::Skipped(kind) if item == ItemKind::Machine && is_item(kind) => helpers.push((i, kind)),
                V::Skipped(BLOCK_EXPR) if root.block.is_none() => root.block = Some(v.range),
                V::Skipped(IMPL_DELEGATE) if root.delegate.is_none() => root.delegate = Some(v.range),
                V::Vis if root.vis.is_none() => root.vis = Some((v.node.flags, v.node.a)),
                V::Name if root.name.is_none() => root.name = Some(v.id),
                V::Ret if root.ret.is_none() => root.ret = Some(v.id),
                V::EffectRow if root.effect_row.is_none() => root.effect_row = Some(v.id),
                V::Abi if root.abi.is_none() => root.abi = Some(v),
                V::Type if root.t0.is_none() => root.t0 = Some(v.id),
                V::Type if root.t1.is_none() => root.t1 = Some(v.id),
                V::List(kind) => {
                    let l = List { start: v.id, len: v.node.a };
                    match kind {
                        L::GParams if root.generics.is_none() => root.generics = Some(l),
                        L::Where if root.where_.is_none() => root.where_ = Some(l),
                        L::Params if root.params.is_none() => root.params = Some(l),
                        L::UsingParams if root.using_params.is_none() => root.using_params = Some(l),
                        L::Fields(shape) if root.fields.is_none() => root.fields = Some((l, Some(shape))),
                        L::Variants if root.fields.is_none() => root.fields = Some((l, None)),
                        L::Bounds if root.bounds.is_none() => root.bounds = Some(l),
                        L::Items if root.items.is_none() => root.items = Some(l),
                        L::Exprs | L::Arms | L::Params | L::UsingParams | L::GArgs | L::Bounds
                        | L::GParams | L::Where | L::Fields(_) | L::Variants | L::Inits | L::PatFields
                        | L::Items | L::Names => {}
                    }
                }
                V::EmptyUsing => root.flags |= sig::EXPLICIT_EMPTY_USING,
                V::Tok(FOR_KW) => root.has_for = true,
                V::Tok(k) => {
                    root.flags |= if item == ItemKind::Fn {
                        0
                    } else if k == EQ && item == ItemKind::Trait {
                        sig::TRAIT_ALIAS
                    } else {
                        SIG_FLAGS.get(usize::from(u16::from(k))).copied().unwrap_or(0)
                    };
                }
                V::Expr | V::Pat | V::Type | V::Stmt | V::Name | V::NameRef(_) | V::Lifetime | V::Lit | V::Seg
                | V::Path | V::Row(_) | V::Skipped(_) | V::CfgFalse | V::Pred(_) | V::CfgStr | V::CfgBad | V::Ret
                | V::Abi | V::Vis | V::Else | V::Guard | V::StmtList | V::ForFields | V::RetPat | V::SpecRequires
                | V::SpecEnsures | V::SpecDecreases | V::SpecRecommends | V::EffectRow | V::RefinementPred => {}
            }
        }
        let attrs = List { start: attr_start, len: idx(self.out.buffers.0.rows.len()).saturating_sub(attr_start) };
        let name = root.name.unwrap_or(NONE);
        let params = match (root.params, root.using_params) {
            (Some(p), Some(u)) if u.len > 0 => {
                // Both source lists stay serialized, even when already adjacent.
                let start = idx(self.out.buffers.0.rows.len());
                let Some(len) = p.len.checked_add(u.len) else { self.parse_error(); return };
                with alloc = self.alloc {
                    self.out.buffers.0.rows.reserve(u32_to_usize(len));
                    self.out.buffers.0.row_ranges.reserve(u32_to_usize(len));
                }
                for list in [p, u] {
                    let Some(end) = list.start.checked_add(list.len) else { self.parse_error(); return };
                    for i in u32_to_usize(list.start)..u32_to_usize(end) {
                        let Some(&node) = self.out.buffers.0.rows.get(i) else { self.parse_error(); return };
                        let Some(&range) = self.out.buffers.0.row_ranges.get(i) else { self.parse_error(); return };
                        self.put_row(node, range);
                    }
                }
                Some(List { start, len })
            }
            (None, Some(u)) if u.len > 0 => Some(u),
            (p, _) => p,
        };
        let body = root.block.is_some() || f.flags & F_EQ != 0;
        if let (ItemKind::Fn, Some(block)) = (item, root.block) {
            set_word(&mut self.out.head, head::FN_TEXT_PREFIX, block.start);
        }
        let mut flags = root.flags;
        if item == ItemKind::Fn {
            let Some(header) = self.fn_header_flags(f) else { self.parse_error(); return };
            flags |= header;
        } else if root.abi.is_some() {
            flags |= sig::EXTERN;
        }
        let delegate = if item == ItemKind::Impl {
            root.delegate.and_then(|range| {
                let raw = range.get(self.text())?;
                let after_by = raw.strip_prefix("by")?;
                let trimmed = after_by.trim();
                if trimmed.is_empty() {
                    return None;
                }
                let lead = after_by.len().checked_sub(after_by.trim_start().len())?;
                let start = range.start.checked_add(2)?.checked_add(idx(lead))?;
                let end = start.checked_add(idx(trimmed.len()))?;
                Some((start, end))
            })
        } else {
            None
        };
        if matches!(item, ItemKind::Fn | ItemKind::Const | ItemKind::Static) && body {
            flags |= sig::HAS_BODY;
        }
        if params.is_some_and(|p| self.variadic(p)) {
            flags |= sig::VARIADIC;
        }
        let machine_row = if item == ItemKind::Machine {
            let start = idx(self.out.buffers.0.rows.len());
            for &i in states.iter() {
                let Some(&v) = self.vals.0.get(i) else { break };
                self.put_row(v.node, v.range);
            }
            let states = List { start, len: idx(states.len()) };
            let start = idx(self.out.buffers.0.rows.len());
            for &(i, kind) in helpers.iter() {
                let Some(&v) = self.vals.0.get(i) else { break };
                let name_range = Range::new(v.node.a, v.node.b);
                let item_name = (name_range.start != NONE).then(|| self.name(name_range));
                let item = LocalItem {
                    syntax: u16::from(kind),
                    name: item_name,
                    range: BodyRange::building(Range::new(0, 0)),
                    scope: None,
                };
                self.put_row(item.encode(ROW_ASSOC), v.range);
            }
            let helper_items = List { start, len: idx(helpers.len()) };
            let mi = MachineItem { name: unopt(name).map(NameIdx), states, items: helper_items };
            let r = self.range_of(f);
            Some(self.put_row(mi.encode(), r).0)
        } else {
            None
        };
        self.done(f);
        let h = &mut self.out.head;
        set_word(h, head::SYNTAX, u32::from(u16::from(f.kind)));
        set_word(h, head::FLAGS, flags);
        set_word(h, head::EFFECT_ROW, opt(root.effect_row));
        set_word(h, head::MACHINE, opt(machine_row));
        if let Some((start, end)) = delegate {
            set_pair(h, head::DELEGATE, start, end);
        }
        let set_list = |h: &mut Head, word: usize, l: Option<List>| {
            if let Some(l) = l {
                set_pair(h, word, l.start, l.len);
            }
        };
        set_list(h, head::ATTRS, Some(attrs));
        set_list(h, head::GENERICS, root.generics);
        set_list(h, head::WHERE, root.where_);
        set_list(h, head::PARAMS, params);
        set_list(h, head::BOUNDS, root.bounds);
        set_list(h, head::ITEMS, root.items);
        if let Some((l, shape)) = root.fields {
            set_list(h, head::FIELDS, Some(l));
            set_word(h, head::SHAPE, shape.map_or(NONE, |s| u32::from(shape_bits(s))));
        } else if matches!(item, ItemKind::Struct | ItemKind::Union) {
            set_word(h, head::SHAPE, u32::from(shape_bits(Shape::Unit)));
        }
        set_word(h, head::NAME, name);
        let (vis_code, vis_path) = root.vis.unwrap_or_else(|| Vis::Private.encode(false));
        set_pair(h, head::VIS, u32::from(vis_code), vis_path);
        if let Some(abi) = root.abi {
            let (start, end) =
                if abi.node.a == 1 { (abi.range.start, abi.range.end) } else { (NONE - 1, NONE - 1) };
            set_pair(h, head::ABI, start, end);
        }
        match item {
            ItemKind::Fn => set_word(h, head::TY, opt(root.ret)),
            ItemKind::Impl if root.has_for => {
                set_word(h, head::TRAIT, opt(root.t0));
                set_word(h, head::SELF_TY, opt(root.t1));
            }
            ItemKind::Impl => set_word(h, head::SELF_TY, opt(root.t0)),
            ItemKind::Type | ItemKind::Const | ItemKind::Static => set_word(h, head::TY, opt(root.t0)),
            ItemKind::Struct | ItemKind::Enum | ItemKind::Union | ItemKind::Trait | ItemKind::Mod
            | ItemKind::Use | ItemKind::MacroDef | ItemKind::MacroCall | ItemKind::ExternBlock
            | ItemKind::ExternCrate | ItemKind::Variant | ItemKind::Field | ItemKind::MacroRules
            | ItemKind::TraitAlias | ItemKind::Machine => {}
        }
        // `#[repr(..)]`: the row of the attribute, read by layout. `attrs` are the rows
        // the root scan just wrote: one that does not read back is a bug of this
        // lowering, never an attribute skipped (a lost `repr` is the default layout).
        for i in attrs.start..attrs.start.saturating_add(attrs.len) {
            let Some(&row) = self.out.buffers.0.rows.get(u32_to_usize(i)) else { self.parse_error(); return };
            let Ok(a) = Attr::decode(row, Lens::BUILDING) else { self.parse_error(); return };
            let Some(path) = a.path.raw().get(self.text()) else { self.parse_error(); return };
            // Match the outline's raw-identifier normalization. A malformed
            // attribute must not replace a preceding repr row in the head.
            if matches!(path, "repr" | "r#repr") {
                if a.meta != AttrMeta::Tokens
                    || !a.args.raw().get(self.text()).is_some_and(|s| s.starts_with('(') && s.ends_with(')'))
                {
                    self.diag(DiagKind::Syntax, a.path.raw());
                    continue;
                }
                set_word(&mut self.out.head, head::REPR, i);
            }
        }
    }

    /// Binds the return-value name (`r` from `-> (r: T)` or synthetic `result`) inside an
    /// `ensures` [`SPEC_CLAUSE`]'s temporary local scope.
    fn bind_ensures_ret(&mut self, range: Range) {
        let Some(fn_idx) = self.buffers.0.frames.len().checked_sub(2) else { return };
        let Some(&frame) = self.buffers.0.frames.get(fn_idx) else { return };
        if fn_idx != self.root_depth || frame.kind != FN {
            return;
        }
        let fn_base = u32_to_usize(frame.base);
        let existing_ret_pat = self.vals.0.get(fn_base..).unwrap_or_default().iter().find_map(|v| (v.v == V::RetPat).then_some(v.id));
        let (pat_id, name_hash) = if let Some(pid) = existing_ret_pat {
            let Some(&row) = self.out.buffers.0.pats.get(u32_to_usize(pid)) else { self.parse_error(); return };
            let key = if let Ok(Pat::Bind { name, .. }) = Pat::decode(row) {
                self.local_key(name)
            } else {
                Name::of("result").0
            };
            (pid, key)
        } else if frame.aux != NONE {
            (frame.aux, Name::of("result").0)
        } else {
            let name = self.synth_name("result", range);
            let pat = self.put_pat(
                Pat::Bind {
                    ann: BindAnn { by_ref: None, mutable: false },
                    name,
                    sub: None,
                    shadows: None,
                    ty: None,
                },
                Range::new(range.start, range.start),
            );
            (pat.0, Name::of("result").0)
        };
        let Some(owner) = self.buffers.0.frames.get_mut(fn_idx) else { return };
        owner.aux = pat_id;
        let prev = self.buffers.0.top.get(&name_hash).copied().unwrap_or(NONE);
        self.push_local(name_hash, pat_id, prev);
    }

    fn body_root(&mut self, f: &Frame, r: Range, item: ItemKind) {
        with alloc = self.scratch { self.body_root_in(f, r, item) }
    }

    fn body_root_in(&mut self, f: &Frame, r: Range, item: ItemKind) using alloc: Alloc<'_> {
        set_word(&mut self.out.head, head::SYNTAX, u32::from(u16::from(f.kind)));
        match item {
            ItemKind::Fn => {
                let params = self.list_of(f, L::Params).map(|l| l.0);
                let using_params = self.list_of(f, L::UsingParams).map(|l| l.0);
                if let Some(list) = params {
                    set_pair(&mut self.out.head, head::BODY_PARAM_ROWS, list.start, list.len);
                }
                let body = self.first(f, V::Expr);
                let ret = self.first(f, V::Ret).map_or(NONE, |v| v.id);
                let ret_pat = self.first(f, V::RetPat).map_or(NONE, |v| v.id);
                // Each clause occurs once (grammar/verify.rs). Its ids are already contiguous.
                for (kind, word) in [
                    (V::SpecRequires, head::REQUIRES),
                    (V::SpecEnsures, head::ENSURES),
                    (V::SpecDecreases, head::DECREASES),
                    (V::SpecRecommends, head::RECOMMENDS),
                ] {
                    if let Some(v) = self.first(f, kind) {
                        set_pair(&mut self.out.head, word, v.id, v.node.a);
                    }
                }
                let Some(header) = self.fn_header_flags(f) else { self.parse_error(); return };
                let body_flags = header & (sig::FN_MODE_MASK | sig::ASYNC | sig::GEN | sig::PURE
                    | sig::COMPTIME | sig::UNSAFE | sig::HAZARD_MASK);
                self.done(f);
                if f.flags & (F_ASYNC | F_GEN) != 0 {
                    set_word(&mut self.out.head, head::TY, ret);
                }
                set_word(&mut self.out.head, head::FLAGS, body_flags);
                let ensures_ret = if f.aux != NONE { f.aux } else { ret_pat };
                set_word(&mut self.out.head, head::ENSURES_RET, ensures_ret);
                let Some(body) = body else { return };
                let params = params.unwrap_or(List { start: 0, len: 0 });
                let mut pats = crate::scratch::vector::<u32>(alloc);
                // The rows `param_list` wrote (`put_rows(f, ROW_PARAM)`): one that does not read
                // back is a bug of this lowering, never a parameter skipped (the later ones
                // would shift onto the wrong patterns).
                for list in core::iter::once(params).chain(using_params) {
                    let Some(end) = list.start.checked_add(list.len) else { self.parse_error(); return };
                    for i in list.start..end {
                        let Some(&row) = self.out.buffers.0.rows.get(u32_to_usize(i)) else { self.parse_error(); return };
                        let Ok(p) = Param::decode(row) else { self.parse_error(); return };
                        pats.push(opt(p.pat.map(|p| p.0)));
                    }
                }
                let (root, pats) = if f.flags & (F_ASYNC | F_GEN) != 0 {
                    self.coroutine_fn(f.coroutine_kind(), &pats, ExprId(body.id), r)
                } else {
                    (ExprId(body.id), self.put_ids_of(&pats))
                };
                set_word(&mut self.out.head, head::ROOT, root.0);
                set_pair(&mut self.out.head, head::PARAMS, pats.start, pats.len);
            }
            ItemKind::Const | ItemKind::Static => {
                let body = self.first(f, V::Expr);
                self.done(f);
                if let Some(body) = body {
                    set_word(&mut self.out.head, head::ROOT, body.id);
                }
            }
            ItemKind::Struct | ItemKind::Enum | ItemKind::Union | ItemKind::Trait | ItemKind::Mod
            | ItemKind::Use | ItemKind::MacroDef | ItemKind::MacroCall | ItemKind::ExternBlock
            | ItemKind::ExternCrate | ItemKind::Variant | ItemKind::Field | ItemKind::MacroRules
            | ItemKind::TraitAlias | ItemKind::Machine | ItemKind::Impl | ItemKind::Type => self.done(f),
        }
    }
}

/// Extracts the inner raw regex pattern byte range and `#` delimiter count from a `REGEX_STRING`
/// token (`re"..."` or `re#"..."#`).
fn parse_regex_lit_range(text: &str, tok_range: Range) -> Option<(Range, u8)> {
    let raw = tok_range.get(text)?.as_bytes();
    if !raw.starts_with(b"re") {
        return None;
    }
    let mut i = 2usize;
    while raw.get(i) == Some(&b'#') {
        i = i.saturating_add(1);
    }
    let hashes = u8::try_from(i.saturating_sub(2)).ok()?;
    if raw.get(i) != Some(&b'"') {
        return None;
    }
    let open_end = i.saturating_add(1);
    let close_len = 1usize.saturating_add(usize::from(hashes));
    if raw.len() < open_end.saturating_add(close_len) {
        return None;
    }
    let close_start = raw.len().saturating_sub(close_len);
    if raw.get(close_start) != Some(&b'"') {
        return None;
    }
    if !raw.get(close_start.saturating_add(1)..)?.iter().all(|&b| b == b'#') {
        return None;
    }
    let start = tok_range.start.checked_add(u32::try_from(open_end).ok()?)?;
    let end = tok_range.start.checked_add(u32::try_from(close_start).ok()?)?;
    Some((Range::new(start, end), hashes))
}

#[cfg(test)]
mod verification_tests {
    use super::{BlockKind, Cfg, CfgAnswer, Edition, Expr, ExprId, FnMode, StmtId, sig};
    use crate::body::{NoModule, lower_body, lower_signature, super_let::ghost_lets};

    struct Verify;

    impl Cfg for Verify {
        fn atom(&mut self, _: &str, _: Option<&str>) -> CfgAnswer {
            CfgAnswer::Yes
        }

        fn verification_enabled(&self) -> parser::VerificationEnabled {
            parser::VerificationEnabled::Enabled
        }
    }

    #[test]
    fn chained_match_keeps_nested_guard_body_and_empty_arm_list() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        let src = "fn f() { once() |> g |> match { _ if y.match { _ => true } => z.match { _ => 0 } }.match {} }";
        let body = lower_body(src, Edition::E2024, &mut Verify, &mut NoModule, alloc).map_err(|_| "body")?;
        let v = body.view();
        assert!(v.diags.is_empty(), "{:?}", v.diags);
        let (root, _) = v.body().ok_or("root")?;
        let Expr::Block { tail: Some(id), .. } = v.expr(root).map_err(|_| "block")? else {
            return Err("missing tail");
        };
        let Expr::Match { scrutinee, arms, .. } = v.expr(id).map_err(|_| "tail")? else {
            return Err("postfix match");
        };
        assert_eq!(arms.len, 0);
        let Expr::Match { scrutinee, arms, .. } = v.expr(scrutinee).map_err(|_| "inner match")? else {
            return Err("piped match");
        };
        let &[row] = v.rows(arms).map_err(|_| "arms")? else { return Err("expected one arm") };
        let arm = super::Arm::decode(row).map_err(|_| "arm")?;
        assert!(matches!(v.expr(arm.guard.ok_or("guard")?), Ok(Expr::Match { .. })));
        assert!(matches!(v.expr(arm.body), Ok(Expr::Match { .. })));
        let Expr::Call { args, .. } = v.expr(scrutinee).map_err(|_| "stage")? else {
            return Err("expected stage call");
        };
        let &[arg] = v.ids(args).map_err(|_| "arguments")? else { return Err("expected one argument") };
        let range = v.expr_range(ExprId(arg)).map_err(|_| "input range")?;
        assert_eq!(v.text_at(range).map_err(|_| "input text")?, "once()");
        Ok(())
    }

    #[test]
    fn match_recovery_keeps_incomplete_guards_and_arms() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        for src in [
            "fn f() { x.match { _ if => 1, _ => , } }",
            "fn f() { x |> match { _ if => 1, _ => , } }",
        ] {
            let body = lower_body(src, Edition::E2024, &mut Verify, &mut NoModule, alloc).map_err(|_| "body")?;
            let v = body.view();
            assert!(!v.diags.is_empty(), "{src}");
            let (root, _) = v.body().ok_or("root")?;
            let Expr::Block { tail: Some(id), .. } = v.expr(root).map_err(|_| "block")? else {
                return Err("missing tail");
            };
            let Expr::Match { arms, .. } = v.expr(id).map_err(|_| "tail")? else {
                return Err("missing match");
            };
            let &[first, second] = v.rows(arms).map_err(|_| "arm rows")? else {
                return Err("lost arm");
            };
            let guard = super::Arm::decode(first).map_err(|_| "first arm")?.guard.ok_or("lost guard")?;
            let missing = super::Arm::decode(second).map_err(|_| "second arm")?.body;
            assert!(matches!(v.expr(guard), Ok(Expr::Missing)));
            assert!(matches!(v.expr(missing), Ok(Expr::Missing)));
        }
        Ok(())
    }

    #[test]
    fn raw_cfg_uses_the_same_atom_for_lookup_and_dependency() -> Result<(), &'static str> {
        struct Unix;
        impl Cfg for Unix {
            fn atom(&mut self, name: &str, value: Option<&str>) -> CfgAnswer {
                assert_eq!((name, value), ("unix", None));
                CfgAnswer::Yes
            }
        }
        let alloc = blaze_own::testing::heap().alloc();
        let src = "fn f() { #[cfg(r#unix)] let x = 1; }";
        let body = lower_body(src, Edition::E2024, &mut Unix, &mut NoModule, alloc).map_err(|_| "cfg")?;
        let v = body.view();
        assert!(v.diags.is_empty(), "{:?}", v.diags);
        let mut reads = v.cfg_reads();
        let read = reads.next().ok_or("unix dependency")?;
        assert_eq!(read.name, super::Name::of("unix").0);
        assert!(read.answer);
        assert!(reads.next().is_none());
        Ok(())
    }

    #[test]
    fn errdefer_branches_only_at_async_return_boundaries() -> Result<(), &'static str> {
        use crate::body::LangItem;
        let alloc = blaze_own::testing::heap().alloc();
        for (src, branches) in [
            ("fn f() { async { errdefer { cleanup(); } Err(()) } }", true),
            ("fn f() { async move || { errdefer { cleanup(); } None } }", true),
            ("fn f() { async { let x = { errdefer { cleanup(); } 1 }; Ok(x) } }", false),
        ] {
            let body = lower_body(src, Edition::E2024, &mut Verify, &mut NoModule, alloc).map_err(|_| "body")?;
            let v = body.view();
            assert!(v.diags.is_empty(), "{src}: {:?}", v.diags);
            assert!(v.unhandled.is_empty(), "{src}: {:?}", v.unhandled);
            for item in [LangItem::TryTraitBranch, LangItem::TryTraitFromOutput, LangItem::TryTraitFromResidual] {
                assert_eq!(v.langs & item.bit() != 0, branches, "{src}");
            }
        }
        Ok(())
    }

    #[test]
    fn typed_wildcard_cannot_cover_all_union_members() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        let body = crate::body::lower_body_with_extensions(
            "fn f(_: A, x: E) { match x { _: A => 1, _ => 2 } }",
            Edition::E2024, parser::Extensions::ERROR_UNIONS, &mut Verify, &mut NoModule, alloc,
        ).map_err(|_| "body")?;
        let v = body.view();
        assert!(v.diags.is_empty(), "{:?}", v.diags);
        let mut refused = v.unhandled();
        assert_eq!(crate::syntax_kind(refused.next().ok_or("typed wildcard")?.syntax), parser::SyntaxKind::WILDCARD_PAT);
        assert!(refused.next().is_none());
        assert!(matches!(v.pat(super::PatId(0)), Ok(super::Pat::Wild)));
        assert!(matches!(v.pat(super::PatId(2)), Ok(super::Pat::Missing)));
        assert!(matches!(v.pat(super::PatId(3)), Ok(super::Pat::Wild)));
        Ok(())
    }

    #[test]
    fn loop_clauses_are_refused_at_the_clause() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        for src in [
            "fn f() { loop invariant true { break; } }",
            "fn f() { while true ensures true { break; } }",
            "fn f() { loop decreases 1 { break; } }",
        ] {
            let body = lower_body(src, Edition::E2024, &mut Verify, &mut NoModule, alloc).map_err(|_| "body")?;
            let v = body.view();
            assert!(v.diags.is_empty(), "{:?}", v.diags);
            let mut refused = v.unhandled();
            assert_eq!(crate::syntax_kind(refused.next().ok_or("loop clause")?.syntax), parser::SyntaxKind::SPEC_CLAUSE);
            assert!(refused.next().is_none());
            assert!(v.ensures_ret().is_none());
            assert!(v.ensures().map_err(|_| "ensures")?.is_empty());
            assert!(v.decreases().map_err(|_| "decreases")?.is_empty());
        }
        Ok(())
    }

    #[test]
    fn generator_bodies_keep_their_signature_and_coroutine_kind() -> Result<(), &'static str> {
        use super::{Closure, CoroutineKind, NONE, head};
        let alloc = blaze_own::testing::heap().alloc();
        let mask = sig::ASYNC | sig::GEN;
        for (src, flags, kind) in [
            ("gen fn f(x: u8) -> u8 { yield x; }", sig::GEN, CoroutineKind::Gen),
            ("async gen fn f() -> u8 { yield next().await; }", mask, CoroutineKind::AsyncGen),
        ] {
            let signature = lower_signature(src, Edition::E2024, &mut Verify, alloc).map_err(|_| "signature")?;
            let body = lower_body(src, Edition::E2024, &mut Verify, &mut NoModule, alloc).map_err(|_| "body")?;
            let v = body.view();
            assert!(v.diags.is_empty(), "{src}: {:?}", v.diags);
            assert_eq!(signature.view().head[head::FLAGS] & mask, flags);
            assert_eq!(v.head[head::FLAGS] & mask, flags);
            assert_ne!(v.head[head::TY], NONE);
            assert!(matches!(v.expr(ExprId(v.head[head::ROOT])), Ok(Expr::Closure { row })
                if matches!(v.row(row).and_then(Closure::decode), Ok(c) if c.kind == kind && c.capture_by_value)
            ), "{src}");
        }
        Ok(())
    }

    #[test]
    fn constants_hide_only_the_enclosing_coroutine() -> Result<(), &'static str> {
        use super::DiagKind;
        let alloc = blaze_own::testing::heap().alloc();
        for src in [
            "async fn f() { const { x.await }; y.await; }",
            "async fn f() { let _ = [0; x.await]; y.await; }",
        ] {
            let body = lower_body(src, Edition::E2024, &mut Verify, &mut NoModule, alloc).map_err(|_| "body")?;
            let v = body.view();
            let mut diags = v.diags();
            assert_eq!(diags.next().ok_or("diagnostic")?.map_err(|_| "row")?.kind, DiagKind::AwaitOutsideAsync);
            assert!(diags.next().is_none(), "{src}");
        }
        Ok(())
    }

    #[test]
    fn recovered_verification_header_rejects_both_roots() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        let src = "ghost proof fn f() {}";
        let signature = lower_signature(src, Edition::E2024, &mut Verify, alloc).map_err(|_| "signature")?;
        let body = lower_body(src, Edition::E2024, &mut Verify, &mut NoModule, alloc).map_err(|_| "body")?;
        for view in [signature.view(), body.view()] {
            assert!(!view.diags.is_empty());
            assert_eq!(view.fn_mode(), FnMode::Exec);
        }
        assert!(body.view().body().is_none());
        Ok(())
    }

    #[test]
    fn replay_rejects_decorations_absorbing_proof() -> Result<(), &'static str> {
        use super::DiagKind;
        use crate::{ZirFile, scratch::guard};
        use parser::SyntaxKind::{ATTR, DOC_COMMENT, IMPL_RESTRICTION, PROOF_KW, VISIBILITY};
        let alloc = blaze_own::testing::heap().alloc();
        for (source, kind) in [
            ("/// doc\nproof fn f() {}", DOC_COMMENT),
            ("#[inline] proof fn f() {}", ATTR),
            ("pub proof fn f() {}", VISIBILITY),
            ("pub(crate) proof fn f() {}", VISIBILITY),
            ("impl(in super::m) proof fn f() {}", IMPL_RESTRICTION),
        ] {
            let mut file = guard(with alloc = alloc { ZirFile::parse(source) }.map_err(|_| "parse")?, alloc);
            {
                let signature = file.lower_item_signature(0, &mut Verify, alloc).map_err(|_| "signature")?;
                let body = file.lower_item_body(0, &mut Verify, &mut NoModule, alloc).map_err(|_| "body")?;
                for view in [signature.view(), body.view()] {
                    assert!(view.diags.is_empty(), "{source}");
                    assert_eq!(view.fn_mode(), FnMode::Proof, "{source}");
                }
            }
            let signature = file.item_sig_range.first().ok_or("missing signature")?;
            let row = signature.as_range().nth(1).ok_or("missing decoration")?;
            let packed = *file.data.get(row).ok_or("missing subtree size")?;
            assert_eq!(packed & 0xffff, u64::from(u16::from(kind)), "{source}");
            let size = usize::try_from(packed >> 32).map_err(|_| "subtree too large")?;
            let proof = row.checked_add(size).ok_or("instruction overflow")?;
            assert_eq!(file.data.get(proof).copied(), Some(u64::from(u16::from(PROOF_KW))), "{source}");
            *file.data.get_mut(row).ok_or("missing decoration")? =
                packed.checked_add(1u64 << 32).ok_or("size overflow")?;
            let tokens = file.inst_tokens.get_mut(row).ok_or("missing decoration span")?;
            tokens.end = tokens.end.checked_add(1).ok_or("span overflow")?;

            let signature = file.lower_item_signature(0, &mut Verify, alloc).map_err(|_| "signature")?;
            let body = file.lower_item_body(0, &mut Verify, &mut NoModule, alloc).map_err(|_| "body")?;
            for view in [signature.view(), body.view()] {
                assert!(view.diags().any(|d| matches!(d, Ok(diag) if diag.kind == DiagKind::Syntax)), "{source}");
            }
            assert!(body.view().body().is_none(), "{source}");
        }
        Ok(())
    }

    #[test]
    fn replay_rejects_misspelled_header_tokens() -> Result<(), &'static str> {
        use super::DiagKind;
        use crate::{lower_file, scratch::guard};
        use parser::SyntaxKind::{ASYNC_KW, EXTERN_KW, FN_KW, IDENT, PROOF_KW, STRING};
        let alloc = blaze_own::testing::heap().alloc();
        for (source, original, forged) in [
            ("async fn f() {}", ASYNC_KW, PROOF_KW),
            ("fn f() {}", FN_KW, ASYNC_KW),
            ("extern \"C\" fn f() {}", EXTERN_KW, ASYNC_KW),
            ("extern \"C\" fn f() {}", STRING, EXTERN_KW),
            ("unsafe(bounds) proof fn f() {}", PROOF_KW, IDENT),
            ("unsafe(bad) proof fn f() {}", PROOF_KW, IDENT),
        ] {
            let mut file = guard(with alloc = alloc {
                lower_file(source.as_bytes(), parser::Edition::CURRENT, parser::Extensions::BLAZE_2027)
            }.map_err(|_| "parse")?, alloc);
            let row = file.data.iter().position(|&data| data == u64::from(u16::from(original)))
                .ok_or("missing header token")?;
            *file.data.get_mut(row).ok_or("missing token payload")? = u64::from(u16::from(forged));
            let signature = file.lower_item_signature(0, &mut Verify, alloc).map_err(|_| "signature")?;
            let body = file.lower_item_body(0, &mut Verify, &mut NoModule, alloc).map_err(|_| "body")?;
            for view in [signature.view(), body.view()] {
                assert!(view.diags().any(|d| matches!(d, Ok(diag) if diag.kind == DiagKind::Syntax)), "{source}");
                assert_eq!(view.fn_mode(), FnMode::Exec);
            }
            assert!(body.view().body().is_none(), "{source}");
        }
        Ok(())
    }

    #[test]
    fn late_coroutine_keywords_do_not_open_a_coroutine_scope() -> Result<(), &'static str> {
        use super::{Machine, Mode, Range};
        use parser::SyntaxKind::{ASYNC_KW, BLOCK_EXPR, FN, FN_KW, GEN_KW};
        let alloc = blaze_own::testing::heap().alloc();
        let mut cfg = Verify;
        let mut machine = Machine::new(
            "fn async gen {}", Mode::Body, Edition::E2024, parser::Extensions::ALL_BLAZE,
            &mut cfg, None, alloc,
        );
        machine.enter(FN);
        machine.token(FN_KW, Range::new(0, 2), None);
        machine.token(ASYNC_KW, Range::new(3, 8), None);
        machine.token(GEN_KW, Range::new(9, 12), None);
        let frame = *machine.buffers.0.frames.last().ok_or("missing FN frame")?;
        assert_eq!(machine.fn_header_flags(&frame), Some(0));
        machine.enter(BLOCK_EXPR);
        assert!(machine.buffers.0.coros.is_empty());
        Ok(())
    }

    #[test]
    fn replay_keeps_each_function_mode_local_to_its_header() -> Result<(), &'static str> {
        use crate::{ZirFile, scratch::guard};
        let alloc = blaze_own::testing::heap().alloc();
        let source = r#"
            trait T { #[cfg_attr(any(), marker(fn))] ghost fn read(); }
            impl T for S { default proof fn check() {} }
            extern "C" { safe fn foreign(); }
            #[attr(ghost)] fn outer() { #[attr(fn)] spec fn inner() {} }
        "#;
        let file = guard(with alloc = alloc { ZirFile::parse(source) }.map_err(|_| "parse")?, alloc);
        for (name, mode) in [
            ("read", FnMode::Spec),
            ("check", FnMode::Proof),
            ("foreign", FnMode::Exec),
            ("outer", FnMode::Exec),
            ("inner", FnMode::Spec),
        ] {
            let index = (0..file.item_count()).find(|&i| file.item_name_text(i) == name).ok_or(name)?;
            let signature = file.lower_item_signature(index, &mut Verify, alloc).map_err(|_| name)?;
            let body = file.lower_item_body(index, &mut Verify, &mut NoModule, alloc).map_err(|_| name)?;
            assert_eq!(signature.view().fn_mode(), mode, "{name}");
            assert_eq!(body.view().fn_mode(), mode, "{name}");
        }
        Ok(())
    }

    #[test]
    fn modes_agree_between_signature_and_body() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        assert_eq!(sig::fn_mode(sig::FN_MODE_MASK), FnMode::Exec);
        let other = sig::COMPTIME | sig::CONST | sig::PURE | sig::HAS_BODY;
        let body_mask = sig::ASYNC | sig::GEN | sig::PURE | sig::COMPTIME;
        let signature_mask = body_mask | sig::CONST | sig::UNSAFE | sig::EXTERN | sig::DEFAULT | sig::SAFE;
        for (src, mode, bits, modifiers) in [
            ("fn f() {}", FnMode::Exec, 0u32, 0),
            ("proof fn f() {}", FnMode::Proof, 1 << 17, 0),
            ("ghost fn f() {}", FnMode::Spec, 2 << 17, 0),
            ("spec fn f() {}", FnMode::Spec, 2 << 17, 0),
            ("#[cfg_attr(any(), marker(fn))] ghost fn f() {}", FnMode::Spec, 2 << 17, 0),
            ("#[cfg_attr(any(), marker(ghost))] fn f() {}", FnMode::Exec, 0, 0),
            ("#[doc = \"fn\"] pub(crate) proof /* ghost */ fn f() {}", FnMode::Proof, 1 << 17, 0),
            (
                "#[attr(ghost)] #[other([{proof spec fn async const unsafe extern \"C\"}])]
                 pub(in crate::fn_mod) fn f() { ghost fn nested() {} }",
                FnMode::Exec,
                0,
                0,
            ),
            (
                "pub(crate) async unsafe extern \"C\" ghost fn f() { proof fn nested() {} }",
                FnMode::Spec,
                2 << 17,
                sig::ASYNC | sig::UNSAFE | sig::EXTERN,
            ),
            ("const pure spec fn f() {}", FnMode::Spec, 2 << 17, sig::CONST | sig::PURE),
            ("default async proof fn f() {}", FnMode::Proof, 1 << 17, sig::DEFAULT | sig::ASYNC),
            ("final proof fn f();", FnMode::Proof, 1 << 17, 0),
            ("safe fn f();", FnMode::Exec, 0, sig::SAFE),
            ("extern fn f() {}", FnMode::Exec, 0, sig::EXTERN),
            ("gen ghost fn f() {}", FnMode::Spec, 2 << 17, sig::GEN),
            ("comptime proof fn f() {}", FnMode::Proof, 1 << 17, sig::COMPTIME),
        ] {
            let flags = sig::with_fn_mode(other | sig::FN_MODE_MASK, mode);
            assert_eq!(flags, other | bits);
            assert_eq!(sig::fn_mode(flags), mode);
            let signature = lower_signature(src, Edition::E2024, &mut Verify, alloc).map_err(|_| "signature")?;
            let body = lower_body(src, Edition::E2024, &mut Verify, &mut NoModule, alloc).map_err(|_| "body")?;
            for (view, mask) in [(signature.view(), signature_mask), (body.view(), body_mask)] {
                assert_eq!(view.fn_mode(), mode, "{src}");
                let actual = view.head_opt(super::head::FLAGS).ok_or("missing flags")?;
                assert_eq!(actual & mask, modifiers & mask, "{src}");
            }
        }
        Ok(())
    }

    #[test]
    fn clauses_and_erased_syntax_survive_lowering() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        let src = "fn f(x: u32) requires true recommends true, false ensures true decreases x, 0 {
            ghost let y = x;
            let z = x;
            ghost { y }
            proof { }
        }";
        let body = lower_body(src, Edition::E2024, &mut Verify, &mut NoModule, alloc).map_err(|_| "body")?;
        let v = body.view();
        assert!(v.verification().is_enabled());
        assert!(v.diags.is_empty(), "{:?}", v.diags);
        assert!(v.unhandled.is_empty(), "{:?}", v.unhandled);
        assert_eq!(v.requires().map_err(|_| "requires")?.len(), 1);
        assert_eq!(v.ensures().map_err(|_| "ensures")?.len(), 1);
        let recommendations = v.recommends().map_err(|_| "recommends")?;
        let measures = v.decreases().map_err(|_| "decreases")?;
        assert_eq!(recommendations.len(), 2);
        assert_eq!(measures.len(), 2);
        assert_ne!(recommendations, measures);
        let count = u32::try_from(v.exprs.len()).map_err(|_| "expression count")?;
        for expected in [BlockKind::Ghost, BlockKind::Proof] {
            assert!((0..count).map(ExprId).any(|id| {
                matches!(v.expr(id), Ok(Expr::Block { kind, .. }) if kind == expected)
            }));
        }
        with alloc = alloc {
            let lets = crate::scratch::guard(ghost_lets(&v), alloc);
            assert_eq!(&lets[..], &[StmtId(0)]);
        }
        Ok(())
    }
}
