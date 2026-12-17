//! Items declared inside a body: a fn, const, static, type, impl or `use` written in a block,
//! by hand or by a macro's expansion (core's `assert_unsafe_precondition!` writes
//! `const fn precondition_check(..)` inside a block and calls it).
//!
//! The Reference, "Statements", "Item declarations": "Declaring an item within a statement
//! block restricts its scope to the block containing the statement. The item is not given a
//! canonical path nor are any sub-items it may declare." "There is no implicit capture of the
//! containing function's generic parameters, parameters, and local variables." "Names",
//! "Scopes", item scopes: "The name of an item declared directly in a block is in scope for the
//! entire block", before its declaration too, and shadows the outer names of its namespace.
//!
//! What is here (decision D62):
//! - THE TEXT. A body's lowering is dropped with its `Body`; a local item's head borrows its
//!   text for `'n` like any item's. So when a body that holds local items is lowered, its rows
//!   are KEPT in the command's frame (made by the caller of `Front2::new`): a row's text is a
//!   range of the enclosing fn's own text where it is written there, and a copy into the frame
//!   where an expansion wrote it. A body with no local item keeps nothing.
//! - IDENTITY. A local item's library key is the names library's derivation
//!   (`blaze_scope::task::key_of`) from its ENCLOSING body's key, its kind's tag, its name and
//!   its ordinal among the rows of the same kind and name of that body, with
//!   [`ItemKey::INNER`](blaze_id::ItemKey::INNER) set. Rows are in the lowering's order, a
//!   function of the body's text alone: no key depends on which body was checked first, and an
//!   edit of the body re-keys its local items and nothing else.
//! - LOOKUP. [`Locals::find`]: the block's items, then each enclosing block's, innermost
//!   first; a local item's own body continues in the blocks around its declaration (its
//!   enclosing body's), never in that body's generics or locals; nothing found: the module.

#![forbid(unsafe_code)]

use blaze_hash::cap::Map;
use blaze_id::ItemKey as LibKey;
use blaze_zir::body::{Range, RowIdx, ScopeId, ZirBodyView};
use blaze_mem::Frame;
use blaze_own::{Alloc, Arena, Erased, Inline, cap::Vec};
use crate::guarded::Covariant;
use blaze_scope::crate_roots::TextMarks;
use super::source::NamesSource;
use blaze_surface::{ItemDetail, Rename, UseForm};
use blaze_typeck::ItemKey;
use parser::SyntaxKind as K;

use super::foreign_locals::{ForeignKind, LocalForeign};
use super::heads::HeadError;
use super::keys::{Keys, checker_of};
use super::types::Why;

/// The kind of a local item, from its syntax node.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LocalKind {
    Fn,
    Const,
    Static,
    Struct,
    Enum,
    Union,
    Trait,
    TypeAlias,
    Impl,
    Use,
    Mod,
    ExternBlock,
    ExternCrate,
    MacroRules,
    MacroDef,
    /// A node the lowering called an item that none of the above is.
    Other,
}

impl LocalKind {
    fn of(syntax: u16) -> LocalKind {
        match blaze_zir::syntax_kind(syntax) {
            K::FN => LocalKind::Fn,
            K::CONST => LocalKind::Const,
            K::STATIC => LocalKind::Static,
            K::STRUCT => LocalKind::Struct,
            K::ENUM => LocalKind::Enum,
            K::UNION => LocalKind::Union,
            K::TRAIT => LocalKind::Trait,
            K::TYPE_ALIAS => LocalKind::TypeAlias,
            K::IMPL => LocalKind::Impl,
            K::USE => LocalKind::Use,
            K::MODULE => LocalKind::Mod,
            K::EXTERN_BLOCK => LocalKind::ExternBlock,
            K::EXTERN_CRATE => LocalKind::ExternCrate,
            K::MACRO_RULES => LocalKind::MacroRules,
            K::MACRO_DEF => LocalKind::MacroDef,
            K::TOMBSTONE | K::EOF | K::DOLLAR | K::SEMICOLON | K::COMMA | K::L_PAREN
            | K::R_PAREN | K::L_CURLY | K::R_CURLY | K::L_BRACK | K::R_BRACK | K::L_ANGLE
            | K::R_ANGLE | K::AT | K::POUND | K::TILDE | K::QUESTION | K::AMP
            | K::PIPE | K::PLUS | K::STAR | K::SLASH | K::CARET | K::PERCENT
            | K::UNDERSCORE | K::DOT | K::DOT2 | K::DOT3 | K::DOT2EQ | K::COLON
            | K::COLON2 | K::EQ | K::EQ2 | K::FAT_ARROW | K::BANG | K::NEQ
            | K::MINUS | K::THIN_ARROW | K::LTEQ | K::GTEQ | K::PLUSEQ | K::MINUSEQ
            | K::PIPEEQ | K::AMPEQ | K::CARETEQ | K::SLASHEQ | K::STAREQ | K::PERCENTEQ
            | K::AMP2 | K::PIPE2 | K::SHL | K::SHR | K::SHLEQ | K::SHREQ => LocalKind::Other,
            K::SELF_TYPE_KW | K::ABSTRACT_KW | K::AS_KW | K::BECOME_KW | K::BOX_KW | K::BREAK_KW
            | K::CONST_KW | K::CONTINUE_KW | K::CRATE_KW | K::DO_KW | K::ELSE_KW | K::ENUM_KW
            | K::EXTERN_KW | K::FALSE_KW | K::FINAL_KW | K::FN_KW | K::FOR_KW | K::IF_KW
            | K::IMPL_KW | K::IN_KW | K::LET_KW | K::LOOP_KW | K::MACRO_KW | K::MATCH_KW
            | K::MOD_KW | K::MOVE_KW | K::MUT_KW | K::OVERRIDE_KW | K::PRIV_KW | K::PUB_KW
            | K::REF_KW | K::RETURN_KW | K::SELF_KW | K::STATIC_KW | K::STRUCT_KW | K::SUPER_KW
            | K::TRAIT_KW | K::TRUE_KW | K::TYPE_KW | K::TYPEOF_KW | K::UNSAFE_KW | K::UNSIZED_KW
            | K::USE_KW | K::VIRTUAL_KW | K::WHERE_KW | K::WHILE_KW | K::YIELD_KW | K::ASM_KW
            | K::ASYNC_KW | K::ATT_SYNTAX_KW | K::AUTO_KW | K::AWAIT_KW | K::BIKESHED_KW | K::BUILTIN_KW
            | K::CFG_ATTR_KW | K::CFG_KW | K::CLOBBER_ABI_KW | K::DEFAULT_KW | K::DEREF_KW | K::DYN_KW
            | K::FORMAT_ARGS_KW | K::GEN_KW | K::GLOBAL_ASM_KW | K::INCLUDE_BYTES_KW | K::INLATEOUT_KW | K::INOUT_KW
            | K::IS_KW | K::LABEL_KW | K::LATEOUT_KW | K::MACRO_RULES_KW | K::MAY_UNWIND_KW | K::NAKED_ASM_KW
            | K::NOMEM_KW | K::NORETURN_KW | K::NOSTACK_KW | K::NULL_KW | K::OFFSET_OF_KW | K::OPTIONS_KW
            | K::OUT_KW | K::PATTERN_TYPE_KW | K::PIN_KW | K::PRESERVES_FLAGS_KW | K::PURE_KW | K::RAW_KW
            | K::READONLY_KW | K::SAFE_KW | K::SYM_KW | K::TRY_KW | K::UNION_KW | K::YEET_KW => LocalKind::Other,
            K::BYTE | K::BYTE_STRING | K::CHAR | K::C_STRING | K::FLOAT_NUMBER | K::INT_NUMBER
            | K::STRING | K::COMMENT | K::ERROR | K::FRONTMATTER | K::IDENT | K::INNER_DOC_COMMENT
            | K::LIFETIME_IDENT | K::NEWLINE | K::OUTER_DOC_COMMENT | K::SHEBANG | K::WHITESPACE => LocalKind::Other,
            K::ABI | K::ARG_LIST | K::ARRAY_EXPR | K::ARRAY_TYPE | K::ASM_CLOBBER_ABI | K::ASM_CONST | K::ASM_DIR_SPEC
            | K::ASM_EXPR | K::ASM_LABEL | K::ASM_OPERAND_EXPR | K::ASM_OPERAND_NAMED | K::ASM_OPTION | K::ASM_OPTIONS
            | K::ASM_REG_OPERAND | K::ASM_REG_SPEC | K::ASM_SYM | K::ASSOC_ITEM_LIST | K::ASSOC_TYPE_ARG | K::ATTR
            | K::AWAIT_EXPR | K::BECOME_EXPR | K::BIN_EXPR | K::BLOCK_EXPR | K::BOX_PAT | K::BREAK_EXPR
            | K::CALL_EXPR | K::CAST_EXPR | K::CFG_ATOM | K::CFG_ATTR_META | K::CFG_COMPOSITE | K::CFG_META
            | K::CFG_PRED_EXPR | K::CFG_PRED_PAT | K::CLOSURE_EXPR | K::CONST_ARG | K::CONST_BLOCK_PAT | K::CONST_PARAM
            | K::CONTINUE_EXPR | K::DEREF_PAT | K::DOC_COMMENT | K::DYN_TRAIT_TYPE | K::EXPR_STMT | K::EXTERN_ITEM_LIST
            | K::FIELD_EXPR | K::FN_PTR_TYPE | K::FORMAT_ARGS_ARG | K::FORMAT_ARGS_EXPR | K::FOR_BINDER | K::FOR_EXPR
            | K::FOR_TYPE | K::GENERIC_ARG_LIST | K::GENERIC_PARAM_LIST | K::GUARD_PAT | K::IDENT_PAT | K::IF_EXPR
            | K::IMPL_RESTRICTION | K::IMPL_TRAIT_TYPE | K::INCLUDE_BYTES_EXPR | K::INDEX_EXPR | K::INFER_TYPE | K::ITEM_LIST
            | K::KEY_VALUE_META | K::LABEL | K::LET_ELSE | K::LET_EXPR | K::LET_STMT | K::LIFETIME
            | K::LIFETIME_ARG | K::LIFETIME_PARAM | K::LITERAL | K::LITERAL_PAT | K::LOOP_EXPR | K::MACRO_CALL
            | K::MACRO_EXPR | K::MACRO_ITEMS | K::MACRO_PAT | K::MACRO_STMTS | K::MACRO_TYPE => LocalKind::Other,
            K::MATCH_ARM | K::MATCH_ARM_LIST | K::MATCH_EXPR | K::MATCH_GUARD | K::METHOD_CALL_EXPR | K::MUT_RESTRICTION | K::NAME
            | K::NAME_REF | K::NEVER_TYPE | K::NOT_NULL | K::OFFSET_OF_EXPR | K::OR_PAT | K::PARAM
            | K::PARAM_LIST | K::PARENTHESIZED_ARG_LIST | K::PAREN_EXPR | K::PAREN_PAT | K::PAREN_TYPE | K::PATH
            | K::PATH_EXPR | K::PATH_META | K::PATH_PAT | K::PATH_SEGMENT | K::PATH_TYPE | K::PATTERN_TYPE
            | K::PREFIX_EXPR | K::PTR_TYPE | K::RANGE_EXPR | K::RANGE_PAT | K::RECORD_EXPR | K::RECORD_EXPR_FIELD
            | K::RECORD_EXPR_FIELD_LIST | K::RECORD_FIELD | K::RECORD_FIELD_LIST | K::RECORD_PAT | K::RECORD_PAT_FIELD | K::RECORD_PAT_FIELD_LIST
            | K::REF_EXPR | K::REF_PAT | K::REF_TYPE | K::RENAME | K::REST_PAT | K::RETURN_EXPR
            | K::RETURN_TYPE_SYNTAX | K::RET_TYPE | K::SELF_PARAM | K::SLICE_PAT | K::SLICE_TYPE | K::SOURCE_FILE
            | K::STMT_LIST | K::TOKEN_TREE | K::TOKEN_TREE_META | K::TRY_BLOCK_MODIFIER | K::TRY_EXPR | K::TUPLE_EXPR
            | K::TUPLE_FIELD | K::TUPLE_FIELD_LIST | K::TUPLE_PAT | K::TUPLE_STRUCT_PAT | K::TUPLE_TYPE | K::TYPE_ANCHOR
            | K::TYPE_ARG | K::TYPE_BOUND | K::TYPE_BOUND_LIST | K::TYPE_PARAM | K::UNDERSCORE_EXPR | K::UNSAFE_META
            | K::USE_BOUND_GENERIC_ARGS | K::USE_TREE | K::USE_TREE_LIST | K::VARIANT | K::VARIANT_LIST | K::VISIBILITY
            | K::VISIBILITY_INNER | K::WHERE_CLAUSE | K::WHERE_PRED | K::WHILE_EXPR | K::WILDCARD_PAT | K::YEET_EXPR
            | K::YIELD_EXPR => LocalKind::Other,
            K::UNWRAP_BINDER_KW | K::WRAP_BINDER_KW | K::UNSAFE_BINDER_CAST_EXPR | K::UNSAFE_BINDER_TYPE | K::DECREASES_KW
            | K::ENSURES_KW | K::INVARIANT_KW | K::RECOMMENDS_KW | K::REQUIRES_KW | K::SPEC_CLAUSE | K::UNIQ_KW
            | K::UNION_TYPE | K::RECORD_TYPE | K::LAZY_BODY | K::INLINE_KW | K::DO_EXPR | K::DEFER_EXPR
            | K::DEFER_KW | K::USING_CLAUSE | K::USING_PARAM | K::WITH_EXPR | K::WITH_BINDING | K::REGION_STMT
            | K::IN_REGION_TYPE | K::USING_KW | K::WITH_KW | K::REGION_KW | K::COMPTIME_KW | K::MACHINE_KW
            | K::STATE_KW | K::ON_KW | K::EFFECT_ROW | K::REFINED_TYPE | K::MACHINE_DEF | K::MACHINE_STATE
            | K::MACHINE_TRANSITION | K::REGEX_STRING | K::REGEX_PAT | K::QUESTION_COLON | K::PIPE_GT | K::BY_KW
            | K::ERRDEFER_KW | K::ERRDEFER_EXPR | K::IMPL_DELEGATE | K::F_STRING | K::SPEC_KW | K::PROOF_KW
            | K::GHOST_KW | K::__LAST => LocalKind::Other,
        }
    }

    /// The tag a key is derived with: the names library's (blaze-scope task/lower.rs
    /// `kind_tag`), so a local item's key is made as a module item's is.
    pub(super) fn tag(self) -> &'static str {
        match self {
            LocalKind::Fn => "Function",
            LocalKind::Const => "Const",
            LocalKind::Static => "Static",
            LocalKind::Struct => "Struct",
            LocalKind::Enum => "Enum",
            LocalKind::Union => "Union",
            LocalKind::Trait => "Trait",
            LocalKind::TypeAlias => "TypeAlias",
            LocalKind::Impl => "Impl",
            LocalKind::Use => "Use",
            LocalKind::Mod => "Mod",
            LocalKind::ExternBlock => "ExternBlock",
            LocalKind::ExternCrate => "ExternCrate",
            LocalKind::MacroRules => "MacroRules",
            LocalKind::MacroDef => "MacroDef",
            LocalKind::Other => "Other",
        }
    }

    /// Its plain Rust name, for a gap or a refusal.
    pub fn form(self) -> &'static str {
        match self {
            LocalKind::Fn => "a fn in a block",
            LocalKind::Const => "a const in a block",
            LocalKind::Static => "a static in a block",
            LocalKind::Struct => "a struct in a block",
            LocalKind::Enum => "an enum in a block",
            LocalKind::Union => "a union in a block",
            LocalKind::Trait => "a trait in a block",
            LocalKind::TypeAlias => "a type alias in a block",
            LocalKind::Impl => "an impl in a block",
            LocalKind::Use => "a use declaration in a block",
            LocalKind::Mod => "a module in a block",
            LocalKind::ExternBlock => "an extern block in a block",
            LocalKind::ExternCrate => "an extern crate in a block",
            LocalKind::MacroRules => "a macro_rules! in a block",
            LocalKind::MacroDef => "a macro 2.0 in a block",
            LocalKind::Other => "an item of another kind in a block",
        }
    }

    /// Whether a name of this kind is in the value namespace (the Reference, "Names",
    /// "Namespaces": functions, constants, statics, and a tuple or unit struct's constructor).
    fn in_values(self) -> bool {
        matches!(self, LocalKind::Fn | LocalKind::Const | LocalKind::Static | LocalKind::Struct | LocalKind::Use)
    }

    /// Whether a name of this kind is in the type namespace (types, traits, modules, and the
    /// name an `extern crate` binds: the Reference, "Extern crate declarations": "bound into
    /// the declaring scope as the given identifier in the type namespace").
    fn in_types(self) -> bool {
        matches!(self, LocalKind::Struct | LocalKind::Enum | LocalKind::Union | LocalKind::Trait | LocalKind::TypeAlias | LocalKind::Mod | LocalKind::ExternCrate | LocalKind::Use)
    }

    /// Whether an item of this kind is an item of its block's MODULE in the names library
    /// (blaze-scope blocks.rs; `blaze_zir::nested::NestedKind::makes_module`): a
    /// struct, enum, union, type alias or trait. Its key is the library's, its head is made by
    /// the ordinary code ([`super::heads`]'s `Store::step`), and a path naming it is resolved
    /// by the one name solver at that module ([`Row::module`]). A trait's methods are also
    /// candidates at method calls in its block and the blocks inside it
    /// ([`super::block_traits`]). A `mod` and an `extern crate` are too: a path whose first
    /// segment names one is read at the block's module, where the solver continues into the
    /// module's items or the crate's root.
    pub fn in_block_module(self) -> bool {
        matches!(self, LocalKind::Struct | LocalKind::Enum | LocalKind::Union | LocalKind::TypeAlias | LocalKind::Trait | LocalKind::Mod | LocalKind::ExternCrate)
    }

    /// The gap's words for a struct, enum, union or alias whose block has no module in the
    /// names library: one a macro call in the body wrote (the scan of the body's text does
    /// not see it), or one in the body of an item that is itself local to a body (that item
    /// has front2's derived key, not the library's; owed).
    pub fn unplaced(self) -> &'static str {
        match self {
            LocalKind::Struct => "a struct in a block that a macro call wrote or that is in a local item's body",
            LocalKind::Enum => "an enum in a block that a macro call wrote or that is in a local item's body",
            LocalKind::Union => "a union in a block that a macro call wrote or that is in a local item's body",
            LocalKind::TypeAlias => "a type alias in a block that a macro call wrote or that is in a local item's body",
            LocalKind::Trait => "a trait in a block that a macro call wrote or that is in a local item's body",
            LocalKind::Mod => "a mod in a block that a macro call wrote or that is in a local item's body",
            LocalKind::ExternCrate => "an extern crate in a block that a macro call wrote or that is in a local item's body",
            LocalKind::Fn | LocalKind::Const | LocalKind::Static | LocalKind::Impl
            | LocalKind::Use | LocalKind::ExternBlock | LocalKind::MacroRules
            | LocalKind::MacroDef | LocalKind::Other => self.form(),
        }
    }

    /// The outline entry its head is made from (as the names library's for a module item);
    /// `None` for a kind whose head the store does not make here.
    pub fn detail(self) -> Option<ItemDetail> {
        Some(match self {
            LocalKind::Fn => ItemDetail::Fn { body_holds_items: true },
            LocalKind::Const => ItemDetail::Const { body_holds_items: true },
            LocalKind::Static => ItemDetail::Static { body_holds_items: true },
            LocalKind::Struct | LocalKind::Enum | LocalKind::Union | LocalKind::Trait
            | LocalKind::TypeAlias | LocalKind::Impl | LocalKind::Use | LocalKind::Mod
            | LocalKind::ExternBlock | LocalKind::ExternCrate | LocalKind::MacroRules
            | LocalKind::MacroDef | LocalKind::Other => return None,
        })
    }
}

/// The namespace a body path's first segment is looked up in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LocalNs {
    Value,
    Type,
}

/// One local item of a body, as kept.
#[derive(Clone, Copy, Debug)]
pub struct Row<'n> {
    /// The block it is declared in (the body's `ScopeId`).
    pub scope: u32,
    pub kind: LocalKind,
    /// Its name; for a `use`, the name it binds; empty for an `impl`.
    pub name: &'n str,
    pub key: LibKey,
    /// Where it is in the enclosing item, item-relative (an expansion's: its outermost call).
    pub range: Range,
    /// A `use`'s path to what it binds, and whether written with a leading `::`; empty else.
    pub path: &'n [&'n str],
    pub abs: bool,
    /// A `use`'s path's first segment's mark, when a macro wrote it (the row's text's marks,
    /// [`LocalHead::marks`]): a `$crate` or opaque `crate` there names the MACRO's crate (the
    /// Reference, "Macros By Example", "Hygiene"; blaze-scope `to_path_marked`, the one reading,
    /// as a module's `use` is read). tracing's `debug!` writes `use $crate::__macro_support::
    /// Callsite as _;` in the block it expands to: `tracing`'s, not the calling crate's. `None`
    /// for a path written in a file, an unmarked word, and every row but a `use`'s.
    pub first_mark: Option<blaze_expand::origin_column::TextMark>,
    /// For a struct, enum, union or type alias ([`LocalKind::in_block_module`]) written in
    /// the body's own text: its block's module in the names library, which binds its name
    /// (checked when kept). A path that names the item is resolved AT this module by the one
    /// name solver, whose answer carries the item's one key (the library's). `None`: the
    /// library made no such module ([`LocalKind::unplaced`]); for every other kind, unused.
    pub module: Option<LibKey>,
}

/// A block of a body that is a module of the names library (blaze-scope blocks.rs): where
/// its braces are in the body's text, and the module's key.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BlockModule {
    /// The offset of its `{` in the body's text.
    pub open: u32,
    /// The offset after its `}`.
    pub close: u32,
    pub module: LibKey,
}

/// A body's local items: each block's parent, and the rows.
#[derive(Clone, Copy, Debug)]
pub struct BodyLocals<'n> {
    pub parents: &'n [Option<u32>],
    pub rows: &'n [Row<'n>],
    /// The body's blocks that are modules holding a kept struct, enum, union or alias (and
    /// the blocks around them), in the order their `{` is written: a type written at an
    /// offset of the body's text is read at the LAST of these that holds the offset (the
    /// innermost), else at the body's module (body.rs `BodyTypes::env_at`).
    pub blocks: &'n [BlockModule],
    /// Each block scope's module, by `ScopeId` (super::scope_table): the one answer to "which
    /// module is this block" for every reader.
    pub scopes: &'n [super::scope_table::ScopeAt],
    /// Where a block's own names are read (D189 S3): the crate's block modules under
    /// `BlockScopes::Modules`, the body's `BodyScope` record under `Bodies` ([`BodyScopes`]).
    /// The one seam every reader of a block's direct names takes (scope_table `direct_name_in`).
    pub names_of_blocks: super::scope_table::BlockNames<'n, 'n>,
}

/// Each body's `BodyScope` record under `BlockScopes::Bodies` (D189 S3), by the body's checker
/// key: a surface body's as the store holds it (the engine's `BodyScope` task), every other
/// body's made in its own lowering by the same `blaze_scope::body_scope::body_scope`. `None`
/// for a body is refused by [`Locals::keep`] (rule 3: never read as the crate's modules).
/// No lifetime parameter: a trait object `dyn BodyScopes<'n>` is invariant in `'n`, which made
/// `Locals<'n>` invariant and with it every `Env<'e>` holding `&'e Locals<'e>` (types.rs
/// `Env::body`): a shorter `Env` could no longer be made from a longer one (heads.rs
/// `own_env`, preds.rs `param_bound`), and a body's `Env` borrowed the store for `'n` (body.rs
/// `lower_at`). Held as `&'n (dyn BodyScopes + 'n)`, its answers live for `'n`. The one
/// supplier: super::body_scopes `Supplied`.
pub trait BodyScopes {
    /// The record of the body whose names-library key is `body` ([`Locals::library_body`]: the
    /// key its blocks' modules and its `BodyScope` record are keyed under), or why none is held.
    fn of(&self, body: LibKey) -> Result<&blaze_scope::body_scope::BodyScopeView<'_>, NoBodyScope>;
}

/// Why a body has no `BodyScope` record under `BlockScopes::Bodies`: the body is refused by
/// name with it (rule 3), never read as the crate's block modules.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NoBodyScope {
    /// The names library holds no item whose body is this text ([`Locals::library_body`]).
    NoLibraryBody,
    /// No crate of the request is the body's, or its crate's solve held no such body.
    NotHeld,
    /// A surface body whose record the store does not hold (the engine's `BodyScope` task
    /// wrote none for it): never made here instead (rule 3, no fallback).
    NotStored,
    /// The crate's tree record did not read, so no body of it can be solved.
    NoTreeRecord,
    /// `blaze_scope::body_scope::body_scope` refused the body; its words are the supplier's
    /// (`Supplied::refusals`).
    Refused,
    /// The record made here could not be written.
    Unwritable,
    /// The record's bytes did not read back.
    Unreadable,
}

impl NoBodyScope {
    /// The refusal's words, naming the cause (the body is named by the refusal's item).
    pub fn form(self) -> &'static str {
        match self {
            NoBodyScope::NoLibraryBody => "a body the names library holds no item for, under --block-scopes=bodies (D189 S3)",
            NoBodyScope::NotHeld => "a body its crate's solve did not hold, under --block-scopes=bodies (D189 S3)",
            NoBodyScope::NotStored => "a surface body whose BodyScope record the store does not hold, under --block-scopes=bodies (D189 S3)",
            NoBodyScope::NoTreeRecord => "a body whose crate's tree record did not read, under --block-scopes=bodies (D189 S3)",
            NoBodyScope::Refused => "a body whose BodyScope solve was refused, under --block-scopes=bodies (D189 S3)",
            NoBodyScope::Unwritable => "a body whose BodyScope record could not be written, under --block-scopes=bodies (D189 S3)",
            NoBodyScope::Unreadable => "a body whose BodyScope record did not read back, under --block-scopes=bodies (D189 S3)",
        }
    }
}

/// What a local item's head is made from: its text, its module (its enclosing body's), the
/// module its head's names are read at, and where it is declared (the body and block whose
/// names its own body sees beyond its own).
#[derive(Clone, Copy, Debug)]
pub struct LocalHead<'n> {
    pub lib: LibKey,
    pub kind: LocalKind,
    pub text: &'n str,
    /// The enclosing body's module: where the item's own body is lowered (its `module_path!()`,
    /// its macro host), its names found first among the blocks around it ([`Locals::find`]).
    pub module: LibKey,
    /// The module of the block it is declared in (super::scope_table `ScopeAt::module`): where
    /// the names its HEAD writes are read. The Reference, "Statements", "Item declarations":
    /// the item's scope is the block, and "Names", "Scopes", "Item scopes": a block's items are
    /// in scope in the whole block, so `unsafe fn do_call<F, R>(data: *mut Data<F, R>)` beside
    /// `union Data<F, R>` in one fn body (the pinned std's `panicking::catch_unwind`) names the
    /// block's `Data`, which the body's module does not hold.
    pub names_at: LibKey,
    pub enclosing: ItemKey,
    pub scope: u32,
    /// Where it is in its enclosing body's text (blaze-zir `ZirBodyView::site`): `text`'s own range
    /// when written there, else (`copied`) the outermost macro call whose expansion wrote it.
    pub range: Range,
    /// `text` is a copy of an expansion's words (a macro call in the enclosing body wrote the
    /// item: tracing's `event!` its callsite `static`), not a slice of the enclosing text at
    /// `range`: what a `line!()` in it places by (front2 body_host.rs `BodyAt::fixed`).
    pub copied: bool,
    /// The marks of `text`'s words when a macro wrote the enclosing item (front2 item_site.rs):
    /// the enclosing body's own ([`Enclosing::marks`]), of which `text` is a slice. Its head,
    /// its generics and its own body read every path by them, so a `$crate` the expansion
    /// wrote as `crate` names the macro's crate (bstd's `main!` writes `static MANIFEST:
    /// $crate::grant::Manifest` and `fn hosted(cx: &$crate::Cx, ..)` in the user's `main`).
    /// A row a macro call INSIDE the body wrote is a copy: its column is made with it from the
    /// lowered body's marks of the words it copies (`ZirBodyView::marks_in`,
    /// `mark_site::column_of_copy`). `None` for a text of a file, and for a copy with no
    /// marked word.
    pub marks: Option<TextMarks<'n>>,
}

/// A body names a local item of a form whose record this front end does not make yet: the
/// item, its form, and where it is in its enclosing item.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LocalGap {
    pub item: LibKey,
    pub form: &'static str,
    pub range: Range,
}

impl core::fmt::Display for LocalGap {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{} ({:x}, at {}..{} of its enclosing item) has no record yet", self.form, self.item, self.range.start, self.range.end)
    }
}

/// The body being kept: whose it is and the text it was lowered from.
#[derive(Clone, Copy)]
pub struct Enclosing<'n> {
    /// The body's checker key.
    pub owner: ItemKey,
    /// Its item (a member's: its container).
    pub item: LibKey,
    pub krate: usize,
    pub module: LibKey,
    /// The text the body was lowered from.
    pub text: &'n str,
    /// The marks of `text`'s words when a macro wrote the body's item (`Site::marks` in
    /// body.rs; `text` is a slice of their text); `None` for a text of a file.
    pub marks: Option<TextMarks<'n>>,
}

/// The names library's key of the body `owner` whose text is `text`, lowered under `item` (a
/// member's: its container): `item` when its text is that slice; a MEMBER by its container,
/// kind and name, a cfg twin told by its text's value (keys.rs `source_member`, the one way a
/// member is found, as heads.rs `read_const_body`); for an owner the keys file as no member,
/// the first member of `item` whose text is that slice. `None`: a text the library lists
/// under `item` as no body (a local item's own, an anonymous constant's rendering). The one
/// home for body.rs (`body_at`, the body's block modules), [`Locals::keep`] and glob_uses.rs
/// `PatternBlocks::of`.
///
/// A member is never found by the slice: a seeded member's text is borrowed from its head
/// (tables/head.rs `member_definition`), not the slice `each_member` serves, so the slice
/// test found none, and a method's body had no place and no block modules (tempo rt-loop
/// a2210: `line!()` refused in 167 methods; blaze-cli engine_check_tests.rs
/// `engine_check_checks_a_tracing_event_in_a_method`, `engine_check_reads_a_block_import_in_a_method`).
pub(super) fn library_item_or_member<'n, S: NamesSource<'n>>(names: S, keys: &Keys, item: LibKey, owner: ItemKey, text: &str) -> Option<LibKey> {
    let same = |t: &str| core::ptr::eq(t.as_ptr(), text.as_ptr()) && t.len() == text.len();
    if names.seeded_text_of(item).is_some_and(|it| same(it.text)) {
        return Some(item);
    }
    if let Some(super::keys::Origin::Member { .. }) = keys.origin(owner) {
        return keys.source_member(names, owner, text).map(|(_, m)| m.key);
    }
    // The first member whose text is the body's, in declaration order.
    let mut found = None;
    names.each_member(item, &mut |m| {
        if found.is_none() && same(m.text) {
            found = Some(m.key);
        }
    });
    found
}

/// The exact text `blaze-scope::blocks` scanned for `owner_item` (top-level item or associated
/// member): `impl_header` for `Impl`, `trait_head` for `Trait`, whole text for all other items
/// and associated members (`NamesSource::member_owner`).
pub(super) fn owner_scanned_text<'n, S: NamesSource<'n>>(names: S, owner_item: LibKey) -> Option<&'n str> {
    if let Some(it) = names.seeded_text_of(owner_item) {
        return Some(if let Some(header) = it.impl_header {
            header
        } else if matches!(names.detail_of(owner_item), Some(ItemDetail::Trait)) {
            blaze_zir::nested::trait_head(it.text)
        } else {
            it.text
        });
    }
    let (container, _) = names.member_owner(owner_item)?;
    let mut found = None;
    names.each_member(container, &mut |m| {
        if found.is_none() && m.key == owner_item {
            found = Some(m.text);
        }
    });
    found
}

/// Enclosing library item and byte alignment for a head-level anonymous constant
/// (`"const _: TY = { <expr> };"`), used to map its blocks back to the enclosing item's
/// `blaze-scope` block modules (or to a type-macro expansion's `statements_as_items` block
/// modules when [`Self::expansion`] is `Some`).
#[derive(Clone, Copy, Debug)]
pub(super) struct HeadAnon<'n> {
    pub owner_item: LibKey,
    pub expr_offset: u32,
    pub expr_len: u32,
    pub prefix: u32,
    /// When `Some`, the expression came from expanding a type macro in `owner_item`'s head:
    /// `(call_key, exp_text, root_call_offset)`.
    pub expansion: Option<(LibKey, &'n str, u32)>,
    /// Leaf substitutions applied to the expression text (`const_inherent`/`const_qpath`),
    /// mapping byte offsets past `prefix` back to byte offsets in the original expression slice.
    pub edits: &'n [super::anon::TextEdit],
}

/// Where textual macro lookup starts for a synthetic constant.
pub(super) enum AnonMacroContext {
    Block(LibKey),
    Head(LibKey),
    Body(ItemKey),
}

/// Stretch reuse batches small copies across bodies in frame-backed pages. A copied
/// row can outlive the store (for example, a head seed can retain its text), so a
/// page is never reset when the scratch maps detach. Large slices go directly to
/// the same frame. One-shot stores use the frame directly to avoid page slack.
const PAGE_BYTES: usize = 8 * 1024;

enum Copies<'n> {
    Direct,
    Paged(Option<&'n Erased<&'n Inline<PAGE_BYTES>>>),
}

/// Local-item maps are disposable. Their borrowed contents live in the command frame.
pub struct Locals<'n> {
    pub(super) frame: &'n Frame,
    bodies: Covariant<'static, Map<ItemKey, BodyLocals<'n>>>,
    heads: Covariant<'static, Map<ItemKey, LocalHead<'n>>>,
    /// The fns and statics of `extern` blocks declared in bodies, by checker key: each one's
    /// block's ABI and its safety ([`super::foreign_locals`]). Each is in `heads` too.
    foreign: Covariant<'static, Map<ItemKey, LocalForeign<'n>>>,
    /// The anonymous constants written in a body that name its items ([`super::anon::Ask::in_body`]),
    /// by checker key: the body and the block the expression is written in. A name in the
    /// constant's own body continues there ([`Locals::find`]), as a local item's does; the
    /// constant is no item, so it is not in `heads`.
    anons: Covariant<'static, Map<ItemKey, (ItemKey, u32)>>,
    /// Head-level anonymous constants that may declare items or invoke macros inside a block,
    /// mapped back to the enclosing library item whose `blaze-scope` block modules hold them.
    head_anons: Covariant<'static, Map<ItemKey, HeadAnon<'n>>>,
    /// Each block module (`__blaze_block_*`) owned by a lowered body, mapping the block module's
    /// library key back to its enclosing body's checker key: what `type_name` prints items
    /// declared in that block (`struct LocalStruct;` in `fn outer`) under (`crate::outer::LocalStruct`).
    block_owners: Covariant<'static, Map<LibKey, ItemKey>>,
    copies: Copies<'n>,
    /// The scope table's planted bug, for the test that must catch it; `Planted::None` else.
    planted: super::scope_table::Planted,
    /// Under `BlockScopes::Bodies`, each body's record ([`BodyScopes`]); `None` under `Modules`.
    body_scopes: Option<&'n (dyn BodyScopes + 'n)>,
}

/// `Locals` is covariant in `'n` (body.rs, heads.rs, preds.rs make a shorter `Env<'e>` from a
/// longer one): a field invariant in `'n` (a trait object with a lifetime parameter, a `Cell`,
/// a `&mut`) fails to compile here, not at those sites. Keep [`BodyScopes`] lifetime-free.
#[expect(dead_code, reason = "a compile-time proof of covariance, never called")]
fn covariant<'s, 'l: 's>(locals: &'s Locals<'l>) -> &'s Locals<'s> {
    locals
}

impl<'n> Locals<'n> {
    pub fn new(frame: &'n Frame, alloc: Alloc<'static>) -> Locals<'n> {
        Locals {
            frame,
            bodies: Covariant::new(Map::new(), alloc),
            heads: Covariant::new(Map::new(), alloc),
            foreign: Covariant::new(Map::new(), alloc),
            anons: Covariant::new(Map::new(), alloc),
            head_anons: Covariant::new(Map::new(), alloc),
            block_owners: Covariant::new(Map::new(), alloc),
            copies: Copies::Direct,
            planted: super::scope_table::Planted::None,
            body_scopes: None,
        }
    }

    pub fn clear(&mut self) {
        let Locals { frame: _, bodies, heads, foreign, anons, head_anons, block_owners, copies: _, planted, body_scopes } = self;
        bodies.clear();
        heads.clear();
        foreign.clear();
        anons.clear();
        head_anons.clear();
        block_owners.clear();
        *planted = super::scope_table::Planted::None;
        *body_scopes = None;
    }

    /// Keep map capacity in body scratch. Only data exposed for 'n goes in the frame.
    pub(super) fn begin_body_reuse(&mut self, work: Alloc<'static>) {
        self.bodies = Covariant::new(Map::new(), work);
        self.heads = Covariant::new(Map::new(), work);
        self.foreign = Covariant::new(Map::new(), work);
        self.anons = Covariant::new(Map::new(), work);
        self.head_anons = Covariant::new(Map::new(), work);
        self.block_owners = Covariant::new(Map::new(), work);
        if let Copies::Direct = self.copies {
            self.copies = Copies::Paged(None);
        }
        self.planted = super::scope_table::Planted::None;
        self.body_scopes = None;
    }

    /// Detach scratch maps before the body allocator resets.
    pub(super) fn end_body_reuse(&mut self, heads_alloc: Alloc<'static>) {
        self.bodies = Covariant::new(Map::new(), heads_alloc);
        self.heads = Covariant::new(Map::new(), heads_alloc);
        self.foreign = Covariant::new(Map::new(), heads_alloc);
        self.anons = Covariant::new(Map::new(), heads_alloc);
        self.head_anons = Covariant::new(Map::new(), heads_alloc);
        self.block_owners = Covariant::new(Map::new(), heads_alloc);
        self.planted = super::scope_table::Planted::None;
        self.body_scopes = None;
    }

    /// Reserve enough room for the next single allocation, including worst-case
    /// alignment padding. No reference borrows the page cursor or a map.
    fn storage<T>(&mut self, len: usize) -> Arena<'n> {
        let frame: &'n Frame = self.frame;
        let Copies::Paged(current) = &mut self.copies else { return frame.arena() };
        let bytes = core::mem::size_of::<T>().saturating_mul(len).saturating_add(core::mem::align_of::<T>() - 1);
        if bytes > PAGE_BYTES || len == 0 {
            return frame.arena();
        }
        if let Some(page) = *current {
            if page.inner().remaining() >= bytes {
                return page.arena();
            }
        }
        let buffer: &'n Inline<PAGE_BYTES> = frame.alloc(Inline::new());
        let page: &'n Erased<&'n Inline<PAGE_BYTES>> = frame.alloc(Erased::new(buffer));
        *current = Some(page);
        page.arena()
    }

    fn copy_slice<T: Copy + 'n>(&mut self, values: &[T]) -> &'n [T] {
        self.storage::<T>(values.len()).put_slice(values)
    }

    fn copy_str(&mut self, text: &str) -> &'n str {
        self.storage::<u8>(text.len()).put_str(text)
    }

    /// Reads every body kept after this under `BlockScopes::Bodies`: its block names from its
    /// `BodyScope` record (D189 S3). Never called under `Modules`.
    pub fn read_body_scopes(&mut self, scopes: &'n (dyn BodyScopes + 'n)) {
        self.body_scopes = Some(scopes);
    }

    /// Files the anonymous constant `key` as written in block `scope` of the body `owner`
    /// ([`super::anon::file_asked`]). Its key says both ([`super::anon::Ask::in_body`]), so one
    /// key is never filed at two places.
    pub(super) fn file_anon(&mut self, key: ItemKey, owner: ItemKey, scope: u32) {
        let maps = self.anons.get().1;
        with alloc = maps {
            self.anons.insert(key, (owner, scope));
        }
    }

    fn enclosing_scope(&self, key: ItemKey) -> Option<(ItemKey, u32)> {
        match self.head(key) {
            Some(h) => Some((h.enclosing, h.scope)),
            None => self.anons.get().0.get(&key).copied(),
        }
    }

    /// Each scope already inherits its nearest block module. Cross synthetic
    /// bodies and local declarations only while no such module intervenes.
    pub(super) fn anon_macro_context(&self, key: ItemKey) -> Option<AnonMacroContext> {
        if let Some(head) = self.head_anon(key) {
            return Some(AnonMacroContext::Head(head.owner_item));
        }
        let (mut owner, mut scope) = *self.anons.get().0.get(&key)?;
        for _ in 0..self.heads.len() + self.anons.len() {
            if let Some(at) = self.scope_at(owner, scope) {
                // A local item's type environment may already name its declaring
                // block. Use the modules recorded by keep, even in that case.
                if self.block_owner(at.module()).is_some() {
                    return Some(AnonMacroContext::Block(at.module()));
                }
            }
            if let Some(head) = self.head_anon(owner) {
                return Some(AnonMacroContext::Head(head.owner_item));
            }
            let Some(parent) = self.enclosing_scope(owner) else {
                return Some(AnonMacroContext::Body(owner));
            };
            (owner, scope) = parent;
        }
        None
    }

    /// Files the head-level anonymous constant `key` as originating from `owner` in its enclosing
    /// library item, wrapped with a `prefix`-byte synthetic `"const _: TY = { "` header.
    pub(super) fn file_head_anon(&mut self, key: ItemKey, owner: super::anon::HeadOwner, exp_text: Option<&str>, edits: &[super::anon::TextEdit], prefix: u32) {
        let edits: &'n [super::anon::TextEdit] = if edits.is_empty() { &[] } else { self.frame.alloc_slice_copy(edits) };
        let expansion = match (owner.expansion, exp_text) {
            (Some(exp), Some(t)) => Some((exp.call, &*self.frame.alloc_str(t), exp.root_call_offset)),
            (None, _) | (Some(_), None) => None,
        };
        let maps = self.head_anons.get().1;
        with alloc = maps {
            self.head_anons.insert(key, HeadAnon { owner_item: owner.item, expr_offset: owner.offset, expr_len: owner.len, prefix, expansion, edits });
        }
    }

    /// The enclosing library item alignment of a head-level anonymous constant, if any.
    pub(super) fn head_anon(&self, key: ItemKey) -> Option<HeadAnon<'n>> {
        self.head_anons.get().0.get(&key).copied()
    }

    /// Plants the scope table's bug for every body kept after this (tests only:
    /// tests/front2_macro_block_mods.rs must catch it).
    pub fn plant(&mut self, planted: super::scope_table::Planted) {
        self.planted = planted;
    }

    /// The scope table's planted bug (`Planted::None` but in that test).
    pub fn planted(&self) -> super::scope_table::Planted {
        self.planted
    }

    /// Where the names written in block `scope` of the body `owner` are read
    /// (super::scope_table); `None` when the body kept no local items.
    pub fn scope_at(&self, owner: ItemKey, scope: u32) -> Option<super::scope_table::ScopeAt> {
        self.bodies.get().0.get(&owner)?.scopes.get(usize::try_from(scope).ok()?).copied()
    }

    /// The local item whose checker key is `key`, when an `extern` block in a body declares
    /// it: its block's ABI as written and whether it is declared `safe`. `None` for every
    /// other item. The code builder asks this of a callee with no body (with the `#[lang]`
    /// and `#[link_name]` of its head's text, [`Locals::head`]).
    pub fn foreign(&self, key: ItemKey) -> Option<LocalForeign<'n>> {
        self.foreign.get().0.get(&key).copied()
    }

    /// A copy of `text` kept in the command's frame (an anonymous constant's item text,
    /// [`super::anon`]: a head's text lives as long as the names do).
    pub(super) fn keep_text(&self, text: &str) -> &'n str {
        let frame = self.frame;
        frame.alloc_str(text)
    }

    /// How many bodies kept their local items.
    pub fn kept(&self) -> usize {
        self.bodies.len()
    }

    /// The local item whose checker key is `key`.
    pub fn head(&self, key: ItemKey) -> Option<&LocalHead<'n>> {
        self.heads.get().0.get(&key)
    }

    /// The local items of the body `owner`.
    pub fn body(&self, owner: ItemKey) -> Option<&BodyLocals<'n>> {
        self.bodies.get().0.get(&owner)
    }

    /// The body (`ItemKey`) whose lowered block owns the block module `module`.
    pub fn block_owner(&self, module: LibKey) -> Option<ItemKey> {
        self.block_owners.get().0.get(&module).copied()
    }

    /// The body whose row `gap` names, and that row, when the gap names a row by its body's
    /// key (a `use` row's key is its body's: [`Self::keep`]): for a refusal's message (rule
    /// 19), never for a check. One body's rows hold its own key: the answer is the one match
    /// (a `use` tree of several leaves is several rows at one range: the first).
    pub fn row_of_gap(&self, gap: &LocalGap) -> Option<(ItemKey, Row<'n>)> {
        self.bodies.iter()
            .filter_map(|(&owner, b)| b.rows.iter().find(|r| r.key == gap.item && r.range == gap.range).map(|r| (owner, *r)))
            .min_by_key(|(owner, _)| *owner)
    }

    /// The key every local item of `at`'s body is derived under: the body's own, by its
    /// item and its checker key (a member's body is not its container's).
    fn parent(crate_key: blaze_id::CrateItemKey, at: Enclosing<'_>) -> LibKey {
        super::nested_exports::body_key(crate_key, at.item, at.owner)
    }

    /// Keeps the local items of the body `at` lowered to `view`, once per body: their rows in
    /// the frame, their keys filed in `keys`. A body with none keeps nothing. `alloc` holds
    /// the `use` trees' scratch.
    pub fn keep<S: NamesSource<'n>>(&mut self, names: S, keys: &mut Keys, at: Enclosing<'n>, view: &ZirBodyView<'_>, alloc: Alloc<'_>) -> Result<(), HeadError> {
        if self.bodies.contains_key(&at.owner) {
            return Ok(());
        }
        let bad = |why: Why| HeadError::item(at.item, why);
        let scopes = view.scopes.len();
        let count = u32::try_from(scopes)
            .map_err(|_| bad(Why::Unsupported("too many block scopes for a scope id", Range::new(0, 0))))?;
        let mut has_items = false;
        for s in 0..count {
            if view.scope(ScopeId(s)).map_err(|b| bad(Why::from(b)))?.items.len != 0 {
                has_items = true;
                break;
            }
        }
        if !has_items {
            return Ok(());
        }
        // The body's crate's key (every local key is derived under it); a crate the source has
        // not read has no text for the body's item either.
        let crate_key = names.crate_key(at.krate).ok_or(HeadError::NoText(at.item))?;
        let parent = Self::parent(crate_key, at);
        // The body's blocks as the names library made them modules: the same scan of the same
        // text, so the same keys (`blaze_scope::blocks::block_modules`). A local fn's, const's
        // or static's own body is the library's item of its block's module when its blocks
        // are written (`Self::library_twin`). A head-level anonymous constant maps its blocks
        // back to its enclosing library item's block modules (`self.head_anons`).
        let text_len = u32::try_from(at.text.len())
            .map_err(|_| bad(Why::Unsupported("a body too large for item-relative ranges", Range::new(0, 0))))?;
        let nested = with alloc = alloc { blaze_zir::nested::scan(at.text) };
        let (modules, scope_body) = self.body_block_modules(names, keys, crate_key, at.item, at.owner, at.text, &nested, alloc);
        // The module of each block scope of the body, by the scope (super::scope_table): built
        // once, here, and kept with the body. A refusal names the whole item: the table is the
        // body's.
        let whole = Range::new(0, text_len);
        let table = super::scope_table::build(crate_key, at.module, view, &nested, modules.as_ref().map(super::scope_table::OwnedHandBlocks::as_ref), self.planted, alloc)
            .map_err(|r| bad(Why::Unsupported(r.form(), whole)))?;
        // The blocks whose module is known to exist: one that binds a kept item's name, and
        // the blocks around it.
        let mut known = Covariant::new(Vec::new(), alloc);
        with alloc = alloc { known.resize(nested.blocks.len(), false); }
        let maps = self.bodies.get().1;
        let parents = self.storage::<Option<u32>>(scopes).put_iter((0..scopes).map(|_| None::<u32>));
        let mut rows: Covariant<'_, Vec<Row<'n>>> = Covariant::new(Vec::new(), alloc);
        for (s, slot) in (0..count).zip(parents.iter_mut()) {
            let scope = view.scope(ScopeId(s)).map_err(|b| bad(Why::from(b)))?;
            *slot = scope.parent.map(|p| p.0);
            // Where a head written in this block reads its names: the block's module (its own
            // items, then the blocks around it through that module's `use super::*`, then the
            // body's module), the scope table's one answer for the scope ([`LocalHead::names_at`]).
            let names_at = table
                .at(s)
                .map(super::scope_table::ScopeAt::module)
                .ok_or_else(|| bad(Why::Unsupported("a block scope of a body that its scope table does not hold", whole)))?;
            let end = scope.items.start.checked_add(scope.items.len)
                .ok_or_else(|| bad(Why::Unsupported("a block scope whose local item range overflows", whole)))?;
            for i in scope.items.start..end {
                let row = view.row(RowIdx(i)).map_err(|b| bad(Why::from(b)))?;
                let it = view.local_item(row).map_err(|b| bad(Why::from(b)))?;
                let kind = LocalKind::of(it.syntax);
                let range = view.site(it.range).map_err(|t| bad(Why::from(t)))?;
                // The text: the enclosing item's own where written there, else (an
                // expansion's) a copy kept by the command frame.
                // Its words' marks: the enclosing text's, of which a row written there is a
                // slice ([`LocalHead::marks`]); a copy's, made with it from the lowered body's
                // marks of the expansion words it copies (`ZirBodyView::marks_in`), since no column
                // reaches from the copy back to a marked text.
                let copied = view.item_relative(it.range).is_none();
                let (text, marks): (&'n str, Option<TextMarks<'n>>) = match view.item_relative(it.range) {
                    Some(r) => {
                        let invalid = || bad(Why::from(blaze_zir::body::TextAt::Malformed(it.range)));
                        let start = usize::try_from(r.start).map_err(|_| invalid())?;
                        let end = usize::try_from(r.end).map_err(|_| invalid())?;
                        (at.text.get(start..end).ok_or_else(invalid)?, at.marks)
                    }
                    None => {
                        let copy: &'n str = self.copy_str(view.text_at(it.range).map_err(|t| bad(Why::from(t)))?);
                        let marked = with alloc = alloc { view.marks_in(it.range) }.map_err(|t| bad(Why::from(t)))?;
                        let marks = match marked.is_empty() {
                            true => None,
                            false => {
                                let unwritten = |_| bad(Why::Unsupported("a local item's copied text whose marks' column cannot be written", range));
                                let bytes = with alloc = alloc { Covariant::new(blaze_zir::body::mark_site::column_of_copy(copy, &marked).map_err(unwritten)?, alloc) };
                                let bytes: &'n [u8] = self.copy_slice(&bytes);
                                let (column, _) = blaze_expand::origin_column::OriginsRef::open(bytes).map_err(unwritten)?;
                                Some(TextMarks { text: copy, column })
                            }
                        };
                        (copy, marks)
                    }
                };
                let name: &'n str = match it.name {
                    Some(n) => self.copy_str(view.name_text(n).map_err(|t| bad(Why::from(t)))?),
                    None => "",
                };
                // An `extern crate`'s lowering row has no name (its crate is a NAME_REF and
                // its `as` name is inside the rename): the name it binds is read from its
                // text by the Reference's grammar (super::block_crates); `as _` binds none.
                let name: &'n str = if kind == LocalKind::ExternCrate {
                    match super::block_crates::extern_crate_binding(text) {
                        Ok(super::block_crates::ExternBinding::Named(bound)) => bound,
                        Ok(super::block_crates::ExternBinding::Unbound) => "",
                        Err(unread) => return Err(bad(Why::Unsupported(unread.form(), range))),
                    }
                } else {
                    name
                };
                if kind == LocalKind::Use {
                    // A `use` binds one name per leaf; each is a row of its own.
                    let tree = use_tree(text);
                    let Some(leaves) = blaze_scope::task::use_leaves(tree, alloc) else {
                        return Err(bad(Why::Unsupported("a use tree in a block that does not read", range)));
                    };
                    for leaf in leaves.iter() {
                        let bound = match leaf.form {
                            UseForm::Named { rename: Rename::Same, .. } => leaf.segments.last().copied().unwrap_or(""),
                            UseForm::Named { rename: Rename::To(n), .. } => n,
                            // `as _` binds no name, but a trait it names is in scope for
                            // method calls in the block (super::block_traits): its row is kept
                            // under a name no identifier is, never found by `find`.
                            UseForm::Named { rename: Rename::Underscore, .. } => super::block_traits::UNDERSCORE,
                            // A glob's row is kept under a name no identifier is, with the
                            // path before its `*`: a name of the body is looked up through it
                            // lazily, after the block's own items (super::glob_uses).
                            UseForm::Glob => super::glob_uses::GLOB,
                        };
                        // The first segment's mark, read before the segments are copied: the
                        // marks are found by where a segment is in the text they are of.
                        let first_mark = match (marks, leaf.segments.first()) {
                            (Some(m), Some(first)) => {
                                m.mark_of(first).map_err(|_| bad(Why::Unsupported("a use path in a block whose first segment is not in the text its marks are of", range)))?
                            }
                            (None, _) | (Some(_), None) => None,
                        };
                        let path: &'n [&'n str] = self.copy_slice(&leaf.segments);
                        with alloc = alloc {
                            rows.push(Row { scope: s, kind, name: bound, key: parent, range, path, abs: leaf.abs, first_mark, module: None });
                        }
                    }
                    continue;
                }
                if kind == LocalKind::ExternBlock {
                    // An `extern` block declares its fns and statics in the value namespace
                    // of the block it is written in (the Reference, "External blocks",
                    // [items.extern.namespace]): each is a row of this block, a fn's or a
                    // static's like any local one (its key, its text, its head by
                    // `Store::step`), and its block's ABI and its safety are kept beside it
                    // ([`Locals::foreign`]). The block itself binds no name: no row.
                    let edition = names.edition_of(at.krate).ok_or(HeadError::NoText(at.item))?;
                    // Which declarations exist is the crate's cfg's to say (`cfg`, `cfg_attr`).
                    let atoms = names.cfg_atoms(at.krate).ok_or(HeadError::NoText(at.item))?;
                    let (abi, decls) = match super::foreign_locals::declared_for_target(text, edition, &mut super::heads::CrateCfg::of(names, at.krate, atoms), atoms, alloc) {
                        Ok(read) => read,
                        // A macro call inside the block (ring 0.17.14's `prefixed_extern!` in a
                        // body writes `extern "C" { prefixed_item! { .. } }`): what it declares
                        // is its expansion's. The names library made this block a module (a
                        // statement call writes its block: blaze-scope blocks.rs) and expanded
                        // the call there once, so the fns are the block module's items under
                        // the library's keys, each `link_name` value expanded at its place and
                        // its symbol in the crate's link table (front2 links.rs `values_key`).
                        // The body's paths reach them through that module (scope_table.rs
                        // `direct_name_in`): nothing is kept here, nothing is expanded again
                        // (rule 77). A block the library made no module for stays refused.
                        Err(super::foreign_locals::Refused::MacroCall) if table.at(s).and_then(|a| a.own()).is_some() => continue,
                        Err(r) => return Err(bad(Why::Unsupported(r.form(), range))),
                    };
                    let raw_dylib = if let Some(decl) = decls.first().and_then(|d| d.raw_dylib) {
                        let frame = blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer)
                            .map_err(|_| bad(Why::Unsupported("no scratch for raw-dylib", range)))?;
                        let erased = blaze_own::Erased::new(&frame);
                        let dll = blaze_scope::attr_values::raw_dylib_name(decl, erased.bump())
                            .map_err(|why| bad(Why::Unsupported(why, range)))?;
                        Some(self.keep_text(dll))
                    } else {
                        None
                    };
                    let from = view.item_relative(it.range).map(|r| r.start);
                    for d in decls.iter() {
                        let kind = match d.kind {
                            ForeignKind::Fn => LocalKind::Fn,
                            ForeignKind::Static => LocalKind::Static,
                        };
                        // Written in the enclosing item's text: its own place there; an
                        // expansion's: its block's (the outermost call).
                        let range = match from {
                            Some(start) => Range::new(start + d.at.start, start + d.at.end),
                            None => range,
                        };
                        let ordinal = u32::try_from(rows.iter().filter(|r| r.kind == kind && r.name == d.name).count())
                            .map_err(|_| bad(Why::Unsupported("too many local items with the same name and kind", range)))?;
                        let key = super::nested_exports::local_key(crate_key, parent, kind.tag(), d.name, ordinal);
                        with alloc = alloc {
                            rows.push(Row { scope: s, kind, name: d.name, key, range, path: &[], abs: false, first_mark: None, module: None });
                        }
                        let ck = keys.local(key, kind).map_err(HeadError::key)?;
                        with alloc = maps {
                            self.heads.insert(ck, LocalHead { lib: key, kind, text: d.text, module: at.module, names_at, enclosing: at.owner, scope: s, range, copied: from.is_none(), marks });
                        }
                        with alloc = maps {
                            self.foreign.insert(ck, LocalForeign { kind: d.kind, abi, safe: d.safe, wasm_import: d.wasm_import, raw_dylib });
                        }
                    }
                    continue;
                }
                // A struct, enum, union, alias, trait, `mod` or `extern crate` is an item of its
                // block's module (the Reference, "Statements", "Item declarations": its scope is
                // "the block containing the statement", whichever text wrote the block): the
                // module the scope table gives the row's scope as its OWN, when that module binds
                // the name. None: the names library filed no module for the block; a path naming
                // the item is refused by name (`LocalKind::unplaced`), never read at another
                // block.
                let in_module = if kind.in_block_module() {
                    table.at(s).and_then(|a| a.own()).filter(|&m| names.binds(m, blaze_surface::Namespace::Types, name))
                } else {
                    None
                };
                if in_module.is_some() {
                    // The nearest scope at or around the row's that is a block of the body's own
                    // text, and every block around it, are known: a type written there reads at
                    // them (body.rs `env_at`). A chain is at most as long as the body's scopes.
                    let mut sc = Some(s);
                    let mut b = None;
                    for _ in 0..=scopes {
                        let Some(here) = sc else { break };
                        if let Some(hb) = usize::try_from(here).ok().and_then(|i| table.hand_blocks.as_slice().get(i)).copied().flatten() {
                            b = Some(hb);
                            break;
                        }
                        sc = view.scope(ScopeId(here)).map_err(|b| bad(Why::from(b)))?.parent.map(|p| p.0);
                    }
                    // A chain is at most as long as the body's blocks.
                    for _ in 0..nested.blocks.len() {
                        let Some(here) = b else { break };
                        let invalid = || bad(Why::Unsupported("a local item with an invalid enclosing block", range));
                        let index = usize::try_from(here).map_err(|_| invalid())?;
                        let seen = known.as_mut_slice().get_mut(index).ok_or_else(invalid)?;
                        if core::mem::replace(seen, true) {
                            break;
                        }
                        b = nested.blocks.get(index).ok_or_else(invalid)?.parent;
                    }
                }
                // The key: derived from the body's, by kind, name and ordinal among the rows
                // before it of the same kind and name (text order: no dependence on which body
                // was checked first).
                let ordinal = u32::try_from(rows.iter().filter(|r| r.kind == kind && r.name == name).count())
                    .map_err(|_| bad(Why::Unsupported("too many local items with the same name and kind", range)))?;
                let key = super::nested_exports::local_key(crate_key, parent, kind.tag(), name, ordinal);
                with alloc = alloc {
                    rows.push(Row { scope: s, kind, name, key, range, path: &[], abs: false, first_mark: None, module: in_module });
                }
                let ck = keys.local(key, kind).map_err(HeadError::key)?;
                with alloc = maps {
                    self.heads.insert(ck, LocalHead { lib: key, kind, text, module: at.module, names_at, enclosing: at.owner, scope: s, range, copied, marks });
                }
            }
        }
        let rows: &'n [Row<'n>] = self.copy_slice(&rows);
        let mut blocks = Covariant::new(Vec::new(), alloc);
        if let Some(ms) = modules.as_ref() {
            for (b, block) in nested.blocks.iter().enumerate() {
                if let (Some(true), Some(module)) = (known.get().0.get(b).copied(), ms.as_ref().modules.get(b).copied().flatten()) {
                    with alloc = alloc { blocks.push(BlockModule { open: block.open, close: block.close, module }); }
                }
            }
        }
        let blocks: &'n [BlockModule] = self.copy_slice(&blocks);
        let scopes: &'n [super::scope_table::ScopeAt] = self.copy_slice(&table.scopes);
        for scope in scopes.iter() {
            if let Some(m) = scope.own() {
                with alloc = maps {
                    self.block_owners.insert(m, at.owner);
                }
            }
        }
        for block in blocks.iter() {
            with alloc = maps {
                self.block_owners.insert(block.module, at.owner);
            }
        }
        let names_of_blocks = match self.body_scopes {
            None => super::scope_table::BlockNames::Modules,
            Some(s) => match scope_body {
                Some(body) => match s.of(body) {
                    Ok(view) => super::scope_table::BlockNames::Bodies(view),
                    // Non-held bodies (no block items/macros) and dependency bodies outside this
                    // crate's `BZHB` table cleanly use `BlockNames::Modules`.
                    Err(NoBodyScope::NotHeld) => super::scope_table::BlockNames::Modules,
                    Err(why) => return Err(bad(Why::Unsupported(why.form(), whole))),
                },
                None => super::scope_table::BlockNames::Modules,
            },
        };
        with alloc = maps {
            self.bodies.insert(at.owner, BodyLocals { parents, rows, blocks, scopes, names_of_blocks });
        }
        Ok(())
    }

    /// The names-library block modules for `nested` (the scan of `text`, lowered as body `owner`
    /// under `item`), returning `(modules, scope_body)` where `scope_body` is the library key
    /// owning those block modules (for `--block-scopes=bodies`).
    ///
    /// For a library item/member body (or a local fn/const/static twin), derives modules directly
    /// via `blaze_scope::blocks::block_modules`. For a synthetic head-level anonymous constant
    /// (`"const _: TY = { <expr> };"`), maps each block back to the enclosing library item's
    /// `blaze-scope` block modules (`self.head_anons`).
    #[expect(clippy::too_many_arguments, reason = "one shared lookup of a body's block modules across keep, body_blocks, and PatternBlocks")]
    pub(super) fn body_block_modules<'a, S: NamesSource<'n>>(
        &self,
        names: S,
        keys: &Keys,
        crate_key: blaze_id::CrateItemKey,
        item: LibKey,
        owner: ItemKey,
        text: &str,
        nested: &blaze_zir::nested::Nested<'_>,
        alloc: Alloc<'a>,
    ) -> (Option<super::scope_table::OwnedHandBlocks<'a>>, Option<LibKey>) {
        if nested.end != blaze_zir::nested::NestedEnd::Whole {
            return (None, None);
        }
        if let Some(body) = self.library_body(names, keys, item, owner, text) {
            let hand = super::scope_table::OwnedHandBlocks::library(crate_key, body, nested, alloc);
            return (Some(hand), Some(body));
        }
        let Some(ha) = self.head_anons.get().0.get(&owner).copied() else {
            return (None, None);
        };
        if let Some((call_key, exp_text, _)) = ha.expansion {
            let Ok(exp_blocks) = blaze_scope::expanded_blocks::expansion_blocks(exp_text, alloc) else {
                return (None, None);
            };
            let block_count = exp_blocks.nested.blocks.len();
            let mut exp_modules = Covariant::new(Vec::new(), alloc);
            with alloc = alloc { exp_modules.resize(block_count, None); }
            for (b, block) in exp_blocks.nested.blocks.iter().enumerate() {
                let Some(ordinal) = exp_blocks.ordinals.get(b).copied().flatten() else { continue };
                let outer = match block.parent {
                    None | Some(0) => Some(call_key),
                    Some(p) => usize::try_from(p).ok().and_then(|idx| exp_modules.get().0.get(idx)).copied().flatten(),
                };
                let name = blaze_scope::expanded_blocks::expansion_block_name(call_key, ordinal, alloc);
                let Some(slot) = exp_modules.as_mut_slice().get_mut(b) else { return (None, None) };
                *slot = outer.map(|o| blaze_scope::task::key_of(crate_key, o, "mod", name.as_str(), 0));
            }
            let wrap = blaze_scope::expanded_blocks::WRAP_OPEN;
            let wrapped_offset = wrap.saturating_add(ha.expr_offset);
            let wrapped_end = wrapped_offset.saturating_add(ha.expr_len);
            let enclosing_module = exp_blocks
                .nested
                .blocks
                .iter()
                .enumerate()
                .skip(1)
                .rev()
                .find(|(_, b)| b.open < wrapped_offset && wrapped_end < b.close)
                .and_then(|(idx, _)| exp_modules.get().0.get(idx).copied().flatten());
            let mut mapped: Covariant<'a, Vec<Option<LibKey>>> = Covariant::new(with alloc = alloc { Vec::with_capacity(nested.blocks.len().min(4096)) }, alloc);
            let mut any = false;
            for blk in nested.blocks.iter() {
                let module = if blk.open >= ha.prefix {
                    super::anon::orig_offset(ha.edits, blk.open - ha.prefix)
                        .and_then(|rel| wrapped_offset.checked_add(rel))
                        .and_then(|target_open| exp_blocks.nested.blocks.binary_search_by_key(&target_open, |b| b.open).ok())
                        .and_then(|idx| exp_modules.get().0.get(idx).copied().flatten())
                } else {
                    enclosing_module
                };
                any |= module.is_some();
                with alloc = alloc { mapped.push(module) };
            }
            let mut call_keys: Covariant<'a, Vec<(u32, LibKey)>> = Covariant::new(Vec::new(), alloc);
            let lookup_exp_call = |start: u32| -> Option<LibKey> {
                let rel = start.checked_sub(ha.prefix)?;
                let owner_start = wrapped_offset.checked_add(super::anon::orig_offset(ha.edits, rel)?)?;
                let (block, n) = super::scope_table::statement_call(&exp_blocks.nested, owner_start)?;
                let owner_mod = if block == 0 {
                    call_key
                } else {
                    usize::try_from(block).ok().and_then(|idx| exp_modules.get().0.get(idx)).copied().flatten()?
                };
                Some(blaze_scope::task::key_of(crate_key, owner_mod, "MacroCall", "", n))
            };
            for c in nested.calls.iter().chain(nested.head_calls.iter()) {
                if let Some(ck) = lookup_exp_call(c.range.start).or_else(|| lookup_exp_call(c.path.start)) {
                    with alloc = alloc { call_keys.push((c.range.start, ck)) };
                    if c.path.start != c.range.start {
                        with alloc = alloc { call_keys.push((c.path.start, ck)) };
                    }
                }
            }
            return if any || !call_keys.is_empty() {
                (
                    Some(super::scope_table::OwnedHandBlocks::Mapped { modules: mapped, call_keys }),
                    Some(ha.owner_item),
                )
            } else {
                (None, None)
            };
        }
        let Some(owner_text) = owner_scanned_text(names, ha.owner_item) else {
            return (None, None);
        };
        let owner_nested = with alloc = alloc { blaze_zir::nested::scan(owner_text) };
        if owner_nested.end != blaze_zir::nested::NestedEnd::Whole {
            return (None, None);
        }
        let owner_modules = blaze_scope::blocks::block_modules(crate_key, ha.owner_item, &owner_nested, alloc);
        let owner_head_mod = (!owner_nested.head_calls.is_empty()).then(|| blaze_scope::blocks::head_call_module(crate_key, ha.owner_item));
        let expr_end = ha.expr_offset.saturating_add(ha.expr_len);
        // When `const_term` stripped the outer `{ ... }` of a const generic argument, the
        // synthetic outer wrapper `{` (`open < prefix`) stands for the innermost block of
        // `owner_nested` strictly enclosing `[expr_offset, expr_end]`.
        let enclosing_module = owner_nested
            .blocks
            .iter()
            .enumerate()
            .rev()
            .find(|(_, b)| b.open < ha.expr_offset && expr_end < b.close)
            .and_then(|(idx, _)| owner_modules.get(idx).copied().flatten());
        let mut mapped: Covariant<'a, Vec<Option<LibKey>>> = Covariant::new(with alloc = alloc { Vec::with_capacity(nested.blocks.len().min(4096)) }, alloc);
        let mut any = false;
        for blk in nested.blocks.iter() {
            let module = if blk.open >= ha.prefix {
                super::anon::orig_offset(ha.edits, blk.open - ha.prefix)
                    .and_then(|rel| ha.expr_offset.checked_add(rel))
                    .and_then(|target_open| owner_nested.blocks.binary_search_by_key(&target_open, |b| b.open).ok())
                    .and_then(|idx| owner_modules.get(idx).copied().flatten())
            } else {
                enclosing_module
            };
            any |= module.is_some();
            with alloc = alloc { mapped.push(module) };
        }
        // Map direct macro calls inside the synthetic head constant back to their `blaze-scope`
        // `MacroCall` keys in `owner_nested` (covering both braced calls in `owner_nested.calls`
        // and unbraced calls in `owner_nested.head_calls`, preserving exact owner-item ordinals).
        let mut call_keys: Covariant<'a, Vec<(u32, LibKey)>> = Covariant::new(Vec::new(), alloc);
        let lookup_owner_call = |start: u32| -> Option<LibKey> {
            let rel = start.checked_sub(ha.prefix)?;
            let owner_start = ha.expr_offset.checked_add(super::anon::orig_offset(ha.edits, rel)?)?;
            if let Some((block, n)) = super::scope_table::statement_call(&owner_nested, owner_start) {
                let owner_mod = usize::try_from(block).ok().and_then(|idx| owner_modules.get(idx)).copied().flatten()?;
                return Some(blaze_scope::task::key_of(crate_key, owner_mod, "MacroCall", "", n));
            }
            let head_mod = owner_head_mod?;
            let n = super::scope_table::head_call(&owner_nested, owner_start)?;
            Some(blaze_scope::task::key_of(crate_key, head_mod, "MacroCall", "", n))
        };
        for c in nested.calls.iter().chain(nested.head_calls.iter()) {
            if let Some(ck) = lookup_owner_call(c.range.start).or_else(|| lookup_owner_call(c.path.start)) {
                with alloc = alloc { call_keys.push((c.range.start, ck)) };
                if c.path.start != c.range.start {
                    with alloc = alloc { call_keys.push((c.path.start, ck)) };
                }
            }
        }
        if any || !call_keys.is_empty() {
            (
                Some(super::scope_table::OwnedHandBlocks::Mapped { modules: mapped, call_keys }),
                Some(ha.owner_item),
            )
        } else {
            (None, None)
        }
    }

    /// The library's key of the body of `item` lowered from `text`, when the names library
    /// has the body as an item's or a member's: the item whose text is the body's text itself
    /// (the same slice); the member of `item` (a member's body is kept under its container)
    /// whose text is; or, for a local `fn`, `const` or `static` ([`Self::library_twin`]), the
    /// item its block's module declares for it. `None`: a body whose blocks the library made
    /// no modules for. The one answer for every reader of a body's block modules
    /// (`Locals::keep`, glob_uses.rs `PatternBlocks::of`).
    pub(super) fn library_body<S: NamesSource<'n>>(&self, names: S, keys: &Keys, item: LibKey, owner: ItemKey, text: &str) -> Option<LibKey> {
        let same = |t: &str| core::ptr::eq(t.as_ptr(), text.as_ptr()) && t.len() == text.len();
        if names.seeded_text_of(item).is_some_and(|it| same(it.text)) {
            return Some(item);
        }
        // A parameter default has independent scope IDs, but its source ranges
        // still index the declaration scanned by the names library.
        if let Some(super::keys::Origin::Member { container, kind: super::keys::MemberKind::Anon, .. }) = keys.origin(owner) {
            if let Some((_, member)) = keys.source_member(names, *container, text) {
                if member.text == text {
                    return Some(member.key);
                }
            }
        }
        if let Some(h) = self.heads.get().0.get(&owner).or_else(|| self.heads.get().0.get(&checker_of(item))) {
            return self.library_twin(names, h, text);
        }
        library_item_or_member(names, keys, item, owner, text)
    }

    /// For a local `fn`, `const`, or `static` whose own text writes a block (making it an item of
    /// its block's names-library module via `NestedItem::body_writes`), returns its names-library
    /// twin key and the subslice of `text` aligned with that twin's scanned text (with leading
    /// comments/whitespace adjusted to match `blaze_zir::nested::scan`).
    pub(super) fn local_head_owner<S: NamesSource<'n>>(&self, names: S, key: ItemKey, text: &'n str) -> Option<(LibKey, &'n str)> {
        let h = self.heads.get().0.get(&key)?;
        let twin = self.library_twin(names, h, text)?;
        let stripped = strip_leading_trivia(text);
        let aligned = if let Some(it) = names.seeded_text_of(twin) {
            let it_lead = it.text.len().saturating_sub(strip_leading_trivia(it.text).len());
            let text_lead = text.len().saturating_sub(stripped.len());
            text_lead.checked_sub(it_lead).and_then(|start| text.get(start..)).unwrap_or(stripped)
        } else {
            stripped
        };
        Some((twin, aligned))
    }

    /// The names library's item for the local `fn`, `const` or `static` `h` whose text is
    /// `text`: the item of the same name its block's module ([`LocalHead::names_at`]) declares
    /// itself, with the same text. The library writes a block holding such an item as a module
    /// when the item's own body writes a block (blaze-zir nested.rs
    /// `NestedItem::body_writes`: std's `init` > `fn reset_sigpipe` > `mod sigpipe`), and then
    /// makes that body's blocks modules under the item's key, which
    /// `blaze_scope::blocks::block_modules` derives from it. `None` when the block is no
    /// module of the library or the module's item of that name is another text (one of two
    /// `cfg`'d fns of one name: the other's).
    fn library_twin<S: NamesSource<'n>>(&self, names: S, h: &LocalHead<'n>, text: &str) -> Option<LibKey> {
        if !matches!(h.kind, LocalKind::Fn | LocalKind::Const | LocalKind::Static) {
            return None;
        }
        let name = self.bodies.get().0.get(&h.enclosing)?.rows.iter().find(|r| r.key == h.lib)?.name;
        let segments = [name];
        let written = blaze_scope::names::Written { kind: blaze_surface::PathKind::Plain, segments: &segments };
        let found = names.walk(h.names_at, blaze_surface::Namespace::Values, written).ok()?.whole(1)?;
        let it = names.text_of(found.key)?;
        // `blaze_zir::nested::scan` skips leading comments (`///`, `/**`, `//`, `/*`) when
        // slicing `NestedItem::range`, whereas `blaze-zir`'s parser `FN`/`CONST`/`STATIC` node
        // includes leading doc comments (e.g. `std::sys::process::unix::<impl Command>::posix_spawn::get_posix_spawn_addchdir`).
        (it.module == h.names_at && strip_leading_trivia(it.text) == strip_leading_trivia(text)).then_some(found.key)
    }

    /// The `(body, scope)` at which an AST node of `owner` with lowered block scope `scope` stands:
    /// inside `owner` at `s` when `scope` is `Some(s)`, or—when `scope` is `None` (a local item's
    /// signature or unblocked initializer, which has no enclosing `Expr::Block` in its own view)—at
    /// the declaring block `(h.enclosing, h.scope)` of that local item (`LocalHead`). `None` for a
    /// non-local item's signature.
    pub fn scope_or_declared(&self, owner: ItemKey, scope: Option<u32>) -> Option<(ItemKey, u32)> {
        match scope {
            Some(s) => Some((owner, s)),
            None => self.head(owner).map(|h| (h.enclosing, h.scope)),
        }
    }

    /// The local item `name` names in `ns`, written in block `scope` of the body `owner`: the
    /// block's items, then each enclosing block's (innermost first); where the body is itself
    /// a local item's, then the blocks around its declaration. `None`: the module's names.
    pub fn find(&self, owner: ItemKey, scope: Option<u32>, name: &str, ns: LocalNs) -> Option<Row<'n>> {
        self.find_matching(owner, scope, name, ns, |_| true)
    }

    /// Like [`Self::find`], returning the innermost matching row for which `accept` returns `true`.
    pub fn find_matching(&self, owner: ItemKey, scope: Option<u32>, name: &str, ns: LocalNs, mut accept: impl FnMut(&Row<'n>) -> bool) -> Option<Row<'n>> {
        let mut body = owner;
        let mut at = scope;
        // Each step out leaves a local item's body or a body's anonymous constant: at most as
        // many steps as there are of both.
        for _ in 0..=self.heads.len() + self.anons.len() {
            if let Some(b) = self.bodies.get().0.get(&body) {
                let mut s = at;
                // A chain is at most as long as the body's blocks.
                for _ in 0..=b.parents.len() {
                    let Some(here) = s else { break };
                    let wanted = |r: &&Row<'n>| {
                        r.scope == here
                            && r.name == name
                            && if ns == LocalNs::Value { r.kind.in_values() } else { r.kind.in_types() }
                            && accept(r)
                    };
                    if let Some(r) = b.rows.iter().find(wanted) {
                        return Some(*r);
                    }
                    s = usize::try_from(here).ok().and_then(|i| b.parents.get(i)).copied().flatten();
                }
            }
            let (enclosing, scope) = self.enclosing_scope(body)?;
            body = enclosing;
            at = Some(scope);
        }
        None
    }

    /// The local item's head, if `key` is one: its kind's outline entry, text and the module
    /// its head's names are read at ([`LocalHead::names_at`]: its block's).
    pub fn head_of(&self, key: LibKey) -> Option<Result<(ItemDetail, &'n str, LibKey), HeadError>> {
        let h = self.heads.get().0.get(&checker_of(key))?;
        Some(match h.kind.detail() {
            Some(d) => Ok((d, h.text, h.names_at)),
            None => Err(HeadError::item(key, Why::Unsupported(h.kind.form(), h.range))),
        })
    }
}

/// Strips leading whitespace, `//...` line comments, and nested `/*...*/` block comments.
fn strip_leading_trivia(mut s: &str) -> &str {
    loop {
        s = s.trim_start();
        if let Some(rest) = s.strip_prefix("//") {
            match rest.split_once('\n') {
                Some((_, tail)) => s = tail,
                None => return "",
            }
        } else if let Some(mut rest) = s.strip_prefix("/*") {
            let mut depth = 1usize;
            while depth > 0 {
                let Some(i) = rest.as_bytes().windows(2).position(|pair| pair == b"/*" || pair == b"*/") else {
                    return "";
                };
                if rest.as_bytes().get(i) == Some(&b'/') {
                    depth += 1;
                } else {
                    depth -= 1;
                }
                let Some(tail) = rest.get(i + 2..) else { return "" };
                rest = tail;
            }
            s = rest;
        } else {
            return s;
        }
    }
}

/// A `use` item's tree: its text after `use`, without the `;` (attributes and a visibility
/// before `use` dropped).
pub(super) fn use_tree(text: &str) -> &str {
    let t = text.trim_end();
    let t = t.strip_suffix(';').unwrap_or(t);
    // The first `use` that is a whole word.
    let bytes = t.as_bytes();
    for (at, word) in t.match_indices("use") {
        let before = at.checked_sub(1).and_then(|i| bytes.get(i));
        let end = at + word.len();
        let boundary = |c: &u8| !(c.is_ascii_alphanumeric() || *c == b'_');
        if before.map_or(true, boundary) && bytes.get(end).map_or(true, boundary) {
            if let Some(suffix) = t.get(end..) {
                return suffix.trim();
            }
        }
    }
    t.trim()
}

#[cfg(test)]
#[test]
fn kept_copies_survive_reuse_and_store_drop() {
    blaze_mem::frame::task(blaze_mem::Tag::Infer, |frame| {
        let maps = blaze_own::testing::heap().alloc();
        let (text, path, large) = {
            let mut locals = Locals::new(frame, maps);
            locals.begin_body_reuse(maps);
            let text = locals.copy_str("café");
            let path = locals.copy_slice(&[text, "item"]);
            locals.clear();
            locals.end_body_reuse(maps);
            locals.begin_body_reuse(maps);
            let large = locals.copy_slice(&[7_u64; PAGE_BYTES / 8 + 1]);
            let next = locals.copy_slice(&[3_u64; PAGE_BYTES / 8 - 1]);
            assert_eq!(next.last(), Some(&3));
            (text, path, large)
        };
        assert_eq!(text, "café");
        assert_eq!(path, &["café", "item"]);
        assert_eq!(large.last(), Some(&7));
    });
}
