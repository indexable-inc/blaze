//! What `blaze run` takes in and what it refuses with: the program's files ([`SourceFile`]),
//! a refusal as a finding ([`Refusal`] under a [`RefusalRule`]), and the plain Rust words for
//! each syntax node a refusal names ([`syntax_name`]). The front end ([`crate::front2`]) makes
//! the refusals; blaze-cli's findings path and the runner read the same ones (one home).

use std::alloc::Global;
use std::boxed::Box;

use parser::SyntaxKind;

/// One source file of the program.
pub struct SourceFile<'t> {
    /// Relative to the package root: "src/main.rs".
    pub path: &'t str,
    pub text: &'t str,
}

/// The rule a [`Refusal`] is under: the ladder's own ids (`ladder:` in a report).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u16)]
pub enum RefusalRule {
    /// A construct this build of blaze does not take yet: `ladder:unsupported`.
    Unsupported = 1,
    /// Text the lexer or the parser refuses: `ladder:syntax`.
    Syntax = 2,
    /// A program the front end refuses for what it says (an unresolved name, a duplicate):
    /// `ladder:program`.
    Program = 3,
    /// Advice, not a refusal: `#[blaze::x]` names no attribute this build knows (blaze-surface's
    /// `tool_attrs::KNOWN`); the attribute stays inert and the program runs:
    /// `ladder:unknown-blaze-attribute`. Its level is the printer's, by this rule (rule 81).
    UnknownBlazeAttribute = 4,
}

impl RefusalRule {
    /// The rule's name in a report.
    pub fn name(self) -> &'static str {
        match self {
            RefusalRule::Unsupported => "ladder:unsupported",
            RefusalRule::Syntax => "ladder:syntax",
            RefusalRule::Program => "ladder:program",
            RefusalRule::UnknownBlazeAttribute => "ladder:unknown-blaze-attribute",
        }
    }

    /// Whether a finding of this rule is advice (the program still runs) rather than a refusal.
    pub fn is_advice(self) -> bool {
        self == RefusalRule::UnknownBlazeAttribute
    }
}

/// One refusal as a finding, the shape blaze-drive's `Print` takes: its file, the enclosing
/// item's first byte (`place`), its byte range relative to `place`, its rule and its words,
/// with no `line:col` (rule 71: positions are byte ranges until printed). For a construct,
/// `construct` is its plain Rust name ([`syntax_name`]) and `message` the sentence about it;
/// `secondary` is a range the construct applies to, relative to `place` too.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Refusal {
    /// Index into the program's files; `None` for a refusal of no file (no root).
    pub file: Option<u32>,
    pub rule: RefusalRule,
    /// The enclosing item's first byte in its file; 0 where none encloses it.
    pub place: u32,
    pub start: u32,
    /// Where the construct ends; equal to `start` where only its first byte is known.
    pub end: u32,
    pub secondary: Option<(u32, u32)>,
    pub construct: Option<&'static str>,
    pub message: Box<str, Global>,
}

/// The sentence a refused construct gets.
pub const NOT_YET: &str = "is not supported by this build of blaze yet";

/// The words a Rust programmer uses for a syntax node of `kind`: what a refusal names. `None`
/// for a token kind; every node kind has an entry (`every_node_kind_has_a_plain_name`).
pub fn syntax_name(kind: SyntaxKind) -> Option<&'static str> {
    use parser::SyntaxKind as K;
    Some(match kind {
        K::ABI => "an `extern \"ABI\"` qualifier",
        K::ARG_LIST => "an argument list",
        K::ARRAY_EXPR => "an array expression `[a, b]`",
        K::ARRAY_TYPE => "an array type `[T; N]`",
        K::ASM_CLOBBER_ABI | K::ASM_CONST | K::ASM_DIR_SPEC | K::ASM_EXPR | K::ASM_LABEL | K::ASM_OPERAND_EXPR | K::ASM_OPERAND_NAMED
        | K::ASM_OPTION | K::ASM_OPTIONS | K::ASM_REG_OPERAND | K::ASM_REG_SPEC | K::ASM_SYM => "inline assembly `asm!`",
        K::ASSOC_ITEM_LIST => "a trait's or impl's item list",
        K::ASSOC_TYPE_ARG => "an associated type argument or bound",
        K::ATTR => "an attribute `#[..]`",
        K::AWAIT_EXPR => "`.await`",
        K::DO_EXPR => "`.do`",
        K::DEFER_EXPR => "`defer`",
        K::ERRDEFER_EXPR => "`errdefer`",
        K::IMPL_DELEGATE => "a trait delegation `by` clause",
        K::USING_CLAUSE | K::USING_PARAM => "a `using` capability clause",
        K::WITH_EXPR | K::WITH_BINDING => "a `with` capability block",
        K::REGION_STMT => "a `region` declaration",
        K::IN_REGION_TYPE => "a region-qualified type `T in r`",
        K::EFFECT_ROW => "an effect row `! {..}`",
        K::REFINED_TYPE => "a refined type `T where ..`",
        K::MACHINE_DEF | K::MACHINE_STATE | K::MACHINE_TRANSITION => "a `machine` state-machine definition",
        K::BECOME_EXPR => "a `become` tail call",
        K::BIN_EXPR => "a binary operator",
        K::BLOCK_EXPR => "a block `{ .. }`",
        K::BOX_PAT => "a `box` pattern",
        K::BREAK_EXPR => "`break`",
        K::CALL_EXPR => "a call",
        K::CAST_EXPR => "an `as` cast",
        K::CFG_ATOM | K::CFG_ATTR_META | K::CFG_COMPOSITE | K::CFG_META | K::CFG_PRED_EXPR | K::CFG_PRED_PAT => "a `cfg` condition",
        K::CLOSURE_EXPR => "a closure",
        K::CONST => "a `const` item",
        K::CONST_ARG => "a const generic argument",
        K::CONST_BLOCK_PAT => "a `const { .. }` pattern",
        K::CONST_PARAM => "a const generic parameter",
        K::CONTINUE_EXPR => "`continue`",
        K::DEREF_PAT => "a `deref!` pattern",
        K::DOC_COMMENT => "a doc comment",
        K::DYN_TRAIT_TYPE => "a trait object type `dyn Trait`",
        K::ENUM => "an `enum`",
        K::EXPR_STMT => "an expression statement",
        K::EXTERN_BLOCK => "an `extern` block",
        K::EXTERN_CRATE => "`extern crate`",
        K::EXTERN_ITEM_LIST => "an `extern` block's item list",
        K::FIELD_EXPR => "a field access `x.f`",
        K::FN => "a fn",
        K::FN_PTR_TYPE => "a fn pointer type `fn(..)`",
        K::FORMAT_ARGS_ARG | K::FORMAT_ARGS_EXPR => "`format_args!`",
        K::FOR_BINDER => "a `for<'a>` binder",
        K::FOR_EXPR => "a `for` loop",
        K::FOR_TYPE => "a higher-ranked type `for<'a> ..`",
        K::GENERIC_ARG_LIST => "a generic argument list `<..>`",
        K::GENERIC_PARAM_LIST => "a generic parameter list `<..>`",
        K::GUARD_PAT => "a pattern with a guard",
        K::IDENT_PAT => "a binding pattern",
        K::IF_EXPR => "`if`",
        K::IMPL => "an `impl` block",
        K::IMPL_RESTRICTION => "an `impl` restriction",
        K::IMPL_TRAIT_TYPE => "an `impl Trait` type",
        K::INCLUDE_BYTES_EXPR => "`include_bytes!`",
        K::INDEX_EXPR => "indexing `a[i]`",
        K::INFER_TYPE => "an inferred type `_`",
        K::ITEM_LIST => "an inline module",
        K::KEY_VALUE_META => "an attribute's `key = value`",
        K::LABEL | K::LIFETIME => "a label or lifetime",
        K::LET_ELSE => "`let .. else`",
        K::LET_EXPR => "`if let` or `while let`",
        K::LET_STMT => "`let`",
        K::LIFETIME_ARG => "a lifetime argument",
        K::LIFETIME_PARAM => "a lifetime parameter",
        K::LITERAL => "a literal",
        K::LITERAL_PAT => "a literal pattern",
        K::LOOP_EXPR => "`loop`",
        K::MACRO_CALL | K::MACRO_EXPR | K::MACRO_ITEMS | K::MACRO_PAT | K::MACRO_STMTS | K::MACRO_TYPE => "a macro call `name!(..)`",
        K::MACRO_DEF => "a `macro` definition",
        K::MACRO_RULES => "`macro_rules!`",
        K::MATCH_ARM => "a `match` arm",
        K::MATCH_ARM_LIST => "a `match`'s arm list",
        K::MATCH_EXPR => "`match`",
        K::MATCH_GUARD => "a `match` guard `if ..`",
        K::METHOD_CALL_EXPR => "a method call `x.f()`",
        K::MODULE => "a module `mod`",
        K::MUT_RESTRICTION => "a `mut` restriction",
        K::NAME | K::NAME_REF => "a name",
        K::NEVER_TYPE => "the never type `!`",
        K::NOT_NULL => "a `!null` pattern type",
        K::OFFSET_OF_EXPR => "the `offset_of` macro",
        K::OR_PAT => "an or-pattern `a | b`",
        K::PARAM => "a parameter",
        K::PARAM_LIST => "a parameter list",
        K::PARENTHESIZED_ARG_LIST => "a parenthesized argument list `Fn(A) -> B`",
        K::PAREN_EXPR => "a parenthesized expression",
        K::PAREN_PAT => "a parenthesized pattern",
        K::PAREN_TYPE => "a parenthesized type",
        K::PATH | K::PATH_EXPR | K::PATH_SEGMENT => "a path",
        K::PATH_META => "an attribute's path",
        K::PATH_PAT => "a path pattern",
        K::PATH_TYPE => "a type path",
        K::PATTERN_TYPE => "a pattern type `T is ..`",
        K::PREFIX_EXPR => "a prefix operator (`-`, `!`, `*`)",
        K::PTR_TYPE => "a raw pointer type `*const T`",
        K::RANGE_EXPR => "a range `a..b`",
        K::RANGE_PAT => "a range pattern `a..=b`",
        K::RECORD_EXPR => "a struct literal `S { .. }`",
        K::RECORD_EXPR_FIELD => "a struct literal's field",
        K::RECORD_EXPR_FIELD_LIST => "a struct literal's field list",
        K::RECORD_FIELD => "a struct's field",
        K::RECORD_FIELD_LIST => "a struct's field list",
        K::RECORD_PAT => "a struct pattern `S { .. }`",
        K::RECORD_PAT_FIELD => "a struct pattern's field",
        K::RECORD_PAT_FIELD_LIST => "a struct pattern's field list",
        K::REF_EXPR => "a borrow `&x`",
        K::REF_PAT => "a reference pattern `&p`",
        K::REF_TYPE => "a reference type `&T`",
        K::RENAME => "a rename `as name`",
        K::REST_PAT => "a `..` rest pattern",
        K::RETURN_EXPR => "`return`",
        K::RETURN_TYPE_SYNTAX => "return type notation `f(..)`",
        K::RET_TYPE => "a return type",
        K::SELF_PARAM => "a `self` parameter",
        K::SLICE_PAT => "a slice pattern `[a, b]`",
        K::SLICE_TYPE => "a slice type `[T]`",
        K::SOURCE_FILE => "a source file",
        K::STATIC => "a `static`",
        K::STMT_LIST => "a block's statement list",
        K::STRUCT => "a `struct`",
        K::TOKEN_TREE => "a macro's input",
        K::TOKEN_TREE_META => "an attribute's argument list",
        K::TRAIT => "a `trait`",
        K::TRY_BLOCK_MODIFIER => "a `try` block",
        K::TRY_EXPR => "the `?` operator",
        K::TUPLE_EXPR => "a tuple `(a, b)`",
        K::TUPLE_FIELD => "a tuple struct's field",
        K::TUPLE_FIELD_LIST => "a tuple struct's field list",
        K::TUPLE_PAT => "a tuple pattern `(a, b)`",
        K::TUPLE_STRUCT_PAT => "a tuple struct or variant pattern `S(..)`",
        K::TUPLE_TYPE => "a tuple type `(A, B)`",
        K::TYPE_ALIAS => "a `type` alias or associated type",
        K::TYPE_ANCHOR => "a qualified path `<T as Trait>::..`",
        K::TYPE_ARG => "a type argument",
        K::TYPE_BOUND => "a trait bound",
        K::TYPE_BOUND_LIST => "a list of trait bounds",
        K::TYPE_PARAM => "a type parameter",
        K::UNDERSCORE_EXPR => "`_` as an expression",
        K::UNION => "a `union`",
        K::UNSAFE_META => "an `unsafe(..)` attribute",
        K::USE => "a `use` item",
        K::USE_BOUND_GENERIC_ARGS => "a `use<..>` bound",
        K::USE_TREE | K::USE_TREE_LIST => "a `use` item",
        K::VARIANT => "an enum variant",
        K::VARIANT_LIST => "an enum's variant list",
        K::VISIBILITY | K::VISIBILITY_INNER => "a visibility `pub`",
        K::WHERE_CLAUSE | K::WHERE_PRED => "a `where` clause",
        K::WHILE_EXPR => "`while`",
        K::WILDCARD_PAT => "a wildcard pattern `_`",
        K::YEET_EXPR => "`do yeet`",
        K::YIELD_EXPR => "`yield`",
        K::UNSAFE_BINDER_CAST_EXPR => "an `unsafe<..>` binder cast",
        K::UNSAFE_BINDER_TYPE => "an `unsafe<..>` binder type",
        K::SPEC_CLAUSE => "a specification clause (`requires`, `ensures`)",
        K::UNION_TYPE => "an error union type",
        K::RECORD_TYPE => "a record type",
        K::TOMBSTONE | K::EOF | K::DOLLAR | K::SEMICOLON | K::COMMA | K::L_PAREN | K::R_PAREN | K::L_CURLY | K::R_CURLY | K::L_BRACK | K::R_BRACK
        | K::L_ANGLE | K::R_ANGLE | K::AT | K::POUND | K::TILDE | K::QUESTION | K::AMP | K::PIPE | K::PLUS | K::STAR | K::SLASH | K::CARET | K::PERCENT
        | K::UNDERSCORE | K::DOT | K::DOT2 | K::DOT3 | K::DOT2EQ | K::COLON | K::COLON2 | K::EQ | K::EQ2 | K::FAT_ARROW | K::BANG | K::NEQ | K::MINUS
        | K::THIN_ARROW | K::LTEQ | K::GTEQ | K::PLUSEQ | K::MINUSEQ | K::PIPEEQ | K::AMPEQ | K::CARETEQ | K::SLASHEQ | K::STAREQ | K::PERCENTEQ
        | K::AMP2 | K::PIPE2 | K::SHL | K::SHR | K::SHLEQ | K::SHREQ | K::SELF_TYPE_KW | K::ABSTRACT_KW | K::AS_KW | K::BECOME_KW | K::BOX_KW
        | K::BREAK_KW | K::CONST_KW | K::CONTINUE_KW | K::CRATE_KW | K::DO_KW | K::ELSE_KW | K::ENUM_KW | K::EXTERN_KW | K::FALSE_KW
        | K::FINAL_KW | K::FN_KW | K::FOR_KW | K::IF_KW | K::IMPL_KW | K::IN_KW | K::LET_KW | K::LOOP_KW | K::MACRO_KW | K::MATCH_KW | K::MOD_KW
        | K::MOVE_KW | K::MUT_KW | K::OVERRIDE_KW | K::PRIV_KW | K::PUB_KW | K::REF_KW | K::RETURN_KW | K::SELF_KW | K::STATIC_KW
        | K::STRUCT_KW | K::SUPER_KW | K::TRAIT_KW | K::TRUE_KW | K::TYPE_KW | K::TYPEOF_KW | K::UNSAFE_KW | K::UNSIZED_KW | K::USE_KW
        | K::VIRTUAL_KW | K::WHERE_KW | K::WHILE_KW | K::YIELD_KW | K::ASM_KW | K::ASYNC_KW | K::ATT_SYNTAX_KW | K::AUTO_KW | K::AWAIT_KW
        | K::BIKESHED_KW | K::BUILTIN_KW | K::CFG_ATTR_KW | K::CFG_KW | K::CLOBBER_ABI_KW | K::DEFAULT_KW | K::DEREF_KW | K::DYN_KW
        | K::FORMAT_ARGS_KW | K::GEN_KW | K::GLOBAL_ASM_KW | K::INCLUDE_BYTES_KW | K::INLATEOUT_KW | K::INOUT_KW | K::IS_KW | K::LABEL_KW
        | K::LATEOUT_KW | K::MACRO_RULES_KW | K::MAY_UNWIND_KW | K::NAKED_ASM_KW | K::NOMEM_KW | K::NORETURN_KW | K::NOSTACK_KW
        | K::NULL_KW | K::OFFSET_OF_KW | K::OPTIONS_KW | K::OUT_KW | K::PATTERN_TYPE_KW | K::PIN_KW | K::PRESERVES_FLAGS_KW | K::PURE_KW
        | K::RAW_KW | K::READONLY_KW | K::SAFE_KW | K::SYM_KW | K::TRY_KW | K::UNION_KW | K::YEET_KW | K::BYTE | K::BYTE_STRING | K::CHAR
        | K::C_STRING | K::FLOAT_NUMBER | K::INT_NUMBER | K::STRING | K::COMMENT | K::ERROR | K::FRONTMATTER | K::IDENT
        | K::INNER_DOC_COMMENT | K::LIFETIME_IDENT | K::NEWLINE | K::OUTER_DOC_COMMENT | K::SHEBANG | K::WHITESPACE
        | K::UNWRAP_BINDER_KW | K::WRAP_BINDER_KW | K::DECREASES_KW | K::ENSURES_KW | K::INVARIANT_KW | K::RECOMMENDS_KW
        | K::REQUIRES_KW | K::UNIQ_KW | K::LAZY_BODY | K::INLINE_KW | K::DEFER_KW | K::USING_KW | K::WITH_KW | K::REGION_KW | K::COMPTIME_KW
        | K::MACHINE_KW | K::STATE_KW | K::ON_KW | K::REGEX_STRING | K::REGEX_PAT | K::QUESTION_COLON | K::PIPE_GT | K::BY_KW
        | K::ERRDEFER_KW | K::F_STRING | K::SPEC_KW | K::PROOF_KW | K::GHOST_KW | K::__LAST => return None,
    })
}
