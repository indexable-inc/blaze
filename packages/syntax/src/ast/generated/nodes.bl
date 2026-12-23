//! Owned nodes for the shared syntax grammar.

use crate::{
    SyntaxKind::{
        self, ABI, ARG_LIST, ARRAY_EXPR, ARRAY_TYPE, ASM_CLOBBER_ABI, ASM_CONST, ASM_DIR_SPEC,
        ASM_EXPR, ASM_LABEL, ASM_OPERAND_EXPR, ASM_OPERAND_NAMED, ASM_OPTION, ASM_OPTIONS,
        ASM_REG_OPERAND, ASM_REG_SPEC, ASM_SYM, ASSOC_ITEM_LIST, ASSOC_TYPE_ARG, ATTR, AWAIT_EXPR,
        BECOME_EXPR, BIN_EXPR, BLOCK_EXPR, BOX_PAT, BREAK_EXPR, CALL_EXPR, CAST_EXPR, CFG_ATOM,
        CFG_ATTR_META, CFG_COMPOSITE, CFG_META, CFG_PRED_EXPR, CFG_PRED_PAT, CLOSURE_EXPR, CONST,
        CONST_ARG, CONST_BLOCK_PAT, CONST_PARAM, CONTINUE_EXPR, DEREF_PAT, DOC_COMMENT,
        DYN_TRAIT_TYPE, EFFECT_ROW, ENUM, EXPR_STMT, EXTERN_BLOCK, EXTERN_CRATE, EXTERN_ITEM_LIST,
        FIELD_EXPR, FN, FN_PTR_TYPE, FORMAT_ARGS_ARG, FORMAT_ARGS_EXPR, FOR_BINDER, FOR_EXPR,
        FOR_TYPE, GENERIC_ARG_LIST, GENERIC_PARAM_LIST, GUARD_PAT, IDENT_PAT, IF_EXPR, IMPL,
        IMPL_RESTRICTION, IMPL_TRAIT_TYPE, INCLUDE_BYTES_EXPR, INDEX_EXPR, INFER_TYPE, ITEM_LIST,
        KEY_VALUE_META, LABEL, LET_ELSE, LET_EXPR, LET_STMT, LIFETIME, LIFETIME_ARG, LIFETIME_PARAM,
        LITERAL, LITERAL_PAT, LOOP_EXPR, MACRO_CALL, MACRO_DEF, MACRO_EXPR, MACRO_ITEMS, MACRO_PAT,
        MACRO_RULES, MACRO_STMTS, MACRO_TYPE, MATCH_ARM, MATCH_ARM_LIST, MATCH_EXPR, MATCH_GUARD,
        METHOD_CALL_EXPR, MODULE, MUT_RESTRICTION, NAME, NAME_REF, NEVER_TYPE, NOT_NULL,
        OFFSET_OF_EXPR, OR_PAT, PARAM, PARAM_LIST, PARENTHESIZED_ARG_LIST, PAREN_EXPR, PAREN_PAT,
        PAREN_TYPE, PATH, PATH_EXPR, PATH_META, PATH_PAT, PATH_SEGMENT, PATH_TYPE, PATTERN_TYPE,
        PREFIX_EXPR, PTR_TYPE, RANGE_EXPR, RANGE_PAT, RECORD_EXPR, RECORD_EXPR_FIELD,
        RECORD_EXPR_FIELD_LIST, RECORD_FIELD, RECORD_FIELD_LIST, RECORD_PAT, RECORD_PAT_FIELD,
        RECORD_PAT_FIELD_LIST, RECORD_TYPE, REF_EXPR, REF_PAT, REF_TYPE, RENAME, REST_PAT,
        RETURN_EXPR, RETURN_TYPE_SYNTAX, RET_TYPE, SELF_PARAM, SLICE_PAT, SLICE_TYPE, SOURCE_FILE,
        SPEC_CLAUSE, STATIC, STMT_LIST, STRUCT, TOKEN_TREE, TOKEN_TREE_META, TRAIT,
        TRY_BLOCK_MODIFIER, TRY_EXPR, TUPLE_EXPR, TUPLE_FIELD, TUPLE_FIELD_LIST, TUPLE_PAT,
        TUPLE_STRUCT_PAT, TUPLE_TYPE, TYPE_ALIAS, TYPE_ANCHOR, TYPE_ARG, TYPE_BOUND,
        TYPE_BOUND_LIST, TYPE_PARAM, UNDERSCORE_EXPR, UNION, UNION_TYPE, UNSAFE_BINDER_CAST_EXPR,
        UNSAFE_BINDER_TYPE, UNSAFE_META, USE, USE_BOUND_GENERIC_ARGS, USE_TREE, USE_TREE_LIST,
        VARIANT, VARIANT_LIST, VISIBILITY, VISIBILITY_INNER, WHERE_CLAUSE, WHERE_PRED, WHILE_EXPR,
        WILDCARD_PAT, YEET_EXPR, YIELD_EXPR,
    },
    SyntaxNode, SyntaxToken,
    ast::{self, AstChildren, AstNode, support},
};

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Abi {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for Abi {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for Abi {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        ABI
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == ABI
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl Abi {
    #[inline]
    pub fn extern_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::EXTERN_KW)
    }

    #[inline]
    pub fn string_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::STRING)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ArgList {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for ArgList {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for ArgList {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        ARG_LIST
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == ARG_LIST
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl ArgList {
    #[inline]
    pub fn l_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_PAREN)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ArrayExpr {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for ArrayExpr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for ArrayExpr {}

impl AstNode for ArrayExpr {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        ARRAY_EXPR
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == ARRAY_EXPR
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl ArrayExpr {
    #[inline]
    pub fn expr(&self) -> Option<Expr> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn exprs(&self) -> AstChildren<Expr> {
        support::children(&self.syntax)
    }

    #[inline]
    pub fn l_brack_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_BRACK)
    }

    #[inline]
    pub fn r_brack_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_BRACK)
    }

    #[inline]
    pub fn semicolon_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::SEMICOLON)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ArrayType {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for ArrayType {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for ArrayType {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        ARRAY_TYPE
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == ARRAY_TYPE
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl ArrayType {
    #[inline]
    pub fn const_arg(&self) -> Option<ConstArg> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn ty(&self) -> Option<Type> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn l_brack_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_BRACK)
    }

    #[inline]
    pub fn r_brack_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_BRACK)
    }

    #[inline]
    pub fn semicolon_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::SEMICOLON)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct AsmClobberAbi {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for AsmClobberAbi {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for AsmClobberAbi {}

impl AstNode for AsmClobberAbi {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        ASM_CLOBBER_ABI
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == ASM_CLOBBER_ABI
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl AsmClobberAbi {
    #[inline]
    pub fn l_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_PAREN)
    }

    #[inline]
    pub fn clobber_abi_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::CLOBBER_ABI_KW)
    }

    #[inline]
    pub fn string_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::STRING)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct AsmConst {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for AsmConst {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for AsmConst {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        ASM_CONST
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == ASM_CONST
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl AsmConst {
    #[inline]
    pub fn expr(&self) -> Option<Expr> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn const_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::CONST_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct AsmDirSpec {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for AsmDirSpec {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for AsmDirSpec {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        ASM_DIR_SPEC
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == ASM_DIR_SPEC
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl AsmDirSpec {
    #[inline]
    pub fn in_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::IN_KW)
    }

    #[inline]
    pub fn inlateout_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::INLATEOUT_KW)
    }

    #[inline]
    pub fn inout_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::INOUT_KW)
    }

    #[inline]
    pub fn lateout_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::LATEOUT_KW)
    }

    #[inline]
    pub fn out_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::OUT_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct AsmExpr {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for AsmExpr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for AsmExpr {}

impl AstNode for AsmExpr {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        ASM_EXPR
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == ASM_EXPR
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl AsmExpr {
    #[inline]
    pub fn asm_pieces(&self) -> AstChildren<AsmPiece> {
        support::children(&self.syntax)
    }

    #[inline]
    pub fn template(&self) -> AstChildren<Expr> {
        support::children(&self.syntax)
    }

    #[inline]
    pub fn pound_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::POUND)
    }

    #[inline]
    pub fn l_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_PAREN)
    }

    #[inline]
    pub fn comma_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::COMMA)
    }

    #[inline]
    pub fn asm_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::ASM_KW)
    }

    #[inline]
    pub fn builtin_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::BUILTIN_KW)
    }

    #[inline]
    pub fn global_asm_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::GLOBAL_ASM_KW)
    }

    #[inline]
    pub fn naked_asm_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::NAKED_ASM_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct AsmLabel {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for AsmLabel {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for AsmLabel {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        ASM_LABEL
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == ASM_LABEL
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl AsmLabel {
    #[inline]
    pub fn block_expr(&self) -> Option<BlockExpr> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn label_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::LABEL_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct AsmOperandExpr {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for AsmOperandExpr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for AsmOperandExpr {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        ASM_OPERAND_EXPR
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == ASM_OPERAND_EXPR
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl AsmOperandExpr {
    #[inline]
    pub fn in_expr(&self) -> Option<Expr> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn out_expr(&self) -> Option<Expr> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn fat_arrow_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::FAT_ARROW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct AsmOperandNamed {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for AsmOperandNamed {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for AsmOperandNamed {}
impl ast::HasName for AsmOperandNamed {}

impl AstNode for AsmOperandNamed {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        ASM_OPERAND_NAMED
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == ASM_OPERAND_NAMED
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl AsmOperandNamed {
    #[inline]
    pub fn asm_operand(&self) -> Option<AsmOperand> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn eq_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::EQ)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct AsmOption {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for AsmOption {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for AsmOption {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        ASM_OPTION
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == ASM_OPTION
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl AsmOption {
    #[inline]
    pub fn att_syntax_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::ATT_SYNTAX_KW)
    }

    #[inline]
    pub fn may_unwind_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::MAY_UNWIND_KW)
    }

    #[inline]
    pub fn nomem_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::NOMEM_KW)
    }

    #[inline]
    pub fn noreturn_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::NORETURN_KW)
    }

    #[inline]
    pub fn nostack_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::NOSTACK_KW)
    }

    #[inline]
    pub fn preserves_flags_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::PRESERVES_FLAGS_KW)
    }

    #[inline]
    pub fn pure_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::PURE_KW)
    }

    #[inline]
    pub fn raw_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::RAW_KW)
    }

    #[inline]
    pub fn readonly_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::READONLY_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct AsmOptions {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for AsmOptions {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for AsmOptions {}

impl AstNode for AsmOptions {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        ASM_OPTIONS
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == ASM_OPTIONS
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl AsmOptions {
    #[inline]
    pub fn asm_options(&self) -> AstChildren<AsmOption> {
        support::children(&self.syntax)
    }

    #[inline]
    pub fn l_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_PAREN)
    }

    #[inline]
    pub fn comma_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::COMMA)
    }

    #[inline]
    pub fn options_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::OPTIONS_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct AsmRegOperand {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for AsmRegOperand {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for AsmRegOperand {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        ASM_REG_OPERAND
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == ASM_REG_OPERAND
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl AsmRegOperand {
    #[inline]
    pub fn asm_dir_spec(&self) -> Option<AsmDirSpec> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn asm_operand_expr(&self) -> Option<AsmOperandExpr> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn asm_reg_spec(&self) -> Option<AsmRegSpec> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn l_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_PAREN)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct AsmRegSpec {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for AsmRegSpec {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for AsmRegSpec {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        ASM_REG_SPEC
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == ASM_REG_SPEC
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl AsmRegSpec {
    #[inline]
    pub fn name_ref(&self) -> Option<NameRef> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn string_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::STRING)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct AsmSym {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for AsmSym {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for AsmSym {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        ASM_SYM
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == ASM_SYM
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl AsmSym {
    #[inline]
    pub fn path(&self) -> Option<Path> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn sym_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::SYM_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct AssocItemList {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for AssocItemList {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for AssocItemList {}

impl AstNode for AssocItemList {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        ASSOC_ITEM_LIST
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == ASSOC_ITEM_LIST
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl AssocItemList {
    #[inline]
    pub fn assoc_items(&self) -> AstChildren<AssocItem> {
        support::children(&self.syntax)
    }

    #[inline]
    pub fn l_curly_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_CURLY)
    }

    #[inline]
    pub fn r_curly_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_CURLY)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct AssocTypeArg {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for AssocTypeArg {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasGenericArgs for AssocTypeArg {}
impl ast::HasTypeBounds for AssocTypeArg {}

impl AstNode for AssocTypeArg {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        ASSOC_TYPE_ARG
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == ASSOC_TYPE_ARG
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl AssocTypeArg {
    #[inline]
    pub fn const_arg(&self) -> Option<ConstArg> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn name_ref(&self) -> Option<NameRef> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn param_list(&self) -> Option<ParamList> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn ret_type(&self) -> Option<RetType> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn return_type_syntax(&self) -> Option<ReturnTypeSyntax> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn ty(&self) -> Option<Type> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn eq_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::EQ)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Attr {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for Attr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for Attr {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        ATTR
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == ATTR
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl Attr {
    #[inline]
    pub fn meta(&self) -> Option<Meta> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn excl_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::BANG)
    }

    #[inline]
    pub fn pound_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::POUND)
    }

    #[inline]
    pub fn l_brack_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_BRACK)
    }

    #[inline]
    pub fn r_brack_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_BRACK)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct AwaitExpr {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for AwaitExpr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for AwaitExpr {}

impl AstNode for AwaitExpr {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        AWAIT_EXPR
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == AWAIT_EXPR
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl AwaitExpr {
    #[inline]
    pub fn expr(&self) -> Option<Expr> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn dot_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::DOT)
    }

    #[inline]
    pub fn await_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::AWAIT_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct BecomeExpr {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for BecomeExpr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for BecomeExpr {}

impl AstNode for BecomeExpr {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        BECOME_EXPR
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == BECOME_EXPR
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl BecomeExpr {
    #[inline]
    pub fn expr(&self) -> Option<Expr> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn become_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::BECOME_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct BinExpr {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for BinExpr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for BinExpr {}

impl AstNode for BinExpr {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        BIN_EXPR
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == BIN_EXPR
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct BlockExpr {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for BlockExpr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for BlockExpr {}

impl AstNode for BlockExpr {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        BLOCK_EXPR
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == BLOCK_EXPR
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl BlockExpr {
    #[inline]
    pub fn label(&self) -> Option<Label> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn stmt_list(&self) -> Option<StmtList> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn try_block_modifier(&self) -> Option<TryBlockModifier> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn async_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::ASYNC_KW)
    }

    #[inline]
    pub fn const_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::CONST_KW)
    }

    #[inline]
    pub fn gen_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::GEN_KW)
    }

    #[inline]
    pub fn ghost_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::GHOST_KW)
    }

    #[inline]
    pub fn move_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::MOVE_KW)
    }

    #[inline]
    pub fn proof_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::PROOF_KW)
    }

    #[inline]
    pub fn unsafe_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::UNSAFE_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct BoxPat {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for BoxPat {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for BoxPat {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        BOX_PAT
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == BOX_PAT
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl BoxPat {
    #[inline]
    pub fn pat(&self) -> Option<Pat> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn box_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::BOX_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct BreakExpr {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for BreakExpr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for BreakExpr {}

impl AstNode for BreakExpr {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        BREAK_EXPR
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == BREAK_EXPR
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl BreakExpr {
    #[inline]
    pub fn expr(&self) -> Option<Expr> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn lifetime(&self) -> Option<Lifetime> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn break_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::BREAK_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct CallExpr {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for CallExpr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasArgList for CallExpr {}
impl ast::HasAttrs for CallExpr {}

impl AstNode for CallExpr {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        CALL_EXPR
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == CALL_EXPR
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl CallExpr {
    #[inline]
    pub fn expr(&self) -> Option<Expr> {
        support::child(&self.syntax)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct CastExpr {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for CastExpr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for CastExpr {}

impl AstNode for CastExpr {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        CAST_EXPR
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == CAST_EXPR
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl CastExpr {
    #[inline]
    pub fn expr(&self) -> Option<Expr> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn ty(&self) -> Option<Type> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn as_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::AS_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct CfgAtom {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for CfgAtom {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for CfgAtom {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        CFG_ATOM
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == CFG_ATOM
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl CfgAtom {
    #[inline]
    pub fn literal(&self) -> Option<Literal> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn eq_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::EQ)
    }

    #[inline]
    pub fn false_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::FALSE_KW)
    }

    #[inline]
    pub fn ident_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::IDENT)
    }

    #[inline]
    pub fn string_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::STRING)
    }

    #[inline]
    pub fn true_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::TRUE_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct CfgAttrMeta {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for CfgAttrMeta {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for CfgAttrMeta {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        CFG_ATTR_META
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == CFG_ATTR_META
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl CfgAttrMeta {
    #[inline]
    pub fn cfg_predicate(&self) -> Option<CfgPredicate> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn metas(&self) -> AstChildren<Meta> {
        support::children(&self.syntax)
    }

    #[inline]
    pub fn l_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_PAREN)
    }

    #[inline]
    pub fn comma_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::COMMA)
    }

    #[inline]
    pub fn cfg_attr_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::CFG_ATTR_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct CfgComposite {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for CfgComposite {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for CfgComposite {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        CFG_COMPOSITE
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == CFG_COMPOSITE
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl CfgComposite {
    #[inline]
    pub fn cfg_predicates(&self) -> AstChildren<CfgPredicate> {
        support::children(&self.syntax)
    }

    #[inline]
    pub fn l_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_PAREN)
    }

    #[inline]
    pub fn keyword(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::IDENT)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct CfgMeta {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for CfgMeta {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for CfgMeta {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        CFG_META
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == CFG_META
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl CfgMeta {
    #[inline]
    pub fn cfg_predicate(&self) -> Option<CfgPredicate> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn l_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_PAREN)
    }

    #[inline]
    pub fn comma_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::COMMA)
    }

    #[inline]
    pub fn cfg_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::CFG_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct CfgPredExpr {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for CfgPredExpr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for CfgPredExpr {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        CFG_PRED_EXPR
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == CFG_PRED_EXPR
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl CfgPredExpr {
    #[inline]
    pub fn cfg_predicate(&self) -> Option<CfgPredicate> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn pound_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::POUND)
    }

    #[inline]
    pub fn l_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_PAREN)
    }

    #[inline]
    pub fn comma_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::COMMA)
    }

    #[inline]
    pub fn builtin_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::BUILTIN_KW)
    }

    #[inline]
    pub fn cfg_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::CFG_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct CfgPredPat {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for CfgPredPat {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for CfgPredPat {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        CFG_PRED_PAT
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == CFG_PRED_PAT
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl CfgPredPat {
    #[inline]
    pub fn cfg_predicate(&self) -> Option<CfgPredicate> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn pound_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::POUND)
    }

    #[inline]
    pub fn l_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_PAREN)
    }

    #[inline]
    pub fn comma_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::COMMA)
    }

    #[inline]
    pub fn builtin_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::BUILTIN_KW)
    }

    #[inline]
    pub fn cfg_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::CFG_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ClosureExpr {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for ClosureExpr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for ClosureExpr {}

impl AstNode for ClosureExpr {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        CLOSURE_EXPR
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == CLOSURE_EXPR
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl ClosureExpr {
    #[inline]
    pub fn effect_row(&self) -> Option<EffectRow> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn for_binder(&self) -> Option<ForBinder> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn param_list(&self) -> Option<ParamList> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn ret_type(&self) -> Option<RetType> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn async_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::ASYNC_KW)
    }

    #[inline]
    pub fn const_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::CONST_KW)
    }

    #[inline]
    pub fn gen_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::GEN_KW)
    }

    #[inline]
    pub fn move_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::MOVE_KW)
    }

    #[inline]
    pub fn static_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::STATIC_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Const {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for Const {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for Const {}
impl ast::HasGenericParams for Const {}
impl ast::HasName for Const {}
impl ast::HasVisibility for Const {}

impl AstNode for Const {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        CONST
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == CONST
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl Const {
    #[inline]
    pub fn ty(&self) -> Option<Type> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn colon_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::COLON)
    }

    #[inline]
    pub fn semicolon_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::SEMICOLON)
    }

    #[inline]
    pub fn eq_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::EQ)
    }

    #[inline]
    pub fn underscore_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::UNDERSCORE)
    }

    #[inline]
    pub fn const_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::CONST_KW)
    }

    #[inline]
    pub fn default_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::DEFAULT_KW)
    }

    #[inline]
    pub fn type_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::TYPE_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ConstArg {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for ConstArg {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for ConstArg {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        CONST_ARG
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == CONST_ARG
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl ConstArg {
    #[inline]
    pub fn expr(&self) -> Option<Expr> {
        support::child(&self.syntax)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ConstBlockPat {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for ConstBlockPat {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for ConstBlockPat {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        CONST_BLOCK_PAT
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == CONST_BLOCK_PAT
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl ConstBlockPat {
    #[inline]
    pub fn block_expr(&self) -> Option<BlockExpr> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn const_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::CONST_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ConstParam {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for ConstParam {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for ConstParam {}
impl ast::HasName for ConstParam {}

impl AstNode for ConstParam {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        CONST_PARAM
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == CONST_PARAM
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl ConstParam {
    #[inline]
    pub fn default_val(&self) -> Option<ConstArg> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn ty(&self) -> Option<Type> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn colon_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::COLON)
    }

    #[inline]
    pub fn eq_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::EQ)
    }

    #[inline]
    pub fn const_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::CONST_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ContinueExpr {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for ContinueExpr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for ContinueExpr {}

impl AstNode for ContinueExpr {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        CONTINUE_EXPR
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == CONTINUE_EXPR
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl ContinueExpr {
    #[inline]
    pub fn lifetime(&self) -> Option<Lifetime> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn continue_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::CONTINUE_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct DerefPat {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for DerefPat {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for DerefPat {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        DEREF_PAT
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == DEREF_PAT
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl DerefPat {
    #[inline]
    pub fn pat(&self) -> Option<Pat> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn pound_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::POUND)
    }

    #[inline]
    pub fn l_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_PAREN)
    }

    #[inline]
    pub fn builtin_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::BUILTIN_KW)
    }

    #[inline]
    pub fn deref_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::DEREF_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct DocComment {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for DocComment {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for DocComment {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        DOC_COMMENT
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == DOC_COMMENT
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl DocComment {
    #[inline]
    pub fn inner_doc_comment_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::INNER_DOC_COMMENT)
    }

    #[inline]
    pub fn outer_doc_comment_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::OUTER_DOC_COMMENT)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct DynTraitType {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for DynTraitType {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for DynTraitType {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        DYN_TRAIT_TYPE
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == DYN_TRAIT_TYPE
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl DynTraitType {
    #[inline]
    pub fn type_bound_list(&self) -> Option<TypeBoundList> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn dyn_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::DYN_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct EffectRow {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for EffectRow {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for EffectRow {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        EFFECT_ROW
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == EFFECT_ROW
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl EffectRow {
    #[inline]
    pub fn slash_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::SLASH)
    }

    #[inline]
    pub fn excl_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::BANG)
    }

    #[inline]
    pub fn l_curly_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_CURLY)
    }

    #[inline]
    pub fn r_curly_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_CURLY)
    }

    #[inline]
    pub fn pipe_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::PIPE)
    }

    #[inline]
    pub fn dotdot_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::DOT2)
    }

    /// Direct names in source order, including any row variable.
    #[inline]
    pub fn effects(&self) -> AstChildren<NameRef> {
        support::children(&self.syntax)
    }

    #[inline]
    pub fn is_slash(&self) -> bool {
        self.slash_token().is_some()
    }

    #[inline]
    pub fn is_braced(&self) -> bool {
        self.l_curly_token().is_some()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Enum {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for Enum {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for Enum {}
impl ast::HasGenericParams for Enum {}
impl ast::HasName for Enum {}
impl ast::HasVisibility for Enum {}

impl AstNode for Enum {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        ENUM
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == ENUM
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl Enum {
    #[inline]
    pub fn variant_list(&self) -> Option<VariantList> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn enum_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::ENUM_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ExprStmt {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for ExprStmt {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for ExprStmt {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        EXPR_STMT
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == EXPR_STMT
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl ExprStmt {
    #[inline]
    pub fn expr(&self) -> Option<Expr> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn semicolon_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::SEMICOLON)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ExternBlock {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for ExternBlock {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for ExternBlock {}

impl AstNode for ExternBlock {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        EXTERN_BLOCK
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == EXTERN_BLOCK
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl ExternBlock {
    #[inline]
    pub fn abi(&self) -> Option<Abi> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn extern_item_list(&self) -> Option<ExternItemList> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn unsafe_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::UNSAFE_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ExternCrate {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for ExternCrate {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for ExternCrate {}
impl ast::HasVisibility for ExternCrate {}

impl AstNode for ExternCrate {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        EXTERN_CRATE
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == EXTERN_CRATE
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl ExternCrate {
    #[inline]
    pub fn name_ref(&self) -> Option<NameRef> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn rename(&self) -> Option<Rename> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn semicolon_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::SEMICOLON)
    }

    #[inline]
    pub fn crate_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::CRATE_KW)
    }

    #[inline]
    pub fn extern_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::EXTERN_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ExternItemList {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for ExternItemList {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for ExternItemList {}

impl AstNode for ExternItemList {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        EXTERN_ITEM_LIST
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == EXTERN_ITEM_LIST
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl ExternItemList {
    #[inline]
    pub fn extern_items(&self) -> AstChildren<ExternItem> {
        support::children(&self.syntax)
    }

    #[inline]
    pub fn l_curly_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_CURLY)
    }

    #[inline]
    pub fn r_curly_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_CURLY)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct FieldExpr {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for FieldExpr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for FieldExpr {}

impl AstNode for FieldExpr {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        FIELD_EXPR
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == FIELD_EXPR
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl FieldExpr {
    #[inline]
    pub fn expr(&self) -> Option<Expr> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn name_ref(&self) -> Option<NameRef> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn dot_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::DOT)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Fn {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for Fn {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for Fn {}
impl ast::HasGenericParams for Fn {}
impl ast::HasName for Fn {}
impl ast::HasVisibility for Fn {}

impl AstNode for Fn {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        FN
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == FN
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl Fn {
    #[inline]
    pub fn effect_row(&self) -> Option<EffectRow> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn abi(&self) -> Option<Abi> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn param_list(&self) -> Option<ParamList> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn ret_type(&self) -> Option<RetType> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn spec_clauses(&self) -> AstChildren<SpecClause> {
        support::children(&self.syntax)
    }

    #[inline]
    pub fn semicolon_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::SEMICOLON)
    }

    #[inline]
    pub fn async_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::ASYNC_KW)
    }

    #[inline]
    pub fn comptime_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::COMPTIME_KW)
    }

    #[inline]
    pub fn const_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::CONST_KW)
    }

    #[inline]
    pub fn default_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::DEFAULT_KW)
    }

    #[inline]
    pub fn fn_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::FN_KW)
    }

    #[inline]
    pub fn gen_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::GEN_KW)
    }

    #[inline]
    pub fn ghost_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::GHOST_KW)
    }

    #[inline]
    pub fn proof_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::PROOF_KW)
    }

    #[inline]
    pub fn safe_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::SAFE_KW)
    }

    #[inline]
    pub fn spec_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::SPEC_KW)
    }

    #[inline]
    pub fn unsafe_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::UNSAFE_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct FnPtrType {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for FnPtrType {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for FnPtrType {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        FN_PTR_TYPE
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == FN_PTR_TYPE
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl FnPtrType {
    #[inline]
    pub fn effect_row(&self) -> Option<EffectRow> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn abi(&self) -> Option<Abi> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn param_list(&self) -> Option<ParamList> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn ret_type(&self) -> Option<RetType> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn async_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::ASYNC_KW)
    }

    #[inline]
    pub fn comptime_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::COMPTIME_KW)
    }

    #[inline]
    pub fn const_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::CONST_KW)
    }

    #[inline]
    pub fn fn_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::FN_KW)
    }

    #[inline]
    pub fn unsafe_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::UNSAFE_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ForBinder {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for ForBinder {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for ForBinder {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        FOR_BINDER
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == FOR_BINDER
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl ForBinder {
    #[inline]
    pub fn generic_param_list(&self) -> Option<GenericParamList> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn for_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::FOR_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ForExpr {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for ForExpr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for ForExpr {}

impl AstNode for ForExpr {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        FOR_EXPR
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == FOR_EXPR
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl ForExpr {
    #[inline]
    pub fn pat(&self) -> Option<Pat> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn const_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::CONST_KW)
    }

    #[inline]
    pub fn for_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::FOR_KW)
    }

    #[inline]
    pub fn in_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::IN_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ForType {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for ForType {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for ForType {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        FOR_TYPE
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == FOR_TYPE
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl ForType {
    #[inline]
    pub fn for_binder(&self) -> Option<ForBinder> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn ty(&self) -> Option<Type> {
        support::child(&self.syntax)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct FormatArgsArg {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for FormatArgsArg {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasName for FormatArgsArg {}

impl AstNode for FormatArgsArg {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        FORMAT_ARGS_ARG
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == FORMAT_ARGS_ARG
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl FormatArgsArg {
    #[inline]
    pub fn expr(&self) -> Option<Expr> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn eq_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::EQ)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct FormatArgsExpr {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for FormatArgsExpr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for FormatArgsExpr {}

impl AstNode for FormatArgsExpr {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        FORMAT_ARGS_EXPR
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == FORMAT_ARGS_EXPR
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl FormatArgsExpr {
    #[inline]
    pub fn template(&self) -> Option<Expr> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn pound_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::POUND)
    }

    #[inline]
    pub fn l_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_PAREN)
    }

    #[inline]
    pub fn comma_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::COMMA)
    }

    #[inline]
    pub fn builtin_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::BUILTIN_KW)
    }

    #[inline]
    pub fn format_args_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::FORMAT_ARGS_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct GenericArgList {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for GenericArgList {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for GenericArgList {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        GENERIC_ARG_LIST
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == GENERIC_ARG_LIST
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl GenericArgList {
    #[inline]
    pub fn generic_args(&self) -> AstChildren<GenericArg> {
        support::children(&self.syntax)
    }

    #[inline]
    pub fn coloncolon_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::COLON2)
    }

    #[inline]
    pub fn l_angle_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_ANGLE)
    }

    #[inline]
    pub fn r_angle_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_ANGLE)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct GenericParamList {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for GenericParamList {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for GenericParamList {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        GENERIC_PARAM_LIST
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == GENERIC_PARAM_LIST
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl GenericParamList {
    #[inline]
    pub fn generic_params(&self) -> AstChildren<GenericParam> {
        support::children(&self.syntax)
    }

    #[inline]
    pub fn l_angle_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_ANGLE)
    }

    #[inline]
    pub fn r_angle_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_ANGLE)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct GuardPat {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for GuardPat {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for GuardPat {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        GUARD_PAT
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == GUARD_PAT
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl GuardPat {
    #[inline]
    pub fn guard(&self) -> Option<MatchGuard> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn pat(&self) -> Option<Pat> {
        support::child(&self.syntax)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct IdentPat {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for IdentPat {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for IdentPat {}
impl ast::HasName for IdentPat {}

impl AstNode for IdentPat {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        IDENT_PAT
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == IDENT_PAT
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl IdentPat {
    #[inline]
    pub fn pat(&self) -> Option<Pat> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn at_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::AT)
    }

    #[inline]
    pub fn mut_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::MUT_KW)
    }

    #[inline]
    pub fn ref_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::REF_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct IfExpr {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for IfExpr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for IfExpr {}

impl AstNode for IfExpr {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        IF_EXPR
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == IF_EXPR
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl IfExpr {
    #[inline]
    pub fn else_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::ELSE_KW)
    }

    #[inline]
    pub fn if_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::IF_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Impl {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for Impl {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for Impl {}
impl ast::HasGenericParams for Impl {}
impl ast::HasVisibility for Impl {}

impl AstNode for Impl {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        IMPL
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == IMPL
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl Impl {
    #[inline]
    pub fn assoc_item_list(&self) -> Option<AssocItemList> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn excl_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::BANG)
    }

    #[inline]
    pub fn const_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::CONST_KW)
    }

    #[inline]
    pub fn default_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::DEFAULT_KW)
    }

    #[inline]
    pub fn for_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::FOR_KW)
    }

    #[inline]
    pub fn impl_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::IMPL_KW)
    }

    #[inline]
    pub fn unsafe_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::UNSAFE_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ImplRestriction {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for ImplRestriction {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for ImplRestriction {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        IMPL_RESTRICTION
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == IMPL_RESTRICTION
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl ImplRestriction {
    #[inline]
    pub fn visibility_inner(&self) -> Option<VisibilityInner> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn impl_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::IMPL_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ImplTraitType {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for ImplTraitType {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for ImplTraitType {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        IMPL_TRAIT_TYPE
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == IMPL_TRAIT_TYPE
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl ImplTraitType {
    #[inline]
    pub fn type_bound_list(&self) -> Option<TypeBoundList> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn impl_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::IMPL_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct IncludeBytesExpr {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for IncludeBytesExpr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for IncludeBytesExpr {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        INCLUDE_BYTES_EXPR
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == INCLUDE_BYTES_EXPR
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl IncludeBytesExpr {
    #[inline]
    pub fn pound_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::POUND)
    }

    #[inline]
    pub fn builtin_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::BUILTIN_KW)
    }

    #[inline]
    pub fn include_bytes_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::INCLUDE_BYTES_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct IndexExpr {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for IndexExpr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for IndexExpr {}

impl AstNode for IndexExpr {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        INDEX_EXPR
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == INDEX_EXPR
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl IndexExpr {
    #[inline]
    pub fn dot_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::DOT)
    }

    #[inline]
    pub fn l_brack_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_BRACK)
    }

    #[inline]
    pub fn r_brack_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_BRACK)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct InferType {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for InferType {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for InferType {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        INFER_TYPE
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == INFER_TYPE
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl InferType {
    #[inline]
    pub fn underscore_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::UNDERSCORE)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ItemList {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for ItemList {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for ItemList {}
impl ast::HasModuleItem for ItemList {}

impl AstNode for ItemList {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        ITEM_LIST
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == ITEM_LIST
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl ItemList {
    #[inline]
    pub fn l_curly_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_CURLY)
    }

    #[inline]
    pub fn r_curly_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_CURLY)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct KeyValueMeta {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for KeyValueMeta {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for KeyValueMeta {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        KEY_VALUE_META
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == KEY_VALUE_META
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl KeyValueMeta {
    #[inline]
    pub fn expr(&self) -> Option<Expr> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn path(&self) -> Option<Path> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn eq_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::EQ)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Label {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for Label {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for Label {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        LABEL
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == LABEL
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl Label {
    #[inline]
    pub fn lifetime(&self) -> Option<Lifetime> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn colon_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::COLON)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LetElse {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for LetElse {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for LetElse {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        LET_ELSE
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == LET_ELSE
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl LetElse {
    #[inline]
    pub fn block_expr(&self) -> Option<BlockExpr> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn else_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::ELSE_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LetExpr {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for LetExpr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for LetExpr {}

impl AstNode for LetExpr {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        LET_EXPR
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == LET_EXPR
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl LetExpr {
    #[inline]
    pub fn expr(&self) -> Option<Expr> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn pat(&self) -> Option<Pat> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn eq_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::EQ)
    }

    #[inline]
    pub fn let_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::LET_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LetStmt {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for LetStmt {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for LetStmt {}

impl AstNode for LetStmt {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        LET_STMT
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == LET_STMT
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl LetStmt {
    #[inline]
    pub fn initializer(&self) -> Option<Expr> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn let_else(&self) -> Option<LetElse> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn pat(&self) -> Option<Pat> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn ty(&self) -> Option<Type> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn colon_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::COLON)
    }

    #[inline]
    pub fn semicolon_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::SEMICOLON)
    }

    #[inline]
    pub fn eq_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::EQ)
    }

    #[inline]
    pub fn ghost_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::GHOST_KW)
    }

    #[inline]
    pub fn let_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::LET_KW)
    }

    #[inline]
    pub fn super_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::SUPER_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Lifetime {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for Lifetime {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for Lifetime {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        LIFETIME
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == LIFETIME
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl Lifetime {
    #[inline]
    pub fn lifetime_ident_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::LIFETIME_IDENT)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LifetimeArg {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for LifetimeArg {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for LifetimeArg {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        LIFETIME_ARG
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == LIFETIME_ARG
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl LifetimeArg {
    #[inline]
    pub fn lifetime(&self) -> Option<Lifetime> {
        support::child(&self.syntax)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LifetimeParam {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for LifetimeParam {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for LifetimeParam {}
impl ast::HasTypeBounds for LifetimeParam {}

impl AstNode for LifetimeParam {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        LIFETIME_PARAM
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == LIFETIME_PARAM
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl LifetimeParam {
    #[inline]
    pub fn lifetime(&self) -> Option<Lifetime> {
        support::child(&self.syntax)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Literal {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for Literal {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for Literal {}

impl AstNode for Literal {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        LITERAL
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == LITERAL
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LiteralPat {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for LiteralPat {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for LiteralPat {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        LITERAL_PAT
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == LITERAL_PAT
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl LiteralPat {
    #[inline]
    pub fn literal(&self) -> Option<Literal> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn minus_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::MINUS)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LoopExpr {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for LoopExpr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for LoopExpr {}
impl ast::HasLoopBody for LoopExpr {}

impl AstNode for LoopExpr {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        LOOP_EXPR
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == LOOP_EXPR
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl LoopExpr {
    #[inline]
    pub fn spec_clauses(&self) -> AstChildren<SpecClause> {
        support::children(&self.syntax)
    }

    #[inline]
    pub fn loop_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::LOOP_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct MacroCall {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for MacroCall {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for MacroCall {}

impl AstNode for MacroCall {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        MACRO_CALL
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == MACRO_CALL
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl MacroCall {
    #[inline]
    pub fn path(&self) -> Option<Path> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn token_tree(&self) -> Option<TokenTree> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn excl_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::BANG)
    }

    #[inline]
    pub fn semicolon_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::SEMICOLON)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct MacroDef {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for MacroDef {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for MacroDef {}
impl ast::HasName for MacroDef {}
impl ast::HasVisibility for MacroDef {}

impl AstNode for MacroDef {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        MACRO_DEF
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == MACRO_DEF
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl MacroDef {
    #[inline]
    pub fn macro_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::MACRO_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct MacroExpr {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for MacroExpr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for MacroExpr {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        MACRO_EXPR
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == MACRO_EXPR
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl MacroExpr {
    #[inline]
    pub fn macro_call(&self) -> Option<MacroCall> {
        support::child(&self.syntax)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct MacroItems {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for MacroItems {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasModuleItem for MacroItems {}

impl AstNode for MacroItems {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        MACRO_ITEMS
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == MACRO_ITEMS
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct MacroPat {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for MacroPat {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for MacroPat {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        MACRO_PAT
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == MACRO_PAT
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl MacroPat {
    #[inline]
    pub fn macro_call(&self) -> Option<MacroCall> {
        support::child(&self.syntax)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct MacroRules {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for MacroRules {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for MacroRules {}
impl ast::HasName for MacroRules {}
impl ast::HasVisibility for MacroRules {}

impl AstNode for MacroRules {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        MACRO_RULES
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == MACRO_RULES
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl MacroRules {
    #[inline]
    pub fn token_tree(&self) -> Option<TokenTree> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn excl_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::BANG)
    }

    #[inline]
    pub fn macro_rules_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::MACRO_RULES_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct MacroStmts {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for MacroStmts {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for MacroStmts {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        MACRO_STMTS
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == MACRO_STMTS
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl MacroStmts {
    #[inline]
    pub fn expr(&self) -> Option<Expr> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn statements(&self) -> AstChildren<Stmt> {
        support::children(&self.syntax)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct MacroType {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for MacroType {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for MacroType {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        MACRO_TYPE
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == MACRO_TYPE
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl MacroType {
    #[inline]
    pub fn macro_call(&self) -> Option<MacroCall> {
        support::child(&self.syntax)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct MatchArm {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for MatchArm {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for MatchArm {}

impl AstNode for MatchArm {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        MATCH_ARM
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == MATCH_ARM
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl MatchArm {
    #[inline]
    pub fn expr(&self) -> Option<Expr> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn guard(&self) -> Option<MatchGuard> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn pat(&self) -> Option<Pat> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn comma_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::COMMA)
    }

    #[inline]
    pub fn fat_arrow_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::FAT_ARROW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct MatchArmList {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for MatchArmList {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for MatchArmList {}

impl AstNode for MatchArmList {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        MATCH_ARM_LIST
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == MATCH_ARM_LIST
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl MatchArmList {
    #[inline]
    pub fn arms(&self) -> AstChildren<MatchArm> {
        support::children(&self.syntax)
    }

    #[inline]
    pub fn l_curly_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_CURLY)
    }

    #[inline]
    pub fn r_curly_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_CURLY)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct MatchExpr {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for MatchExpr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for MatchExpr {}

impl AstNode for MatchExpr {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        MATCH_EXPR
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == MATCH_EXPR
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl MatchExpr {
    #[inline]
    pub fn expr(&self) -> Option<Expr> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn match_arm_list(&self) -> Option<MatchArmList> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn dot_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::DOT)
    }

    #[inline]
    pub fn pipe_gt_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::PIPE_GT)
    }

    #[inline]
    pub fn match_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::MATCH_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct MatchGuard {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for MatchGuard {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for MatchGuard {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        MATCH_GUARD
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == MATCH_GUARD
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl MatchGuard {
    #[inline]
    pub fn if_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::IF_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct MethodCallExpr {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for MethodCallExpr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasArgList for MethodCallExpr {}
impl ast::HasAttrs for MethodCallExpr {}
impl ast::HasGenericArgs for MethodCallExpr {}

impl AstNode for MethodCallExpr {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        METHOD_CALL_EXPR
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == METHOD_CALL_EXPR
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl MethodCallExpr {
    #[inline]
    pub fn name_ref(&self) -> Option<NameRef> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn receiver(&self) -> Option<Expr> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn dot_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::DOT)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Module {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for Module {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for Module {}
impl ast::HasName for Module {}
impl ast::HasVisibility for Module {}

impl AstNode for Module {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        MODULE
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == MODULE
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl Module {
    #[inline]
    pub fn item_list(&self) -> Option<ItemList> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn semicolon_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::SEMICOLON)
    }

    #[inline]
    pub fn mod_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::MOD_KW)
    }

    #[inline]
    pub fn unsafe_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::UNSAFE_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct MutRestriction {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for MutRestriction {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for MutRestriction {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        MUT_RESTRICTION
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == MUT_RESTRICTION
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl MutRestriction {
    #[inline]
    pub fn visibility_inner(&self) -> Option<VisibilityInner> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn mut_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::MUT_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Name {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for Name {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for Name {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        NAME
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == NAME
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl Name {
    #[inline]
    pub fn ident_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::IDENT)
    }

    #[inline]
    pub fn self_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::SELF_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct NameRef {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for NameRef {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for NameRef {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        NAME_REF
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == NAME_REF
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl NameRef {
    #[inline]
    pub fn Self_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::SELF_TYPE_KW)
    }

    #[inline]
    pub fn crate_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::CRATE_KW)
    }

    #[inline]
    pub fn ident_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::IDENT)
    }

    #[inline]
    pub fn int_number_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::INT_NUMBER)
    }

    #[inline]
    pub fn self_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::SELF_KW)
    }

    #[inline]
    pub fn super_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::SUPER_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct NeverType {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for NeverType {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for NeverType {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        NEVER_TYPE
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == NEVER_TYPE
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl NeverType {
    #[inline]
    pub fn excl_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::BANG)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct NotNull {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for NotNull {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for NotNull {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        NOT_NULL
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == NOT_NULL
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl NotNull {
    #[inline]
    pub fn excl_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::BANG)
    }

    #[inline]
    pub fn null_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::NULL_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct OffsetOfExpr {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for OffsetOfExpr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for OffsetOfExpr {}

impl AstNode for OffsetOfExpr {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        OFFSET_OF_EXPR
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == OFFSET_OF_EXPR
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl OffsetOfExpr {
    #[inline]
    pub fn ty(&self) -> Option<Type> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn fields(&self) -> AstChildren<NameRef> {
        support::children(&self.syntax)
    }

    #[inline]
    pub fn pound_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::POUND)
    }

    #[inline]
    pub fn l_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_PAREN)
    }

    #[inline]
    pub fn comma_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::COMMA)
    }

    #[inline]
    pub fn builtin_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::BUILTIN_KW)
    }

    #[inline]
    pub fn offset_of_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::OFFSET_OF_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct OrPat {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for OrPat {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for OrPat {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        OR_PAT
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == OR_PAT
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl OrPat {
    #[inline]
    pub fn pats(&self) -> AstChildren<Pat> {
        support::children(&self.syntax)
    }

    #[inline]
    pub fn pipe_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::PIPE)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Param {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for Param {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for Param {}

impl AstNode for Param {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        PARAM
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == PARAM
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl Param {
    #[inline]
    pub fn pat(&self) -> Option<Pat> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn ty(&self) -> Option<Type> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn comptime_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::COMPTIME_KW)
    }

    #[inline]
    pub fn dotdotdot_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::DOT3)
    }

    #[inline]
    pub fn colon_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::COLON)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ParamList {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for ParamList {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for ParamList {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        PARAM_LIST
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == PARAM_LIST
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl ParamList {
    #[inline]
    pub fn self_param(&self) -> Option<SelfParam> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn params(&self) -> AstChildren<Param> {
        support::children(&self.syntax)
    }

    #[inline]
    pub fn l_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_PAREN)
    }

    #[inline]
    pub fn comma_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::COMMA)
    }

    #[inline]
    pub fn pipe_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::PIPE)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ParenExpr {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for ParenExpr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for ParenExpr {}

impl AstNode for ParenExpr {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        PAREN_EXPR
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == PAREN_EXPR
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl ParenExpr {
    #[inline]
    pub fn expr(&self) -> Option<Expr> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn l_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_PAREN)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ParenPat {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for ParenPat {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for ParenPat {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        PAREN_PAT
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == PAREN_PAT
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl ParenPat {
    #[inline]
    pub fn pat(&self) -> Option<Pat> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn l_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_PAREN)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ParenType {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for ParenType {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for ParenType {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        PAREN_TYPE
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == PAREN_TYPE
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl ParenType {
    #[inline]
    pub fn ty(&self) -> Option<Type> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn l_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_PAREN)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ParenthesizedArgList {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for ParenthesizedArgList {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for ParenthesizedArgList {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        PARENTHESIZED_ARG_LIST
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == PARENTHESIZED_ARG_LIST
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl ParenthesizedArgList {
    #[inline]
    pub fn type_args(&self) -> AstChildren<TypeArg> {
        support::children(&self.syntax)
    }

    #[inline]
    pub fn l_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_PAREN)
    }

    #[inline]
    pub fn coloncolon_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::COLON2)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Path {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for Path {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for Path {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        PATH
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == PATH
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl Path {
    #[inline]
    pub fn qualifier(&self) -> Option<Path> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn segment(&self) -> Option<PathSegment> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn coloncolon_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::COLON2)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct PathExpr {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for PathExpr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for PathExpr {}

impl AstNode for PathExpr {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        PATH_EXPR
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == PATH_EXPR
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl PathExpr {
    #[inline]
    pub fn path(&self) -> Option<Path> {
        support::child(&self.syntax)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct PathMeta {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for PathMeta {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for PathMeta {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        PATH_META
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == PATH_META
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl PathMeta {
    #[inline]
    pub fn path(&self) -> Option<Path> {
        support::child(&self.syntax)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct PathPat {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for PathPat {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for PathPat {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        PATH_PAT
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == PATH_PAT
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl PathPat {
    #[inline]
    pub fn path(&self) -> Option<Path> {
        support::child(&self.syntax)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct PathSegment {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for PathSegment {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasGenericArgs for PathSegment {}

impl AstNode for PathSegment {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        PATH_SEGMENT
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == PATH_SEGMENT
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl PathSegment {
    #[inline]
    pub fn effect_row(&self) -> Option<EffectRow> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn name_ref(&self) -> Option<NameRef> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn parenthesized_arg_list(&self) -> Option<ParenthesizedArgList> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn ret_type(&self) -> Option<RetType> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn return_type_syntax(&self) -> Option<ReturnTypeSyntax> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn type_anchor(&self) -> Option<TypeAnchor> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn coloncolon_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::COLON2)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct PathType {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for PathType {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for PathType {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        PATH_TYPE
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == PATH_TYPE
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl PathType {
    #[inline]
    pub fn path(&self) -> Option<Path> {
        support::child(&self.syntax)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct PatternType {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for PatternType {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for PatternType {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        PATTERN_TYPE
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == PATTERN_TYPE
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl PatternType {
    #[inline]
    pub fn pat(&self) -> Option<Pat> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn ty(&self) -> Option<Type> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn pound_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::POUND)
    }

    #[inline]
    pub fn l_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_PAREN)
    }

    #[inline]
    pub fn builtin_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::BUILTIN_KW)
    }

    #[inline]
    pub fn is_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::IS_KW)
    }

    #[inline]
    pub fn pattern_type_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::PATTERN_TYPE_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct PrefixExpr {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for PrefixExpr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for PrefixExpr {}

impl AstNode for PrefixExpr {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        PREFIX_EXPR
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == PREFIX_EXPR
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl PrefixExpr {
    #[inline]
    pub fn expr(&self) -> Option<Expr> {
        support::child(&self.syntax)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct PtrType {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for PtrType {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for PtrType {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        PTR_TYPE
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == PTR_TYPE
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl PtrType {
    #[inline]
    pub fn ty(&self) -> Option<Type> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn star_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::STAR)
    }

    #[inline]
    pub fn const_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::CONST_KW)
    }

    #[inline]
    pub fn mut_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::MUT_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct RangeExpr {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for RangeExpr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for RangeExpr {}

impl AstNode for RangeExpr {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        RANGE_EXPR
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == RANGE_EXPR
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct RangePat {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for RangePat {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for RangePat {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        RANGE_PAT
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == RANGE_PAT
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct RecordExpr {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for RecordExpr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for RecordExpr {}

impl AstNode for RecordExpr {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        RECORD_EXPR
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == RECORD_EXPR
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl RecordExpr {
    #[inline]
    pub fn path(&self) -> Option<Path> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn record_expr_field_list(&self) -> Option<RecordExprFieldList> {
        support::child(&self.syntax)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct RecordExprField {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for RecordExprField {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for RecordExprField {}

impl AstNode for RecordExprField {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        RECORD_EXPR_FIELD
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == RECORD_EXPR_FIELD
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl RecordExprField {
    #[inline]
    pub fn expr(&self) -> Option<Expr> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn name_ref(&self) -> Option<NameRef> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn colon_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::COLON)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct RecordExprFieldList {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for RecordExprFieldList {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for RecordExprFieldList {}

impl AstNode for RecordExprFieldList {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        RECORD_EXPR_FIELD_LIST
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == RECORD_EXPR_FIELD_LIST
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl RecordExprFieldList {
    #[inline]
    pub fn spread(&self) -> Option<Expr> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn fields(&self) -> AstChildren<RecordExprField> {
        support::children(&self.syntax)
    }

    #[inline]
    pub fn l_curly_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_CURLY)
    }

    #[inline]
    pub fn r_curly_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_CURLY)
    }

    #[inline]
    pub fn dotdot_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::DOT2)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct RecordField {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for RecordField {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for RecordField {}
impl ast::HasName for RecordField {}
impl ast::HasVisibility for RecordField {}

impl AstNode for RecordField {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        RECORD_FIELD
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == RECORD_FIELD
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl RecordField {
    #[inline]
    pub fn default_val(&self) -> Option<ConstArg> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn mut_restriction(&self) -> Option<MutRestriction> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn ty(&self) -> Option<Type> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn colon_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::COLON)
    }

    #[inline]
    pub fn eq_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::EQ)
    }

    #[inline]
    pub fn unsafe_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::UNSAFE_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct RecordFieldList {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for RecordFieldList {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for RecordFieldList {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        RECORD_FIELD_LIST
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == RECORD_FIELD_LIST
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl RecordFieldList {
    #[inline]
    pub fn fields(&self) -> AstChildren<RecordField> {
        support::children(&self.syntax)
    }

    #[inline]
    pub fn l_curly_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_CURLY)
    }

    #[inline]
    pub fn r_curly_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_CURLY)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct RecordPat {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for RecordPat {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for RecordPat {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        RECORD_PAT
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == RECORD_PAT
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl RecordPat {
    #[inline]
    pub fn path(&self) -> Option<Path> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn record_pat_field_list(&self) -> Option<RecordPatFieldList> {
        support::child(&self.syntax)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct RecordPatField {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for RecordPatField {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for RecordPatField {}

impl AstNode for RecordPatField {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        RECORD_PAT_FIELD
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == RECORD_PAT_FIELD
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl RecordPatField {
    #[inline]
    pub fn name_ref(&self) -> Option<NameRef> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn pat(&self) -> Option<Pat> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn colon_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::COLON)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct RecordPatFieldList {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for RecordPatFieldList {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for RecordPatFieldList {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        RECORD_PAT_FIELD_LIST
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == RECORD_PAT_FIELD_LIST
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl RecordPatFieldList {
    #[inline]
    pub fn rest_pat(&self) -> Option<RestPat> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn fields(&self) -> AstChildren<RecordPatField> {
        support::children(&self.syntax)
    }

    #[inline]
    pub fn l_curly_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_CURLY)
    }

    #[inline]
    pub fn r_curly_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_CURLY)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct RefExpr {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for RefExpr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for RefExpr {}

impl AstNode for RefExpr {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        REF_EXPR
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == REF_EXPR
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl RefExpr {
    #[inline]
    pub fn expr(&self) -> Option<Expr> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn amp_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::AMP)
    }

    #[inline]
    pub fn const_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::CONST_KW)
    }

    #[inline]
    pub fn mut_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::MUT_KW)
    }

    #[inline]
    pub fn raw_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::RAW_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct RefPat {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for RefPat {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for RefPat {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        REF_PAT
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == REF_PAT
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl RefPat {
    #[inline]
    pub fn pat(&self) -> Option<Pat> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn amp_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::AMP)
    }

    #[inline]
    pub fn const_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::CONST_KW)
    }

    #[inline]
    pub fn mut_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::MUT_KW)
    }

    #[inline]
    pub fn pin_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::PIN_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct RefType {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for RefType {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for RefType {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        REF_TYPE
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == REF_TYPE
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl RefType {
    #[inline]
    pub fn lifetime(&self) -> Option<Lifetime> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn ty(&self) -> Option<Type> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn amp_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::AMP)
    }

    #[inline]
    pub fn mut_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::MUT_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Rename {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for Rename {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasName for Rename {}

impl AstNode for Rename {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        RENAME
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == RENAME
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl Rename {
    #[inline]
    pub fn underscore_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::UNDERSCORE)
    }

    #[inline]
    pub fn as_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::AS_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct RestPat {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for RestPat {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for RestPat {}

impl AstNode for RestPat {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        REST_PAT
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == REST_PAT
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl RestPat {
    #[inline]
    pub fn dotdot_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::DOT2)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct RetType {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for RetType {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for RetType {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        RET_TYPE
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == RET_TYPE
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl RetType {
    #[inline]
    pub fn pat(&self) -> Option<Pat> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn ty(&self) -> Option<Type> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn thin_arrow_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::THIN_ARROW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ReturnExpr {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for ReturnExpr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for ReturnExpr {}

impl AstNode for ReturnExpr {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        RETURN_EXPR
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == RETURN_EXPR
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl ReturnExpr {
    #[inline]
    pub fn expr(&self) -> Option<Expr> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn return_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::RETURN_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ReturnTypeSyntax {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for ReturnTypeSyntax {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for ReturnTypeSyntax {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        RETURN_TYPE_SYNTAX
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == RETURN_TYPE_SYNTAX
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl ReturnTypeSyntax {
    #[inline]
    pub fn l_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_PAREN)
    }

    #[inline]
    pub fn dotdot_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::DOT2)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct SelfParam {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for SelfParam {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for SelfParam {}
impl ast::HasName for SelfParam {}

impl AstNode for SelfParam {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        SELF_PARAM
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == SELF_PARAM
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl SelfParam {
    #[inline]
    pub fn lifetime(&self) -> Option<Lifetime> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn ty(&self) -> Option<Type> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn amp_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::AMP)
    }

    #[inline]
    pub fn colon_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::COLON)
    }

    #[inline]
    pub fn mut_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::MUT_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct SlicePat {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for SlicePat {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for SlicePat {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        SLICE_PAT
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == SLICE_PAT
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl SlicePat {
    #[inline]
    pub fn pats(&self) -> AstChildren<Pat> {
        support::children(&self.syntax)
    }

    #[inline]
    pub fn l_brack_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_BRACK)
    }

    #[inline]
    pub fn r_brack_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_BRACK)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct SliceType {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for SliceType {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for SliceType {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        SLICE_TYPE
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == SLICE_TYPE
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl SliceType {
    #[inline]
    pub fn ty(&self) -> Option<Type> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn l_brack_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_BRACK)
    }

    #[inline]
    pub fn r_brack_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_BRACK)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct SpecClause {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for SpecClause {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for SpecClause {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        SPEC_CLAUSE
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == SPEC_CLAUSE
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl SpecClause {
    #[inline]
    pub fn exprs(&self) -> AstChildren<Expr> {
        support::children(&self.syntax)
    }

    #[inline]
    pub fn decreases_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::DECREASES_KW)
    }

    #[inline]
    pub fn ensures_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::ENSURES_KW)
    }

    #[inline]
    pub fn invariant_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::INVARIANT_KW)
    }

    #[inline]
    pub fn recommends_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::RECOMMENDS_KW)
    }

    #[inline]
    pub fn requires_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::REQUIRES_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct SourceFile {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for SourceFile {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for SourceFile {}
impl ast::HasModuleItem for SourceFile {}

impl AstNode for SourceFile {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        SOURCE_FILE
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == SOURCE_FILE
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl SourceFile {
    #[inline]
    pub fn frontmatter_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::FRONTMATTER)
    }

    #[inline]
    pub fn shebang_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::SHEBANG)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Static {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for Static {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for Static {}
impl ast::HasName for Static {}
impl ast::HasVisibility for Static {}

impl AstNode for Static {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        STATIC
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == STATIC
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl Static {
    #[inline]
    pub fn ty(&self) -> Option<Type> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn colon_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::COLON)
    }

    #[inline]
    pub fn semicolon_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::SEMICOLON)
    }

    #[inline]
    pub fn eq_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::EQ)
    }

    #[inline]
    pub fn mut_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::MUT_KW)
    }

    #[inline]
    pub fn safe_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::SAFE_KW)
    }

    #[inline]
    pub fn static_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::STATIC_KW)
    }

    #[inline]
    pub fn unsafe_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::UNSAFE_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct StmtList {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for StmtList {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for StmtList {}

impl AstNode for StmtList {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        STMT_LIST
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == STMT_LIST
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl StmtList {
    #[inline]
    pub fn tail_expr(&self) -> Option<Expr> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn statements(&self) -> AstChildren<Stmt> {
        support::children(&self.syntax)
    }

    #[inline]
    pub fn l_curly_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_CURLY)
    }

    #[inline]
    pub fn r_curly_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_CURLY)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Struct {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for Struct {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for Struct {}
impl ast::HasGenericParams for Struct {}
impl ast::HasName for Struct {}
impl ast::HasVisibility for Struct {}

impl AstNode for Struct {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        STRUCT
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == STRUCT
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl Struct {
    #[inline]
    pub fn field_list(&self) -> Option<FieldList> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn semicolon_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::SEMICOLON)
    }

    #[inline]
    pub fn struct_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::STRUCT_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct TokenTree {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for TokenTree {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for TokenTree {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        TOKEN_TREE
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == TOKEN_TREE
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl TokenTree {
    #[inline]
    pub fn l_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_PAREN)
    }

    #[inline]
    pub fn l_brack_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_BRACK)
    }

    #[inline]
    pub fn r_brack_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_BRACK)
    }

    #[inline]
    pub fn l_curly_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_CURLY)
    }

    #[inline]
    pub fn r_curly_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_CURLY)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct TokenTreeMeta {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for TokenTreeMeta {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for TokenTreeMeta {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        TOKEN_TREE_META
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == TOKEN_TREE_META
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl TokenTreeMeta {
    #[inline]
    pub fn path(&self) -> Option<Path> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn token_tree(&self) -> Option<TokenTree> {
        support::child(&self.syntax)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Trait {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for Trait {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for Trait {}
impl ast::HasGenericParams for Trait {}
impl ast::HasName for Trait {}
impl ast::HasTypeBounds for Trait {}
impl ast::HasVisibility for Trait {}

impl AstNode for Trait {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        TRAIT
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == TRAIT
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl Trait {
    #[inline]
    pub fn assoc_item_list(&self) -> Option<AssocItemList> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn impl_restriction(&self) -> Option<ImplRestriction> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn semicolon_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::SEMICOLON)
    }

    #[inline]
    pub fn eq_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::EQ)
    }

    #[inline]
    pub fn auto_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::AUTO_KW)
    }

    #[inline]
    pub fn trait_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::TRAIT_KW)
    }

    #[inline]
    pub fn unsafe_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::UNSAFE_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct TryBlockModifier {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for TryBlockModifier {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for TryBlockModifier {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        TRY_BLOCK_MODIFIER
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == TRY_BLOCK_MODIFIER
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl TryBlockModifier {
    #[inline]
    pub fn ty(&self) -> Option<Type> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn bikeshed_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::BIKESHED_KW)
    }

    #[inline]
    pub fn try_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::TRY_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct TryExpr {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for TryExpr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for TryExpr {}

impl AstNode for TryExpr {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        TRY_EXPR
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == TRY_EXPR
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl TryExpr {
    #[inline]
    pub fn expr(&self) -> Option<Expr> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn question_mark_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::QUESTION)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct TupleExpr {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for TupleExpr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for TupleExpr {}

impl AstNode for TupleExpr {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        TUPLE_EXPR
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == TUPLE_EXPR
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl TupleExpr {
    #[inline]
    pub fn fields(&self) -> AstChildren<Expr> {
        support::children(&self.syntax)
    }

    #[inline]
    pub fn l_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_PAREN)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct TupleField {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for TupleField {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for TupleField {}
impl ast::HasVisibility for TupleField {}

impl AstNode for TupleField {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        TUPLE_FIELD
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == TUPLE_FIELD
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl TupleField {
    #[inline]
    pub fn mut_restriction(&self) -> Option<MutRestriction> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn ty(&self) -> Option<Type> {
        support::child(&self.syntax)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct TupleFieldList {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for TupleFieldList {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for TupleFieldList {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        TUPLE_FIELD_LIST
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == TUPLE_FIELD_LIST
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl TupleFieldList {
    #[inline]
    pub fn fields(&self) -> AstChildren<TupleField> {
        support::children(&self.syntax)
    }

    #[inline]
    pub fn l_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_PAREN)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct TuplePat {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for TuplePat {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for TuplePat {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        TUPLE_PAT
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == TUPLE_PAT
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl TuplePat {
    #[inline]
    pub fn fields(&self) -> AstChildren<Pat> {
        support::children(&self.syntax)
    }

    #[inline]
    pub fn l_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_PAREN)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct TupleStructPat {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for TupleStructPat {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for TupleStructPat {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        TUPLE_STRUCT_PAT
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == TUPLE_STRUCT_PAT
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl TupleStructPat {
    #[inline]
    pub fn path(&self) -> Option<Path> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn fields(&self) -> AstChildren<Pat> {
        support::children(&self.syntax)
    }

    #[inline]
    pub fn l_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_PAREN)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct TupleType {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for TupleType {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for TupleType {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        TUPLE_TYPE
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == TUPLE_TYPE
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl TupleType {
    #[inline]
    pub fn fields(&self) -> AstChildren<Type> {
        support::children(&self.syntax)
    }

    #[inline]
    pub fn l_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_PAREN)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct TypeAlias {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for TypeAlias {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for TypeAlias {}
impl ast::HasGenericParams for TypeAlias {}
impl ast::HasName for TypeAlias {}
impl ast::HasTypeBounds for TypeAlias {}
impl ast::HasVisibility for TypeAlias {}

impl AstNode for TypeAlias {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        TYPE_ALIAS
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == TYPE_ALIAS
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl TypeAlias {
    #[inline]
    pub fn ty(&self) -> Option<Type> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn semicolon_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::SEMICOLON)
    }

    #[inline]
    pub fn eq_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::EQ)
    }

    #[inline]
    pub fn default_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::DEFAULT_KW)
    }

    #[inline]
    pub fn type_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::TYPE_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct TypeAnchor {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for TypeAnchor {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for TypeAnchor {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        TYPE_ANCHOR
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == TYPE_ANCHOR
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl TypeAnchor {
    #[inline]
    pub fn path_type(&self) -> Option<PathType> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn ty(&self) -> Option<Type> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn l_angle_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_ANGLE)
    }

    #[inline]
    pub fn r_angle_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_ANGLE)
    }

    #[inline]
    pub fn as_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::AS_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct TypeArg {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for TypeArg {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for TypeArg {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        TYPE_ARG
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == TYPE_ARG
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl TypeArg {
    #[inline]
    pub fn ty(&self) -> Option<Type> {
        support::child(&self.syntax)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct TypeBound {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for TypeBound {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for TypeBound {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        TYPE_BOUND
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == TYPE_BOUND
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl TypeBound {
    #[inline]
    pub fn effect_row(&self) -> Option<EffectRow> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn for_binder(&self) -> Option<ForBinder> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn lifetime(&self) -> Option<Lifetime> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn ty(&self) -> Option<Type> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn use_bound_generic_args(&self) -> Option<UseBoundGenericArgs> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn excl_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::BANG)
    }

    #[inline]
    pub fn l_brack_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_BRACK)
    }

    #[inline]
    pub fn r_brack_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_BRACK)
    }

    #[inline]
    pub fn question_mark_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::QUESTION)
    }

    #[inline]
    pub fn async_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::ASYNC_KW)
    }

    #[inline]
    pub fn const_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::CONST_KW)
    }

    #[inline]
    pub fn use_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::USE_KW)
    }

    #[inline]
    pub fn tilde_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::TILDE)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct TypeBoundList {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for TypeBoundList {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for TypeBoundList {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        TYPE_BOUND_LIST
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == TYPE_BOUND_LIST
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl TypeBoundList {
    #[inline]
    pub fn bounds(&self) -> AstChildren<TypeBound> {
        support::children(&self.syntax)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct TypeParam {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for TypeParam {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for TypeParam {}
impl ast::HasName for TypeParam {}
impl ast::HasTypeBounds for TypeParam {}

impl AstNode for TypeParam {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        TYPE_PARAM
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == TYPE_PARAM
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl TypeParam {
    #[inline]
    pub fn default_type(&self) -> Option<Type> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn eq_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::EQ)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct UnderscoreExpr {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for UnderscoreExpr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for UnderscoreExpr {}

impl AstNode for UnderscoreExpr {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        UNDERSCORE_EXPR
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == UNDERSCORE_EXPR
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl UnderscoreExpr {
    #[inline]
    pub fn underscore_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::UNDERSCORE)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Union {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for Union {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for Union {}
impl ast::HasGenericParams for Union {}
impl ast::HasName for Union {}
impl ast::HasVisibility for Union {}

impl AstNode for Union {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        UNION
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == UNION
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl Union {
    #[inline]
    pub fn record_field_list(&self) -> Option<RecordFieldList> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn union_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::UNION_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct UnsafeBinderCastExpr {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for UnsafeBinderCastExpr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for UnsafeBinderCastExpr {}

impl AstNode for UnsafeBinderCastExpr {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        UNSAFE_BINDER_CAST_EXPR
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == UNSAFE_BINDER_CAST_EXPR
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl UnsafeBinderCastExpr {
    #[inline]
    pub fn expr(&self) -> Option<Expr> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn ty(&self) -> Option<Type> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn pound_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::POUND)
    }

    #[inline]
    pub fn l_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_PAREN)
    }

    #[inline]
    pub fn comma_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::COMMA)
    }

    #[inline]
    pub fn builtin_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::BUILTIN_KW)
    }

    #[inline]
    pub fn unwrap_binder_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::UNWRAP_BINDER_KW)
    }

    #[inline]
    pub fn wrap_binder_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::WRAP_BINDER_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct UnionType {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for UnionType {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for UnionType {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        UNION_TYPE
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == UNION_TYPE
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct RecordType {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for RecordType {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for RecordType {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        RECORD_TYPE
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == RECORD_TYPE
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct UnsafeBinderType {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for UnsafeBinderType {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for UnsafeBinderType {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        UNSAFE_BINDER_TYPE
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == UNSAFE_BINDER_TYPE
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl UnsafeBinderType {
    #[inline]
    pub fn generic_param_list(&self) -> Option<GenericParamList> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn ty(&self) -> Option<Type> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn unsafe_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::UNSAFE_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct UnsafeMeta {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for UnsafeMeta {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for UnsafeMeta {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        UNSAFE_META
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == UNSAFE_META
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl UnsafeMeta {
    #[inline]
    pub fn meta(&self) -> Option<Meta> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn l_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_PAREN)
    }

    #[inline]
    pub fn unsafe_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::UNSAFE_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Use {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for Use {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for Use {}
impl ast::HasVisibility for Use {}

impl AstNode for Use {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        USE
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == USE
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl Use {
    #[inline]
    pub fn use_tree(&self) -> Option<UseTree> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn semicolon_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::SEMICOLON)
    }

    #[inline]
    pub fn use_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::USE_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct UseBoundGenericArgs {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for UseBoundGenericArgs {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for UseBoundGenericArgs {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        USE_BOUND_GENERIC_ARGS
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == USE_BOUND_GENERIC_ARGS
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl UseBoundGenericArgs {
    #[inline]
    pub fn use_bound_generic_args(&self) -> AstChildren<UseBoundGenericArg> {
        support::children(&self.syntax)
    }

    #[inline]
    pub fn l_angle_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_ANGLE)
    }

    #[inline]
    pub fn r_angle_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_ANGLE)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct UseTree {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for UseTree {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for UseTree {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        USE_TREE
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == USE_TREE
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl UseTree {
    #[inline]
    pub fn path(&self) -> Option<Path> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn rename(&self) -> Option<Rename> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn use_tree_list(&self) -> Option<UseTreeList> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn star_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::STAR)
    }

    #[inline]
    pub fn coloncolon_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::COLON2)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct UseTreeList {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for UseTreeList {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for UseTreeList {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        USE_TREE_LIST
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == USE_TREE_LIST
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl UseTreeList {
    #[inline]
    pub fn use_trees(&self) -> AstChildren<UseTree> {
        support::children(&self.syntax)
    }

    #[inline]
    pub fn l_curly_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_CURLY)
    }

    #[inline]
    pub fn r_curly_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_CURLY)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Variant {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for Variant {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for Variant {}
impl ast::HasName for Variant {}
impl ast::HasVisibility for Variant {}

impl AstNode for Variant {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        VARIANT
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == VARIANT
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl Variant {
    #[inline]
    pub fn const_arg(&self) -> Option<ConstArg> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn field_list(&self) -> Option<FieldList> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn eq_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::EQ)
    }

    #[inline]
    pub fn underscore_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::UNDERSCORE)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct VariantList {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for VariantList {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for VariantList {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        VARIANT_LIST
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == VARIANT_LIST
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl VariantList {
    #[inline]
    pub fn variants(&self) -> AstChildren<Variant> {
        support::children(&self.syntax)
    }

    #[inline]
    pub fn l_curly_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_CURLY)
    }

    #[inline]
    pub fn r_curly_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_CURLY)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Visibility {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for Visibility {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for Visibility {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        VISIBILITY
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == VISIBILITY
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl Visibility {
    #[inline]
    pub fn visibility_inner(&self) -> Option<VisibilityInner> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn pub_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::PUB_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct VisibilityInner {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for VisibilityInner {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for VisibilityInner {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        VISIBILITY_INNER
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == VISIBILITY_INNER
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl VisibilityInner {
    #[inline]
    pub fn path(&self) -> Option<Path> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn l_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::R_PAREN)
    }

    #[inline]
    pub fn in_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::IN_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct WhereClause {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for WhereClause {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for WhereClause {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        WHERE_CLAUSE
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == WHERE_CLAUSE
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl WhereClause {
    #[inline]
    pub fn predicates(&self) -> AstChildren<WherePred> {
        support::children(&self.syntax)
    }

    #[inline]
    pub fn where_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::WHERE_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct WherePred {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for WherePred {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasTypeBounds for WherePred {}

impl AstNode for WherePred {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        WHERE_PRED
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == WHERE_PRED
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl WherePred {
    #[inline]
    pub fn for_binder(&self) -> Option<ForBinder> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn lifetime(&self) -> Option<Lifetime> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn ty(&self) -> Option<Type> {
        support::child(&self.syntax)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct WhileExpr {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for WhileExpr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for WhileExpr {}

impl AstNode for WhileExpr {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        WHILE_EXPR
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == WHILE_EXPR
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl WhileExpr {
    #[inline]
    pub fn spec_clauses(&self) -> AstChildren<SpecClause> {
        support::children(&self.syntax)
    }

    #[inline]
    pub fn while_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::WHILE_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct WildcardPat {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for WildcardPat {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for WildcardPat {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        WILDCARD_PAT
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == WILDCARD_PAT
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl WildcardPat {
    #[inline]
    pub fn underscore_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::UNDERSCORE)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct YeetExpr {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for YeetExpr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for YeetExpr {}

impl AstNode for YeetExpr {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        YEET_EXPR
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == YEET_EXPR
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl YeetExpr {
    #[inline]
    pub fn expr(&self) -> Option<Expr> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn do_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::DO_KW)
    }

    #[inline]
    pub fn yeet_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::YEET_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct YieldExpr {
    pub(crate) syntax: SyntaxNode,
}

impl core::fmt::Display for YieldExpr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for YieldExpr {}

impl AstNode for YieldExpr {
    #[inline]
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        YIELD_EXPR
    }

    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        kind == YIELD_EXPR
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl YieldExpr {
    #[inline]
    pub fn expr(&self) -> Option<Expr> {
        support::child(&self.syntax)
    }

    #[inline]
    pub fn yield_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::YIELD_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Adt {
    Enum(Enum),
    Struct(Struct),
    Union(Union),
}

impl core::fmt::Display for Adt {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for Adt {}
impl ast::HasGenericParams for Adt {}
impl ast::HasName for Adt {}
impl ast::HasVisibility for Adt {}

impl AstNode for Adt {
    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(kind, SyntaxKind::ENUM | SyntaxKind::STRUCT | SyntaxKind::UNION)
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        let kind = syntax.kind();
        if kind == SyntaxKind::ENUM {
            return Some(Self::Enum(ast::Enum { syntax }));
        }
        if kind == SyntaxKind::STRUCT {
            return Some(Self::Struct(ast::Struct { syntax }));
        }
        if kind == SyntaxKind::UNION {
            return Some(Self::Union(ast::Union { syntax }));
        }
        None
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        match self {
            Self::Enum(it) => it.syntax(),
            Self::Struct(it) => it.syntax(),
            Self::Union(it) => it.syntax(),
        }
    }
}

impl From<Enum> for Adt {
    #[inline]
    fn from(node: Enum) -> Adt {
        Adt::Enum(node)
    }
}

impl From<Struct> for Adt {
    #[inline]
    fn from(node: Struct) -> Adt {
        Adt::Struct(node)
    }
}

impl From<Union> for Adt {
    #[inline]
    fn from(node: Union) -> Adt {
        Adt::Union(node)
    }
}

impl From<Adt> for Item {
    fn from(item: Adt) -> Self {
        match item {
            Adt::Enum(it) => Self::Enum(it),
            Adt::Struct(it) => Self::Struct(it),
            Adt::Union(it) => Self::Union(it),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum AnyAttr {
    Attr(Attr),
    DocComment(DocComment),
}

impl core::fmt::Display for AnyAttr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for AnyAttr {
    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(kind, SyntaxKind::ATTR | SyntaxKind::DOC_COMMENT)
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        let kind = syntax.kind();
        if kind == SyntaxKind::ATTR {
            return Some(Self::Attr(ast::Attr { syntax }));
        }
        if kind == SyntaxKind::DOC_COMMENT {
            return Some(Self::DocComment(ast::DocComment { syntax }));
        }
        None
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        match self {
            Self::Attr(it) => it.syntax(),
            Self::DocComment(it) => it.syntax(),
        }
    }
}

impl From<Attr> for AnyAttr {
    #[inline]
    fn from(node: Attr) -> AnyAttr {
        AnyAttr::Attr(node)
    }
}

impl From<DocComment> for AnyAttr {
    #[inline]
    fn from(node: DocComment) -> AnyAttr {
        AnyAttr::DocComment(node)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum AsmOperand {
    AsmConst(AsmConst),
    AsmLabel(AsmLabel),
    AsmRegOperand(AsmRegOperand),
    AsmSym(AsmSym),
}

impl core::fmt::Display for AsmOperand {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for AsmOperand {
    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(
            kind,
            SyntaxKind::ASM_CONST
                | SyntaxKind::ASM_LABEL
                | SyntaxKind::ASM_REG_OPERAND
                | SyntaxKind::ASM_SYM
        )
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        let kind = syntax.kind();
        if kind == SyntaxKind::ASM_CONST {
            return Some(Self::AsmConst(ast::AsmConst { syntax }));
        }
        if kind == SyntaxKind::ASM_LABEL {
            return Some(Self::AsmLabel(ast::AsmLabel { syntax }));
        }
        if kind == SyntaxKind::ASM_REG_OPERAND {
            return Some(Self::AsmRegOperand(ast::AsmRegOperand { syntax }));
        }
        if kind == SyntaxKind::ASM_SYM {
            return Some(Self::AsmSym(ast::AsmSym { syntax }));
        }
        None
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        match self {
            Self::AsmConst(it) => it.syntax(),
            Self::AsmLabel(it) => it.syntax(),
            Self::AsmRegOperand(it) => it.syntax(),
            Self::AsmSym(it) => it.syntax(),
        }
    }
}

impl From<AsmConst> for AsmOperand {
    #[inline]
    fn from(node: AsmConst) -> AsmOperand {
        AsmOperand::AsmConst(node)
    }
}

impl From<AsmLabel> for AsmOperand {
    #[inline]
    fn from(node: AsmLabel) -> AsmOperand {
        AsmOperand::AsmLabel(node)
    }
}

impl From<AsmRegOperand> for AsmOperand {
    #[inline]
    fn from(node: AsmRegOperand) -> AsmOperand {
        AsmOperand::AsmRegOperand(node)
    }
}

impl From<AsmSym> for AsmOperand {
    #[inline]
    fn from(node: AsmSym) -> AsmOperand {
        AsmOperand::AsmSym(node)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum AsmPiece {
    AsmClobberAbi(AsmClobberAbi),
    AsmOperandNamed(AsmOperandNamed),
    AsmOptions(AsmOptions),
}

impl core::fmt::Display for AsmPiece {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for AsmPiece {}

impl AstNode for AsmPiece {
    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(
            kind,
            SyntaxKind::ASM_CLOBBER_ABI
                | SyntaxKind::ASM_OPERAND_NAMED
                | SyntaxKind::ASM_OPTIONS
        )
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        let kind = syntax.kind();
        if kind == SyntaxKind::ASM_CLOBBER_ABI {
            return Some(Self::AsmClobberAbi(ast::AsmClobberAbi { syntax }));
        }
        if kind == SyntaxKind::ASM_OPERAND_NAMED {
            return Some(Self::AsmOperandNamed(ast::AsmOperandNamed { syntax }));
        }
        if kind == SyntaxKind::ASM_OPTIONS {
            return Some(Self::AsmOptions(ast::AsmOptions { syntax }));
        }
        None
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        match self {
            Self::AsmClobberAbi(it) => it.syntax(),
            Self::AsmOperandNamed(it) => it.syntax(),
            Self::AsmOptions(it) => it.syntax(),
        }
    }
}

impl From<AsmClobberAbi> for AsmPiece {
    #[inline]
    fn from(node: AsmClobberAbi) -> AsmPiece {
        AsmPiece::AsmClobberAbi(node)
    }
}

impl From<AsmOperandNamed> for AsmPiece {
    #[inline]
    fn from(node: AsmOperandNamed) -> AsmPiece {
        AsmPiece::AsmOperandNamed(node)
    }
}

impl From<AsmOptions> for AsmPiece {
    #[inline]
    fn from(node: AsmOptions) -> AsmPiece {
        AsmPiece::AsmOptions(node)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum AssocItem {
    Const(Const),
    Fn(Fn),
    MacroCall(MacroCall),
    TypeAlias(TypeAlias),
}

impl core::fmt::Display for AssocItem {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for AssocItem {}

impl AstNode for AssocItem {
    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(
            kind,
            SyntaxKind::CONST
                | SyntaxKind::FN
                | SyntaxKind::MACRO_CALL
                | SyntaxKind::TYPE_ALIAS
        )
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        let kind = syntax.kind();
        if kind == SyntaxKind::CONST {
            return Some(Self::Const(ast::Const { syntax }));
        }
        if kind == SyntaxKind::FN {
            return Some(Self::Fn(ast::Fn { syntax }));
        }
        if kind == SyntaxKind::MACRO_CALL {
            return Some(Self::MacroCall(ast::MacroCall { syntax }));
        }
        if kind == SyntaxKind::TYPE_ALIAS {
            return Some(Self::TypeAlias(ast::TypeAlias { syntax }));
        }
        None
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        match self {
            Self::Const(it) => it.syntax(),
            Self::Fn(it) => it.syntax(),
            Self::MacroCall(it) => it.syntax(),
            Self::TypeAlias(it) => it.syntax(),
        }
    }
}

impl From<Const> for AssocItem {
    #[inline]
    fn from(node: Const) -> AssocItem {
        AssocItem::Const(node)
    }
}

impl From<Fn> for AssocItem {
    #[inline]
    fn from(node: Fn) -> AssocItem {
        AssocItem::Fn(node)
    }
}

impl From<MacroCall> for AssocItem {
    #[inline]
    fn from(node: MacroCall) -> AssocItem {
        AssocItem::MacroCall(node)
    }
}

impl From<TypeAlias> for AssocItem {
    #[inline]
    fn from(node: TypeAlias) -> AssocItem {
        AssocItem::TypeAlias(node)
    }
}

impl From<AssocItem> for Item {
    fn from(item: AssocItem) -> Self {
        match item {
            AssocItem::Const(it) => Self::Const(it),
            AssocItem::Fn(it) => Self::Fn(it),
            AssocItem::MacroCall(it) => Self::MacroCall(it),
            AssocItem::TypeAlias(it) => Self::TypeAlias(it),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum CfgPredicate {
    CfgAtom(CfgAtom),
    CfgComposite(CfgComposite),
}

impl core::fmt::Display for CfgPredicate {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for CfgPredicate {
    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(kind, SyntaxKind::CFG_ATOM | SyntaxKind::CFG_COMPOSITE)
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        let kind = syntax.kind();
        if kind == SyntaxKind::CFG_ATOM {
            return Some(Self::CfgAtom(ast::CfgAtom { syntax }));
        }
        if kind == SyntaxKind::CFG_COMPOSITE {
            return Some(Self::CfgComposite(ast::CfgComposite { syntax }));
        }
        None
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        match self {
            Self::CfgAtom(it) => it.syntax(),
            Self::CfgComposite(it) => it.syntax(),
        }
    }
}

impl From<CfgAtom> for CfgPredicate {
    #[inline]
    fn from(node: CfgAtom) -> CfgPredicate {
        CfgPredicate::CfgAtom(node)
    }
}

impl From<CfgComposite> for CfgPredicate {
    #[inline]
    fn from(node: CfgComposite) -> CfgPredicate {
        CfgPredicate::CfgComposite(node)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Expr {
    ArrayExpr(ArrayExpr),
    AsmExpr(AsmExpr),
    AwaitExpr(AwaitExpr),
    BecomeExpr(BecomeExpr),
    BinExpr(BinExpr),
    BlockExpr(BlockExpr),
    BreakExpr(BreakExpr),
    CallExpr(CallExpr),
    CastExpr(CastExpr),
    CfgPredExpr(CfgPredExpr),
    ClosureExpr(ClosureExpr),
    ContinueExpr(ContinueExpr),
    FieldExpr(FieldExpr),
    ForExpr(ForExpr),
    FormatArgsExpr(FormatArgsExpr),
    IfExpr(IfExpr),
    IncludeBytesExpr(IncludeBytesExpr),
    IndexExpr(IndexExpr),
    LetExpr(LetExpr),
    Literal(Literal),
    LoopExpr(LoopExpr),
    MacroExpr(MacroExpr),
    MatchExpr(MatchExpr),
    MethodCallExpr(MethodCallExpr),
    OffsetOfExpr(OffsetOfExpr),
    ParenExpr(ParenExpr),
    PathExpr(PathExpr),
    PrefixExpr(PrefixExpr),
    RangeExpr(RangeExpr),
    RecordExpr(RecordExpr),
    RefExpr(RefExpr),
    ReturnExpr(ReturnExpr),
    TryExpr(TryExpr),
    TupleExpr(TupleExpr),
    UnderscoreExpr(UnderscoreExpr),
    UnsafeBinderCastExpr(UnsafeBinderCastExpr),
    WhileExpr(WhileExpr),
    YeetExpr(YeetExpr),
    YieldExpr(YieldExpr),
}

impl core::fmt::Display for Expr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for Expr {
    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(
            kind,
            SyntaxKind::ARRAY_EXPR
                | SyntaxKind::ASM_EXPR
                | SyntaxKind::AWAIT_EXPR
                | SyntaxKind::BECOME_EXPR
                | SyntaxKind::BIN_EXPR
                | SyntaxKind::BLOCK_EXPR
                | SyntaxKind::BREAK_EXPR
                | SyntaxKind::CALL_EXPR
                | SyntaxKind::CAST_EXPR
                | SyntaxKind::CFG_PRED_EXPR
                | SyntaxKind::CLOSURE_EXPR
                | SyntaxKind::CONTINUE_EXPR
                | SyntaxKind::FIELD_EXPR
                | SyntaxKind::FOR_EXPR
                | SyntaxKind::FORMAT_ARGS_EXPR
                | SyntaxKind::IF_EXPR
                | SyntaxKind::INCLUDE_BYTES_EXPR
                | SyntaxKind::INDEX_EXPR
                | SyntaxKind::LET_EXPR
                | SyntaxKind::LITERAL
                | SyntaxKind::LOOP_EXPR
                | SyntaxKind::MACRO_EXPR
                | SyntaxKind::MATCH_EXPR
                | SyntaxKind::METHOD_CALL_EXPR
                | SyntaxKind::OFFSET_OF_EXPR
                | SyntaxKind::PAREN_EXPR
                | SyntaxKind::PATH_EXPR
                | SyntaxKind::PREFIX_EXPR
                | SyntaxKind::RANGE_EXPR
                | SyntaxKind::RECORD_EXPR
                | SyntaxKind::REF_EXPR
                | SyntaxKind::RETURN_EXPR
                | SyntaxKind::TRY_EXPR
                | SyntaxKind::TUPLE_EXPR
                | SyntaxKind::UNDERSCORE_EXPR
                | SyntaxKind::UNSAFE_BINDER_CAST_EXPR
                | SyntaxKind::WHILE_EXPR
                | SyntaxKind::YEET_EXPR
                | SyntaxKind::YIELD_EXPR
        )
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        let kind = syntax.kind();
        if kind == SyntaxKind::ARRAY_EXPR {
            return Some(Self::ArrayExpr(ast::ArrayExpr { syntax }));
        }
        if kind == SyntaxKind::ASM_EXPR {
            return Some(Self::AsmExpr(ast::AsmExpr { syntax }));
        }
        if kind == SyntaxKind::AWAIT_EXPR {
            return Some(Self::AwaitExpr(ast::AwaitExpr { syntax }));
        }
        if kind == SyntaxKind::BECOME_EXPR {
            return Some(Self::BecomeExpr(ast::BecomeExpr { syntax }));
        }
        if kind == SyntaxKind::BIN_EXPR {
            return Some(Self::BinExpr(ast::BinExpr { syntax }));
        }
        if kind == SyntaxKind::BLOCK_EXPR {
            return Some(Self::BlockExpr(ast::BlockExpr { syntax }));
        }
        if kind == SyntaxKind::BREAK_EXPR {
            return Some(Self::BreakExpr(ast::BreakExpr { syntax }));
        }
        if kind == SyntaxKind::CALL_EXPR {
            return Some(Self::CallExpr(ast::CallExpr { syntax }));
        }
        if kind == SyntaxKind::CAST_EXPR {
            return Some(Self::CastExpr(ast::CastExpr { syntax }));
        }
        if kind == SyntaxKind::CFG_PRED_EXPR {
            return Some(Self::CfgPredExpr(ast::CfgPredExpr { syntax }));
        }
        if kind == SyntaxKind::CLOSURE_EXPR {
            return Some(Self::ClosureExpr(ast::ClosureExpr { syntax }));
        }
        if kind == SyntaxKind::CONTINUE_EXPR {
            return Some(Self::ContinueExpr(ast::ContinueExpr { syntax }));
        }
        if kind == SyntaxKind::FIELD_EXPR {
            return Some(Self::FieldExpr(ast::FieldExpr { syntax }));
        }
        if kind == SyntaxKind::FOR_EXPR {
            return Some(Self::ForExpr(ast::ForExpr { syntax }));
        }
        if kind == SyntaxKind::FORMAT_ARGS_EXPR {
            return Some(Self::FormatArgsExpr(ast::FormatArgsExpr { syntax }));
        }
        if kind == SyntaxKind::IF_EXPR {
            return Some(Self::IfExpr(ast::IfExpr { syntax }));
        }
        if kind == SyntaxKind::INCLUDE_BYTES_EXPR {
            return Some(Self::IncludeBytesExpr(ast::IncludeBytesExpr { syntax }));
        }
        if kind == SyntaxKind::INDEX_EXPR {
            return Some(Self::IndexExpr(ast::IndexExpr { syntax }));
        }
        if kind == SyntaxKind::LET_EXPR {
            return Some(Self::LetExpr(ast::LetExpr { syntax }));
        }
        if kind == SyntaxKind::LITERAL {
            return Some(Self::Literal(ast::Literal { syntax }));
        }
        if kind == SyntaxKind::LOOP_EXPR {
            return Some(Self::LoopExpr(ast::LoopExpr { syntax }));
        }
        if kind == SyntaxKind::MACRO_EXPR {
            return Some(Self::MacroExpr(ast::MacroExpr { syntax }));
        }
        if kind == SyntaxKind::MATCH_EXPR {
            return Some(Self::MatchExpr(ast::MatchExpr { syntax }));
        }
        if kind == SyntaxKind::METHOD_CALL_EXPR {
            return Some(Self::MethodCallExpr(ast::MethodCallExpr { syntax }));
        }
        if kind == SyntaxKind::OFFSET_OF_EXPR {
            return Some(Self::OffsetOfExpr(ast::OffsetOfExpr { syntax }));
        }
        if kind == SyntaxKind::PAREN_EXPR {
            return Some(Self::ParenExpr(ast::ParenExpr { syntax }));
        }
        if kind == SyntaxKind::PATH_EXPR {
            return Some(Self::PathExpr(ast::PathExpr { syntax }));
        }
        if kind == SyntaxKind::PREFIX_EXPR {
            return Some(Self::PrefixExpr(ast::PrefixExpr { syntax }));
        }
        if kind == SyntaxKind::RANGE_EXPR {
            return Some(Self::RangeExpr(ast::RangeExpr { syntax }));
        }
        if kind == SyntaxKind::RECORD_EXPR {
            return Some(Self::RecordExpr(ast::RecordExpr { syntax }));
        }
        if kind == SyntaxKind::REF_EXPR {
            return Some(Self::RefExpr(ast::RefExpr { syntax }));
        }
        if kind == SyntaxKind::RETURN_EXPR {
            return Some(Self::ReturnExpr(ast::ReturnExpr { syntax }));
        }
        if kind == SyntaxKind::TRY_EXPR {
            return Some(Self::TryExpr(ast::TryExpr { syntax }));
        }
        if kind == SyntaxKind::TUPLE_EXPR {
            return Some(Self::TupleExpr(ast::TupleExpr { syntax }));
        }
        if kind == SyntaxKind::UNDERSCORE_EXPR {
            return Some(Self::UnderscoreExpr(ast::UnderscoreExpr { syntax }));
        }
        if kind == SyntaxKind::UNSAFE_BINDER_CAST_EXPR {
            return Some(Self::UnsafeBinderCastExpr(ast::UnsafeBinderCastExpr { syntax }));
        }
        if kind == SyntaxKind::WHILE_EXPR {
            return Some(Self::WhileExpr(ast::WhileExpr { syntax }));
        }
        if kind == SyntaxKind::YEET_EXPR {
            return Some(Self::YeetExpr(ast::YeetExpr { syntax }));
        }
        if kind == SyntaxKind::YIELD_EXPR {
            return Some(Self::YieldExpr(ast::YieldExpr { syntax }));
        }
        None
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        match self {
            Self::ArrayExpr(it) => it.syntax(),
            Self::AsmExpr(it) => it.syntax(),
            Self::AwaitExpr(it) => it.syntax(),
            Self::BecomeExpr(it) => it.syntax(),
            Self::BinExpr(it) => it.syntax(),
            Self::BlockExpr(it) => it.syntax(),
            Self::BreakExpr(it) => it.syntax(),
            Self::CallExpr(it) => it.syntax(),
            Self::CastExpr(it) => it.syntax(),
            Self::CfgPredExpr(it) => it.syntax(),
            Self::ClosureExpr(it) => it.syntax(),
            Self::ContinueExpr(it) => it.syntax(),
            Self::FieldExpr(it) => it.syntax(),
            Self::ForExpr(it) => it.syntax(),
            Self::FormatArgsExpr(it) => it.syntax(),
            Self::IfExpr(it) => it.syntax(),
            Self::IncludeBytesExpr(it) => it.syntax(),
            Self::IndexExpr(it) => it.syntax(),
            Self::LetExpr(it) => it.syntax(),
            Self::Literal(it) => it.syntax(),
            Self::LoopExpr(it) => it.syntax(),
            Self::MacroExpr(it) => it.syntax(),
            Self::MatchExpr(it) => it.syntax(),
            Self::MethodCallExpr(it) => it.syntax(),
            Self::OffsetOfExpr(it) => it.syntax(),
            Self::ParenExpr(it) => it.syntax(),
            Self::PathExpr(it) => it.syntax(),
            Self::PrefixExpr(it) => it.syntax(),
            Self::RangeExpr(it) => it.syntax(),
            Self::RecordExpr(it) => it.syntax(),
            Self::RefExpr(it) => it.syntax(),
            Self::ReturnExpr(it) => it.syntax(),
            Self::TryExpr(it) => it.syntax(),
            Self::TupleExpr(it) => it.syntax(),
            Self::UnderscoreExpr(it) => it.syntax(),
            Self::UnsafeBinderCastExpr(it) => it.syntax(),
            Self::WhileExpr(it) => it.syntax(),
            Self::YeetExpr(it) => it.syntax(),
            Self::YieldExpr(it) => it.syntax(),
        }
    }
}

impl From<ArrayExpr> for Expr {
    #[inline]
    fn from(node: ArrayExpr) -> Expr {
        Expr::ArrayExpr(node)
    }
}

impl From<AsmExpr> for Expr {
    #[inline]
    fn from(node: AsmExpr) -> Expr {
        Expr::AsmExpr(node)
    }
}

impl From<AwaitExpr> for Expr {
    #[inline]
    fn from(node: AwaitExpr) -> Expr {
        Expr::AwaitExpr(node)
    }
}

impl From<BecomeExpr> for Expr {
    #[inline]
    fn from(node: BecomeExpr) -> Expr {
        Expr::BecomeExpr(node)
    }
}

impl From<BinExpr> for Expr {
    #[inline]
    fn from(node: BinExpr) -> Expr {
        Expr::BinExpr(node)
    }
}

impl From<BlockExpr> for Expr {
    #[inline]
    fn from(node: BlockExpr) -> Expr {
        Expr::BlockExpr(node)
    }
}

impl From<BreakExpr> for Expr {
    #[inline]
    fn from(node: BreakExpr) -> Expr {
        Expr::BreakExpr(node)
    }
}

impl From<CallExpr> for Expr {
    #[inline]
    fn from(node: CallExpr) -> Expr {
        Expr::CallExpr(node)
    }
}

impl From<CastExpr> for Expr {
    #[inline]
    fn from(node: CastExpr) -> Expr {
        Expr::CastExpr(node)
    }
}

impl From<CfgPredExpr> for Expr {
    #[inline]
    fn from(node: CfgPredExpr) -> Expr {
        Expr::CfgPredExpr(node)
    }
}

impl From<ClosureExpr> for Expr {
    #[inline]
    fn from(node: ClosureExpr) -> Expr {
        Expr::ClosureExpr(node)
    }
}

impl From<ContinueExpr> for Expr {
    #[inline]
    fn from(node: ContinueExpr) -> Expr {
        Expr::ContinueExpr(node)
    }
}

impl From<FieldExpr> for Expr {
    #[inline]
    fn from(node: FieldExpr) -> Expr {
        Expr::FieldExpr(node)
    }
}

impl From<ForExpr> for Expr {
    #[inline]
    fn from(node: ForExpr) -> Expr {
        Expr::ForExpr(node)
    }
}

impl From<FormatArgsExpr> for Expr {
    #[inline]
    fn from(node: FormatArgsExpr) -> Expr {
        Expr::FormatArgsExpr(node)
    }
}

impl From<IfExpr> for Expr {
    #[inline]
    fn from(node: IfExpr) -> Expr {
        Expr::IfExpr(node)
    }
}

impl From<IncludeBytesExpr> for Expr {
    #[inline]
    fn from(node: IncludeBytesExpr) -> Expr {
        Expr::IncludeBytesExpr(node)
    }
}

impl From<IndexExpr> for Expr {
    #[inline]
    fn from(node: IndexExpr) -> Expr {
        Expr::IndexExpr(node)
    }
}

impl From<LetExpr> for Expr {
    #[inline]
    fn from(node: LetExpr) -> Expr {
        Expr::LetExpr(node)
    }
}

impl From<Literal> for Expr {
    #[inline]
    fn from(node: Literal) -> Expr {
        Expr::Literal(node)
    }
}

impl From<LoopExpr> for Expr {
    #[inline]
    fn from(node: LoopExpr) -> Expr {
        Expr::LoopExpr(node)
    }
}

impl From<MacroExpr> for Expr {
    #[inline]
    fn from(node: MacroExpr) -> Expr {
        Expr::MacroExpr(node)
    }
}

impl From<MatchExpr> for Expr {
    #[inline]
    fn from(node: MatchExpr) -> Expr {
        Expr::MatchExpr(node)
    }
}

impl From<MethodCallExpr> for Expr {
    #[inline]
    fn from(node: MethodCallExpr) -> Expr {
        Expr::MethodCallExpr(node)
    }
}

impl From<OffsetOfExpr> for Expr {
    #[inline]
    fn from(node: OffsetOfExpr) -> Expr {
        Expr::OffsetOfExpr(node)
    }
}

impl From<ParenExpr> for Expr {
    #[inline]
    fn from(node: ParenExpr) -> Expr {
        Expr::ParenExpr(node)
    }
}

impl From<PathExpr> for Expr {
    #[inline]
    fn from(node: PathExpr) -> Expr {
        Expr::PathExpr(node)
    }
}

impl From<PrefixExpr> for Expr {
    #[inline]
    fn from(node: PrefixExpr) -> Expr {
        Expr::PrefixExpr(node)
    }
}

impl From<RangeExpr> for Expr {
    #[inline]
    fn from(node: RangeExpr) -> Expr {
        Expr::RangeExpr(node)
    }
}

impl From<RecordExpr> for Expr {
    #[inline]
    fn from(node: RecordExpr) -> Expr {
        Expr::RecordExpr(node)
    }
}

impl From<RefExpr> for Expr {
    #[inline]
    fn from(node: RefExpr) -> Expr {
        Expr::RefExpr(node)
    }
}

impl From<ReturnExpr> for Expr {
    #[inline]
    fn from(node: ReturnExpr) -> Expr {
        Expr::ReturnExpr(node)
    }
}

impl From<TryExpr> for Expr {
    #[inline]
    fn from(node: TryExpr) -> Expr {
        Expr::TryExpr(node)
    }
}

impl From<TupleExpr> for Expr {
    #[inline]
    fn from(node: TupleExpr) -> Expr {
        Expr::TupleExpr(node)
    }
}

impl From<UnderscoreExpr> for Expr {
    #[inline]
    fn from(node: UnderscoreExpr) -> Expr {
        Expr::UnderscoreExpr(node)
    }
}

impl From<UnsafeBinderCastExpr> for Expr {
    #[inline]
    fn from(node: UnsafeBinderCastExpr) -> Expr {
        Expr::UnsafeBinderCastExpr(node)
    }
}

impl From<WhileExpr> for Expr {
    #[inline]
    fn from(node: WhileExpr) -> Expr {
        Expr::WhileExpr(node)
    }
}

impl From<YeetExpr> for Expr {
    #[inline]
    fn from(node: YeetExpr) -> Expr {
        Expr::YeetExpr(node)
    }
}

impl From<YieldExpr> for Expr {
    #[inline]
    fn from(node: YieldExpr) -> Expr {
        Expr::YieldExpr(node)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum ExternItem {
    Fn(Fn),
    MacroCall(MacroCall),
    Static(Static),
    TypeAlias(TypeAlias),
}

impl core::fmt::Display for ExternItem {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for ExternItem {}

impl AstNode for ExternItem {
    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(
            kind,
            SyntaxKind::FN
                | SyntaxKind::MACRO_CALL
                | SyntaxKind::STATIC
                | SyntaxKind::TYPE_ALIAS
        )
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        let kind = syntax.kind();
        if kind == SyntaxKind::FN {
            return Some(Self::Fn(ast::Fn { syntax }));
        }
        if kind == SyntaxKind::MACRO_CALL {
            return Some(Self::MacroCall(ast::MacroCall { syntax }));
        }
        if kind == SyntaxKind::STATIC {
            return Some(Self::Static(ast::Static { syntax }));
        }
        if kind == SyntaxKind::TYPE_ALIAS {
            return Some(Self::TypeAlias(ast::TypeAlias { syntax }));
        }
        None
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        match self {
            Self::Fn(it) => it.syntax(),
            Self::MacroCall(it) => it.syntax(),
            Self::Static(it) => it.syntax(),
            Self::TypeAlias(it) => it.syntax(),
        }
    }
}

impl From<Fn> for ExternItem {
    #[inline]
    fn from(node: Fn) -> ExternItem {
        ExternItem::Fn(node)
    }
}

impl From<MacroCall> for ExternItem {
    #[inline]
    fn from(node: MacroCall) -> ExternItem {
        ExternItem::MacroCall(node)
    }
}

impl From<Static> for ExternItem {
    #[inline]
    fn from(node: Static) -> ExternItem {
        ExternItem::Static(node)
    }
}

impl From<TypeAlias> for ExternItem {
    #[inline]
    fn from(node: TypeAlias) -> ExternItem {
        ExternItem::TypeAlias(node)
    }
}

impl From<ExternItem> for Item {
    fn from(item: ExternItem) -> Self {
        match item {
            ExternItem::Fn(it) => Self::Fn(it),
            ExternItem::MacroCall(it) => Self::MacroCall(it),
            ExternItem::Static(it) => Self::Static(it),
            ExternItem::TypeAlias(it) => Self::TypeAlias(it),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum FieldList {
    RecordFieldList(RecordFieldList),
    TupleFieldList(TupleFieldList),
}

impl core::fmt::Display for FieldList {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for FieldList {
    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(kind, SyntaxKind::RECORD_FIELD_LIST | SyntaxKind::TUPLE_FIELD_LIST)
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        let kind = syntax.kind();
        if kind == SyntaxKind::RECORD_FIELD_LIST {
            return Some(Self::RecordFieldList(ast::RecordFieldList { syntax }));
        }
        if kind == SyntaxKind::TUPLE_FIELD_LIST {
            return Some(Self::TupleFieldList(ast::TupleFieldList { syntax }));
        }
        None
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        match self {
            Self::RecordFieldList(it) => it.syntax(),
            Self::TupleFieldList(it) => it.syntax(),
        }
    }
}

impl From<RecordFieldList> for FieldList {
    #[inline]
    fn from(node: RecordFieldList) -> FieldList {
        FieldList::RecordFieldList(node)
    }
}

impl From<TupleFieldList> for FieldList {
    #[inline]
    fn from(node: TupleFieldList) -> FieldList {
        FieldList::TupleFieldList(node)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum GenericArg {
    AssocTypeArg(AssocTypeArg),
    ConstArg(ConstArg),
    LifetimeArg(LifetimeArg),
    TypeArg(TypeArg),
}

impl core::fmt::Display for GenericArg {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for GenericArg {
    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(
            kind,
            SyntaxKind::ASSOC_TYPE_ARG
                | SyntaxKind::CONST_ARG
                | SyntaxKind::LIFETIME_ARG
                | SyntaxKind::TYPE_ARG
        )
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        let kind = syntax.kind();
        if kind == SyntaxKind::ASSOC_TYPE_ARG {
            return Some(Self::AssocTypeArg(ast::AssocTypeArg { syntax }));
        }
        if kind == SyntaxKind::CONST_ARG {
            return Some(Self::ConstArg(ast::ConstArg { syntax }));
        }
        if kind == SyntaxKind::LIFETIME_ARG {
            return Some(Self::LifetimeArg(ast::LifetimeArg { syntax }));
        }
        if kind == SyntaxKind::TYPE_ARG {
            return Some(Self::TypeArg(ast::TypeArg { syntax }));
        }
        None
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        match self {
            Self::AssocTypeArg(it) => it.syntax(),
            Self::ConstArg(it) => it.syntax(),
            Self::LifetimeArg(it) => it.syntax(),
            Self::TypeArg(it) => it.syntax(),
        }
    }
}

impl From<AssocTypeArg> for GenericArg {
    #[inline]
    fn from(node: AssocTypeArg) -> GenericArg {
        GenericArg::AssocTypeArg(node)
    }
}

impl From<ConstArg> for GenericArg {
    #[inline]
    fn from(node: ConstArg) -> GenericArg {
        GenericArg::ConstArg(node)
    }
}

impl From<LifetimeArg> for GenericArg {
    #[inline]
    fn from(node: LifetimeArg) -> GenericArg {
        GenericArg::LifetimeArg(node)
    }
}

impl From<TypeArg> for GenericArg {
    #[inline]
    fn from(node: TypeArg) -> GenericArg {
        GenericArg::TypeArg(node)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum GenericParam {
    ConstParam(ConstParam),
    LifetimeParam(LifetimeParam),
    TypeParam(TypeParam),
}

impl core::fmt::Display for GenericParam {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for GenericParam {}

impl AstNode for GenericParam {
    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(
            kind,
            SyntaxKind::CONST_PARAM
                | SyntaxKind::LIFETIME_PARAM
                | SyntaxKind::TYPE_PARAM
        )
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        let kind = syntax.kind();
        if kind == SyntaxKind::CONST_PARAM {
            return Some(Self::ConstParam(ast::ConstParam { syntax }));
        }
        if kind == SyntaxKind::LIFETIME_PARAM {
            return Some(Self::LifetimeParam(ast::LifetimeParam { syntax }));
        }
        if kind == SyntaxKind::TYPE_PARAM {
            return Some(Self::TypeParam(ast::TypeParam { syntax }));
        }
        None
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        match self {
            Self::ConstParam(it) => it.syntax(),
            Self::LifetimeParam(it) => it.syntax(),
            Self::TypeParam(it) => it.syntax(),
        }
    }
}

impl From<ConstParam> for GenericParam {
    #[inline]
    fn from(node: ConstParam) -> GenericParam {
        GenericParam::ConstParam(node)
    }
}

impl From<LifetimeParam> for GenericParam {
    #[inline]
    fn from(node: LifetimeParam) -> GenericParam {
        GenericParam::LifetimeParam(node)
    }
}

impl From<TypeParam> for GenericParam {
    #[inline]
    fn from(node: TypeParam) -> GenericParam {
        GenericParam::TypeParam(node)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Item {
    AsmExpr(AsmExpr),
    Const(Const),
    Enum(Enum),
    ExternBlock(ExternBlock),
    ExternCrate(ExternCrate),
    Fn(Fn),
    Impl(Impl),
    MacroCall(MacroCall),
    MacroDef(MacroDef),
    MacroRules(MacroRules),
    Module(Module),
    Static(Static),
    Struct(Struct),
    Trait(Trait),
    TypeAlias(TypeAlias),
    Union(Union),
    Use(Use),
}

impl core::fmt::Display for Item {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for Item {}

impl AstNode for Item {
    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(
            kind,
            SyntaxKind::ASM_EXPR
                | SyntaxKind::CONST
                | SyntaxKind::ENUM
                | SyntaxKind::EXTERN_BLOCK
                | SyntaxKind::EXTERN_CRATE
                | SyntaxKind::FN
                | SyntaxKind::IMPL
                | SyntaxKind::MACRO_CALL
                | SyntaxKind::MACRO_DEF
                | SyntaxKind::MACRO_RULES
                | SyntaxKind::MODULE
                | SyntaxKind::STATIC
                | SyntaxKind::STRUCT
                | SyntaxKind::TRAIT
                | SyntaxKind::TYPE_ALIAS
                | SyntaxKind::UNION
                | SyntaxKind::USE
        )
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        let kind = syntax.kind();
        if kind == SyntaxKind::ASM_EXPR {
            return Some(Self::AsmExpr(ast::AsmExpr { syntax }));
        }
        if kind == SyntaxKind::CONST {
            return Some(Self::Const(ast::Const { syntax }));
        }
        if kind == SyntaxKind::ENUM {
            return Some(Self::Enum(ast::Enum { syntax }));
        }
        if kind == SyntaxKind::EXTERN_BLOCK {
            return Some(Self::ExternBlock(ast::ExternBlock { syntax }));
        }
        if kind == SyntaxKind::EXTERN_CRATE {
            return Some(Self::ExternCrate(ast::ExternCrate { syntax }));
        }
        if kind == SyntaxKind::FN {
            return Some(Self::Fn(ast::Fn { syntax }));
        }
        if kind == SyntaxKind::IMPL {
            return Some(Self::Impl(ast::Impl { syntax }));
        }
        if kind == SyntaxKind::MACRO_CALL {
            return Some(Self::MacroCall(ast::MacroCall { syntax }));
        }
        if kind == SyntaxKind::MACRO_DEF {
            return Some(Self::MacroDef(ast::MacroDef { syntax }));
        }
        if kind == SyntaxKind::MACRO_RULES {
            return Some(Self::MacroRules(ast::MacroRules { syntax }));
        }
        if kind == SyntaxKind::MODULE {
            return Some(Self::Module(ast::Module { syntax }));
        }
        if kind == SyntaxKind::STATIC {
            return Some(Self::Static(ast::Static { syntax }));
        }
        if kind == SyntaxKind::STRUCT {
            return Some(Self::Struct(ast::Struct { syntax }));
        }
        if kind == SyntaxKind::TRAIT {
            return Some(Self::Trait(ast::Trait { syntax }));
        }
        if kind == SyntaxKind::TYPE_ALIAS {
            return Some(Self::TypeAlias(ast::TypeAlias { syntax }));
        }
        if kind == SyntaxKind::UNION {
            return Some(Self::Union(ast::Union { syntax }));
        }
        if kind == SyntaxKind::USE {
            return Some(Self::Use(ast::Use { syntax }));
        }
        None
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        match self {
            Self::AsmExpr(it) => it.syntax(),
            Self::Const(it) => it.syntax(),
            Self::Enum(it) => it.syntax(),
            Self::ExternBlock(it) => it.syntax(),
            Self::ExternCrate(it) => it.syntax(),
            Self::Fn(it) => it.syntax(),
            Self::Impl(it) => it.syntax(),
            Self::MacroCall(it) => it.syntax(),
            Self::MacroDef(it) => it.syntax(),
            Self::MacroRules(it) => it.syntax(),
            Self::Module(it) => it.syntax(),
            Self::Static(it) => it.syntax(),
            Self::Struct(it) => it.syntax(),
            Self::Trait(it) => it.syntax(),
            Self::TypeAlias(it) => it.syntax(),
            Self::Union(it) => it.syntax(),
            Self::Use(it) => it.syntax(),
        }
    }
}

impl From<AsmExpr> for Item {
    #[inline]
    fn from(node: AsmExpr) -> Item {
        Item::AsmExpr(node)
    }
}

impl From<Const> for Item {
    #[inline]
    fn from(node: Const) -> Item {
        Item::Const(node)
    }
}

impl From<Enum> for Item {
    #[inline]
    fn from(node: Enum) -> Item {
        Item::Enum(node)
    }
}

impl From<ExternBlock> for Item {
    #[inline]
    fn from(node: ExternBlock) -> Item {
        Item::ExternBlock(node)
    }
}

impl From<ExternCrate> for Item {
    #[inline]
    fn from(node: ExternCrate) -> Item {
        Item::ExternCrate(node)
    }
}

impl From<Fn> for Item {
    #[inline]
    fn from(node: Fn) -> Item {
        Item::Fn(node)
    }
}

impl From<Impl> for Item {
    #[inline]
    fn from(node: Impl) -> Item {
        Item::Impl(node)
    }
}

impl From<MacroCall> for Item {
    #[inline]
    fn from(node: MacroCall) -> Item {
        Item::MacroCall(node)
    }
}

impl From<MacroDef> for Item {
    #[inline]
    fn from(node: MacroDef) -> Item {
        Item::MacroDef(node)
    }
}

impl From<MacroRules> for Item {
    #[inline]
    fn from(node: MacroRules) -> Item {
        Item::MacroRules(node)
    }
}

impl From<Module> for Item {
    #[inline]
    fn from(node: Module) -> Item {
        Item::Module(node)
    }
}

impl From<Static> for Item {
    #[inline]
    fn from(node: Static) -> Item {
        Item::Static(node)
    }
}

impl From<Struct> for Item {
    #[inline]
    fn from(node: Struct) -> Item {
        Item::Struct(node)
    }
}

impl From<Trait> for Item {
    #[inline]
    fn from(node: Trait) -> Item {
        Item::Trait(node)
    }
}

impl From<TypeAlias> for Item {
    #[inline]
    fn from(node: TypeAlias) -> Item {
        Item::TypeAlias(node)
    }
}

impl From<Union> for Item {
    #[inline]
    fn from(node: Union) -> Item {
        Item::Union(node)
    }
}

impl From<Use> for Item {
    #[inline]
    fn from(node: Use) -> Item {
        Item::Use(node)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Meta {
    CfgAttrMeta(CfgAttrMeta),
    CfgMeta(CfgMeta),
    KeyValueMeta(KeyValueMeta),
    PathMeta(PathMeta),
    TokenTreeMeta(TokenTreeMeta),
    UnsafeMeta(UnsafeMeta),
}

impl core::fmt::Display for Meta {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for Meta {
    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(
            kind,
            SyntaxKind::CFG_ATTR_META
                | SyntaxKind::CFG_META
                | SyntaxKind::KEY_VALUE_META
                | SyntaxKind::PATH_META
                | SyntaxKind::TOKEN_TREE_META
                | SyntaxKind::UNSAFE_META
        )
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        let kind = syntax.kind();
        if kind == SyntaxKind::CFG_ATTR_META {
            return Some(Self::CfgAttrMeta(ast::CfgAttrMeta { syntax }));
        }
        if kind == SyntaxKind::CFG_META {
            return Some(Self::CfgMeta(ast::CfgMeta { syntax }));
        }
        if kind == SyntaxKind::KEY_VALUE_META {
            return Some(Self::KeyValueMeta(ast::KeyValueMeta { syntax }));
        }
        if kind == SyntaxKind::PATH_META {
            return Some(Self::PathMeta(ast::PathMeta { syntax }));
        }
        if kind == SyntaxKind::TOKEN_TREE_META {
            return Some(Self::TokenTreeMeta(ast::TokenTreeMeta { syntax }));
        }
        if kind == SyntaxKind::UNSAFE_META {
            return Some(Self::UnsafeMeta(ast::UnsafeMeta { syntax }));
        }
        None
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        match self {
            Self::CfgAttrMeta(it) => it.syntax(),
            Self::CfgMeta(it) => it.syntax(),
            Self::KeyValueMeta(it) => it.syntax(),
            Self::PathMeta(it) => it.syntax(),
            Self::TokenTreeMeta(it) => it.syntax(),
            Self::UnsafeMeta(it) => it.syntax(),
        }
    }
}

impl From<CfgAttrMeta> for Meta {
    #[inline]
    fn from(node: CfgAttrMeta) -> Meta {
        Meta::CfgAttrMeta(node)
    }
}

impl From<CfgMeta> for Meta {
    #[inline]
    fn from(node: CfgMeta) -> Meta {
        Meta::CfgMeta(node)
    }
}

impl From<KeyValueMeta> for Meta {
    #[inline]
    fn from(node: KeyValueMeta) -> Meta {
        Meta::KeyValueMeta(node)
    }
}

impl From<PathMeta> for Meta {
    #[inline]
    fn from(node: PathMeta) -> Meta {
        Meta::PathMeta(node)
    }
}

impl From<TokenTreeMeta> for Meta {
    #[inline]
    fn from(node: TokenTreeMeta) -> Meta {
        Meta::TokenTreeMeta(node)
    }
}

impl From<UnsafeMeta> for Meta {
    #[inline]
    fn from(node: UnsafeMeta) -> Meta {
        Meta::UnsafeMeta(node)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Pat {
    BoxPat(BoxPat),
    CfgPredPat(CfgPredPat),
    ConstBlockPat(ConstBlockPat),
    DerefPat(DerefPat),
    GuardPat(GuardPat),
    IdentPat(IdentPat),
    LiteralPat(LiteralPat),
    MacroPat(MacroPat),
    NotNull(NotNull),
    OrPat(OrPat),
    ParenPat(ParenPat),
    PathPat(PathPat),
    RangePat(RangePat),
    RecordPat(RecordPat),
    RefPat(RefPat),
    RestPat(RestPat),
    SlicePat(SlicePat),
    TuplePat(TuplePat),
    TupleStructPat(TupleStructPat),
    WildcardPat(WildcardPat),
}

impl core::fmt::Display for Pat {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for Pat {
    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(
            kind,
            SyntaxKind::BOX_PAT
                | SyntaxKind::CFG_PRED_PAT
                | SyntaxKind::CONST_BLOCK_PAT
                | SyntaxKind::DEREF_PAT
                | SyntaxKind::GUARD_PAT
                | SyntaxKind::IDENT_PAT
                | SyntaxKind::LITERAL_PAT
                | SyntaxKind::MACRO_PAT
                | SyntaxKind::NOT_NULL
                | SyntaxKind::OR_PAT
                | SyntaxKind::PAREN_PAT
                | SyntaxKind::PATH_PAT
                | SyntaxKind::RANGE_PAT
                | SyntaxKind::RECORD_PAT
                | SyntaxKind::REF_PAT
                | SyntaxKind::REST_PAT
                | SyntaxKind::SLICE_PAT
                | SyntaxKind::TUPLE_PAT
                | SyntaxKind::TUPLE_STRUCT_PAT
                | SyntaxKind::WILDCARD_PAT
        )
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        let kind = syntax.kind();
        if kind == SyntaxKind::BOX_PAT {
            return Some(Self::BoxPat(ast::BoxPat { syntax }));
        }
        if kind == SyntaxKind::CFG_PRED_PAT {
            return Some(Self::CfgPredPat(ast::CfgPredPat { syntax }));
        }
        if kind == SyntaxKind::CONST_BLOCK_PAT {
            return Some(Self::ConstBlockPat(ast::ConstBlockPat { syntax }));
        }
        if kind == SyntaxKind::DEREF_PAT {
            return Some(Self::DerefPat(ast::DerefPat { syntax }));
        }
        if kind == SyntaxKind::GUARD_PAT {
            return Some(Self::GuardPat(ast::GuardPat { syntax }));
        }
        if kind == SyntaxKind::IDENT_PAT {
            return Some(Self::IdentPat(ast::IdentPat { syntax }));
        }
        if kind == SyntaxKind::LITERAL_PAT {
            return Some(Self::LiteralPat(ast::LiteralPat { syntax }));
        }
        if kind == SyntaxKind::MACRO_PAT {
            return Some(Self::MacroPat(ast::MacroPat { syntax }));
        }
        if kind == SyntaxKind::NOT_NULL {
            return Some(Self::NotNull(ast::NotNull { syntax }));
        }
        if kind == SyntaxKind::OR_PAT {
            return Some(Self::OrPat(ast::OrPat { syntax }));
        }
        if kind == SyntaxKind::PAREN_PAT {
            return Some(Self::ParenPat(ast::ParenPat { syntax }));
        }
        if kind == SyntaxKind::PATH_PAT {
            return Some(Self::PathPat(ast::PathPat { syntax }));
        }
        if kind == SyntaxKind::RANGE_PAT {
            return Some(Self::RangePat(ast::RangePat { syntax }));
        }
        if kind == SyntaxKind::RECORD_PAT {
            return Some(Self::RecordPat(ast::RecordPat { syntax }));
        }
        if kind == SyntaxKind::REF_PAT {
            return Some(Self::RefPat(ast::RefPat { syntax }));
        }
        if kind == SyntaxKind::REST_PAT {
            return Some(Self::RestPat(ast::RestPat { syntax }));
        }
        if kind == SyntaxKind::SLICE_PAT {
            return Some(Self::SlicePat(ast::SlicePat { syntax }));
        }
        if kind == SyntaxKind::TUPLE_PAT {
            return Some(Self::TuplePat(ast::TuplePat { syntax }));
        }
        if kind == SyntaxKind::TUPLE_STRUCT_PAT {
            return Some(Self::TupleStructPat(ast::TupleStructPat { syntax }));
        }
        if kind == SyntaxKind::WILDCARD_PAT {
            return Some(Self::WildcardPat(ast::WildcardPat { syntax }));
        }
        None
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        match self {
            Self::BoxPat(it) => it.syntax(),
            Self::CfgPredPat(it) => it.syntax(),
            Self::ConstBlockPat(it) => it.syntax(),
            Self::DerefPat(it) => it.syntax(),
            Self::GuardPat(it) => it.syntax(),
            Self::IdentPat(it) => it.syntax(),
            Self::LiteralPat(it) => it.syntax(),
            Self::MacroPat(it) => it.syntax(),
            Self::NotNull(it) => it.syntax(),
            Self::OrPat(it) => it.syntax(),
            Self::ParenPat(it) => it.syntax(),
            Self::PathPat(it) => it.syntax(),
            Self::RangePat(it) => it.syntax(),
            Self::RecordPat(it) => it.syntax(),
            Self::RefPat(it) => it.syntax(),
            Self::RestPat(it) => it.syntax(),
            Self::SlicePat(it) => it.syntax(),
            Self::TuplePat(it) => it.syntax(),
            Self::TupleStructPat(it) => it.syntax(),
            Self::WildcardPat(it) => it.syntax(),
        }
    }
}

impl From<BoxPat> for Pat {
    #[inline]
    fn from(node: BoxPat) -> Pat {
        Pat::BoxPat(node)
    }
}

impl From<CfgPredPat> for Pat {
    #[inline]
    fn from(node: CfgPredPat) -> Pat {
        Pat::CfgPredPat(node)
    }
}

impl From<ConstBlockPat> for Pat {
    #[inline]
    fn from(node: ConstBlockPat) -> Pat {
        Pat::ConstBlockPat(node)
    }
}

impl From<DerefPat> for Pat {
    #[inline]
    fn from(node: DerefPat) -> Pat {
        Pat::DerefPat(node)
    }
}

impl From<GuardPat> for Pat {
    #[inline]
    fn from(node: GuardPat) -> Pat {
        Pat::GuardPat(node)
    }
}

impl From<IdentPat> for Pat {
    #[inline]
    fn from(node: IdentPat) -> Pat {
        Pat::IdentPat(node)
    }
}

impl From<LiteralPat> for Pat {
    #[inline]
    fn from(node: LiteralPat) -> Pat {
        Pat::LiteralPat(node)
    }
}

impl From<MacroPat> for Pat {
    #[inline]
    fn from(node: MacroPat) -> Pat {
        Pat::MacroPat(node)
    }
}

impl From<NotNull> for Pat {
    #[inline]
    fn from(node: NotNull) -> Pat {
        Pat::NotNull(node)
    }
}

impl From<OrPat> for Pat {
    #[inline]
    fn from(node: OrPat) -> Pat {
        Pat::OrPat(node)
    }
}

impl From<ParenPat> for Pat {
    #[inline]
    fn from(node: ParenPat) -> Pat {
        Pat::ParenPat(node)
    }
}

impl From<PathPat> for Pat {
    #[inline]
    fn from(node: PathPat) -> Pat {
        Pat::PathPat(node)
    }
}

impl From<RangePat> for Pat {
    #[inline]
    fn from(node: RangePat) -> Pat {
        Pat::RangePat(node)
    }
}

impl From<RecordPat> for Pat {
    #[inline]
    fn from(node: RecordPat) -> Pat {
        Pat::RecordPat(node)
    }
}

impl From<RefPat> for Pat {
    #[inline]
    fn from(node: RefPat) -> Pat {
        Pat::RefPat(node)
    }
}

impl From<RestPat> for Pat {
    #[inline]
    fn from(node: RestPat) -> Pat {
        Pat::RestPat(node)
    }
}

impl From<SlicePat> for Pat {
    #[inline]
    fn from(node: SlicePat) -> Pat {
        Pat::SlicePat(node)
    }
}

impl From<TuplePat> for Pat {
    #[inline]
    fn from(node: TuplePat) -> Pat {
        Pat::TuplePat(node)
    }
}

impl From<TupleStructPat> for Pat {
    #[inline]
    fn from(node: TupleStructPat) -> Pat {
        Pat::TupleStructPat(node)
    }
}

impl From<WildcardPat> for Pat {
    #[inline]
    fn from(node: WildcardPat) -> Pat {
        Pat::WildcardPat(node)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Type {
    ArrayType(ArrayType),
    DynTraitType(DynTraitType),
    FnPtrType(FnPtrType),
    ForType(ForType),
    ImplTraitType(ImplTraitType),
    InferType(InferType),
    MacroType(MacroType),
    NeverType(NeverType),
    ParenType(ParenType),
    PathType(PathType),
    PatternType(PatternType),
    PtrType(PtrType),
    RefType(RefType),
    SliceType(SliceType),
    TupleType(TupleType),
    UnionType(UnionType),
    RecordType(RecordType),
    UnsafeBinderType(UnsafeBinderType),
}

impl core::fmt::Display for Type {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for Type {
    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(
            kind,
            SyntaxKind::ARRAY_TYPE
                | SyntaxKind::DYN_TRAIT_TYPE
                | SyntaxKind::FN_PTR_TYPE
                | SyntaxKind::FOR_TYPE
                | SyntaxKind::IMPL_TRAIT_TYPE
                | SyntaxKind::INFER_TYPE
                | SyntaxKind::MACRO_TYPE
                | SyntaxKind::NEVER_TYPE
                | SyntaxKind::PAREN_TYPE
                | SyntaxKind::PATH_TYPE
                | SyntaxKind::PATTERN_TYPE
                | SyntaxKind::PTR_TYPE
                | SyntaxKind::REF_TYPE
                | SyntaxKind::SLICE_TYPE
                | SyntaxKind::TUPLE_TYPE
                | SyntaxKind::UNION_TYPE
                | SyntaxKind::RECORD_TYPE
                | SyntaxKind::UNSAFE_BINDER_TYPE
        )
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        let kind = syntax.kind();
        if kind == SyntaxKind::ARRAY_TYPE {
            return Some(Self::ArrayType(ast::ArrayType { syntax }));
        }
        if kind == SyntaxKind::DYN_TRAIT_TYPE {
            return Some(Self::DynTraitType(ast::DynTraitType { syntax }));
        }
        if kind == SyntaxKind::FN_PTR_TYPE {
            return Some(Self::FnPtrType(ast::FnPtrType { syntax }));
        }
        if kind == SyntaxKind::FOR_TYPE {
            return Some(Self::ForType(ast::ForType { syntax }));
        }
        if kind == SyntaxKind::IMPL_TRAIT_TYPE {
            return Some(Self::ImplTraitType(ast::ImplTraitType { syntax }));
        }
        if kind == SyntaxKind::INFER_TYPE {
            return Some(Self::InferType(ast::InferType { syntax }));
        }
        if kind == SyntaxKind::MACRO_TYPE {
            return Some(Self::MacroType(ast::MacroType { syntax }));
        }
        if kind == SyntaxKind::NEVER_TYPE {
            return Some(Self::NeverType(ast::NeverType { syntax }));
        }
        if kind == SyntaxKind::PAREN_TYPE {
            return Some(Self::ParenType(ast::ParenType { syntax }));
        }
        if kind == SyntaxKind::PATH_TYPE {
            return Some(Self::PathType(ast::PathType { syntax }));
        }
        if kind == SyntaxKind::PATTERN_TYPE {
            return Some(Self::PatternType(ast::PatternType { syntax }));
        }
        if kind == SyntaxKind::PTR_TYPE {
            return Some(Self::PtrType(ast::PtrType { syntax }));
        }
        if kind == SyntaxKind::REF_TYPE {
            return Some(Self::RefType(ast::RefType { syntax }));
        }
        if kind == SyntaxKind::SLICE_TYPE {
            return Some(Self::SliceType(ast::SliceType { syntax }));
        }
        if kind == SyntaxKind::TUPLE_TYPE {
            return Some(Self::TupleType(ast::TupleType { syntax }));
        }
        if kind == SyntaxKind::UNION_TYPE {
            return Some(Self::UnionType(ast::UnionType { syntax }));
        }
        if kind == SyntaxKind::RECORD_TYPE {
            return Some(Self::RecordType(ast::RecordType { syntax }));
        }
        if kind == SyntaxKind::UNSAFE_BINDER_TYPE {
            return Some(Self::UnsafeBinderType(ast::UnsafeBinderType { syntax }));
        }
        None
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        match self {
            Self::ArrayType(it) => it.syntax(),
            Self::DynTraitType(it) => it.syntax(),
            Self::FnPtrType(it) => it.syntax(),
            Self::ForType(it) => it.syntax(),
            Self::ImplTraitType(it) => it.syntax(),
            Self::InferType(it) => it.syntax(),
            Self::MacroType(it) => it.syntax(),
            Self::NeverType(it) => it.syntax(),
            Self::ParenType(it) => it.syntax(),
            Self::PathType(it) => it.syntax(),
            Self::PatternType(it) => it.syntax(),
            Self::PtrType(it) => it.syntax(),
            Self::RefType(it) => it.syntax(),
            Self::SliceType(it) => it.syntax(),
            Self::TupleType(it) => it.syntax(),
            Self::UnionType(it) => it.syntax(),
            Self::RecordType(it) => it.syntax(),
            Self::UnsafeBinderType(it) => it.syntax(),
        }
    }
}

impl From<ArrayType> for Type {
    #[inline]
    fn from(node: ArrayType) -> Type {
        Type::ArrayType(node)
    }
}

impl From<DynTraitType> for Type {
    #[inline]
    fn from(node: DynTraitType) -> Type {
        Type::DynTraitType(node)
    }
}

impl From<FnPtrType> for Type {
    #[inline]
    fn from(node: FnPtrType) -> Type {
        Type::FnPtrType(node)
    }
}

impl From<ForType> for Type {
    #[inline]
    fn from(node: ForType) -> Type {
        Type::ForType(node)
    }
}

impl From<ImplTraitType> for Type {
    #[inline]
    fn from(node: ImplTraitType) -> Type {
        Type::ImplTraitType(node)
    }
}

impl From<InferType> for Type {
    #[inline]
    fn from(node: InferType) -> Type {
        Type::InferType(node)
    }
}

impl From<MacroType> for Type {
    #[inline]
    fn from(node: MacroType) -> Type {
        Type::MacroType(node)
    }
}

impl From<NeverType> for Type {
    #[inline]
    fn from(node: NeverType) -> Type {
        Type::NeverType(node)
    }
}

impl From<ParenType> for Type {
    #[inline]
    fn from(node: ParenType) -> Type {
        Type::ParenType(node)
    }
}

impl From<PathType> for Type {
    #[inline]
    fn from(node: PathType) -> Type {
        Type::PathType(node)
    }
}

impl From<PatternType> for Type {
    #[inline]
    fn from(node: PatternType) -> Type {
        Type::PatternType(node)
    }
}

impl From<PtrType> for Type {
    #[inline]
    fn from(node: PtrType) -> Type {
        Type::PtrType(node)
    }
}

impl From<RefType> for Type {
    #[inline]
    fn from(node: RefType) -> Type {
        Type::RefType(node)
    }
}

impl From<SliceType> for Type {
    #[inline]
    fn from(node: SliceType) -> Type {
        Type::SliceType(node)
    }
}

impl From<TupleType> for Type {
    #[inline]
    fn from(node: TupleType) -> Type {
        Type::TupleType(node)
    }
}

impl From<UnionType> for Type {
    #[inline]
    fn from(node: UnionType) -> Type {
        Type::UnionType(node)
    }
}

impl From<RecordType> for Type {
    #[inline]
    fn from(node: RecordType) -> Type {
        Type::RecordType(node)
    }
}

impl From<UnsafeBinderType> for Type {
    #[inline]
    fn from(node: UnsafeBinderType) -> Type {
        Type::UnsafeBinderType(node)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum UseBoundGenericArg {
    Lifetime(Lifetime),
    NameRef(NameRef),
}

impl core::fmt::Display for UseBoundGenericArg {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl AstNode for UseBoundGenericArg {
    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(kind, SyntaxKind::LIFETIME | SyntaxKind::NAME_REF)
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        let kind = syntax.kind();
        if kind == SyntaxKind::LIFETIME {
            return Some(Self::Lifetime(ast::Lifetime { syntax }));
        }
        if kind == SyntaxKind::NAME_REF {
            return Some(Self::NameRef(ast::NameRef { syntax }));
        }
        None
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        match self {
            Self::Lifetime(it) => it.syntax(),
            Self::NameRef(it) => it.syntax(),
        }
    }
}

impl From<Lifetime> for UseBoundGenericArg {
    #[inline]
    fn from(node: Lifetime) -> UseBoundGenericArg {
        UseBoundGenericArg::Lifetime(node)
    }
}

impl From<NameRef> for UseBoundGenericArg {
    #[inline]
    fn from(node: NameRef) -> UseBoundGenericArg {
        UseBoundGenericArg::NameRef(node)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum VariantDef {
    Struct(Struct),
    Union(Union),
    Variant(Variant),
}

impl core::fmt::Display for VariantDef {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl ast::HasAttrs for VariantDef {}
impl ast::HasName for VariantDef {}
impl ast::HasVisibility for VariantDef {}

impl AstNode for VariantDef {
    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(kind, SyntaxKind::STRUCT | SyntaxKind::UNION | SyntaxKind::VARIANT)
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        let kind = syntax.kind();
        if kind == SyntaxKind::STRUCT {
            return Some(Self::Struct(ast::Struct { syntax }));
        }
        if kind == SyntaxKind::UNION {
            return Some(Self::Union(ast::Union { syntax }));
        }
        if kind == SyntaxKind::VARIANT {
            return Some(Self::Variant(ast::Variant { syntax }));
        }
        None
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        match self {
            Self::Struct(it) => it.syntax(),
            Self::Union(it) => it.syntax(),
            Self::Variant(it) => it.syntax(),
        }
    }
}

impl From<Struct> for VariantDef {
    #[inline]
    fn from(node: Struct) -> VariantDef {
        VariantDef::Struct(node)
    }
}

impl From<Union> for VariantDef {
    #[inline]
    fn from(node: Union) -> VariantDef {
        VariantDef::Union(node)
    }
}

impl From<Variant> for VariantDef {
    #[inline]
    fn from(node: Variant) -> VariantDef {
        VariantDef::Variant(node)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct AnyHasArgList {
    pub(crate) syntax: SyntaxNode,
}

impl ast::HasArgList for AnyHasArgList {}

impl AnyHasArgList {
    #[inline]
    pub fn new<T: ast::HasArgList>(node: T) -> AnyHasArgList {
        AnyHasArgList { syntax: node.syntax().clone() }
    }
}

impl AstNode for AnyHasArgList {
    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(kind, CALL_EXPR | METHOD_CALL_EXPR)
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        Self::can_cast(syntax.kind()).then_some(AnyHasArgList { syntax })
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl From<CallExpr> for AnyHasArgList {
    #[inline]
    fn from(node: CallExpr) -> AnyHasArgList {
        AnyHasArgList { syntax: node.syntax }
    }
}

impl From<MethodCallExpr> for AnyHasArgList {
    #[inline]
    fn from(node: MethodCallExpr) -> AnyHasArgList {
        AnyHasArgList { syntax: node.syntax }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct AnyHasAttrs {
    pub(crate) syntax: SyntaxNode,
}

impl ast::HasAttrs for AnyHasAttrs {}

impl AnyHasAttrs {
    #[inline]
    pub fn new<T: ast::HasAttrs>(node: T) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax().clone() }
    }
}

impl AstNode for AnyHasAttrs {
    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(
            kind,
            ARRAY_EXPR
                | ASM_CLOBBER_ABI
                | ASM_EXPR
                | ASM_OPERAND_NAMED
                | ASM_OPTIONS
                | ASSOC_ITEM_LIST
                | AWAIT_EXPR
                | BECOME_EXPR
                | BIN_EXPR
                | BLOCK_EXPR
                | BREAK_EXPR
                | CALL_EXPR
                | CAST_EXPR
                | CLOSURE_EXPR
                | CONST
                | CONST_PARAM
                | CONTINUE_EXPR
                | ENUM
                | EXTERN_BLOCK
                | EXTERN_CRATE
                | EXTERN_ITEM_LIST
                | FIELD_EXPR
                | FN
                | FOR_EXPR
                | FORMAT_ARGS_EXPR
                | IDENT_PAT
                | IF_EXPR
                | IMPL
                | INDEX_EXPR
                | ITEM_LIST
                | LET_EXPR
                | LET_STMT
                | LIFETIME_PARAM
                | LITERAL
                | LOOP_EXPR
                | MACRO_CALL
                | MACRO_DEF
                | MACRO_RULES
                | MATCH_ARM
                | MATCH_ARM_LIST
                | MATCH_EXPR
                | METHOD_CALL_EXPR
                | MODULE
                | OFFSET_OF_EXPR
                | PARAM
                | PAREN_EXPR
                | PATH_EXPR
                | PREFIX_EXPR
                | RANGE_EXPR
                | RECORD_EXPR
                | RECORD_EXPR_FIELD
                | RECORD_EXPR_FIELD_LIST
                | RECORD_FIELD
                | RECORD_PAT_FIELD
                | REF_EXPR
                | REST_PAT
                | RETURN_EXPR
                | SELF_PARAM
                | SOURCE_FILE
                | STATIC
                | STMT_LIST
                | STRUCT
                | TRAIT
                | TRY_EXPR
                | TUPLE_EXPR
                | TUPLE_FIELD
                | TYPE_ALIAS
                | TYPE_PARAM
                | UNDERSCORE_EXPR
                | UNION
                | UNSAFE_BINDER_CAST_EXPR
                | USE
                | VARIANT
                | WHILE_EXPR
                | YEET_EXPR
                | YIELD_EXPR
        )
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        Self::can_cast(syntax.kind()).then_some(AnyHasAttrs { syntax })
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl From<ArrayExpr> for AnyHasAttrs {
    #[inline]
    fn from(node: ArrayExpr) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<AsmClobberAbi> for AnyHasAttrs {
    #[inline]
    fn from(node: AsmClobberAbi) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<AsmExpr> for AnyHasAttrs {
    #[inline]
    fn from(node: AsmExpr) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<AsmOperandNamed> for AnyHasAttrs {
    #[inline]
    fn from(node: AsmOperandNamed) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<AsmOptions> for AnyHasAttrs {
    #[inline]
    fn from(node: AsmOptions) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<AssocItemList> for AnyHasAttrs {
    #[inline]
    fn from(node: AssocItemList) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<AwaitExpr> for AnyHasAttrs {
    #[inline]
    fn from(node: AwaitExpr) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<BecomeExpr> for AnyHasAttrs {
    #[inline]
    fn from(node: BecomeExpr) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<BinExpr> for AnyHasAttrs {
    #[inline]
    fn from(node: BinExpr) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<BlockExpr> for AnyHasAttrs {
    #[inline]
    fn from(node: BlockExpr) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<BreakExpr> for AnyHasAttrs {
    #[inline]
    fn from(node: BreakExpr) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<CallExpr> for AnyHasAttrs {
    #[inline]
    fn from(node: CallExpr) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<CastExpr> for AnyHasAttrs {
    #[inline]
    fn from(node: CastExpr) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<ClosureExpr> for AnyHasAttrs {
    #[inline]
    fn from(node: ClosureExpr) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<Const> for AnyHasAttrs {
    #[inline]
    fn from(node: Const) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<ConstParam> for AnyHasAttrs {
    #[inline]
    fn from(node: ConstParam) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<ContinueExpr> for AnyHasAttrs {
    #[inline]
    fn from(node: ContinueExpr) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<Enum> for AnyHasAttrs {
    #[inline]
    fn from(node: Enum) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<ExternBlock> for AnyHasAttrs {
    #[inline]
    fn from(node: ExternBlock) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<ExternCrate> for AnyHasAttrs {
    #[inline]
    fn from(node: ExternCrate) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<ExternItemList> for AnyHasAttrs {
    #[inline]
    fn from(node: ExternItemList) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<FieldExpr> for AnyHasAttrs {
    #[inline]
    fn from(node: FieldExpr) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<Fn> for AnyHasAttrs {
    #[inline]
    fn from(node: Fn) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<ForExpr> for AnyHasAttrs {
    #[inline]
    fn from(node: ForExpr) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<FormatArgsExpr> for AnyHasAttrs {
    #[inline]
    fn from(node: FormatArgsExpr) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<IdentPat> for AnyHasAttrs {
    #[inline]
    fn from(node: IdentPat) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<IfExpr> for AnyHasAttrs {
    #[inline]
    fn from(node: IfExpr) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<Impl> for AnyHasAttrs {
    #[inline]
    fn from(node: Impl) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<IndexExpr> for AnyHasAttrs {
    #[inline]
    fn from(node: IndexExpr) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<ItemList> for AnyHasAttrs {
    #[inline]
    fn from(node: ItemList) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<LetExpr> for AnyHasAttrs {
    #[inline]
    fn from(node: LetExpr) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<LetStmt> for AnyHasAttrs {
    #[inline]
    fn from(node: LetStmt) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<LifetimeParam> for AnyHasAttrs {
    #[inline]
    fn from(node: LifetimeParam) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<Literal> for AnyHasAttrs {
    #[inline]
    fn from(node: Literal) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<LoopExpr> for AnyHasAttrs {
    #[inline]
    fn from(node: LoopExpr) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<MacroCall> for AnyHasAttrs {
    #[inline]
    fn from(node: MacroCall) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<MacroDef> for AnyHasAttrs {
    #[inline]
    fn from(node: MacroDef) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<MacroRules> for AnyHasAttrs {
    #[inline]
    fn from(node: MacroRules) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<MatchArm> for AnyHasAttrs {
    #[inline]
    fn from(node: MatchArm) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<MatchArmList> for AnyHasAttrs {
    #[inline]
    fn from(node: MatchArmList) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<MatchExpr> for AnyHasAttrs {
    #[inline]
    fn from(node: MatchExpr) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<MethodCallExpr> for AnyHasAttrs {
    #[inline]
    fn from(node: MethodCallExpr) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<Module> for AnyHasAttrs {
    #[inline]
    fn from(node: Module) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<OffsetOfExpr> for AnyHasAttrs {
    #[inline]
    fn from(node: OffsetOfExpr) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<Param> for AnyHasAttrs {
    #[inline]
    fn from(node: Param) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<ParenExpr> for AnyHasAttrs {
    #[inline]
    fn from(node: ParenExpr) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<PathExpr> for AnyHasAttrs {
    #[inline]
    fn from(node: PathExpr) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<PrefixExpr> for AnyHasAttrs {
    #[inline]
    fn from(node: PrefixExpr) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<RangeExpr> for AnyHasAttrs {
    #[inline]
    fn from(node: RangeExpr) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<RecordExpr> for AnyHasAttrs {
    #[inline]
    fn from(node: RecordExpr) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<RecordExprField> for AnyHasAttrs {
    #[inline]
    fn from(node: RecordExprField) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<RecordExprFieldList> for AnyHasAttrs {
    #[inline]
    fn from(node: RecordExprFieldList) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<RecordField> for AnyHasAttrs {
    #[inline]
    fn from(node: RecordField) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<RecordPatField> for AnyHasAttrs {
    #[inline]
    fn from(node: RecordPatField) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<RefExpr> for AnyHasAttrs {
    #[inline]
    fn from(node: RefExpr) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<RestPat> for AnyHasAttrs {
    #[inline]
    fn from(node: RestPat) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<ReturnExpr> for AnyHasAttrs {
    #[inline]
    fn from(node: ReturnExpr) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<SelfParam> for AnyHasAttrs {
    #[inline]
    fn from(node: SelfParam) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<SourceFile> for AnyHasAttrs {
    #[inline]
    fn from(node: SourceFile) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<Static> for AnyHasAttrs {
    #[inline]
    fn from(node: Static) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<StmtList> for AnyHasAttrs {
    #[inline]
    fn from(node: StmtList) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<Struct> for AnyHasAttrs {
    #[inline]
    fn from(node: Struct) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<Trait> for AnyHasAttrs {
    #[inline]
    fn from(node: Trait) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<TryExpr> for AnyHasAttrs {
    #[inline]
    fn from(node: TryExpr) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<TupleExpr> for AnyHasAttrs {
    #[inline]
    fn from(node: TupleExpr) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<TupleField> for AnyHasAttrs {
    #[inline]
    fn from(node: TupleField) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<TypeAlias> for AnyHasAttrs {
    #[inline]
    fn from(node: TypeAlias) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<TypeParam> for AnyHasAttrs {
    #[inline]
    fn from(node: TypeParam) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<UnderscoreExpr> for AnyHasAttrs {
    #[inline]
    fn from(node: UnderscoreExpr) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<Union> for AnyHasAttrs {
    #[inline]
    fn from(node: Union) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<UnsafeBinderCastExpr> for AnyHasAttrs {
    #[inline]
    fn from(node: UnsafeBinderCastExpr) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<Use> for AnyHasAttrs {
    #[inline]
    fn from(node: Use) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<Variant> for AnyHasAttrs {
    #[inline]
    fn from(node: Variant) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<WhileExpr> for AnyHasAttrs {
    #[inline]
    fn from(node: WhileExpr) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<YeetExpr> for AnyHasAttrs {
    #[inline]
    fn from(node: YeetExpr) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl From<YieldExpr> for AnyHasAttrs {
    #[inline]
    fn from(node: YieldExpr) -> AnyHasAttrs {
        AnyHasAttrs { syntax: node.syntax }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct AnyHasGenericArgs {
    pub(crate) syntax: SyntaxNode,
}

impl ast::HasGenericArgs for AnyHasGenericArgs {}

impl AnyHasGenericArgs {
    #[inline]
    pub fn new<T: ast::HasGenericArgs>(node: T) -> AnyHasGenericArgs {
        AnyHasGenericArgs { syntax: node.syntax().clone() }
    }
}

impl AstNode for AnyHasGenericArgs {
    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(kind, ASSOC_TYPE_ARG | METHOD_CALL_EXPR | PATH_SEGMENT)
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        Self::can_cast(syntax.kind()).then_some(AnyHasGenericArgs { syntax })
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl From<AssocTypeArg> for AnyHasGenericArgs {
    #[inline]
    fn from(node: AssocTypeArg) -> AnyHasGenericArgs {
        AnyHasGenericArgs { syntax: node.syntax }
    }
}

impl From<MethodCallExpr> for AnyHasGenericArgs {
    #[inline]
    fn from(node: MethodCallExpr) -> AnyHasGenericArgs {
        AnyHasGenericArgs { syntax: node.syntax }
    }
}

impl From<PathSegment> for AnyHasGenericArgs {
    #[inline]
    fn from(node: PathSegment) -> AnyHasGenericArgs {
        AnyHasGenericArgs { syntax: node.syntax }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct AnyHasGenericParams {
    pub(crate) syntax: SyntaxNode,
}

impl ast::HasGenericParams for AnyHasGenericParams {}

impl AnyHasGenericParams {
    #[inline]
    pub fn new<T: ast::HasGenericParams>(node: T) -> AnyHasGenericParams {
        AnyHasGenericParams { syntax: node.syntax().clone() }
    }
}

impl AstNode for AnyHasGenericParams {
    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(kind, CONST | ENUM | FN | IMPL | STRUCT | TRAIT | TYPE_ALIAS | UNION)
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        Self::can_cast(syntax.kind()).then_some(AnyHasGenericParams { syntax })
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl From<Const> for AnyHasGenericParams {
    #[inline]
    fn from(node: Const) -> AnyHasGenericParams {
        AnyHasGenericParams { syntax: node.syntax }
    }
}

impl From<Enum> for AnyHasGenericParams {
    #[inline]
    fn from(node: Enum) -> AnyHasGenericParams {
        AnyHasGenericParams { syntax: node.syntax }
    }
}

impl From<Fn> for AnyHasGenericParams {
    #[inline]
    fn from(node: Fn) -> AnyHasGenericParams {
        AnyHasGenericParams { syntax: node.syntax }
    }
}

impl From<Impl> for AnyHasGenericParams {
    #[inline]
    fn from(node: Impl) -> AnyHasGenericParams {
        AnyHasGenericParams { syntax: node.syntax }
    }
}

impl From<Struct> for AnyHasGenericParams {
    #[inline]
    fn from(node: Struct) -> AnyHasGenericParams {
        AnyHasGenericParams { syntax: node.syntax }
    }
}

impl From<Trait> for AnyHasGenericParams {
    #[inline]
    fn from(node: Trait) -> AnyHasGenericParams {
        AnyHasGenericParams { syntax: node.syntax }
    }
}

impl From<TypeAlias> for AnyHasGenericParams {
    #[inline]
    fn from(node: TypeAlias) -> AnyHasGenericParams {
        AnyHasGenericParams { syntax: node.syntax }
    }
}

impl From<Union> for AnyHasGenericParams {
    #[inline]
    fn from(node: Union) -> AnyHasGenericParams {
        AnyHasGenericParams { syntax: node.syntax }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct AnyHasLoopBody {
    pub(crate) syntax: SyntaxNode,
}

impl ast::HasLoopBody for AnyHasLoopBody {}

impl AnyHasLoopBody {
    #[inline]
    pub fn new<T: ast::HasLoopBody>(node: T) -> AnyHasLoopBody {
        AnyHasLoopBody { syntax: node.syntax().clone() }
    }
}

impl AstNode for AnyHasLoopBody {
    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(kind, FOR_EXPR | LOOP_EXPR | WHILE_EXPR)
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        Self::can_cast(syntax.kind()).then_some(AnyHasLoopBody { syntax })
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl From<ForExpr> for AnyHasLoopBody {
    #[inline]
    fn from(node: ForExpr) -> AnyHasLoopBody {
        AnyHasLoopBody { syntax: node.syntax }
    }
}

impl From<LoopExpr> for AnyHasLoopBody {
    #[inline]
    fn from(node: LoopExpr) -> AnyHasLoopBody {
        AnyHasLoopBody { syntax: node.syntax }
    }
}

impl From<WhileExpr> for AnyHasLoopBody {
    #[inline]
    fn from(node: WhileExpr) -> AnyHasLoopBody {
        AnyHasLoopBody { syntax: node.syntax }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct AnyHasModuleItem {
    pub(crate) syntax: SyntaxNode,
}

impl ast::HasModuleItem for AnyHasModuleItem {}

impl AnyHasModuleItem {
    #[inline]
    pub fn new<T: ast::HasModuleItem>(node: T) -> AnyHasModuleItem {
        AnyHasModuleItem { syntax: node.syntax().clone() }
    }
}

impl AstNode for AnyHasModuleItem {
    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(kind, ITEM_LIST | MACRO_ITEMS | SOURCE_FILE)
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        Self::can_cast(syntax.kind()).then_some(AnyHasModuleItem { syntax })
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl From<ItemList> for AnyHasModuleItem {
    #[inline]
    fn from(node: ItemList) -> AnyHasModuleItem {
        AnyHasModuleItem { syntax: node.syntax }
    }
}

impl From<MacroItems> for AnyHasModuleItem {
    #[inline]
    fn from(node: MacroItems) -> AnyHasModuleItem {
        AnyHasModuleItem { syntax: node.syntax }
    }
}

impl From<SourceFile> for AnyHasModuleItem {
    #[inline]
    fn from(node: SourceFile) -> AnyHasModuleItem {
        AnyHasModuleItem { syntax: node.syntax }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct AnyHasName {
    pub(crate) syntax: SyntaxNode,
}

impl ast::HasName for AnyHasName {}

impl AnyHasName {
    #[inline]
    pub fn new<T: ast::HasName>(node: T) -> AnyHasName {
        AnyHasName { syntax: node.syntax().clone() }
    }
}

impl AstNode for AnyHasName {
    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(
            kind,
            ASM_OPERAND_NAMED
                | CONST
                | CONST_PARAM
                | ENUM
                | FN
                | FORMAT_ARGS_ARG
                | IDENT_PAT
                | MACRO_DEF
                | MACRO_RULES
                | MODULE
                | RECORD_FIELD
                | RENAME
                | SELF_PARAM
                | STATIC
                | STRUCT
                | TRAIT
                | TYPE_ALIAS
                | TYPE_PARAM
                | UNION
                | VARIANT
        )
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        Self::can_cast(syntax.kind()).then_some(AnyHasName { syntax })
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl From<AsmOperandNamed> for AnyHasName {
    #[inline]
    fn from(node: AsmOperandNamed) -> AnyHasName {
        AnyHasName { syntax: node.syntax }
    }
}

impl From<Const> for AnyHasName {
    #[inline]
    fn from(node: Const) -> AnyHasName {
        AnyHasName { syntax: node.syntax }
    }
}

impl From<ConstParam> for AnyHasName {
    #[inline]
    fn from(node: ConstParam) -> AnyHasName {
        AnyHasName { syntax: node.syntax }
    }
}

impl From<Enum> for AnyHasName {
    #[inline]
    fn from(node: Enum) -> AnyHasName {
        AnyHasName { syntax: node.syntax }
    }
}

impl From<Fn> for AnyHasName {
    #[inline]
    fn from(node: Fn) -> AnyHasName {
        AnyHasName { syntax: node.syntax }
    }
}

impl From<FormatArgsArg> for AnyHasName {
    #[inline]
    fn from(node: FormatArgsArg) -> AnyHasName {
        AnyHasName { syntax: node.syntax }
    }
}

impl From<IdentPat> for AnyHasName {
    #[inline]
    fn from(node: IdentPat) -> AnyHasName {
        AnyHasName { syntax: node.syntax }
    }
}

impl From<MacroDef> for AnyHasName {
    #[inline]
    fn from(node: MacroDef) -> AnyHasName {
        AnyHasName { syntax: node.syntax }
    }
}

impl From<MacroRules> for AnyHasName {
    #[inline]
    fn from(node: MacroRules) -> AnyHasName {
        AnyHasName { syntax: node.syntax }
    }
}

impl From<Module> for AnyHasName {
    #[inline]
    fn from(node: Module) -> AnyHasName {
        AnyHasName { syntax: node.syntax }
    }
}

impl From<RecordField> for AnyHasName {
    #[inline]
    fn from(node: RecordField) -> AnyHasName {
        AnyHasName { syntax: node.syntax }
    }
}

impl From<Rename> for AnyHasName {
    #[inline]
    fn from(node: Rename) -> AnyHasName {
        AnyHasName { syntax: node.syntax }
    }
}

impl From<SelfParam> for AnyHasName {
    #[inline]
    fn from(node: SelfParam) -> AnyHasName {
        AnyHasName { syntax: node.syntax }
    }
}

impl From<Static> for AnyHasName {
    #[inline]
    fn from(node: Static) -> AnyHasName {
        AnyHasName { syntax: node.syntax }
    }
}

impl From<Struct> for AnyHasName {
    #[inline]
    fn from(node: Struct) -> AnyHasName {
        AnyHasName { syntax: node.syntax }
    }
}

impl From<Trait> for AnyHasName {
    #[inline]
    fn from(node: Trait) -> AnyHasName {
        AnyHasName { syntax: node.syntax }
    }
}

impl From<TypeAlias> for AnyHasName {
    #[inline]
    fn from(node: TypeAlias) -> AnyHasName {
        AnyHasName { syntax: node.syntax }
    }
}

impl From<TypeParam> for AnyHasName {
    #[inline]
    fn from(node: TypeParam) -> AnyHasName {
        AnyHasName { syntax: node.syntax }
    }
}

impl From<Union> for AnyHasName {
    #[inline]
    fn from(node: Union) -> AnyHasName {
        AnyHasName { syntax: node.syntax }
    }
}

impl From<Variant> for AnyHasName {
    #[inline]
    fn from(node: Variant) -> AnyHasName {
        AnyHasName { syntax: node.syntax }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct AnyHasTypeBounds {
    pub(crate) syntax: SyntaxNode,
}

impl ast::HasTypeBounds for AnyHasTypeBounds {}

impl AnyHasTypeBounds {
    #[inline]
    pub fn new<T: ast::HasTypeBounds>(node: T) -> AnyHasTypeBounds {
        AnyHasTypeBounds { syntax: node.syntax().clone() }
    }
}

impl AstNode for AnyHasTypeBounds {
    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(
            kind,
            ASSOC_TYPE_ARG
                | LIFETIME_PARAM
                | TRAIT
                | TYPE_ALIAS
                | TYPE_PARAM
                | WHERE_PRED
        )
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        Self::can_cast(syntax.kind()).then_some(AnyHasTypeBounds { syntax })
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl From<AssocTypeArg> for AnyHasTypeBounds {
    #[inline]
    fn from(node: AssocTypeArg) -> AnyHasTypeBounds {
        AnyHasTypeBounds { syntax: node.syntax }
    }
}

impl From<LifetimeParam> for AnyHasTypeBounds {
    #[inline]
    fn from(node: LifetimeParam) -> AnyHasTypeBounds {
        AnyHasTypeBounds { syntax: node.syntax }
    }
}

impl From<Trait> for AnyHasTypeBounds {
    #[inline]
    fn from(node: Trait) -> AnyHasTypeBounds {
        AnyHasTypeBounds { syntax: node.syntax }
    }
}

impl From<TypeAlias> for AnyHasTypeBounds {
    #[inline]
    fn from(node: TypeAlias) -> AnyHasTypeBounds {
        AnyHasTypeBounds { syntax: node.syntax }
    }
}

impl From<TypeParam> for AnyHasTypeBounds {
    #[inline]
    fn from(node: TypeParam) -> AnyHasTypeBounds {
        AnyHasTypeBounds { syntax: node.syntax }
    }
}

impl From<WherePred> for AnyHasTypeBounds {
    #[inline]
    fn from(node: WherePred) -> AnyHasTypeBounds {
        AnyHasTypeBounds { syntax: node.syntax }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct AnyHasVisibility {
    pub(crate) syntax: SyntaxNode,
}

impl ast::HasVisibility for AnyHasVisibility {}

impl AnyHasVisibility {
    #[inline]
    pub fn new<T: ast::HasVisibility>(node: T) -> AnyHasVisibility {
        AnyHasVisibility { syntax: node.syntax().clone() }
    }
}

impl AstNode for AnyHasVisibility {
    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(
            kind,
            CONST
                | ENUM
                | EXTERN_CRATE
                | FN
                | IMPL
                | MACRO_DEF
                | MACRO_RULES
                | MODULE
                | RECORD_FIELD
                | STATIC
                | STRUCT
                | TRAIT
                | TUPLE_FIELD
                | TYPE_ALIAS
                | UNION
                | USE
                | VARIANT
        )
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
        Self::can_cast(syntax.kind()).then_some(AnyHasVisibility { syntax })
    }

    #[inline]
    fn syntax(&self) -> &SyntaxNode {
        &self.syntax
    }
}

impl From<Const> for AnyHasVisibility {
    #[inline]
    fn from(node: Const) -> AnyHasVisibility {
        AnyHasVisibility { syntax: node.syntax }
    }
}

impl From<Enum> for AnyHasVisibility {
    #[inline]
    fn from(node: Enum) -> AnyHasVisibility {
        AnyHasVisibility { syntax: node.syntax }
    }
}

impl From<ExternCrate> for AnyHasVisibility {
    #[inline]
    fn from(node: ExternCrate) -> AnyHasVisibility {
        AnyHasVisibility { syntax: node.syntax }
    }
}

impl From<Fn> for AnyHasVisibility {
    #[inline]
    fn from(node: Fn) -> AnyHasVisibility {
        AnyHasVisibility { syntax: node.syntax }
    }
}

impl From<Impl> for AnyHasVisibility {
    #[inline]
    fn from(node: Impl) -> AnyHasVisibility {
        AnyHasVisibility { syntax: node.syntax }
    }
}

impl From<MacroDef> for AnyHasVisibility {
    #[inline]
    fn from(node: MacroDef) -> AnyHasVisibility {
        AnyHasVisibility { syntax: node.syntax }
    }
}

impl From<MacroRules> for AnyHasVisibility {
    #[inline]
    fn from(node: MacroRules) -> AnyHasVisibility {
        AnyHasVisibility { syntax: node.syntax }
    }
}

impl From<Module> for AnyHasVisibility {
    #[inline]
    fn from(node: Module) -> AnyHasVisibility {
        AnyHasVisibility { syntax: node.syntax }
    }
}

impl From<RecordField> for AnyHasVisibility {
    #[inline]
    fn from(node: RecordField) -> AnyHasVisibility {
        AnyHasVisibility { syntax: node.syntax }
    }
}

impl From<Static> for AnyHasVisibility {
    #[inline]
    fn from(node: Static) -> AnyHasVisibility {
        AnyHasVisibility { syntax: node.syntax }
    }
}

impl From<Struct> for AnyHasVisibility {
    #[inline]
    fn from(node: Struct) -> AnyHasVisibility {
        AnyHasVisibility { syntax: node.syntax }
    }
}

impl From<Trait> for AnyHasVisibility {
    #[inline]
    fn from(node: Trait) -> AnyHasVisibility {
        AnyHasVisibility { syntax: node.syntax }
    }
}

impl From<TupleField> for AnyHasVisibility {
    #[inline]
    fn from(node: TupleField) -> AnyHasVisibility {
        AnyHasVisibility { syntax: node.syntax }
    }
}

impl From<TypeAlias> for AnyHasVisibility {
    #[inline]
    fn from(node: TypeAlias) -> AnyHasVisibility {
        AnyHasVisibility { syntax: node.syntax }
    }
}

impl From<Union> for AnyHasVisibility {
    #[inline]
    fn from(node: Union) -> AnyHasVisibility {
        AnyHasVisibility { syntax: node.syntax }
    }
}

impl From<Use> for AnyHasVisibility {
    #[inline]
    fn from(node: Use) -> AnyHasVisibility {
        AnyHasVisibility { syntax: node.syntax }
    }
}

impl From<Variant> for AnyHasVisibility {
    #[inline]
    fn from(node: Variant) -> AnyHasVisibility {
        AnyHasVisibility { syntax: node.syntax }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Stmt {
    ExprStmt(ExprStmt),
    Item(Item),
    LetStmt(LetStmt),
}

impl core::fmt::Display for Stmt {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl From<ExprStmt> for Stmt {
    #[inline]
    fn from(node: ExprStmt) -> Stmt {
        Stmt::ExprStmt(node)
    }
}

impl From<Item> for Stmt {
    #[inline]
    fn from(node: Item) -> Stmt {
        Stmt::Item(node)
    }
}

impl From<LetStmt> for Stmt {
    #[inline]
    fn from(node: LetStmt) -> Stmt {
        Stmt::LetStmt(node)
    }
}

impl UnionType {
    /// The members, as written (`#![blaze::error_unions]`).
    #[inline]
    pub fn types(&self) -> AstChildren<Type> { support::children(&self.syntax) }
}

impl RecordType {
    /// The fields, as written (`#![blaze::records]`).
    #[inline]
    pub fn record_field_list(&self) -> Option<RecordFieldList> { support::child(&self.syntax) }
}
