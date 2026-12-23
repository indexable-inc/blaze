//! Borrowed views for the shared syntax grammar.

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
    view::{self as ast, AstChildren, AstNode, Node, Token, support},
};

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct Abi<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for Abi<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::Abi {
    type Of<'t> = Abi<'t>;
}

impl<'t> AstNode<'t> for Abi<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> Abi<'t> {
    #[inline]
    pub fn extern_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::EXTERN_KW)
    }

    #[inline]
    pub fn string_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::STRING)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct ArgList<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for ArgList<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::ArgList {
    type Of<'t> = ArgList<'t>;
}

impl<'t> AstNode<'t> for ArgList<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> ArgList<'t> {
    #[inline]
    pub fn l_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_PAREN)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct ArrayExpr<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for ArrayExpr<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::ArrayExpr {
    type Of<'t> = ArrayExpr<'t>;
}

impl<'t> ast::HasAttrs<'t> for ArrayExpr<'t> {}

impl<'t> AstNode<'t> for ArrayExpr<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> ArrayExpr<'t> {
    #[inline]
    pub fn expr(self) -> Option<Expr<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn exprs(self) -> AstChildren<'t, Expr<'t>> {
        support::children(self.syntax)
    }

    #[inline]
    pub fn l_brack_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_BRACK)
    }

    #[inline]
    pub fn r_brack_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_BRACK)
    }

    #[inline]
    pub fn semicolon_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::SEMICOLON)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct ArrayType<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for ArrayType<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::ArrayType {
    type Of<'t> = ArrayType<'t>;
}

impl<'t> AstNode<'t> for ArrayType<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> ArrayType<'t> {
    #[inline]
    pub fn const_arg(self) -> Option<ConstArg<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn ty(self) -> Option<Type<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn l_brack_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_BRACK)
    }

    #[inline]
    pub fn r_brack_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_BRACK)
    }

    #[inline]
    pub fn semicolon_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::SEMICOLON)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct AsmClobberAbi<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for AsmClobberAbi<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::AsmClobberAbi {
    type Of<'t> = AsmClobberAbi<'t>;
}

impl<'t> ast::HasAttrs<'t> for AsmClobberAbi<'t> {}

impl<'t> AstNode<'t> for AsmClobberAbi<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> AsmClobberAbi<'t> {
    #[inline]
    pub fn l_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_PAREN)
    }

    #[inline]
    pub fn clobber_abi_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::CLOBBER_ABI_KW)
    }

    #[inline]
    pub fn string_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::STRING)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct AsmConst<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for AsmConst<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::AsmConst {
    type Of<'t> = AsmConst<'t>;
}

impl<'t> AstNode<'t> for AsmConst<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> AsmConst<'t> {
    #[inline]
    pub fn expr(self) -> Option<Expr<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn const_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::CONST_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct AsmDirSpec<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for AsmDirSpec<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::AsmDirSpec {
    type Of<'t> = AsmDirSpec<'t>;
}

impl<'t> AstNode<'t> for AsmDirSpec<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> AsmDirSpec<'t> {
    #[inline]
    pub fn in_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::IN_KW)
    }

    #[inline]
    pub fn inlateout_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::INLATEOUT_KW)
    }

    #[inline]
    pub fn inout_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::INOUT_KW)
    }

    #[inline]
    pub fn lateout_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::LATEOUT_KW)
    }

    #[inline]
    pub fn out_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::OUT_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct AsmExpr<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for AsmExpr<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::AsmExpr {
    type Of<'t> = AsmExpr<'t>;
}

impl<'t> ast::HasAttrs<'t> for AsmExpr<'t> {}

impl<'t> AstNode<'t> for AsmExpr<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> AsmExpr<'t> {
    #[inline]
    pub fn asm_pieces(self) -> AstChildren<'t, AsmPiece<'t>> {
        support::children(self.syntax)
    }

    #[inline]
    pub fn template(self) -> AstChildren<'t, Expr<'t>> {
        support::children(self.syntax)
    }

    #[inline]
    pub fn pound_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::POUND)
    }

    #[inline]
    pub fn l_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_PAREN)
    }

    #[inline]
    pub fn comma_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::COMMA)
    }

    #[inline]
    pub fn asm_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::ASM_KW)
    }

    #[inline]
    pub fn builtin_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::BUILTIN_KW)
    }

    #[inline]
    pub fn global_asm_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::GLOBAL_ASM_KW)
    }

    #[inline]
    pub fn naked_asm_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::NAKED_ASM_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct AsmLabel<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for AsmLabel<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::AsmLabel {
    type Of<'t> = AsmLabel<'t>;
}

impl<'t> AstNode<'t> for AsmLabel<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> AsmLabel<'t> {
    #[inline]
    pub fn block_expr(self) -> Option<BlockExpr<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn label_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::LABEL_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct AsmOperandExpr<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for AsmOperandExpr<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::AsmOperandExpr {
    type Of<'t> = AsmOperandExpr<'t>;
}

impl<'t> AstNode<'t> for AsmOperandExpr<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> AsmOperandExpr<'t> {
    #[inline]
    pub fn in_expr(self) -> Option<Expr<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn out_expr(self) -> Option<Expr<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn fat_arrow_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::FAT_ARROW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct AsmOperandNamed<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for AsmOperandNamed<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::AsmOperandNamed {
    type Of<'t> = AsmOperandNamed<'t>;
}

impl<'t> ast::HasAttrs<'t> for AsmOperandNamed<'t> {}
impl<'t> ast::HasName<'t> for AsmOperandNamed<'t> {}

impl<'t> AstNode<'t> for AsmOperandNamed<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> AsmOperandNamed<'t> {
    #[inline]
    pub fn asm_operand(self) -> Option<AsmOperand<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn eq_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::EQ)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct AsmOption<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for AsmOption<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::AsmOption {
    type Of<'t> = AsmOption<'t>;
}

impl<'t> AstNode<'t> for AsmOption<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> AsmOption<'t> {
    #[inline]
    pub fn att_syntax_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::ATT_SYNTAX_KW)
    }

    #[inline]
    pub fn may_unwind_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::MAY_UNWIND_KW)
    }

    #[inline]
    pub fn nomem_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::NOMEM_KW)
    }

    #[inline]
    pub fn noreturn_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::NORETURN_KW)
    }

    #[inline]
    pub fn nostack_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::NOSTACK_KW)
    }

    #[inline]
    pub fn preserves_flags_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::PRESERVES_FLAGS_KW)
    }

    #[inline]
    pub fn pure_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::PURE_KW)
    }

    #[inline]
    pub fn raw_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::RAW_KW)
    }

    #[inline]
    pub fn readonly_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::READONLY_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct AsmOptions<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for AsmOptions<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::AsmOptions {
    type Of<'t> = AsmOptions<'t>;
}

impl<'t> ast::HasAttrs<'t> for AsmOptions<'t> {}

impl<'t> AstNode<'t> for AsmOptions<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> AsmOptions<'t> {
    #[inline]
    pub fn asm_options(self) -> AstChildren<'t, AsmOption<'t>> {
        support::children(self.syntax)
    }

    #[inline]
    pub fn l_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_PAREN)
    }

    #[inline]
    pub fn comma_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::COMMA)
    }

    #[inline]
    pub fn options_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::OPTIONS_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct AsmRegOperand<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for AsmRegOperand<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::AsmRegOperand {
    type Of<'t> = AsmRegOperand<'t>;
}

impl<'t> AstNode<'t> for AsmRegOperand<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> AsmRegOperand<'t> {
    #[inline]
    pub fn asm_dir_spec(self) -> Option<AsmDirSpec<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn asm_operand_expr(self) -> Option<AsmOperandExpr<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn asm_reg_spec(self) -> Option<AsmRegSpec<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn l_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_PAREN)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct AsmRegSpec<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for AsmRegSpec<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::AsmRegSpec {
    type Of<'t> = AsmRegSpec<'t>;
}

impl<'t> AstNode<'t> for AsmRegSpec<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> AsmRegSpec<'t> {
    #[inline]
    pub fn name_ref(self) -> Option<NameRef<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn string_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::STRING)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct AsmSym<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for AsmSym<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::AsmSym {
    type Of<'t> = AsmSym<'t>;
}

impl<'t> AstNode<'t> for AsmSym<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> AsmSym<'t> {
    #[inline]
    pub fn path(self) -> Option<Path<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn sym_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::SYM_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct AssocItemList<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for AssocItemList<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::AssocItemList {
    type Of<'t> = AssocItemList<'t>;
}

impl<'t> ast::HasAttrs<'t> for AssocItemList<'t> {}

impl<'t> AstNode<'t> for AssocItemList<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> AssocItemList<'t> {
    #[inline]
    pub fn assoc_items(self) -> AstChildren<'t, AssocItem<'t>> {
        support::children(self.syntax)
    }

    #[inline]
    pub fn l_curly_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_CURLY)
    }

    #[inline]
    pub fn r_curly_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_CURLY)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct AssocTypeArg<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for AssocTypeArg<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::AssocTypeArg {
    type Of<'t> = AssocTypeArg<'t>;
}

impl<'t> ast::HasGenericArgs<'t> for AssocTypeArg<'t> {}
impl<'t> ast::HasTypeBounds<'t> for AssocTypeArg<'t> {}

impl<'t> AstNode<'t> for AssocTypeArg<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> AssocTypeArg<'t> {
    #[inline]
    pub fn const_arg(self) -> Option<ConstArg<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn name_ref(self) -> Option<NameRef<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn param_list(self) -> Option<ParamList<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn ret_type(self) -> Option<RetType<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn return_type_syntax(self) -> Option<ReturnTypeSyntax<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn ty(self) -> Option<Type<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn eq_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::EQ)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct Attr<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for Attr<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::Attr {
    type Of<'t> = Attr<'t>;
}

impl<'t> AstNode<'t> for Attr<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> Attr<'t> {
    #[inline]
    pub fn meta(self) -> Option<Meta<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn excl_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::BANG)
    }

    #[inline]
    pub fn pound_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::POUND)
    }

    #[inline]
    pub fn l_brack_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_BRACK)
    }

    #[inline]
    pub fn r_brack_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_BRACK)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct AwaitExpr<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for AwaitExpr<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::AwaitExpr {
    type Of<'t> = AwaitExpr<'t>;
}

impl<'t> ast::HasAttrs<'t> for AwaitExpr<'t> {}

impl<'t> AstNode<'t> for AwaitExpr<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> AwaitExpr<'t> {
    #[inline]
    pub fn expr(self) -> Option<Expr<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn dot_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::DOT)
    }

    #[inline]
    pub fn await_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::AWAIT_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct BecomeExpr<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for BecomeExpr<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::BecomeExpr {
    type Of<'t> = BecomeExpr<'t>;
}

impl<'t> ast::HasAttrs<'t> for BecomeExpr<'t> {}

impl<'t> AstNode<'t> for BecomeExpr<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> BecomeExpr<'t> {
    #[inline]
    pub fn expr(self) -> Option<Expr<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn become_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::BECOME_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct BinExpr<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for BinExpr<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::BinExpr {
    type Of<'t> = BinExpr<'t>;
}

impl<'t> ast::HasAttrs<'t> for BinExpr<'t> {}

impl<'t> AstNode<'t> for BinExpr<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct BlockExpr<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for BlockExpr<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::BlockExpr {
    type Of<'t> = BlockExpr<'t>;
}

impl<'t> ast::HasAttrs<'t> for BlockExpr<'t> {}

impl<'t> AstNode<'t> for BlockExpr<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> BlockExpr<'t> {
    #[inline]
    pub fn label(self) -> Option<Label<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn stmt_list(self) -> Option<StmtList<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn try_block_modifier(self) -> Option<TryBlockModifier<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn async_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::ASYNC_KW)
    }

    #[inline]
    pub fn const_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::CONST_KW)
    }

    #[inline]
    pub fn gen_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::GEN_KW)
    }

    #[inline]
    pub fn ghost_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::GHOST_KW)
    }

    #[inline]
    pub fn move_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::MOVE_KW)
    }

    #[inline]
    pub fn proof_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::PROOF_KW)
    }

    #[inline]
    pub fn unsafe_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::UNSAFE_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct BoxPat<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for BoxPat<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::BoxPat {
    type Of<'t> = BoxPat<'t>;
}

impl<'t> AstNode<'t> for BoxPat<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> BoxPat<'t> {
    #[inline]
    pub fn pat(self) -> Option<Pat<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn box_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::BOX_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct BreakExpr<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for BreakExpr<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::BreakExpr {
    type Of<'t> = BreakExpr<'t>;
}

impl<'t> ast::HasAttrs<'t> for BreakExpr<'t> {}

impl<'t> AstNode<'t> for BreakExpr<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> BreakExpr<'t> {
    #[inline]
    pub fn expr(self) -> Option<Expr<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn lifetime(self) -> Option<Lifetime<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn break_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::BREAK_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct CallExpr<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for CallExpr<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::CallExpr {
    type Of<'t> = CallExpr<'t>;
}

impl<'t> ast::HasArgList<'t> for CallExpr<'t> {}
impl<'t> ast::HasAttrs<'t> for CallExpr<'t> {}

impl<'t> AstNode<'t> for CallExpr<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> CallExpr<'t> {
    #[inline]
    pub fn expr(self) -> Option<Expr<'t>> {
        support::child(self.syntax)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct CastExpr<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for CastExpr<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::CastExpr {
    type Of<'t> = CastExpr<'t>;
}

impl<'t> ast::HasAttrs<'t> for CastExpr<'t> {}

impl<'t> AstNode<'t> for CastExpr<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> CastExpr<'t> {
    #[inline]
    pub fn expr(self) -> Option<Expr<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn ty(self) -> Option<Type<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn as_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::AS_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct CfgAtom<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for CfgAtom<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::CfgAtom {
    type Of<'t> = CfgAtom<'t>;
}

impl<'t> AstNode<'t> for CfgAtom<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> CfgAtom<'t> {
    #[inline]
    pub fn literal(self) -> Option<Literal<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn eq_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::EQ)
    }

    #[inline]
    pub fn false_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::FALSE_KW)
    }

    #[inline]
    pub fn ident_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::IDENT)
    }

    #[inline]
    pub fn string_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::STRING)
    }

    #[inline]
    pub fn true_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::TRUE_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct CfgAttrMeta<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for CfgAttrMeta<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::CfgAttrMeta {
    type Of<'t> = CfgAttrMeta<'t>;
}

impl<'t> AstNode<'t> for CfgAttrMeta<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> CfgAttrMeta<'t> {
    #[inline]
    pub fn cfg_predicate(self) -> Option<CfgPredicate<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn metas(self) -> AstChildren<'t, Meta<'t>> {
        support::children(self.syntax)
    }

    #[inline]
    pub fn l_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_PAREN)
    }

    #[inline]
    pub fn comma_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::COMMA)
    }

    #[inline]
    pub fn cfg_attr_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::CFG_ATTR_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct CfgComposite<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for CfgComposite<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::CfgComposite {
    type Of<'t> = CfgComposite<'t>;
}

impl<'t> AstNode<'t> for CfgComposite<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> CfgComposite<'t> {
    #[inline]
    pub fn cfg_predicates(self) -> AstChildren<'t, CfgPredicate<'t>> {
        support::children(self.syntax)
    }

    #[inline]
    pub fn l_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_PAREN)
    }

    #[inline]
    pub fn keyword(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::IDENT)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct CfgMeta<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for CfgMeta<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::CfgMeta {
    type Of<'t> = CfgMeta<'t>;
}

impl<'t> AstNode<'t> for CfgMeta<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> CfgMeta<'t> {
    #[inline]
    pub fn cfg_predicate(self) -> Option<CfgPredicate<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn l_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_PAREN)
    }

    #[inline]
    pub fn comma_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::COMMA)
    }

    #[inline]
    pub fn cfg_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::CFG_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct CfgPredExpr<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for CfgPredExpr<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::CfgPredExpr {
    type Of<'t> = CfgPredExpr<'t>;
}

impl<'t> AstNode<'t> for CfgPredExpr<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> CfgPredExpr<'t> {
    #[inline]
    pub fn cfg_predicate(self) -> Option<CfgPredicate<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn pound_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::POUND)
    }

    #[inline]
    pub fn l_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_PAREN)
    }

    #[inline]
    pub fn comma_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::COMMA)
    }

    #[inline]
    pub fn builtin_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::BUILTIN_KW)
    }

    #[inline]
    pub fn cfg_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::CFG_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct CfgPredPat<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for CfgPredPat<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::CfgPredPat {
    type Of<'t> = CfgPredPat<'t>;
}

impl<'t> AstNode<'t> for CfgPredPat<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> CfgPredPat<'t> {
    #[inline]
    pub fn cfg_predicate(self) -> Option<CfgPredicate<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn pound_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::POUND)
    }

    #[inline]
    pub fn l_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_PAREN)
    }

    #[inline]
    pub fn comma_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::COMMA)
    }

    #[inline]
    pub fn builtin_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::BUILTIN_KW)
    }

    #[inline]
    pub fn cfg_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::CFG_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct ClosureExpr<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for ClosureExpr<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::ClosureExpr {
    type Of<'t> = ClosureExpr<'t>;
}

impl<'t> ast::HasAttrs<'t> for ClosureExpr<'t> {}

impl<'t> AstNode<'t> for ClosureExpr<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> ClosureExpr<'t> {
    #[inline]
    pub fn effect_row(self) -> Option<EffectRow<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn for_binder(self) -> Option<ForBinder<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn param_list(self) -> Option<ParamList<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn ret_type(self) -> Option<RetType<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn async_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::ASYNC_KW)
    }

    #[inline]
    pub fn const_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::CONST_KW)
    }

    #[inline]
    pub fn gen_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::GEN_KW)
    }

    #[inline]
    pub fn move_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::MOVE_KW)
    }

    #[inline]
    pub fn static_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::STATIC_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct Const<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for Const<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::Const {
    type Of<'t> = Const<'t>;
}

impl<'t> ast::HasAttrs<'t> for Const<'t> {}
impl<'t> ast::HasGenericParams<'t> for Const<'t> {}
impl<'t> ast::HasName<'t> for Const<'t> {}
impl<'t> ast::HasVisibility<'t> for Const<'t> {}

impl<'t> AstNode<'t> for Const<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> Const<'t> {
    #[inline]
    pub fn ty(self) -> Option<Type<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn colon_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::COLON)
    }

    #[inline]
    pub fn semicolon_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::SEMICOLON)
    }

    #[inline]
    pub fn eq_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::EQ)
    }

    #[inline]
    pub fn underscore_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::UNDERSCORE)
    }

    #[inline]
    pub fn const_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::CONST_KW)
    }

    #[inline]
    pub fn default_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::DEFAULT_KW)
    }

    #[inline]
    pub fn type_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::TYPE_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct ConstArg<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for ConstArg<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::ConstArg {
    type Of<'t> = ConstArg<'t>;
}

impl<'t> AstNode<'t> for ConstArg<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> ConstArg<'t> {
    #[inline]
    pub fn expr(self) -> Option<Expr<'t>> {
        support::child(self.syntax)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct ConstBlockPat<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for ConstBlockPat<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::ConstBlockPat {
    type Of<'t> = ConstBlockPat<'t>;
}

impl<'t> AstNode<'t> for ConstBlockPat<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> ConstBlockPat<'t> {
    #[inline]
    pub fn block_expr(self) -> Option<BlockExpr<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn const_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::CONST_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct ConstParam<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for ConstParam<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::ConstParam {
    type Of<'t> = ConstParam<'t>;
}

impl<'t> ast::HasAttrs<'t> for ConstParam<'t> {}
impl<'t> ast::HasName<'t> for ConstParam<'t> {}

impl<'t> AstNode<'t> for ConstParam<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> ConstParam<'t> {
    #[inline]
    pub fn default_val(self) -> Option<ConstArg<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn ty(self) -> Option<Type<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn colon_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::COLON)
    }

    #[inline]
    pub fn eq_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::EQ)
    }

    #[inline]
    pub fn const_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::CONST_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct ContinueExpr<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for ContinueExpr<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::ContinueExpr {
    type Of<'t> = ContinueExpr<'t>;
}

impl<'t> ast::HasAttrs<'t> for ContinueExpr<'t> {}

impl<'t> AstNode<'t> for ContinueExpr<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> ContinueExpr<'t> {
    #[inline]
    pub fn lifetime(self) -> Option<Lifetime<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn continue_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::CONTINUE_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct DerefPat<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for DerefPat<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::DerefPat {
    type Of<'t> = DerefPat<'t>;
}

impl<'t> AstNode<'t> for DerefPat<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> DerefPat<'t> {
    #[inline]
    pub fn pat(self) -> Option<Pat<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn pound_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::POUND)
    }

    #[inline]
    pub fn l_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_PAREN)
    }

    #[inline]
    pub fn builtin_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::BUILTIN_KW)
    }

    #[inline]
    pub fn deref_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::DEREF_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct DocComment<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for DocComment<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::DocComment {
    type Of<'t> = DocComment<'t>;
}

impl<'t> AstNode<'t> for DocComment<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> DocComment<'t> {
    #[inline]
    pub fn inner_doc_comment_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::INNER_DOC_COMMENT)
    }

    #[inline]
    pub fn outer_doc_comment_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::OUTER_DOC_COMMENT)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct DynTraitType<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for DynTraitType<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::DynTraitType {
    type Of<'t> = DynTraitType<'t>;
}

impl<'t> AstNode<'t> for DynTraitType<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> DynTraitType<'t> {
    #[inline]
    pub fn type_bound_list(self) -> Option<TypeBoundList<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn dyn_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::DYN_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct EffectRow<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for EffectRow<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::EffectRow {
    type Of<'t> = EffectRow<'t>;
}

impl<'t> AstNode<'t> for EffectRow<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> EffectRow<'t> {
    #[inline]
    pub fn slash_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::SLASH)
    }

    #[inline]
    pub fn excl_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::BANG)
    }

    #[inline]
    pub fn l_curly_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_CURLY)
    }

    #[inline]
    pub fn r_curly_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_CURLY)
    }

    #[inline]
    pub fn pipe_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::PIPE)
    }

    #[inline]
    pub fn dotdot_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::DOT2)
    }

    /// Direct names in source order, including any row variable.
    #[inline]
    pub fn effects(self) -> AstChildren<'t, NameRef<'t>> {
        support::children(self.syntax)
    }

    #[inline]
    pub fn is_slash(self) -> bool {
        self.slash_token().is_some()
    }

    #[inline]
    pub fn is_braced(self) -> bool {
        self.l_curly_token().is_some()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct Enum<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for Enum<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::Enum {
    type Of<'t> = Enum<'t>;
}

impl<'t> ast::HasAttrs<'t> for Enum<'t> {}
impl<'t> ast::HasGenericParams<'t> for Enum<'t> {}
impl<'t> ast::HasName<'t> for Enum<'t> {}
impl<'t> ast::HasVisibility<'t> for Enum<'t> {}

impl<'t> AstNode<'t> for Enum<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> Enum<'t> {
    #[inline]
    pub fn variant_list(self) -> Option<VariantList<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn enum_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::ENUM_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct ExprStmt<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for ExprStmt<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::ExprStmt {
    type Of<'t> = ExprStmt<'t>;
}

impl<'t> AstNode<'t> for ExprStmt<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> ExprStmt<'t> {
    #[inline]
    pub fn expr(self) -> Option<Expr<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn semicolon_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::SEMICOLON)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct ExternBlock<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for ExternBlock<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::ExternBlock {
    type Of<'t> = ExternBlock<'t>;
}

impl<'t> ast::HasAttrs<'t> for ExternBlock<'t> {}

impl<'t> AstNode<'t> for ExternBlock<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> ExternBlock<'t> {
    #[inline]
    pub fn abi(self) -> Option<Abi<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn extern_item_list(self) -> Option<ExternItemList<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn unsafe_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::UNSAFE_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct ExternCrate<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for ExternCrate<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::ExternCrate {
    type Of<'t> = ExternCrate<'t>;
}

impl<'t> ast::HasAttrs<'t> for ExternCrate<'t> {}
impl<'t> ast::HasVisibility<'t> for ExternCrate<'t> {}

impl<'t> AstNode<'t> for ExternCrate<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> ExternCrate<'t> {
    #[inline]
    pub fn name_ref(self) -> Option<NameRef<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn rename(self) -> Option<Rename<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn semicolon_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::SEMICOLON)
    }

    #[inline]
    pub fn crate_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::CRATE_KW)
    }

    #[inline]
    pub fn extern_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::EXTERN_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct ExternItemList<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for ExternItemList<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::ExternItemList {
    type Of<'t> = ExternItemList<'t>;
}

impl<'t> ast::HasAttrs<'t> for ExternItemList<'t> {}

impl<'t> AstNode<'t> for ExternItemList<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> ExternItemList<'t> {
    #[inline]
    pub fn extern_items(self) -> AstChildren<'t, ExternItem<'t>> {
        support::children(self.syntax)
    }

    #[inline]
    pub fn l_curly_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_CURLY)
    }

    #[inline]
    pub fn r_curly_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_CURLY)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct FieldExpr<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for FieldExpr<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::FieldExpr {
    type Of<'t> = FieldExpr<'t>;
}

impl<'t> ast::HasAttrs<'t> for FieldExpr<'t> {}

impl<'t> AstNode<'t> for FieldExpr<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> FieldExpr<'t> {
    #[inline]
    pub fn expr(self) -> Option<Expr<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn name_ref(self) -> Option<NameRef<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn dot_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::DOT)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct Fn<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for Fn<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::Fn {
    type Of<'t> = Fn<'t>;
}

impl<'t> ast::HasAttrs<'t> for Fn<'t> {}
impl<'t> ast::HasGenericParams<'t> for Fn<'t> {}
impl<'t> ast::HasName<'t> for Fn<'t> {}
impl<'t> ast::HasVisibility<'t> for Fn<'t> {}

impl<'t> AstNode<'t> for Fn<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> Fn<'t> {
    #[inline]
    pub fn effect_row(self) -> Option<EffectRow<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn abi(self) -> Option<Abi<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn param_list(self) -> Option<ParamList<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn ret_type(self) -> Option<RetType<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn spec_clauses(self) -> AstChildren<'t, SpecClause<'t>> {
        support::children(self.syntax)
    }

    #[inline]
    pub fn semicolon_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::SEMICOLON)
    }

    #[inline]
    pub fn async_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::ASYNC_KW)
    }

    #[inline]
    pub fn comptime_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::COMPTIME_KW)
    }

    #[inline]
    pub fn const_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::CONST_KW)
    }

    #[inline]
    pub fn default_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::DEFAULT_KW)
    }

    #[inline]
    pub fn fn_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::FN_KW)
    }

    #[inline]
    pub fn gen_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::GEN_KW)
    }

    #[inline]
    pub fn ghost_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::GHOST_KW)
    }

    #[inline]
    pub fn proof_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::PROOF_KW)
    }

    #[inline]
    pub fn safe_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::SAFE_KW)
    }

    #[inline]
    pub fn spec_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::SPEC_KW)
    }

    #[inline]
    pub fn unsafe_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::UNSAFE_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct FnPtrType<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for FnPtrType<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::FnPtrType {
    type Of<'t> = FnPtrType<'t>;
}

impl<'t> AstNode<'t> for FnPtrType<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> FnPtrType<'t> {
    #[inline]
    pub fn effect_row(self) -> Option<EffectRow<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn abi(self) -> Option<Abi<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn param_list(self) -> Option<ParamList<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn ret_type(self) -> Option<RetType<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn async_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::ASYNC_KW)
    }

    #[inline]
    pub fn comptime_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::COMPTIME_KW)
    }

    #[inline]
    pub fn const_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::CONST_KW)
    }

    #[inline]
    pub fn fn_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::FN_KW)
    }

    #[inline]
    pub fn unsafe_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::UNSAFE_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct ForBinder<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for ForBinder<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::ForBinder {
    type Of<'t> = ForBinder<'t>;
}

impl<'t> AstNode<'t> for ForBinder<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> ForBinder<'t> {
    #[inline]
    pub fn generic_param_list(self) -> Option<GenericParamList<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn for_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::FOR_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct ForExpr<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for ForExpr<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::ForExpr {
    type Of<'t> = ForExpr<'t>;
}

impl<'t> ast::HasAttrs<'t> for ForExpr<'t> {}

impl<'t> AstNode<'t> for ForExpr<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> ForExpr<'t> {
    #[inline]
    pub fn pat(self) -> Option<Pat<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn const_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::CONST_KW)
    }

    #[inline]
    pub fn for_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::FOR_KW)
    }

    #[inline]
    pub fn in_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::IN_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct ForType<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for ForType<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::ForType {
    type Of<'t> = ForType<'t>;
}

impl<'t> AstNode<'t> for ForType<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> ForType<'t> {
    #[inline]
    pub fn for_binder(self) -> Option<ForBinder<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn ty(self) -> Option<Type<'t>> {
        support::child(self.syntax)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct FormatArgsArg<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for FormatArgsArg<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::FormatArgsArg {
    type Of<'t> = FormatArgsArg<'t>;
}

impl<'t> ast::HasName<'t> for FormatArgsArg<'t> {}

impl<'t> AstNode<'t> for FormatArgsArg<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> FormatArgsArg<'t> {
    #[inline]
    pub fn expr(self) -> Option<Expr<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn eq_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::EQ)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct FormatArgsExpr<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for FormatArgsExpr<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::FormatArgsExpr {
    type Of<'t> = FormatArgsExpr<'t>;
}

impl<'t> ast::HasAttrs<'t> for FormatArgsExpr<'t> {}

impl<'t> AstNode<'t> for FormatArgsExpr<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> FormatArgsExpr<'t> {
    #[inline]
    pub fn template(self) -> Option<Expr<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn pound_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::POUND)
    }

    #[inline]
    pub fn l_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_PAREN)
    }

    #[inline]
    pub fn comma_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::COMMA)
    }

    #[inline]
    pub fn builtin_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::BUILTIN_KW)
    }

    #[inline]
    pub fn format_args_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::FORMAT_ARGS_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct GenericArgList<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for GenericArgList<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::GenericArgList {
    type Of<'t> = GenericArgList<'t>;
}

impl<'t> AstNode<'t> for GenericArgList<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> GenericArgList<'t> {
    #[inline]
    pub fn generic_args(self) -> AstChildren<'t, GenericArg<'t>> {
        support::children(self.syntax)
    }

    #[inline]
    pub fn coloncolon_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::COLON2)
    }

    #[inline]
    pub fn l_angle_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_ANGLE)
    }

    #[inline]
    pub fn r_angle_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_ANGLE)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct GenericParamList<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for GenericParamList<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::GenericParamList {
    type Of<'t> = GenericParamList<'t>;
}

impl<'t> AstNode<'t> for GenericParamList<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> GenericParamList<'t> {
    #[inline]
    pub fn generic_params(self) -> AstChildren<'t, GenericParam<'t>> {
        support::children(self.syntax)
    }

    #[inline]
    pub fn l_angle_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_ANGLE)
    }

    #[inline]
    pub fn r_angle_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_ANGLE)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct GuardPat<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for GuardPat<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::GuardPat {
    type Of<'t> = GuardPat<'t>;
}

impl<'t> AstNode<'t> for GuardPat<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> GuardPat<'t> {
    #[inline]
    pub fn guard(self) -> Option<MatchGuard<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn pat(self) -> Option<Pat<'t>> {
        support::child(self.syntax)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct IdentPat<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for IdentPat<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::IdentPat {
    type Of<'t> = IdentPat<'t>;
}

impl<'t> ast::HasAttrs<'t> for IdentPat<'t> {}
impl<'t> ast::HasName<'t> for IdentPat<'t> {}

impl<'t> AstNode<'t> for IdentPat<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> IdentPat<'t> {
    #[inline]
    pub fn pat(self) -> Option<Pat<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn at_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::AT)
    }

    #[inline]
    pub fn mut_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::MUT_KW)
    }

    #[inline]
    pub fn ref_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::REF_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct IfExpr<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for IfExpr<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::IfExpr {
    type Of<'t> = IfExpr<'t>;
}

impl<'t> ast::HasAttrs<'t> for IfExpr<'t> {}

impl<'t> AstNode<'t> for IfExpr<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> IfExpr<'t> {
    #[inline]
    pub fn else_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::ELSE_KW)
    }

    #[inline]
    pub fn if_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::IF_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct Impl<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for Impl<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::Impl {
    type Of<'t> = Impl<'t>;
}

impl<'t> ast::HasAttrs<'t> for Impl<'t> {}
impl<'t> ast::HasGenericParams<'t> for Impl<'t> {}
impl<'t> ast::HasVisibility<'t> for Impl<'t> {}

impl<'t> AstNode<'t> for Impl<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> Impl<'t> {
    #[inline]
    pub fn assoc_item_list(self) -> Option<AssocItemList<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn excl_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::BANG)
    }

    #[inline]
    pub fn const_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::CONST_KW)
    }

    #[inline]
    pub fn default_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::DEFAULT_KW)
    }

    #[inline]
    pub fn for_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::FOR_KW)
    }

    #[inline]
    pub fn impl_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::IMPL_KW)
    }

    #[inline]
    pub fn unsafe_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::UNSAFE_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct ImplRestriction<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for ImplRestriction<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::ImplRestriction {
    type Of<'t> = ImplRestriction<'t>;
}

impl<'t> AstNode<'t> for ImplRestriction<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> ImplRestriction<'t> {
    #[inline]
    pub fn visibility_inner(self) -> Option<VisibilityInner<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn impl_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::IMPL_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct ImplTraitType<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for ImplTraitType<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::ImplTraitType {
    type Of<'t> = ImplTraitType<'t>;
}

impl<'t> AstNode<'t> for ImplTraitType<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> ImplTraitType<'t> {
    #[inline]
    pub fn type_bound_list(self) -> Option<TypeBoundList<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn impl_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::IMPL_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct IncludeBytesExpr<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for IncludeBytesExpr<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::IncludeBytesExpr {
    type Of<'t> = IncludeBytesExpr<'t>;
}

impl<'t> AstNode<'t> for IncludeBytesExpr<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> IncludeBytesExpr<'t> {
    #[inline]
    pub fn pound_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::POUND)
    }

    #[inline]
    pub fn builtin_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::BUILTIN_KW)
    }

    #[inline]
    pub fn include_bytes_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::INCLUDE_BYTES_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct IndexExpr<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for IndexExpr<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::IndexExpr {
    type Of<'t> = IndexExpr<'t>;
}

impl<'t> ast::HasAttrs<'t> for IndexExpr<'t> {}

impl<'t> AstNode<'t> for IndexExpr<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> IndexExpr<'t> {
    #[inline]
    pub fn dot_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::DOT)
    }

    #[inline]
    pub fn l_brack_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_BRACK)
    }

    #[inline]
    pub fn r_brack_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_BRACK)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct InferType<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for InferType<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::InferType {
    type Of<'t> = InferType<'t>;
}

impl<'t> AstNode<'t> for InferType<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> InferType<'t> {
    #[inline]
    pub fn underscore_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::UNDERSCORE)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct ItemList<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for ItemList<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::ItemList {
    type Of<'t> = ItemList<'t>;
}

impl<'t> ast::HasAttrs<'t> for ItemList<'t> {}
impl<'t> ast::HasModuleItem<'t> for ItemList<'t> {}

impl<'t> AstNode<'t> for ItemList<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> ItemList<'t> {
    #[inline]
    pub fn l_curly_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_CURLY)
    }

    #[inline]
    pub fn r_curly_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_CURLY)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct KeyValueMeta<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for KeyValueMeta<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::KeyValueMeta {
    type Of<'t> = KeyValueMeta<'t>;
}

impl<'t> AstNode<'t> for KeyValueMeta<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> KeyValueMeta<'t> {
    #[inline]
    pub fn expr(self) -> Option<Expr<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn path(self) -> Option<Path<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn eq_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::EQ)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct Label<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for Label<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::Label {
    type Of<'t> = Label<'t>;
}

impl<'t> AstNode<'t> for Label<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> Label<'t> {
    #[inline]
    pub fn lifetime(self) -> Option<Lifetime<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn colon_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::COLON)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct LetElse<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for LetElse<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::LetElse {
    type Of<'t> = LetElse<'t>;
}

impl<'t> AstNode<'t> for LetElse<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> LetElse<'t> {
    #[inline]
    pub fn block_expr(self) -> Option<BlockExpr<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn else_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::ELSE_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct LetExpr<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for LetExpr<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::LetExpr {
    type Of<'t> = LetExpr<'t>;
}

impl<'t> ast::HasAttrs<'t> for LetExpr<'t> {}

impl<'t> AstNode<'t> for LetExpr<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> LetExpr<'t> {
    #[inline]
    pub fn expr(self) -> Option<Expr<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn pat(self) -> Option<Pat<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn eq_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::EQ)
    }

    #[inline]
    pub fn let_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::LET_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct LetStmt<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for LetStmt<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::LetStmt {
    type Of<'t> = LetStmt<'t>;
}

impl<'t> ast::HasAttrs<'t> for LetStmt<'t> {}

impl<'t> AstNode<'t> for LetStmt<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> LetStmt<'t> {
    #[inline]
    pub fn initializer(self) -> Option<Expr<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn let_else(self) -> Option<LetElse<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn pat(self) -> Option<Pat<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn ty(self) -> Option<Type<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn colon_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::COLON)
    }

    #[inline]
    pub fn semicolon_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::SEMICOLON)
    }

    #[inline]
    pub fn eq_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::EQ)
    }

    #[inline]
    pub fn ghost_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::GHOST_KW)
    }

    #[inline]
    pub fn let_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::LET_KW)
    }

    #[inline]
    pub fn super_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::SUPER_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct Lifetime<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for Lifetime<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::Lifetime {
    type Of<'t> = Lifetime<'t>;
}

impl<'t> AstNode<'t> for Lifetime<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> Lifetime<'t> {
    #[inline]
    pub fn lifetime_ident_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::LIFETIME_IDENT)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct LifetimeArg<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for LifetimeArg<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::LifetimeArg {
    type Of<'t> = LifetimeArg<'t>;
}

impl<'t> AstNode<'t> for LifetimeArg<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> LifetimeArg<'t> {
    #[inline]
    pub fn lifetime(self) -> Option<Lifetime<'t>> {
        support::child(self.syntax)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct LifetimeParam<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for LifetimeParam<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::LifetimeParam {
    type Of<'t> = LifetimeParam<'t>;
}

impl<'t> ast::HasAttrs<'t> for LifetimeParam<'t> {}
impl<'t> ast::HasTypeBounds<'t> for LifetimeParam<'t> {}

impl<'t> AstNode<'t> for LifetimeParam<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> LifetimeParam<'t> {
    #[inline]
    pub fn lifetime(self) -> Option<Lifetime<'t>> {
        support::child(self.syntax)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct Literal<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for Literal<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::Literal {
    type Of<'t> = Literal<'t>;
}

impl<'t> ast::HasAttrs<'t> for Literal<'t> {}

impl<'t> AstNode<'t> for Literal<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct LiteralPat<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for LiteralPat<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::LiteralPat {
    type Of<'t> = LiteralPat<'t>;
}

impl<'t> AstNode<'t> for LiteralPat<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> LiteralPat<'t> {
    #[inline]
    pub fn literal(self) -> Option<Literal<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn minus_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::MINUS)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct LoopExpr<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for LoopExpr<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::LoopExpr {
    type Of<'t> = LoopExpr<'t>;
}

impl<'t> ast::HasAttrs<'t> for LoopExpr<'t> {}
impl<'t> ast::HasLoopBody<'t> for LoopExpr<'t> {}

impl<'t> AstNode<'t> for LoopExpr<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> LoopExpr<'t> {
    #[inline]
    pub fn spec_clauses(self) -> AstChildren<'t, SpecClause<'t>> {
        support::children(self.syntax)
    }

    #[inline]
    pub fn loop_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::LOOP_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct MacroCall<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for MacroCall<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::MacroCall {
    type Of<'t> = MacroCall<'t>;
}

impl<'t> ast::HasAttrs<'t> for MacroCall<'t> {}

impl<'t> AstNode<'t> for MacroCall<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> MacroCall<'t> {
    #[inline]
    pub fn path(self) -> Option<Path<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn token_tree(self) -> Option<TokenTree<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn excl_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::BANG)
    }

    #[inline]
    pub fn semicolon_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::SEMICOLON)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct MacroDef<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for MacroDef<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::MacroDef {
    type Of<'t> = MacroDef<'t>;
}

impl<'t> ast::HasAttrs<'t> for MacroDef<'t> {}
impl<'t> ast::HasName<'t> for MacroDef<'t> {}
impl<'t> ast::HasVisibility<'t> for MacroDef<'t> {}

impl<'t> AstNode<'t> for MacroDef<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> MacroDef<'t> {
    #[inline]
    pub fn macro_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::MACRO_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct MacroExpr<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for MacroExpr<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::MacroExpr {
    type Of<'t> = MacroExpr<'t>;
}

impl<'t> AstNode<'t> for MacroExpr<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> MacroExpr<'t> {
    #[inline]
    pub fn macro_call(self) -> Option<MacroCall<'t>> {
        support::child(self.syntax)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct MacroItems<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for MacroItems<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::MacroItems {
    type Of<'t> = MacroItems<'t>;
}

impl<'t> ast::HasModuleItem<'t> for MacroItems<'t> {}

impl<'t> AstNode<'t> for MacroItems<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct MacroPat<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for MacroPat<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::MacroPat {
    type Of<'t> = MacroPat<'t>;
}

impl<'t> AstNode<'t> for MacroPat<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> MacroPat<'t> {
    #[inline]
    pub fn macro_call(self) -> Option<MacroCall<'t>> {
        support::child(self.syntax)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct MacroRules<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for MacroRules<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::MacroRules {
    type Of<'t> = MacroRules<'t>;
}

impl<'t> ast::HasAttrs<'t> for MacroRules<'t> {}
impl<'t> ast::HasName<'t> for MacroRules<'t> {}
impl<'t> ast::HasVisibility<'t> for MacroRules<'t> {}

impl<'t> AstNode<'t> for MacroRules<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> MacroRules<'t> {
    #[inline]
    pub fn token_tree(self) -> Option<TokenTree<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn excl_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::BANG)
    }

    #[inline]
    pub fn macro_rules_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::MACRO_RULES_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct MacroStmts<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for MacroStmts<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::MacroStmts {
    type Of<'t> = MacroStmts<'t>;
}

impl<'t> AstNode<'t> for MacroStmts<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> MacroStmts<'t> {
    #[inline]
    pub fn expr(self) -> Option<Expr<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn statements(self) -> AstChildren<'t, Stmt<'t>> {
        support::children(self.syntax)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct MacroType<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for MacroType<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::MacroType {
    type Of<'t> = MacroType<'t>;
}

impl<'t> AstNode<'t> for MacroType<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> MacroType<'t> {
    #[inline]
    pub fn macro_call(self) -> Option<MacroCall<'t>> {
        support::child(self.syntax)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct MatchArm<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for MatchArm<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::MatchArm {
    type Of<'t> = MatchArm<'t>;
}

impl<'t> ast::HasAttrs<'t> for MatchArm<'t> {}

impl<'t> AstNode<'t> for MatchArm<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> MatchArm<'t> {
    #[inline]
    pub fn expr(self) -> Option<Expr<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn guard(self) -> Option<MatchGuard<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn pat(self) -> Option<Pat<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn comma_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::COMMA)
    }

    #[inline]
    pub fn fat_arrow_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::FAT_ARROW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct MatchArmList<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for MatchArmList<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::MatchArmList {
    type Of<'t> = MatchArmList<'t>;
}

impl<'t> ast::HasAttrs<'t> for MatchArmList<'t> {}

impl<'t> AstNode<'t> for MatchArmList<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> MatchArmList<'t> {
    #[inline]
    pub fn arms(self) -> AstChildren<'t, MatchArm<'t>> {
        support::children(self.syntax)
    }

    #[inline]
    pub fn l_curly_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_CURLY)
    }

    #[inline]
    pub fn r_curly_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_CURLY)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct MatchExpr<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for MatchExpr<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::MatchExpr {
    type Of<'t> = MatchExpr<'t>;
}

impl<'t> ast::HasAttrs<'t> for MatchExpr<'t> {}

impl<'t> AstNode<'t> for MatchExpr<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> MatchExpr<'t> {
    #[inline]
    pub fn expr(self) -> Option<Expr<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn match_arm_list(self) -> Option<MatchArmList<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn dot_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::DOT)
    }

    #[inline]
    pub fn pipe_gt_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::PIPE_GT)
    }

    #[inline]
    pub fn match_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::MATCH_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct MatchGuard<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for MatchGuard<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::MatchGuard {
    type Of<'t> = MatchGuard<'t>;
}

impl<'t> AstNode<'t> for MatchGuard<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> MatchGuard<'t> {
    #[inline]
    pub fn if_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::IF_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct MethodCallExpr<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for MethodCallExpr<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::MethodCallExpr {
    type Of<'t> = MethodCallExpr<'t>;
}

impl<'t> ast::HasArgList<'t> for MethodCallExpr<'t> {}
impl<'t> ast::HasAttrs<'t> for MethodCallExpr<'t> {}
impl<'t> ast::HasGenericArgs<'t> for MethodCallExpr<'t> {}

impl<'t> AstNode<'t> for MethodCallExpr<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> MethodCallExpr<'t> {
    #[inline]
    pub fn name_ref(self) -> Option<NameRef<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn receiver(self) -> Option<Expr<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn dot_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::DOT)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct Module<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for Module<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::Module {
    type Of<'t> = Module<'t>;
}

impl<'t> ast::HasAttrs<'t> for Module<'t> {}
impl<'t> ast::HasName<'t> for Module<'t> {}
impl<'t> ast::HasVisibility<'t> for Module<'t> {}

impl<'t> AstNode<'t> for Module<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> Module<'t> {
    #[inline]
    pub fn item_list(self) -> Option<ItemList<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn semicolon_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::SEMICOLON)
    }

    #[inline]
    pub fn mod_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::MOD_KW)
    }

    #[inline]
    pub fn unsafe_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::UNSAFE_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct MutRestriction<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for MutRestriction<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::MutRestriction {
    type Of<'t> = MutRestriction<'t>;
}

impl<'t> AstNode<'t> for MutRestriction<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> MutRestriction<'t> {
    #[inline]
    pub fn visibility_inner(self) -> Option<VisibilityInner<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn mut_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::MUT_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct Name<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for Name<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::Name {
    type Of<'t> = Name<'t>;
}

impl<'t> AstNode<'t> for Name<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> Name<'t> {
    #[inline]
    pub fn ident_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::IDENT)
    }

    #[inline]
    pub fn self_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::SELF_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct NameRef<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for NameRef<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::NameRef {
    type Of<'t> = NameRef<'t>;
}

impl<'t> AstNode<'t> for NameRef<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> NameRef<'t> {
    #[inline]
    pub fn Self_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::SELF_TYPE_KW)
    }

    #[inline]
    pub fn crate_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::CRATE_KW)
    }

    #[inline]
    pub fn ident_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::IDENT)
    }

    #[inline]
    pub fn int_number_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::INT_NUMBER)
    }

    #[inline]
    pub fn self_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::SELF_KW)
    }

    #[inline]
    pub fn super_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::SUPER_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct NeverType<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for NeverType<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::NeverType {
    type Of<'t> = NeverType<'t>;
}

impl<'t> AstNode<'t> for NeverType<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> NeverType<'t> {
    #[inline]
    pub fn excl_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::BANG)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct NotNull<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for NotNull<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::NotNull {
    type Of<'t> = NotNull<'t>;
}

impl<'t> AstNode<'t> for NotNull<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> NotNull<'t> {
    #[inline]
    pub fn excl_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::BANG)
    }

    #[inline]
    pub fn null_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::NULL_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct OffsetOfExpr<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for OffsetOfExpr<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::OffsetOfExpr {
    type Of<'t> = OffsetOfExpr<'t>;
}

impl<'t> ast::HasAttrs<'t> for OffsetOfExpr<'t> {}

impl<'t> AstNode<'t> for OffsetOfExpr<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> OffsetOfExpr<'t> {
    #[inline]
    pub fn ty(self) -> Option<Type<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn fields(self) -> AstChildren<'t, NameRef<'t>> {
        support::children(self.syntax)
    }

    #[inline]
    pub fn pound_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::POUND)
    }

    #[inline]
    pub fn l_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_PAREN)
    }

    #[inline]
    pub fn comma_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::COMMA)
    }

    #[inline]
    pub fn builtin_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::BUILTIN_KW)
    }

    #[inline]
    pub fn offset_of_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::OFFSET_OF_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct OrPat<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for OrPat<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::OrPat {
    type Of<'t> = OrPat<'t>;
}

impl<'t> AstNode<'t> for OrPat<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> OrPat<'t> {
    #[inline]
    pub fn pats(self) -> AstChildren<'t, Pat<'t>> {
        support::children(self.syntax)
    }

    #[inline]
    pub fn pipe_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::PIPE)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct Param<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for Param<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::Param {
    type Of<'t> = Param<'t>;
}

impl<'t> ast::HasAttrs<'t> for Param<'t> {}

impl<'t> AstNode<'t> for Param<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> Param<'t> {
    #[inline]
    pub fn pat(self) -> Option<Pat<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn ty(self) -> Option<Type<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn comptime_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::COMPTIME_KW)
    }

    #[inline]
    pub fn dotdotdot_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::DOT3)
    }

    #[inline]
    pub fn colon_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::COLON)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct ParamList<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for ParamList<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::ParamList {
    type Of<'t> = ParamList<'t>;
}

impl<'t> AstNode<'t> for ParamList<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> ParamList<'t> {
    #[inline]
    pub fn self_param(self) -> Option<SelfParam<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn params(self) -> AstChildren<'t, Param<'t>> {
        support::children(self.syntax)
    }

    #[inline]
    pub fn l_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_PAREN)
    }

    #[inline]
    pub fn comma_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::COMMA)
    }

    #[inline]
    pub fn pipe_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::PIPE)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct ParenExpr<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for ParenExpr<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::ParenExpr {
    type Of<'t> = ParenExpr<'t>;
}

impl<'t> ast::HasAttrs<'t> for ParenExpr<'t> {}

impl<'t> AstNode<'t> for ParenExpr<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> ParenExpr<'t> {
    #[inline]
    pub fn expr(self) -> Option<Expr<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn l_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_PAREN)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct ParenPat<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for ParenPat<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::ParenPat {
    type Of<'t> = ParenPat<'t>;
}

impl<'t> AstNode<'t> for ParenPat<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> ParenPat<'t> {
    #[inline]
    pub fn pat(self) -> Option<Pat<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn l_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_PAREN)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct ParenType<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for ParenType<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::ParenType {
    type Of<'t> = ParenType<'t>;
}

impl<'t> AstNode<'t> for ParenType<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> ParenType<'t> {
    #[inline]
    pub fn ty(self) -> Option<Type<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn l_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_PAREN)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct ParenthesizedArgList<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for ParenthesizedArgList<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::ParenthesizedArgList {
    type Of<'t> = ParenthesizedArgList<'t>;
}

impl<'t> AstNode<'t> for ParenthesizedArgList<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> ParenthesizedArgList<'t> {
    #[inline]
    pub fn type_args(self) -> AstChildren<'t, TypeArg<'t>> {
        support::children(self.syntax)
    }

    #[inline]
    pub fn l_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_PAREN)
    }

    #[inline]
    pub fn coloncolon_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::COLON2)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct Path<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for Path<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::Path {
    type Of<'t> = Path<'t>;
}

impl<'t> AstNode<'t> for Path<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> Path<'t> {
    #[inline]
    pub fn qualifier(self) -> Option<Path<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn segment(self) -> Option<PathSegment<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn coloncolon_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::COLON2)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct PathExpr<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for PathExpr<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::PathExpr {
    type Of<'t> = PathExpr<'t>;
}

impl<'t> ast::HasAttrs<'t> for PathExpr<'t> {}

impl<'t> AstNode<'t> for PathExpr<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> PathExpr<'t> {
    #[inline]
    pub fn path(self) -> Option<Path<'t>> {
        support::child(self.syntax)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct PathMeta<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for PathMeta<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::PathMeta {
    type Of<'t> = PathMeta<'t>;
}

impl<'t> AstNode<'t> for PathMeta<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> PathMeta<'t> {
    #[inline]
    pub fn path(self) -> Option<Path<'t>> {
        support::child(self.syntax)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct PathPat<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for PathPat<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::PathPat {
    type Of<'t> = PathPat<'t>;
}

impl<'t> AstNode<'t> for PathPat<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> PathPat<'t> {
    #[inline]
    pub fn path(self) -> Option<Path<'t>> {
        support::child(self.syntax)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct PathSegment<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for PathSegment<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::PathSegment {
    type Of<'t> = PathSegment<'t>;
}

impl<'t> ast::HasGenericArgs<'t> for PathSegment<'t> {}

impl<'t> AstNode<'t> for PathSegment<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> PathSegment<'t> {
    #[inline]
    pub fn effect_row(self) -> Option<EffectRow<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn name_ref(self) -> Option<NameRef<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn parenthesized_arg_list(self) -> Option<ParenthesizedArgList<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn ret_type(self) -> Option<RetType<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn return_type_syntax(self) -> Option<ReturnTypeSyntax<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn type_anchor(self) -> Option<TypeAnchor<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn coloncolon_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::COLON2)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct PathType<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for PathType<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::PathType {
    type Of<'t> = PathType<'t>;
}

impl<'t> AstNode<'t> for PathType<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> PathType<'t> {
    #[inline]
    pub fn path(self) -> Option<Path<'t>> {
        support::child(self.syntax)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct PatternType<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for PatternType<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::PatternType {
    type Of<'t> = PatternType<'t>;
}

impl<'t> AstNode<'t> for PatternType<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> PatternType<'t> {
    #[inline]
    pub fn pat(self) -> Option<Pat<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn ty(self) -> Option<Type<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn pound_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::POUND)
    }

    #[inline]
    pub fn l_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_PAREN)
    }

    #[inline]
    pub fn builtin_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::BUILTIN_KW)
    }

    #[inline]
    pub fn is_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::IS_KW)
    }

    #[inline]
    pub fn pattern_type_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::PATTERN_TYPE_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct PrefixExpr<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for PrefixExpr<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::PrefixExpr {
    type Of<'t> = PrefixExpr<'t>;
}

impl<'t> ast::HasAttrs<'t> for PrefixExpr<'t> {}

impl<'t> AstNode<'t> for PrefixExpr<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> PrefixExpr<'t> {
    #[inline]
    pub fn expr(self) -> Option<Expr<'t>> {
        support::child(self.syntax)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct PtrType<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for PtrType<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::PtrType {
    type Of<'t> = PtrType<'t>;
}

impl<'t> AstNode<'t> for PtrType<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> PtrType<'t> {
    #[inline]
    pub fn ty(self) -> Option<Type<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn star_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::STAR)
    }

    #[inline]
    pub fn const_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::CONST_KW)
    }

    #[inline]
    pub fn mut_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::MUT_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct RangeExpr<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for RangeExpr<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::RangeExpr {
    type Of<'t> = RangeExpr<'t>;
}

impl<'t> ast::HasAttrs<'t> for RangeExpr<'t> {}

impl<'t> AstNode<'t> for RangeExpr<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct RangePat<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for RangePat<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::RangePat {
    type Of<'t> = RangePat<'t>;
}

impl<'t> AstNode<'t> for RangePat<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct RecordExpr<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for RecordExpr<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::RecordExpr {
    type Of<'t> = RecordExpr<'t>;
}

impl<'t> ast::HasAttrs<'t> for RecordExpr<'t> {}

impl<'t> AstNode<'t> for RecordExpr<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> RecordExpr<'t> {
    #[inline]
    pub fn path(self) -> Option<Path<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn record_expr_field_list(self) -> Option<RecordExprFieldList<'t>> {
        support::child(self.syntax)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct RecordExprField<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for RecordExprField<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::RecordExprField {
    type Of<'t> = RecordExprField<'t>;
}

impl<'t> ast::HasAttrs<'t> for RecordExprField<'t> {}

impl<'t> AstNode<'t> for RecordExprField<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> RecordExprField<'t> {
    #[inline]
    pub fn expr(self) -> Option<Expr<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn name_ref(self) -> Option<NameRef<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn colon_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::COLON)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct RecordExprFieldList<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for RecordExprFieldList<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::RecordExprFieldList {
    type Of<'t> = RecordExprFieldList<'t>;
}

impl<'t> ast::HasAttrs<'t> for RecordExprFieldList<'t> {}

impl<'t> AstNode<'t> for RecordExprFieldList<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> RecordExprFieldList<'t> {
    #[inline]
    pub fn spread(self) -> Option<Expr<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn fields(self) -> AstChildren<'t, RecordExprField<'t>> {
        support::children(self.syntax)
    }

    #[inline]
    pub fn l_curly_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_CURLY)
    }

    #[inline]
    pub fn r_curly_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_CURLY)
    }

    #[inline]
    pub fn dotdot_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::DOT2)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct RecordField<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for RecordField<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::RecordField {
    type Of<'t> = RecordField<'t>;
}

impl<'t> ast::HasAttrs<'t> for RecordField<'t> {}
impl<'t> ast::HasName<'t> for RecordField<'t> {}
impl<'t> ast::HasVisibility<'t> for RecordField<'t> {}

impl<'t> AstNode<'t> for RecordField<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> RecordField<'t> {
    #[inline]
    pub fn default_val(self) -> Option<ConstArg<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn mut_restriction(self) -> Option<MutRestriction<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn ty(self) -> Option<Type<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn colon_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::COLON)
    }

    #[inline]
    pub fn eq_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::EQ)
    }

    #[inline]
    pub fn unsafe_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::UNSAFE_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct RecordFieldList<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for RecordFieldList<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::RecordFieldList {
    type Of<'t> = RecordFieldList<'t>;
}

impl<'t> AstNode<'t> for RecordFieldList<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> RecordFieldList<'t> {
    #[inline]
    pub fn fields(self) -> AstChildren<'t, RecordField<'t>> {
        support::children(self.syntax)
    }

    #[inline]
    pub fn l_curly_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_CURLY)
    }

    #[inline]
    pub fn r_curly_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_CURLY)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct RecordPat<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for RecordPat<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::RecordPat {
    type Of<'t> = RecordPat<'t>;
}

impl<'t> AstNode<'t> for RecordPat<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> RecordPat<'t> {
    #[inline]
    pub fn path(self) -> Option<Path<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn record_pat_field_list(self) -> Option<RecordPatFieldList<'t>> {
        support::child(self.syntax)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct RecordPatField<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for RecordPatField<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::RecordPatField {
    type Of<'t> = RecordPatField<'t>;
}

impl<'t> ast::HasAttrs<'t> for RecordPatField<'t> {}

impl<'t> AstNode<'t> for RecordPatField<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> RecordPatField<'t> {
    #[inline]
    pub fn name_ref(self) -> Option<NameRef<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn pat(self) -> Option<Pat<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn colon_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::COLON)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct RecordPatFieldList<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for RecordPatFieldList<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::RecordPatFieldList {
    type Of<'t> = RecordPatFieldList<'t>;
}

impl<'t> AstNode<'t> for RecordPatFieldList<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> RecordPatFieldList<'t> {
    #[inline]
    pub fn rest_pat(self) -> Option<RestPat<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn fields(self) -> AstChildren<'t, RecordPatField<'t>> {
        support::children(self.syntax)
    }

    #[inline]
    pub fn l_curly_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_CURLY)
    }

    #[inline]
    pub fn r_curly_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_CURLY)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct RefExpr<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for RefExpr<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::RefExpr {
    type Of<'t> = RefExpr<'t>;
}

impl<'t> ast::HasAttrs<'t> for RefExpr<'t> {}

impl<'t> AstNode<'t> for RefExpr<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> RefExpr<'t> {
    #[inline]
    pub fn expr(self) -> Option<Expr<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn amp_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::AMP)
    }

    #[inline]
    pub fn const_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::CONST_KW)
    }

    #[inline]
    pub fn mut_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::MUT_KW)
    }

    #[inline]
    pub fn raw_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::RAW_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct RefPat<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for RefPat<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::RefPat {
    type Of<'t> = RefPat<'t>;
}

impl<'t> AstNode<'t> for RefPat<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> RefPat<'t> {
    #[inline]
    pub fn pat(self) -> Option<Pat<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn amp_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::AMP)
    }

    #[inline]
    pub fn const_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::CONST_KW)
    }

    #[inline]
    pub fn mut_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::MUT_KW)
    }

    #[inline]
    pub fn pin_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::PIN_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct RefType<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for RefType<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::RefType {
    type Of<'t> = RefType<'t>;
}

impl<'t> AstNode<'t> for RefType<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> RefType<'t> {
    #[inline]
    pub fn lifetime(self) -> Option<Lifetime<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn ty(self) -> Option<Type<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn amp_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::AMP)
    }

    #[inline]
    pub fn mut_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::MUT_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct Rename<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for Rename<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::Rename {
    type Of<'t> = Rename<'t>;
}

impl<'t> ast::HasName<'t> for Rename<'t> {}

impl<'t> AstNode<'t> for Rename<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> Rename<'t> {
    #[inline]
    pub fn underscore_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::UNDERSCORE)
    }

    #[inline]
    pub fn as_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::AS_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct RestPat<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for RestPat<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::RestPat {
    type Of<'t> = RestPat<'t>;
}

impl<'t> ast::HasAttrs<'t> for RestPat<'t> {}

impl<'t> AstNode<'t> for RestPat<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> RestPat<'t> {
    #[inline]
    pub fn dotdot_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::DOT2)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct RetType<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for RetType<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::RetType {
    type Of<'t> = RetType<'t>;
}

impl<'t> AstNode<'t> for RetType<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> RetType<'t> {
    #[inline]
    pub fn pat(self) -> Option<Pat<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn ty(self) -> Option<Type<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn thin_arrow_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::THIN_ARROW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct ReturnExpr<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for ReturnExpr<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::ReturnExpr {
    type Of<'t> = ReturnExpr<'t>;
}

impl<'t> ast::HasAttrs<'t> for ReturnExpr<'t> {}

impl<'t> AstNode<'t> for ReturnExpr<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> ReturnExpr<'t> {
    #[inline]
    pub fn expr(self) -> Option<Expr<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn return_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::RETURN_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct ReturnTypeSyntax<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for ReturnTypeSyntax<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::ReturnTypeSyntax {
    type Of<'t> = ReturnTypeSyntax<'t>;
}

impl<'t> AstNode<'t> for ReturnTypeSyntax<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> ReturnTypeSyntax<'t> {
    #[inline]
    pub fn l_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_PAREN)
    }

    #[inline]
    pub fn dotdot_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::DOT2)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct SelfParam<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for SelfParam<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::SelfParam {
    type Of<'t> = SelfParam<'t>;
}

impl<'t> ast::HasAttrs<'t> for SelfParam<'t> {}
impl<'t> ast::HasName<'t> for SelfParam<'t> {}

impl<'t> AstNode<'t> for SelfParam<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> SelfParam<'t> {
    #[inline]
    pub fn lifetime(self) -> Option<Lifetime<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn ty(self) -> Option<Type<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn amp_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::AMP)
    }

    #[inline]
    pub fn colon_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::COLON)
    }

    #[inline]
    pub fn mut_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::MUT_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct SlicePat<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for SlicePat<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::SlicePat {
    type Of<'t> = SlicePat<'t>;
}

impl<'t> AstNode<'t> for SlicePat<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> SlicePat<'t> {
    #[inline]
    pub fn pats(self) -> AstChildren<'t, Pat<'t>> {
        support::children(self.syntax)
    }

    #[inline]
    pub fn l_brack_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_BRACK)
    }

    #[inline]
    pub fn r_brack_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_BRACK)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct SliceType<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for SliceType<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::SliceType {
    type Of<'t> = SliceType<'t>;
}

impl<'t> AstNode<'t> for SliceType<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> SliceType<'t> {
    #[inline]
    pub fn ty(self) -> Option<Type<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn l_brack_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_BRACK)
    }

    #[inline]
    pub fn r_brack_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_BRACK)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct SpecClause<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for SpecClause<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::SpecClause {
    type Of<'t> = SpecClause<'t>;
}

impl<'t> AstNode<'t> for SpecClause<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> SpecClause<'t> {
    #[inline]
    pub fn exprs(self) -> AstChildren<'t, Expr<'t>> {
        support::children(self.syntax)
    }

    #[inline]
    pub fn decreases_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::DECREASES_KW)
    }

    #[inline]
    pub fn ensures_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::ENSURES_KW)
    }

    #[inline]
    pub fn invariant_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::INVARIANT_KW)
    }

    #[inline]
    pub fn recommends_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::RECOMMENDS_KW)
    }

    #[inline]
    pub fn requires_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::REQUIRES_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct SourceFile<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for SourceFile<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::SourceFile {
    type Of<'t> = SourceFile<'t>;
}

impl<'t> ast::HasAttrs<'t> for SourceFile<'t> {}
impl<'t> ast::HasModuleItem<'t> for SourceFile<'t> {}

impl<'t> AstNode<'t> for SourceFile<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> SourceFile<'t> {
    #[inline]
    pub fn frontmatter_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::FRONTMATTER)
    }

    #[inline]
    pub fn shebang_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::SHEBANG)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct Static<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for Static<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::Static {
    type Of<'t> = Static<'t>;
}

impl<'t> ast::HasAttrs<'t> for Static<'t> {}
impl<'t> ast::HasName<'t> for Static<'t> {}
impl<'t> ast::HasVisibility<'t> for Static<'t> {}

impl<'t> AstNode<'t> for Static<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> Static<'t> {
    #[inline]
    pub fn ty(self) -> Option<Type<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn colon_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::COLON)
    }

    #[inline]
    pub fn semicolon_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::SEMICOLON)
    }

    #[inline]
    pub fn eq_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::EQ)
    }

    #[inline]
    pub fn mut_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::MUT_KW)
    }

    #[inline]
    pub fn safe_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::SAFE_KW)
    }

    #[inline]
    pub fn static_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::STATIC_KW)
    }

    #[inline]
    pub fn unsafe_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::UNSAFE_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct StmtList<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for StmtList<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::StmtList {
    type Of<'t> = StmtList<'t>;
}

impl<'t> ast::HasAttrs<'t> for StmtList<'t> {}

impl<'t> AstNode<'t> for StmtList<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> StmtList<'t> {
    #[inline]
    pub fn tail_expr(self) -> Option<Expr<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn statements(self) -> AstChildren<'t, Stmt<'t>> {
        support::children(self.syntax)
    }

    #[inline]
    pub fn l_curly_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_CURLY)
    }

    #[inline]
    pub fn r_curly_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_CURLY)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct Struct<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for Struct<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::Struct {
    type Of<'t> = Struct<'t>;
}

impl<'t> ast::HasAttrs<'t> for Struct<'t> {}
impl<'t> ast::HasGenericParams<'t> for Struct<'t> {}
impl<'t> ast::HasName<'t> for Struct<'t> {}
impl<'t> ast::HasVisibility<'t> for Struct<'t> {}

impl<'t> AstNode<'t> for Struct<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> Struct<'t> {
    #[inline]
    pub fn field_list(self) -> Option<FieldList<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn semicolon_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::SEMICOLON)
    }

    #[inline]
    pub fn struct_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::STRUCT_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct TokenTree<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for TokenTree<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::TokenTree {
    type Of<'t> = TokenTree<'t>;
}

impl<'t> AstNode<'t> for TokenTree<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> TokenTree<'t> {
    #[inline]
    pub fn l_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_PAREN)
    }

    #[inline]
    pub fn l_brack_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_BRACK)
    }

    #[inline]
    pub fn r_brack_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_BRACK)
    }

    #[inline]
    pub fn l_curly_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_CURLY)
    }

    #[inline]
    pub fn r_curly_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_CURLY)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct TokenTreeMeta<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for TokenTreeMeta<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::TokenTreeMeta {
    type Of<'t> = TokenTreeMeta<'t>;
}

impl<'t> AstNode<'t> for TokenTreeMeta<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> TokenTreeMeta<'t> {
    #[inline]
    pub fn path(self) -> Option<Path<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn token_tree(self) -> Option<TokenTree<'t>> {
        support::child(self.syntax)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct Trait<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for Trait<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::Trait {
    type Of<'t> = Trait<'t>;
}

impl<'t> ast::HasAttrs<'t> for Trait<'t> {}
impl<'t> ast::HasGenericParams<'t> for Trait<'t> {}
impl<'t> ast::HasName<'t> for Trait<'t> {}
impl<'t> ast::HasTypeBounds<'t> for Trait<'t> {}
impl<'t> ast::HasVisibility<'t> for Trait<'t> {}

impl<'t> AstNode<'t> for Trait<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> Trait<'t> {
    #[inline]
    pub fn assoc_item_list(self) -> Option<AssocItemList<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn impl_restriction(self) -> Option<ImplRestriction<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn semicolon_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::SEMICOLON)
    }

    #[inline]
    pub fn eq_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::EQ)
    }

    #[inline]
    pub fn auto_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::AUTO_KW)
    }

    #[inline]
    pub fn trait_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::TRAIT_KW)
    }

    #[inline]
    pub fn unsafe_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::UNSAFE_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct TryBlockModifier<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for TryBlockModifier<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::TryBlockModifier {
    type Of<'t> = TryBlockModifier<'t>;
}

impl<'t> AstNode<'t> for TryBlockModifier<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> TryBlockModifier<'t> {
    #[inline]
    pub fn ty(self) -> Option<Type<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn bikeshed_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::BIKESHED_KW)
    }

    #[inline]
    pub fn try_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::TRY_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct TryExpr<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for TryExpr<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::TryExpr {
    type Of<'t> = TryExpr<'t>;
}

impl<'t> ast::HasAttrs<'t> for TryExpr<'t> {}

impl<'t> AstNode<'t> for TryExpr<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> TryExpr<'t> {
    #[inline]
    pub fn expr(self) -> Option<Expr<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn question_mark_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::QUESTION)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct TupleExpr<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for TupleExpr<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::TupleExpr {
    type Of<'t> = TupleExpr<'t>;
}

impl<'t> ast::HasAttrs<'t> for TupleExpr<'t> {}

impl<'t> AstNode<'t> for TupleExpr<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> TupleExpr<'t> {
    #[inline]
    pub fn fields(self) -> AstChildren<'t, Expr<'t>> {
        support::children(self.syntax)
    }

    #[inline]
    pub fn l_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_PAREN)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct TupleField<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for TupleField<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::TupleField {
    type Of<'t> = TupleField<'t>;
}

impl<'t> ast::HasAttrs<'t> for TupleField<'t> {}
impl<'t> ast::HasVisibility<'t> for TupleField<'t> {}

impl<'t> AstNode<'t> for TupleField<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> TupleField<'t> {
    #[inline]
    pub fn mut_restriction(self) -> Option<MutRestriction<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn ty(self) -> Option<Type<'t>> {
        support::child(self.syntax)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct TupleFieldList<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for TupleFieldList<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::TupleFieldList {
    type Of<'t> = TupleFieldList<'t>;
}

impl<'t> AstNode<'t> for TupleFieldList<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> TupleFieldList<'t> {
    #[inline]
    pub fn fields(self) -> AstChildren<'t, TupleField<'t>> {
        support::children(self.syntax)
    }

    #[inline]
    pub fn l_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_PAREN)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct TuplePat<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for TuplePat<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::TuplePat {
    type Of<'t> = TuplePat<'t>;
}

impl<'t> AstNode<'t> for TuplePat<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> TuplePat<'t> {
    #[inline]
    pub fn fields(self) -> AstChildren<'t, Pat<'t>> {
        support::children(self.syntax)
    }

    #[inline]
    pub fn l_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_PAREN)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct TupleStructPat<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for TupleStructPat<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::TupleStructPat {
    type Of<'t> = TupleStructPat<'t>;
}

impl<'t> AstNode<'t> for TupleStructPat<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> TupleStructPat<'t> {
    #[inline]
    pub fn path(self) -> Option<Path<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn fields(self) -> AstChildren<'t, Pat<'t>> {
        support::children(self.syntax)
    }

    #[inline]
    pub fn l_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_PAREN)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct TupleType<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for TupleType<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::TupleType {
    type Of<'t> = TupleType<'t>;
}

impl<'t> AstNode<'t> for TupleType<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> TupleType<'t> {
    #[inline]
    pub fn fields(self) -> AstChildren<'t, Type<'t>> {
        support::children(self.syntax)
    }

    #[inline]
    pub fn l_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_PAREN)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct TypeAlias<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for TypeAlias<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::TypeAlias {
    type Of<'t> = TypeAlias<'t>;
}

impl<'t> ast::HasAttrs<'t> for TypeAlias<'t> {}
impl<'t> ast::HasGenericParams<'t> for TypeAlias<'t> {}
impl<'t> ast::HasName<'t> for TypeAlias<'t> {}
impl<'t> ast::HasTypeBounds<'t> for TypeAlias<'t> {}
impl<'t> ast::HasVisibility<'t> for TypeAlias<'t> {}

impl<'t> AstNode<'t> for TypeAlias<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> TypeAlias<'t> {
    #[inline]
    pub fn ty(self) -> Option<Type<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn semicolon_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::SEMICOLON)
    }

    #[inline]
    pub fn eq_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::EQ)
    }

    #[inline]
    pub fn default_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::DEFAULT_KW)
    }

    #[inline]
    pub fn type_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::TYPE_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct TypeAnchor<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for TypeAnchor<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::TypeAnchor {
    type Of<'t> = TypeAnchor<'t>;
}

impl<'t> AstNode<'t> for TypeAnchor<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> TypeAnchor<'t> {
    #[inline]
    pub fn path_type(self) -> Option<PathType<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn ty(self) -> Option<Type<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn l_angle_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_ANGLE)
    }

    #[inline]
    pub fn r_angle_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_ANGLE)
    }

    #[inline]
    pub fn as_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::AS_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct TypeArg<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for TypeArg<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::TypeArg {
    type Of<'t> = TypeArg<'t>;
}

impl<'t> AstNode<'t> for TypeArg<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> TypeArg<'t> {
    #[inline]
    pub fn ty(self) -> Option<Type<'t>> {
        support::child(self.syntax)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct TypeBound<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for TypeBound<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::TypeBound {
    type Of<'t> = TypeBound<'t>;
}

impl<'t> AstNode<'t> for TypeBound<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> TypeBound<'t> {
    #[inline]
    pub fn effect_row(self) -> Option<EffectRow<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn for_binder(self) -> Option<ForBinder<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn lifetime(self) -> Option<Lifetime<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn ty(self) -> Option<Type<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn use_bound_generic_args(self) -> Option<UseBoundGenericArgs<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn excl_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::BANG)
    }

    #[inline]
    pub fn l_brack_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_BRACK)
    }

    #[inline]
    pub fn r_brack_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_BRACK)
    }

    #[inline]
    pub fn question_mark_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::QUESTION)
    }

    #[inline]
    pub fn async_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::ASYNC_KW)
    }

    #[inline]
    pub fn const_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::CONST_KW)
    }

    #[inline]
    pub fn use_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::USE_KW)
    }

    #[inline]
    pub fn tilde_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::TILDE)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct TypeBoundList<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for TypeBoundList<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::TypeBoundList {
    type Of<'t> = TypeBoundList<'t>;
}

impl<'t> AstNode<'t> for TypeBoundList<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> TypeBoundList<'t> {
    #[inline]
    pub fn bounds(self) -> AstChildren<'t, TypeBound<'t>> {
        support::children(self.syntax)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct TypeParam<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for TypeParam<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::TypeParam {
    type Of<'t> = TypeParam<'t>;
}

impl<'t> ast::HasAttrs<'t> for TypeParam<'t> {}
impl<'t> ast::HasName<'t> for TypeParam<'t> {}
impl<'t> ast::HasTypeBounds<'t> for TypeParam<'t> {}

impl<'t> AstNode<'t> for TypeParam<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> TypeParam<'t> {
    #[inline]
    pub fn default_type(self) -> Option<Type<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn eq_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::EQ)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct UnderscoreExpr<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for UnderscoreExpr<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::UnderscoreExpr {
    type Of<'t> = UnderscoreExpr<'t>;
}

impl<'t> ast::HasAttrs<'t> for UnderscoreExpr<'t> {}

impl<'t> AstNode<'t> for UnderscoreExpr<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> UnderscoreExpr<'t> {
    #[inline]
    pub fn underscore_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::UNDERSCORE)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct Union<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for Union<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::Union {
    type Of<'t> = Union<'t>;
}

impl<'t> ast::HasAttrs<'t> for Union<'t> {}
impl<'t> ast::HasGenericParams<'t> for Union<'t> {}
impl<'t> ast::HasName<'t> for Union<'t> {}
impl<'t> ast::HasVisibility<'t> for Union<'t> {}

impl<'t> AstNode<'t> for Union<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> Union<'t> {
    #[inline]
    pub fn record_field_list(self) -> Option<RecordFieldList<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn union_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::UNION_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct UnsafeBinderCastExpr<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for UnsafeBinderCastExpr<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::UnsafeBinderCastExpr {
    type Of<'t> = UnsafeBinderCastExpr<'t>;
}

impl<'t> ast::HasAttrs<'t> for UnsafeBinderCastExpr<'t> {}

impl<'t> AstNode<'t> for UnsafeBinderCastExpr<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> UnsafeBinderCastExpr<'t> {
    #[inline]
    pub fn expr(self) -> Option<Expr<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn ty(self) -> Option<Type<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn pound_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::POUND)
    }

    #[inline]
    pub fn l_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_PAREN)
    }

    #[inline]
    pub fn comma_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::COMMA)
    }

    #[inline]
    pub fn builtin_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::BUILTIN_KW)
    }

    #[inline]
    pub fn unwrap_binder_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::UNWRAP_BINDER_KW)
    }

    #[inline]
    pub fn wrap_binder_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::WRAP_BINDER_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct UnionType<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for UnionType<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::UnionType {
    type Of<'t> = UnionType<'t>;
}

impl<'t> AstNode<'t> for UnionType<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct RecordType<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for RecordType<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::RecordType {
    type Of<'t> = RecordType<'t>;
}

impl<'t> AstNode<'t> for RecordType<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct UnsafeBinderType<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for UnsafeBinderType<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::UnsafeBinderType {
    type Of<'t> = UnsafeBinderType<'t>;
}

impl<'t> AstNode<'t> for UnsafeBinderType<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> UnsafeBinderType<'t> {
    #[inline]
    pub fn generic_param_list(self) -> Option<GenericParamList<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn ty(self) -> Option<Type<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn unsafe_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::UNSAFE_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct UnsafeMeta<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for UnsafeMeta<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::UnsafeMeta {
    type Of<'t> = UnsafeMeta<'t>;
}

impl<'t> AstNode<'t> for UnsafeMeta<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> UnsafeMeta<'t> {
    #[inline]
    pub fn meta(self) -> Option<Meta<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn l_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_PAREN)
    }

    #[inline]
    pub fn unsafe_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::UNSAFE_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct Use<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for Use<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::Use {
    type Of<'t> = Use<'t>;
}

impl<'t> ast::HasAttrs<'t> for Use<'t> {}
impl<'t> ast::HasVisibility<'t> for Use<'t> {}

impl<'t> AstNode<'t> for Use<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> Use<'t> {
    #[inline]
    pub fn use_tree(self) -> Option<UseTree<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn semicolon_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::SEMICOLON)
    }

    #[inline]
    pub fn use_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::USE_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct UseBoundGenericArgs<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for UseBoundGenericArgs<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::UseBoundGenericArgs {
    type Of<'t> = UseBoundGenericArgs<'t>;
}

impl<'t> AstNode<'t> for UseBoundGenericArgs<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> UseBoundGenericArgs<'t> {
    #[inline]
    pub fn use_bound_generic_args(self) -> AstChildren<'t, UseBoundGenericArg<'t>> {
        support::children(self.syntax)
    }

    #[inline]
    pub fn l_angle_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_ANGLE)
    }

    #[inline]
    pub fn r_angle_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_ANGLE)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct UseTree<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for UseTree<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::UseTree {
    type Of<'t> = UseTree<'t>;
}

impl<'t> AstNode<'t> for UseTree<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> UseTree<'t> {
    #[inline]
    pub fn path(self) -> Option<Path<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn rename(self) -> Option<Rename<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn use_tree_list(self) -> Option<UseTreeList<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn star_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::STAR)
    }

    #[inline]
    pub fn coloncolon_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::COLON2)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct UseTreeList<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for UseTreeList<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::UseTreeList {
    type Of<'t> = UseTreeList<'t>;
}

impl<'t> AstNode<'t> for UseTreeList<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> UseTreeList<'t> {
    #[inline]
    pub fn use_trees(self) -> AstChildren<'t, UseTree<'t>> {
        support::children(self.syntax)
    }

    #[inline]
    pub fn l_curly_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_CURLY)
    }

    #[inline]
    pub fn r_curly_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_CURLY)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct Variant<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for Variant<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::Variant {
    type Of<'t> = Variant<'t>;
}

impl<'t> ast::HasAttrs<'t> for Variant<'t> {}
impl<'t> ast::HasName<'t> for Variant<'t> {}
impl<'t> ast::HasVisibility<'t> for Variant<'t> {}

impl<'t> AstNode<'t> for Variant<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> Variant<'t> {
    #[inline]
    pub fn const_arg(self) -> Option<ConstArg<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn field_list(self) -> Option<FieldList<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn eq_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::EQ)
    }

    #[inline]
    pub fn underscore_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::UNDERSCORE)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct VariantList<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for VariantList<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::VariantList {
    type Of<'t> = VariantList<'t>;
}

impl<'t> AstNode<'t> for VariantList<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> VariantList<'t> {
    #[inline]
    pub fn variants(self) -> AstChildren<'t, Variant<'t>> {
        support::children(self.syntax)
    }

    #[inline]
    pub fn l_curly_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_CURLY)
    }

    #[inline]
    pub fn r_curly_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_CURLY)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct Visibility<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for Visibility<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::Visibility {
    type Of<'t> = Visibility<'t>;
}

impl<'t> AstNode<'t> for Visibility<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> Visibility<'t> {
    #[inline]
    pub fn visibility_inner(self) -> Option<VisibilityInner<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn pub_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::PUB_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct VisibilityInner<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for VisibilityInner<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::VisibilityInner {
    type Of<'t> = VisibilityInner<'t>;
}

impl<'t> AstNode<'t> for VisibilityInner<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> VisibilityInner<'t> {
    #[inline]
    pub fn path(self) -> Option<Path<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn l_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::L_PAREN)
    }

    #[inline]
    pub fn r_paren_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::R_PAREN)
    }

    #[inline]
    pub fn in_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::IN_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct WhereClause<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for WhereClause<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::WhereClause {
    type Of<'t> = WhereClause<'t>;
}

impl<'t> AstNode<'t> for WhereClause<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> WhereClause<'t> {
    #[inline]
    pub fn predicates(self) -> AstChildren<'t, WherePred<'t>> {
        support::children(self.syntax)
    }

    #[inline]
    pub fn where_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::WHERE_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct WherePred<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for WherePred<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::WherePred {
    type Of<'t> = WherePred<'t>;
}

impl<'t> ast::HasTypeBounds<'t> for WherePred<'t> {}

impl<'t> AstNode<'t> for WherePred<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> WherePred<'t> {
    #[inline]
    pub fn for_binder(self) -> Option<ForBinder<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn lifetime(self) -> Option<Lifetime<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn ty(self) -> Option<Type<'t>> {
        support::child(self.syntax)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct WhileExpr<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for WhileExpr<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::WhileExpr {
    type Of<'t> = WhileExpr<'t>;
}

impl<'t> ast::HasAttrs<'t> for WhileExpr<'t> {}

impl<'t> AstNode<'t> for WhileExpr<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> WhileExpr<'t> {
    #[inline]
    pub fn spec_clauses(self) -> AstChildren<'t, SpecClause<'t>> {
        support::children(self.syntax)
    }

    #[inline]
    pub fn while_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::WHILE_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct WildcardPat<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for WildcardPat<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::WildcardPat {
    type Of<'t> = WildcardPat<'t>;
}

impl<'t> AstNode<'t> for WildcardPat<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> WildcardPat<'t> {
    #[inline]
    pub fn underscore_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::UNDERSCORE)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct YeetExpr<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for YeetExpr<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::YeetExpr {
    type Of<'t> = YeetExpr<'t>;
}

impl<'t> ast::HasAttrs<'t> for YeetExpr<'t> {}

impl<'t> AstNode<'t> for YeetExpr<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> YeetExpr<'t> {
    #[inline]
    pub fn expr(self) -> Option<Expr<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn do_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::DO_KW)
    }

    #[inline]
    pub fn yeet_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::YEET_KW)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct YieldExpr<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for YieldExpr<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::YieldExpr {
    type Of<'t> = YieldExpr<'t>;
}

impl<'t> ast::HasAttrs<'t> for YieldExpr<'t> {}

impl<'t> AstNode<'t> for YieldExpr<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        if Self::can_cast(syntax.kind()) {
            Some(Self { syntax })
        } else {
            None
        }
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> YieldExpr<'t> {
    #[inline]
    pub fn expr(self) -> Option<Expr<'t>> {
        support::child(self.syntax)
    }

    #[inline]
    pub fn yield_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::YIELD_KW)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Adt<'t> {
    Enum(Enum<'t>),
    Struct(Struct<'t>),
    Union(Union<'t>),
}

impl<'t> core::fmt::Display for Adt<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::Adt {
    type Of<'t> = Adt<'t>;
}

impl<'t> ast::HasAttrs<'t> for Adt<'t> {}
impl<'t> ast::HasGenericParams<'t> for Adt<'t> {}
impl<'t> ast::HasName<'t> for Adt<'t> {}
impl<'t> ast::HasVisibility<'t> for Adt<'t> {}

impl<'t> AstNode<'t> for Adt<'t> {
    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(kind, SyntaxKind::ENUM | SyntaxKind::STRUCT | SyntaxKind::UNION)
    }

    #[inline]
    fn cast(syntax: Node<'t>) -> Option<Self> {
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
    fn syntax(&self) -> Node<'t> {
        match self {
            Self::Enum(it) => it.syntax(),
            Self::Struct(it) => it.syntax(),
            Self::Union(it) => it.syntax(),
        }
    }
}

impl<'t> From<Enum<'t>> for Adt<'t> {
    #[inline]
    fn from(node: Enum<'t>) -> Adt<'t> {
        Adt::Enum(node)
    }
}

impl<'t> From<Struct<'t>> for Adt<'t> {
    #[inline]
    fn from(node: Struct<'t>) -> Adt<'t> {
        Adt::Struct(node)
    }
}

impl<'t> From<Union<'t>> for Adt<'t> {
    #[inline]
    fn from(node: Union<'t>) -> Adt<'t> {
        Adt::Union(node)
    }
}

impl<'t> From<Adt<'t>> for Item<'t> {
    fn from(item: Adt<'t>) -> Self {
        match item {
            Adt::Enum(it) => Self::Enum(it),
            Adt::Struct(it) => Self::Struct(it),
            Adt::Union(it) => Self::Union(it),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum AnyAttr<'t> {
    Attr(Attr<'t>),
    DocComment(DocComment<'t>),
}

impl<'t> core::fmt::Display for AnyAttr<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::AnyAttr {
    type Of<'t> = AnyAttr<'t>;
}

impl<'t> AstNode<'t> for AnyAttr<'t> {
    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(kind, SyntaxKind::ATTR | SyntaxKind::DOC_COMMENT)
    }

    #[inline]
    fn cast(syntax: Node<'t>) -> Option<Self> {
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
    fn syntax(&self) -> Node<'t> {
        match self {
            Self::Attr(it) => it.syntax(),
            Self::DocComment(it) => it.syntax(),
        }
    }
}

impl<'t> From<Attr<'t>> for AnyAttr<'t> {
    #[inline]
    fn from(node: Attr<'t>) -> AnyAttr<'t> {
        AnyAttr::Attr(node)
    }
}

impl<'t> From<DocComment<'t>> for AnyAttr<'t> {
    #[inline]
    fn from(node: DocComment<'t>) -> AnyAttr<'t> {
        AnyAttr::DocComment(node)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum AsmOperand<'t> {
    AsmConst(AsmConst<'t>),
    AsmLabel(AsmLabel<'t>),
    AsmRegOperand(AsmRegOperand<'t>),
    AsmSym(AsmSym<'t>),
}

impl<'t> core::fmt::Display for AsmOperand<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::AsmOperand {
    type Of<'t> = AsmOperand<'t>;
}

impl<'t> AstNode<'t> for AsmOperand<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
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
    fn syntax(&self) -> Node<'t> {
        match self {
            Self::AsmConst(it) => it.syntax(),
            Self::AsmLabel(it) => it.syntax(),
            Self::AsmRegOperand(it) => it.syntax(),
            Self::AsmSym(it) => it.syntax(),
        }
    }
}

impl<'t> From<AsmConst<'t>> for AsmOperand<'t> {
    #[inline]
    fn from(node: AsmConst<'t>) -> AsmOperand<'t> {
        AsmOperand::AsmConst(node)
    }
}

impl<'t> From<AsmLabel<'t>> for AsmOperand<'t> {
    #[inline]
    fn from(node: AsmLabel<'t>) -> AsmOperand<'t> {
        AsmOperand::AsmLabel(node)
    }
}

impl<'t> From<AsmRegOperand<'t>> for AsmOperand<'t> {
    #[inline]
    fn from(node: AsmRegOperand<'t>) -> AsmOperand<'t> {
        AsmOperand::AsmRegOperand(node)
    }
}

impl<'t> From<AsmSym<'t>> for AsmOperand<'t> {
    #[inline]
    fn from(node: AsmSym<'t>) -> AsmOperand<'t> {
        AsmOperand::AsmSym(node)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum AsmPiece<'t> {
    AsmClobberAbi(AsmClobberAbi<'t>),
    AsmOperandNamed(AsmOperandNamed<'t>),
    AsmOptions(AsmOptions<'t>),
}

impl<'t> core::fmt::Display for AsmPiece<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::AsmPiece {
    type Of<'t> = AsmPiece<'t>;
}

impl<'t> ast::HasAttrs<'t> for AsmPiece<'t> {}

impl<'t> AstNode<'t> for AsmPiece<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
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
    fn syntax(&self) -> Node<'t> {
        match self {
            Self::AsmClobberAbi(it) => it.syntax(),
            Self::AsmOperandNamed(it) => it.syntax(),
            Self::AsmOptions(it) => it.syntax(),
        }
    }
}

impl<'t> From<AsmClobberAbi<'t>> for AsmPiece<'t> {
    #[inline]
    fn from(node: AsmClobberAbi<'t>) -> AsmPiece<'t> {
        AsmPiece::AsmClobberAbi(node)
    }
}

impl<'t> From<AsmOperandNamed<'t>> for AsmPiece<'t> {
    #[inline]
    fn from(node: AsmOperandNamed<'t>) -> AsmPiece<'t> {
        AsmPiece::AsmOperandNamed(node)
    }
}

impl<'t> From<AsmOptions<'t>> for AsmPiece<'t> {
    #[inline]
    fn from(node: AsmOptions<'t>) -> AsmPiece<'t> {
        AsmPiece::AsmOptions(node)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum AssocItem<'t> {
    Const(Const<'t>),
    Fn(Fn<'t>),
    MacroCall(MacroCall<'t>),
    TypeAlias(TypeAlias<'t>),
}

impl<'t> core::fmt::Display for AssocItem<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::AssocItem {
    type Of<'t> = AssocItem<'t>;
}

impl<'t> ast::HasAttrs<'t> for AssocItem<'t> {}

impl<'t> AstNode<'t> for AssocItem<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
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
    fn syntax(&self) -> Node<'t> {
        match self {
            Self::Const(it) => it.syntax(),
            Self::Fn(it) => it.syntax(),
            Self::MacroCall(it) => it.syntax(),
            Self::TypeAlias(it) => it.syntax(),
        }
    }
}

impl<'t> From<Const<'t>> for AssocItem<'t> {
    #[inline]
    fn from(node: Const<'t>) -> AssocItem<'t> {
        AssocItem::Const(node)
    }
}

impl<'t> From<Fn<'t>> for AssocItem<'t> {
    #[inline]
    fn from(node: Fn<'t>) -> AssocItem<'t> {
        AssocItem::Fn(node)
    }
}

impl<'t> From<MacroCall<'t>> for AssocItem<'t> {
    #[inline]
    fn from(node: MacroCall<'t>) -> AssocItem<'t> {
        AssocItem::MacroCall(node)
    }
}

impl<'t> From<TypeAlias<'t>> for AssocItem<'t> {
    #[inline]
    fn from(node: TypeAlias<'t>) -> AssocItem<'t> {
        AssocItem::TypeAlias(node)
    }
}

impl<'t> From<AssocItem<'t>> for Item<'t> {
    fn from(item: AssocItem<'t>) -> Self {
        match item {
            AssocItem::Const(it) => Self::Const(it),
            AssocItem::Fn(it) => Self::Fn(it),
            AssocItem::MacroCall(it) => Self::MacroCall(it),
            AssocItem::TypeAlias(it) => Self::TypeAlias(it),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CfgPredicate<'t> {
    CfgAtom(CfgAtom<'t>),
    CfgComposite(CfgComposite<'t>),
}

impl<'t> core::fmt::Display for CfgPredicate<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::CfgPredicate {
    type Of<'t> = CfgPredicate<'t>;
}

impl<'t> AstNode<'t> for CfgPredicate<'t> {
    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(kind, SyntaxKind::CFG_ATOM | SyntaxKind::CFG_COMPOSITE)
    }

    #[inline]
    fn cast(syntax: Node<'t>) -> Option<Self> {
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
    fn syntax(&self) -> Node<'t> {
        match self {
            Self::CfgAtom(it) => it.syntax(),
            Self::CfgComposite(it) => it.syntax(),
        }
    }
}

impl<'t> From<CfgAtom<'t>> for CfgPredicate<'t> {
    #[inline]
    fn from(node: CfgAtom<'t>) -> CfgPredicate<'t> {
        CfgPredicate::CfgAtom(node)
    }
}

impl<'t> From<CfgComposite<'t>> for CfgPredicate<'t> {
    #[inline]
    fn from(node: CfgComposite<'t>) -> CfgPredicate<'t> {
        CfgPredicate::CfgComposite(node)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Expr<'t> {
    ArrayExpr(ArrayExpr<'t>),
    AsmExpr(AsmExpr<'t>),
    AwaitExpr(AwaitExpr<'t>),
    BecomeExpr(BecomeExpr<'t>),
    BinExpr(BinExpr<'t>),
    BlockExpr(BlockExpr<'t>),
    BreakExpr(BreakExpr<'t>),
    CallExpr(CallExpr<'t>),
    CastExpr(CastExpr<'t>),
    CfgPredExpr(CfgPredExpr<'t>),
    ClosureExpr(ClosureExpr<'t>),
    ContinueExpr(ContinueExpr<'t>),
    FieldExpr(FieldExpr<'t>),
    ForExpr(ForExpr<'t>),
    FormatArgsExpr(FormatArgsExpr<'t>),
    IfExpr(IfExpr<'t>),
    IncludeBytesExpr(IncludeBytesExpr<'t>),
    IndexExpr(IndexExpr<'t>),
    LetExpr(LetExpr<'t>),
    Literal(Literal<'t>),
    LoopExpr(LoopExpr<'t>),
    MacroExpr(MacroExpr<'t>),
    MatchExpr(MatchExpr<'t>),
    MethodCallExpr(MethodCallExpr<'t>),
    OffsetOfExpr(OffsetOfExpr<'t>),
    ParenExpr(ParenExpr<'t>),
    PathExpr(PathExpr<'t>),
    PrefixExpr(PrefixExpr<'t>),
    RangeExpr(RangeExpr<'t>),
    RecordExpr(RecordExpr<'t>),
    RefExpr(RefExpr<'t>),
    ReturnExpr(ReturnExpr<'t>),
    TryExpr(TryExpr<'t>),
    TupleExpr(TupleExpr<'t>),
    UnderscoreExpr(UnderscoreExpr<'t>),
    UnsafeBinderCastExpr(UnsafeBinderCastExpr<'t>),
    WhileExpr(WhileExpr<'t>),
    YeetExpr(YeetExpr<'t>),
    YieldExpr(YieldExpr<'t>),
}

impl<'t> core::fmt::Display for Expr<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::Expr {
    type Of<'t> = Expr<'t>;
}

impl<'t> AstNode<'t> for Expr<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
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
    fn syntax(&self) -> Node<'t> {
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

impl<'t> From<ArrayExpr<'t>> for Expr<'t> {
    #[inline]
    fn from(node: ArrayExpr<'t>) -> Expr<'t> {
        Expr::ArrayExpr(node)
    }
}

impl<'t> From<AsmExpr<'t>> for Expr<'t> {
    #[inline]
    fn from(node: AsmExpr<'t>) -> Expr<'t> {
        Expr::AsmExpr(node)
    }
}

impl<'t> From<AwaitExpr<'t>> for Expr<'t> {
    #[inline]
    fn from(node: AwaitExpr<'t>) -> Expr<'t> {
        Expr::AwaitExpr(node)
    }
}

impl<'t> From<BecomeExpr<'t>> for Expr<'t> {
    #[inline]
    fn from(node: BecomeExpr<'t>) -> Expr<'t> {
        Expr::BecomeExpr(node)
    }
}

impl<'t> From<BinExpr<'t>> for Expr<'t> {
    #[inline]
    fn from(node: BinExpr<'t>) -> Expr<'t> {
        Expr::BinExpr(node)
    }
}

impl<'t> From<BlockExpr<'t>> for Expr<'t> {
    #[inline]
    fn from(node: BlockExpr<'t>) -> Expr<'t> {
        Expr::BlockExpr(node)
    }
}

impl<'t> From<BreakExpr<'t>> for Expr<'t> {
    #[inline]
    fn from(node: BreakExpr<'t>) -> Expr<'t> {
        Expr::BreakExpr(node)
    }
}

impl<'t> From<CallExpr<'t>> for Expr<'t> {
    #[inline]
    fn from(node: CallExpr<'t>) -> Expr<'t> {
        Expr::CallExpr(node)
    }
}

impl<'t> From<CastExpr<'t>> for Expr<'t> {
    #[inline]
    fn from(node: CastExpr<'t>) -> Expr<'t> {
        Expr::CastExpr(node)
    }
}

impl<'t> From<CfgPredExpr<'t>> for Expr<'t> {
    #[inline]
    fn from(node: CfgPredExpr<'t>) -> Expr<'t> {
        Expr::CfgPredExpr(node)
    }
}

impl<'t> From<ClosureExpr<'t>> for Expr<'t> {
    #[inline]
    fn from(node: ClosureExpr<'t>) -> Expr<'t> {
        Expr::ClosureExpr(node)
    }
}

impl<'t> From<ContinueExpr<'t>> for Expr<'t> {
    #[inline]
    fn from(node: ContinueExpr<'t>) -> Expr<'t> {
        Expr::ContinueExpr(node)
    }
}

impl<'t> From<FieldExpr<'t>> for Expr<'t> {
    #[inline]
    fn from(node: FieldExpr<'t>) -> Expr<'t> {
        Expr::FieldExpr(node)
    }
}

impl<'t> From<ForExpr<'t>> for Expr<'t> {
    #[inline]
    fn from(node: ForExpr<'t>) -> Expr<'t> {
        Expr::ForExpr(node)
    }
}

impl<'t> From<FormatArgsExpr<'t>> for Expr<'t> {
    #[inline]
    fn from(node: FormatArgsExpr<'t>) -> Expr<'t> {
        Expr::FormatArgsExpr(node)
    }
}

impl<'t> From<IfExpr<'t>> for Expr<'t> {
    #[inline]
    fn from(node: IfExpr<'t>) -> Expr<'t> {
        Expr::IfExpr(node)
    }
}

impl<'t> From<IncludeBytesExpr<'t>> for Expr<'t> {
    #[inline]
    fn from(node: IncludeBytesExpr<'t>) -> Expr<'t> {
        Expr::IncludeBytesExpr(node)
    }
}

impl<'t> From<IndexExpr<'t>> for Expr<'t> {
    #[inline]
    fn from(node: IndexExpr<'t>) -> Expr<'t> {
        Expr::IndexExpr(node)
    }
}

impl<'t> From<LetExpr<'t>> for Expr<'t> {
    #[inline]
    fn from(node: LetExpr<'t>) -> Expr<'t> {
        Expr::LetExpr(node)
    }
}

impl<'t> From<Literal<'t>> for Expr<'t> {
    #[inline]
    fn from(node: Literal<'t>) -> Expr<'t> {
        Expr::Literal(node)
    }
}

impl<'t> From<LoopExpr<'t>> for Expr<'t> {
    #[inline]
    fn from(node: LoopExpr<'t>) -> Expr<'t> {
        Expr::LoopExpr(node)
    }
}

impl<'t> From<MacroExpr<'t>> for Expr<'t> {
    #[inline]
    fn from(node: MacroExpr<'t>) -> Expr<'t> {
        Expr::MacroExpr(node)
    }
}

impl<'t> From<MatchExpr<'t>> for Expr<'t> {
    #[inline]
    fn from(node: MatchExpr<'t>) -> Expr<'t> {
        Expr::MatchExpr(node)
    }
}

impl<'t> From<MethodCallExpr<'t>> for Expr<'t> {
    #[inline]
    fn from(node: MethodCallExpr<'t>) -> Expr<'t> {
        Expr::MethodCallExpr(node)
    }
}

impl<'t> From<OffsetOfExpr<'t>> for Expr<'t> {
    #[inline]
    fn from(node: OffsetOfExpr<'t>) -> Expr<'t> {
        Expr::OffsetOfExpr(node)
    }
}

impl<'t> From<ParenExpr<'t>> for Expr<'t> {
    #[inline]
    fn from(node: ParenExpr<'t>) -> Expr<'t> {
        Expr::ParenExpr(node)
    }
}

impl<'t> From<PathExpr<'t>> for Expr<'t> {
    #[inline]
    fn from(node: PathExpr<'t>) -> Expr<'t> {
        Expr::PathExpr(node)
    }
}

impl<'t> From<PrefixExpr<'t>> for Expr<'t> {
    #[inline]
    fn from(node: PrefixExpr<'t>) -> Expr<'t> {
        Expr::PrefixExpr(node)
    }
}

impl<'t> From<RangeExpr<'t>> for Expr<'t> {
    #[inline]
    fn from(node: RangeExpr<'t>) -> Expr<'t> {
        Expr::RangeExpr(node)
    }
}

impl<'t> From<RecordExpr<'t>> for Expr<'t> {
    #[inline]
    fn from(node: RecordExpr<'t>) -> Expr<'t> {
        Expr::RecordExpr(node)
    }
}

impl<'t> From<RefExpr<'t>> for Expr<'t> {
    #[inline]
    fn from(node: RefExpr<'t>) -> Expr<'t> {
        Expr::RefExpr(node)
    }
}

impl<'t> From<ReturnExpr<'t>> for Expr<'t> {
    #[inline]
    fn from(node: ReturnExpr<'t>) -> Expr<'t> {
        Expr::ReturnExpr(node)
    }
}

impl<'t> From<TryExpr<'t>> for Expr<'t> {
    #[inline]
    fn from(node: TryExpr<'t>) -> Expr<'t> {
        Expr::TryExpr(node)
    }
}

impl<'t> From<TupleExpr<'t>> for Expr<'t> {
    #[inline]
    fn from(node: TupleExpr<'t>) -> Expr<'t> {
        Expr::TupleExpr(node)
    }
}

impl<'t> From<UnderscoreExpr<'t>> for Expr<'t> {
    #[inline]
    fn from(node: UnderscoreExpr<'t>) -> Expr<'t> {
        Expr::UnderscoreExpr(node)
    }
}

impl<'t> From<UnsafeBinderCastExpr<'t>> for Expr<'t> {
    #[inline]
    fn from(node: UnsafeBinderCastExpr<'t>) -> Expr<'t> {
        Expr::UnsafeBinderCastExpr(node)
    }
}

impl<'t> From<WhileExpr<'t>> for Expr<'t> {
    #[inline]
    fn from(node: WhileExpr<'t>) -> Expr<'t> {
        Expr::WhileExpr(node)
    }
}

impl<'t> From<YeetExpr<'t>> for Expr<'t> {
    #[inline]
    fn from(node: YeetExpr<'t>) -> Expr<'t> {
        Expr::YeetExpr(node)
    }
}

impl<'t> From<YieldExpr<'t>> for Expr<'t> {
    #[inline]
    fn from(node: YieldExpr<'t>) -> Expr<'t> {
        Expr::YieldExpr(node)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ExternItem<'t> {
    Fn(Fn<'t>),
    MacroCall(MacroCall<'t>),
    Static(Static<'t>),
    TypeAlias(TypeAlias<'t>),
}

impl<'t> core::fmt::Display for ExternItem<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::ExternItem {
    type Of<'t> = ExternItem<'t>;
}

impl<'t> ast::HasAttrs<'t> for ExternItem<'t> {}

impl<'t> AstNode<'t> for ExternItem<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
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
    fn syntax(&self) -> Node<'t> {
        match self {
            Self::Fn(it) => it.syntax(),
            Self::MacroCall(it) => it.syntax(),
            Self::Static(it) => it.syntax(),
            Self::TypeAlias(it) => it.syntax(),
        }
    }
}

impl<'t> From<Fn<'t>> for ExternItem<'t> {
    #[inline]
    fn from(node: Fn<'t>) -> ExternItem<'t> {
        ExternItem::Fn(node)
    }
}

impl<'t> From<MacroCall<'t>> for ExternItem<'t> {
    #[inline]
    fn from(node: MacroCall<'t>) -> ExternItem<'t> {
        ExternItem::MacroCall(node)
    }
}

impl<'t> From<Static<'t>> for ExternItem<'t> {
    #[inline]
    fn from(node: Static<'t>) -> ExternItem<'t> {
        ExternItem::Static(node)
    }
}

impl<'t> From<TypeAlias<'t>> for ExternItem<'t> {
    #[inline]
    fn from(node: TypeAlias<'t>) -> ExternItem<'t> {
        ExternItem::TypeAlias(node)
    }
}

impl<'t> From<ExternItem<'t>> for Item<'t> {
    fn from(item: ExternItem<'t>) -> Self {
        match item {
            ExternItem::Fn(it) => Self::Fn(it),
            ExternItem::MacroCall(it) => Self::MacroCall(it),
            ExternItem::Static(it) => Self::Static(it),
            ExternItem::TypeAlias(it) => Self::TypeAlias(it),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum FieldList<'t> {
    RecordFieldList(RecordFieldList<'t>),
    TupleFieldList(TupleFieldList<'t>),
}

impl<'t> core::fmt::Display for FieldList<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::FieldList {
    type Of<'t> = FieldList<'t>;
}

impl<'t> AstNode<'t> for FieldList<'t> {
    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(kind, SyntaxKind::RECORD_FIELD_LIST | SyntaxKind::TUPLE_FIELD_LIST)
    }

    #[inline]
    fn cast(syntax: Node<'t>) -> Option<Self> {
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
    fn syntax(&self) -> Node<'t> {
        match self {
            Self::RecordFieldList(it) => it.syntax(),
            Self::TupleFieldList(it) => it.syntax(),
        }
    }
}

impl<'t> From<RecordFieldList<'t>> for FieldList<'t> {
    #[inline]
    fn from(node: RecordFieldList<'t>) -> FieldList<'t> {
        FieldList::RecordFieldList(node)
    }
}

impl<'t> From<TupleFieldList<'t>> for FieldList<'t> {
    #[inline]
    fn from(node: TupleFieldList<'t>) -> FieldList<'t> {
        FieldList::TupleFieldList(node)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum GenericArg<'t> {
    AssocTypeArg(AssocTypeArg<'t>),
    ConstArg(ConstArg<'t>),
    LifetimeArg(LifetimeArg<'t>),
    TypeArg(TypeArg<'t>),
}

impl<'t> core::fmt::Display for GenericArg<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::GenericArg {
    type Of<'t> = GenericArg<'t>;
}

impl<'t> AstNode<'t> for GenericArg<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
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
    fn syntax(&self) -> Node<'t> {
        match self {
            Self::AssocTypeArg(it) => it.syntax(),
            Self::ConstArg(it) => it.syntax(),
            Self::LifetimeArg(it) => it.syntax(),
            Self::TypeArg(it) => it.syntax(),
        }
    }
}

impl<'t> From<AssocTypeArg<'t>> for GenericArg<'t> {
    #[inline]
    fn from(node: AssocTypeArg<'t>) -> GenericArg<'t> {
        GenericArg::AssocTypeArg(node)
    }
}

impl<'t> From<ConstArg<'t>> for GenericArg<'t> {
    #[inline]
    fn from(node: ConstArg<'t>) -> GenericArg<'t> {
        GenericArg::ConstArg(node)
    }
}

impl<'t> From<LifetimeArg<'t>> for GenericArg<'t> {
    #[inline]
    fn from(node: LifetimeArg<'t>) -> GenericArg<'t> {
        GenericArg::LifetimeArg(node)
    }
}

impl<'t> From<TypeArg<'t>> for GenericArg<'t> {
    #[inline]
    fn from(node: TypeArg<'t>) -> GenericArg<'t> {
        GenericArg::TypeArg(node)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum GenericParam<'t> {
    ConstParam(ConstParam<'t>),
    LifetimeParam(LifetimeParam<'t>),
    TypeParam(TypeParam<'t>),
}

impl<'t> core::fmt::Display for GenericParam<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::GenericParam {
    type Of<'t> = GenericParam<'t>;
}

impl<'t> ast::HasAttrs<'t> for GenericParam<'t> {}

impl<'t> AstNode<'t> for GenericParam<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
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
    fn syntax(&self) -> Node<'t> {
        match self {
            Self::ConstParam(it) => it.syntax(),
            Self::LifetimeParam(it) => it.syntax(),
            Self::TypeParam(it) => it.syntax(),
        }
    }
}

impl<'t> From<ConstParam<'t>> for GenericParam<'t> {
    #[inline]
    fn from(node: ConstParam<'t>) -> GenericParam<'t> {
        GenericParam::ConstParam(node)
    }
}

impl<'t> From<LifetimeParam<'t>> for GenericParam<'t> {
    #[inline]
    fn from(node: LifetimeParam<'t>) -> GenericParam<'t> {
        GenericParam::LifetimeParam(node)
    }
}

impl<'t> From<TypeParam<'t>> for GenericParam<'t> {
    #[inline]
    fn from(node: TypeParam<'t>) -> GenericParam<'t> {
        GenericParam::TypeParam(node)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Item<'t> {
    AsmExpr(AsmExpr<'t>),
    Const(Const<'t>),
    Enum(Enum<'t>),
    ExternBlock(ExternBlock<'t>),
    ExternCrate(ExternCrate<'t>),
    Fn(Fn<'t>),
    Impl(Impl<'t>),
    MacroCall(MacroCall<'t>),
    MacroDef(MacroDef<'t>),
    MacroRules(MacroRules<'t>),
    Module(Module<'t>),
    Static(Static<'t>),
    Struct(Struct<'t>),
    Trait(Trait<'t>),
    TypeAlias(TypeAlias<'t>),
    Union(Union<'t>),
    Use(Use<'t>),
}

impl<'t> core::fmt::Display for Item<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::Item {
    type Of<'t> = Item<'t>;
}

impl<'t> ast::HasAttrs<'t> for Item<'t> {}

impl<'t> AstNode<'t> for Item<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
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
    fn syntax(&self) -> Node<'t> {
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

impl<'t> From<AsmExpr<'t>> for Item<'t> {
    #[inline]
    fn from(node: AsmExpr<'t>) -> Item<'t> {
        Item::AsmExpr(node)
    }
}

impl<'t> From<Const<'t>> for Item<'t> {
    #[inline]
    fn from(node: Const<'t>) -> Item<'t> {
        Item::Const(node)
    }
}

impl<'t> From<Enum<'t>> for Item<'t> {
    #[inline]
    fn from(node: Enum<'t>) -> Item<'t> {
        Item::Enum(node)
    }
}

impl<'t> From<ExternBlock<'t>> for Item<'t> {
    #[inline]
    fn from(node: ExternBlock<'t>) -> Item<'t> {
        Item::ExternBlock(node)
    }
}

impl<'t> From<ExternCrate<'t>> for Item<'t> {
    #[inline]
    fn from(node: ExternCrate<'t>) -> Item<'t> {
        Item::ExternCrate(node)
    }
}

impl<'t> From<Fn<'t>> for Item<'t> {
    #[inline]
    fn from(node: Fn<'t>) -> Item<'t> {
        Item::Fn(node)
    }
}

impl<'t> From<Impl<'t>> for Item<'t> {
    #[inline]
    fn from(node: Impl<'t>) -> Item<'t> {
        Item::Impl(node)
    }
}

impl<'t> From<MacroCall<'t>> for Item<'t> {
    #[inline]
    fn from(node: MacroCall<'t>) -> Item<'t> {
        Item::MacroCall(node)
    }
}

impl<'t> From<MacroDef<'t>> for Item<'t> {
    #[inline]
    fn from(node: MacroDef<'t>) -> Item<'t> {
        Item::MacroDef(node)
    }
}

impl<'t> From<MacroRules<'t>> for Item<'t> {
    #[inline]
    fn from(node: MacroRules<'t>) -> Item<'t> {
        Item::MacroRules(node)
    }
}

impl<'t> From<Module<'t>> for Item<'t> {
    #[inline]
    fn from(node: Module<'t>) -> Item<'t> {
        Item::Module(node)
    }
}

impl<'t> From<Static<'t>> for Item<'t> {
    #[inline]
    fn from(node: Static<'t>) -> Item<'t> {
        Item::Static(node)
    }
}

impl<'t> From<Struct<'t>> for Item<'t> {
    #[inline]
    fn from(node: Struct<'t>) -> Item<'t> {
        Item::Struct(node)
    }
}

impl<'t> From<Trait<'t>> for Item<'t> {
    #[inline]
    fn from(node: Trait<'t>) -> Item<'t> {
        Item::Trait(node)
    }
}

impl<'t> From<TypeAlias<'t>> for Item<'t> {
    #[inline]
    fn from(node: TypeAlias<'t>) -> Item<'t> {
        Item::TypeAlias(node)
    }
}

impl<'t> From<Union<'t>> for Item<'t> {
    #[inline]
    fn from(node: Union<'t>) -> Item<'t> {
        Item::Union(node)
    }
}

impl<'t> From<Use<'t>> for Item<'t> {
    #[inline]
    fn from(node: Use<'t>) -> Item<'t> {
        Item::Use(node)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Meta<'t> {
    CfgAttrMeta(CfgAttrMeta<'t>),
    CfgMeta(CfgMeta<'t>),
    KeyValueMeta(KeyValueMeta<'t>),
    PathMeta(PathMeta<'t>),
    TokenTreeMeta(TokenTreeMeta<'t>),
    UnsafeMeta(UnsafeMeta<'t>),
}

impl<'t> core::fmt::Display for Meta<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::Meta {
    type Of<'t> = Meta<'t>;
}

impl<'t> AstNode<'t> for Meta<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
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
    fn syntax(&self) -> Node<'t> {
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

impl<'t> From<CfgAttrMeta<'t>> for Meta<'t> {
    #[inline]
    fn from(node: CfgAttrMeta<'t>) -> Meta<'t> {
        Meta::CfgAttrMeta(node)
    }
}

impl<'t> From<CfgMeta<'t>> for Meta<'t> {
    #[inline]
    fn from(node: CfgMeta<'t>) -> Meta<'t> {
        Meta::CfgMeta(node)
    }
}

impl<'t> From<KeyValueMeta<'t>> for Meta<'t> {
    #[inline]
    fn from(node: KeyValueMeta<'t>) -> Meta<'t> {
        Meta::KeyValueMeta(node)
    }
}

impl<'t> From<PathMeta<'t>> for Meta<'t> {
    #[inline]
    fn from(node: PathMeta<'t>) -> Meta<'t> {
        Meta::PathMeta(node)
    }
}

impl<'t> From<TokenTreeMeta<'t>> for Meta<'t> {
    #[inline]
    fn from(node: TokenTreeMeta<'t>) -> Meta<'t> {
        Meta::TokenTreeMeta(node)
    }
}

impl<'t> From<UnsafeMeta<'t>> for Meta<'t> {
    #[inline]
    fn from(node: UnsafeMeta<'t>) -> Meta<'t> {
        Meta::UnsafeMeta(node)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Pat<'t> {
    BoxPat(BoxPat<'t>),
    CfgPredPat(CfgPredPat<'t>),
    ConstBlockPat(ConstBlockPat<'t>),
    DerefPat(DerefPat<'t>),
    GuardPat(GuardPat<'t>),
    IdentPat(IdentPat<'t>),
    LiteralPat(LiteralPat<'t>),
    MacroPat(MacroPat<'t>),
    NotNull(NotNull<'t>),
    OrPat(OrPat<'t>),
    ParenPat(ParenPat<'t>),
    PathPat(PathPat<'t>),
    RangePat(RangePat<'t>),
    RecordPat(RecordPat<'t>),
    RefPat(RefPat<'t>),
    RestPat(RestPat<'t>),
    SlicePat(SlicePat<'t>),
    TuplePat(TuplePat<'t>),
    TupleStructPat(TupleStructPat<'t>),
    WildcardPat(WildcardPat<'t>),
}

impl<'t> core::fmt::Display for Pat<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::Pat {
    type Of<'t> = Pat<'t>;
}

impl<'t> AstNode<'t> for Pat<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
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
    fn syntax(&self) -> Node<'t> {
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

impl<'t> From<BoxPat<'t>> for Pat<'t> {
    #[inline]
    fn from(node: BoxPat<'t>) -> Pat<'t> {
        Pat::BoxPat(node)
    }
}

impl<'t> From<CfgPredPat<'t>> for Pat<'t> {
    #[inline]
    fn from(node: CfgPredPat<'t>) -> Pat<'t> {
        Pat::CfgPredPat(node)
    }
}

impl<'t> From<ConstBlockPat<'t>> for Pat<'t> {
    #[inline]
    fn from(node: ConstBlockPat<'t>) -> Pat<'t> {
        Pat::ConstBlockPat(node)
    }
}

impl<'t> From<DerefPat<'t>> for Pat<'t> {
    #[inline]
    fn from(node: DerefPat<'t>) -> Pat<'t> {
        Pat::DerefPat(node)
    }
}

impl<'t> From<GuardPat<'t>> for Pat<'t> {
    #[inline]
    fn from(node: GuardPat<'t>) -> Pat<'t> {
        Pat::GuardPat(node)
    }
}

impl<'t> From<IdentPat<'t>> for Pat<'t> {
    #[inline]
    fn from(node: IdentPat<'t>) -> Pat<'t> {
        Pat::IdentPat(node)
    }
}

impl<'t> From<LiteralPat<'t>> for Pat<'t> {
    #[inline]
    fn from(node: LiteralPat<'t>) -> Pat<'t> {
        Pat::LiteralPat(node)
    }
}

impl<'t> From<MacroPat<'t>> for Pat<'t> {
    #[inline]
    fn from(node: MacroPat<'t>) -> Pat<'t> {
        Pat::MacroPat(node)
    }
}

impl<'t> From<NotNull<'t>> for Pat<'t> {
    #[inline]
    fn from(node: NotNull<'t>) -> Pat<'t> {
        Pat::NotNull(node)
    }
}

impl<'t> From<OrPat<'t>> for Pat<'t> {
    #[inline]
    fn from(node: OrPat<'t>) -> Pat<'t> {
        Pat::OrPat(node)
    }
}

impl<'t> From<ParenPat<'t>> for Pat<'t> {
    #[inline]
    fn from(node: ParenPat<'t>) -> Pat<'t> {
        Pat::ParenPat(node)
    }
}

impl<'t> From<PathPat<'t>> for Pat<'t> {
    #[inline]
    fn from(node: PathPat<'t>) -> Pat<'t> {
        Pat::PathPat(node)
    }
}

impl<'t> From<RangePat<'t>> for Pat<'t> {
    #[inline]
    fn from(node: RangePat<'t>) -> Pat<'t> {
        Pat::RangePat(node)
    }
}

impl<'t> From<RecordPat<'t>> for Pat<'t> {
    #[inline]
    fn from(node: RecordPat<'t>) -> Pat<'t> {
        Pat::RecordPat(node)
    }
}

impl<'t> From<RefPat<'t>> for Pat<'t> {
    #[inline]
    fn from(node: RefPat<'t>) -> Pat<'t> {
        Pat::RefPat(node)
    }
}

impl<'t> From<RestPat<'t>> for Pat<'t> {
    #[inline]
    fn from(node: RestPat<'t>) -> Pat<'t> {
        Pat::RestPat(node)
    }
}

impl<'t> From<SlicePat<'t>> for Pat<'t> {
    #[inline]
    fn from(node: SlicePat<'t>) -> Pat<'t> {
        Pat::SlicePat(node)
    }
}

impl<'t> From<TuplePat<'t>> for Pat<'t> {
    #[inline]
    fn from(node: TuplePat<'t>) -> Pat<'t> {
        Pat::TuplePat(node)
    }
}

impl<'t> From<TupleStructPat<'t>> for Pat<'t> {
    #[inline]
    fn from(node: TupleStructPat<'t>) -> Pat<'t> {
        Pat::TupleStructPat(node)
    }
}

impl<'t> From<WildcardPat<'t>> for Pat<'t> {
    #[inline]
    fn from(node: WildcardPat<'t>) -> Pat<'t> {
        Pat::WildcardPat(node)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Type<'t> {
    ArrayType(ArrayType<'t>),
    DynTraitType(DynTraitType<'t>),
    FnPtrType(FnPtrType<'t>),
    ForType(ForType<'t>),
    ImplTraitType(ImplTraitType<'t>),
    InferType(InferType<'t>),
    MacroType(MacroType<'t>),
    NeverType(NeverType<'t>),
    ParenType(ParenType<'t>),
    PathType(PathType<'t>),
    PatternType(PatternType<'t>),
    PtrType(PtrType<'t>),
    RefType(RefType<'t>),
    SliceType(SliceType<'t>),
    TupleType(TupleType<'t>),
    UnionType(UnionType<'t>),
    RecordType(RecordType<'t>),
    UnsafeBinderType(UnsafeBinderType<'t>),
}

impl<'t> core::fmt::Display for Type<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::Type {
    type Of<'t> = Type<'t>;
}

impl<'t> AstNode<'t> for Type<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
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
    fn syntax(&self) -> Node<'t> {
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

impl<'t> From<ArrayType<'t>> for Type<'t> {
    #[inline]
    fn from(node: ArrayType<'t>) -> Type<'t> {
        Type::ArrayType(node)
    }
}

impl<'t> From<DynTraitType<'t>> for Type<'t> {
    #[inline]
    fn from(node: DynTraitType<'t>) -> Type<'t> {
        Type::DynTraitType(node)
    }
}

impl<'t> From<FnPtrType<'t>> for Type<'t> {
    #[inline]
    fn from(node: FnPtrType<'t>) -> Type<'t> {
        Type::FnPtrType(node)
    }
}

impl<'t> From<ForType<'t>> for Type<'t> {
    #[inline]
    fn from(node: ForType<'t>) -> Type<'t> {
        Type::ForType(node)
    }
}

impl<'t> From<ImplTraitType<'t>> for Type<'t> {
    #[inline]
    fn from(node: ImplTraitType<'t>) -> Type<'t> {
        Type::ImplTraitType(node)
    }
}

impl<'t> From<InferType<'t>> for Type<'t> {
    #[inline]
    fn from(node: InferType<'t>) -> Type<'t> {
        Type::InferType(node)
    }
}

impl<'t> From<MacroType<'t>> for Type<'t> {
    #[inline]
    fn from(node: MacroType<'t>) -> Type<'t> {
        Type::MacroType(node)
    }
}

impl<'t> From<NeverType<'t>> for Type<'t> {
    #[inline]
    fn from(node: NeverType<'t>) -> Type<'t> {
        Type::NeverType(node)
    }
}

impl<'t> From<ParenType<'t>> for Type<'t> {
    #[inline]
    fn from(node: ParenType<'t>) -> Type<'t> {
        Type::ParenType(node)
    }
}

impl<'t> From<PathType<'t>> for Type<'t> {
    #[inline]
    fn from(node: PathType<'t>) -> Type<'t> {
        Type::PathType(node)
    }
}

impl<'t> From<PatternType<'t>> for Type<'t> {
    #[inline]
    fn from(node: PatternType<'t>) -> Type<'t> {
        Type::PatternType(node)
    }
}

impl<'t> From<PtrType<'t>> for Type<'t> {
    #[inline]
    fn from(node: PtrType<'t>) -> Type<'t> {
        Type::PtrType(node)
    }
}

impl<'t> From<RefType<'t>> for Type<'t> {
    #[inline]
    fn from(node: RefType<'t>) -> Type<'t> {
        Type::RefType(node)
    }
}

impl<'t> From<SliceType<'t>> for Type<'t> {
    #[inline]
    fn from(node: SliceType<'t>) -> Type<'t> {
        Type::SliceType(node)
    }
}

impl<'t> From<TupleType<'t>> for Type<'t> {
    #[inline]
    fn from(node: TupleType<'t>) -> Type<'t> {
        Type::TupleType(node)
    }
}

impl<'t> From<UnionType<'t>> for Type<'t> {
    #[inline]
    fn from(node: UnionType<'t>) -> Type<'t> {
        Type::UnionType(node)
    }
}

impl<'t> From<RecordType<'t>> for Type<'t> {
    #[inline]
    fn from(node: RecordType<'t>) -> Type<'t> {
        Type::RecordType(node)
    }
}

impl<'t> From<UnsafeBinderType<'t>> for Type<'t> {
    #[inline]
    fn from(node: UnsafeBinderType<'t>) -> Type<'t> {
        Type::UnsafeBinderType(node)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum UseBoundGenericArg<'t> {
    Lifetime(Lifetime<'t>),
    NameRef(NameRef<'t>),
}

impl<'t> core::fmt::Display for UseBoundGenericArg<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::UseBoundGenericArg {
    type Of<'t> = UseBoundGenericArg<'t>;
}

impl<'t> AstNode<'t> for UseBoundGenericArg<'t> {
    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(kind, SyntaxKind::LIFETIME | SyntaxKind::NAME_REF)
    }

    #[inline]
    fn cast(syntax: Node<'t>) -> Option<Self> {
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
    fn syntax(&self) -> Node<'t> {
        match self {
            Self::Lifetime(it) => it.syntax(),
            Self::NameRef(it) => it.syntax(),
        }
    }
}

impl<'t> From<Lifetime<'t>> for UseBoundGenericArg<'t> {
    #[inline]
    fn from(node: Lifetime<'t>) -> UseBoundGenericArg<'t> {
        UseBoundGenericArg::Lifetime(node)
    }
}

impl<'t> From<NameRef<'t>> for UseBoundGenericArg<'t> {
    #[inline]
    fn from(node: NameRef<'t>) -> UseBoundGenericArg<'t> {
        UseBoundGenericArg::NameRef(node)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum VariantDef<'t> {
    Struct(Struct<'t>),
    Union(Union<'t>),
    Variant(Variant<'t>),
}

impl<'t> core::fmt::Display for VariantDef<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::VariantDef {
    type Of<'t> = VariantDef<'t>;
}

impl<'t> ast::HasAttrs<'t> for VariantDef<'t> {}
impl<'t> ast::HasName<'t> for VariantDef<'t> {}
impl<'t> ast::HasVisibility<'t> for VariantDef<'t> {}

impl<'t> AstNode<'t> for VariantDef<'t> {
    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(kind, SyntaxKind::STRUCT | SyntaxKind::UNION | SyntaxKind::VARIANT)
    }

    #[inline]
    fn cast(syntax: Node<'t>) -> Option<Self> {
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
    fn syntax(&self) -> Node<'t> {
        match self {
            Self::Struct(it) => it.syntax(),
            Self::Union(it) => it.syntax(),
            Self::Variant(it) => it.syntax(),
        }
    }
}

impl<'t> From<Struct<'t>> for VariantDef<'t> {
    #[inline]
    fn from(node: Struct<'t>) -> VariantDef<'t> {
        VariantDef::Struct(node)
    }
}

impl<'t> From<Union<'t>> for VariantDef<'t> {
    #[inline]
    fn from(node: Union<'t>) -> VariantDef<'t> {
        VariantDef::Union(node)
    }
}

impl<'t> From<Variant<'t>> for VariantDef<'t> {
    #[inline]
    fn from(node: Variant<'t>) -> VariantDef<'t> {
        VariantDef::Variant(node)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct AnyHasArgList<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for AnyHasArgList<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::AnyHasArgList {
    type Of<'t> = AnyHasArgList<'t>;
}

impl<'t> ast::HasArgList<'t> for AnyHasArgList<'t> {}

impl<'t> AnyHasArgList<'t> {
    #[inline]
    pub fn new<T: ast::HasArgList<'t>>(node: T) -> AnyHasArgList<'t> {
        AnyHasArgList { syntax: node.syntax() }
    }
}

impl<'t> AstNode<'t> for AnyHasArgList<'t> {
    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(kind, CALL_EXPR | METHOD_CALL_EXPR)
    }

    #[inline]
    fn cast(syntax: Node<'t>) -> Option<Self> {
        Self::can_cast(syntax.kind()).then_some(AnyHasArgList { syntax })
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> From<CallExpr<'t>> for AnyHasArgList<'t> {
    #[inline]
    fn from(node: CallExpr<'t>) -> AnyHasArgList<'t> {
        AnyHasArgList { syntax: node.syntax }
    }
}

impl<'t> From<MethodCallExpr<'t>> for AnyHasArgList<'t> {
    #[inline]
    fn from(node: MethodCallExpr<'t>) -> AnyHasArgList<'t> {
        AnyHasArgList { syntax: node.syntax }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct AnyHasAttrs<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for AnyHasAttrs<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::AnyHasAttrs {
    type Of<'t> = AnyHasAttrs<'t>;
}

impl<'t> ast::HasAttrs<'t> for AnyHasAttrs<'t> {}

impl<'t> AnyHasAttrs<'t> {
    #[inline]
    pub fn new<T: ast::HasAttrs<'t>>(node: T) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax() }
    }
}

impl<'t> AstNode<'t> for AnyHasAttrs<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        Self::can_cast(syntax.kind()).then_some(AnyHasAttrs { syntax })
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> From<ArrayExpr<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: ArrayExpr<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<AsmClobberAbi<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: AsmClobberAbi<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<AsmExpr<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: AsmExpr<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<AsmOperandNamed<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: AsmOperandNamed<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<AsmOptions<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: AsmOptions<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<AssocItemList<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: AssocItemList<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<AwaitExpr<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: AwaitExpr<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<BecomeExpr<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: BecomeExpr<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<BinExpr<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: BinExpr<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<BlockExpr<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: BlockExpr<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<BreakExpr<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: BreakExpr<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<CallExpr<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: CallExpr<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<CastExpr<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: CastExpr<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<ClosureExpr<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: ClosureExpr<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<Const<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: Const<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<ConstParam<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: ConstParam<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<ContinueExpr<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: ContinueExpr<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<Enum<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: Enum<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<ExternBlock<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: ExternBlock<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<ExternCrate<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: ExternCrate<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<ExternItemList<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: ExternItemList<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<FieldExpr<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: FieldExpr<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<Fn<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: Fn<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<ForExpr<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: ForExpr<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<FormatArgsExpr<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: FormatArgsExpr<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<IdentPat<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: IdentPat<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<IfExpr<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: IfExpr<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<Impl<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: Impl<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<IndexExpr<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: IndexExpr<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<ItemList<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: ItemList<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<LetExpr<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: LetExpr<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<LetStmt<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: LetStmt<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<LifetimeParam<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: LifetimeParam<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<Literal<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: Literal<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<LoopExpr<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: LoopExpr<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<MacroCall<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: MacroCall<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<MacroDef<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: MacroDef<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<MacroRules<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: MacroRules<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<MatchArm<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: MatchArm<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<MatchArmList<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: MatchArmList<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<MatchExpr<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: MatchExpr<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<MethodCallExpr<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: MethodCallExpr<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<Module<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: Module<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<OffsetOfExpr<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: OffsetOfExpr<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<Param<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: Param<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<ParenExpr<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: ParenExpr<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<PathExpr<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: PathExpr<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<PrefixExpr<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: PrefixExpr<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<RangeExpr<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: RangeExpr<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<RecordExpr<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: RecordExpr<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<RecordExprField<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: RecordExprField<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<RecordExprFieldList<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: RecordExprFieldList<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<RecordField<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: RecordField<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<RecordPatField<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: RecordPatField<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<RefExpr<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: RefExpr<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<RestPat<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: RestPat<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<ReturnExpr<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: ReturnExpr<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<SelfParam<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: SelfParam<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<SourceFile<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: SourceFile<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<Static<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: Static<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<StmtList<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: StmtList<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<Struct<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: Struct<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<Trait<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: Trait<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<TryExpr<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: TryExpr<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<TupleExpr<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: TupleExpr<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<TupleField<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: TupleField<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<TypeAlias<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: TypeAlias<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<TypeParam<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: TypeParam<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<UnderscoreExpr<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: UnderscoreExpr<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<Union<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: Union<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<UnsafeBinderCastExpr<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: UnsafeBinderCastExpr<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<Use<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: Use<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<Variant<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: Variant<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<WhileExpr<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: WhileExpr<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<YeetExpr<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: YeetExpr<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

impl<'t> From<YieldExpr<'t>> for AnyHasAttrs<'t> {
    #[inline]
    fn from(node: YieldExpr<'t>) -> AnyHasAttrs<'t> {
        AnyHasAttrs { syntax: node.syntax }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct AnyHasGenericArgs<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for AnyHasGenericArgs<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::AnyHasGenericArgs {
    type Of<'t> = AnyHasGenericArgs<'t>;
}

impl<'t> ast::HasGenericArgs<'t> for AnyHasGenericArgs<'t> {}

impl<'t> AnyHasGenericArgs<'t> {
    #[inline]
    pub fn new<T: ast::HasGenericArgs<'t>>(node: T) -> AnyHasGenericArgs<'t> {
        AnyHasGenericArgs { syntax: node.syntax() }
    }
}

impl<'t> AstNode<'t> for AnyHasGenericArgs<'t> {
    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(kind, ASSOC_TYPE_ARG | METHOD_CALL_EXPR | PATH_SEGMENT)
    }

    #[inline]
    fn cast(syntax: Node<'t>) -> Option<Self> {
        Self::can_cast(syntax.kind()).then_some(AnyHasGenericArgs { syntax })
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> From<AssocTypeArg<'t>> for AnyHasGenericArgs<'t> {
    #[inline]
    fn from(node: AssocTypeArg<'t>) -> AnyHasGenericArgs<'t> {
        AnyHasGenericArgs { syntax: node.syntax }
    }
}

impl<'t> From<MethodCallExpr<'t>> for AnyHasGenericArgs<'t> {
    #[inline]
    fn from(node: MethodCallExpr<'t>) -> AnyHasGenericArgs<'t> {
        AnyHasGenericArgs { syntax: node.syntax }
    }
}

impl<'t> From<PathSegment<'t>> for AnyHasGenericArgs<'t> {
    #[inline]
    fn from(node: PathSegment<'t>) -> AnyHasGenericArgs<'t> {
        AnyHasGenericArgs { syntax: node.syntax }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct AnyHasGenericParams<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for AnyHasGenericParams<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::AnyHasGenericParams {
    type Of<'t> = AnyHasGenericParams<'t>;
}

impl<'t> ast::HasGenericParams<'t> for AnyHasGenericParams<'t> {}

impl<'t> AnyHasGenericParams<'t> {
    #[inline]
    pub fn new<T: ast::HasGenericParams<'t>>(node: T) -> AnyHasGenericParams<'t> {
        AnyHasGenericParams { syntax: node.syntax() }
    }
}

impl<'t> AstNode<'t> for AnyHasGenericParams<'t> {
    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(kind, CONST | ENUM | FN | IMPL | STRUCT | TRAIT | TYPE_ALIAS | UNION)
    }

    #[inline]
    fn cast(syntax: Node<'t>) -> Option<Self> {
        Self::can_cast(syntax.kind()).then_some(AnyHasGenericParams { syntax })
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> From<Const<'t>> for AnyHasGenericParams<'t> {
    #[inline]
    fn from(node: Const<'t>) -> AnyHasGenericParams<'t> {
        AnyHasGenericParams { syntax: node.syntax }
    }
}

impl<'t> From<Enum<'t>> for AnyHasGenericParams<'t> {
    #[inline]
    fn from(node: Enum<'t>) -> AnyHasGenericParams<'t> {
        AnyHasGenericParams { syntax: node.syntax }
    }
}

impl<'t> From<Fn<'t>> for AnyHasGenericParams<'t> {
    #[inline]
    fn from(node: Fn<'t>) -> AnyHasGenericParams<'t> {
        AnyHasGenericParams { syntax: node.syntax }
    }
}

impl<'t> From<Impl<'t>> for AnyHasGenericParams<'t> {
    #[inline]
    fn from(node: Impl<'t>) -> AnyHasGenericParams<'t> {
        AnyHasGenericParams { syntax: node.syntax }
    }
}

impl<'t> From<Struct<'t>> for AnyHasGenericParams<'t> {
    #[inline]
    fn from(node: Struct<'t>) -> AnyHasGenericParams<'t> {
        AnyHasGenericParams { syntax: node.syntax }
    }
}

impl<'t> From<Trait<'t>> for AnyHasGenericParams<'t> {
    #[inline]
    fn from(node: Trait<'t>) -> AnyHasGenericParams<'t> {
        AnyHasGenericParams { syntax: node.syntax }
    }
}

impl<'t> From<TypeAlias<'t>> for AnyHasGenericParams<'t> {
    #[inline]
    fn from(node: TypeAlias<'t>) -> AnyHasGenericParams<'t> {
        AnyHasGenericParams { syntax: node.syntax }
    }
}

impl<'t> From<Union<'t>> for AnyHasGenericParams<'t> {
    #[inline]
    fn from(node: Union<'t>) -> AnyHasGenericParams<'t> {
        AnyHasGenericParams { syntax: node.syntax }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct AnyHasLoopBody<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for AnyHasLoopBody<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::AnyHasLoopBody {
    type Of<'t> = AnyHasLoopBody<'t>;
}

impl<'t> ast::HasLoopBody<'t> for AnyHasLoopBody<'t> {}

impl<'t> AnyHasLoopBody<'t> {
    #[inline]
    pub fn new<T: ast::HasLoopBody<'t>>(node: T) -> AnyHasLoopBody<'t> {
        AnyHasLoopBody { syntax: node.syntax() }
    }
}

impl<'t> AstNode<'t> for AnyHasLoopBody<'t> {
    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(kind, FOR_EXPR | LOOP_EXPR | WHILE_EXPR)
    }

    #[inline]
    fn cast(syntax: Node<'t>) -> Option<Self> {
        Self::can_cast(syntax.kind()).then_some(AnyHasLoopBody { syntax })
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> From<ForExpr<'t>> for AnyHasLoopBody<'t> {
    #[inline]
    fn from(node: ForExpr<'t>) -> AnyHasLoopBody<'t> {
        AnyHasLoopBody { syntax: node.syntax }
    }
}

impl<'t> From<LoopExpr<'t>> for AnyHasLoopBody<'t> {
    #[inline]
    fn from(node: LoopExpr<'t>) -> AnyHasLoopBody<'t> {
        AnyHasLoopBody { syntax: node.syntax }
    }
}

impl<'t> From<WhileExpr<'t>> for AnyHasLoopBody<'t> {
    #[inline]
    fn from(node: WhileExpr<'t>) -> AnyHasLoopBody<'t> {
        AnyHasLoopBody { syntax: node.syntax }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct AnyHasModuleItem<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for AnyHasModuleItem<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::AnyHasModuleItem {
    type Of<'t> = AnyHasModuleItem<'t>;
}

impl<'t> ast::HasModuleItem<'t> for AnyHasModuleItem<'t> {}

impl<'t> AnyHasModuleItem<'t> {
    #[inline]
    pub fn new<T: ast::HasModuleItem<'t>>(node: T) -> AnyHasModuleItem<'t> {
        AnyHasModuleItem { syntax: node.syntax() }
    }
}

impl<'t> AstNode<'t> for AnyHasModuleItem<'t> {
    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(kind, ITEM_LIST | MACRO_ITEMS | SOURCE_FILE)
    }

    #[inline]
    fn cast(syntax: Node<'t>) -> Option<Self> {
        Self::can_cast(syntax.kind()).then_some(AnyHasModuleItem { syntax })
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> From<ItemList<'t>> for AnyHasModuleItem<'t> {
    #[inline]
    fn from(node: ItemList<'t>) -> AnyHasModuleItem<'t> {
        AnyHasModuleItem { syntax: node.syntax }
    }
}

impl<'t> From<MacroItems<'t>> for AnyHasModuleItem<'t> {
    #[inline]
    fn from(node: MacroItems<'t>) -> AnyHasModuleItem<'t> {
        AnyHasModuleItem { syntax: node.syntax }
    }
}

impl<'t> From<SourceFile<'t>> for AnyHasModuleItem<'t> {
    #[inline]
    fn from(node: SourceFile<'t>) -> AnyHasModuleItem<'t> {
        AnyHasModuleItem { syntax: node.syntax }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct AnyHasName<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for AnyHasName<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::AnyHasName {
    type Of<'t> = AnyHasName<'t>;
}

impl<'t> ast::HasName<'t> for AnyHasName<'t> {}

impl<'t> AnyHasName<'t> {
    #[inline]
    pub fn new<T: ast::HasName<'t>>(node: T) -> AnyHasName<'t> {
        AnyHasName { syntax: node.syntax() }
    }
}

impl<'t> AstNode<'t> for AnyHasName<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        Self::can_cast(syntax.kind()).then_some(AnyHasName { syntax })
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> From<AsmOperandNamed<'t>> for AnyHasName<'t> {
    #[inline]
    fn from(node: AsmOperandNamed<'t>) -> AnyHasName<'t> {
        AnyHasName { syntax: node.syntax }
    }
}

impl<'t> From<Const<'t>> for AnyHasName<'t> {
    #[inline]
    fn from(node: Const<'t>) -> AnyHasName<'t> {
        AnyHasName { syntax: node.syntax }
    }
}

impl<'t> From<ConstParam<'t>> for AnyHasName<'t> {
    #[inline]
    fn from(node: ConstParam<'t>) -> AnyHasName<'t> {
        AnyHasName { syntax: node.syntax }
    }
}

impl<'t> From<Enum<'t>> for AnyHasName<'t> {
    #[inline]
    fn from(node: Enum<'t>) -> AnyHasName<'t> {
        AnyHasName { syntax: node.syntax }
    }
}

impl<'t> From<Fn<'t>> for AnyHasName<'t> {
    #[inline]
    fn from(node: Fn<'t>) -> AnyHasName<'t> {
        AnyHasName { syntax: node.syntax }
    }
}

impl<'t> From<FormatArgsArg<'t>> for AnyHasName<'t> {
    #[inline]
    fn from(node: FormatArgsArg<'t>) -> AnyHasName<'t> {
        AnyHasName { syntax: node.syntax }
    }
}

impl<'t> From<IdentPat<'t>> for AnyHasName<'t> {
    #[inline]
    fn from(node: IdentPat<'t>) -> AnyHasName<'t> {
        AnyHasName { syntax: node.syntax }
    }
}

impl<'t> From<MacroDef<'t>> for AnyHasName<'t> {
    #[inline]
    fn from(node: MacroDef<'t>) -> AnyHasName<'t> {
        AnyHasName { syntax: node.syntax }
    }
}

impl<'t> From<MacroRules<'t>> for AnyHasName<'t> {
    #[inline]
    fn from(node: MacroRules<'t>) -> AnyHasName<'t> {
        AnyHasName { syntax: node.syntax }
    }
}

impl<'t> From<Module<'t>> for AnyHasName<'t> {
    #[inline]
    fn from(node: Module<'t>) -> AnyHasName<'t> {
        AnyHasName { syntax: node.syntax }
    }
}

impl<'t> From<RecordField<'t>> for AnyHasName<'t> {
    #[inline]
    fn from(node: RecordField<'t>) -> AnyHasName<'t> {
        AnyHasName { syntax: node.syntax }
    }
}

impl<'t> From<Rename<'t>> for AnyHasName<'t> {
    #[inline]
    fn from(node: Rename<'t>) -> AnyHasName<'t> {
        AnyHasName { syntax: node.syntax }
    }
}

impl<'t> From<SelfParam<'t>> for AnyHasName<'t> {
    #[inline]
    fn from(node: SelfParam<'t>) -> AnyHasName<'t> {
        AnyHasName { syntax: node.syntax }
    }
}

impl<'t> From<Static<'t>> for AnyHasName<'t> {
    #[inline]
    fn from(node: Static<'t>) -> AnyHasName<'t> {
        AnyHasName { syntax: node.syntax }
    }
}

impl<'t> From<Struct<'t>> for AnyHasName<'t> {
    #[inline]
    fn from(node: Struct<'t>) -> AnyHasName<'t> {
        AnyHasName { syntax: node.syntax }
    }
}

impl<'t> From<Trait<'t>> for AnyHasName<'t> {
    #[inline]
    fn from(node: Trait<'t>) -> AnyHasName<'t> {
        AnyHasName { syntax: node.syntax }
    }
}

impl<'t> From<TypeAlias<'t>> for AnyHasName<'t> {
    #[inline]
    fn from(node: TypeAlias<'t>) -> AnyHasName<'t> {
        AnyHasName { syntax: node.syntax }
    }
}

impl<'t> From<TypeParam<'t>> for AnyHasName<'t> {
    #[inline]
    fn from(node: TypeParam<'t>) -> AnyHasName<'t> {
        AnyHasName { syntax: node.syntax }
    }
}

impl<'t> From<Union<'t>> for AnyHasName<'t> {
    #[inline]
    fn from(node: Union<'t>) -> AnyHasName<'t> {
        AnyHasName { syntax: node.syntax }
    }
}

impl<'t> From<Variant<'t>> for AnyHasName<'t> {
    #[inline]
    fn from(node: Variant<'t>) -> AnyHasName<'t> {
        AnyHasName { syntax: node.syntax }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct AnyHasTypeBounds<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for AnyHasTypeBounds<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::AnyHasTypeBounds {
    type Of<'t> = AnyHasTypeBounds<'t>;
}

impl<'t> ast::HasTypeBounds<'t> for AnyHasTypeBounds<'t> {}

impl<'t> AnyHasTypeBounds<'t> {
    #[inline]
    pub fn new<T: ast::HasTypeBounds<'t>>(node: T) -> AnyHasTypeBounds<'t> {
        AnyHasTypeBounds { syntax: node.syntax() }
    }
}

impl<'t> AstNode<'t> for AnyHasTypeBounds<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        Self::can_cast(syntax.kind()).then_some(AnyHasTypeBounds { syntax })
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> From<AssocTypeArg<'t>> for AnyHasTypeBounds<'t> {
    #[inline]
    fn from(node: AssocTypeArg<'t>) -> AnyHasTypeBounds<'t> {
        AnyHasTypeBounds { syntax: node.syntax }
    }
}

impl<'t> From<LifetimeParam<'t>> for AnyHasTypeBounds<'t> {
    #[inline]
    fn from(node: LifetimeParam<'t>) -> AnyHasTypeBounds<'t> {
        AnyHasTypeBounds { syntax: node.syntax }
    }
}

impl<'t> From<Trait<'t>> for AnyHasTypeBounds<'t> {
    #[inline]
    fn from(node: Trait<'t>) -> AnyHasTypeBounds<'t> {
        AnyHasTypeBounds { syntax: node.syntax }
    }
}

impl<'t> From<TypeAlias<'t>> for AnyHasTypeBounds<'t> {
    #[inline]
    fn from(node: TypeAlias<'t>) -> AnyHasTypeBounds<'t> {
        AnyHasTypeBounds { syntax: node.syntax }
    }
}

impl<'t> From<TypeParam<'t>> for AnyHasTypeBounds<'t> {
    #[inline]
    fn from(node: TypeParam<'t>) -> AnyHasTypeBounds<'t> {
        AnyHasTypeBounds { syntax: node.syntax }
    }
}

impl<'t> From<WherePred<'t>> for AnyHasTypeBounds<'t> {
    #[inline]
    fn from(node: WherePred<'t>) -> AnyHasTypeBounds<'t> {
        AnyHasTypeBounds { syntax: node.syntax }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Copy)]
pub struct AnyHasVisibility<'t> {
    pub(crate) syntax: Node<'t>,
}

impl<'t> core::fmt::Display for AnyHasVisibility<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::AnyHasVisibility {
    type Of<'t> = AnyHasVisibility<'t>;
}

impl<'t> ast::HasVisibility<'t> for AnyHasVisibility<'t> {}

impl<'t> AnyHasVisibility<'t> {
    #[inline]
    pub fn new<T: ast::HasVisibility<'t>>(node: T) -> AnyHasVisibility<'t> {
        AnyHasVisibility { syntax: node.syntax() }
    }
}

impl<'t> AstNode<'t> for AnyHasVisibility<'t> {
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
    fn cast(syntax: Node<'t>) -> Option<Self> {
        Self::can_cast(syntax.kind()).then_some(AnyHasVisibility { syntax })
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        self.syntax
    }
}

impl<'t> From<Const<'t>> for AnyHasVisibility<'t> {
    #[inline]
    fn from(node: Const<'t>) -> AnyHasVisibility<'t> {
        AnyHasVisibility { syntax: node.syntax }
    }
}

impl<'t> From<Enum<'t>> for AnyHasVisibility<'t> {
    #[inline]
    fn from(node: Enum<'t>) -> AnyHasVisibility<'t> {
        AnyHasVisibility { syntax: node.syntax }
    }
}

impl<'t> From<ExternCrate<'t>> for AnyHasVisibility<'t> {
    #[inline]
    fn from(node: ExternCrate<'t>) -> AnyHasVisibility<'t> {
        AnyHasVisibility { syntax: node.syntax }
    }
}

impl<'t> From<Fn<'t>> for AnyHasVisibility<'t> {
    #[inline]
    fn from(node: Fn<'t>) -> AnyHasVisibility<'t> {
        AnyHasVisibility { syntax: node.syntax }
    }
}

impl<'t> From<Impl<'t>> for AnyHasVisibility<'t> {
    #[inline]
    fn from(node: Impl<'t>) -> AnyHasVisibility<'t> {
        AnyHasVisibility { syntax: node.syntax }
    }
}

impl<'t> From<MacroDef<'t>> for AnyHasVisibility<'t> {
    #[inline]
    fn from(node: MacroDef<'t>) -> AnyHasVisibility<'t> {
        AnyHasVisibility { syntax: node.syntax }
    }
}

impl<'t> From<MacroRules<'t>> for AnyHasVisibility<'t> {
    #[inline]
    fn from(node: MacroRules<'t>) -> AnyHasVisibility<'t> {
        AnyHasVisibility { syntax: node.syntax }
    }
}

impl<'t> From<Module<'t>> for AnyHasVisibility<'t> {
    #[inline]
    fn from(node: Module<'t>) -> AnyHasVisibility<'t> {
        AnyHasVisibility { syntax: node.syntax }
    }
}

impl<'t> From<RecordField<'t>> for AnyHasVisibility<'t> {
    #[inline]
    fn from(node: RecordField<'t>) -> AnyHasVisibility<'t> {
        AnyHasVisibility { syntax: node.syntax }
    }
}

impl<'t> From<Static<'t>> for AnyHasVisibility<'t> {
    #[inline]
    fn from(node: Static<'t>) -> AnyHasVisibility<'t> {
        AnyHasVisibility { syntax: node.syntax }
    }
}

impl<'t> From<Struct<'t>> for AnyHasVisibility<'t> {
    #[inline]
    fn from(node: Struct<'t>) -> AnyHasVisibility<'t> {
        AnyHasVisibility { syntax: node.syntax }
    }
}

impl<'t> From<Trait<'t>> for AnyHasVisibility<'t> {
    #[inline]
    fn from(node: Trait<'t>) -> AnyHasVisibility<'t> {
        AnyHasVisibility { syntax: node.syntax }
    }
}

impl<'t> From<TupleField<'t>> for AnyHasVisibility<'t> {
    #[inline]
    fn from(node: TupleField<'t>) -> AnyHasVisibility<'t> {
        AnyHasVisibility { syntax: node.syntax }
    }
}

impl<'t> From<TypeAlias<'t>> for AnyHasVisibility<'t> {
    #[inline]
    fn from(node: TypeAlias<'t>) -> AnyHasVisibility<'t> {
        AnyHasVisibility { syntax: node.syntax }
    }
}

impl<'t> From<Union<'t>> for AnyHasVisibility<'t> {
    #[inline]
    fn from(node: Union<'t>) -> AnyHasVisibility<'t> {
        AnyHasVisibility { syntax: node.syntax }
    }
}

impl<'t> From<Use<'t>> for AnyHasVisibility<'t> {
    #[inline]
    fn from(node: Use<'t>) -> AnyHasVisibility<'t> {
        AnyHasVisibility { syntax: node.syntax }
    }
}

impl<'t> From<Variant<'t>> for AnyHasVisibility<'t> {
    #[inline]
    fn from(node: Variant<'t>) -> AnyHasVisibility<'t> {
        AnyHasVisibility { syntax: node.syntax }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Stmt<'t> {
    ExprStmt(ExprStmt<'t>),
    Item(Item<'t>),
    LetStmt(LetStmt<'t>),
}

impl<'t> core::fmt::Display for Stmt<'t> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.syntax(), f)
    }
}

impl crate::view::Typed for crate::ast::Stmt {
    type Of<'t> = Stmt<'t>;
}

impl<'t> From<ExprStmt<'t>> for Stmt<'t> {
    #[inline]
    fn from(node: ExprStmt<'t>) -> Stmt<'t> {
        Stmt::ExprStmt(node)
    }
}

impl<'t> From<Item<'t>> for Stmt<'t> {
    #[inline]
    fn from(node: Item<'t>) -> Stmt<'t> {
        Stmt::Item(node)
    }
}

impl<'t> From<LetStmt<'t>> for Stmt<'t> {
    #[inline]
    fn from(node: LetStmt<'t>) -> Stmt<'t> {
        Stmt::LetStmt(node)
    }
}

impl<'t> UnionType<'t> {
    /// The members, as written (`#![blaze::error_unions]`).
    #[inline]
    pub fn types(self) -> AstChildren<'t, Type<'t>> { support::children(self.syntax) }
}

impl<'t> RecordType<'t> {
    /// The fields, as written (`#![blaze::records]`).
    #[inline]
    pub fn record_field_list(self) -> Option<RecordFieldList<'t>> { support::child(self.syntax) }
}
