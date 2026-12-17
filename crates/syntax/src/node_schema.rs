//! Grammar shared by owned AST nodes and borrowed views.
//! Each node lists its kind, marker traits, then its single children, lists and tokens.
//! Enum order determines discriminants. Stmt also contains Item, so its cast is hand-written.
//! A choice marked `=> Item` converts each variant to its namesake in Item.

macro_rules! syntax_nodes {
    // Both generated choices and hand-written enums dispatch by the same syntax kinds.
    (@variants $node:ty, $syntax:ty; $($kind:ident => $variant:ident($ty:ident)),+) => {
        #[inline]
        fn can_cast(kind: SyntaxKind) -> bool {
            matches!(kind, $(SyntaxKind::$kind)|+)
        }

        #[inline]
        fn cast(syntax: $node) -> Option<Self> {
            let kind = syntax.kind();
            $(if kind == SyntaxKind::$kind { return Some(Self::$variant(ast::$ty { syntax })); })+
            None
        }

        #[inline]
        fn syntax(&self) -> $syntax {
            match self {
                $(Self::$variant(it) => it.syntax(),)+
            }
        }
    };
    // Only borrowed nodes are Copy. They supply the owned node's typed projection.
    (@node $name:ident $(<$lt:lifetime>)?, $handle:ty $(, $copy:ident)?) => {
        #[derive(Debug, Clone, PartialEq, Eq, Hash $(, $copy)?)]
        pub struct $name $(<$lt>)? {
            pub(crate) syntax: $handle,
        }
        syntax_nodes!(@display $name $(<$lt>)?);
    };
    (@display $name:ident $(<$lt:lifetime>)?) => {
        impl $(<$lt>)? core::fmt::Display for $name $(<$lt>)? {
            fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
                core::fmt::Display::fmt(&self.syntax(), f)
            }
        }
        $(
            impl $crate::view::Typed for $crate::ast::$name {
                type Of<$lt> = $name<$lt>;
            }
        )?
    };
    ($node:ident, $choice:ident, $any:ident) => {
        $node! { Abi ABI []
            token extern_token: [extern];
            token string_token: [string];
        }
        $node! { ArgList ARG_LIST []
            token l_paren_token: ['('];
            token r_paren_token: [')'];
        }
        $node! { ArrayExpr ARRAY_EXPR [HasAttrs]
            child expr: Expr;
            children exprs: Expr;
            token l_brack_token: ['['];
            token r_brack_token: [']'];
            token semicolon_token: [;];
        }
        $node! { ArrayType ARRAY_TYPE []
            child const_arg: ConstArg;
            child ty: Type;
            token l_brack_token: ['['];
            token r_brack_token: [']'];
            token semicolon_token: [;];
        }
        $node! { AsmClobberAbi ASM_CLOBBER_ABI [HasAttrs]
            token l_paren_token: ['('];
            token r_paren_token: [')'];
            token clobber_abi_token: [clobber_abi];
            token string_token: [string];
        }
        $node! { AsmConst ASM_CONST []
            child expr: Expr;
            token const_token: [const];
        }
        $node! { AsmDirSpec ASM_DIR_SPEC []
            token in_token: [in];
            token inlateout_token: [inlateout];
            token inout_token: [inout];
            token lateout_token: [lateout];
            token out_token: [out];
        }
        $node! { AsmExpr ASM_EXPR [HasAttrs]
            children asm_pieces: AsmPiece;
            children template: Expr;
            token pound_token: [#];
            token l_paren_token: ['('];
            token r_paren_token: [')'];
            token comma_token: [,];
            token asm_token: [asm];
            token builtin_token: [builtin];
            token global_asm_token: [global_asm];
            token naked_asm_token: [naked_asm];
        }
        $node! { AsmLabel ASM_LABEL []
            child block_expr: BlockExpr;
            token label_token: [label];
        }
        $node! { AsmOperandExpr ASM_OPERAND_EXPR []
            child in_expr: Expr;
            child out_expr: Expr;
            token fat_arrow_token: [=>];
        }
        $node! { AsmOperandNamed ASM_OPERAND_NAMED [HasAttrs, HasName]
            child asm_operand: AsmOperand;
            token eq_token: [=];
        }
        $node! { AsmOption ASM_OPTION []
            token att_syntax_token: [att_syntax];
            token may_unwind_token: [may_unwind];
            token nomem_token: [nomem];
            token noreturn_token: [noreturn];
            token nostack_token: [nostack];
            token preserves_flags_token: [preserves_flags];
            token pure_token: [pure];
            token raw_token: [raw];
            token readonly_token: [readonly];
        }
        $node! { AsmOptions ASM_OPTIONS [HasAttrs]
            children asm_options: AsmOption;
            token l_paren_token: ['('];
            token r_paren_token: [')'];
            token comma_token: [,];
            token options_token: [options];
        }
        $node! { AsmRegOperand ASM_REG_OPERAND []
            child asm_dir_spec: AsmDirSpec;
            child asm_operand_expr: AsmOperandExpr;
            child asm_reg_spec: AsmRegSpec;
            token l_paren_token: ['('];
            token r_paren_token: [')'];
        }
        $node! { AsmRegSpec ASM_REG_SPEC []
            child name_ref: NameRef;
            token string_token: [string];
        }
        $node! { AsmSym ASM_SYM []
            child path: Path;
            token sym_token: [sym];
        }
        $node! { AssocItemList ASSOC_ITEM_LIST [HasAttrs]
            children assoc_items: AssocItem;
            token l_curly_token: ['{'];
            token r_curly_token: ['}'];
        }
        $node! { AssocTypeArg ASSOC_TYPE_ARG [HasGenericArgs, HasTypeBounds]
            child const_arg: ConstArg;
            child name_ref: NameRef;
            child param_list: ParamList;
            child ret_type: RetType;
            child return_type_syntax: ReturnTypeSyntax;
            child ty: Type;
            token eq_token: [=];
        }
        $node! { Attr ATTR []
            child meta: Meta;
            token excl_token: [!];
            token pound_token: [#];
            token l_brack_token: ['['];
            token r_brack_token: [']'];
        }
        $node! { AwaitExpr AWAIT_EXPR [HasAttrs]
            child expr: Expr;
            token dot_token: [.];
            token await_token: [await];
        }
        $node! { BecomeExpr BECOME_EXPR [HasAttrs]
            child expr: Expr;
            token become_token: [become];
        }
        $node! { BinExpr BIN_EXPR [HasAttrs] }
        $node! { BlockExpr BLOCK_EXPR [HasAttrs]
            child label: Label;
            child stmt_list: StmtList;
            child try_block_modifier: TryBlockModifier;
            token async_token: [async];
            token const_token: [const];
            token gen_token: [gen];
            token ghost_token: [ghost];
            token move_token: [move];
            token proof_token: [proof];
            token unsafe_token: [unsafe];
        }
        $node! { BoxPat BOX_PAT []
            child pat: Pat;
            token box_token: [box];
        }
        $node! { BreakExpr BREAK_EXPR [HasAttrs]
            child expr: Expr;
            child lifetime: Lifetime;
            token break_token: [break];
        }
        $node! { CallExpr CALL_EXPR [HasArgList, HasAttrs]
            child expr: Expr;
        }
        $node! { CastExpr CAST_EXPR [HasAttrs]
            child expr: Expr;
            child ty: Type;
            token as_token: [as];
        }
        $node! { CfgAtom CFG_ATOM []
            child literal: Literal;
            token eq_token: [=];
            token false_token: [false];
            token ident_token: [ident];
            token string_token: [string];
            token true_token: [true];
        }
        $node! { CfgAttrMeta CFG_ATTR_META []
            child cfg_predicate: CfgPredicate;
            children metas: Meta;
            token l_paren_token: ['('];
            token r_paren_token: [')'];
            token comma_token: [,];
            token cfg_attr_token: [cfg_attr];
        }
        $node! { CfgComposite CFG_COMPOSITE []
            children cfg_predicates: CfgPredicate;
            token l_paren_token: ['('];
            token r_paren_token: [')'];
            token keyword: [ident];
        }
        $node! { CfgMeta CFG_META []
            child cfg_predicate: CfgPredicate;
            token l_paren_token: ['('];
            token r_paren_token: [')'];
            token comma_token: [,];
            token cfg_token: [cfg];
        }
        $node! { CfgPredExpr CFG_PRED_EXPR []
            child cfg_predicate: CfgPredicate;
            token pound_token: [#];
            token l_paren_token: ['('];
            token r_paren_token: [')'];
            token comma_token: [,];
            token builtin_token: [builtin];
            token cfg_token: [cfg];
        }
        $node! { CfgPredPat CFG_PRED_PAT []
            child cfg_predicate: CfgPredicate;
            token pound_token: [#];
            token l_paren_token: ['('];
            token r_paren_token: [')'];
            token comma_token: [,];
            token builtin_token: [builtin];
            token cfg_token: [cfg];
        }
        $node! { ClosureExpr CLOSURE_EXPR [HasAttrs]
            child for_binder: ForBinder;
            child param_list: ParamList;
            child ret_type: RetType;
            token async_token: [async];
            token const_token: [const];
            token gen_token: [gen];
            token move_token: [move];
            token static_token: [static];
        }
        $node! { Const CONST [HasAttrs, HasGenericParams, HasName, HasVisibility]
            child ty: Type;
            token colon_token: [:];
            token semicolon_token: [;];
            token eq_token: [=];
            token underscore_token: [_];
            token const_token: [const];
            token default_token: [default];
            token type_token: [type];
        }
        $node! { ConstArg CONST_ARG []
            child expr: Expr;
        }
        $node! { ConstBlockPat CONST_BLOCK_PAT []
            child block_expr: BlockExpr;
            token const_token: [const];
        }
        $node! { ConstParam CONST_PARAM [HasAttrs, HasName]
            child default_val: ConstArg;
            child ty: Type;
            token colon_token: [:];
            token eq_token: [=];
            token const_token: [const];
        }
        $node! { ContinueExpr CONTINUE_EXPR [HasAttrs]
            child lifetime: Lifetime;
            token continue_token: [continue];
        }
        $node! { DerefPat DEREF_PAT []
            child pat: Pat;
            token pound_token: [#];
            token l_paren_token: ['('];
            token r_paren_token: [')'];
            token builtin_token: [builtin];
            token deref_token: [deref];
        }
        $node! { DocComment DOC_COMMENT []
            token inner_doc_comment_token: [inner_doc_comment];
            token outer_doc_comment_token: [outer_doc_comment];
        }
        $node! { DynTraitType DYN_TRAIT_TYPE []
            child type_bound_list: TypeBoundList;
            token dyn_token: [dyn];
        }
        $node! { Enum ENUM [HasAttrs, HasGenericParams, HasName, HasVisibility]
            child variant_list: VariantList;
            token enum_token: [enum];
        }
        $node! { ExprStmt EXPR_STMT []
            child expr: Expr;
            token semicolon_token: [;];
        }
        $node! { ExternBlock EXTERN_BLOCK [HasAttrs]
            child abi: Abi;
            child extern_item_list: ExternItemList;
            token unsafe_token: [unsafe];
        }
        $node! { ExternCrate EXTERN_CRATE [HasAttrs, HasVisibility]
            child name_ref: NameRef;
            child rename: Rename;
            token semicolon_token: [;];
            token crate_token: [crate];
            token extern_token: [extern];
        }
        $node! { ExternItemList EXTERN_ITEM_LIST [HasAttrs]
            children extern_items: ExternItem;
            token l_curly_token: ['{'];
            token r_curly_token: ['}'];
        }
        $node! { FieldExpr FIELD_EXPR [HasAttrs]
            child expr: Expr;
            child name_ref: NameRef;
            token dot_token: [.];
        }
        $node! { Fn FN [HasAttrs, HasGenericParams, HasName, HasVisibility]
            child abi: Abi;
            child param_list: ParamList;
            child ret_type: RetType;
            children spec_clauses: SpecClause;
            token semicolon_token: [;];
            token async_token: [async];
            token comptime_token: [comptime];
            token const_token: [const];
            token default_token: [default];
            token fn_token: [fn];
            token gen_token: [gen];
            token proof_token: [proof];
            token safe_token: [safe];
            token spec_token: [spec];
            token unsafe_token: [unsafe];
        }
        $node! { FnPtrType FN_PTR_TYPE []
            child abi: Abi;
            child param_list: ParamList;
            child ret_type: RetType;
            token async_token: [async];
            token comptime_token: [comptime];
            token const_token: [const];
            token fn_token: [fn];
            token unsafe_token: [unsafe];
        }
        $node! { ForBinder FOR_BINDER []
            child generic_param_list: GenericParamList;
            token for_token: [for];
        }
        $node! { ForExpr FOR_EXPR [HasAttrs]
            child pat: Pat;
            token const_token: [const];
            token for_token: [for];
            token in_token: [in];
        }
        $node! { ForType FOR_TYPE []
            child for_binder: ForBinder;
            child ty: Type;
        }
        $node! { FormatArgsArg FORMAT_ARGS_ARG [HasName]
            child expr: Expr;
            token eq_token: [=];
        }
        $node! { FormatArgsExpr FORMAT_ARGS_EXPR [HasAttrs]
            child template: Expr;
            token pound_token: [#];
            token l_paren_token: ['('];
            token r_paren_token: [')'];
            token comma_token: [,];
            token builtin_token: [builtin];
            token format_args_token: [format_args];
        }
        $node! { GenericArgList GENERIC_ARG_LIST []
            children generic_args: GenericArg;
            token coloncolon_token: [::];
            token l_angle_token: [<];
            token r_angle_token: [>];
        }
        $node! { GenericParamList GENERIC_PARAM_LIST []
            children generic_params: GenericParam;
            token l_angle_token: [<];
            token r_angle_token: [>];
        }
        $node! { GuardPat GUARD_PAT []
            child guard: MatchGuard;
            child pat: Pat;
        }
        $node! { IdentPat IDENT_PAT [HasAttrs, HasName]
            child pat: Pat;
            token at_token: [@];
            token mut_token: [mut];
            token ref_token: [ref];
        }
        $node! { IfExpr IF_EXPR [HasAttrs]
            token else_token: [else];
            token if_token: [if];
        }
        $node! { Impl IMPL [HasAttrs, HasGenericParams, HasVisibility]
            child assoc_item_list: AssocItemList;
            token excl_token: [!];
            token const_token: [const];
            token default_token: [default];
            token for_token: [for];
            token impl_token: [impl];
            token unsafe_token: [unsafe];
        }
        $node! { ImplRestriction IMPL_RESTRICTION []
            child visibility_inner: VisibilityInner;
            token impl_token: [impl];
        }
        $node! { ImplTraitType IMPL_TRAIT_TYPE []
            child type_bound_list: TypeBoundList;
            token impl_token: [impl];
        }
        $node! { IncludeBytesExpr INCLUDE_BYTES_EXPR []
            token pound_token: [#];
            token builtin_token: [builtin];
            token include_bytes_token: [include_bytes];
        }
        $node! { IndexExpr INDEX_EXPR [HasAttrs]
            token dot_token: [.];
            token l_brack_token: ['['];
            token r_brack_token: [']'];
        }
        $node! { InferType INFER_TYPE []
            token underscore_token: [_];
        }
        $node! { ItemList ITEM_LIST [HasAttrs, HasModuleItem]
            token l_curly_token: ['{'];
            token r_curly_token: ['}'];
        }
        $node! { KeyValueMeta KEY_VALUE_META []
            child expr: Expr;
            child path: Path;
            token eq_token: [=];
        }
        $node! { Label LABEL []
            child lifetime: Lifetime;
            token colon_token: [:];
        }
        $node! { LetElse LET_ELSE []
            child block_expr: BlockExpr;
            token else_token: [else];
        }
        $node! { LetExpr LET_EXPR [HasAttrs]
            child expr: Expr;
            child pat: Pat;
            token eq_token: [=];
            token let_token: [let];
        }
        $node! { LetStmt LET_STMT [HasAttrs]
            child initializer: Expr;
            child let_else: LetElse;
            child pat: Pat;
            child ty: Type;
            token colon_token: [:];
            token semicolon_token: [;];
            token eq_token: [=];
            token ghost_token: [ghost];
            token let_token: [let];
            token super_token: [super];
        }
        $node! { Lifetime LIFETIME []
            token lifetime_ident_token: [lifetime_ident];
        }
        $node! { LifetimeArg LIFETIME_ARG []
            child lifetime: Lifetime;
        }
        $node! { LifetimeParam LIFETIME_PARAM [HasAttrs, HasTypeBounds]
            child lifetime: Lifetime;
        }
        $node! { Literal LITERAL [HasAttrs] }
        $node! { LiteralPat LITERAL_PAT []
            child literal: Literal;
            token minus_token: [-];
        }
        $node! { LoopExpr LOOP_EXPR [HasAttrs, HasLoopBody]
            children spec_clauses: SpecClause;
            token loop_token: [loop];
        }
        $node! { MacroCall MACRO_CALL [HasAttrs]
            child path: Path;
            child token_tree: TokenTree;
            token excl_token: [!];
            token semicolon_token: [;];
        }
        $node! { MacroDef MACRO_DEF [HasAttrs, HasName, HasVisibility]
            token macro_token: [macro];
        }
        $node! { MacroExpr MACRO_EXPR []
            child macro_call: MacroCall;
        }
        $node! { MacroItems MACRO_ITEMS [HasModuleItem] }
        $node! { MacroPat MACRO_PAT []
            child macro_call: MacroCall;
        }
        $node! { MacroRules MACRO_RULES [HasAttrs, HasName, HasVisibility]
            child token_tree: TokenTree;
            token excl_token: [!];
            token macro_rules_token: [macro_rules];
        }
        $node! { MacroStmts MACRO_STMTS []
            child expr: Expr;
            children statements: Stmt;
        }
        $node! { MacroType MACRO_TYPE []
            child macro_call: MacroCall;
        }
        $node! { MatchArm MATCH_ARM [HasAttrs]
            child expr: Expr;
            child guard: MatchGuard;
            child pat: Pat;
            token comma_token: [,];
            token fat_arrow_token: [=>];
        }
        $node! { MatchArmList MATCH_ARM_LIST [HasAttrs]
            children arms: MatchArm;
            token l_curly_token: ['{'];
            token r_curly_token: ['}'];
        }
        $node! { MatchExpr MATCH_EXPR [HasAttrs]
            child expr: Expr;
            child match_arm_list: MatchArmList;
            token dot_token: [.];
            token pipe_gt_token: [|>];
            token match_token: [match];
        }
        $node! { MatchGuard MATCH_GUARD []
            token if_token: [if];
        }
        $node! { MethodCallExpr METHOD_CALL_EXPR [HasArgList, HasAttrs, HasGenericArgs]
            child name_ref: NameRef;
            child receiver: Expr;
            token dot_token: [.];
        }
        $node! { Module MODULE [HasAttrs, HasName, HasVisibility]
            child item_list: ItemList;
            token semicolon_token: [;];
            token mod_token: [mod];
            token unsafe_token: [unsafe];
        }
        $node! { MutRestriction MUT_RESTRICTION []
            child visibility_inner: VisibilityInner;
            token mut_token: [mut];
        }
        $node! { Name NAME []
            token ident_token: [ident];
            token self_token: [self];
        }
        $node! { NameRef NAME_REF []
            token Self_token: [Self];
            token crate_token: [crate];
            token ident_token: [ident];
            token int_number_token: [int_number];
            token self_token: [self];
            token super_token: [super];
        }
        $node! { NeverType NEVER_TYPE []
            token excl_token: [!];
        }
        $node! { NotNull NOT_NULL []
            token excl_token: [!];
            token null_token: [null];
        }
        $node! { OffsetOfExpr OFFSET_OF_EXPR [HasAttrs]
            child ty: Type;
            children fields: NameRef;
            token pound_token: [#];
            token l_paren_token: ['('];
            token r_paren_token: [')'];
            token comma_token: [,];
            token builtin_token: [builtin];
            token offset_of_token: [offset_of];
        }
        $node! { OrPat OR_PAT []
            children pats: Pat;
            token pipe_token: [|];
        }
        $node! { Param PARAM [HasAttrs]
            child pat: Pat;
            child ty: Type;
            token comptime_token: [comptime];
            token dotdotdot_token: [...];
            token colon_token: [:];
        }
        $node! { ParamList PARAM_LIST []
            child self_param: SelfParam;
            children params: Param;
            token l_paren_token: ['('];
            token r_paren_token: [')'];
            token comma_token: [,];
            token pipe_token: [|];
        }
        $node! { ParenExpr PAREN_EXPR [HasAttrs]
            child expr: Expr;
            token l_paren_token: ['('];
            token r_paren_token: [')'];
        }
        $node! { ParenPat PAREN_PAT []
            child pat: Pat;
            token l_paren_token: ['('];
            token r_paren_token: [')'];
        }
        $node! { ParenType PAREN_TYPE []
            child ty: Type;
            token l_paren_token: ['('];
            token r_paren_token: [')'];
        }
        $node! { ParenthesizedArgList PARENTHESIZED_ARG_LIST []
            children type_args: TypeArg;
            token l_paren_token: ['('];
            token r_paren_token: [')'];
            token coloncolon_token: [::];
        }
        $node! { Path PATH []
            child qualifier: Path;
            child segment: PathSegment;
            token coloncolon_token: [::];
        }
        $node! { PathExpr PATH_EXPR [HasAttrs]
            child path: Path;
        }
        $node! { PathMeta PATH_META []
            child path: Path;
        }
        $node! { PathPat PATH_PAT []
            child path: Path;
        }
        $node! { PathSegment PATH_SEGMENT [HasGenericArgs]
            child name_ref: NameRef;
            child parenthesized_arg_list: ParenthesizedArgList;
            child ret_type: RetType;
            child return_type_syntax: ReturnTypeSyntax;
            child type_anchor: TypeAnchor;
            token coloncolon_token: [::];
        }
        $node! { PathType PATH_TYPE []
            child path: Path;
        }
        $node! { PatternType PATTERN_TYPE []
            child pat: Pat;
            child ty: Type;
            token pound_token: [#];
            token l_paren_token: ['('];
            token r_paren_token: [')'];
            token builtin_token: [builtin];
            token is_token: [is];
            token pattern_type_token: [pattern_type];
        }
        $node! { PrefixExpr PREFIX_EXPR [HasAttrs]
            child expr: Expr;
        }
        $node! { PtrType PTR_TYPE []
            child ty: Type;
            token star_token: [*];
            token const_token: [const];
            token mut_token: [mut];
        }
        $node! { RangeExpr RANGE_EXPR [HasAttrs] }
        $node! { RangePat RANGE_PAT [] }
        $node! { RecordExpr RECORD_EXPR [HasAttrs]
            child path: Path;
            child record_expr_field_list: RecordExprFieldList;
        }
        $node! { RecordExprField RECORD_EXPR_FIELD [HasAttrs]
            child expr: Expr;
            child name_ref: NameRef;
            token colon_token: [:];
        }
        $node! { RecordExprFieldList RECORD_EXPR_FIELD_LIST [HasAttrs]
            child spread: Expr;
            children fields: RecordExprField;
            token l_curly_token: ['{'];
            token r_curly_token: ['}'];
            token dotdot_token: [..];
        }
        $node! { RecordField RECORD_FIELD [HasAttrs, HasName, HasVisibility]
            child default_val: ConstArg;
            child mut_restriction: MutRestriction;
            child ty: Type;
            token colon_token: [:];
            token eq_token: [=];
            token unsafe_token: [unsafe];
        }
        $node! { RecordFieldList RECORD_FIELD_LIST []
            children fields: RecordField;
            token l_curly_token: ['{'];
            token r_curly_token: ['}'];
        }
        $node! { RecordPat RECORD_PAT []
            child path: Path;
            child record_pat_field_list: RecordPatFieldList;
        }
        $node! { RecordPatField RECORD_PAT_FIELD [HasAttrs]
            child name_ref: NameRef;
            child pat: Pat;
            token colon_token: [:];
        }
        $node! { RecordPatFieldList RECORD_PAT_FIELD_LIST []
            child rest_pat: RestPat;
            children fields: RecordPatField;
            token l_curly_token: ['{'];
            token r_curly_token: ['}'];
        }
        $node! { RefExpr REF_EXPR [HasAttrs]
            child expr: Expr;
            token amp_token: [&];
            token const_token: [const];
            token mut_token: [mut];
            token raw_token: [raw];
        }
        $node! { RefPat REF_PAT []
            child pat: Pat;
            token amp_token: [&];
            token const_token: [const];
            token mut_token: [mut];
            token pin_token: [pin];
        }
        $node! { RefType REF_TYPE []
            child lifetime: Lifetime;
            child ty: Type;
            token amp_token: [&];
            token mut_token: [mut];
        }
        $node! { Rename RENAME [HasName]
            token underscore_token: [_];
            token as_token: [as];
        }
        $node! { RestPat REST_PAT [HasAttrs]
            token dotdot_token: [..];
        }
        $node! { RetType RET_TYPE []
            child pat: Pat;
            child ty: Type;
            token thin_arrow_token: [->];
        }
        $node! { ReturnExpr RETURN_EXPR [HasAttrs]
            child expr: Expr;
            token return_token: [return];
        }
        $node! { ReturnTypeSyntax RETURN_TYPE_SYNTAX []
            token l_paren_token: ['('];
            token r_paren_token: [')'];
            token dotdot_token: [..];
        }
        $node! { SelfParam SELF_PARAM [HasAttrs, HasName]
            child lifetime: Lifetime;
            child ty: Type;
            token amp_token: [&];
            token colon_token: [:];
            token mut_token: [mut];
        }
        $node! { SlicePat SLICE_PAT []
            children pats: Pat;
            token l_brack_token: ['['];
            token r_brack_token: [']'];
        }
        $node! { SliceType SLICE_TYPE []
            child ty: Type;
            token l_brack_token: ['['];
            token r_brack_token: [']'];
        }
        $node! { SpecClause SPEC_CLAUSE []
            children exprs: Expr;
            token decreases_token: [decreases];
            token ensures_token: [ensures];
            token invariant_token: [invariant];
            token recommends_token: [recommends];
            token requires_token: [requires];
        }
        $node! { SourceFile SOURCE_FILE [HasAttrs, HasModuleItem]
            token frontmatter_token: [frontmatter];
            token shebang_token: [shebang];
        }
        $node! { Static STATIC [HasAttrs, HasName, HasVisibility]
            child ty: Type;
            token colon_token: [:];
            token semicolon_token: [;];
            token eq_token: [=];
            token mut_token: [mut];
            token safe_token: [safe];
            token static_token: [static];
            token unsafe_token: [unsafe];
        }
        $node! { StmtList STMT_LIST [HasAttrs]
            child tail_expr: Expr;
            children statements: Stmt;
            token l_curly_token: ['{'];
            token r_curly_token: ['}'];
        }
        $node! { Struct STRUCT [HasAttrs, HasGenericParams, HasName, HasVisibility]
            child field_list: FieldList;
            token semicolon_token: [;];
            token struct_token: [struct];
        }
        $node! { TokenTree TOKEN_TREE []
            token l_paren_token: ['('];
            token r_paren_token: [')'];
            token l_brack_token: ['['];
            token r_brack_token: [']'];
            token l_curly_token: ['{'];
            token r_curly_token: ['}'];
        }
        $node! { TokenTreeMeta TOKEN_TREE_META []
            child path: Path;
            child token_tree: TokenTree;
        }
        $node! { Trait TRAIT [HasAttrs, HasGenericParams, HasName, HasTypeBounds, HasVisibility]
            child assoc_item_list: AssocItemList;
            child impl_restriction: ImplRestriction;
            token semicolon_token: [;];
            token eq_token: [=];
            token auto_token: [auto];
            token trait_token: [trait];
            token unsafe_token: [unsafe];
        }
        $node! { TryBlockModifier TRY_BLOCK_MODIFIER []
            child ty: Type;
            token bikeshed_token: [bikeshed];
            token try_token: [try];
        }
        $node! { TryExpr TRY_EXPR [HasAttrs]
            child expr: Expr;
            token question_mark_token: [?];
        }
        $node! { TupleExpr TUPLE_EXPR [HasAttrs]
            children fields: Expr;
            token l_paren_token: ['('];
            token r_paren_token: [')'];
        }
        $node! { TupleField TUPLE_FIELD [HasAttrs, HasVisibility]
            child mut_restriction: MutRestriction;
            child ty: Type;
        }
        $node! { TupleFieldList TUPLE_FIELD_LIST []
            children fields: TupleField;
            token l_paren_token: ['('];
            token r_paren_token: [')'];
        }
        $node! { TuplePat TUPLE_PAT []
            children fields: Pat;
            token l_paren_token: ['('];
            token r_paren_token: [')'];
        }
        $node! { TupleStructPat TUPLE_STRUCT_PAT []
            child path: Path;
            children fields: Pat;
            token l_paren_token: ['('];
            token r_paren_token: [')'];
        }
        $node! { TupleType TUPLE_TYPE []
            children fields: Type;
            token l_paren_token: ['('];
            token r_paren_token: [')'];
        }
        $node! { TypeAlias TYPE_ALIAS [HasAttrs, HasGenericParams, HasName, HasTypeBounds, HasVisibility]
            child ty: Type;
            token semicolon_token: [;];
            token eq_token: [=];
            token default_token: [default];
            token type_token: [type];
        }
        $node! { TypeAnchor TYPE_ANCHOR []
            child path_type: PathType;
            child ty: Type;
            token l_angle_token: [<];
            token r_angle_token: [>];
            token as_token: [as];
        }
        $node! { TypeArg TYPE_ARG []
            child ty: Type;
        }
        $node! { TypeBound TYPE_BOUND []
            child for_binder: ForBinder;
            child lifetime: Lifetime;
            child ty: Type;
            child use_bound_generic_args: UseBoundGenericArgs;
            token excl_token: [!];
            token l_brack_token: ['['];
            token r_brack_token: [']'];
            token question_mark_token: [?];
            token async_token: [async];
            token const_token: [const];
            token use_token: [use];
            token tilde_token: [~];
        }
        $node! { TypeBoundList TYPE_BOUND_LIST []
            children bounds: TypeBound;
        }
        $node! { TypeParam TYPE_PARAM [HasAttrs, HasName, HasTypeBounds]
            child default_type: Type;
            token eq_token: [=];
        }
        $node! { UnderscoreExpr UNDERSCORE_EXPR [HasAttrs]
            token underscore_token: [_];
        }
        $node! { Union UNION [HasAttrs, HasGenericParams, HasName, HasVisibility]
            child record_field_list: RecordFieldList;
            token union_token: [union];
        }
        $node! { UnsafeBinderCastExpr UNSAFE_BINDER_CAST_EXPR [HasAttrs]
            child expr: Expr;
            child ty: Type;
            token pound_token: [#];
            token l_paren_token: ['('];
            token r_paren_token: [')'];
            token comma_token: [,];
            token builtin_token: [builtin];
            token unwrap_binder_token: [unwrap_binder];
            token wrap_binder_token: [wrap_binder];
        }
        $node! { UnionType UNION_TYPE [] }
        $node! { RecordType RECORD_TYPE [] }
        $node! { UnsafeBinderType UNSAFE_BINDER_TYPE []
            child generic_param_list: GenericParamList;
            child ty: Type;
            token unsafe_token: [unsafe];
        }
        $node! { UnsafeMeta UNSAFE_META []
            child meta: Meta;
            token l_paren_token: ['('];
            token r_paren_token: [')'];
            token unsafe_token: [unsafe];
        }
        $node! { Use USE [HasAttrs, HasVisibility]
            child use_tree: UseTree;
            token semicolon_token: [;];
            token use_token: [use];
        }
        $node! { UseBoundGenericArgs USE_BOUND_GENERIC_ARGS []
            children use_bound_generic_args: UseBoundGenericArg;
            token l_angle_token: [<];
            token r_angle_token: [>];
        }
        $node! { UseTree USE_TREE []
            child path: Path;
            child rename: Rename;
            child use_tree_list: UseTreeList;
            token star_token: [*];
            token coloncolon_token: [::];
        }
        $node! { UseTreeList USE_TREE_LIST []
            children use_trees: UseTree;
            token l_curly_token: ['{'];
            token r_curly_token: ['}'];
        }
        $node! { Variant VARIANT [HasAttrs, HasName, HasVisibility]
            child const_arg: ConstArg;
            child field_list: FieldList;
            token eq_token: [=];
            token underscore_token: [_];
        }
        $node! { VariantList VARIANT_LIST []
            children variants: Variant;
            token l_curly_token: ['{'];
            token r_curly_token: ['}'];
        }
        $node! { Visibility VISIBILITY []
            child visibility_inner: VisibilityInner;
            token pub_token: [pub];
        }
        $node! { VisibilityInner VISIBILITY_INNER []
            child path: Path;
            token l_paren_token: ['('];
            token r_paren_token: [')'];
            token in_token: [in];
        }
        $node! { WhereClause WHERE_CLAUSE []
            children predicates: WherePred;
            token where_token: [where];
        }
        $node! { WherePred WHERE_PRED [HasTypeBounds]
            child for_binder: ForBinder;
            child lifetime: Lifetime;
            child ty: Type;
        }
        $node! { WhileExpr WHILE_EXPR [HasAttrs]
            children spec_clauses: SpecClause;
            token while_token: [while];
        }
        $node! { WildcardPat WILDCARD_PAT []
            token underscore_token: [_];
        }
        $node! { YeetExpr YEET_EXPR [HasAttrs]
            child expr: Expr;
            token do_token: [do];
            token yeet_token: [yeet];
        }
        $node! { YieldExpr YIELD_EXPR [HasAttrs]
            child expr: Expr;
            token yield_token: [yield];
        }
        $choice! { Adt [HasAttrs, HasGenericParams, HasName, HasVisibility] => Item
            Enum: ENUM,
            Struct: STRUCT,
            Union: UNION,
        }
        $choice! { AnyAttr []
            Attr: ATTR,
            DocComment: DOC_COMMENT,
        }
        $choice! { AsmOperand []
            AsmConst: ASM_CONST,
            AsmLabel: ASM_LABEL,
            AsmRegOperand: ASM_REG_OPERAND,
            AsmSym: ASM_SYM,
        }
        $choice! { AsmPiece [HasAttrs]
            AsmClobberAbi: ASM_CLOBBER_ABI,
            AsmOperandNamed: ASM_OPERAND_NAMED,
            AsmOptions: ASM_OPTIONS,
        }
        $choice! { AssocItem [HasAttrs] => Item
            Const: CONST,
            Fn: FN,
            MacroCall: MACRO_CALL,
            TypeAlias: TYPE_ALIAS,
        }
        $choice! { CfgPredicate []
            CfgAtom: CFG_ATOM,
            CfgComposite: CFG_COMPOSITE,
        }
        $choice! { Expr []
            ArrayExpr: ARRAY_EXPR,
            AsmExpr: ASM_EXPR,
            AwaitExpr: AWAIT_EXPR,
            BecomeExpr: BECOME_EXPR,
            BinExpr: BIN_EXPR,
            BlockExpr: BLOCK_EXPR,
            BreakExpr: BREAK_EXPR,
            CallExpr: CALL_EXPR,
            CastExpr: CAST_EXPR,
            CfgPredExpr: CFG_PRED_EXPR,
            ClosureExpr: CLOSURE_EXPR,
            ContinueExpr: CONTINUE_EXPR,
            FieldExpr: FIELD_EXPR,
            ForExpr: FOR_EXPR,
            FormatArgsExpr: FORMAT_ARGS_EXPR,
            IfExpr: IF_EXPR,
            IncludeBytesExpr: INCLUDE_BYTES_EXPR,
            IndexExpr: INDEX_EXPR,
            LetExpr: LET_EXPR,
            Literal: LITERAL,
            LoopExpr: LOOP_EXPR,
            MacroExpr: MACRO_EXPR,
            MatchExpr: MATCH_EXPR,
            MethodCallExpr: METHOD_CALL_EXPR,
            OffsetOfExpr: OFFSET_OF_EXPR,
            ParenExpr: PAREN_EXPR,
            PathExpr: PATH_EXPR,
            PrefixExpr: PREFIX_EXPR,
            RangeExpr: RANGE_EXPR,
            RecordExpr: RECORD_EXPR,
            RefExpr: REF_EXPR,
            ReturnExpr: RETURN_EXPR,
            TryExpr: TRY_EXPR,
            TupleExpr: TUPLE_EXPR,
            UnderscoreExpr: UNDERSCORE_EXPR,
            UnsafeBinderCastExpr: UNSAFE_BINDER_CAST_EXPR,
            WhileExpr: WHILE_EXPR,
            YeetExpr: YEET_EXPR,
            YieldExpr: YIELD_EXPR,
        }
        $choice! { ExternItem [HasAttrs] => Item
            Fn: FN,
            MacroCall: MACRO_CALL,
            Static: STATIC,
            TypeAlias: TYPE_ALIAS,
        }
        $choice! { FieldList []
            RecordFieldList: RECORD_FIELD_LIST,
            TupleFieldList: TUPLE_FIELD_LIST,
        }
        $choice! { GenericArg []
            AssocTypeArg: ASSOC_TYPE_ARG,
            ConstArg: CONST_ARG,
            LifetimeArg: LIFETIME_ARG,
            TypeArg: TYPE_ARG,
        }
        $choice! { GenericParam [HasAttrs]
            ConstParam: CONST_PARAM,
            LifetimeParam: LIFETIME_PARAM,
            TypeParam: TYPE_PARAM,
        }
        $choice! { Item [HasAttrs]
            AsmExpr: ASM_EXPR,
            Const: CONST,
            Enum: ENUM,
            ExternBlock: EXTERN_BLOCK,
            ExternCrate: EXTERN_CRATE,
            Fn: FN,
            Impl: IMPL,
            MacroCall: MACRO_CALL,
            MacroDef: MACRO_DEF,
            MacroRules: MACRO_RULES,
            Module: MODULE,
            Static: STATIC,
            Struct: STRUCT,
            Trait: TRAIT,
            TypeAlias: TYPE_ALIAS,
            Union: UNION,
            Use: USE,
        }
        $choice! { Meta []
            CfgAttrMeta: CFG_ATTR_META,
            CfgMeta: CFG_META,
            KeyValueMeta: KEY_VALUE_META,
            PathMeta: PATH_META,
            TokenTreeMeta: TOKEN_TREE_META,
            UnsafeMeta: UNSAFE_META,
        }
        $choice! { Pat []
            BoxPat: BOX_PAT,
            CfgPredPat: CFG_PRED_PAT,
            ConstBlockPat: CONST_BLOCK_PAT,
            DerefPat: DEREF_PAT,
            GuardPat: GUARD_PAT,
            IdentPat: IDENT_PAT,
            LiteralPat: LITERAL_PAT,
            MacroPat: MACRO_PAT,
            NotNull: NOT_NULL,
            OrPat: OR_PAT,
            ParenPat: PAREN_PAT,
            PathPat: PATH_PAT,
            RangePat: RANGE_PAT,
            RecordPat: RECORD_PAT,
            RefPat: REF_PAT,
            RestPat: REST_PAT,
            SlicePat: SLICE_PAT,
            TuplePat: TUPLE_PAT,
            TupleStructPat: TUPLE_STRUCT_PAT,
            WildcardPat: WILDCARD_PAT,
        }
        $choice! { Type []
            ArrayType: ARRAY_TYPE,
            DynTraitType: DYN_TRAIT_TYPE,
            FnPtrType: FN_PTR_TYPE,
            ForType: FOR_TYPE,
            ImplTraitType: IMPL_TRAIT_TYPE,
            InferType: INFER_TYPE,
            MacroType: MACRO_TYPE,
            NeverType: NEVER_TYPE,
            ParenType: PAREN_TYPE,
            PathType: PATH_TYPE,
            PatternType: PATTERN_TYPE,
            PtrType: PTR_TYPE,
            RefType: REF_TYPE,
            SliceType: SLICE_TYPE,
            TupleType: TUPLE_TYPE,
            UnionType: UNION_TYPE,
            RecordType: RECORD_TYPE,
            UnsafeBinderType: UNSAFE_BINDER_TYPE,
        }
        $choice! { UseBoundGenericArg []
            Lifetime: LIFETIME,
            NameRef: NAME_REF,
        }
        $choice! { VariantDef [HasAttrs, HasName, HasVisibility]
            Struct: STRUCT,
            Union: UNION,
            Variant: VARIANT,
        }
        $any! { AnyHasArgList HasArgList
            CallExpr: CALL_EXPR,
            MethodCallExpr: METHOD_CALL_EXPR,
        }
        $any! { AnyHasAttrs HasAttrs
            ArrayExpr: ARRAY_EXPR,
            AsmClobberAbi: ASM_CLOBBER_ABI,
            AsmExpr: ASM_EXPR,
            AsmOperandNamed: ASM_OPERAND_NAMED,
            AsmOptions: ASM_OPTIONS,
            AssocItemList: ASSOC_ITEM_LIST,
            AwaitExpr: AWAIT_EXPR,
            BecomeExpr: BECOME_EXPR,
            BinExpr: BIN_EXPR,
            BlockExpr: BLOCK_EXPR,
            BreakExpr: BREAK_EXPR,
            CallExpr: CALL_EXPR,
            CastExpr: CAST_EXPR,
            ClosureExpr: CLOSURE_EXPR,
            Const: CONST,
            ConstParam: CONST_PARAM,
            ContinueExpr: CONTINUE_EXPR,
            Enum: ENUM,
            ExternBlock: EXTERN_BLOCK,
            ExternCrate: EXTERN_CRATE,
            ExternItemList: EXTERN_ITEM_LIST,
            FieldExpr: FIELD_EXPR,
            Fn: FN,
            ForExpr: FOR_EXPR,
            FormatArgsExpr: FORMAT_ARGS_EXPR,
            IdentPat: IDENT_PAT,
            IfExpr: IF_EXPR,
            Impl: IMPL,
            IndexExpr: INDEX_EXPR,
            ItemList: ITEM_LIST,
            LetExpr: LET_EXPR,
            LetStmt: LET_STMT,
            LifetimeParam: LIFETIME_PARAM,
            Literal: LITERAL,
            LoopExpr: LOOP_EXPR,
            MacroCall: MACRO_CALL,
            MacroDef: MACRO_DEF,
            MacroRules: MACRO_RULES,
            MatchArm: MATCH_ARM,
            MatchArmList: MATCH_ARM_LIST,
            MatchExpr: MATCH_EXPR,
            MethodCallExpr: METHOD_CALL_EXPR,
            Module: MODULE,
            OffsetOfExpr: OFFSET_OF_EXPR,
            Param: PARAM,
            ParenExpr: PAREN_EXPR,
            PathExpr: PATH_EXPR,
            PrefixExpr: PREFIX_EXPR,
            RangeExpr: RANGE_EXPR,
            RecordExpr: RECORD_EXPR,
            RecordExprField: RECORD_EXPR_FIELD,
            RecordExprFieldList: RECORD_EXPR_FIELD_LIST,
            RecordField: RECORD_FIELD,
            RecordPatField: RECORD_PAT_FIELD,
            RefExpr: REF_EXPR,
            RestPat: REST_PAT,
            ReturnExpr: RETURN_EXPR,
            SelfParam: SELF_PARAM,
            SourceFile: SOURCE_FILE,
            Static: STATIC,
            StmtList: STMT_LIST,
            Struct: STRUCT,
            Trait: TRAIT,
            TryExpr: TRY_EXPR,
            TupleExpr: TUPLE_EXPR,
            TupleField: TUPLE_FIELD,
            TypeAlias: TYPE_ALIAS,
            TypeParam: TYPE_PARAM,
            UnderscoreExpr: UNDERSCORE_EXPR,
            Union: UNION,
            UnsafeBinderCastExpr: UNSAFE_BINDER_CAST_EXPR,
            Use: USE,
            Variant: VARIANT,
            WhileExpr: WHILE_EXPR,
            YeetExpr: YEET_EXPR,
            YieldExpr: YIELD_EXPR,
        }
        $any! { AnyHasGenericArgs HasGenericArgs
            AssocTypeArg: ASSOC_TYPE_ARG,
            MethodCallExpr: METHOD_CALL_EXPR,
            PathSegment: PATH_SEGMENT,
        }
        $any! { AnyHasGenericParams HasGenericParams
            Const: CONST,
            Enum: ENUM,
            Fn: FN,
            Impl: IMPL,
            Struct: STRUCT,
            Trait: TRAIT,
            TypeAlias: TYPE_ALIAS,
            Union: UNION,
        }
        $any! { AnyHasLoopBody HasLoopBody
            ForExpr: FOR_EXPR,
            LoopExpr: LOOP_EXPR,
            WhileExpr: WHILE_EXPR,
        }
        $any! { AnyHasModuleItem HasModuleItem
            ItemList: ITEM_LIST,
            MacroItems: MACRO_ITEMS,
            SourceFile: SOURCE_FILE,
        }
        $any! { AnyHasName HasName
            AsmOperandNamed: ASM_OPERAND_NAMED,
            Const: CONST,
            ConstParam: CONST_PARAM,
            Enum: ENUM,
            Fn: FN,
            FormatArgsArg: FORMAT_ARGS_ARG,
            IdentPat: IDENT_PAT,
            MacroDef: MACRO_DEF,
            MacroRules: MACRO_RULES,
            Module: MODULE,
            RecordField: RECORD_FIELD,
            Rename: RENAME,
            SelfParam: SELF_PARAM,
            Static: STATIC,
            Struct: STRUCT,
            Trait: TRAIT,
            TypeAlias: TYPE_ALIAS,
            TypeParam: TYPE_PARAM,
            Union: UNION,
            Variant: VARIANT,
        }
        $any! { AnyHasTypeBounds HasTypeBounds
            AssocTypeArg: ASSOC_TYPE_ARG,
            LifetimeParam: LIFETIME_PARAM,
            Trait: TRAIT,
            TypeAlias: TYPE_ALIAS,
            TypeParam: TYPE_PARAM,
            WherePred: WHERE_PRED,
        }
        $any! { AnyHasVisibility HasVisibility
            Const: CONST,
            Enum: ENUM,
            ExternCrate: EXTERN_CRATE,
            Fn: FN,
            Impl: IMPL,
            MacroDef: MACRO_DEF,
            MacroRules: MACRO_RULES,
            Module: MODULE,
            RecordField: RECORD_FIELD,
            Static: STATIC,
            Struct: STRUCT,
            Trait: TRAIT,
            TupleField: TUPLE_FIELD,
            TypeAlias: TYPE_ALIAS,
            Union: UNION,
            Use: USE,
            Variant: VARIANT,
        }
    };
}

pub(crate) use syntax_nodes;

macro_rules! syntax_tokens {
    // Owned tokens lend their handle. Views copy it out with its tree lifetime.
    (owned) => { syntax_tokens!(@all SyntaxToken, [&]); };
    (view) => { syntax_tokens!(@all Token<'t>, [], Copy); };
    // The variant order is shared by token views and owned literals.
    (@literal $token:ident $(<$lt:lifetime>)? $(, $copy:ident)?) => {
        #[derive(Debug, Clone, PartialEq, Eq, Hash $(, $copy)?)]
        pub enum LiteralKind $(<$lt>)? {
            String(ast::String $(<$lt>)?),
            FString($token $(<$lt>)?),
            RegexString($token $(<$lt>)?),
            ByteString(ast::ByteString $(<$lt>)?),
            CString(ast::CString $(<$lt>)?),
            IntNumber(ast::IntNumber $(<$lt>)?),
            FloatNumber(ast::FloatNumber $(<$lt>)?),
            Char(ast::Char $(<$lt>)?),
            Byte(ast::Byte $(<$lt>)?),
            Bool(bool),
        }

        impl $(<$lt>)? LiteralKind $(<$lt>)? {
            fn from_token(syntax: $token $(<$lt>)?) -> Result<Self, SyntaxError> {
                let kind = syntax.kind();
                Ok(if kind == INT_NUMBER {
                    Self::IntNumber(ast::IntNumber { syntax })
                } else if kind == FLOAT_NUMBER {
                    Self::FloatNumber(ast::FloatNumber { syntax })
                } else if kind == STRING {
                    Self::String(ast::String { syntax })
                } else if kind == F_STRING {
                    Self::FString(syntax)
                } else if kind == REGEX_STRING {
                    Self::RegexString(syntax)
                } else if kind == BYTE_STRING {
                    Self::ByteString(ast::ByteString { syntax })
                } else if kind == C_STRING {
                    Self::CString(ast::CString { syntax })
                } else if kind == CHAR {
                    Self::Char(ast::Char { syntax })
                } else if kind == BYTE {
                    Self::Byte(ast::Byte { syntax })
                } else if matches!(kind, TRUE_KW | FALSE_KW) {
                    Self::Bool(kind == TRUE_KW)
                } else {
                    return Err(SyntaxError::new("Invalid literal token", syntax.text_range()));
                })
            }
        }
    };
    (@all $($mode:tt)+) => {
        syntax_tokens!(@one Byte BYTE $($mode)+);
        syntax_tokens!(@one ByteString BYTE_STRING $($mode)+);
        syntax_tokens!(@one CString C_STRING $($mode)+);
        syntax_tokens!(@one Char CHAR $($mode)+);
        syntax_tokens!(@one Comment COMMENT $($mode)+);
        syntax_tokens!(@one FloatNumber FLOAT_NUMBER $($mode)+);
        syntax_tokens!(@one Ident IDENT $($mode)+);
        syntax_tokens!(@one IntNumber INT_NUMBER $($mode)+);
        syntax_tokens!(@one String STRING $($mode)+);
        syntax_tokens!(@one Whitespace WHITESPACE $($mode)+);
    };
    (@one $name:ident $kind:ident $token:ident $(<$lt:lifetime>)?, [$($borrow:tt)?] $(, $copy:ident)?) => {
        #[derive(Debug, Clone, PartialEq, Eq, Hash $(, $copy)?)]
        pub struct $name $(<$lt>)? {
            pub(crate) syntax: $token $(<$lt>)?,
        }
        impl $(<$lt>)? core::fmt::Display for $name $(<$lt>)? {
            fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
                core::fmt::Display::fmt(&self.syntax, f)
            }
        }
        impl $(<$lt>)? AstToken $(<$lt>)? for $name $(<$lt>)? {
            fn can_cast(kind: SyntaxKind) -> bool { kind == $kind }
            fn cast(syntax: $token $(<$lt>)?) -> Option<Self> {
                if Self::can_cast(syntax.kind()) { Some(Self { syntax }) } else { None }
            }
            fn syntax(&self) -> $($borrow)? $token $(<$lt>)? { $($borrow)? self.syntax }
        }
    };
}

pub(crate) use syntax_tokens;
