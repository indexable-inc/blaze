//! Check each typed view accessor against its handle on the same node.
//! Keep these independent comparisons in sync with `src/ast/generated/nodes.rs`
//! and `src/view/generated/nodes.rs`.

use syntax::{
    AstNode as _, SyntaxNode, ast,
    view::{self, AstNode as _},
};

fn range(it: &SyntaxNode) -> (syntax::SyntaxKind, syntax::TextRange) {
    (it.kind(), it.text_range())
}

fn view_range(it: view::Node<'_>) -> (syntax::SyntaxKind, syntax::TextRange) {
    (it.kind(), it.text_range())
}

/// Checks `handle` and `node`, the same node of the same tree, as every type they cast to.
pub fn check(handle: &SyntaxNode, node: view::Node<'_>) {
    assert_eq!(range(handle), view_range(node));
    assert_eq!(<ast::Abi>::can_cast(handle.kind()), <view::Abi<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::Abi::cast(handle.clone()), view::Abi::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.extern_token().map(|it| (it.kind(), it.text_range())),
            v.extern_token().map(|it| (it.kind(), it.text_range())),
            "Abi::extern_token"
        );
        assert_eq!(
            h.string_token().map(|it| (it.kind(), it.text_range())),
            v.string_token().map(|it| (it.kind(), it.text_range())),
            "Abi::string_token"
        );
    }
    assert_eq!(<ast::ArgList>::can_cast(handle.kind()), <view::ArgList<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::ArgList::cast(handle.clone()), view::ArgList::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.l_paren_token().map(|it| (it.kind(), it.text_range())),
            v.l_paren_token().map(|it| (it.kind(), it.text_range())),
            "ArgList::l_paren_token"
        );
        assert_eq!(
            h.r_paren_token().map(|it| (it.kind(), it.text_range())),
            v.r_paren_token().map(|it| (it.kind(), it.text_range())),
            "ArgList::r_paren_token"
        );
    }
    assert_eq!(
        <ast::ArrayExpr>::can_cast(handle.kind()),
        <view::ArrayExpr<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::ArrayExpr::cast(handle.clone()), view::ArrayExpr::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.expr().map(|it| range(it.syntax())),
            v.expr().map(|it| view_range(it.syntax())),
            "ArrayExpr::expr"
        );
        assert!(
            h.exprs().map(|it| range(it.syntax())).eq(v.exprs().map(|it| view_range(it.syntax()))),
            "ArrayExpr::exprs"
        );
        assert_eq!(
            h.l_brack_token().map(|it| (it.kind(), it.text_range())),
            v.l_brack_token().map(|it| (it.kind(), it.text_range())),
            "ArrayExpr::l_brack_token"
        );
        assert_eq!(
            h.r_brack_token().map(|it| (it.kind(), it.text_range())),
            v.r_brack_token().map(|it| (it.kind(), it.text_range())),
            "ArrayExpr::r_brack_token"
        );
        assert_eq!(
            h.semicolon_token().map(|it| (it.kind(), it.text_range())),
            v.semicolon_token().map(|it| (it.kind(), it.text_range())),
            "ArrayExpr::semicolon_token"
        );
    }
    assert_eq!(
        <ast::ArrayType>::can_cast(handle.kind()),
        <view::ArrayType<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::ArrayType::cast(handle.clone()), view::ArrayType::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.const_arg().map(|it| range(it.syntax())),
            v.const_arg().map(|it| view_range(it.syntax())),
            "ArrayType::const_arg"
        );
        assert_eq!(
            h.ty().map(|it| range(it.syntax())),
            v.ty().map(|it| view_range(it.syntax())),
            "ArrayType::ty"
        );
        assert_eq!(
            h.l_brack_token().map(|it| (it.kind(), it.text_range())),
            v.l_brack_token().map(|it| (it.kind(), it.text_range())),
            "ArrayType::l_brack_token"
        );
        assert_eq!(
            h.r_brack_token().map(|it| (it.kind(), it.text_range())),
            v.r_brack_token().map(|it| (it.kind(), it.text_range())),
            "ArrayType::r_brack_token"
        );
        assert_eq!(
            h.semicolon_token().map(|it| (it.kind(), it.text_range())),
            v.semicolon_token().map(|it| (it.kind(), it.text_range())),
            "ArrayType::semicolon_token"
        );
    }
    assert_eq!(
        <ast::AsmClobberAbi>::can_cast(handle.kind()),
        <view::AsmClobberAbi<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::AsmClobberAbi::cast(handle.clone()), view::AsmClobberAbi::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.l_paren_token().map(|it| (it.kind(), it.text_range())),
            v.l_paren_token().map(|it| (it.kind(), it.text_range())),
            "AsmClobberAbi::l_paren_token"
        );
        assert_eq!(
            h.r_paren_token().map(|it| (it.kind(), it.text_range())),
            v.r_paren_token().map(|it| (it.kind(), it.text_range())),
            "AsmClobberAbi::r_paren_token"
        );
        assert_eq!(
            h.clobber_abi_token().map(|it| (it.kind(), it.text_range())),
            v.clobber_abi_token().map(|it| (it.kind(), it.text_range())),
            "AsmClobberAbi::clobber_abi_token"
        );
        assert_eq!(
            h.string_token().map(|it| (it.kind(), it.text_range())),
            v.string_token().map(|it| (it.kind(), it.text_range())),
            "AsmClobberAbi::string_token"
        );
    }
    assert_eq!(
        <ast::AsmConst>::can_cast(handle.kind()),
        <view::AsmConst<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::AsmConst::cast(handle.clone()), view::AsmConst::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.expr().map(|it| range(it.syntax())),
            v.expr().map(|it| view_range(it.syntax())),
            "AsmConst::expr"
        );
        assert_eq!(
            h.const_token().map(|it| (it.kind(), it.text_range())),
            v.const_token().map(|it| (it.kind(), it.text_range())),
            "AsmConst::const_token"
        );
    }
    assert_eq!(
        <ast::AsmDirSpec>::can_cast(handle.kind()),
        <view::AsmDirSpec<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::AsmDirSpec::cast(handle.clone()), view::AsmDirSpec::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.in_token().map(|it| (it.kind(), it.text_range())),
            v.in_token().map(|it| (it.kind(), it.text_range())),
            "AsmDirSpec::in_token"
        );
        assert_eq!(
            h.inlateout_token().map(|it| (it.kind(), it.text_range())),
            v.inlateout_token().map(|it| (it.kind(), it.text_range())),
            "AsmDirSpec::inlateout_token"
        );
        assert_eq!(
            h.inout_token().map(|it| (it.kind(), it.text_range())),
            v.inout_token().map(|it| (it.kind(), it.text_range())),
            "AsmDirSpec::inout_token"
        );
        assert_eq!(
            h.lateout_token().map(|it| (it.kind(), it.text_range())),
            v.lateout_token().map(|it| (it.kind(), it.text_range())),
            "AsmDirSpec::lateout_token"
        );
        assert_eq!(
            h.out_token().map(|it| (it.kind(), it.text_range())),
            v.out_token().map(|it| (it.kind(), it.text_range())),
            "AsmDirSpec::out_token"
        );
    }
    assert_eq!(<ast::AsmExpr>::can_cast(handle.kind()), <view::AsmExpr<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::AsmExpr::cast(handle.clone()), view::AsmExpr::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert!(
            h.asm_pieces()
                .map(|it| range(it.syntax()))
                .eq(v.asm_pieces().map(|it| view_range(it.syntax()))),
            "AsmExpr::asm_pieces"
        );
        assert!(
            h.template()
                .map(|it| range(it.syntax()))
                .eq(v.template().map(|it| view_range(it.syntax()))),
            "AsmExpr::template"
        );
        assert_eq!(
            h.pound_token().map(|it| (it.kind(), it.text_range())),
            v.pound_token().map(|it| (it.kind(), it.text_range())),
            "AsmExpr::pound_token"
        );
        assert_eq!(
            h.l_paren_token().map(|it| (it.kind(), it.text_range())),
            v.l_paren_token().map(|it| (it.kind(), it.text_range())),
            "AsmExpr::l_paren_token"
        );
        assert_eq!(
            h.r_paren_token().map(|it| (it.kind(), it.text_range())),
            v.r_paren_token().map(|it| (it.kind(), it.text_range())),
            "AsmExpr::r_paren_token"
        );
        assert_eq!(
            h.comma_token().map(|it| (it.kind(), it.text_range())),
            v.comma_token().map(|it| (it.kind(), it.text_range())),
            "AsmExpr::comma_token"
        );
        assert_eq!(
            h.asm_token().map(|it| (it.kind(), it.text_range())),
            v.asm_token().map(|it| (it.kind(), it.text_range())),
            "AsmExpr::asm_token"
        );
        assert_eq!(
            h.builtin_token().map(|it| (it.kind(), it.text_range())),
            v.builtin_token().map(|it| (it.kind(), it.text_range())),
            "AsmExpr::builtin_token"
        );
        assert_eq!(
            h.global_asm_token().map(|it| (it.kind(), it.text_range())),
            v.global_asm_token().map(|it| (it.kind(), it.text_range())),
            "AsmExpr::global_asm_token"
        );
        assert_eq!(
            h.naked_asm_token().map(|it| (it.kind(), it.text_range())),
            v.naked_asm_token().map(|it| (it.kind(), it.text_range())),
            "AsmExpr::naked_asm_token"
        );
    }
    assert_eq!(
        <ast::AsmLabel>::can_cast(handle.kind()),
        <view::AsmLabel<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::AsmLabel::cast(handle.clone()), view::AsmLabel::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.block_expr().map(|it| range(it.syntax())),
            v.block_expr().map(|it| view_range(it.syntax())),
            "AsmLabel::block_expr"
        );
        assert_eq!(
            h.label_token().map(|it| (it.kind(), it.text_range())),
            v.label_token().map(|it| (it.kind(), it.text_range())),
            "AsmLabel::label_token"
        );
    }
    assert_eq!(
        <ast::AsmOperandExpr>::can_cast(handle.kind()),
        <view::AsmOperandExpr<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::AsmOperandExpr::cast(handle.clone()), view::AsmOperandExpr::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.in_expr().map(|it| range(it.syntax())),
            v.in_expr().map(|it| view_range(it.syntax())),
            "AsmOperandExpr::in_expr"
        );
        assert_eq!(
            h.out_expr().map(|it| range(it.syntax())),
            v.out_expr().map(|it| view_range(it.syntax())),
            "AsmOperandExpr::out_expr"
        );
        assert_eq!(
            h.fat_arrow_token().map(|it| (it.kind(), it.text_range())),
            v.fat_arrow_token().map(|it| (it.kind(), it.text_range())),
            "AsmOperandExpr::fat_arrow_token"
        );
    }
    assert_eq!(
        <ast::AsmOperandNamed>::can_cast(handle.kind()),
        <view::AsmOperandNamed<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::AsmOperandNamed::cast(handle.clone()), view::AsmOperandNamed::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.asm_operand().map(|it| range(it.syntax())),
            v.asm_operand().map(|it| view_range(it.syntax())),
            "AsmOperandNamed::asm_operand"
        );
        assert_eq!(
            h.eq_token().map(|it| (it.kind(), it.text_range())),
            v.eq_token().map(|it| (it.kind(), it.text_range())),
            "AsmOperandNamed::eq_token"
        );
    }
    assert_eq!(
        <ast::AsmOption>::can_cast(handle.kind()),
        <view::AsmOption<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::AsmOption::cast(handle.clone()), view::AsmOption::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.att_syntax_token().map(|it| (it.kind(), it.text_range())),
            v.att_syntax_token().map(|it| (it.kind(), it.text_range())),
            "AsmOption::att_syntax_token"
        );
        assert_eq!(
            h.may_unwind_token().map(|it| (it.kind(), it.text_range())),
            v.may_unwind_token().map(|it| (it.kind(), it.text_range())),
            "AsmOption::may_unwind_token"
        );
        assert_eq!(
            h.nomem_token().map(|it| (it.kind(), it.text_range())),
            v.nomem_token().map(|it| (it.kind(), it.text_range())),
            "AsmOption::nomem_token"
        );
        assert_eq!(
            h.noreturn_token().map(|it| (it.kind(), it.text_range())),
            v.noreturn_token().map(|it| (it.kind(), it.text_range())),
            "AsmOption::noreturn_token"
        );
        assert_eq!(
            h.nostack_token().map(|it| (it.kind(), it.text_range())),
            v.nostack_token().map(|it| (it.kind(), it.text_range())),
            "AsmOption::nostack_token"
        );
        assert_eq!(
            h.preserves_flags_token().map(|it| (it.kind(), it.text_range())),
            v.preserves_flags_token().map(|it| (it.kind(), it.text_range())),
            "AsmOption::preserves_flags_token"
        );
        assert_eq!(
            h.pure_token().map(|it| (it.kind(), it.text_range())),
            v.pure_token().map(|it| (it.kind(), it.text_range())),
            "AsmOption::pure_token"
        );
        assert_eq!(
            h.raw_token().map(|it| (it.kind(), it.text_range())),
            v.raw_token().map(|it| (it.kind(), it.text_range())),
            "AsmOption::raw_token"
        );
        assert_eq!(
            h.readonly_token().map(|it| (it.kind(), it.text_range())),
            v.readonly_token().map(|it| (it.kind(), it.text_range())),
            "AsmOption::readonly_token"
        );
    }
    assert_eq!(
        <ast::AsmOptions>::can_cast(handle.kind()),
        <view::AsmOptions<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::AsmOptions::cast(handle.clone()), view::AsmOptions::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert!(
            h.asm_options()
                .map(|it| range(it.syntax()))
                .eq(v.asm_options().map(|it| view_range(it.syntax()))),
            "AsmOptions::asm_options"
        );
        assert_eq!(
            h.l_paren_token().map(|it| (it.kind(), it.text_range())),
            v.l_paren_token().map(|it| (it.kind(), it.text_range())),
            "AsmOptions::l_paren_token"
        );
        assert_eq!(
            h.r_paren_token().map(|it| (it.kind(), it.text_range())),
            v.r_paren_token().map(|it| (it.kind(), it.text_range())),
            "AsmOptions::r_paren_token"
        );
        assert_eq!(
            h.comma_token().map(|it| (it.kind(), it.text_range())),
            v.comma_token().map(|it| (it.kind(), it.text_range())),
            "AsmOptions::comma_token"
        );
        assert_eq!(
            h.options_token().map(|it| (it.kind(), it.text_range())),
            v.options_token().map(|it| (it.kind(), it.text_range())),
            "AsmOptions::options_token"
        );
    }
    assert_eq!(
        <ast::AsmRegOperand>::can_cast(handle.kind()),
        <view::AsmRegOperand<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::AsmRegOperand::cast(handle.clone()), view::AsmRegOperand::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.asm_dir_spec().map(|it| range(it.syntax())),
            v.asm_dir_spec().map(|it| view_range(it.syntax())),
            "AsmRegOperand::asm_dir_spec"
        );
        assert_eq!(
            h.asm_operand_expr().map(|it| range(it.syntax())),
            v.asm_operand_expr().map(|it| view_range(it.syntax())),
            "AsmRegOperand::asm_operand_expr"
        );
        assert_eq!(
            h.asm_reg_spec().map(|it| range(it.syntax())),
            v.asm_reg_spec().map(|it| view_range(it.syntax())),
            "AsmRegOperand::asm_reg_spec"
        );
        assert_eq!(
            h.l_paren_token().map(|it| (it.kind(), it.text_range())),
            v.l_paren_token().map(|it| (it.kind(), it.text_range())),
            "AsmRegOperand::l_paren_token"
        );
        assert_eq!(
            h.r_paren_token().map(|it| (it.kind(), it.text_range())),
            v.r_paren_token().map(|it| (it.kind(), it.text_range())),
            "AsmRegOperand::r_paren_token"
        );
    }
    assert_eq!(
        <ast::AsmRegSpec>::can_cast(handle.kind()),
        <view::AsmRegSpec<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::AsmRegSpec::cast(handle.clone()), view::AsmRegSpec::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.name_ref().map(|it| range(it.syntax())),
            v.name_ref().map(|it| view_range(it.syntax())),
            "AsmRegSpec::name_ref"
        );
        assert_eq!(
            h.string_token().map(|it| (it.kind(), it.text_range())),
            v.string_token().map(|it| (it.kind(), it.text_range())),
            "AsmRegSpec::string_token"
        );
    }
    assert_eq!(<ast::AsmSym>::can_cast(handle.kind()), <view::AsmSym<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::AsmSym::cast(handle.clone()), view::AsmSym::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.path().map(|it| range(it.syntax())),
            v.path().map(|it| view_range(it.syntax())),
            "AsmSym::path"
        );
        assert_eq!(
            h.sym_token().map(|it| (it.kind(), it.text_range())),
            v.sym_token().map(|it| (it.kind(), it.text_range())),
            "AsmSym::sym_token"
        );
    }
    assert_eq!(
        <ast::AssocItemList>::can_cast(handle.kind()),
        <view::AssocItemList<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::AssocItemList::cast(handle.clone()), view::AssocItemList::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert!(
            h.assoc_items()
                .map(|it| range(it.syntax()))
                .eq(v.assoc_items().map(|it| view_range(it.syntax()))),
            "AssocItemList::assoc_items"
        );
        assert_eq!(
            h.l_curly_token().map(|it| (it.kind(), it.text_range())),
            v.l_curly_token().map(|it| (it.kind(), it.text_range())),
            "AssocItemList::l_curly_token"
        );
        assert_eq!(
            h.r_curly_token().map(|it| (it.kind(), it.text_range())),
            v.r_curly_token().map(|it| (it.kind(), it.text_range())),
            "AssocItemList::r_curly_token"
        );
    }
    assert_eq!(
        <ast::AssocTypeArg>::can_cast(handle.kind()),
        <view::AssocTypeArg<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::AssocTypeArg::cast(handle.clone()), view::AssocTypeArg::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.const_arg().map(|it| range(it.syntax())),
            v.const_arg().map(|it| view_range(it.syntax())),
            "AssocTypeArg::const_arg"
        );
        assert_eq!(
            h.name_ref().map(|it| range(it.syntax())),
            v.name_ref().map(|it| view_range(it.syntax())),
            "AssocTypeArg::name_ref"
        );
        assert_eq!(
            h.param_list().map(|it| range(it.syntax())),
            v.param_list().map(|it| view_range(it.syntax())),
            "AssocTypeArg::param_list"
        );
        assert_eq!(
            h.ret_type().map(|it| range(it.syntax())),
            v.ret_type().map(|it| view_range(it.syntax())),
            "AssocTypeArg::ret_type"
        );
        assert_eq!(
            h.return_type_syntax().map(|it| range(it.syntax())),
            v.return_type_syntax().map(|it| view_range(it.syntax())),
            "AssocTypeArg::return_type_syntax"
        );
        assert_eq!(
            h.ty().map(|it| range(it.syntax())),
            v.ty().map(|it| view_range(it.syntax())),
            "AssocTypeArg::ty"
        );
        assert_eq!(
            h.eq_token().map(|it| (it.kind(), it.text_range())),
            v.eq_token().map(|it| (it.kind(), it.text_range())),
            "AssocTypeArg::eq_token"
        );
    }
    assert_eq!(<ast::Attr>::can_cast(handle.kind()), <view::Attr<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::Attr::cast(handle.clone()), view::Attr::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.meta().map(|it| range(it.syntax())),
            v.meta().map(|it| view_range(it.syntax())),
            "Attr::meta"
        );
        assert_eq!(
            h.excl_token().map(|it| (it.kind(), it.text_range())),
            v.excl_token().map(|it| (it.kind(), it.text_range())),
            "Attr::excl_token"
        );
        assert_eq!(
            h.pound_token().map(|it| (it.kind(), it.text_range())),
            v.pound_token().map(|it| (it.kind(), it.text_range())),
            "Attr::pound_token"
        );
        assert_eq!(
            h.l_brack_token().map(|it| (it.kind(), it.text_range())),
            v.l_brack_token().map(|it| (it.kind(), it.text_range())),
            "Attr::l_brack_token"
        );
        assert_eq!(
            h.r_brack_token().map(|it| (it.kind(), it.text_range())),
            v.r_brack_token().map(|it| (it.kind(), it.text_range())),
            "Attr::r_brack_token"
        );
    }
    assert_eq!(
        <ast::AwaitExpr>::can_cast(handle.kind()),
        <view::AwaitExpr<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::AwaitExpr::cast(handle.clone()), view::AwaitExpr::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.expr().map(|it| range(it.syntax())),
            v.expr().map(|it| view_range(it.syntax())),
            "AwaitExpr::expr"
        );
        assert_eq!(
            h.dot_token().map(|it| (it.kind(), it.text_range())),
            v.dot_token().map(|it| (it.kind(), it.text_range())),
            "AwaitExpr::dot_token"
        );
        assert_eq!(
            h.await_token().map(|it| (it.kind(), it.text_range())),
            v.await_token().map(|it| (it.kind(), it.text_range())),
            "AwaitExpr::await_token"
        );
    }
    assert_eq!(
        <ast::BecomeExpr>::can_cast(handle.kind()),
        <view::BecomeExpr<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::BecomeExpr::cast(handle.clone()), view::BecomeExpr::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.expr().map(|it| range(it.syntax())),
            v.expr().map(|it| view_range(it.syntax())),
            "BecomeExpr::expr"
        );
        assert_eq!(
            h.become_token().map(|it| (it.kind(), it.text_range())),
            v.become_token().map(|it| (it.kind(), it.text_range())),
            "BecomeExpr::become_token"
        );
    }
    assert_eq!(<ast::BinExpr>::can_cast(handle.kind()), <view::BinExpr<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::BinExpr::cast(handle.clone()), view::BinExpr::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
    }
    assert_eq!(
        <ast::BlockExpr>::can_cast(handle.kind()),
        <view::BlockExpr<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::BlockExpr::cast(handle.clone()), view::BlockExpr::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.label().map(|it| range(it.syntax())),
            v.label().map(|it| view_range(it.syntax())),
            "BlockExpr::label"
        );
        assert_eq!(
            h.stmt_list().map(|it| range(it.syntax())),
            v.stmt_list().map(|it| view_range(it.syntax())),
            "BlockExpr::stmt_list"
        );
        assert_eq!(
            h.try_block_modifier().map(|it| range(it.syntax())),
            v.try_block_modifier().map(|it| view_range(it.syntax())),
            "BlockExpr::try_block_modifier"
        );
        assert_eq!(
            h.async_token().map(|it| (it.kind(), it.text_range())),
            v.async_token().map(|it| (it.kind(), it.text_range())),
            "BlockExpr::async_token"
        );
        assert_eq!(
            h.const_token().map(|it| (it.kind(), it.text_range())),
            v.const_token().map(|it| (it.kind(), it.text_range())),
            "BlockExpr::const_token"
        );
        assert_eq!(
            h.gen_token().map(|it| (it.kind(), it.text_range())),
            v.gen_token().map(|it| (it.kind(), it.text_range())),
            "BlockExpr::gen_token"
        );
        assert_eq!(
            h.ghost_token().map(|it| (it.kind(), it.text_range())),
            v.ghost_token().map(|it| (it.kind(), it.text_range())),
            "BlockExpr::ghost_token"
        );
        assert_eq!(
            h.move_token().map(|it| (it.kind(), it.text_range())),
            v.move_token().map(|it| (it.kind(), it.text_range())),
            "BlockExpr::move_token"
        );
        assert_eq!(
            h.proof_token().map(|it| (it.kind(), it.text_range())),
            v.proof_token().map(|it| (it.kind(), it.text_range())),
            "BlockExpr::proof_token"
        );
        assert_eq!(
            h.unsafe_token().map(|it| (it.kind(), it.text_range())),
            v.unsafe_token().map(|it| (it.kind(), it.text_range())),
            "BlockExpr::unsafe_token"
        );
    }
    assert_eq!(<ast::BoxPat>::can_cast(handle.kind()), <view::BoxPat<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::BoxPat::cast(handle.clone()), view::BoxPat::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.pat().map(|it| range(it.syntax())),
            v.pat().map(|it| view_range(it.syntax())),
            "BoxPat::pat"
        );
        assert_eq!(
            h.box_token().map(|it| (it.kind(), it.text_range())),
            v.box_token().map(|it| (it.kind(), it.text_range())),
            "BoxPat::box_token"
        );
    }
    assert_eq!(
        <ast::BreakExpr>::can_cast(handle.kind()),
        <view::BreakExpr<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::BreakExpr::cast(handle.clone()), view::BreakExpr::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.expr().map(|it| range(it.syntax())),
            v.expr().map(|it| view_range(it.syntax())),
            "BreakExpr::expr"
        );
        assert_eq!(
            h.lifetime().map(|it| range(it.syntax())),
            v.lifetime().map(|it| view_range(it.syntax())),
            "BreakExpr::lifetime"
        );
        assert_eq!(
            h.break_token().map(|it| (it.kind(), it.text_range())),
            v.break_token().map(|it| (it.kind(), it.text_range())),
            "BreakExpr::break_token"
        );
    }
    assert_eq!(
        <ast::CallExpr>::can_cast(handle.kind()),
        <view::CallExpr<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::CallExpr::cast(handle.clone()), view::CallExpr::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.expr().map(|it| range(it.syntax())),
            v.expr().map(|it| view_range(it.syntax())),
            "CallExpr::expr"
        );
    }
    assert_eq!(
        <ast::CastExpr>::can_cast(handle.kind()),
        <view::CastExpr<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::CastExpr::cast(handle.clone()), view::CastExpr::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.expr().map(|it| range(it.syntax())),
            v.expr().map(|it| view_range(it.syntax())),
            "CastExpr::expr"
        );
        assert_eq!(
            h.ty().map(|it| range(it.syntax())),
            v.ty().map(|it| view_range(it.syntax())),
            "CastExpr::ty"
        );
        assert_eq!(
            h.as_token().map(|it| (it.kind(), it.text_range())),
            v.as_token().map(|it| (it.kind(), it.text_range())),
            "CastExpr::as_token"
        );
    }
    assert_eq!(<ast::CfgAtom>::can_cast(handle.kind()), <view::CfgAtom<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::CfgAtom::cast(handle.clone()), view::CfgAtom::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.literal().map(|it| range(it.syntax())),
            v.literal().map(|it| view_range(it.syntax())),
            "CfgAtom::literal"
        );
        assert_eq!(
            h.eq_token().map(|it| (it.kind(), it.text_range())),
            v.eq_token().map(|it| (it.kind(), it.text_range())),
            "CfgAtom::eq_token"
        );
        assert_eq!(
            h.false_token().map(|it| (it.kind(), it.text_range())),
            v.false_token().map(|it| (it.kind(), it.text_range())),
            "CfgAtom::false_token"
        );
        assert_eq!(
            h.ident_token().map(|it| (it.kind(), it.text_range())),
            v.ident_token().map(|it| (it.kind(), it.text_range())),
            "CfgAtom::ident_token"
        );
        assert_eq!(
            h.string_token().map(|it| (it.kind(), it.text_range())),
            v.string_token().map(|it| (it.kind(), it.text_range())),
            "CfgAtom::string_token"
        );
        assert_eq!(
            h.true_token().map(|it| (it.kind(), it.text_range())),
            v.true_token().map(|it| (it.kind(), it.text_range())),
            "CfgAtom::true_token"
        );
    }
    assert_eq!(
        <ast::CfgAttrMeta>::can_cast(handle.kind()),
        <view::CfgAttrMeta<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::CfgAttrMeta::cast(handle.clone()), view::CfgAttrMeta::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.cfg_predicate().map(|it| range(it.syntax())),
            v.cfg_predicate().map(|it| view_range(it.syntax())),
            "CfgAttrMeta::cfg_predicate"
        );
        assert!(
            h.metas().map(|it| range(it.syntax())).eq(v.metas().map(|it| view_range(it.syntax()))),
            "CfgAttrMeta::metas"
        );
        assert_eq!(
            h.l_paren_token().map(|it| (it.kind(), it.text_range())),
            v.l_paren_token().map(|it| (it.kind(), it.text_range())),
            "CfgAttrMeta::l_paren_token"
        );
        assert_eq!(
            h.r_paren_token().map(|it| (it.kind(), it.text_range())),
            v.r_paren_token().map(|it| (it.kind(), it.text_range())),
            "CfgAttrMeta::r_paren_token"
        );
        assert_eq!(
            h.comma_token().map(|it| (it.kind(), it.text_range())),
            v.comma_token().map(|it| (it.kind(), it.text_range())),
            "CfgAttrMeta::comma_token"
        );
        assert_eq!(
            h.cfg_attr_token().map(|it| (it.kind(), it.text_range())),
            v.cfg_attr_token().map(|it| (it.kind(), it.text_range())),
            "CfgAttrMeta::cfg_attr_token"
        );
    }
    assert_eq!(
        <ast::CfgComposite>::can_cast(handle.kind()),
        <view::CfgComposite<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::CfgComposite::cast(handle.clone()), view::CfgComposite::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert!(
            h.cfg_predicates()
                .map(|it| range(it.syntax()))
                .eq(v.cfg_predicates().map(|it| view_range(it.syntax()))),
            "CfgComposite::cfg_predicates"
        );
        assert_eq!(
            h.l_paren_token().map(|it| (it.kind(), it.text_range())),
            v.l_paren_token().map(|it| (it.kind(), it.text_range())),
            "CfgComposite::l_paren_token"
        );
        assert_eq!(
            h.r_paren_token().map(|it| (it.kind(), it.text_range())),
            v.r_paren_token().map(|it| (it.kind(), it.text_range())),
            "CfgComposite::r_paren_token"
        );
        assert_eq!(
            h.keyword().map(|it| (it.kind(), it.text_range())),
            v.keyword().map(|it| (it.kind(), it.text_range())),
            "CfgComposite::keyword"
        );
    }
    assert_eq!(<ast::CfgMeta>::can_cast(handle.kind()), <view::CfgMeta<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::CfgMeta::cast(handle.clone()), view::CfgMeta::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.cfg_predicate().map(|it| range(it.syntax())),
            v.cfg_predicate().map(|it| view_range(it.syntax())),
            "CfgMeta::cfg_predicate"
        );
        assert_eq!(
            h.l_paren_token().map(|it| (it.kind(), it.text_range())),
            v.l_paren_token().map(|it| (it.kind(), it.text_range())),
            "CfgMeta::l_paren_token"
        );
        assert_eq!(
            h.r_paren_token().map(|it| (it.kind(), it.text_range())),
            v.r_paren_token().map(|it| (it.kind(), it.text_range())),
            "CfgMeta::r_paren_token"
        );
        assert_eq!(
            h.comma_token().map(|it| (it.kind(), it.text_range())),
            v.comma_token().map(|it| (it.kind(), it.text_range())),
            "CfgMeta::comma_token"
        );
        assert_eq!(
            h.cfg_token().map(|it| (it.kind(), it.text_range())),
            v.cfg_token().map(|it| (it.kind(), it.text_range())),
            "CfgMeta::cfg_token"
        );
    }
    assert_eq!(
        <ast::CfgPredExpr>::can_cast(handle.kind()),
        <view::CfgPredExpr<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::CfgPredExpr::cast(handle.clone()), view::CfgPredExpr::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.cfg_predicate().map(|it| range(it.syntax())),
            v.cfg_predicate().map(|it| view_range(it.syntax())),
            "CfgPredExpr::cfg_predicate"
        );
        assert_eq!(
            h.pound_token().map(|it| (it.kind(), it.text_range())),
            v.pound_token().map(|it| (it.kind(), it.text_range())),
            "CfgPredExpr::pound_token"
        );
        assert_eq!(
            h.l_paren_token().map(|it| (it.kind(), it.text_range())),
            v.l_paren_token().map(|it| (it.kind(), it.text_range())),
            "CfgPredExpr::l_paren_token"
        );
        assert_eq!(
            h.r_paren_token().map(|it| (it.kind(), it.text_range())),
            v.r_paren_token().map(|it| (it.kind(), it.text_range())),
            "CfgPredExpr::r_paren_token"
        );
        assert_eq!(
            h.comma_token().map(|it| (it.kind(), it.text_range())),
            v.comma_token().map(|it| (it.kind(), it.text_range())),
            "CfgPredExpr::comma_token"
        );
        assert_eq!(
            h.builtin_token().map(|it| (it.kind(), it.text_range())),
            v.builtin_token().map(|it| (it.kind(), it.text_range())),
            "CfgPredExpr::builtin_token"
        );
        assert_eq!(
            h.cfg_token().map(|it| (it.kind(), it.text_range())),
            v.cfg_token().map(|it| (it.kind(), it.text_range())),
            "CfgPredExpr::cfg_token"
        );
    }
    assert_eq!(
        <ast::CfgPredPat>::can_cast(handle.kind()),
        <view::CfgPredPat<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::CfgPredPat::cast(handle.clone()), view::CfgPredPat::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.cfg_predicate().map(|it| range(it.syntax())),
            v.cfg_predicate().map(|it| view_range(it.syntax())),
            "CfgPredPat::cfg_predicate"
        );
        assert_eq!(
            h.pound_token().map(|it| (it.kind(), it.text_range())),
            v.pound_token().map(|it| (it.kind(), it.text_range())),
            "CfgPredPat::pound_token"
        );
        assert_eq!(
            h.l_paren_token().map(|it| (it.kind(), it.text_range())),
            v.l_paren_token().map(|it| (it.kind(), it.text_range())),
            "CfgPredPat::l_paren_token"
        );
        assert_eq!(
            h.r_paren_token().map(|it| (it.kind(), it.text_range())),
            v.r_paren_token().map(|it| (it.kind(), it.text_range())),
            "CfgPredPat::r_paren_token"
        );
        assert_eq!(
            h.comma_token().map(|it| (it.kind(), it.text_range())),
            v.comma_token().map(|it| (it.kind(), it.text_range())),
            "CfgPredPat::comma_token"
        );
        assert_eq!(
            h.builtin_token().map(|it| (it.kind(), it.text_range())),
            v.builtin_token().map(|it| (it.kind(), it.text_range())),
            "CfgPredPat::builtin_token"
        );
        assert_eq!(
            h.cfg_token().map(|it| (it.kind(), it.text_range())),
            v.cfg_token().map(|it| (it.kind(), it.text_range())),
            "CfgPredPat::cfg_token"
        );
    }
    assert_eq!(
        <ast::ClosureExpr>::can_cast(handle.kind()),
        <view::ClosureExpr<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::ClosureExpr::cast(handle.clone()), view::ClosureExpr::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.for_binder().map(|it| range(it.syntax())),
            v.for_binder().map(|it| view_range(it.syntax())),
            "ClosureExpr::for_binder"
        );
        assert_eq!(
            h.param_list().map(|it| range(it.syntax())),
            v.param_list().map(|it| view_range(it.syntax())),
            "ClosureExpr::param_list"
        );
        assert_eq!(
            h.ret_type().map(|it| range(it.syntax())),
            v.ret_type().map(|it| view_range(it.syntax())),
            "ClosureExpr::ret_type"
        );
        assert_eq!(
            h.async_token().map(|it| (it.kind(), it.text_range())),
            v.async_token().map(|it| (it.kind(), it.text_range())),
            "ClosureExpr::async_token"
        );
        assert_eq!(
            h.const_token().map(|it| (it.kind(), it.text_range())),
            v.const_token().map(|it| (it.kind(), it.text_range())),
            "ClosureExpr::const_token"
        );
        assert_eq!(
            h.gen_token().map(|it| (it.kind(), it.text_range())),
            v.gen_token().map(|it| (it.kind(), it.text_range())),
            "ClosureExpr::gen_token"
        );
        assert_eq!(
            h.move_token().map(|it| (it.kind(), it.text_range())),
            v.move_token().map(|it| (it.kind(), it.text_range())),
            "ClosureExpr::move_token"
        );
        assert_eq!(
            h.static_token().map(|it| (it.kind(), it.text_range())),
            v.static_token().map(|it| (it.kind(), it.text_range())),
            "ClosureExpr::static_token"
        );
    }
    assert_eq!(<ast::Const>::can_cast(handle.kind()), <view::Const<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::Const::cast(handle.clone()), view::Const::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.ty().map(|it| range(it.syntax())),
            v.ty().map(|it| view_range(it.syntax())),
            "Const::ty"
        );
        assert_eq!(
            h.colon_token().map(|it| (it.kind(), it.text_range())),
            v.colon_token().map(|it| (it.kind(), it.text_range())),
            "Const::colon_token"
        );
        assert_eq!(
            h.semicolon_token().map(|it| (it.kind(), it.text_range())),
            v.semicolon_token().map(|it| (it.kind(), it.text_range())),
            "Const::semicolon_token"
        );
        assert_eq!(
            h.eq_token().map(|it| (it.kind(), it.text_range())),
            v.eq_token().map(|it| (it.kind(), it.text_range())),
            "Const::eq_token"
        );
        assert_eq!(
            h.underscore_token().map(|it| (it.kind(), it.text_range())),
            v.underscore_token().map(|it| (it.kind(), it.text_range())),
            "Const::underscore_token"
        );
        assert_eq!(
            h.const_token().map(|it| (it.kind(), it.text_range())),
            v.const_token().map(|it| (it.kind(), it.text_range())),
            "Const::const_token"
        );
        assert_eq!(
            h.default_token().map(|it| (it.kind(), it.text_range())),
            v.default_token().map(|it| (it.kind(), it.text_range())),
            "Const::default_token"
        );
        assert_eq!(
            h.type_token().map(|it| (it.kind(), it.text_range())),
            v.type_token().map(|it| (it.kind(), it.text_range())),
            "Const::type_token"
        );
    }
    assert_eq!(
        <ast::ConstArg>::can_cast(handle.kind()),
        <view::ConstArg<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::ConstArg::cast(handle.clone()), view::ConstArg::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.expr().map(|it| range(it.syntax())),
            v.expr().map(|it| view_range(it.syntax())),
            "ConstArg::expr"
        );
    }
    assert_eq!(
        <ast::ConstBlockPat>::can_cast(handle.kind()),
        <view::ConstBlockPat<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::ConstBlockPat::cast(handle.clone()), view::ConstBlockPat::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.block_expr().map(|it| range(it.syntax())),
            v.block_expr().map(|it| view_range(it.syntax())),
            "ConstBlockPat::block_expr"
        );
        assert_eq!(
            h.const_token().map(|it| (it.kind(), it.text_range())),
            v.const_token().map(|it| (it.kind(), it.text_range())),
            "ConstBlockPat::const_token"
        );
    }
    assert_eq!(
        <ast::ConstParam>::can_cast(handle.kind()),
        <view::ConstParam<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::ConstParam::cast(handle.clone()), view::ConstParam::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.default_val().map(|it| range(it.syntax())),
            v.default_val().map(|it| view_range(it.syntax())),
            "ConstParam::default_val"
        );
        assert_eq!(
            h.ty().map(|it| range(it.syntax())),
            v.ty().map(|it| view_range(it.syntax())),
            "ConstParam::ty"
        );
        assert_eq!(
            h.colon_token().map(|it| (it.kind(), it.text_range())),
            v.colon_token().map(|it| (it.kind(), it.text_range())),
            "ConstParam::colon_token"
        );
        assert_eq!(
            h.eq_token().map(|it| (it.kind(), it.text_range())),
            v.eq_token().map(|it| (it.kind(), it.text_range())),
            "ConstParam::eq_token"
        );
        assert_eq!(
            h.const_token().map(|it| (it.kind(), it.text_range())),
            v.const_token().map(|it| (it.kind(), it.text_range())),
            "ConstParam::const_token"
        );
    }
    assert_eq!(
        <ast::ContinueExpr>::can_cast(handle.kind()),
        <view::ContinueExpr<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::ContinueExpr::cast(handle.clone()), view::ContinueExpr::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.lifetime().map(|it| range(it.syntax())),
            v.lifetime().map(|it| view_range(it.syntax())),
            "ContinueExpr::lifetime"
        );
        assert_eq!(
            h.continue_token().map(|it| (it.kind(), it.text_range())),
            v.continue_token().map(|it| (it.kind(), it.text_range())),
            "ContinueExpr::continue_token"
        );
    }
    assert_eq!(
        <ast::DerefPat>::can_cast(handle.kind()),
        <view::DerefPat<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::DerefPat::cast(handle.clone()), view::DerefPat::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.pat().map(|it| range(it.syntax())),
            v.pat().map(|it| view_range(it.syntax())),
            "DerefPat::pat"
        );
        assert_eq!(
            h.pound_token().map(|it| (it.kind(), it.text_range())),
            v.pound_token().map(|it| (it.kind(), it.text_range())),
            "DerefPat::pound_token"
        );
        assert_eq!(
            h.l_paren_token().map(|it| (it.kind(), it.text_range())),
            v.l_paren_token().map(|it| (it.kind(), it.text_range())),
            "DerefPat::l_paren_token"
        );
        assert_eq!(
            h.r_paren_token().map(|it| (it.kind(), it.text_range())),
            v.r_paren_token().map(|it| (it.kind(), it.text_range())),
            "DerefPat::r_paren_token"
        );
        assert_eq!(
            h.builtin_token().map(|it| (it.kind(), it.text_range())),
            v.builtin_token().map(|it| (it.kind(), it.text_range())),
            "DerefPat::builtin_token"
        );
        assert_eq!(
            h.deref_token().map(|it| (it.kind(), it.text_range())),
            v.deref_token().map(|it| (it.kind(), it.text_range())),
            "DerefPat::deref_token"
        );
    }
    assert_eq!(
        <ast::DocComment>::can_cast(handle.kind()),
        <view::DocComment<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::DocComment::cast(handle.clone()), view::DocComment::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.inner_doc_comment_token().map(|it| (it.kind(), it.text_range())),
            v.inner_doc_comment_token().map(|it| (it.kind(), it.text_range())),
            "DocComment::inner_doc_comment_token"
        );
        assert_eq!(
            h.outer_doc_comment_token().map(|it| (it.kind(), it.text_range())),
            v.outer_doc_comment_token().map(|it| (it.kind(), it.text_range())),
            "DocComment::outer_doc_comment_token"
        );
    }
    assert_eq!(
        <ast::DynTraitType>::can_cast(handle.kind()),
        <view::DynTraitType<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::DynTraitType::cast(handle.clone()), view::DynTraitType::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.type_bound_list().map(|it| range(it.syntax())),
            v.type_bound_list().map(|it| view_range(it.syntax())),
            "DynTraitType::type_bound_list"
        );
        assert_eq!(
            h.dyn_token().map(|it| (it.kind(), it.text_range())),
            v.dyn_token().map(|it| (it.kind(), it.text_range())),
            "DynTraitType::dyn_token"
        );
    }
    assert_eq!(<ast::Enum>::can_cast(handle.kind()), <view::Enum<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::Enum::cast(handle.clone()), view::Enum::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.variant_list().map(|it| range(it.syntax())),
            v.variant_list().map(|it| view_range(it.syntax())),
            "Enum::variant_list"
        );
        assert_eq!(
            h.enum_token().map(|it| (it.kind(), it.text_range())),
            v.enum_token().map(|it| (it.kind(), it.text_range())),
            "Enum::enum_token"
        );
    }
    assert_eq!(
        <ast::ExprStmt>::can_cast(handle.kind()),
        <view::ExprStmt<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::ExprStmt::cast(handle.clone()), view::ExprStmt::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.expr().map(|it| range(it.syntax())),
            v.expr().map(|it| view_range(it.syntax())),
            "ExprStmt::expr"
        );
        assert_eq!(
            h.semicolon_token().map(|it| (it.kind(), it.text_range())),
            v.semicolon_token().map(|it| (it.kind(), it.text_range())),
            "ExprStmt::semicolon_token"
        );
    }
    assert_eq!(
        <ast::ExternBlock>::can_cast(handle.kind()),
        <view::ExternBlock<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::ExternBlock::cast(handle.clone()), view::ExternBlock::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.abi().map(|it| range(it.syntax())),
            v.abi().map(|it| view_range(it.syntax())),
            "ExternBlock::abi"
        );
        assert_eq!(
            h.extern_item_list().map(|it| range(it.syntax())),
            v.extern_item_list().map(|it| view_range(it.syntax())),
            "ExternBlock::extern_item_list"
        );
        assert_eq!(
            h.unsafe_token().map(|it| (it.kind(), it.text_range())),
            v.unsafe_token().map(|it| (it.kind(), it.text_range())),
            "ExternBlock::unsafe_token"
        );
    }
    assert_eq!(
        <ast::ExternCrate>::can_cast(handle.kind()),
        <view::ExternCrate<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::ExternCrate::cast(handle.clone()), view::ExternCrate::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.name_ref().map(|it| range(it.syntax())),
            v.name_ref().map(|it| view_range(it.syntax())),
            "ExternCrate::name_ref"
        );
        assert_eq!(
            h.rename().map(|it| range(it.syntax())),
            v.rename().map(|it| view_range(it.syntax())),
            "ExternCrate::rename"
        );
        assert_eq!(
            h.semicolon_token().map(|it| (it.kind(), it.text_range())),
            v.semicolon_token().map(|it| (it.kind(), it.text_range())),
            "ExternCrate::semicolon_token"
        );
        assert_eq!(
            h.crate_token().map(|it| (it.kind(), it.text_range())),
            v.crate_token().map(|it| (it.kind(), it.text_range())),
            "ExternCrate::crate_token"
        );
        assert_eq!(
            h.extern_token().map(|it| (it.kind(), it.text_range())),
            v.extern_token().map(|it| (it.kind(), it.text_range())),
            "ExternCrate::extern_token"
        );
    }
    assert_eq!(
        <ast::ExternItemList>::can_cast(handle.kind()),
        <view::ExternItemList<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::ExternItemList::cast(handle.clone()), view::ExternItemList::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert!(
            h.extern_items()
                .map(|it| range(it.syntax()))
                .eq(v.extern_items().map(|it| view_range(it.syntax()))),
            "ExternItemList::extern_items"
        );
        assert_eq!(
            h.l_curly_token().map(|it| (it.kind(), it.text_range())),
            v.l_curly_token().map(|it| (it.kind(), it.text_range())),
            "ExternItemList::l_curly_token"
        );
        assert_eq!(
            h.r_curly_token().map(|it| (it.kind(), it.text_range())),
            v.r_curly_token().map(|it| (it.kind(), it.text_range())),
            "ExternItemList::r_curly_token"
        );
    }
    assert_eq!(
        <ast::FieldExpr>::can_cast(handle.kind()),
        <view::FieldExpr<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::FieldExpr::cast(handle.clone()), view::FieldExpr::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.expr().map(|it| range(it.syntax())),
            v.expr().map(|it| view_range(it.syntax())),
            "FieldExpr::expr"
        );
        assert_eq!(
            h.name_ref().map(|it| range(it.syntax())),
            v.name_ref().map(|it| view_range(it.syntax())),
            "FieldExpr::name_ref"
        );
        assert_eq!(
            h.dot_token().map(|it| (it.kind(), it.text_range())),
            v.dot_token().map(|it| (it.kind(), it.text_range())),
            "FieldExpr::dot_token"
        );
    }
    assert_eq!(<ast::Fn>::can_cast(handle.kind()), <view::Fn<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::Fn::cast(handle.clone()), view::Fn::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.abi().map(|it| range(it.syntax())),
            v.abi().map(|it| view_range(it.syntax())),
            "Fn::abi"
        );
        assert_eq!(
            h.param_list().map(|it| range(it.syntax())),
            v.param_list().map(|it| view_range(it.syntax())),
            "Fn::param_list"
        );
        assert_eq!(
            h.ret_type().map(|it| range(it.syntax())),
            v.ret_type().map(|it| view_range(it.syntax())),
            "Fn::ret_type"
        );
        assert!(
            h.spec_clauses()
                .map(|it| range(it.syntax()))
                .eq(v.spec_clauses().map(|it| view_range(it.syntax()))),
            "Fn::spec_clauses"
        );
        assert_eq!(
            h.semicolon_token().map(|it| (it.kind(), it.text_range())),
            v.semicolon_token().map(|it| (it.kind(), it.text_range())),
            "Fn::semicolon_token"
        );
        assert_eq!(
            h.async_token().map(|it| (it.kind(), it.text_range())),
            v.async_token().map(|it| (it.kind(), it.text_range())),
            "Fn::async_token"
        );
        assert_eq!(
            h.const_token().map(|it| (it.kind(), it.text_range())),
            v.const_token().map(|it| (it.kind(), it.text_range())),
            "Fn::const_token"
        );
        assert_eq!(
            h.default_token().map(|it| (it.kind(), it.text_range())),
            v.default_token().map(|it| (it.kind(), it.text_range())),
            "Fn::default_token"
        );
        assert_eq!(
            h.fn_token().map(|it| (it.kind(), it.text_range())),
            v.fn_token().map(|it| (it.kind(), it.text_range())),
            "Fn::fn_token"
        );
        assert_eq!(
            h.gen_token().map(|it| (it.kind(), it.text_range())),
            v.gen_token().map(|it| (it.kind(), it.text_range())),
            "Fn::gen_token"
        );
        assert_eq!(
            h.ghost_token().map(|it| (it.kind(), it.text_range())),
            v.ghost_token().map(|it| (it.kind(), it.text_range())),
            "Fn::ghost_token"
        );
        assert_eq!(
            h.proof_token().map(|it| (it.kind(), it.text_range())),
            v.proof_token().map(|it| (it.kind(), it.text_range())),
            "Fn::proof_token"
        );
        assert_eq!(
            h.safe_token().map(|it| (it.kind(), it.text_range())),
            v.safe_token().map(|it| (it.kind(), it.text_range())),
            "Fn::safe_token"
        );
        assert_eq!(
            h.spec_token().map(|it| (it.kind(), it.text_range())),
            v.spec_token().map(|it| (it.kind(), it.text_range())),
            "Fn::spec_token"
        );
        assert_eq!(
            h.unsafe_token().map(|it| (it.kind(), it.text_range())),
            v.unsafe_token().map(|it| (it.kind(), it.text_range())),
            "Fn::unsafe_token"
        );
    }
    assert_eq!(
        <ast::FnPtrType>::can_cast(handle.kind()),
        <view::FnPtrType<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::FnPtrType::cast(handle.clone()), view::FnPtrType::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.abi().map(|it| range(it.syntax())),
            v.abi().map(|it| view_range(it.syntax())),
            "FnPtrType::abi"
        );
        assert_eq!(
            h.param_list().map(|it| range(it.syntax())),
            v.param_list().map(|it| view_range(it.syntax())),
            "FnPtrType::param_list"
        );
        assert_eq!(
            h.ret_type().map(|it| range(it.syntax())),
            v.ret_type().map(|it| view_range(it.syntax())),
            "FnPtrType::ret_type"
        );
        assert_eq!(
            h.async_token().map(|it| (it.kind(), it.text_range())),
            v.async_token().map(|it| (it.kind(), it.text_range())),
            "FnPtrType::async_token"
        );
        assert_eq!(
            h.const_token().map(|it| (it.kind(), it.text_range())),
            v.const_token().map(|it| (it.kind(), it.text_range())),
            "FnPtrType::const_token"
        );
        assert_eq!(
            h.fn_token().map(|it| (it.kind(), it.text_range())),
            v.fn_token().map(|it| (it.kind(), it.text_range())),
            "FnPtrType::fn_token"
        );
        assert_eq!(
            h.unsafe_token().map(|it| (it.kind(), it.text_range())),
            v.unsafe_token().map(|it| (it.kind(), it.text_range())),
            "FnPtrType::unsafe_token"
        );
    }
    assert_eq!(
        <ast::ForBinder>::can_cast(handle.kind()),
        <view::ForBinder<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::ForBinder::cast(handle.clone()), view::ForBinder::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.generic_param_list().map(|it| range(it.syntax())),
            v.generic_param_list().map(|it| view_range(it.syntax())),
            "ForBinder::generic_param_list"
        );
        assert_eq!(
            h.for_token().map(|it| (it.kind(), it.text_range())),
            v.for_token().map(|it| (it.kind(), it.text_range())),
            "ForBinder::for_token"
        );
    }
    assert_eq!(<ast::ForExpr>::can_cast(handle.kind()), <view::ForExpr<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::ForExpr::cast(handle.clone()), view::ForExpr::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.pat().map(|it| range(it.syntax())),
            v.pat().map(|it| view_range(it.syntax())),
            "ForExpr::pat"
        );
        assert_eq!(
            h.const_token().map(|it| (it.kind(), it.text_range())),
            v.const_token().map(|it| (it.kind(), it.text_range())),
            "ForExpr::const_token"
        );
        assert_eq!(
            h.for_token().map(|it| (it.kind(), it.text_range())),
            v.for_token().map(|it| (it.kind(), it.text_range())),
            "ForExpr::for_token"
        );
        assert_eq!(
            h.in_token().map(|it| (it.kind(), it.text_range())),
            v.in_token().map(|it| (it.kind(), it.text_range())),
            "ForExpr::in_token"
        );
    }
    assert_eq!(<ast::ForType>::can_cast(handle.kind()), <view::ForType<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::ForType::cast(handle.clone()), view::ForType::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.for_binder().map(|it| range(it.syntax())),
            v.for_binder().map(|it| view_range(it.syntax())),
            "ForType::for_binder"
        );
        assert_eq!(
            h.ty().map(|it| range(it.syntax())),
            v.ty().map(|it| view_range(it.syntax())),
            "ForType::ty"
        );
    }
    assert_eq!(
        <ast::FormatArgsArg>::can_cast(handle.kind()),
        <view::FormatArgsArg<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::FormatArgsArg::cast(handle.clone()), view::FormatArgsArg::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.expr().map(|it| range(it.syntax())),
            v.expr().map(|it| view_range(it.syntax())),
            "FormatArgsArg::expr"
        );
        assert_eq!(
            h.eq_token().map(|it| (it.kind(), it.text_range())),
            v.eq_token().map(|it| (it.kind(), it.text_range())),
            "FormatArgsArg::eq_token"
        );
    }
    assert_eq!(
        <ast::FormatArgsExpr>::can_cast(handle.kind()),
        <view::FormatArgsExpr<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::FormatArgsExpr::cast(handle.clone()), view::FormatArgsExpr::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.template().map(|it| range(it.syntax())),
            v.template().map(|it| view_range(it.syntax())),
            "FormatArgsExpr::template"
        );
        assert_eq!(
            h.pound_token().map(|it| (it.kind(), it.text_range())),
            v.pound_token().map(|it| (it.kind(), it.text_range())),
            "FormatArgsExpr::pound_token"
        );
        assert_eq!(
            h.l_paren_token().map(|it| (it.kind(), it.text_range())),
            v.l_paren_token().map(|it| (it.kind(), it.text_range())),
            "FormatArgsExpr::l_paren_token"
        );
        assert_eq!(
            h.r_paren_token().map(|it| (it.kind(), it.text_range())),
            v.r_paren_token().map(|it| (it.kind(), it.text_range())),
            "FormatArgsExpr::r_paren_token"
        );
        assert_eq!(
            h.comma_token().map(|it| (it.kind(), it.text_range())),
            v.comma_token().map(|it| (it.kind(), it.text_range())),
            "FormatArgsExpr::comma_token"
        );
        assert_eq!(
            h.builtin_token().map(|it| (it.kind(), it.text_range())),
            v.builtin_token().map(|it| (it.kind(), it.text_range())),
            "FormatArgsExpr::builtin_token"
        );
        assert_eq!(
            h.format_args_token().map(|it| (it.kind(), it.text_range())),
            v.format_args_token().map(|it| (it.kind(), it.text_range())),
            "FormatArgsExpr::format_args_token"
        );
    }
    assert_eq!(
        <ast::GenericArgList>::can_cast(handle.kind()),
        <view::GenericArgList<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::GenericArgList::cast(handle.clone()), view::GenericArgList::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert!(
            h.generic_args()
                .map(|it| range(it.syntax()))
                .eq(v.generic_args().map(|it| view_range(it.syntax()))),
            "GenericArgList::generic_args"
        );
        assert_eq!(
            h.coloncolon_token().map(|it| (it.kind(), it.text_range())),
            v.coloncolon_token().map(|it| (it.kind(), it.text_range())),
            "GenericArgList::coloncolon_token"
        );
        assert_eq!(
            h.l_angle_token().map(|it| (it.kind(), it.text_range())),
            v.l_angle_token().map(|it| (it.kind(), it.text_range())),
            "GenericArgList::l_angle_token"
        );
        assert_eq!(
            h.r_angle_token().map(|it| (it.kind(), it.text_range())),
            v.r_angle_token().map(|it| (it.kind(), it.text_range())),
            "GenericArgList::r_angle_token"
        );
    }
    assert_eq!(
        <ast::GenericParamList>::can_cast(handle.kind()),
        <view::GenericParamList<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::GenericParamList::cast(handle.clone()), view::GenericParamList::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert!(
            h.generic_params()
                .map(|it| range(it.syntax()))
                .eq(v.generic_params().map(|it| view_range(it.syntax()))),
            "GenericParamList::generic_params"
        );
        assert_eq!(
            h.l_angle_token().map(|it| (it.kind(), it.text_range())),
            v.l_angle_token().map(|it| (it.kind(), it.text_range())),
            "GenericParamList::l_angle_token"
        );
        assert_eq!(
            h.r_angle_token().map(|it| (it.kind(), it.text_range())),
            v.r_angle_token().map(|it| (it.kind(), it.text_range())),
            "GenericParamList::r_angle_token"
        );
    }
    assert_eq!(
        <ast::GuardPat>::can_cast(handle.kind()),
        <view::GuardPat<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::GuardPat::cast(handle.clone()), view::GuardPat::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.guard().map(|it| range(it.syntax())),
            v.guard().map(|it| view_range(it.syntax())),
            "GuardPat::guard"
        );
        assert_eq!(
            h.pat().map(|it| range(it.syntax())),
            v.pat().map(|it| view_range(it.syntax())),
            "GuardPat::pat"
        );
    }
    assert_eq!(
        <ast::IdentPat>::can_cast(handle.kind()),
        <view::IdentPat<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::IdentPat::cast(handle.clone()), view::IdentPat::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.pat().map(|it| range(it.syntax())),
            v.pat().map(|it| view_range(it.syntax())),
            "IdentPat::pat"
        );
        assert_eq!(
            h.at_token().map(|it| (it.kind(), it.text_range())),
            v.at_token().map(|it| (it.kind(), it.text_range())),
            "IdentPat::at_token"
        );
        assert_eq!(
            h.mut_token().map(|it| (it.kind(), it.text_range())),
            v.mut_token().map(|it| (it.kind(), it.text_range())),
            "IdentPat::mut_token"
        );
        assert_eq!(
            h.ref_token().map(|it| (it.kind(), it.text_range())),
            v.ref_token().map(|it| (it.kind(), it.text_range())),
            "IdentPat::ref_token"
        );
    }
    assert_eq!(<ast::IfExpr>::can_cast(handle.kind()), <view::IfExpr<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::IfExpr::cast(handle.clone()), view::IfExpr::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.else_token().map(|it| (it.kind(), it.text_range())),
            v.else_token().map(|it| (it.kind(), it.text_range())),
            "IfExpr::else_token"
        );
        assert_eq!(
            h.if_token().map(|it| (it.kind(), it.text_range())),
            v.if_token().map(|it| (it.kind(), it.text_range())),
            "IfExpr::if_token"
        );
    }
    assert_eq!(<ast::Impl>::can_cast(handle.kind()), <view::Impl<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::Impl::cast(handle.clone()), view::Impl::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.assoc_item_list().map(|it| range(it.syntax())),
            v.assoc_item_list().map(|it| view_range(it.syntax())),
            "Impl::assoc_item_list"
        );
        assert_eq!(
            h.excl_token().map(|it| (it.kind(), it.text_range())),
            v.excl_token().map(|it| (it.kind(), it.text_range())),
            "Impl::excl_token"
        );
        assert_eq!(
            h.const_token().map(|it| (it.kind(), it.text_range())),
            v.const_token().map(|it| (it.kind(), it.text_range())),
            "Impl::const_token"
        );
        assert_eq!(
            h.default_token().map(|it| (it.kind(), it.text_range())),
            v.default_token().map(|it| (it.kind(), it.text_range())),
            "Impl::default_token"
        );
        assert_eq!(
            h.for_token().map(|it| (it.kind(), it.text_range())),
            v.for_token().map(|it| (it.kind(), it.text_range())),
            "Impl::for_token"
        );
        assert_eq!(
            h.impl_token().map(|it| (it.kind(), it.text_range())),
            v.impl_token().map(|it| (it.kind(), it.text_range())),
            "Impl::impl_token"
        );
        assert_eq!(
            h.unsafe_token().map(|it| (it.kind(), it.text_range())),
            v.unsafe_token().map(|it| (it.kind(), it.text_range())),
            "Impl::unsafe_token"
        );
    }
    assert_eq!(
        <ast::ImplRestriction>::can_cast(handle.kind()),
        <view::ImplRestriction<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::ImplRestriction::cast(handle.clone()), view::ImplRestriction::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.visibility_inner().map(|it| range(it.syntax())),
            v.visibility_inner().map(|it| view_range(it.syntax())),
            "ImplRestriction::visibility_inner"
        );
        assert_eq!(
            h.impl_token().map(|it| (it.kind(), it.text_range())),
            v.impl_token().map(|it| (it.kind(), it.text_range())),
            "ImplRestriction::impl_token"
        );
    }
    assert_eq!(
        <ast::ImplTraitType>::can_cast(handle.kind()),
        <view::ImplTraitType<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::ImplTraitType::cast(handle.clone()), view::ImplTraitType::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.type_bound_list().map(|it| range(it.syntax())),
            v.type_bound_list().map(|it| view_range(it.syntax())),
            "ImplTraitType::type_bound_list"
        );
        assert_eq!(
            h.impl_token().map(|it| (it.kind(), it.text_range())),
            v.impl_token().map(|it| (it.kind(), it.text_range())),
            "ImplTraitType::impl_token"
        );
    }
    assert_eq!(
        <ast::IncludeBytesExpr>::can_cast(handle.kind()),
        <view::IncludeBytesExpr<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::IncludeBytesExpr::cast(handle.clone()), view::IncludeBytesExpr::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.pound_token().map(|it| (it.kind(), it.text_range())),
            v.pound_token().map(|it| (it.kind(), it.text_range())),
            "IncludeBytesExpr::pound_token"
        );
        assert_eq!(
            h.builtin_token().map(|it| (it.kind(), it.text_range())),
            v.builtin_token().map(|it| (it.kind(), it.text_range())),
            "IncludeBytesExpr::builtin_token"
        );
        assert_eq!(
            h.include_bytes_token().map(|it| (it.kind(), it.text_range())),
            v.include_bytes_token().map(|it| (it.kind(), it.text_range())),
            "IncludeBytesExpr::include_bytes_token"
        );
    }
    assert_eq!(
        <ast::IndexExpr>::can_cast(handle.kind()),
        <view::IndexExpr<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::IndexExpr::cast(handle.clone()), view::IndexExpr::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.dot_token().map(|it| (it.kind(), it.text_range())),
            v.dot_token().map(|it| (it.kind(), it.text_range())),
            "IndexExpr::dot_token"
        );
        assert_eq!(
            h.l_brack_token().map(|it| (it.kind(), it.text_range())),
            v.l_brack_token().map(|it| (it.kind(), it.text_range())),
            "IndexExpr::l_brack_token"
        );
        assert_eq!(
            h.r_brack_token().map(|it| (it.kind(), it.text_range())),
            v.r_brack_token().map(|it| (it.kind(), it.text_range())),
            "IndexExpr::r_brack_token"
        );
    }
    assert_eq!(
        <ast::InferType>::can_cast(handle.kind()),
        <view::InferType<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::InferType::cast(handle.clone()), view::InferType::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.underscore_token().map(|it| (it.kind(), it.text_range())),
            v.underscore_token().map(|it| (it.kind(), it.text_range())),
            "InferType::underscore_token"
        );
    }
    assert_eq!(
        <ast::ItemList>::can_cast(handle.kind()),
        <view::ItemList<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::ItemList::cast(handle.clone()), view::ItemList::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.l_curly_token().map(|it| (it.kind(), it.text_range())),
            v.l_curly_token().map(|it| (it.kind(), it.text_range())),
            "ItemList::l_curly_token"
        );
        assert_eq!(
            h.r_curly_token().map(|it| (it.kind(), it.text_range())),
            v.r_curly_token().map(|it| (it.kind(), it.text_range())),
            "ItemList::r_curly_token"
        );
    }
    assert_eq!(
        <ast::KeyValueMeta>::can_cast(handle.kind()),
        <view::KeyValueMeta<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::KeyValueMeta::cast(handle.clone()), view::KeyValueMeta::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.expr().map(|it| range(it.syntax())),
            v.expr().map(|it| view_range(it.syntax())),
            "KeyValueMeta::expr"
        );
        assert_eq!(
            h.path().map(|it| range(it.syntax())),
            v.path().map(|it| view_range(it.syntax())),
            "KeyValueMeta::path"
        );
        assert_eq!(
            h.eq_token().map(|it| (it.kind(), it.text_range())),
            v.eq_token().map(|it| (it.kind(), it.text_range())),
            "KeyValueMeta::eq_token"
        );
    }
    assert_eq!(<ast::Label>::can_cast(handle.kind()), <view::Label<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::Label::cast(handle.clone()), view::Label::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.lifetime().map(|it| range(it.syntax())),
            v.lifetime().map(|it| view_range(it.syntax())),
            "Label::lifetime"
        );
        assert_eq!(
            h.colon_token().map(|it| (it.kind(), it.text_range())),
            v.colon_token().map(|it| (it.kind(), it.text_range())),
            "Label::colon_token"
        );
    }
    assert_eq!(<ast::LetElse>::can_cast(handle.kind()), <view::LetElse<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::LetElse::cast(handle.clone()), view::LetElse::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.block_expr().map(|it| range(it.syntax())),
            v.block_expr().map(|it| view_range(it.syntax())),
            "LetElse::block_expr"
        );
        assert_eq!(
            h.else_token().map(|it| (it.kind(), it.text_range())),
            v.else_token().map(|it| (it.kind(), it.text_range())),
            "LetElse::else_token"
        );
    }
    assert_eq!(<ast::LetExpr>::can_cast(handle.kind()), <view::LetExpr<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::LetExpr::cast(handle.clone()), view::LetExpr::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.expr().map(|it| range(it.syntax())),
            v.expr().map(|it| view_range(it.syntax())),
            "LetExpr::expr"
        );
        assert_eq!(
            h.pat().map(|it| range(it.syntax())),
            v.pat().map(|it| view_range(it.syntax())),
            "LetExpr::pat"
        );
        assert_eq!(
            h.eq_token().map(|it| (it.kind(), it.text_range())),
            v.eq_token().map(|it| (it.kind(), it.text_range())),
            "LetExpr::eq_token"
        );
        assert_eq!(
            h.let_token().map(|it| (it.kind(), it.text_range())),
            v.let_token().map(|it| (it.kind(), it.text_range())),
            "LetExpr::let_token"
        );
    }
    assert_eq!(<ast::LetStmt>::can_cast(handle.kind()), <view::LetStmt<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::LetStmt::cast(handle.clone()), view::LetStmt::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.initializer().map(|it| range(it.syntax())),
            v.initializer().map(|it| view_range(it.syntax())),
            "LetStmt::initializer"
        );
        assert_eq!(
            h.let_else().map(|it| range(it.syntax())),
            v.let_else().map(|it| view_range(it.syntax())),
            "LetStmt::let_else"
        );
        assert_eq!(
            h.pat().map(|it| range(it.syntax())),
            v.pat().map(|it| view_range(it.syntax())),
            "LetStmt::pat"
        );
        assert_eq!(
            h.ty().map(|it| range(it.syntax())),
            v.ty().map(|it| view_range(it.syntax())),
            "LetStmt::ty"
        );
        assert_eq!(
            h.colon_token().map(|it| (it.kind(), it.text_range())),
            v.colon_token().map(|it| (it.kind(), it.text_range())),
            "LetStmt::colon_token"
        );
        assert_eq!(
            h.semicolon_token().map(|it| (it.kind(), it.text_range())),
            v.semicolon_token().map(|it| (it.kind(), it.text_range())),
            "LetStmt::semicolon_token"
        );
        assert_eq!(
            h.eq_token().map(|it| (it.kind(), it.text_range())),
            v.eq_token().map(|it| (it.kind(), it.text_range())),
            "LetStmt::eq_token"
        );
        assert_eq!(
            h.ghost_token().map(|it| (it.kind(), it.text_range())),
            v.ghost_token().map(|it| (it.kind(), it.text_range())),
            "LetStmt::ghost_token"
        );
        assert_eq!(
            h.let_token().map(|it| (it.kind(), it.text_range())),
            v.let_token().map(|it| (it.kind(), it.text_range())),
            "LetStmt::let_token"
        );
        assert_eq!(
            h.super_token().map(|it| (it.kind(), it.text_range())),
            v.super_token().map(|it| (it.kind(), it.text_range())),
            "LetStmt::super_token"
        );
    }
    assert_eq!(
        <ast::Lifetime>::can_cast(handle.kind()),
        <view::Lifetime<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::Lifetime::cast(handle.clone()), view::Lifetime::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.lifetime_ident_token().map(|it| (it.kind(), it.text_range())),
            v.lifetime_ident_token().map(|it| (it.kind(), it.text_range())),
            "Lifetime::lifetime_ident_token"
        );
    }
    assert_eq!(
        <ast::LifetimeArg>::can_cast(handle.kind()),
        <view::LifetimeArg<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::LifetimeArg::cast(handle.clone()), view::LifetimeArg::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.lifetime().map(|it| range(it.syntax())),
            v.lifetime().map(|it| view_range(it.syntax())),
            "LifetimeArg::lifetime"
        );
    }
    assert_eq!(
        <ast::LifetimeParam>::can_cast(handle.kind()),
        <view::LifetimeParam<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::LifetimeParam::cast(handle.clone()), view::LifetimeParam::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.lifetime().map(|it| range(it.syntax())),
            v.lifetime().map(|it| view_range(it.syntax())),
            "LifetimeParam::lifetime"
        );
    }
    assert_eq!(<ast::Literal>::can_cast(handle.kind()), <view::Literal<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::Literal::cast(handle.clone()), view::Literal::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
    }
    assert_eq!(
        <ast::LiteralPat>::can_cast(handle.kind()),
        <view::LiteralPat<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::LiteralPat::cast(handle.clone()), view::LiteralPat::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.literal().map(|it| range(it.syntax())),
            v.literal().map(|it| view_range(it.syntax())),
            "LiteralPat::literal"
        );
        assert_eq!(
            h.minus_token().map(|it| (it.kind(), it.text_range())),
            v.minus_token().map(|it| (it.kind(), it.text_range())),
            "LiteralPat::minus_token"
        );
    }
    assert_eq!(
        <ast::LoopExpr>::can_cast(handle.kind()),
        <view::LoopExpr<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::LoopExpr::cast(handle.clone()), view::LoopExpr::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert!(
            h.spec_clauses()
                .map(|it| range(it.syntax()))
                .eq(v.spec_clauses().map(|it| view_range(it.syntax()))),
            "LoopExpr::spec_clauses"
        );
        assert_eq!(
            h.loop_token().map(|it| (it.kind(), it.text_range())),
            v.loop_token().map(|it| (it.kind(), it.text_range())),
            "LoopExpr::loop_token"
        );
    }
    assert_eq!(
        <ast::MacroCall>::can_cast(handle.kind()),
        <view::MacroCall<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::MacroCall::cast(handle.clone()), view::MacroCall::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.path().map(|it| range(it.syntax())),
            v.path().map(|it| view_range(it.syntax())),
            "MacroCall::path"
        );
        assert_eq!(
            h.token_tree().map(|it| range(it.syntax())),
            v.token_tree().map(|it| view_range(it.syntax())),
            "MacroCall::token_tree"
        );
        assert_eq!(
            h.excl_token().map(|it| (it.kind(), it.text_range())),
            v.excl_token().map(|it| (it.kind(), it.text_range())),
            "MacroCall::excl_token"
        );
        assert_eq!(
            h.semicolon_token().map(|it| (it.kind(), it.text_range())),
            v.semicolon_token().map(|it| (it.kind(), it.text_range())),
            "MacroCall::semicolon_token"
        );
    }
    assert_eq!(
        <ast::MacroDef>::can_cast(handle.kind()),
        <view::MacroDef<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::MacroDef::cast(handle.clone()), view::MacroDef::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.macro_token().map(|it| (it.kind(), it.text_range())),
            v.macro_token().map(|it| (it.kind(), it.text_range())),
            "MacroDef::macro_token"
        );
    }
    assert_eq!(
        <ast::MacroExpr>::can_cast(handle.kind()),
        <view::MacroExpr<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::MacroExpr::cast(handle.clone()), view::MacroExpr::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.macro_call().map(|it| range(it.syntax())),
            v.macro_call().map(|it| view_range(it.syntax())),
            "MacroExpr::macro_call"
        );
    }
    assert_eq!(
        <ast::MacroItems>::can_cast(handle.kind()),
        <view::MacroItems<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::MacroItems::cast(handle.clone()), view::MacroItems::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
    }
    assert_eq!(
        <ast::MacroPat>::can_cast(handle.kind()),
        <view::MacroPat<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::MacroPat::cast(handle.clone()), view::MacroPat::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.macro_call().map(|it| range(it.syntax())),
            v.macro_call().map(|it| view_range(it.syntax())),
            "MacroPat::macro_call"
        );
    }
    assert_eq!(
        <ast::MacroRules>::can_cast(handle.kind()),
        <view::MacroRules<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::MacroRules::cast(handle.clone()), view::MacroRules::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.token_tree().map(|it| range(it.syntax())),
            v.token_tree().map(|it| view_range(it.syntax())),
            "MacroRules::token_tree"
        );
        assert_eq!(
            h.excl_token().map(|it| (it.kind(), it.text_range())),
            v.excl_token().map(|it| (it.kind(), it.text_range())),
            "MacroRules::excl_token"
        );
        assert_eq!(
            h.macro_rules_token().map(|it| (it.kind(), it.text_range())),
            v.macro_rules_token().map(|it| (it.kind(), it.text_range())),
            "MacroRules::macro_rules_token"
        );
    }
    assert_eq!(
        <ast::MacroStmts>::can_cast(handle.kind()),
        <view::MacroStmts<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::MacroStmts::cast(handle.clone()), view::MacroStmts::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.expr().map(|it| range(it.syntax())),
            v.expr().map(|it| view_range(it.syntax())),
            "MacroStmts::expr"
        );
        assert!(
            h.statements()
                .map(|it| range(it.syntax()))
                .eq(v.statements().map(|it| view_range(it.syntax()))),
            "MacroStmts::statements"
        );
    }
    assert_eq!(
        <ast::MacroType>::can_cast(handle.kind()),
        <view::MacroType<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::MacroType::cast(handle.clone()), view::MacroType::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.macro_call().map(|it| range(it.syntax())),
            v.macro_call().map(|it| view_range(it.syntax())),
            "MacroType::macro_call"
        );
    }
    assert_eq!(
        <ast::MatchArm>::can_cast(handle.kind()),
        <view::MatchArm<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::MatchArm::cast(handle.clone()), view::MatchArm::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.expr().map(|it| range(it.syntax())),
            v.expr().map(|it| view_range(it.syntax())),
            "MatchArm::expr"
        );
        assert_eq!(
            h.guard().map(|it| range(it.syntax())),
            v.guard().map(|it| view_range(it.syntax())),
            "MatchArm::guard"
        );
        assert_eq!(
            h.pat().map(|it| range(it.syntax())),
            v.pat().map(|it| view_range(it.syntax())),
            "MatchArm::pat"
        );
        assert_eq!(
            h.comma_token().map(|it| (it.kind(), it.text_range())),
            v.comma_token().map(|it| (it.kind(), it.text_range())),
            "MatchArm::comma_token"
        );
        assert_eq!(
            h.fat_arrow_token().map(|it| (it.kind(), it.text_range())),
            v.fat_arrow_token().map(|it| (it.kind(), it.text_range())),
            "MatchArm::fat_arrow_token"
        );
    }
    assert_eq!(
        <ast::MatchArmList>::can_cast(handle.kind()),
        <view::MatchArmList<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::MatchArmList::cast(handle.clone()), view::MatchArmList::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert!(
            h.arms().map(|it| range(it.syntax())).eq(v.arms().map(|it| view_range(it.syntax()))),
            "MatchArmList::arms"
        );
        assert_eq!(
            h.l_curly_token().map(|it| (it.kind(), it.text_range())),
            v.l_curly_token().map(|it| (it.kind(), it.text_range())),
            "MatchArmList::l_curly_token"
        );
        assert_eq!(
            h.r_curly_token().map(|it| (it.kind(), it.text_range())),
            v.r_curly_token().map(|it| (it.kind(), it.text_range())),
            "MatchArmList::r_curly_token"
        );
    }
    assert_eq!(
        <ast::MatchExpr>::can_cast(handle.kind()),
        <view::MatchExpr<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::MatchExpr::cast(handle.clone()), view::MatchExpr::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.expr().map(|it| range(it.syntax())),
            v.expr().map(|it| view_range(it.syntax())),
            "MatchExpr::expr"
        );
        assert_eq!(
            h.match_arm_list().map(|it| range(it.syntax())),
            v.match_arm_list().map(|it| view_range(it.syntax())),
            "MatchExpr::match_arm_list"
        );
        assert_eq!(
            h.match_token().map(|it| (it.kind(), it.text_range())),
            v.match_token().map(|it| (it.kind(), it.text_range())),
            "MatchExpr::match_token"
        );
    }
    assert_eq!(
        <ast::MatchGuard>::can_cast(handle.kind()),
        <view::MatchGuard<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::MatchGuard::cast(handle.clone()), view::MatchGuard::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.if_token().map(|it| (it.kind(), it.text_range())),
            v.if_token().map(|it| (it.kind(), it.text_range())),
            "MatchGuard::if_token"
        );
    }
    assert_eq!(
        <ast::MethodCallExpr>::can_cast(handle.kind()),
        <view::MethodCallExpr<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::MethodCallExpr::cast(handle.clone()), view::MethodCallExpr::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.name_ref().map(|it| range(it.syntax())),
            v.name_ref().map(|it| view_range(it.syntax())),
            "MethodCallExpr::name_ref"
        );
        assert_eq!(
            h.receiver().map(|it| range(it.syntax())),
            v.receiver().map(|it| view_range(it.syntax())),
            "MethodCallExpr::receiver"
        );
        assert_eq!(
            h.dot_token().map(|it| (it.kind(), it.text_range())),
            v.dot_token().map(|it| (it.kind(), it.text_range())),
            "MethodCallExpr::dot_token"
        );
    }
    assert_eq!(<ast::Module>::can_cast(handle.kind()), <view::Module<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::Module::cast(handle.clone()), view::Module::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.item_list().map(|it| range(it.syntax())),
            v.item_list().map(|it| view_range(it.syntax())),
            "Module::item_list"
        );
        assert_eq!(
            h.semicolon_token().map(|it| (it.kind(), it.text_range())),
            v.semicolon_token().map(|it| (it.kind(), it.text_range())),
            "Module::semicolon_token"
        );
        assert_eq!(
            h.mod_token().map(|it| (it.kind(), it.text_range())),
            v.mod_token().map(|it| (it.kind(), it.text_range())),
            "Module::mod_token"
        );
        assert_eq!(
            h.unsafe_token().map(|it| (it.kind(), it.text_range())),
            v.unsafe_token().map(|it| (it.kind(), it.text_range())),
            "Module::unsafe_token"
        );
    }
    assert_eq!(
        <ast::MutRestriction>::can_cast(handle.kind()),
        <view::MutRestriction<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::MutRestriction::cast(handle.clone()), view::MutRestriction::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.visibility_inner().map(|it| range(it.syntax())),
            v.visibility_inner().map(|it| view_range(it.syntax())),
            "MutRestriction::visibility_inner"
        );
        assert_eq!(
            h.mut_token().map(|it| (it.kind(), it.text_range())),
            v.mut_token().map(|it| (it.kind(), it.text_range())),
            "MutRestriction::mut_token"
        );
    }
    assert_eq!(<ast::Name>::can_cast(handle.kind()), <view::Name<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::Name::cast(handle.clone()), view::Name::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.ident_token().map(|it| (it.kind(), it.text_range())),
            v.ident_token().map(|it| (it.kind(), it.text_range())),
            "Name::ident_token"
        );
        assert_eq!(
            h.self_token().map(|it| (it.kind(), it.text_range())),
            v.self_token().map(|it| (it.kind(), it.text_range())),
            "Name::self_token"
        );
    }
    assert_eq!(<ast::NameRef>::can_cast(handle.kind()), <view::NameRef<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::NameRef::cast(handle.clone()), view::NameRef::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.Self_token().map(|it| (it.kind(), it.text_range())),
            v.Self_token().map(|it| (it.kind(), it.text_range())),
            "NameRef::Self_token"
        );
        assert_eq!(
            h.crate_token().map(|it| (it.kind(), it.text_range())),
            v.crate_token().map(|it| (it.kind(), it.text_range())),
            "NameRef::crate_token"
        );
        assert_eq!(
            h.ident_token().map(|it| (it.kind(), it.text_range())),
            v.ident_token().map(|it| (it.kind(), it.text_range())),
            "NameRef::ident_token"
        );
        assert_eq!(
            h.int_number_token().map(|it| (it.kind(), it.text_range())),
            v.int_number_token().map(|it| (it.kind(), it.text_range())),
            "NameRef::int_number_token"
        );
        assert_eq!(
            h.self_token().map(|it| (it.kind(), it.text_range())),
            v.self_token().map(|it| (it.kind(), it.text_range())),
            "NameRef::self_token"
        );
        assert_eq!(
            h.super_token().map(|it| (it.kind(), it.text_range())),
            v.super_token().map(|it| (it.kind(), it.text_range())),
            "NameRef::super_token"
        );
    }
    assert_eq!(
        <ast::NeverType>::can_cast(handle.kind()),
        <view::NeverType<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::NeverType::cast(handle.clone()), view::NeverType::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.excl_token().map(|it| (it.kind(), it.text_range())),
            v.excl_token().map(|it| (it.kind(), it.text_range())),
            "NeverType::excl_token"
        );
    }
    assert_eq!(<ast::NotNull>::can_cast(handle.kind()), <view::NotNull<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::NotNull::cast(handle.clone()), view::NotNull::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.excl_token().map(|it| (it.kind(), it.text_range())),
            v.excl_token().map(|it| (it.kind(), it.text_range())),
            "NotNull::excl_token"
        );
        assert_eq!(
            h.null_token().map(|it| (it.kind(), it.text_range())),
            v.null_token().map(|it| (it.kind(), it.text_range())),
            "NotNull::null_token"
        );
    }
    assert_eq!(
        <ast::OffsetOfExpr>::can_cast(handle.kind()),
        <view::OffsetOfExpr<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::OffsetOfExpr::cast(handle.clone()), view::OffsetOfExpr::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert!(
            h.fields()
                .map(|it| range(it.syntax()))
                .eq(v.fields().map(|it| view_range(it.syntax()))),
            "OffsetOfExpr::fields"
        );
        assert_eq!(
            h.ty().map(|it| range(it.syntax())),
            v.ty().map(|it| view_range(it.syntax())),
            "OffsetOfExpr::ty"
        );
        assert_eq!(
            h.pound_token().map(|it| (it.kind(), it.text_range())),
            v.pound_token().map(|it| (it.kind(), it.text_range())),
            "OffsetOfExpr::pound_token"
        );
        assert_eq!(
            h.l_paren_token().map(|it| (it.kind(), it.text_range())),
            v.l_paren_token().map(|it| (it.kind(), it.text_range())),
            "OffsetOfExpr::l_paren_token"
        );
        assert_eq!(
            h.r_paren_token().map(|it| (it.kind(), it.text_range())),
            v.r_paren_token().map(|it| (it.kind(), it.text_range())),
            "OffsetOfExpr::r_paren_token"
        );
        assert_eq!(
            h.comma_token().map(|it| (it.kind(), it.text_range())),
            v.comma_token().map(|it| (it.kind(), it.text_range())),
            "OffsetOfExpr::comma_token"
        );
        assert_eq!(
            h.builtin_token().map(|it| (it.kind(), it.text_range())),
            v.builtin_token().map(|it| (it.kind(), it.text_range())),
            "OffsetOfExpr::builtin_token"
        );
        assert_eq!(
            h.offset_of_token().map(|it| (it.kind(), it.text_range())),
            v.offset_of_token().map(|it| (it.kind(), it.text_range())),
            "OffsetOfExpr::offset_of_token"
        );
    }
    assert_eq!(<ast::OrPat>::can_cast(handle.kind()), <view::OrPat<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::OrPat::cast(handle.clone()), view::OrPat::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert!(
            h.pats().map(|it| range(it.syntax())).eq(v.pats().map(|it| view_range(it.syntax()))),
            "OrPat::pats"
        );
        assert_eq!(
            h.pipe_token().map(|it| (it.kind(), it.text_range())),
            v.pipe_token().map(|it| (it.kind(), it.text_range())),
            "OrPat::pipe_token"
        );
    }
    assert_eq!(<ast::Param>::can_cast(handle.kind()), <view::Param<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::Param::cast(handle.clone()), view::Param::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.pat().map(|it| range(it.syntax())),
            v.pat().map(|it| view_range(it.syntax())),
            "Param::pat"
        );
        assert_eq!(
            h.ty().map(|it| range(it.syntax())),
            v.ty().map(|it| view_range(it.syntax())),
            "Param::ty"
        );
        assert_eq!(
            h.dotdotdot_token().map(|it| (it.kind(), it.text_range())),
            v.dotdotdot_token().map(|it| (it.kind(), it.text_range())),
            "Param::dotdotdot_token"
        );
        assert_eq!(
            h.colon_token().map(|it| (it.kind(), it.text_range())),
            v.colon_token().map(|it| (it.kind(), it.text_range())),
            "Param::colon_token"
        );
    }
    assert_eq!(
        <ast::ParamList>::can_cast(handle.kind()),
        <view::ParamList<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::ParamList::cast(handle.clone()), view::ParamList::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert!(
            h.params()
                .map(|it| range(it.syntax()))
                .eq(v.params().map(|it| view_range(it.syntax()))),
            "ParamList::params"
        );
        assert_eq!(
            h.self_param().map(|it| range(it.syntax())),
            v.self_param().map(|it| view_range(it.syntax())),
            "ParamList::self_param"
        );
        assert_eq!(
            h.l_paren_token().map(|it| (it.kind(), it.text_range())),
            v.l_paren_token().map(|it| (it.kind(), it.text_range())),
            "ParamList::l_paren_token"
        );
        assert_eq!(
            h.r_paren_token().map(|it| (it.kind(), it.text_range())),
            v.r_paren_token().map(|it| (it.kind(), it.text_range())),
            "ParamList::r_paren_token"
        );
        assert_eq!(
            h.comma_token().map(|it| (it.kind(), it.text_range())),
            v.comma_token().map(|it| (it.kind(), it.text_range())),
            "ParamList::comma_token"
        );
        assert_eq!(
            h.pipe_token().map(|it| (it.kind(), it.text_range())),
            v.pipe_token().map(|it| (it.kind(), it.text_range())),
            "ParamList::pipe_token"
        );
    }
    assert_eq!(
        <ast::ParenExpr>::can_cast(handle.kind()),
        <view::ParenExpr<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::ParenExpr::cast(handle.clone()), view::ParenExpr::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.expr().map(|it| range(it.syntax())),
            v.expr().map(|it| view_range(it.syntax())),
            "ParenExpr::expr"
        );
        assert_eq!(
            h.l_paren_token().map(|it| (it.kind(), it.text_range())),
            v.l_paren_token().map(|it| (it.kind(), it.text_range())),
            "ParenExpr::l_paren_token"
        );
        assert_eq!(
            h.r_paren_token().map(|it| (it.kind(), it.text_range())),
            v.r_paren_token().map(|it| (it.kind(), it.text_range())),
            "ParenExpr::r_paren_token"
        );
    }
    assert_eq!(
        <ast::ParenPat>::can_cast(handle.kind()),
        <view::ParenPat<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::ParenPat::cast(handle.clone()), view::ParenPat::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.pat().map(|it| range(it.syntax())),
            v.pat().map(|it| view_range(it.syntax())),
            "ParenPat::pat"
        );
        assert_eq!(
            h.l_paren_token().map(|it| (it.kind(), it.text_range())),
            v.l_paren_token().map(|it| (it.kind(), it.text_range())),
            "ParenPat::l_paren_token"
        );
        assert_eq!(
            h.r_paren_token().map(|it| (it.kind(), it.text_range())),
            v.r_paren_token().map(|it| (it.kind(), it.text_range())),
            "ParenPat::r_paren_token"
        );
    }
    assert_eq!(
        <ast::ParenType>::can_cast(handle.kind()),
        <view::ParenType<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::ParenType::cast(handle.clone()), view::ParenType::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.ty().map(|it| range(it.syntax())),
            v.ty().map(|it| view_range(it.syntax())),
            "ParenType::ty"
        );
        assert_eq!(
            h.l_paren_token().map(|it| (it.kind(), it.text_range())),
            v.l_paren_token().map(|it| (it.kind(), it.text_range())),
            "ParenType::l_paren_token"
        );
        assert_eq!(
            h.r_paren_token().map(|it| (it.kind(), it.text_range())),
            v.r_paren_token().map(|it| (it.kind(), it.text_range())),
            "ParenType::r_paren_token"
        );
    }
    assert_eq!(
        <ast::ParenthesizedArgList>::can_cast(handle.kind()),
        <view::ParenthesizedArgList<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::ParenthesizedArgList::cast(handle.clone()), view::ParenthesizedArgList::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert!(
            h.type_args()
                .map(|it| range(it.syntax()))
                .eq(v.type_args().map(|it| view_range(it.syntax()))),
            "ParenthesizedArgList::type_args"
        );
        assert_eq!(
            h.l_paren_token().map(|it| (it.kind(), it.text_range())),
            v.l_paren_token().map(|it| (it.kind(), it.text_range())),
            "ParenthesizedArgList::l_paren_token"
        );
        assert_eq!(
            h.r_paren_token().map(|it| (it.kind(), it.text_range())),
            v.r_paren_token().map(|it| (it.kind(), it.text_range())),
            "ParenthesizedArgList::r_paren_token"
        );
        assert_eq!(
            h.coloncolon_token().map(|it| (it.kind(), it.text_range())),
            v.coloncolon_token().map(|it| (it.kind(), it.text_range())),
            "ParenthesizedArgList::coloncolon_token"
        );
    }
    assert_eq!(<ast::Path>::can_cast(handle.kind()), <view::Path<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::Path::cast(handle.clone()), view::Path::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.qualifier().map(|it| range(it.syntax())),
            v.qualifier().map(|it| view_range(it.syntax())),
            "Path::qualifier"
        );
        assert_eq!(
            h.segment().map(|it| range(it.syntax())),
            v.segment().map(|it| view_range(it.syntax())),
            "Path::segment"
        );
        assert_eq!(
            h.coloncolon_token().map(|it| (it.kind(), it.text_range())),
            v.coloncolon_token().map(|it| (it.kind(), it.text_range())),
            "Path::coloncolon_token"
        );
    }
    assert_eq!(
        <ast::PathExpr>::can_cast(handle.kind()),
        <view::PathExpr<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::PathExpr::cast(handle.clone()), view::PathExpr::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.path().map(|it| range(it.syntax())),
            v.path().map(|it| view_range(it.syntax())),
            "PathExpr::path"
        );
    }
    assert_eq!(
        <ast::PathMeta>::can_cast(handle.kind()),
        <view::PathMeta<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::PathMeta::cast(handle.clone()), view::PathMeta::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.path().map(|it| range(it.syntax())),
            v.path().map(|it| view_range(it.syntax())),
            "PathMeta::path"
        );
    }
    assert_eq!(<ast::PathPat>::can_cast(handle.kind()), <view::PathPat<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::PathPat::cast(handle.clone()), view::PathPat::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.path().map(|it| range(it.syntax())),
            v.path().map(|it| view_range(it.syntax())),
            "PathPat::path"
        );
    }
    assert_eq!(
        <ast::PathSegment>::can_cast(handle.kind()),
        <view::PathSegment<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::PathSegment::cast(handle.clone()), view::PathSegment::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.name_ref().map(|it| range(it.syntax())),
            v.name_ref().map(|it| view_range(it.syntax())),
            "PathSegment::name_ref"
        );
        assert_eq!(
            h.parenthesized_arg_list().map(|it| range(it.syntax())),
            v.parenthesized_arg_list().map(|it| view_range(it.syntax())),
            "PathSegment::parenthesized_arg_list"
        );
        assert_eq!(
            h.ret_type().map(|it| range(it.syntax())),
            v.ret_type().map(|it| view_range(it.syntax())),
            "PathSegment::ret_type"
        );
        assert_eq!(
            h.return_type_syntax().map(|it| range(it.syntax())),
            v.return_type_syntax().map(|it| view_range(it.syntax())),
            "PathSegment::return_type_syntax"
        );
        assert_eq!(
            h.type_anchor().map(|it| range(it.syntax())),
            v.type_anchor().map(|it| view_range(it.syntax())),
            "PathSegment::type_anchor"
        );
        assert_eq!(
            h.coloncolon_token().map(|it| (it.kind(), it.text_range())),
            v.coloncolon_token().map(|it| (it.kind(), it.text_range())),
            "PathSegment::coloncolon_token"
        );
    }
    assert_eq!(
        <ast::PathType>::can_cast(handle.kind()),
        <view::PathType<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::PathType::cast(handle.clone()), view::PathType::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.path().map(|it| range(it.syntax())),
            v.path().map(|it| view_range(it.syntax())),
            "PathType::path"
        );
    }
    assert_eq!(
        <ast::PatternType>::can_cast(handle.kind()),
        <view::PatternType<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::PatternType::cast(handle.clone()), view::PatternType::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.pat().map(|it| range(it.syntax())),
            v.pat().map(|it| view_range(it.syntax())),
            "PatternType::pat"
        );
        assert_eq!(
            h.ty().map(|it| range(it.syntax())),
            v.ty().map(|it| view_range(it.syntax())),
            "PatternType::ty"
        );
        assert_eq!(
            h.pound_token().map(|it| (it.kind(), it.text_range())),
            v.pound_token().map(|it| (it.kind(), it.text_range())),
            "PatternType::pound_token"
        );
        assert_eq!(
            h.l_paren_token().map(|it| (it.kind(), it.text_range())),
            v.l_paren_token().map(|it| (it.kind(), it.text_range())),
            "PatternType::l_paren_token"
        );
        assert_eq!(
            h.r_paren_token().map(|it| (it.kind(), it.text_range())),
            v.r_paren_token().map(|it| (it.kind(), it.text_range())),
            "PatternType::r_paren_token"
        );
        assert_eq!(
            h.builtin_token().map(|it| (it.kind(), it.text_range())),
            v.builtin_token().map(|it| (it.kind(), it.text_range())),
            "PatternType::builtin_token"
        );
        assert_eq!(
            h.is_token().map(|it| (it.kind(), it.text_range())),
            v.is_token().map(|it| (it.kind(), it.text_range())),
            "PatternType::is_token"
        );
        assert_eq!(
            h.pattern_type_token().map(|it| (it.kind(), it.text_range())),
            v.pattern_type_token().map(|it| (it.kind(), it.text_range())),
            "PatternType::pattern_type_token"
        );
    }
    assert_eq!(
        <ast::PrefixExpr>::can_cast(handle.kind()),
        <view::PrefixExpr<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::PrefixExpr::cast(handle.clone()), view::PrefixExpr::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.expr().map(|it| range(it.syntax())),
            v.expr().map(|it| view_range(it.syntax())),
            "PrefixExpr::expr"
        );
    }
    assert_eq!(<ast::PtrType>::can_cast(handle.kind()), <view::PtrType<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::PtrType::cast(handle.clone()), view::PtrType::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.ty().map(|it| range(it.syntax())),
            v.ty().map(|it| view_range(it.syntax())),
            "PtrType::ty"
        );
        assert_eq!(
            h.star_token().map(|it| (it.kind(), it.text_range())),
            v.star_token().map(|it| (it.kind(), it.text_range())),
            "PtrType::star_token"
        );
        assert_eq!(
            h.const_token().map(|it| (it.kind(), it.text_range())),
            v.const_token().map(|it| (it.kind(), it.text_range())),
            "PtrType::const_token"
        );
        assert_eq!(
            h.mut_token().map(|it| (it.kind(), it.text_range())),
            v.mut_token().map(|it| (it.kind(), it.text_range())),
            "PtrType::mut_token"
        );
    }
    assert_eq!(
        <ast::RangeExpr>::can_cast(handle.kind()),
        <view::RangeExpr<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::RangeExpr::cast(handle.clone()), view::RangeExpr::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
    }
    assert_eq!(
        <ast::RangePat>::can_cast(handle.kind()),
        <view::RangePat<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::RangePat::cast(handle.clone()), view::RangePat::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
    }
    assert_eq!(
        <ast::RecordExpr>::can_cast(handle.kind()),
        <view::RecordExpr<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::RecordExpr::cast(handle.clone()), view::RecordExpr::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.path().map(|it| range(it.syntax())),
            v.path().map(|it| view_range(it.syntax())),
            "RecordExpr::path"
        );
        assert_eq!(
            h.record_expr_field_list().map(|it| range(it.syntax())),
            v.record_expr_field_list().map(|it| view_range(it.syntax())),
            "RecordExpr::record_expr_field_list"
        );
    }
    assert_eq!(
        <ast::RecordExprField>::can_cast(handle.kind()),
        <view::RecordExprField<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::RecordExprField::cast(handle.clone()), view::RecordExprField::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.expr().map(|it| range(it.syntax())),
            v.expr().map(|it| view_range(it.syntax())),
            "RecordExprField::expr"
        );
        assert_eq!(
            h.name_ref().map(|it| range(it.syntax())),
            v.name_ref().map(|it| view_range(it.syntax())),
            "RecordExprField::name_ref"
        );
        assert_eq!(
            h.colon_token().map(|it| (it.kind(), it.text_range())),
            v.colon_token().map(|it| (it.kind(), it.text_range())),
            "RecordExprField::colon_token"
        );
    }
    assert_eq!(
        <ast::RecordExprFieldList>::can_cast(handle.kind()),
        <view::RecordExprFieldList<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::RecordExprFieldList::cast(handle.clone()), view::RecordExprFieldList::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert!(
            h.fields()
                .map(|it| range(it.syntax()))
                .eq(v.fields().map(|it| view_range(it.syntax()))),
            "RecordExprFieldList::fields"
        );
        assert_eq!(
            h.spread().map(|it| range(it.syntax())),
            v.spread().map(|it| view_range(it.syntax())),
            "RecordExprFieldList::spread"
        );
        assert_eq!(
            h.l_curly_token().map(|it| (it.kind(), it.text_range())),
            v.l_curly_token().map(|it| (it.kind(), it.text_range())),
            "RecordExprFieldList::l_curly_token"
        );
        assert_eq!(
            h.r_curly_token().map(|it| (it.kind(), it.text_range())),
            v.r_curly_token().map(|it| (it.kind(), it.text_range())),
            "RecordExprFieldList::r_curly_token"
        );
        assert_eq!(
            h.dotdot_token().map(|it| (it.kind(), it.text_range())),
            v.dotdot_token().map(|it| (it.kind(), it.text_range())),
            "RecordExprFieldList::dotdot_token"
        );
    }
    assert_eq!(
        <ast::RecordField>::can_cast(handle.kind()),
        <view::RecordField<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::RecordField::cast(handle.clone()), view::RecordField::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.default_val().map(|it| range(it.syntax())),
            v.default_val().map(|it| view_range(it.syntax())),
            "RecordField::default_val"
        );
        assert_eq!(
            h.mut_restriction().map(|it| range(it.syntax())),
            v.mut_restriction().map(|it| view_range(it.syntax())),
            "RecordField::mut_restriction"
        );
        assert_eq!(
            h.ty().map(|it| range(it.syntax())),
            v.ty().map(|it| view_range(it.syntax())),
            "RecordField::ty"
        );
        assert_eq!(
            h.colon_token().map(|it| (it.kind(), it.text_range())),
            v.colon_token().map(|it| (it.kind(), it.text_range())),
            "RecordField::colon_token"
        );
        assert_eq!(
            h.eq_token().map(|it| (it.kind(), it.text_range())),
            v.eq_token().map(|it| (it.kind(), it.text_range())),
            "RecordField::eq_token"
        );
        assert_eq!(
            h.unsafe_token().map(|it| (it.kind(), it.text_range())),
            v.unsafe_token().map(|it| (it.kind(), it.text_range())),
            "RecordField::unsafe_token"
        );
    }
    assert_eq!(
        <ast::RecordFieldList>::can_cast(handle.kind()),
        <view::RecordFieldList<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::RecordFieldList::cast(handle.clone()), view::RecordFieldList::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert!(
            h.fields()
                .map(|it| range(it.syntax()))
                .eq(v.fields().map(|it| view_range(it.syntax()))),
            "RecordFieldList::fields"
        );
        assert_eq!(
            h.l_curly_token().map(|it| (it.kind(), it.text_range())),
            v.l_curly_token().map(|it| (it.kind(), it.text_range())),
            "RecordFieldList::l_curly_token"
        );
        assert_eq!(
            h.r_curly_token().map(|it| (it.kind(), it.text_range())),
            v.r_curly_token().map(|it| (it.kind(), it.text_range())),
            "RecordFieldList::r_curly_token"
        );
    }
    assert_eq!(
        <ast::RecordPat>::can_cast(handle.kind()),
        <view::RecordPat<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::RecordPat::cast(handle.clone()), view::RecordPat::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.path().map(|it| range(it.syntax())),
            v.path().map(|it| view_range(it.syntax())),
            "RecordPat::path"
        );
        assert_eq!(
            h.record_pat_field_list().map(|it| range(it.syntax())),
            v.record_pat_field_list().map(|it| view_range(it.syntax())),
            "RecordPat::record_pat_field_list"
        );
    }
    assert_eq!(
        <ast::RecordPatField>::can_cast(handle.kind()),
        <view::RecordPatField<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::RecordPatField::cast(handle.clone()), view::RecordPatField::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.name_ref().map(|it| range(it.syntax())),
            v.name_ref().map(|it| view_range(it.syntax())),
            "RecordPatField::name_ref"
        );
        assert_eq!(
            h.pat().map(|it| range(it.syntax())),
            v.pat().map(|it| view_range(it.syntax())),
            "RecordPatField::pat"
        );
        assert_eq!(
            h.colon_token().map(|it| (it.kind(), it.text_range())),
            v.colon_token().map(|it| (it.kind(), it.text_range())),
            "RecordPatField::colon_token"
        );
    }
    assert_eq!(
        <ast::RecordPatFieldList>::can_cast(handle.kind()),
        <view::RecordPatFieldList<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::RecordPatFieldList::cast(handle.clone()), view::RecordPatFieldList::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert!(
            h.fields()
                .map(|it| range(it.syntax()))
                .eq(v.fields().map(|it| view_range(it.syntax()))),
            "RecordPatFieldList::fields"
        );
        assert_eq!(
            h.rest_pat().map(|it| range(it.syntax())),
            v.rest_pat().map(|it| view_range(it.syntax())),
            "RecordPatFieldList::rest_pat"
        );
        assert_eq!(
            h.l_curly_token().map(|it| (it.kind(), it.text_range())),
            v.l_curly_token().map(|it| (it.kind(), it.text_range())),
            "RecordPatFieldList::l_curly_token"
        );
        assert_eq!(
            h.r_curly_token().map(|it| (it.kind(), it.text_range())),
            v.r_curly_token().map(|it| (it.kind(), it.text_range())),
            "RecordPatFieldList::r_curly_token"
        );
    }
    assert_eq!(
        <ast::RecordType>::can_cast(handle.kind()),
        <view::RecordType<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::RecordType::cast(handle.clone()), view::RecordType::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.record_field_list().map(|it| range(it.syntax())),
            v.record_field_list().map(|it| view_range(it.syntax())),
            "RecordType::record_field_list"
        );
    }
    assert_eq!(<ast::RefExpr>::can_cast(handle.kind()), <view::RefExpr<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::RefExpr::cast(handle.clone()), view::RefExpr::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.expr().map(|it| range(it.syntax())),
            v.expr().map(|it| view_range(it.syntax())),
            "RefExpr::expr"
        );
        assert_eq!(
            h.amp_token().map(|it| (it.kind(), it.text_range())),
            v.amp_token().map(|it| (it.kind(), it.text_range())),
            "RefExpr::amp_token"
        );
        assert_eq!(
            h.const_token().map(|it| (it.kind(), it.text_range())),
            v.const_token().map(|it| (it.kind(), it.text_range())),
            "RefExpr::const_token"
        );
        assert_eq!(
            h.mut_token().map(|it| (it.kind(), it.text_range())),
            v.mut_token().map(|it| (it.kind(), it.text_range())),
            "RefExpr::mut_token"
        );
        assert_eq!(
            h.raw_token().map(|it| (it.kind(), it.text_range())),
            v.raw_token().map(|it| (it.kind(), it.text_range())),
            "RefExpr::raw_token"
        );
    }
    assert_eq!(<ast::RefPat>::can_cast(handle.kind()), <view::RefPat<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::RefPat::cast(handle.clone()), view::RefPat::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.pat().map(|it| range(it.syntax())),
            v.pat().map(|it| view_range(it.syntax())),
            "RefPat::pat"
        );
        assert_eq!(
            h.amp_token().map(|it| (it.kind(), it.text_range())),
            v.amp_token().map(|it| (it.kind(), it.text_range())),
            "RefPat::amp_token"
        );
        assert_eq!(
            h.const_token().map(|it| (it.kind(), it.text_range())),
            v.const_token().map(|it| (it.kind(), it.text_range())),
            "RefPat::const_token"
        );
        assert_eq!(
            h.mut_token().map(|it| (it.kind(), it.text_range())),
            v.mut_token().map(|it| (it.kind(), it.text_range())),
            "RefPat::mut_token"
        );
        assert_eq!(
            h.pin_token().map(|it| (it.kind(), it.text_range())),
            v.pin_token().map(|it| (it.kind(), it.text_range())),
            "RefPat::pin_token"
        );
    }
    assert_eq!(<ast::RefType>::can_cast(handle.kind()), <view::RefType<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::RefType::cast(handle.clone()), view::RefType::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.lifetime().map(|it| range(it.syntax())),
            v.lifetime().map(|it| view_range(it.syntax())),
            "RefType::lifetime"
        );
        assert_eq!(
            h.ty().map(|it| range(it.syntax())),
            v.ty().map(|it| view_range(it.syntax())),
            "RefType::ty"
        );
        assert_eq!(
            h.amp_token().map(|it| (it.kind(), it.text_range())),
            v.amp_token().map(|it| (it.kind(), it.text_range())),
            "RefType::amp_token"
        );
        assert_eq!(
            h.mut_token().map(|it| (it.kind(), it.text_range())),
            v.mut_token().map(|it| (it.kind(), it.text_range())),
            "RefType::mut_token"
        );
    }
    assert_eq!(<ast::Rename>::can_cast(handle.kind()), <view::Rename<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::Rename::cast(handle.clone()), view::Rename::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.underscore_token().map(|it| (it.kind(), it.text_range())),
            v.underscore_token().map(|it| (it.kind(), it.text_range())),
            "Rename::underscore_token"
        );
        assert_eq!(
            h.as_token().map(|it| (it.kind(), it.text_range())),
            v.as_token().map(|it| (it.kind(), it.text_range())),
            "Rename::as_token"
        );
    }
    assert_eq!(<ast::RestPat>::can_cast(handle.kind()), <view::RestPat<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::RestPat::cast(handle.clone()), view::RestPat::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.dotdot_token().map(|it| (it.kind(), it.text_range())),
            v.dotdot_token().map(|it| (it.kind(), it.text_range())),
            "RestPat::dotdot_token"
        );
    }
    assert_eq!(<ast::RetType>::can_cast(handle.kind()), <view::RetType<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::RetType::cast(handle.clone()), view::RetType::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.pat().map(|it| range(it.syntax())),
            v.pat().map(|it| view_range(it.syntax())),
            "RetType::pat"
        );
        assert_eq!(
            h.ty().map(|it| range(it.syntax())),
            v.ty().map(|it| view_range(it.syntax())),
            "RetType::ty"
        );
        assert_eq!(
            h.thin_arrow_token().map(|it| (it.kind(), it.text_range())),
            v.thin_arrow_token().map(|it| (it.kind(), it.text_range())),
            "RetType::thin_arrow_token"
        );
    }
    assert_eq!(
        <ast::ReturnExpr>::can_cast(handle.kind()),
        <view::ReturnExpr<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::ReturnExpr::cast(handle.clone()), view::ReturnExpr::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.expr().map(|it| range(it.syntax())),
            v.expr().map(|it| view_range(it.syntax())),
            "ReturnExpr::expr"
        );
        assert_eq!(
            h.return_token().map(|it| (it.kind(), it.text_range())),
            v.return_token().map(|it| (it.kind(), it.text_range())),
            "ReturnExpr::return_token"
        );
    }
    assert_eq!(
        <ast::ReturnTypeSyntax>::can_cast(handle.kind()),
        <view::ReturnTypeSyntax<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::ReturnTypeSyntax::cast(handle.clone()), view::ReturnTypeSyntax::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.l_paren_token().map(|it| (it.kind(), it.text_range())),
            v.l_paren_token().map(|it| (it.kind(), it.text_range())),
            "ReturnTypeSyntax::l_paren_token"
        );
        assert_eq!(
            h.r_paren_token().map(|it| (it.kind(), it.text_range())),
            v.r_paren_token().map(|it| (it.kind(), it.text_range())),
            "ReturnTypeSyntax::r_paren_token"
        );
        assert_eq!(
            h.dotdot_token().map(|it| (it.kind(), it.text_range())),
            v.dotdot_token().map(|it| (it.kind(), it.text_range())),
            "ReturnTypeSyntax::dotdot_token"
        );
    }
    assert_eq!(
        <ast::SelfParam>::can_cast(handle.kind()),
        <view::SelfParam<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::SelfParam::cast(handle.clone()), view::SelfParam::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.lifetime().map(|it| range(it.syntax())),
            v.lifetime().map(|it| view_range(it.syntax())),
            "SelfParam::lifetime"
        );
        assert_eq!(
            h.ty().map(|it| range(it.syntax())),
            v.ty().map(|it| view_range(it.syntax())),
            "SelfParam::ty"
        );
        assert_eq!(
            h.amp_token().map(|it| (it.kind(), it.text_range())),
            v.amp_token().map(|it| (it.kind(), it.text_range())),
            "SelfParam::amp_token"
        );
        assert_eq!(
            h.colon_token().map(|it| (it.kind(), it.text_range())),
            v.colon_token().map(|it| (it.kind(), it.text_range())),
            "SelfParam::colon_token"
        );
        assert_eq!(
            h.mut_token().map(|it| (it.kind(), it.text_range())),
            v.mut_token().map(|it| (it.kind(), it.text_range())),
            "SelfParam::mut_token"
        );
    }
    assert_eq!(
        <ast::SlicePat>::can_cast(handle.kind()),
        <view::SlicePat<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::SlicePat::cast(handle.clone()), view::SlicePat::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert!(
            h.pats().map(|it| range(it.syntax())).eq(v.pats().map(|it| view_range(it.syntax()))),
            "SlicePat::pats"
        );
        assert_eq!(
            h.l_brack_token().map(|it| (it.kind(), it.text_range())),
            v.l_brack_token().map(|it| (it.kind(), it.text_range())),
            "SlicePat::l_brack_token"
        );
        assert_eq!(
            h.r_brack_token().map(|it| (it.kind(), it.text_range())),
            v.r_brack_token().map(|it| (it.kind(), it.text_range())),
            "SlicePat::r_brack_token"
        );
    }
    assert_eq!(
        <ast::SliceType>::can_cast(handle.kind()),
        <view::SliceType<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::SliceType::cast(handle.clone()), view::SliceType::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.ty().map(|it| range(it.syntax())),
            v.ty().map(|it| view_range(it.syntax())),
            "SliceType::ty"
        );
        assert_eq!(
            h.l_brack_token().map(|it| (it.kind(), it.text_range())),
            v.l_brack_token().map(|it| (it.kind(), it.text_range())),
            "SliceType::l_brack_token"
        );
        assert_eq!(
            h.r_brack_token().map(|it| (it.kind(), it.text_range())),
            v.r_brack_token().map(|it| (it.kind(), it.text_range())),
            "SliceType::r_brack_token"
        );
    }
    assert_eq!(
        <ast::SpecClause>::can_cast(handle.kind()),
        <view::SpecClause<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::SpecClause::cast(handle.clone()), view::SpecClause::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert!(
            h.exprs().map(|it| range(it.syntax())).eq(v.exprs().map(|it| view_range(it.syntax()))),
            "SpecClause::exprs"
        );
        assert_eq!(
            h.decreases_token().map(|it| (it.kind(), it.text_range())),
            v.decreases_token().map(|it| (it.kind(), it.text_range())),
            "SpecClause::decreases_token"
        );
        assert_eq!(
            h.ensures_token().map(|it| (it.kind(), it.text_range())),
            v.ensures_token().map(|it| (it.kind(), it.text_range())),
            "SpecClause::ensures_token"
        );
        assert_eq!(
            h.invariant_token().map(|it| (it.kind(), it.text_range())),
            v.invariant_token().map(|it| (it.kind(), it.text_range())),
            "SpecClause::invariant_token"
        );
        assert_eq!(
            h.recommends_token().map(|it| (it.kind(), it.text_range())),
            v.recommends_token().map(|it| (it.kind(), it.text_range())),
            "SpecClause::recommends_token"
        );
        assert_eq!(
            h.requires_token().map(|it| (it.kind(), it.text_range())),
            v.requires_token().map(|it| (it.kind(), it.text_range())),
            "SpecClause::requires_token"
        );
    }
    assert_eq!(
        <ast::SourceFile>::can_cast(handle.kind()),
        <view::SourceFile<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::SourceFile::cast(handle.clone()), view::SourceFile::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.frontmatter_token().map(|it| (it.kind(), it.text_range())),
            v.frontmatter_token().map(|it| (it.kind(), it.text_range())),
            "SourceFile::frontmatter_token"
        );
        assert_eq!(
            h.shebang_token().map(|it| (it.kind(), it.text_range())),
            v.shebang_token().map(|it| (it.kind(), it.text_range())),
            "SourceFile::shebang_token"
        );
    }
    assert_eq!(<ast::Static>::can_cast(handle.kind()), <view::Static<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::Static::cast(handle.clone()), view::Static::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.ty().map(|it| range(it.syntax())),
            v.ty().map(|it| view_range(it.syntax())),
            "Static::ty"
        );
        assert_eq!(
            h.colon_token().map(|it| (it.kind(), it.text_range())),
            v.colon_token().map(|it| (it.kind(), it.text_range())),
            "Static::colon_token"
        );
        assert_eq!(
            h.semicolon_token().map(|it| (it.kind(), it.text_range())),
            v.semicolon_token().map(|it| (it.kind(), it.text_range())),
            "Static::semicolon_token"
        );
        assert_eq!(
            h.eq_token().map(|it| (it.kind(), it.text_range())),
            v.eq_token().map(|it| (it.kind(), it.text_range())),
            "Static::eq_token"
        );
        assert_eq!(
            h.mut_token().map(|it| (it.kind(), it.text_range())),
            v.mut_token().map(|it| (it.kind(), it.text_range())),
            "Static::mut_token"
        );
        assert_eq!(
            h.safe_token().map(|it| (it.kind(), it.text_range())),
            v.safe_token().map(|it| (it.kind(), it.text_range())),
            "Static::safe_token"
        );
        assert_eq!(
            h.static_token().map(|it| (it.kind(), it.text_range())),
            v.static_token().map(|it| (it.kind(), it.text_range())),
            "Static::static_token"
        );
        assert_eq!(
            h.unsafe_token().map(|it| (it.kind(), it.text_range())),
            v.unsafe_token().map(|it| (it.kind(), it.text_range())),
            "Static::unsafe_token"
        );
    }
    assert_eq!(
        <ast::StmtList>::can_cast(handle.kind()),
        <view::StmtList<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::StmtList::cast(handle.clone()), view::StmtList::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert!(
            h.statements()
                .map(|it| range(it.syntax()))
                .eq(v.statements().map(|it| view_range(it.syntax()))),
            "StmtList::statements"
        );
        assert_eq!(
            h.tail_expr().map(|it| range(it.syntax())),
            v.tail_expr().map(|it| view_range(it.syntax())),
            "StmtList::tail_expr"
        );
        assert_eq!(
            h.l_curly_token().map(|it| (it.kind(), it.text_range())),
            v.l_curly_token().map(|it| (it.kind(), it.text_range())),
            "StmtList::l_curly_token"
        );
        assert_eq!(
            h.r_curly_token().map(|it| (it.kind(), it.text_range())),
            v.r_curly_token().map(|it| (it.kind(), it.text_range())),
            "StmtList::r_curly_token"
        );
    }
    assert_eq!(<ast::Struct>::can_cast(handle.kind()), <view::Struct<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::Struct::cast(handle.clone()), view::Struct::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.field_list().map(|it| range(it.syntax())),
            v.field_list().map(|it| view_range(it.syntax())),
            "Struct::field_list"
        );
        assert_eq!(
            h.semicolon_token().map(|it| (it.kind(), it.text_range())),
            v.semicolon_token().map(|it| (it.kind(), it.text_range())),
            "Struct::semicolon_token"
        );
        assert_eq!(
            h.struct_token().map(|it| (it.kind(), it.text_range())),
            v.struct_token().map(|it| (it.kind(), it.text_range())),
            "Struct::struct_token"
        );
    }
    assert_eq!(
        <ast::TokenTree>::can_cast(handle.kind()),
        <view::TokenTree<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::TokenTree::cast(handle.clone()), view::TokenTree::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.l_paren_token().map(|it| (it.kind(), it.text_range())),
            v.l_paren_token().map(|it| (it.kind(), it.text_range())),
            "TokenTree::l_paren_token"
        );
        assert_eq!(
            h.r_paren_token().map(|it| (it.kind(), it.text_range())),
            v.r_paren_token().map(|it| (it.kind(), it.text_range())),
            "TokenTree::r_paren_token"
        );
        assert_eq!(
            h.l_brack_token().map(|it| (it.kind(), it.text_range())),
            v.l_brack_token().map(|it| (it.kind(), it.text_range())),
            "TokenTree::l_brack_token"
        );
        assert_eq!(
            h.r_brack_token().map(|it| (it.kind(), it.text_range())),
            v.r_brack_token().map(|it| (it.kind(), it.text_range())),
            "TokenTree::r_brack_token"
        );
        assert_eq!(
            h.l_curly_token().map(|it| (it.kind(), it.text_range())),
            v.l_curly_token().map(|it| (it.kind(), it.text_range())),
            "TokenTree::l_curly_token"
        );
        assert_eq!(
            h.r_curly_token().map(|it| (it.kind(), it.text_range())),
            v.r_curly_token().map(|it| (it.kind(), it.text_range())),
            "TokenTree::r_curly_token"
        );
    }
    assert_eq!(
        <ast::TokenTreeMeta>::can_cast(handle.kind()),
        <view::TokenTreeMeta<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::TokenTreeMeta::cast(handle.clone()), view::TokenTreeMeta::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.path().map(|it| range(it.syntax())),
            v.path().map(|it| view_range(it.syntax())),
            "TokenTreeMeta::path"
        );
        assert_eq!(
            h.token_tree().map(|it| range(it.syntax())),
            v.token_tree().map(|it| view_range(it.syntax())),
            "TokenTreeMeta::token_tree"
        );
    }
    assert_eq!(<ast::Trait>::can_cast(handle.kind()), <view::Trait<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::Trait::cast(handle.clone()), view::Trait::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.assoc_item_list().map(|it| range(it.syntax())),
            v.assoc_item_list().map(|it| view_range(it.syntax())),
            "Trait::assoc_item_list"
        );
        assert_eq!(
            h.impl_restriction().map(|it| range(it.syntax())),
            v.impl_restriction().map(|it| view_range(it.syntax())),
            "Trait::impl_restriction"
        );
        assert_eq!(
            h.semicolon_token().map(|it| (it.kind(), it.text_range())),
            v.semicolon_token().map(|it| (it.kind(), it.text_range())),
            "Trait::semicolon_token"
        );
        assert_eq!(
            h.eq_token().map(|it| (it.kind(), it.text_range())),
            v.eq_token().map(|it| (it.kind(), it.text_range())),
            "Trait::eq_token"
        );
        assert_eq!(
            h.auto_token().map(|it| (it.kind(), it.text_range())),
            v.auto_token().map(|it| (it.kind(), it.text_range())),
            "Trait::auto_token"
        );
        assert_eq!(
            h.trait_token().map(|it| (it.kind(), it.text_range())),
            v.trait_token().map(|it| (it.kind(), it.text_range())),
            "Trait::trait_token"
        );
        assert_eq!(
            h.unsafe_token().map(|it| (it.kind(), it.text_range())),
            v.unsafe_token().map(|it| (it.kind(), it.text_range())),
            "Trait::unsafe_token"
        );
    }
    assert_eq!(
        <ast::TryBlockModifier>::can_cast(handle.kind()),
        <view::TryBlockModifier<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::TryBlockModifier::cast(handle.clone()), view::TryBlockModifier::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.ty().map(|it| range(it.syntax())),
            v.ty().map(|it| view_range(it.syntax())),
            "TryBlockModifier::ty"
        );
        assert_eq!(
            h.bikeshed_token().map(|it| (it.kind(), it.text_range())),
            v.bikeshed_token().map(|it| (it.kind(), it.text_range())),
            "TryBlockModifier::bikeshed_token"
        );
        assert_eq!(
            h.try_token().map(|it| (it.kind(), it.text_range())),
            v.try_token().map(|it| (it.kind(), it.text_range())),
            "TryBlockModifier::try_token"
        );
    }
    assert_eq!(<ast::TryExpr>::can_cast(handle.kind()), <view::TryExpr<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::TryExpr::cast(handle.clone()), view::TryExpr::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.expr().map(|it| range(it.syntax())),
            v.expr().map(|it| view_range(it.syntax())),
            "TryExpr::expr"
        );
        assert_eq!(
            h.question_mark_token().map(|it| (it.kind(), it.text_range())),
            v.question_mark_token().map(|it| (it.kind(), it.text_range())),
            "TryExpr::question_mark_token"
        );
    }
    assert_eq!(
        <ast::TupleExpr>::can_cast(handle.kind()),
        <view::TupleExpr<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::TupleExpr::cast(handle.clone()), view::TupleExpr::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert!(
            h.fields()
                .map(|it| range(it.syntax()))
                .eq(v.fields().map(|it| view_range(it.syntax()))),
            "TupleExpr::fields"
        );
        assert_eq!(
            h.l_paren_token().map(|it| (it.kind(), it.text_range())),
            v.l_paren_token().map(|it| (it.kind(), it.text_range())),
            "TupleExpr::l_paren_token"
        );
        assert_eq!(
            h.r_paren_token().map(|it| (it.kind(), it.text_range())),
            v.r_paren_token().map(|it| (it.kind(), it.text_range())),
            "TupleExpr::r_paren_token"
        );
    }
    assert_eq!(
        <ast::TupleField>::can_cast(handle.kind()),
        <view::TupleField<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::TupleField::cast(handle.clone()), view::TupleField::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.mut_restriction().map(|it| range(it.syntax())),
            v.mut_restriction().map(|it| view_range(it.syntax())),
            "TupleField::mut_restriction"
        );
        assert_eq!(
            h.ty().map(|it| range(it.syntax())),
            v.ty().map(|it| view_range(it.syntax())),
            "TupleField::ty"
        );
    }
    assert_eq!(
        <ast::TupleFieldList>::can_cast(handle.kind()),
        <view::TupleFieldList<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::TupleFieldList::cast(handle.clone()), view::TupleFieldList::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert!(
            h.fields()
                .map(|it| range(it.syntax()))
                .eq(v.fields().map(|it| view_range(it.syntax()))),
            "TupleFieldList::fields"
        );
        assert_eq!(
            h.l_paren_token().map(|it| (it.kind(), it.text_range())),
            v.l_paren_token().map(|it| (it.kind(), it.text_range())),
            "TupleFieldList::l_paren_token"
        );
        assert_eq!(
            h.r_paren_token().map(|it| (it.kind(), it.text_range())),
            v.r_paren_token().map(|it| (it.kind(), it.text_range())),
            "TupleFieldList::r_paren_token"
        );
    }
    assert_eq!(
        <ast::TuplePat>::can_cast(handle.kind()),
        <view::TuplePat<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::TuplePat::cast(handle.clone()), view::TuplePat::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert!(
            h.fields()
                .map(|it| range(it.syntax()))
                .eq(v.fields().map(|it| view_range(it.syntax()))),
            "TuplePat::fields"
        );
        assert_eq!(
            h.l_paren_token().map(|it| (it.kind(), it.text_range())),
            v.l_paren_token().map(|it| (it.kind(), it.text_range())),
            "TuplePat::l_paren_token"
        );
        assert_eq!(
            h.r_paren_token().map(|it| (it.kind(), it.text_range())),
            v.r_paren_token().map(|it| (it.kind(), it.text_range())),
            "TuplePat::r_paren_token"
        );
    }
    assert_eq!(
        <ast::TupleStructPat>::can_cast(handle.kind()),
        <view::TupleStructPat<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::TupleStructPat::cast(handle.clone()), view::TupleStructPat::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert!(
            h.fields()
                .map(|it| range(it.syntax()))
                .eq(v.fields().map(|it| view_range(it.syntax()))),
            "TupleStructPat::fields"
        );
        assert_eq!(
            h.path().map(|it| range(it.syntax())),
            v.path().map(|it| view_range(it.syntax())),
            "TupleStructPat::path"
        );
        assert_eq!(
            h.l_paren_token().map(|it| (it.kind(), it.text_range())),
            v.l_paren_token().map(|it| (it.kind(), it.text_range())),
            "TupleStructPat::l_paren_token"
        );
        assert_eq!(
            h.r_paren_token().map(|it| (it.kind(), it.text_range())),
            v.r_paren_token().map(|it| (it.kind(), it.text_range())),
            "TupleStructPat::r_paren_token"
        );
    }
    assert_eq!(
        <ast::TupleType>::can_cast(handle.kind()),
        <view::TupleType<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::TupleType::cast(handle.clone()), view::TupleType::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert!(
            h.fields()
                .map(|it| range(it.syntax()))
                .eq(v.fields().map(|it| view_range(it.syntax()))),
            "TupleType::fields"
        );
        assert_eq!(
            h.l_paren_token().map(|it| (it.kind(), it.text_range())),
            v.l_paren_token().map(|it| (it.kind(), it.text_range())),
            "TupleType::l_paren_token"
        );
        assert_eq!(
            h.r_paren_token().map(|it| (it.kind(), it.text_range())),
            v.r_paren_token().map(|it| (it.kind(), it.text_range())),
            "TupleType::r_paren_token"
        );
    }
    assert_eq!(
        <ast::TypeAlias>::can_cast(handle.kind()),
        <view::TypeAlias<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::TypeAlias::cast(handle.clone()), view::TypeAlias::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.ty().map(|it| range(it.syntax())),
            v.ty().map(|it| view_range(it.syntax())),
            "TypeAlias::ty"
        );
        assert_eq!(
            h.semicolon_token().map(|it| (it.kind(), it.text_range())),
            v.semicolon_token().map(|it| (it.kind(), it.text_range())),
            "TypeAlias::semicolon_token"
        );
        assert_eq!(
            h.eq_token().map(|it| (it.kind(), it.text_range())),
            v.eq_token().map(|it| (it.kind(), it.text_range())),
            "TypeAlias::eq_token"
        );
        assert_eq!(
            h.default_token().map(|it| (it.kind(), it.text_range())),
            v.default_token().map(|it| (it.kind(), it.text_range())),
            "TypeAlias::default_token"
        );
        assert_eq!(
            h.type_token().map(|it| (it.kind(), it.text_range())),
            v.type_token().map(|it| (it.kind(), it.text_range())),
            "TypeAlias::type_token"
        );
    }
    assert_eq!(
        <ast::TypeAnchor>::can_cast(handle.kind()),
        <view::TypeAnchor<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::TypeAnchor::cast(handle.clone()), view::TypeAnchor::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.path_type().map(|it| range(it.syntax())),
            v.path_type().map(|it| view_range(it.syntax())),
            "TypeAnchor::path_type"
        );
        assert_eq!(
            h.ty().map(|it| range(it.syntax())),
            v.ty().map(|it| view_range(it.syntax())),
            "TypeAnchor::ty"
        );
        assert_eq!(
            h.l_angle_token().map(|it| (it.kind(), it.text_range())),
            v.l_angle_token().map(|it| (it.kind(), it.text_range())),
            "TypeAnchor::l_angle_token"
        );
        assert_eq!(
            h.r_angle_token().map(|it| (it.kind(), it.text_range())),
            v.r_angle_token().map(|it| (it.kind(), it.text_range())),
            "TypeAnchor::r_angle_token"
        );
        assert_eq!(
            h.as_token().map(|it| (it.kind(), it.text_range())),
            v.as_token().map(|it| (it.kind(), it.text_range())),
            "TypeAnchor::as_token"
        );
    }
    assert_eq!(<ast::TypeArg>::can_cast(handle.kind()), <view::TypeArg<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::TypeArg::cast(handle.clone()), view::TypeArg::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.ty().map(|it| range(it.syntax())),
            v.ty().map(|it| view_range(it.syntax())),
            "TypeArg::ty"
        );
    }
    assert_eq!(
        <ast::TypeBound>::can_cast(handle.kind()),
        <view::TypeBound<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::TypeBound::cast(handle.clone()), view::TypeBound::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.for_binder().map(|it| range(it.syntax())),
            v.for_binder().map(|it| view_range(it.syntax())),
            "TypeBound::for_binder"
        );
        assert_eq!(
            h.lifetime().map(|it| range(it.syntax())),
            v.lifetime().map(|it| view_range(it.syntax())),
            "TypeBound::lifetime"
        );
        assert_eq!(
            h.ty().map(|it| range(it.syntax())),
            v.ty().map(|it| view_range(it.syntax())),
            "TypeBound::ty"
        );
        assert_eq!(
            h.use_bound_generic_args().map(|it| range(it.syntax())),
            v.use_bound_generic_args().map(|it| view_range(it.syntax())),
            "TypeBound::use_bound_generic_args"
        );
        assert_eq!(
            h.excl_token().map(|it| (it.kind(), it.text_range())),
            v.excl_token().map(|it| (it.kind(), it.text_range())),
            "TypeBound::excl_token"
        );
        assert_eq!(
            h.l_brack_token().map(|it| (it.kind(), it.text_range())),
            v.l_brack_token().map(|it| (it.kind(), it.text_range())),
            "TypeBound::l_brack_token"
        );
        assert_eq!(
            h.r_brack_token().map(|it| (it.kind(), it.text_range())),
            v.r_brack_token().map(|it| (it.kind(), it.text_range())),
            "TypeBound::r_brack_token"
        );
        assert_eq!(
            h.question_mark_token().map(|it| (it.kind(), it.text_range())),
            v.question_mark_token().map(|it| (it.kind(), it.text_range())),
            "TypeBound::question_mark_token"
        );
        assert_eq!(
            h.async_token().map(|it| (it.kind(), it.text_range())),
            v.async_token().map(|it| (it.kind(), it.text_range())),
            "TypeBound::async_token"
        );
        assert_eq!(
            h.const_token().map(|it| (it.kind(), it.text_range())),
            v.const_token().map(|it| (it.kind(), it.text_range())),
            "TypeBound::const_token"
        );
        assert_eq!(
            h.use_token().map(|it| (it.kind(), it.text_range())),
            v.use_token().map(|it| (it.kind(), it.text_range())),
            "TypeBound::use_token"
        );
        assert_eq!(
            h.tilde_token().map(|it| (it.kind(), it.text_range())),
            v.tilde_token().map(|it| (it.kind(), it.text_range())),
            "TypeBound::tilde_token"
        );
    }
    assert_eq!(
        <ast::TypeBoundList>::can_cast(handle.kind()),
        <view::TypeBoundList<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::TypeBoundList::cast(handle.clone()), view::TypeBoundList::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert!(
            h.bounds()
                .map(|it| range(it.syntax()))
                .eq(v.bounds().map(|it| view_range(it.syntax()))),
            "TypeBoundList::bounds"
        );
    }
    assert_eq!(
        <ast::TypeParam>::can_cast(handle.kind()),
        <view::TypeParam<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::TypeParam::cast(handle.clone()), view::TypeParam::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.default_type().map(|it| range(it.syntax())),
            v.default_type().map(|it| view_range(it.syntax())),
            "TypeParam::default_type"
        );
        assert_eq!(
            h.eq_token().map(|it| (it.kind(), it.text_range())),
            v.eq_token().map(|it| (it.kind(), it.text_range())),
            "TypeParam::eq_token"
        );
    }
    assert_eq!(
        <ast::UnderscoreExpr>::can_cast(handle.kind()),
        <view::UnderscoreExpr<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::UnderscoreExpr::cast(handle.clone()), view::UnderscoreExpr::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.underscore_token().map(|it| (it.kind(), it.text_range())),
            v.underscore_token().map(|it| (it.kind(), it.text_range())),
            "UnderscoreExpr::underscore_token"
        );
    }
    assert_eq!(<ast::Union>::can_cast(handle.kind()), <view::Union<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::Union::cast(handle.clone()), view::Union::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.record_field_list().map(|it| range(it.syntax())),
            v.record_field_list().map(|it| view_range(it.syntax())),
            "Union::record_field_list"
        );
        assert_eq!(
            h.union_token().map(|it| (it.kind(), it.text_range())),
            v.union_token().map(|it| (it.kind(), it.text_range())),
            "Union::union_token"
        );
    }
    assert_eq!(
        <ast::UnionType>::can_cast(handle.kind()),
        <view::UnionType<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::UnionType::cast(handle.clone()), view::UnionType::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert!(
            h.types().map(|it| range(it.syntax())).eq(v.types().map(|it| view_range(it.syntax()))),
            "UnionType::types"
        );
    }
    assert_eq!(
        <ast::UnsafeBinderCastExpr>::can_cast(handle.kind()),
        <view::UnsafeBinderCastExpr<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::UnsafeBinderCastExpr::cast(handle.clone()), view::UnsafeBinderCastExpr::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.expr().map(|it| range(it.syntax())),
            v.expr().map(|it| view_range(it.syntax())),
            "UnsafeBinderCastExpr::expr"
        );
        assert_eq!(
            h.ty().map(|it| range(it.syntax())),
            v.ty().map(|it| view_range(it.syntax())),
            "UnsafeBinderCastExpr::ty"
        );
        assert_eq!(
            h.pound_token().map(|it| (it.kind(), it.text_range())),
            v.pound_token().map(|it| (it.kind(), it.text_range())),
            "UnsafeBinderCastExpr::pound_token"
        );
        assert_eq!(
            h.l_paren_token().map(|it| (it.kind(), it.text_range())),
            v.l_paren_token().map(|it| (it.kind(), it.text_range())),
            "UnsafeBinderCastExpr::l_paren_token"
        );
        assert_eq!(
            h.r_paren_token().map(|it| (it.kind(), it.text_range())),
            v.r_paren_token().map(|it| (it.kind(), it.text_range())),
            "UnsafeBinderCastExpr::r_paren_token"
        );
        assert_eq!(
            h.comma_token().map(|it| (it.kind(), it.text_range())),
            v.comma_token().map(|it| (it.kind(), it.text_range())),
            "UnsafeBinderCastExpr::comma_token"
        );
        assert_eq!(
            h.builtin_token().map(|it| (it.kind(), it.text_range())),
            v.builtin_token().map(|it| (it.kind(), it.text_range())),
            "UnsafeBinderCastExpr::builtin_token"
        );
        assert_eq!(
            h.unwrap_binder_token().map(|it| (it.kind(), it.text_range())),
            v.unwrap_binder_token().map(|it| (it.kind(), it.text_range())),
            "UnsafeBinderCastExpr::unwrap_binder_token"
        );
        assert_eq!(
            h.wrap_binder_token().map(|it| (it.kind(), it.text_range())),
            v.wrap_binder_token().map(|it| (it.kind(), it.text_range())),
            "UnsafeBinderCastExpr::wrap_binder_token"
        );
    }
    assert_eq!(
        <ast::UnsafeBinderType>::can_cast(handle.kind()),
        <view::UnsafeBinderType<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::UnsafeBinderType::cast(handle.clone()), view::UnsafeBinderType::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.generic_param_list().map(|it| range(it.syntax())),
            v.generic_param_list().map(|it| view_range(it.syntax())),
            "UnsafeBinderType::generic_param_list"
        );
        assert_eq!(
            h.ty().map(|it| range(it.syntax())),
            v.ty().map(|it| view_range(it.syntax())),
            "UnsafeBinderType::ty"
        );
        assert_eq!(
            h.unsafe_token().map(|it| (it.kind(), it.text_range())),
            v.unsafe_token().map(|it| (it.kind(), it.text_range())),
            "UnsafeBinderType::unsafe_token"
        );
    }
    assert_eq!(
        <ast::UnsafeMeta>::can_cast(handle.kind()),
        <view::UnsafeMeta<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::UnsafeMeta::cast(handle.clone()), view::UnsafeMeta::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.meta().map(|it| range(it.syntax())),
            v.meta().map(|it| view_range(it.syntax())),
            "UnsafeMeta::meta"
        );
        assert_eq!(
            h.l_paren_token().map(|it| (it.kind(), it.text_range())),
            v.l_paren_token().map(|it| (it.kind(), it.text_range())),
            "UnsafeMeta::l_paren_token"
        );
        assert_eq!(
            h.r_paren_token().map(|it| (it.kind(), it.text_range())),
            v.r_paren_token().map(|it| (it.kind(), it.text_range())),
            "UnsafeMeta::r_paren_token"
        );
        assert_eq!(
            h.unsafe_token().map(|it| (it.kind(), it.text_range())),
            v.unsafe_token().map(|it| (it.kind(), it.text_range())),
            "UnsafeMeta::unsafe_token"
        );
    }
    assert_eq!(<ast::Use>::can_cast(handle.kind()), <view::Use<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::Use::cast(handle.clone()), view::Use::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.use_tree().map(|it| range(it.syntax())),
            v.use_tree().map(|it| view_range(it.syntax())),
            "Use::use_tree"
        );
        assert_eq!(
            h.semicolon_token().map(|it| (it.kind(), it.text_range())),
            v.semicolon_token().map(|it| (it.kind(), it.text_range())),
            "Use::semicolon_token"
        );
        assert_eq!(
            h.use_token().map(|it| (it.kind(), it.text_range())),
            v.use_token().map(|it| (it.kind(), it.text_range())),
            "Use::use_token"
        );
    }
    assert_eq!(
        <ast::UseBoundGenericArgs>::can_cast(handle.kind()),
        <view::UseBoundGenericArgs<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::UseBoundGenericArgs::cast(handle.clone()), view::UseBoundGenericArgs::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert!(
            h.use_bound_generic_args()
                .map(|it| range(it.syntax()))
                .eq(v.use_bound_generic_args().map(|it| view_range(it.syntax()))),
            "UseBoundGenericArgs::use_bound_generic_args"
        );
        assert_eq!(
            h.l_angle_token().map(|it| (it.kind(), it.text_range())),
            v.l_angle_token().map(|it| (it.kind(), it.text_range())),
            "UseBoundGenericArgs::l_angle_token"
        );
        assert_eq!(
            h.r_angle_token().map(|it| (it.kind(), it.text_range())),
            v.r_angle_token().map(|it| (it.kind(), it.text_range())),
            "UseBoundGenericArgs::r_angle_token"
        );
    }
    assert_eq!(<ast::UseTree>::can_cast(handle.kind()), <view::UseTree<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::UseTree::cast(handle.clone()), view::UseTree::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.path().map(|it| range(it.syntax())),
            v.path().map(|it| view_range(it.syntax())),
            "UseTree::path"
        );
        assert_eq!(
            h.rename().map(|it| range(it.syntax())),
            v.rename().map(|it| view_range(it.syntax())),
            "UseTree::rename"
        );
        assert_eq!(
            h.use_tree_list().map(|it| range(it.syntax())),
            v.use_tree_list().map(|it| view_range(it.syntax())),
            "UseTree::use_tree_list"
        );
        assert_eq!(
            h.star_token().map(|it| (it.kind(), it.text_range())),
            v.star_token().map(|it| (it.kind(), it.text_range())),
            "UseTree::star_token"
        );
        assert_eq!(
            h.coloncolon_token().map(|it| (it.kind(), it.text_range())),
            v.coloncolon_token().map(|it| (it.kind(), it.text_range())),
            "UseTree::coloncolon_token"
        );
    }
    assert_eq!(
        <ast::UseTreeList>::can_cast(handle.kind()),
        <view::UseTreeList<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::UseTreeList::cast(handle.clone()), view::UseTreeList::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert!(
            h.use_trees()
                .map(|it| range(it.syntax()))
                .eq(v.use_trees().map(|it| view_range(it.syntax()))),
            "UseTreeList::use_trees"
        );
        assert_eq!(
            h.l_curly_token().map(|it| (it.kind(), it.text_range())),
            v.l_curly_token().map(|it| (it.kind(), it.text_range())),
            "UseTreeList::l_curly_token"
        );
        assert_eq!(
            h.r_curly_token().map(|it| (it.kind(), it.text_range())),
            v.r_curly_token().map(|it| (it.kind(), it.text_range())),
            "UseTreeList::r_curly_token"
        );
    }
    assert_eq!(<ast::Variant>::can_cast(handle.kind()), <view::Variant<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::Variant::cast(handle.clone()), view::Variant::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.const_arg().map(|it| range(it.syntax())),
            v.const_arg().map(|it| view_range(it.syntax())),
            "Variant::const_arg"
        );
        assert_eq!(
            h.field_list().map(|it| range(it.syntax())),
            v.field_list().map(|it| view_range(it.syntax())),
            "Variant::field_list"
        );
        assert_eq!(
            h.eq_token().map(|it| (it.kind(), it.text_range())),
            v.eq_token().map(|it| (it.kind(), it.text_range())),
            "Variant::eq_token"
        );
        assert_eq!(
            h.underscore_token().map(|it| (it.kind(), it.text_range())),
            v.underscore_token().map(|it| (it.kind(), it.text_range())),
            "Variant::underscore_token"
        );
    }
    assert_eq!(
        <ast::VariantList>::can_cast(handle.kind()),
        <view::VariantList<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::VariantList::cast(handle.clone()), view::VariantList::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert!(
            h.variants()
                .map(|it| range(it.syntax()))
                .eq(v.variants().map(|it| view_range(it.syntax()))),
            "VariantList::variants"
        );
        assert_eq!(
            h.l_curly_token().map(|it| (it.kind(), it.text_range())),
            v.l_curly_token().map(|it| (it.kind(), it.text_range())),
            "VariantList::l_curly_token"
        );
        assert_eq!(
            h.r_curly_token().map(|it| (it.kind(), it.text_range())),
            v.r_curly_token().map(|it| (it.kind(), it.text_range())),
            "VariantList::r_curly_token"
        );
    }
    assert_eq!(
        <ast::Visibility>::can_cast(handle.kind()),
        <view::Visibility<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::Visibility::cast(handle.clone()), view::Visibility::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.visibility_inner().map(|it| range(it.syntax())),
            v.visibility_inner().map(|it| view_range(it.syntax())),
            "Visibility::visibility_inner"
        );
        assert_eq!(
            h.pub_token().map(|it| (it.kind(), it.text_range())),
            v.pub_token().map(|it| (it.kind(), it.text_range())),
            "Visibility::pub_token"
        );
    }
    assert_eq!(
        <ast::VisibilityInner>::can_cast(handle.kind()),
        <view::VisibilityInner<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::VisibilityInner::cast(handle.clone()), view::VisibilityInner::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.path().map(|it| range(it.syntax())),
            v.path().map(|it| view_range(it.syntax())),
            "VisibilityInner::path"
        );
        assert_eq!(
            h.l_paren_token().map(|it| (it.kind(), it.text_range())),
            v.l_paren_token().map(|it| (it.kind(), it.text_range())),
            "VisibilityInner::l_paren_token"
        );
        assert_eq!(
            h.r_paren_token().map(|it| (it.kind(), it.text_range())),
            v.r_paren_token().map(|it| (it.kind(), it.text_range())),
            "VisibilityInner::r_paren_token"
        );
        assert_eq!(
            h.in_token().map(|it| (it.kind(), it.text_range())),
            v.in_token().map(|it| (it.kind(), it.text_range())),
            "VisibilityInner::in_token"
        );
    }
    assert_eq!(
        <ast::WhereClause>::can_cast(handle.kind()),
        <view::WhereClause<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::WhereClause::cast(handle.clone()), view::WhereClause::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert!(
            h.predicates()
                .map(|it| range(it.syntax()))
                .eq(v.predicates().map(|it| view_range(it.syntax()))),
            "WhereClause::predicates"
        );
        assert_eq!(
            h.where_token().map(|it| (it.kind(), it.text_range())),
            v.where_token().map(|it| (it.kind(), it.text_range())),
            "WhereClause::where_token"
        );
    }
    assert_eq!(
        <ast::WherePred>::can_cast(handle.kind()),
        <view::WherePred<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::WherePred::cast(handle.clone()), view::WherePred::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.for_binder().map(|it| range(it.syntax())),
            v.for_binder().map(|it| view_range(it.syntax())),
            "WherePred::for_binder"
        );
        assert_eq!(
            h.lifetime().map(|it| range(it.syntax())),
            v.lifetime().map(|it| view_range(it.syntax())),
            "WherePred::lifetime"
        );
        assert_eq!(
            h.ty().map(|it| range(it.syntax())),
            v.ty().map(|it| view_range(it.syntax())),
            "WherePred::ty"
        );
    }
    assert_eq!(
        <ast::WhileExpr>::can_cast(handle.kind()),
        <view::WhileExpr<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::WhileExpr::cast(handle.clone()), view::WhileExpr::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert!(
            h.spec_clauses()
                .map(|it| range(it.syntax()))
                .eq(v.spec_clauses().map(|it| view_range(it.syntax()))),
            "WhileExpr::spec_clauses"
        );
        assert_eq!(
            h.while_token().map(|it| (it.kind(), it.text_range())),
            v.while_token().map(|it| (it.kind(), it.text_range())),
            "WhileExpr::while_token"
        );
    }
    assert_eq!(
        <ast::WildcardPat>::can_cast(handle.kind()),
        <view::WildcardPat<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::WildcardPat::cast(handle.clone()), view::WildcardPat::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.underscore_token().map(|it| (it.kind(), it.text_range())),
            v.underscore_token().map(|it| (it.kind(), it.text_range())),
            "WildcardPat::underscore_token"
        );
    }
    assert_eq!(
        <ast::YeetExpr>::can_cast(handle.kind()),
        <view::YeetExpr<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::YeetExpr::cast(handle.clone()), view::YeetExpr::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.expr().map(|it| range(it.syntax())),
            v.expr().map(|it| view_range(it.syntax())),
            "YeetExpr::expr"
        );
        assert_eq!(
            h.do_token().map(|it| (it.kind(), it.text_range())),
            v.do_token().map(|it| (it.kind(), it.text_range())),
            "YeetExpr::do_token"
        );
        assert_eq!(
            h.yeet_token().map(|it| (it.kind(), it.text_range())),
            v.yeet_token().map(|it| (it.kind(), it.text_range())),
            "YeetExpr::yeet_token"
        );
    }
    assert_eq!(
        <ast::YieldExpr>::can_cast(handle.kind()),
        <view::YieldExpr<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::YieldExpr::cast(handle.clone()), view::YieldExpr::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
        assert_eq!(
            h.expr().map(|it| range(it.syntax())),
            v.expr().map(|it| view_range(it.syntax())),
            "YieldExpr::expr"
        );
        assert_eq!(
            h.yield_token().map(|it| (it.kind(), it.text_range())),
            v.yield_token().map(|it| (it.kind(), it.text_range())),
            "YieldExpr::yield_token"
        );
    }
    assert_eq!(<ast::Adt>::can_cast(handle.kind()), <view::Adt<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::Adt::cast(handle.clone()), view::Adt::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
    }
    assert_eq!(<ast::AnyAttr>::can_cast(handle.kind()), <view::AnyAttr<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::AnyAttr::cast(handle.clone()), view::AnyAttr::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
    }
    assert_eq!(
        <ast::AsmOperand>::can_cast(handle.kind()),
        <view::AsmOperand<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::AsmOperand::cast(handle.clone()), view::AsmOperand::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
    }
    assert_eq!(
        <ast::AsmPiece>::can_cast(handle.kind()),
        <view::AsmPiece<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::AsmPiece::cast(handle.clone()), view::AsmPiece::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
    }
    assert_eq!(
        <ast::AssocItem>::can_cast(handle.kind()),
        <view::AssocItem<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::AssocItem::cast(handle.clone()), view::AssocItem::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
    }
    assert_eq!(
        <ast::CfgPredicate>::can_cast(handle.kind()),
        <view::CfgPredicate<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::CfgPredicate::cast(handle.clone()), view::CfgPredicate::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
    }
    assert_eq!(<ast::Expr>::can_cast(handle.kind()), <view::Expr<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::Expr::cast(handle.clone()), view::Expr::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
    }
    assert_eq!(
        <ast::ExternItem>::can_cast(handle.kind()),
        <view::ExternItem<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::ExternItem::cast(handle.clone()), view::ExternItem::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
    }
    assert_eq!(
        <ast::FieldList>::can_cast(handle.kind()),
        <view::FieldList<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) = (ast::FieldList::cast(handle.clone()), view::FieldList::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
    }
    assert_eq!(
        <ast::GenericArg>::can_cast(handle.kind()),
        <view::GenericArg<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::GenericArg::cast(handle.clone()), view::GenericArg::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
    }
    assert_eq!(
        <ast::GenericParam>::can_cast(handle.kind()),
        <view::GenericParam<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::GenericParam::cast(handle.clone()), view::GenericParam::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
    }
    assert_eq!(<ast::Item>::can_cast(handle.kind()), <view::Item<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::Item::cast(handle.clone()), view::Item::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
    }
    assert_eq!(<ast::Meta>::can_cast(handle.kind()), <view::Meta<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::Meta::cast(handle.clone()), view::Meta::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
    }
    assert_eq!(<ast::Pat>::can_cast(handle.kind()), <view::Pat<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::Pat::cast(handle.clone()), view::Pat::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
    }
    assert_eq!(<ast::Stmt>::can_cast(handle.kind()), <view::Stmt<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::Stmt::cast(handle.clone()), view::Stmt::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
    }
    assert_eq!(<ast::Type>::can_cast(handle.kind()), <view::Type<'_>>::can_cast(node.kind()));
    if let (Some(h), Some(v)) = (ast::Type::cast(handle.clone()), view::Type::cast(node)) {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
    }
    assert_eq!(
        <ast::UseBoundGenericArg>::can_cast(handle.kind()),
        <view::UseBoundGenericArg<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::UseBoundGenericArg::cast(handle.clone()), view::UseBoundGenericArg::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
    }
    assert_eq!(
        <ast::VariantDef>::can_cast(handle.kind()),
        <view::VariantDef<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::VariantDef::cast(handle.clone()), view::VariantDef::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
    }
    assert_eq!(
        <ast::AnyHasArgList>::can_cast(handle.kind()),
        <view::AnyHasArgList<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::AnyHasArgList::cast(handle.clone()), view::AnyHasArgList::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
    }
    assert_eq!(
        <ast::AnyHasAttrs>::can_cast(handle.kind()),
        <view::AnyHasAttrs<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::AnyHasAttrs::cast(handle.clone()), view::AnyHasAttrs::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
    }
    assert_eq!(
        <ast::AnyHasGenericArgs>::can_cast(handle.kind()),
        <view::AnyHasGenericArgs<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::AnyHasGenericArgs::cast(handle.clone()), view::AnyHasGenericArgs::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
    }
    assert_eq!(
        <ast::AnyHasGenericParams>::can_cast(handle.kind()),
        <view::AnyHasGenericParams<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::AnyHasGenericParams::cast(handle.clone()), view::AnyHasGenericParams::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
    }
    assert_eq!(
        <ast::AnyHasLoopBody>::can_cast(handle.kind()),
        <view::AnyHasLoopBody<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::AnyHasLoopBody::cast(handle.clone()), view::AnyHasLoopBody::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
    }
    assert_eq!(
        <ast::AnyHasModuleItem>::can_cast(handle.kind()),
        <view::AnyHasModuleItem<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::AnyHasModuleItem::cast(handle.clone()), view::AnyHasModuleItem::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
    }
    assert_eq!(
        <ast::AnyHasName>::can_cast(handle.kind()),
        <view::AnyHasName<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::AnyHasName::cast(handle.clone()), view::AnyHasName::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
    }
    assert_eq!(
        <ast::AnyHasTypeBounds>::can_cast(handle.kind()),
        <view::AnyHasTypeBounds<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::AnyHasTypeBounds::cast(handle.clone()), view::AnyHasTypeBounds::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
    }
    assert_eq!(
        <ast::AnyHasVisibility>::can_cast(handle.kind()),
        <view::AnyHasVisibility<'_>>::can_cast(node.kind())
    );
    if let (Some(h), Some(v)) =
        (ast::AnyHasVisibility::cast(handle.clone()), view::AnyHasVisibility::cast(node))
    {
        assert_eq!(range(h.syntax()), view_range(v.syntax()));
    }
}
