//! Abstract Syntax Tree, layered on top of untyped `SyntaxNode`s

pub(crate) mod expr_ext;
mod generated;
pub(crate) mod node_ext;
mod operators;
pub mod prec;
pub(crate) mod token_ext;
mod traits;

use core::marker::PhantomData;

use crate::{
    Either, SyntaxKind,
    syntax_node::{RustLanguage, SyntaxNode, SyntaxToken},
};

pub use self::{
    expr_ext::{ArrayExprKind, BlockModifier, CallArg, CallableExpr, ElseBranch, LiteralKind},
    generated::{
        nodes::{
            Abi, Adt, AnyAttr, AnyHasArgList, AnyHasAttrs, AnyHasGenericArgs, AnyHasGenericParams,
            AnyHasLoopBody, AnyHasModuleItem, AnyHasName, AnyHasTypeBounds, AnyHasVisibility,
            ArgList, ArrayExpr, ArrayType, AsmClobberAbi, AsmConst, AsmDirSpec, AsmExpr, AsmLabel,
            AsmOperand, AsmOperandExpr, AsmOperandNamed, AsmOption, AsmOptions, AsmPiece,
            AsmRegOperand, AsmRegSpec, AsmSym, AssocItem, AssocItemList, AssocTypeArg, Attr,
            AwaitExpr, BecomeExpr, BinExpr, BlockExpr, BoxPat, BreakExpr, CallExpr, CastExpr,
            CfgAtom, CfgAttrMeta, CfgComposite, CfgMeta, CfgPredExpr, CfgPredPat, CfgPredicate,
            ClosureExpr, Const, ConstArg, ConstBlockPat, ConstParam, ContinueExpr, DerefPat,
            DocComment, DynTraitType, EffectRow, Enum, Expr, ExprStmt, ExternBlock, ExternCrate,
            ExternItem, ExternItemList, FieldExpr, FieldList, Fn, FnPtrType, ForBinder, ForExpr,
            ForType, FormatArgsArg, FormatArgsExpr, GenericArg, GenericArgList, GenericParam,
            GenericParamList, GuardPat, IdentPat, IfExpr, Impl, ImplRestriction, ImplTraitType,
            IncludeBytesExpr, IndexExpr, InferType, Item, ItemList, KeyValueMeta, Label, LetElse,
            LetExpr, LetStmt, Lifetime, LifetimeArg, LifetimeParam, Literal, LiteralPat, LoopExpr,
            MacroCall, MacroDef, MacroExpr, MacroItems, MacroPat, MacroRules, MacroStmts, MacroType,
            MatchArm, MatchArmList, MatchExpr, MatchGuard, Meta, MethodCallExpr, Module,
            MutRestriction, Name, NameRef, NeverType, NotNull, OffsetOfExpr, OrPat, Param,
            ParamList, ParenExpr, ParenPat, ParenType, ParenthesizedArgList, Pat, Path, PathExpr,
            PathMeta, PathPat, PathSegment, PathType, PatternType, PrefixExpr, PtrType, RangeExpr,
            RangePat, RecordExpr, RecordExprField, RecordExprFieldList, RecordField,
            RecordFieldList, RecordPat, RecordPatField, RecordPatFieldList, RecordType, RefExpr,
            RefPat, RefType, Rename, RestPat, RetType, ReturnExpr, ReturnTypeSyntax, SelfParam,
            SlicePat, SliceType, SourceFile, SpecClause, Static, Stmt, StmtList, Struct, TokenTree,
            TokenTreeMeta, Trait, TryBlockModifier, TryExpr, TupleExpr, TupleField, TupleFieldList,
            TuplePat, TupleStructPat, TupleType, Type, TypeAlias, TypeAnchor, TypeArg, TypeBound,
            TypeBoundList, TypeParam, UnderscoreExpr, Union, UnionType, UnsafeBinderCastExpr,
            UnsafeBinderType, UnsafeMeta, Use, UseBoundGenericArg, UseBoundGenericArgs, UseTree,
            UseTreeList, Variant, VariantDef, VariantList, Visibility, VisibilityInner, WhereClause,
            WherePred, WhileExpr, WildcardPat, YeetExpr, YieldExpr,
        },
        tokens::{
            Byte, ByteString, CString, Char, Comment, FloatNumber, Ident, IntNumber, String,
            Whitespace,
        },
    },
    node_ext::{
        AttrKind, CfgAtomKey, FieldKind, Macro, NameLike, NameOrNameRef, PathSegmentKind,
        SelfParamKind, SlicePatComponents, StructKind, TokenTreeChildren, TypeBoundKind,
        TypeOrConstParam, VisibilityKind,
    },
    operators::{ArithOp, BinaryOp, CmpOp, LogicOp, Ordering, RangeOp, UnaryOp},
    token_ext::{AnyComment, AnyString, CommentKind, CommentShape, IsString, QuoteOffsets, Radix},
    traits::{
        AttrsIncludingInner, AttrsIter, AttrsWithDocIncludingInner, HasArgList, HasAttrs,
        HasGenericArgs, HasGenericParams, HasLoopBody, HasModuleItem, HasName, HasTypeBounds,
        HasVisibility, attrs_including_inner, attrs_with_doc_including_inner,
    },
};

/// The main trait to go from untyped `SyntaxNode`  to a typed ast. The
/// conversion itself has zero runtime cost: ast and syntax nodes have exactly
/// the same representation: a pointer to the tree root and a pointer to the
/// node itself.
pub trait AstNode {
    /// This panics if the `SyntaxKind` is not statically known.
    fn kind() -> SyntaxKind
    where
        Self: Sized,
    {
        panic!("dynamic `SyntaxKind` for `AstNode::kind()`")
    }

    fn can_cast(kind: SyntaxKind) -> bool
    where
        Self: Sized;

    fn cast(syntax: SyntaxNode) -> Option<Self>
    where
        Self: Sized;

    fn syntax(&self) -> &SyntaxNode;
    fn clone_subtree(&self) -> Self
    where
        Self: Sized,
    {
        let Some(node) = Self::cast(self.syntax().clone_subtree()) else {
            panic!("cloned subtree must retain its AST type");
        };
        node
    }
}

/// Like `AstNode`, but wraps tokens rather than interior nodes.
pub trait AstToken {
    fn can_cast(token: SyntaxKind) -> bool
    where
        Self: Sized;

    fn cast(syntax: SyntaxToken) -> Option<Self>
    where
        Self: Sized;

    fn syntax(&self) -> &SyntaxToken;

    fn text(&self) -> &str {
        self.syntax().text()
    }
}

/// An iterator over `SyntaxNode` children of a particular AST type.
#[derive(Debug, Clone)]
pub struct AstChildren<N> {
    inner: syntax_tree::SyntaxNodeChildrenWhere<RustLanguage>,
    ph: PhantomData<N>,
}

impl<N: AstNode> AstChildren<N> {
    fn new(parent: &SyntaxNode) -> Self {
        AstChildren { inner: parent.children_where(N::can_cast), ph: PhantomData }
    }
}

impl<N: AstNode> Iterator for AstChildren<N> {
    type Item = N;
    #[inline]
    fn next(&mut self) -> Option<N> {
        self.inner.find_map(N::cast)
    }
}

impl<L, R> AstNode for Either<L, R>
where
    L: AstNode,
    R: AstNode,
{
    fn can_cast(kind: SyntaxKind) -> bool
    where
        Self: Sized,
    {
        L::can_cast(kind) || R::can_cast(kind)
    }

    fn cast(syntax: SyntaxNode) -> Option<Self>
    where
        Self: Sized,
    {
        if L::can_cast(syntax.kind()) {
            L::cast(syntax).map(Either::Left)
        } else {
            R::cast(syntax).map(Either::Right)
        }
    }

    fn syntax(&self) -> &SyntaxNode {
        self.as_ref().either(L::syntax, R::syntax)
    }
}

impl<L, R> HasAttrs for Either<L, R>
where
    L: HasAttrs,
    R: HasAttrs,
{
}

/// Trait to describe operations common to both `RangeExpr` and `RangePat`.
pub trait RangeItem {
    type Bound;

    fn start(&self) -> Option<Self::Bound>;
    fn end(&self) -> Option<Self::Bound>;
    fn op_kind(&self) -> Option<RangeOp>;
    fn op_token(&self) -> Option<SyntaxToken>;
}

mod support {
    use super::{AstChildren, AstNode, SyntaxKind, SyntaxNode, SyntaxToken};

    #[inline]
    pub(super) fn child<N: AstNode>(parent: &SyntaxNode) -> Option<N> {
        let mut children = parent.children_where(N::can_cast);
        children.find_map(N::cast)
    }

    #[inline]
    pub(super) fn children<N: AstNode>(parent: &SyntaxNode) -> AstChildren<N> {
        AstChildren::new(parent)
    }

    #[inline]
    pub(super) fn token(parent: &SyntaxNode, kind: SyntaxKind) -> Option<SyntaxToken> {
        parent.child_token(kind)
    }
}

#[cfg(test)]
fn parse_first<N: AstNode>(text: &str) -> N {
    let file = match SourceFile::parse(text, parser::Edition::CURRENT).ok() {
        Ok(file) => file,
        Err(errors) => panic!("invalid fixture: {errors:?}"),
    };
    let Some(node) = file.syntax().descendants().find_map(N::cast) else {
        panic!("missing {} in {text}", core::any::type_name::<N>());
    };
    node
}

#[cfg(test)]
fn doc_comment_text(owner: &impl HasAttrs) -> Option<std::string::String> {
    let mut docs = std::string::String::new();
    for (index, comment) in owner.doc_comments().enumerate() {
        if index != 0 {
            docs.push('\n');
        }
        docs.push_str(comment.text());
    }
    if docs.is_empty() { None } else { Some(docs) }
}

#[test]
fn test_doc_comment_none() {
    let module = parse_first::<Module>(
        r#"
        // non-doc
        mod foo {}
        "#,
    );
    assert!(doc_comment_text(&module).is_none());
}

/// A doc comment's text in a CR LF file is its LF form's: the line form's break CR is no part
/// of it, and a block's value drops the CR of each CR LF (parser::line_break).
#[test]
fn a_doc_comment_s_text_in_a_cr_lf_file() {
    let file = parse_first::<SourceFile>("/// a\r\n/** b\r\n c */\r\nmod foo {}\r\n");
    let docs: Vec<_> = file.syntax().descendants().filter_map(DocComment::cast).collect();
    assert_eq!(docs.len(), 2, "{docs:?}");
    assert_eq!(docs[0].text(), " a");
    let token = docs[1].text_with_markers();
    assert_eq!(docs[1].text(), " b\r\n c ", "raw");
    let Some(parts) = parser::line_break::doc_comment_value(token, false) else {
        panic!("expected a doc comment");
    };
    let value: std::string::String = parts.collect();
    assert_eq!(value, " b\n c ");
}

#[test]
fn test_outer_doc_comment_of_items() {
    let module = parse_first::<Module>(
        r#"
        /// doc
        // non-doc
        mod foo {}
        "#,
    );
    assert_eq!(doc_comment_text(&module).as_deref(), Some(" doc"));
}

#[test]
fn test_inner_doc_comment_of_items() {
    let module = parse_first::<Module>(
        r#"
        //! doc
        // non-doc
        mod foo {}
        "#,
    );
    assert!(doc_comment_text(&module).is_none());
}

#[test]
fn test_doc_comment_of_statics() {
    let st = parse_first::<Static>(
        r#"
        /// Number of levels
        static LEVELS: i32 = 0;
        "#,
    );
    assert_eq!(doc_comment_text(&st).as_deref(), Some(" Number of levels"));
}

#[test]
fn test_doc_comment_preserves_indents() {
    let module = parse_first::<Module>(
        r#"
        /// doc1
        /// ```
        /// fn foo() {
        ///     // ...
        /// }
        /// ```
        mod foo {}
        "#,
    );
    assert_eq!(
        doc_comment_text(&module).as_deref(),
        Some(" doc1\n ```\n fn foo() {\n     // ...\n }\n ```"),
    );
}

#[test]
fn test_doc_comment_preserves_newlines() {
    let module = parse_first::<Module>(
        r#"
        /// this
        /// is
        /// mod
        /// foo
        mod foo {}
        "#,
    );
    assert_eq!(doc_comment_text(&module).as_deref(), Some(" this\n is\n mod\n foo"));
}

#[test]
fn test_doc_comment_single_line_block_strips_suffix() {
    let module = parse_first::<Module>(
        r#"
        /** this is mod foo*/
        mod foo {}
        "#,
    );
    assert_eq!(doc_comment_text(&module).as_deref(), Some(" this is mod foo"));
}

#[test]
fn test_doc_comment_single_line_block_strips_suffix_whitespace() {
    let module = parse_first::<Module>(
        r#"
        /** this is mod foo */
        mod foo {}
        "#,
    );
    assert_eq!(doc_comment_text(&module).as_deref(), Some(" this is mod foo "));
}

#[test]
fn test_doc_comment_multi_line_block_strips_suffix() {
    let module = parse_first::<Module>(
        r#"
        /**
        this
        is
        mod foo
        */
        mod foo {}
        "#,
    );
    assert_eq!(
        doc_comment_text(&module).as_deref(),
        Some("\n        this\n        is\n        mod foo\n        "),
    );
}

#[test]
fn test_comments_preserve_trailing_whitespace() {
    let def = parse_first::<Struct>(
        "\n/// Representation of a Realm.   \n/// In the specification these are called Realm Records.\nstruct Realm {}",
    );
    assert_eq!(
        doc_comment_text(&def).as_deref(),
        Some(" Representation of a Realm.   \n In the specification these are called Realm Records."),
    );
}

#[test]
fn test_four_slash_line_comment() {
    let module = parse_first::<Module>(
        r#"
        //// too many slashes to be a doc comment
        /// doc comment
        mod foo {}
        "#,
    );
    assert_eq!(doc_comment_text(&module).as_deref(), Some(" doc comment"));
}

#[test]
fn test_where_predicates() {
    fn assert_text(text: &str, node: Option<impl AstNode>) {
        let Some(node) = node else { panic!("missing node for {text}") };
        assert_eq!(text, node.syntax().text().to_string());
    }

    let where_clause = parse_first::<WhereClause>(
        r#"
fn foo()
where
   T: Clone + Copy + Debug + 'static,
   'a: 'b + 'c,
   Iterator::Item: 'a + Debug,
   Iterator::Item: Debug + 'a,
   <T as Iterator>::Item: Debug + 'a,
   for<'a> F: Fn(&'a str)
{}
        "#,
    );

    let mut predicates = where_clause.predicates();
    let mut next_predicate = || {
        let Some(pred) = predicates.next() else { panic!("missing where predicate") };
        let Some(list) = pred.type_bound_list() else { panic!("missing bounds on {pred}") };
        (pred, list.bounds())
    };

    let (pred, mut bounds) = next_predicate();

    assert!(pred.for_binder().is_none());
    assert_text("T", pred.ty());
    assert_text("Clone", bounds.next());
    assert_text("Copy", bounds.next());
    assert_text("Debug", bounds.next());
    assert_text("'static", bounds.next());

    let (pred, mut bounds) = next_predicate();

    let Some(ident) = pred.lifetime().and_then(|lt| lt.lifetime_ident_token()) else {
        panic!("missing lifetime identifier");
    };
    assert_eq!("'a", ident.text());

    assert_text("'b", bounds.next());
    assert_text("'c", bounds.next());

    let (pred, mut bounds) = next_predicate();

    assert_text("Iterator::Item", pred.ty());
    assert_text("'a", bounds.next());

    let (pred, mut bounds) = next_predicate();

    assert_text("Iterator::Item", pred.ty());
    assert_text("Debug", bounds.next());
    assert_text("'a", bounds.next());

    let (pred, mut bounds) = next_predicate();

    assert_text("<T as Iterator>::Item", pred.ty());
    assert_text("Debug", bounds.next());
    assert_text("'a", bounds.next());

    let (pred, mut bounds) = next_predicate();

    assert_text("<'a>", pred.for_binder().and_then(|binder| binder.generic_param_list()));
    assert_text("F", pred.ty());
    assert_text("Fn(&'a str)", bounds.next());
}
