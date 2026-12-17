//! The hand-written accessors of the typed views, `ast/node_ext.rs` on views: shallow questions
//! about a node's own syntax. Text is lent from the tree (`&'t str`); nothing here allocates.

use core::iter::{self, successors};

use crate::ast::token_ext::marked_comment_contents;
use crate::{
    NodeOrToken, SyntaxKind, TextSize, WalkEvent,
    ast::node_ext::{
        block_head, meta_path, range_pat_op,
        second_or_first, split_slice_pats, token_tree_next,
    },
    view::{
        self as ast, AstChildren, AstNode, AstToken, ChildrenWithTokens, Element, HasAttrs,
        HasGenericArgs, HasGenericParams, HasLoopBody, HasModuleItem, HasName, HasTypeBounds, Node,
        Preorder, RangeItem, RangeOp, Token, support,
    },
};

pub use crate::ast::{AttrKind, SelfParamKind};

impl<'t> ast::Lifetime<'t> {
    #[inline]
    pub fn text(self) -> &'t str {
        self.syntax.text()
    }
}

impl<'t> ast::Name<'t> {
    #[inline]
    pub fn text(self) -> &'t str {
        self.syntax.text()
    }
}

impl<'t> ast::NameRef<'t> {
    #[inline]
    pub fn text(self) -> &'t str {
        self.syntax.text()
    }

    pub fn as_tuple_field(self) -> Option<usize> {
        self.text().parse().ok()
    }

    #[inline]
    pub fn token_kind(self) -> SyntaxKind {
        self.syntax.first_token().map_or(SyntaxKind::ERROR, |it| it.kind())
    }
}

fn into_comma(it: Element<'_>) -> Option<Token<'_>> {
    let token = match it {
        NodeOrToken::Token(it) => it,
        NodeOrToken::Node(node) if node.kind() == SyntaxKind::ERROR => node.first_token()?,
        NodeOrToken::Node(_) => return None,
    };
    (token.kind() == SyntaxKind::COMMA).then_some(token)
}

impl<'t> ast::Abi<'t> {
    pub fn abi_string(self) -> Option<ast::String<'t>> {
        support::token(self.syntax, SyntaxKind::STRING).and_then(ast::String::cast)
    }
}

impl<'t> HasModuleItem<'t> for ast::StmtList<'t> {}

impl<'t> ast::Fn<'t> {
    /// Whether an outline (`SourceFile::parse_outline`) left the body unparsed: a lazy node,
    /// whose part is parsed the first time a walk enters it (or was already). Never parses.
    pub fn body_is_lazy(self) -> bool {
        let Some(body) = self.body() else { return false };
        let (tree, at) = body.syntax.flat();
        tree.is_lazy(at)
    }
}

impl<'t> ast::BlockExpr<'t> {
    pub fn statements(self) -> impl Iterator<Item = ast::Stmt<'t>> {
        self.stmt_list().into_iter().flat_map(|it| it.statements())
    }

    pub fn tail_expr(self) -> Option<ast::Expr<'t>> {
        self.stmt_list()?.tail_expr()
    }

    /// Block expressions accept outer and inner attributes, but only when they are the outer
    /// expression of an expression statement or the final expression of another block expression.
    #[inline]
    pub fn may_carry_attributes(self) -> bool {
        matches!(
            self.syntax.parent().map(|it| it.kind()),
            Some(SyntaxKind::STMT_LIST | SyntaxKind::EXPR_STMT)
        )
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Macro<'t> {
    MacroRules(ast::MacroRules<'t>),
    MacroDef(ast::MacroDef<'t>),
}

impl<'t> From<ast::MacroRules<'t>> for Macro<'t> {
    fn from(it: ast::MacroRules<'t>) -> Self {
        Macro::MacroRules(it)
    }
}

impl<'t> From<ast::MacroDef<'t>> for Macro<'t> {
    fn from(it: ast::MacroDef<'t>) -> Self {
        Macro::MacroDef(it)
    }
}

impl<'t> AstNode<'t> for Macro<'t> {
    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(kind, SyntaxKind::MACRO_RULES | SyntaxKind::MACRO_DEF)
    }

    #[inline]
    fn cast(syntax: Node<'t>) -> Option<Self> {
        let kind = syntax.kind();
        if kind == SyntaxKind::MACRO_RULES {
            return Some(Self::MacroRules(ast::MacroRules { syntax }));
        }
        if kind == SyntaxKind::MACRO_DEF {
            return Some(Self::MacroDef(ast::MacroDef { syntax }));
        }
        None
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        match self {
            Self::MacroRules(it) => it.syntax(),
            Self::MacroDef(it) => it.syntax(),
        }
    }
}

impl<'t> HasName<'t> for Macro<'t> {
    fn name(&self) -> Option<ast::Name<'t>> {
        match self {
            Macro::MacroRules(mac) => mac.name(),
            Macro::MacroDef(mac) => mac.name(),
        }
    }
}

impl<'t> HasAttrs<'t> for Macro<'t> {}

impl<'t> ast::Meta<'t> {
    pub fn as_simple_atom(self) -> Option<&'t str> {
        Some(self.as_simple_path()?.as_single_name_ref()?.text())
    }

    pub fn as_simple_call(self) -> Option<(&'t str, ast::TokenTree<'t>)> {
        let ast::Meta::TokenTreeMeta(meta) = self else { return None };
        Some((meta.path()?.as_single_name_ref()?.text(), meta.token_tree()?))
    }

    pub fn as_simple_path(self) -> Option<ast::Path<'t>> {
        let ast::Meta::PathMeta(meta) = self else { return None };
        meta.path()
    }

    pub fn simple_name(self) -> Option<&'t str> {
        match self {
            ast::Meta::CfgAttrMeta(_) => Some("cfg_attr"),
            ast::Meta::CfgMeta(_) => Some("cfg"),
            ast::Meta::KeyValueMeta(_) | ast::Meta::PathMeta(_)
            | ast::Meta::TokenTreeMeta(_) | ast::Meta::UnsafeMeta(_) => {
                let path = self.path()?;
                match (path.segment(), path.qualifier()) {
                    (Some(segment), None) => Some(segment.syntax.first_token()?.text()),
                    (None, _) | (Some(_), Some(_)) => None,
                }
            }
        }
    }

    pub fn path(self) -> Option<ast::Path<'t>> {
        meta_path(
            self,
            |m| m.syntax().kind(),
            |m| support::child(m.syntax()),
            |m| support::child(m.syntax()),
        )
    }

    /// This meta, or for a `cfg_attr` the metas it holds, nested `cfg_attr`s included (without
    /// considering the predicate), in source order.
    pub fn skip_cfg_attrs(self) -> impl Iterator<Item = ast::Meta<'t>> + Clone {
        SkipCfgAttrs { walk: self.syntax().preorder() }
    }

    /// FIXME: Calling this is almost always incorrect, as `cfg_attr` can contains multiple `Meta`s.
    pub fn parent_attr(self) -> Option<ast::Attr<'t>> {
        self.syntax().ancestors().find_map(ast::Attr::cast)
    }
}

/// [`ast::Meta::skip_cfg_attrs`] as a walk instead of a recursion into a buffer: it enters each
/// `cfg_attr` and gives every meta child it meets there, a `cfg_attr` child entered in turn.
#[derive(Clone)]
struct SkipCfgAttrs<'t> {
    walk: Preorder<'t>,
}

impl<'t> Iterator for SkipCfgAttrs<'t> {
    type Item = ast::Meta<'t>;

    fn next(&mut self) -> Option<ast::Meta<'t>> {
        while let Some(event) = self.walk.next() {
            let WalkEvent::Enter(node) = event else { continue };
            if node.kind() == SyntaxKind::CFG_ATTR_META {
                continue;
            }
            self.walk.skip_subtree();
            if let Some(meta) = ast::Meta::cast(node) {
                return Some(meta);
            }
        }
        None
    }
}

impl<'t> ast::Attr<'t> {
    pub fn as_simple_atom(self) -> Option<&'t str> {
        self.meta().and_then(|meta| meta.as_simple_atom())
    }

    pub fn as_simple_call(self) -> Option<(&'t str, ast::TokenTree<'t>)> {
        self.meta().and_then(|meta| meta.as_simple_call())
    }

    pub fn as_simple_path(self) -> Option<ast::Path<'t>> {
        self.meta().and_then(|meta| meta.as_simple_path())
    }

    pub fn simple_name(self) -> Option<&'t str> {
        self.meta().and_then(|meta| meta.simple_name())
    }

    pub fn path(self) -> Option<ast::Path<'t>> {
        self.meta().and_then(|meta| meta.path())
    }

    #[inline]
    pub fn kind(self) -> AttrKind {
        AttrKind::from_inner(self.excl_token().is_some())
    }

    /// Includes `cfg_attr()` inner metas (without considering the predicate).
    pub fn skip_cfg_attrs(self) -> impl Iterator<Item = ast::Meta<'t>> + Clone {
        self.meta().into_iter().flat_map(ast::Meta::skip_cfg_attrs)
    }
}

impl<'t> ast::DocComment<'t> {
    // `///` or `/**` or `//!` or `/*!`, all are 3 chars.
    pub const PREFIX_LEN: TextSize = TextSize::new(3);

    #[inline]
    pub fn kind(self) -> AttrKind {
        AttrKind::from_inner(self.inner_doc_comment_token().is_some())
    }

    /// Reports the malformed document comment if its token is missing.
    pub fn token(self) -> Result<ast::AnyComment<'t>, SyntaxKind> {
        self.syntax
            .first_token()
            .and_then(ast::AnyComment::cast)
            .ok_or(SyntaxKind::DOC_COMMENT)
    }

    pub fn shape(self) -> ast::CommentShape {
        ast::CommentShape::from_text(self.text_with_markers())
    }

    /// Returns the text with the `/**...*/` or `/*!...*/` or `///...` or `//!...` markers.
    #[inline]
    pub fn text_with_markers(self) -> &'t str {
        self.syntax.text()
    }

    /// Returns the textual content of a doc comment node as a single string with prefix and suffix removed.
    /// Raw: a block's CR LFs keep their CRs; its value, each break one LF, is
    /// `parser::line_break::doc_comment_value`'s.
    pub fn text(self) -> &'t str {
        marked_comment_contents(self.text_with_markers(), Self::PREFIX_LEN.into(), || {
            self.syntax
                .first_token()
                .and_then(|it| it.next_token())
                .map_or(false, |it| it.text().starts_with('\n'))
        })
    }
}

impl<'t> ast::AnyAttr<'t> {
    #[inline]
    pub fn kind(self) -> AttrKind {
        match self {
            ast::AnyAttr::Attr(it) => it.kind(),
            ast::AnyAttr::DocComment(it) => it.kind(),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PathSegmentKind<'t> {
    Name(ast::NameRef<'t>),
    Type { type_ref: Option<ast::Type<'t>>, trait_ref: Option<ast::PathType<'t>> },
    SelfTypeKw,
    SelfKw,
    SuperKw,
    CrateKw,
}

impl<'t> ast::PathSegment<'t> {
    /// Returns the expected ancestor kind on malformed or detached syntax.
    pub fn parent_path(self) -> Result<ast::Path<'t>, SyntaxKind> {
        self.syntax.parent().and_then(ast::Path::cast).ok_or(SyntaxKind::PATH)
    }

    pub fn crate_token(self) -> Option<Token<'t>> {
        self.name_ref().and_then(|it| it.crate_token())
    }

    pub fn self_token(self) -> Option<Token<'t>> {
        self.name_ref().and_then(|it| it.self_token())
    }

    pub fn self_type_token(self) -> Option<Token<'t>> {
        self.name_ref().and_then(|it| it.Self_token())
    }

    pub fn super_token(self) -> Option<Token<'t>> {
        self.name_ref().and_then(|it| it.super_token())
    }

    pub fn kind(self) -> Option<PathSegmentKind<'t>> {
        if let Some(name) = self.name_ref() {
            let kind = name.token_kind();
            return Some(if kind == SyntaxKind::SELF_TYPE_KW {
                PathSegmentKind::SelfTypeKw
            } else if kind == SyntaxKind::SELF_KW {
                PathSegmentKind::SelfKw
            } else if kind == SyntaxKind::SUPER_KW {
                PathSegmentKind::SuperKw
            } else if kind == SyntaxKind::CRATE_KW {
                PathSegmentKind::CrateKw
            } else {
                PathSegmentKind::Name(name)
            });
        }
        // In <T as Trait> only the second type must be a path.
        let anchor = self.type_anchor()?;
        let mut types = anchor.syntax().children().filter(|n| ast::Type::can_cast(n.kind()));
        let type_ref = types.next().and_then(ast::Type::cast);
        let trait_ref = types.next().and_then(ast::PathType::cast);
        Some(PathSegmentKind::Type { type_ref, trait_ref })
    }

    // [#15778](https://github.com/rust-lang/rust-analyzer/issues/15778)
    pub fn qualifying_trait(self) -> Option<ast::PathType<'t>> {
        let mut path_types = support::children(self.type_anchor()?.syntax);
        let first = path_types.next()?;
        path_types.next().or(Some(first))
    }
}

impl<'t> ast::Path<'t> {
    pub fn parent_path(self) -> Option<ast::Path<'t>> {
        self.syntax.parent().and_then(ast::Path::cast)
    }

    pub fn as_single_segment(self) -> Option<ast::PathSegment<'t>> {
        match self.qualifier() {
            Some(_) => None,
            None => self.segment(),
        }
    }

    pub fn as_single_name_ref(self) -> Option<ast::NameRef<'t>> {
        self.as_single_segment()?.name_ref()
    }

    pub fn first_qualifier_or_self(self) -> ast::Path<'t> {
        self.first_qualifier().unwrap_or(self)
    }

    pub fn first_qualifier(self) -> Option<ast::Path<'t>> {
        successors(self.qualifier(), |p| p.qualifier()).last()
    }

    pub fn first_segment(self) -> Option<ast::PathSegment<'t>> {
        self.first_qualifier_or_self().segment()
    }

    pub fn segments(self) -> impl Iterator<Item = ast::PathSegment<'t>> + Clone {
        let path_range = self.syntax.text_range();
        successors(self.first_segment(), move |p| {
            ast::Path::cast(p.syntax.parent()?)?.parent_path().and_then(|p| {
                if path_range.contains_range(p.syntax.text_range()) { p.segment() } else { None }
            })
        })
    }

    pub fn qualifiers(self) -> impl Iterator<Item = ast::Path<'t>> + Clone {
        successors(self.qualifier(), |p| p.qualifier())
    }

    pub fn top_path(self) -> ast::Path<'t> {
        let mut this = self;
        while let Some(path) = this.parent_path() {
            this = path;
        }
        this
    }
}

impl<'t> ast::Use<'t> {
    pub fn is_simple_glob(self) -> bool {
        self.use_tree().map_or(false, |use_tree| {
            use_tree.use_tree_list().is_none() && use_tree.star_token().is_some()
        })
    }
}

impl<'t> ast::UseTree<'t> {
    pub fn is_simple_path(self) -> bool {
        self.use_tree_list().is_none() && self.star_token().is_none()
    }

    pub fn parent_use_tree_list(self) -> Option<ast::UseTreeList<'t>> {
        self.syntax.parent().and_then(ast::UseTreeList::cast)
    }

    pub fn top_use_tree(self) -> ast::UseTree<'t> {
        let mut this = self;
        while let Some(use_tree_list) = this.parent_use_tree_list() {
            let Some(parent) = use_tree_list.syntax.parent().and_then(ast::UseTree::cast) else {
                break;
            };
            this = parent;
        }
        this
    }
}

impl<'t> ast::UseTreeList<'t> {
    /// Returns the expected ancestor kind on malformed or detached syntax.
    pub fn parent_use_tree(self) -> Result<ast::UseTree<'t>, SyntaxKind> {
        self.syntax
            .parent()
            .and_then(ast::UseTree::cast)
            .ok_or(SyntaxKind::USE_TREE)
    }

    pub fn has_inner_comment(self) -> bool {
        self.syntax
            .children_with_tokens()
            .filter_map(|it| it.into_token())
            .any(|it| ast::Comment::can_cast(it.kind()))
    }

    pub fn comma(self) -> impl Iterator<Item = Token<'t>> {
        self.syntax
            .children_with_tokens()
            .filter_map(|it| it.into_token().filter(|it| it.kind() == SyntaxKind::COMMA))
    }
}

impl<'t> ast::Impl<'t> {
    pub fn self_ty(self) -> Option<ast::Type<'t>> {
        self.target().1
    }

    pub fn trait_(self) -> Option<ast::Type<'t>> {
        self.target().0
    }

    fn target(self) -> (Option<ast::Type<'t>>, Option<ast::Type<'t>>) {
        let mut types = support::children::<ast::Type<'t>>(self.syntax).peekable();
        let for_kw = self.for_token();
        let trait_ = types.next_if(|trait_| {
            for_kw.map_or(false, |for_kw| {
                trait_.syntax().text_range().start() < for_kw.text_range().start()
            })
        });
        let self_ty = types.next();
        (trait_, self_ty)
    }

    pub fn for_trait_name_ref(name_ref: ast::NameRef<'t>) -> Option<ast::Impl<'t>> {
        let this = name_ref.syntax.ancestors().find_map(ast::Impl::cast)?;
        if this.trait_()?.syntax().text_range().start() == name_ref.syntax.text_range().start() {
            Some(this)
        } else {
            None
        }
    }
}

impl<'t> ast::WherePred<'t> {
    /// The block of a `where const { COND }` predicate (blaze's `#![feature(blaze_comptime)]`):
    /// such a predicate has no type, lifetime or bounds, only the `const` block.
    #[inline]
    pub fn const_condition(self) -> Option<ast::BlockExpr<'t>> {
        support::child(self.syntax)
    }
}

impl<'t> ast::Trait<'t> {
    /// The `const` of `const trait Tr`, which the parser keeps as a modifier of the item.
    #[inline]
    pub fn const_token(self) -> Option<Token<'t>> {
        support::token(self.syntax, SyntaxKind::CONST_KW)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StructKind<'t> {
    Record(ast::RecordFieldList<'t>),
    Tuple(ast::TupleFieldList<'t>),
    Unit,
}

impl<'t> StructKind<'t> {
    fn from_node(node: Node<'t>) -> StructKind<'t> {
        if let Some(nfdl) = support::child::<ast::RecordFieldList<'t>>(node) {
            StructKind::Record(nfdl)
        } else if let Some(pfl) = support::child::<ast::TupleFieldList<'t>>(node) {
            StructKind::Tuple(pfl)
        } else {
            StructKind::Unit
        }
    }
}

impl<'t> ast::Struct<'t> {
    pub fn kind(self) -> StructKind<'t> {
        StructKind::from_node(self.syntax)
    }
}

impl<'t> ast::Union<'t> {
    pub fn kind(self) -> StructKind<'t> {
        StructKind::from_node(self.syntax)
    }
}

impl<'t> ast::RecordExprField<'t> {
    pub fn for_field_name(field_name: ast::NameRef<'t>) -> Option<ast::RecordExprField<'t>> {
        let candidate = Self::for_name_ref(field_name)?;
        if candidate.field_name() == Some(field_name) { Some(candidate) } else { None }
    }

    pub fn for_name_ref(name_ref: ast::NameRef<'t>) -> Option<ast::RecordExprField<'t>> {
        let syn = name_ref.syntax;
        syn.parent()
            .and_then(ast::RecordExprField::cast)
            .or_else(|| syn.ancestors().nth(4).and_then(ast::RecordExprField::cast))
    }

    /// Deals with field init shorthand
    pub fn field_name(self) -> Option<ast::NameRef<'t>> {
        if let Some(name_ref) = self.name_ref() {
            return Some(name_ref);
        }
        let ast::Expr::PathExpr(expr) = self.expr()? else { return None };
        expr.path()?.as_single_name_ref()
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum NameLike<'t> {
    NameRef(ast::NameRef<'t>),
    Name(ast::Name<'t>),
    Lifetime(ast::Lifetime<'t>),
}

impl<'t> NameLike<'t> {
    pub fn as_name_ref(self) -> Option<ast::NameRef<'t>> {
        match self {
            NameLike::NameRef(name_ref) => Some(name_ref),
            NameLike::Name(_) | NameLike::Lifetime(_) => None,
        }
    }

    pub fn as_lifetime(self) -> Option<ast::Lifetime<'t>> {
        match self {
            NameLike::Lifetime(lifetime) => Some(lifetime),
            NameLike::Name(_) | NameLike::NameRef(_) => None,
        }
    }

    pub fn text(self) -> &'t str {
        match self {
            NameLike::NameRef(name_ref) => name_ref.text(),
            NameLike::Name(name) => name.text(),
            NameLike::Lifetime(lifetime) => lifetime.text(),
        }
    }
}

impl<'t> AstNode<'t> for NameLike<'t> {
    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(kind, SyntaxKind::NAME | SyntaxKind::NAME_REF | SyntaxKind::LIFETIME)
    }

    #[inline]
    fn cast(syntax: Node<'t>) -> Option<Self> {
        let kind = syntax.kind();
        if kind == SyntaxKind::NAME {
            return Some(Self::Name(ast::Name { syntax }));
        }
        if kind == SyntaxKind::NAME_REF {
            return Some(Self::NameRef(ast::NameRef { syntax }));
        }
        if kind == SyntaxKind::LIFETIME {
            return Some(Self::Lifetime(ast::Lifetime { syntax }));
        }
        None
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        match self {
            Self::Name(it) => it.syntax(),
            Self::NameRef(it) => it.syntax(),
            Self::Lifetime(it) => it.syntax(),
        }
    }
}

impl<'t> From<ast::NameRef<'t>> for NameLike<'t> {
    fn from(it: ast::NameRef<'t>) -> Self {
        NameLike::NameRef(it)
    }
}

impl<'t> From<ast::Name<'t>> for NameLike<'t> {
    fn from(it: ast::Name<'t>) -> Self {
        NameLike::Name(it)
    }
}

impl<'t> From<ast::Lifetime<'t>> for NameLike<'t> {
    fn from(it: ast::Lifetime<'t>) -> Self {
        NameLike::Lifetime(it)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum NameOrNameRef<'t> {
    Name(ast::Name<'t>),
    NameRef(ast::NameRef<'t>),
}

impl core::fmt::Display for NameOrNameRef<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            NameOrNameRef::Name(it) => core::fmt::Display::fmt(it, f),
            NameOrNameRef::NameRef(it) => core::fmt::Display::fmt(it, f),
        }
    }
}

impl<'t> AstNode<'t> for NameOrNameRef<'t> {
    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(kind, SyntaxKind::NAME | SyntaxKind::NAME_REF)
    }

    #[inline]
    fn cast(syntax: Node<'t>) -> Option<Self> {
        let kind = syntax.kind();
        if kind == SyntaxKind::NAME {
            return Some(Self::Name(ast::Name { syntax }));
        }
        if kind == SyntaxKind::NAME_REF {
            return Some(Self::NameRef(ast::NameRef { syntax }));
        }
        None
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        match self {
            Self::Name(it) => it.syntax(),
            Self::NameRef(it) => it.syntax(),
        }
    }
}

impl<'t> NameOrNameRef<'t> {
    pub fn text(self) -> &'t str {
        match self {
            NameOrNameRef::Name(name) => name.text(),
            NameOrNameRef::NameRef(name_ref) => name_ref.text(),
        }
    }
}

impl<'t> ast::RecordPatField<'t> {
    pub fn for_field_name_ref(field_name: ast::NameRef<'t>) -> Option<ast::RecordPatField<'t>> {
        let candidate = field_name.syntax.parent().and_then(ast::RecordPatField::cast)?;
        match candidate.field_name()? {
            NameOrNameRef::NameRef(name_ref) if name_ref == field_name => Some(candidate),
            NameOrNameRef::Name(_) | NameOrNameRef::NameRef(_) => None,
        }
    }

    pub fn for_field_name(field_name: ast::Name<'t>) -> Option<ast::RecordPatField<'t>> {
        let candidate = field_name.syntax.ancestors().nth(2).and_then(ast::RecordPatField::cast)?;
        match candidate.field_name()? {
            NameOrNameRef::Name(name) if name == field_name => Some(candidate),
            NameOrNameRef::Name(_) | NameOrNameRef::NameRef(_) => None,
        }
    }

    /// Returns the expected ancestor kind on malformed or detached syntax.
    pub fn parent_record_pat(self) -> Result<ast::RecordPat<'t>, SyntaxKind> {
        self.syntax
            .ancestors()
            .find_map(ast::RecordPat::cast)
            .ok_or(SyntaxKind::RECORD_PAT)
    }

    /// Deals with field init shorthand
    pub fn field_name(self) -> Option<NameOrNameRef<'t>> {
        if let Some(name_ref) = self.name_ref() {
            return Some(NameOrNameRef::NameRef(name_ref));
        }
        let pat = match self.pat()? {
            ast::Pat::BoxPat(box_pat) => box_pat.pat()?,
            pat => pat,
        };
        let ast::Pat::IdentPat(ident) = pat else { return None };
        Some(NameOrNameRef::Name(ident.name()?))
    }
}

impl<'t> ast::Variant<'t> {
    /// Returns the expected ancestor kind on malformed or detached syntax.
    pub fn parent_enum(self) -> Result<ast::Enum<'t>, SyntaxKind> {
        self.syntax
            .parent()
            .and_then(|it| it.parent())
            .and_then(ast::Enum::cast)
            .ok_or(SyntaxKind::ENUM)
    }

    pub fn kind(self) -> StructKind<'t> {
        StructKind::from_node(self.syntax)
    }
}

impl<'t> ast::Item<'t> {
    pub fn generic_param_list(self) -> Option<ast::GenericParamList<'t>> {
        ast::AnyHasGenericParams::cast(self.syntax())?.generic_param_list()
    }
}

impl<'t> ast::Type<'t> {
    pub fn generic_arg_list(self) -> Option<ast::GenericArgList<'t>> {
        if let ast::Type::PathType(path_type) = self {
            path_type.path()?.segment()?.generic_arg_list()
        } else {
            None
        }
    }

    pub fn needs_angles_in_path(self) -> bool {
        !matches!(self, ast::Type::PathType(_)) || self.generic_arg_list().is_some()
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FieldKind<'t> {
    Name(ast::NameRef<'t>),
    Index(Token<'t>),
}

impl<'t> ast::FieldExpr<'t> {
    pub fn index_token(self) -> Option<Token<'t>> {
        self.syntax
            .children_with_tokens()
            // FIXME: Accepting floats here to reject them in validation later
            .find(|c| c.kind() == SyntaxKind::INT_NUMBER || c.kind() == SyntaxKind::FLOAT_NUMBER)
            .and_then(NodeOrToken::into_token)
    }

    pub fn field_access(self) -> Option<FieldKind<'t>> {
        match self.name_ref() {
            Some(nr) => Some(FieldKind::Name(nr)),
            None => self.index_token().map(FieldKind::Index),
        }
    }
}

/// The patterns of a slice pattern around its rest pattern: `prefix`, then the `slice` (the
/// first pattern that is or binds a `..`), then `suffix`, each read off the tree as it is
/// iterated.
#[derive(Clone)]
pub struct SlicePatComponents<'t> {
    pub prefix: iter::Take<AstChildren<'t, ast::Pat<'t>>>,
    pub slice: Option<ast::Pat<'t>>,
    pub suffix: AstChildren<'t, ast::Pat<'t>>,
}

impl<'t> ast::SlicePat<'t> {
    pub fn components(self) -> SlicePatComponents<'t> {
        let (prefix, slice, suffix) = split_slice_pats(
            self.pats(), |p| p.syntax().kind(), |p| support::child(p.syntax()),
        );
        SlicePatComponents { prefix, slice, suffix }
    }
}

impl<'t> ast::IdentPat<'t> {
    pub fn is_simple_ident(self) -> bool {
        self.at_token().is_none()
            && self.mut_token().is_none()
            && self.ref_token().is_none()
            && self.pat().is_none()
    }
}

impl<'t> ast::SelfParam<'t> {
    pub fn kind(self) -> SelfParamKind {
        if self.amp_token().is_some() {
            if self.mut_token().is_some() { SelfParamKind::MutRef } else { SelfParamKind::Ref }
        } else {
            SelfParamKind::Owned
        }
    }

    /// `#![blaze::views]`'s view, `&self.{a, b}`: the fields written, or `None` for a receiver
    /// written without one.
    pub fn view_fields(self) -> Option<AstChildren<'t, ast::NameRef<'t>>> {
        support::token(self.syntax, SyntaxKind::DOT)?;
        Some(support::children(self.syntax))
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum TypeBoundKind<'t> {
    /// Trait
    PathType(Option<ast::ForBinder<'t>>, ast::PathType<'t>),
    /// use
    Use(ast::UseBoundGenericArgs<'t>),
    /// 'a
    Lifetime(ast::Lifetime<'t>),
}

impl<'t> ast::TypeBound<'t> {
    pub fn kind(self) -> Option<TypeBoundKind<'t>> {
        if let Some(path_type) = support::child::<ast::PathType<'t>>(self.syntax) {
            Some(TypeBoundKind::PathType(self.for_binder(), path_type))
        } else if let Some(for_binder) = support::child::<ast::ForType<'t>>(self.syntax) {
            let Some(ast::Type::PathType(path_type)) = for_binder.ty() else { return None };
            Some(TypeBoundKind::PathType(for_binder.for_binder(), path_type))
        } else if let Some(args) = self.use_bound_generic_args() {
            Some(TypeBoundKind::Use(args))
        } else {
            self.lifetime().map(TypeBoundKind::Lifetime)
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum TypeOrConstParam<'t> {
    Type(ast::TypeParam<'t>),
    Const(ast::ConstParam<'t>),
}

impl<'t> From<TypeOrConstParam<'t>> for ast::GenericParam<'t> {
    fn from(value: TypeOrConstParam<'t>) -> Self {
        match value {
            TypeOrConstParam::Type(it) => ast::GenericParam::TypeParam(it),
            TypeOrConstParam::Const(it) => ast::GenericParam::ConstParam(it),
        }
    }
}

impl<'t> TypeOrConstParam<'t> {
    pub fn name(self) -> Option<ast::Name<'t>> {
        match self {
            TypeOrConstParam::Type(x) => x.name(),
            TypeOrConstParam::Const(x) => x.name(),
        }
    }
}

impl<'t> AstNode<'t> for TypeOrConstParam<'t> {
    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(kind, SyntaxKind::TYPE_PARAM | SyntaxKind::CONST_PARAM)
    }

    #[inline]
    fn cast(syntax: Node<'t>) -> Option<Self> {
        let kind = syntax.kind();
        if kind == SyntaxKind::TYPE_PARAM {
            return Some(Self::Type(ast::TypeParam { syntax }));
        }
        if kind == SyntaxKind::CONST_PARAM {
            return Some(Self::Const(ast::ConstParam { syntax }));
        }
        None
    }

    #[inline]
    fn syntax(&self) -> Node<'t> {
        match self {
            Self::Type(it) => it.syntax(),
            Self::Const(it) => it.syntax(),
        }
    }
}

impl<'t> HasAttrs<'t> for TypeOrConstParam<'t> {}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VisibilityKind<'t> {
    In(ast::Path<'t>),
    PubCrate,
    PubSuper,
    PubSelf,
    Pub,
}

impl<'t> ast::Visibility<'t> {
    pub fn kind(self) -> VisibilityKind<'t> {
        match self.visibility_inner() {
            Some(inner) => inner.kind(),
            None => VisibilityKind::Pub,
        }
    }
}

impl<'t> ast::VisibilityInner<'t> {
    pub fn kind(self) -> VisibilityKind<'t> {
        let Some(path) = self.path() else { return VisibilityKind::Pub };
        match path.as_single_segment().filter(|it| it.coloncolon_token().is_none()) {
            Some(it) if it.crate_token().is_some() => VisibilityKind::PubCrate,
            Some(it) if it.super_token().is_some() => VisibilityKind::PubSuper,
            Some(it) if it.self_token().is_some() => VisibilityKind::PubSelf,
            Some(_) | None => VisibilityKind::In(path),
        }
    }
}

impl<'t> ast::LifetimeParam<'t> {
    pub fn lifetime_bounds(self) -> impl Iterator<Item = Token<'t>> {
        self.type_bound_list()
            .into_iter()
            .flat_map(|it| it.bounds())
            .filter_map(|it| it.lifetime()?.lifetime_ident_token())
    }
}

impl<'t> ast::Module<'t> {
    /// Returns the parent ast::Module, this is different than the semantic parent in that this only
    /// considers parent declarations in the AST
    pub fn parent(self) -> Option<ast::Module<'t>> {
        self.syntax.ancestors().nth(2).and_then(ast::Module::cast)
    }
}

impl<'t> RangeItem<'t> for ast::RangePat<'t> {
    type Bound = ast::Pat<'t>;

    fn start(&self) -> Option<Self::Bound> {
        self.syntax().children_with_tokens()
            .take_while(|it| range_pat_op(it.kind()).is_none())
            .find_map(|it| ast::Pat::cast(it.into_node()?))
    }

    fn end(&self) -> Option<Self::Bound> {
        self.syntax().children_with_tokens()
            .skip_while(|it| range_pat_op(it.kind()).is_none())
            .find_map(|it| ast::Pat::cast(it.into_node()?))
    }

    fn op_token(&self) -> Option<Token<'t>> {
        self.syntax().children_with_tokens()
            .find_map(|it| it.into_token().filter(|token| range_pat_op(token.kind()).is_some()))
    }

    fn op_kind(&self) -> Option<RangeOp> {
        range_pat_op(self.op_token()?.kind())
    }
}

impl<'t> ast::TokenTree<'t> {
    pub fn token_trees_and_tokens(
        self,
    ) -> impl Iterator<Item = NodeOrToken<ast::TokenTree<'t>, Token<'t>>> {
        self.syntax.children_with_tokens().filter_map(|not| match not {
            NodeOrToken::Node(node) => ast::TokenTree::cast(node).map(NodeOrToken::Node),
            NodeOrToken::Token(t) => Some(NodeOrToken::Token(t)),
        })
    }

    pub fn left_delimiter_token(self) -> Option<Token<'t>> {
        self.syntax
            .first_child_or_token()?
            .into_token()
            .filter(|it| matches!(it.kind(), SyntaxKind::L_CURLY | SyntaxKind::L_PAREN | SyntaxKind::L_BRACK))
    }

    pub fn right_delimiter_token(self) -> Option<Token<'t>> {
        self.syntax
            .last_child_or_token()?
            .into_token()
            .filter(|it| matches!(it.kind(), SyntaxKind::R_CURLY | SyntaxKind::R_PAREN | SyntaxKind::R_BRACK))
    }

    pub fn parent_meta(self) -> Option<ast::Meta<'t>> {
        self.syntax.parent().and_then(ast::Meta::cast)
    }
}

impl<'t> ast::GenericArgList<'t> {
    pub fn lifetime_args(self) -> impl Iterator<Item = ast::LifetimeArg<'t>> {
        self.generic_args().filter_map(|arg| match arg {
            ast::GenericArg::LifetimeArg(it) => Some(it),
            ast::GenericArg::AssocTypeArg(_) | ast::GenericArg::ConstArg(_)
            | ast::GenericArg::TypeArg(_) => None,
        })
    }
}

impl<'t> ast::GenericParamList<'t> {
    pub fn lifetime_params(self) -> impl Iterator<Item = ast::LifetimeParam<'t>> {
        self.generic_params().filter_map(|param| match param {
            ast::GenericParam::LifetimeParam(it) => Some(it),
            ast::GenericParam::TypeParam(_) | ast::GenericParam::ConstParam(_) => None,
        })
    }

    pub fn type_or_const_params(self) -> AstChildren<'t, TypeOrConstParam<'t>> {
        support::children(self.syntax)
    }
}

impl<'t> ast::ArgList<'t> {
    /// Comma separated args, argument may be empty
    pub fn args_maybe_empty(self) -> impl Iterator<Item = Option<ast::Expr<'t>>> {
        // (Expr? ','?)*
        let mut after_arg = false;
        self.syntax.children_with_tokens().filter_map(move |it| {
            if into_comma(it).is_some() {
                if core::mem::take(&mut after_arg) { None } else { Some(None) }
            } else {
                let Some(arg) = ast::CallArg::cast(it.into_node()?) else {
                    return Some(None);
                };
                after_arg = true;
                Some(match arg {
                    ast::CallArg::Positional(expr) => Some(expr),
                    ast::CallArg::Named(field) => field.expr(),
                })
            }
        })
    }
}

impl<'t> ast::ForExpr<'t> {
    pub fn iterable(self) -> Option<ast::Expr<'t>> {
        block_head::<ast::Expr<'t>>(support::children::<ast::Expr<'t>>(self.syntax), |expr| {
            matches!(expr, ast::Expr::BlockExpr(_))
        })
    }
}

impl<'t> HasLoopBody<'t> for ast::ForExpr<'t> {
    fn loop_body(&self) -> Option<ast::BlockExpr<'t>> {
        second_or_first::<ast::BlockExpr<'t>>(support::children::<ast::BlockExpr<'t>>(self.syntax))
    }
}

impl<'t> ast::WhileExpr<'t> {
    pub fn condition(self) -> Option<ast::Expr<'t>> {
        block_head::<ast::Expr<'t>>(support::children::<ast::Expr<'t>>(self.syntax), |expr| {
            matches!(expr, ast::Expr::BlockExpr(_))
        })
    }
}

impl<'t> HasLoopBody<'t> for ast::WhileExpr<'t> {
    fn loop_body(&self) -> Option<ast::BlockExpr<'t>> {
        second_or_first::<ast::BlockExpr<'t>>(support::children::<ast::BlockExpr<'t>>(self.syntax))
    }
}

impl<'t> ast::MatchGuard<'t> {
    pub fn condition(self) -> Option<ast::Expr<'t>> {
        support::child(self.syntax)
    }
}

impl<'t> ast::MatchArm<'t> {
    /// Returns the expected ancestor kind on malformed or detached syntax.
    pub fn parent_match(self) -> Result<ast::MatchExpr<'t>, SyntaxKind> {
        self.syntax
            .parent()
            .and_then(|it| it.parent())
            .and_then(ast::MatchExpr::cast)
            .ok_or(SyntaxKind::MATCH_EXPR)
    }
}

impl<'t> From<ast::Item<'t>> for ast::AnyHasAttrs<'t> {
    fn from(node: ast::Item<'t>) -> Self {
        Self::new(node)
    }
}

impl<'t> From<ast::AssocItem<'t>> for ast::AnyHasAttrs<'t> {
    fn from(node: ast::AssocItem<'t>) -> Self {
        Self::new(node)
    }
}

impl<'t> ast::OrPat<'t> {
    pub fn leading_pipe(self) -> Option<Token<'t>> {
        self.syntax
            .children_with_tokens()
            .find(|it| !it.kind().is_trivia())
            .and_then(NodeOrToken::into_token)
            .filter(|it| it.kind() == SyntaxKind::PIPE)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CfgAtomKey<'t> {
    True,
    False,
    Ident(Token<'t>),
}

impl<'t> ast::CfgAtom<'t> {
    pub fn key(self) -> Option<CfgAtomKey<'t>> {
        if self.true_token().is_some() {
            Some(CfgAtomKey::True)
        } else if self.false_token().is_some() {
            Some(CfgAtomKey::False)
        } else {
            self.ident_token().map(CfgAtomKey::Ident)
        }
    }
}

/// An iterator over the elements in an [`ast::TokenTree`].
///
/// Does not yield trivia or the delimiters.
#[derive(Clone)]
pub struct TokenTreeChildren<'t> {
    iter: ChildrenWithTokens<'t>,
}

impl<'t> TokenTreeChildren<'t> {
    #[inline]
    pub fn new(tt: ast::TokenTree<'t>) -> Self {
        let mut iter = tt.syntax.children_with_tokens();
        iter.next(); // Bump the opening delimiter.
        Self { iter }
    }
}

impl<'t> Iterator for TokenTreeChildren<'t> {
    type Item = NodeOrToken<ast::TokenTree<'t>, Token<'t>>;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        token_tree_next(&mut self.iter, ast::TokenTree::cast, |token| token.kind())
    }
}
