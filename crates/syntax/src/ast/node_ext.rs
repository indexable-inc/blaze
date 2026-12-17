//! Various extension methods to ast Nodes, which are hard to code-generate.
//! Extensions for various expressions live in a sibling `expr_extensions` module.
//!
//! These methods should only do simple, shallow tasks related to the syntax of the node itself.

use core::{fmt, iter::successors};

use parser::SyntaxKind;
use syntax_tree::TextSize;

use crate::ast::token_ext::marked_comment_contents;
use crate::{
    NodeOrToken, SmolStr, SyntaxElement, SyntaxElementChildren, SyntaxToken,
    ast::{
        self, AnyComment, AstNode, AstToken, CommentShape, HasAttrs, HasGenericArgs,
        HasGenericParams, HasName, HasTypeBounds, SyntaxNode, support,
    },
};

use super::{GenericParam, RangeItem, RangeOp};

/// Direct child holding inner attributes. Functions and source files are handled separately.
pub(crate) fn inner_attr_list(kind: SyntaxKind) -> Option<SyntaxKind> {
    use SyntaxKind::{
        ASSOC_ITEM_LIST, BLOCK_EXPR, EXTERN_BLOCK, EXTERN_ITEM_LIST, IMPL, ITEM_LIST,
        MATCH_ARM_LIST, MATCH_EXPR, MODULE, STMT_LIST, TRAIT,
    };
    if kind == EXTERN_BLOCK {
        Some(EXTERN_ITEM_LIST)
    } else if kind == MATCH_EXPR {
        Some(MATCH_ARM_LIST)
    } else if matches!(kind, IMPL | TRAIT) {
        Some(ASSOC_ITEM_LIST)
    } else if kind == MODULE {
        Some(ITEM_LIST)
    } else if kind == BLOCK_EXPR {
        Some(STMT_LIST)
    } else {
        None
    }
}

impl ast::Lifetime {
    pub fn text(&self) -> &str {
        node_text(self.syntax())
    }
}

impl ast::Name {
    pub fn text(&self) -> &str {
        // An interpolated item name such as set_{f.name} spans several tokens.
        node_text(self.syntax())
    }
}

impl ast::NameRef {
    pub fn text(&self) -> &str {
        node_text(self.syntax())
    }

    pub fn as_tuple_field(&self) -> Option<usize> {
        self.text().parse().ok()
    }

    pub fn token_kind(&self) -> SyntaxKind {
        self.syntax().first_token().map_or(SyntaxKind::ERROR, |it| it.kind())
    }
}

fn node_text(node: &SyntaxNode) -> &str {
    let Some(text) = node
        .flat()
        .and_then(|(tree, at)| tree.range(at).checked_slice(tree.text()))
    else {
        panic!("a node must span a valid UTF-8 slice of its tree's source");
    };
    text
}

fn into_comma(it: NodeOrToken<SyntaxNode, SyntaxToken>) -> Option<SyntaxToken> {
    let token = match it {
        NodeOrToken::Token(it) => it,
        NodeOrToken::Node(node) if node.kind() == SyntaxKind::ERROR => node.first_token()?,
        NodeOrToken::Node(_) => return None,
    };
    (token.kind() == SyntaxKind::COMMA).then_some(token)
}

impl ast::Abi {
    pub fn abi_string(&self) -> Option<ast::String> {
        support::token(&self.syntax, SyntaxKind::STRING).and_then(ast::String::cast)
    }
}

impl ast::HasModuleItem for ast::StmtList {}

impl ast::Fn {
    /// Whether an outline (`SourceFile::parse_outline`) left the body unparsed: a lazy node,
    /// whose part is parsed the first time a cursor walks into it (or was already). Never parses.
    pub fn body_is_lazy(&self) -> bool {
        let Some(body) = self.body() else { return false };
        body.syntax().flat().map_or(false, |(tree, at)| tree.is_lazy(at))
    }
}

impl ast::BlockExpr {
    // FIXME: remove all these methods, they belong to ast::StmtList
    pub fn statements(&self) -> impl Iterator<Item = ast::Stmt> {
        self.stmt_list().into_iter().flat_map(|it| it.statements())
    }
    pub fn tail_expr(&self) -> Option<ast::Expr> {
        self.stmt_list()?.tail_expr()
    }
    /// Block expressions accept outer and inner attributes, but only when they are the outer
    /// expression of an expression statement or the final expression of another block expression.
    pub fn may_carry_attributes(&self) -> bool {
        matches!(
            self.syntax().parent().map(|it| it.kind()),
            Some(SyntaxKind::STMT_LIST | SyntaxKind::EXPR_STMT)
        )
    }
}

#[derive(Debug, PartialEq, Eq, Clone)]
pub enum Macro {
    MacroRules(ast::MacroRules),
    MacroDef(ast::MacroDef),
}

impl From<ast::MacroRules> for Macro {
    fn from(it: ast::MacroRules) -> Self {
        Macro::MacroRules(it)
    }
}

impl From<ast::MacroDef> for Macro {
    fn from(it: ast::MacroDef) -> Self {
        Macro::MacroDef(it)
    }
}

impl AstNode for Macro {
    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(kind, SyntaxKind::MACRO_RULES | SyntaxKind::MACRO_DEF)
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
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
    fn syntax(&self) -> &SyntaxNode {
        match self {
            Self::MacroRules(it) => it.syntax(),
            Self::MacroDef(it) => it.syntax(),
        }
    }
}

impl HasName for Macro {
    fn name(&self) -> Option<ast::Name> {
        match self {
            Macro::MacroRules(mac) => mac.name(),
            Macro::MacroDef(mac) => mac.name(),
        }
    }
}

impl HasAttrs for Macro {}

#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub enum AttrKind {
    Inner,
    Outer,
}

impl AttrKind {
    #[inline]
    pub(crate) fn from_inner(inner: bool) -> Self {
        if inner { Self::Inner } else { Self::Outer }
    }

    /// Returns `true` if the attr_kind is [`Inner`](Self::Inner).
    pub fn is_inner(&self) -> bool {
        matches!(self, Self::Inner)
    }

    /// Returns `true` if the attr_kind is [`Outer`](Self::Outer).
    pub fn is_outer(&self) -> bool {
        matches!(self, Self::Outer)
    }
}

// The parser uses an explicit stack and accepts arbitrarily nested unsafe(...).
#[inline]
pub(crate) fn meta_path<M, P>(
    mut meta: M,
    kind: impl Fn(&M) -> SyntaxKind,
    nested: impl Fn(&M) -> Option<M>,
    path: impl Fn(&M) -> Option<P>,
) -> Option<P> {
    while kind(&meta) == SyntaxKind::UNSAFE_META {
        meta = nested(&meta)?;
    }
    if matches!(kind(&meta), SyntaxKind::CFG_ATTR_META | SyntaxKind::CFG_META) {
        return None;
    }
    path(&meta)
}

impl ast::Meta {
    pub fn as_simple_atom(&self) -> Option<SmolStr> {
        Some(self.as_simple_path()?.as_single_name_ref()?.text().into())
    }

    pub fn as_simple_call(&self) -> Option<(SmolStr, ast::TokenTree)> {
        let ast::Meta::TokenTreeMeta(meta) = self else { return None };
        Some((meta.path()?.as_single_name_ref()?.text().into(), meta.token_tree()?))
    }

    pub fn as_simple_path(&self) -> Option<ast::Path> {
        let ast::Meta::PathMeta(meta) = self else { return None };
        meta.path()
    }

    pub fn simple_name(&self) -> Option<SmolStr> {
        match self {
            ast::Meta::CfgAttrMeta(_) => Some(SmolStr::new_static("cfg_attr")),
            ast::Meta::CfgMeta(_) => Some(SmolStr::new_static("cfg")),
            ast::Meta::KeyValueMeta(_) | ast::Meta::PathMeta(_)
            | ast::Meta::TokenTreeMeta(_) | ast::Meta::UnsafeMeta(_) => {
                let path = self.path()?;
                match (path.segment(), path.qualifier()) {
                    (Some(segment), None) => Some(segment.syntax().first_token()?.text().into()),
                    (None, _) | (Some(_), Some(_)) => None,
                }
            }
        }
    }

    pub fn path(&self) -> Option<ast::Path> {
        meta_path(
            self.clone(),
            |m| m.syntax().kind(),
            |m| support::child(m.syntax()),
            |m| support::child(m.syntax()),
        )
    }

    /// Includes `cfg_attr()` inner metas (without considering the predicate).
    pub fn skip_cfg_attrs(self) -> impl Iterator<Item = ast::Meta> {
        let mut walk = self.syntax().preorder();
        core::iter::from_fn(move || {
            while let Some(event) = walk.next() {
                let crate::WalkEvent::Enter(node) = event else { continue };
                if node.kind() == SyntaxKind::CFG_ATTR_META {
                    continue;
                }
                walk.skip_subtree();
                if let Some(meta) = ast::Meta::cast(node) {
                    return Some(meta);
                }
            }
            None
        })
    }

    /// FIXME: Calling this is almost always incorrect, as `cfg_attr` can contains multiple `Meta`s.
    pub fn parent_attr(&self) -> Option<ast::Attr> {
        self.syntax().ancestors().find_map(ast::Attr::cast)
    }
}

impl ast::Attr {
    pub fn as_simple_atom(&self) -> Option<SmolStr> {
        self.meta().and_then(|meta| meta.as_simple_atom())
    }

    pub fn as_simple_call(&self) -> Option<(SmolStr, ast::TokenTree)> {
        self.meta().and_then(|meta| meta.as_simple_call())
    }

    pub fn as_simple_path(&self) -> Option<ast::Path> {
        self.meta().and_then(|meta| meta.as_simple_path())
    }

    pub fn simple_name(&self) -> Option<SmolStr> {
        self.meta().and_then(|meta| meta.simple_name())
    }

    pub fn path(&self) -> Option<ast::Path> {
        self.meta().and_then(|meta| meta.path())
    }

    pub fn kind(&self) -> AttrKind {
        AttrKind::from_inner(self.excl_token().is_some())
    }

    /// Includes `cfg_attr()` inner metas (without considering the predicate).
    pub fn skip_cfg_attrs(&self) -> Vec<ast::Meta> {
        self.meta().into_iter().flat_map(ast::Meta::skip_cfg_attrs).collect()
    }
}

impl ast::DocComment {
    // `///` or `/**` or `//!` or `/*!`, all are 3 chars.
    pub const PREFIX_LEN: TextSize = TextSize::new(3);

    pub fn kind(&self) -> AttrKind {
        AttrKind::from_inner(self.inner_doc_comment_token().is_some())
    }

    /// Reports the malformed document comment if its token is missing.
    pub fn token(&self) -> Result<AnyComment, SyntaxKind> {
        self.syntax
            .first_token()
            .and_then(ast::AnyComment::cast)
            .ok_or(SyntaxKind::DOC_COMMENT)
    }

    pub fn shape(&self) -> CommentShape {
        CommentShape::from_text(self.text_with_markers())
    }

    /// Returns the text with the `/**...*/` or `/*!...*/` or `///...` or `//!...` markers.
    pub fn text_with_markers(&self) -> &str {
        node_text(&self.syntax)
    }

    /// Returns the textual content of a doc comment node as a single string with prefix and suffix removed.
    /// Raw: a block's CR LFs keep their CRs; its value, each break one LF, is
    /// `parser::line_break::doc_comment_value`'s.
    pub fn text(&self) -> &str {
        marked_comment_contents(self.text_with_markers(), Self::PREFIX_LEN.into(), || {
            self.syntax
                .first_token()
                .and_then(|it| it.next_token())
                .map_or(false, |it| it.text().starts_with('\n'))
        })
    }
}

impl ast::AnyAttr {
    pub fn kind(&self) -> AttrKind {
        match self {
            ast::AnyAttr::Attr(it) => it.kind(),
            ast::AnyAttr::DocComment(it) => it.kind(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PathSegmentKind {
    Name(ast::NameRef),
    Type { type_ref: Option<ast::Type>, trait_ref: Option<ast::PathType> },
    SelfTypeKw,
    SelfKw,
    SuperKw,
    CrateKw,
}

impl ast::PathSegment {
    /// Returns the expected ancestor kind on malformed or detached syntax.
    pub fn parent_path(&self) -> Result<ast::Path, SyntaxKind> {
        self.syntax()
            .parent()
            .and_then(ast::Path::cast)
            .ok_or(SyntaxKind::PATH)
    }

    pub fn crate_token(&self) -> Option<SyntaxToken> {
        self.name_ref().and_then(|it| it.crate_token())
    }

    pub fn self_token(&self) -> Option<SyntaxToken> {
        self.name_ref().and_then(|it| it.self_token())
    }

    pub fn self_type_token(&self) -> Option<SyntaxToken> {
        self.name_ref().and_then(|it| it.Self_token())
    }

    pub fn super_token(&self) -> Option<SyntaxToken> {
        self.name_ref().and_then(|it| it.super_token())
    }

    pub fn kind(&self) -> Option<PathSegmentKind> {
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
}

impl ast::Path {
    pub fn parent_path(&self) -> Option<ast::Path> {
        self.syntax().parent().and_then(ast::Path::cast)
    }

    pub fn as_single_segment(&self) -> Option<ast::PathSegment> {
        match self.qualifier() {
            Some(_) => None,
            None => self.segment(),
        }
    }

    pub fn as_single_name_ref(&self) -> Option<ast::NameRef> {
        self.as_single_segment()?.name_ref()
    }

    pub fn first_qualifier_or_self(&self) -> ast::Path {
        self.first_qualifier().unwrap_or_else(|| self.clone())
    }

    pub fn first_qualifier(&self) -> Option<ast::Path> {
        successors(self.qualifier(), ast::Path::qualifier).last()
    }

    pub fn first_segment(&self) -> Option<ast::PathSegment> {
        self.first_qualifier_or_self().segment()
    }

    pub fn segments(&self) -> impl Iterator<Item = ast::PathSegment> + Clone {
        let path_range = self.syntax().text_range();
        successors(self.first_segment(), move |p| {
            ast::Path::cast(p.syntax().parent()?)?.parent_path().and_then(|p| {
                if path_range.contains_range(p.syntax().text_range()) { p.segment() } else { None }
            })
        })
    }

    pub fn qualifiers(&self) -> impl Iterator<Item = ast::Path> + Clone {
        successors(self.qualifier(), |p| p.qualifier())
    }

    pub fn top_path(&self) -> ast::Path {
        let mut this = self.clone();
        while let Some(path) = this.parent_path() {
            this = path;
        }
        this
    }
}

impl ast::Use {
    pub fn is_simple_glob(&self) -> bool {
        self.use_tree().map_or(false, |use_tree| {
            use_tree.use_tree_list().is_none() && use_tree.star_token().is_some()
        })
    }
}

impl ast::UseTree {
    pub fn is_simple_path(&self) -> bool {
        self.use_tree_list().is_none() && self.star_token().is_none()
    }

    pub fn parent_use_tree_list(&self) -> Option<ast::UseTreeList> {
        self.syntax().parent().and_then(ast::UseTreeList::cast)
    }

    pub fn top_use_tree(&self) -> ast::UseTree {
        let mut this = self.clone();
        while let Some(use_tree_list) = this.parent_use_tree_list() {
            let Some(parent) = use_tree_list.syntax().parent().and_then(ast::UseTree::cast) else {
                break;
            };
            this = parent;
        }
        this
    }
}

impl ast::UseTreeList {
    /// Returns the expected ancestor kind on malformed or detached syntax.
    pub fn parent_use_tree(&self) -> Result<ast::UseTree, SyntaxKind> {
        self.syntax()
            .parent()
            .and_then(ast::UseTree::cast)
            .ok_or(SyntaxKind::USE_TREE)
    }

    pub fn has_inner_comment(&self) -> bool {
        self.syntax()
            .children_with_tokens()
            .filter_map(|it| it.into_token())
            .find_map(ast::Comment::cast)
            .is_some()
    }

    pub fn comma(&self) -> impl Iterator<Item = SyntaxToken> {
        self.syntax()
            .children_with_tokens()
            .filter_map(|it| it.into_token().filter(|it| it.kind() == SyntaxKind::COMMA))
    }
}

impl ast::Impl {
    pub fn self_ty(&self) -> Option<ast::Type> {
        self.target().1
    }

    pub fn trait_(&self) -> Option<ast::Type> {
        self.target().0
    }

    fn target(&self) -> (Option<ast::Type>, Option<ast::Type>) {
        let mut types = support::children(self.syntax()).peekable();
        let for_kw = self.for_token();
        let trait_ = types.next_if(|trait_: &ast::Type| {
            for_kw.map_or(false, |for_kw| {
                trait_.syntax().text_range().start() < for_kw.text_range().start()
            })
        });
        let self_ty = types.next();
        (trait_, self_ty)
    }

    pub fn for_trait_name_ref(name_ref: &ast::NameRef) -> Option<ast::Impl> {
        let this = name_ref.syntax().ancestors().find_map(ast::Impl::cast)?;
        if this.trait_()?.syntax().text_range().start() == name_ref.syntax().text_range().start() {
            Some(this)
        } else {
            None
        }
    }
}

impl ast::Trait {
    /// The `const` of `const trait Tr`, which the parser keeps as a modifier of the item.
    pub fn const_token(&self) -> Option<SyntaxToken> {
        support::token(self.syntax(), SyntaxKind::CONST_KW)
    }
}

// [#15778](https://github.com/rust-lang/rust-analyzer/issues/15778)
impl ast::PathSegment {
    pub fn qualifying_trait(&self) -> Option<ast::PathType> {
        let mut path_types = support::children(self.type_anchor()?.syntax());
        let first = path_types.next()?;
        path_types.next().or(Some(first))
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StructKind {
    Record(ast::RecordFieldList),
    Tuple(ast::TupleFieldList),
    Unit,
}

impl StructKind {
    fn from_node<N: AstNode>(node: &N) -> StructKind {
        if let Some(nfdl) = support::child::<ast::RecordFieldList>(node.syntax()) {
            StructKind::Record(nfdl)
        } else if let Some(pfl) = support::child::<ast::TupleFieldList>(node.syntax()) {
            StructKind::Tuple(pfl)
        } else {
            StructKind::Unit
        }
    }
}

impl ast::Struct {
    pub fn kind(&self) -> StructKind {
        StructKind::from_node(self)
    }
}

impl ast::Union {
    pub fn kind(&self) -> StructKind {
        StructKind::from_node(self)
    }
}

impl ast::RecordField {
    /// The `..` token of a structural record spread or open row-polymorphism tail (`..R`).
    pub fn dotdot_token(&self) -> Option<SyntaxToken> {
        support::token(&self.syntax, SyntaxKind::DOT2)
    }

    /// Returns `true` iff this `RecordField` is a row tail / spread (`..R` with no field name).
    pub fn is_row_tail(&self) -> bool {
        self.name().is_none() && self.dotdot_token().is_some()
    }
}

impl ast::RecordExprField {
    pub fn for_field_name(field_name: &ast::NameRef) -> Option<ast::RecordExprField> {
        let candidate = Self::for_name_ref(field_name)?;
        if candidate.field_name().as_ref() == Some(field_name) { Some(candidate) } else { None }
    }

    pub fn for_name_ref(name_ref: &ast::NameRef) -> Option<ast::RecordExprField> {
        let syn = name_ref.syntax();
        syn.parent()
            .and_then(ast::RecordExprField::cast)
            .or_else(|| syn.ancestors().nth(4).and_then(ast::RecordExprField::cast))
    }

    /// Deals with field init shorthand
    pub fn field_name(&self) -> Option<ast::NameRef> {
        if let Some(name_ref) = self.name_ref() {
            return Some(name_ref);
        }
        let ast::Expr::PathExpr(expr) = self.expr()? else { return None };
        expr.path()?.as_single_name_ref()
    }
}

#[derive(Debug, Clone)]
pub enum NameLike {
    NameRef(ast::NameRef),
    Name(ast::Name),
    Lifetime(ast::Lifetime),
}

impl NameLike {
    pub fn as_name_ref(&self) -> Option<&ast::NameRef> {
        match self {
            NameLike::NameRef(name_ref) => Some(name_ref),
            NameLike::Name(_) | NameLike::Lifetime(_) => None,
        }
    }
    pub fn as_lifetime(&self) -> Option<&ast::Lifetime> {
        match self {
            NameLike::Lifetime(lifetime) => Some(lifetime),
            NameLike::Name(_) | NameLike::NameRef(_) => None,
        }
    }
    pub fn text(&self) -> &str {
        match self {
            NameLike::NameRef(name_ref) => name_ref.text(),
            NameLike::Name(name) => name.text(),
            NameLike::Lifetime(lifetime) => lifetime.text(),
        }
    }
}

impl ast::AstNode for NameLike {
    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(kind, SyntaxKind::NAME | SyntaxKind::NAME_REF | SyntaxKind::LIFETIME)
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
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
    fn syntax(&self) -> &SyntaxNode {
        match self {
            Self::Name(it) => it.syntax(),
            Self::NameRef(it) => it.syntax(),
            Self::Lifetime(it) => it.syntax(),
        }
    }
}

const _: () = {
    use ast::{Lifetime, Name, NameRef};
    blaze_own::enum_from!(NameLike { NameRef(NameRef), Name(Name), Lifetime(Lifetime) });
};

#[derive(Debug, Clone, PartialEq)]
pub enum NameOrNameRef {
    Name(ast::Name),
    NameRef(ast::NameRef),
}

impl fmt::Display for NameOrNameRef {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            NameOrNameRef::Name(it) => fmt::Display::fmt(it, f),
            NameOrNameRef::NameRef(it) => fmt::Display::fmt(it, f),
        }
    }
}

impl ast::AstNode for NameOrNameRef {
    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(kind, SyntaxKind::NAME | SyntaxKind::NAME_REF)
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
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
    fn syntax(&self) -> &SyntaxNode {
        match self {
            Self::Name(it) => it.syntax(),
            Self::NameRef(it) => it.syntax(),
        }
    }
}

impl NameOrNameRef {
    pub fn text(&self) -> &str {
        match self {
            NameOrNameRef::Name(name) => name.text(),
            NameOrNameRef::NameRef(name_ref) => name_ref.text(),
        }
    }
}

impl ast::RecordPatField {
    pub fn for_field_name_ref(field_name: &ast::NameRef) -> Option<ast::RecordPatField> {
        let candidate = field_name.syntax().parent().and_then(ast::RecordPatField::cast)?;
        match candidate.field_name()? {
            NameOrNameRef::NameRef(name_ref) if name_ref == *field_name => Some(candidate),
            NameOrNameRef::Name(_) | NameOrNameRef::NameRef(_) => None,
        }
    }

    pub fn for_field_name(field_name: &ast::Name) -> Option<ast::RecordPatField> {
        let candidate =
            field_name.syntax().ancestors().nth(2).and_then(ast::RecordPatField::cast)?;
        match candidate.field_name()? {
            NameOrNameRef::Name(name) if name == *field_name => Some(candidate),
            NameOrNameRef::Name(_) | NameOrNameRef::NameRef(_) => None,
        }
    }

    /// Returns the expected ancestor kind on malformed or detached syntax.
    pub fn parent_record_pat(&self) -> Result<ast::RecordPat, SyntaxKind> {
        self.syntax().ancestors().find_map(ast::RecordPat::cast).ok_or(SyntaxKind::RECORD_PAT)
    }

    /// Deals with field init shorthand
    pub fn field_name(&self) -> Option<NameOrNameRef> {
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

impl ast::Variant {
    /// Returns the expected ancestor kind on malformed or detached syntax.
    pub fn parent_enum(&self) -> Result<ast::Enum, SyntaxKind> {
        self.syntax()
            .parent()
            .and_then(|it| it.parent())
            .and_then(ast::Enum::cast)
            .ok_or(SyntaxKind::ENUM)
    }
    pub fn kind(&self) -> StructKind {
        StructKind::from_node(self)
    }
}

impl ast::Item {
    pub fn generic_param_list(&self) -> Option<ast::GenericParamList> {
        ast::AnyHasGenericParams::cast(self.syntax().clone())?.generic_param_list()
    }
}

impl ast::Type {
    pub fn generic_arg_list(&self) -> Option<ast::GenericArgList> {
        if let ast::Type::PathType(path_type) = self {
            path_type.path()?.segment()?.generic_arg_list()
        } else {
            None
        }
    }

    pub fn needs_angles_in_path(&self) -> bool {
        !matches!(self, ast::Type::PathType(_)) || self.generic_arg_list().is_some()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FieldKind {
    Name(ast::NameRef),
    Index(SyntaxToken),
}

impl ast::FieldExpr {
    pub fn index_token(&self) -> Option<SyntaxToken> {
        self.syntax
            .children_with_tokens()
            // FIXME: Accepting floats here to reject them in validation later
            .find(|c| c.kind() == SyntaxKind::INT_NUMBER || c.kind() == SyntaxKind::FLOAT_NUMBER)
            .as_ref()
            .and_then(SyntaxElement::as_token)
            .cloned()
    }

    pub fn field_access(&self) -> Option<FieldKind> {
        match self.name_ref() {
            Some(nr) => Some(FieldKind::Name(nr)),
            None => self.index_token().map(FieldKind::Index),
        }
    }
}

pub struct SlicePatComponents {
    pub prefix: core::iter::Take<ast::AstChildren<ast::Pat>>,
    pub slice: Option<ast::Pat>,
    pub suffix: ast::AstChildren<ast::Pat>,
}

// A slice rest can be bound, and either form can sit under one reference.
#[inline]
fn is_slice_prefix<P>(
    pat: &P,
    kind: impl Fn(&P) -> SyntaxKind,
    child: impl Fn(&P) -> Option<P>,
) -> bool {
    let inner;
    let pat = if kind(pat) == SyntaxKind::REF_PAT {
        let Some(nested) = child(pat) else { return true };
        inner = nested;
        &inner
    } else {
        pat
    };
    kind(pat) != SyntaxKind::REST_PAT
        && !(kind(pat) == SyntaxKind::IDENT_PAT
            && child(pat).as_ref().map(kind) == Some(SyntaxKind::REST_PAT))
}

pub(crate) fn split_slice_pats<P, I: Iterator<Item = P> + Clone>(
    mut pats: I,
    kind: impl Fn(&P) -> SyntaxKind,
    child: impl Fn(&P) -> Option<P>,
) -> (core::iter::Take<I>, Option<P>, I) {
    let prefix = pats.clone();
    let mut len = 0;
    let rest = pats.find(|p| {
        let before_rest = is_slice_prefix(p, &kind, &child);
        len += usize::from(before_rest);
        !before_rest
    });
    (prefix.take(len), rest, pats)
}

impl ast::SlicePat {
    pub fn components(&self) -> SlicePatComponents {
        let (prefix, slice, suffix) = split_slice_pats(
            self.pats(), |p| p.syntax().kind(), |p| support::child(p.syntax()),
        );
        SlicePatComponents { prefix, slice, suffix }
    }
}

impl ast::IdentPat {
    pub fn is_simple_ident(&self) -> bool {
        self.at_token().is_none()
            && self.mut_token().is_none()
            && self.ref_token().is_none()
            && self.pat().is_none()
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum SelfParamKind {
    /// self
    Owned,
    /// &self
    Ref,
    /// &mut self
    MutRef,
}

impl ast::SelfParam {
    pub fn kind(&self) -> SelfParamKind {
        if self.amp_token().is_some() {
            if self.mut_token().is_some() { SelfParamKind::MutRef } else { SelfParamKind::Ref }
        } else {
            SelfParamKind::Owned
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum TypeBoundKind {
    /// Trait
    PathType(Option<ast::ForBinder>, ast::PathType),
    /// use
    Use(ast::UseBoundGenericArgs),
    /// 'a
    Lifetime(ast::Lifetime),
}

impl ast::TypeBound {
    pub fn kind(&self) -> Option<TypeBoundKind> {
        if let Some(path_type) = support::children(self.syntax()).next() {
            Some(TypeBoundKind::PathType(self.for_binder(), path_type))
        } else if let Some(for_binder) = support::children::<ast::ForType>(&self.syntax).next() {
            let Some(ast::Type::PathType(path_type)) = for_binder.ty() else { return None };
            Some(TypeBoundKind::PathType(for_binder.for_binder(), path_type))
        } else if let Some(args) = self.use_bound_generic_args() {
            Some(TypeBoundKind::Use(args))
        } else {
            self.lifetime().map(TypeBoundKind::Lifetime)
        }
    }
}

#[derive(Debug, Clone)]
pub enum TypeOrConstParam {
    Type(ast::TypeParam),
    Const(ast::ConstParam),
}

impl From<TypeOrConstParam> for GenericParam {
    fn from(value: TypeOrConstParam) -> Self {
        match value {
            TypeOrConstParam::Type(it) => GenericParam::TypeParam(it),
            TypeOrConstParam::Const(it) => GenericParam::ConstParam(it),
        }
    }
}

impl TypeOrConstParam {
    pub fn name(&self) -> Option<ast::Name> {
        match self {
            TypeOrConstParam::Type(x) => x.name(),
            TypeOrConstParam::Const(x) => x.name(),
        }
    }
}

impl AstNode for TypeOrConstParam {
    #[inline]
    fn can_cast(kind: SyntaxKind) -> bool {
        matches!(kind, SyntaxKind::TYPE_PARAM | SyntaxKind::CONST_PARAM)
    }

    #[inline]
    fn cast(syntax: SyntaxNode) -> Option<Self> {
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
    fn syntax(&self) -> &SyntaxNode {
        match self {
            Self::Type(it) => it.syntax(),
            Self::Const(it) => it.syntax(),
        }
    }
}

impl HasAttrs for TypeOrConstParam {}

pub enum VisibilityKind {
    In(ast::Path),
    PubCrate,
    PubSuper,
    PubSelf,
    Pub,
}

impl ast::Visibility {
    pub fn kind(&self) -> VisibilityKind {
        match self.visibility_inner() {
            Some(inner) => inner.kind(),
            None => VisibilityKind::Pub,
        }
    }
}

impl ast::VisibilityInner {
    pub fn kind(&self) -> VisibilityKind {
        let Some(path) = self.path() else { return VisibilityKind::Pub };
        match path.as_single_segment().filter(|it| it.coloncolon_token().is_none()) {
            Some(it) if it.crate_token().is_some() => VisibilityKind::PubCrate,
            Some(it) if it.super_token().is_some() => VisibilityKind::PubSuper,
            Some(it) if it.self_token().is_some() => VisibilityKind::PubSelf,
            Some(_) | None => VisibilityKind::In(path),
        }
    }
}

impl ast::LifetimeParam {
    pub fn lifetime_bounds(&self) -> impl Iterator<Item = SyntaxToken> {
        self.type_bound_list()
            .into_iter()
            .flat_map(|it| it.bounds())
            .filter_map(|it| it.lifetime()?.lifetime_ident_token())
    }
}

impl ast::Module {
    /// Returns the parent ast::Module, this is different than the semantic parent in that this only
    /// considers parent declarations in the AST
    pub fn parent(&self) -> Option<ast::Module> {
        self.syntax().ancestors().nth(2).and_then(ast::Module::cast)
    }
}

// A range pattern accepts the historical inclusive `...` as well as `..=`.
pub(crate) fn range_pat_op(kind: SyntaxKind) -> Option<RangeOp> {
    if kind == SyntaxKind::DOT2 {
        Some(RangeOp::Exclusive)
    } else if matches!(kind, SyntaxKind::DOT2EQ | SyntaxKind::DOT3) {
        Some(RangeOp::Inclusive)
    } else {
        None
    }
}

impl RangeItem for ast::RangePat {
    type Bound = ast::Pat;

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

    fn op_token(&self) -> Option<SyntaxToken> {
        self.syntax().children_with_tokens()
            .find_map(|it| it.into_token().filter(|token| range_pat_op(token.kind()).is_some()))
    }

    fn op_kind(&self) -> Option<RangeOp> {
        range_pat_op(self.op_token()?.kind())
    }
}

impl ast::TokenTree {
    pub fn token_trees_and_tokens(
        &self,
    ) -> impl Iterator<Item = NodeOrToken<ast::TokenTree, SyntaxToken>> {
        self.syntax().children_with_tokens().filter_map(|not| match not {
            NodeOrToken::Node(node) => ast::TokenTree::cast(node).map(NodeOrToken::Node),
            NodeOrToken::Token(t) => Some(NodeOrToken::Token(t)),
        })
    }

    pub fn left_delimiter_token(&self) -> Option<SyntaxToken> {
        self.syntax()
            .first_child_or_token()?
            .into_token()
            .filter(|it| matches!(it.kind(), SyntaxKind::L_CURLY | SyntaxKind::L_PAREN | SyntaxKind::L_BRACK))
    }

    pub fn right_delimiter_token(&self) -> Option<SyntaxToken> {
        self.syntax()
            .last_child_or_token()?
            .into_token()
            .filter(|it| matches!(it.kind(), SyntaxKind::R_CURLY | SyntaxKind::R_PAREN | SyntaxKind::R_BRACK))
    }

    pub fn parent_meta(&self) -> Option<ast::Meta> {
        self.syntax().parent().and_then(ast::Meta::cast)
    }
}

impl ast::GenericArgList {
    pub fn lifetime_args(&self) -> impl Iterator<Item = ast::LifetimeArg> {
        self.generic_args().filter_map(|arg| match arg {
            ast::GenericArg::LifetimeArg(it) => Some(it),
            ast::GenericArg::AssocTypeArg(_) | ast::GenericArg::ConstArg(_)
            | ast::GenericArg::TypeArg(_) => None,
        })
    }
}

impl ast::GenericParamList {
    pub fn lifetime_params(&self) -> impl Iterator<Item = ast::LifetimeParam> {
        self.generic_params().filter_map(|param| match param {
            ast::GenericParam::LifetimeParam(it) => Some(it),
            ast::GenericParam::TypeParam(_) | ast::GenericParam::ConstParam(_) => None,
        })
    }
    pub fn type_or_const_params(&self) -> ast::AstChildren<TypeOrConstParam> {
        support::children(self.syntax())
    }
}

impl ast::ArgList {
    /// Comma separated args, argument may be empty
    pub fn args_maybe_empty(&self) -> impl Iterator<Item = Option<ast::Expr>> {
        // (Expr? ','?)*
        let mut after_arg = false;
        self.syntax().children_with_tokens().filter_map(move |it| {
            if into_comma(it.clone()).is_some() {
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

// A lone block in an if, while or for is the body, with the condition or iterable missing.
pub(crate) fn block_head<E>(
    mut exprs: impl Iterator<Item = E>,
    is_block: impl FnOnce(&E) -> bool,
) -> Option<E> {
    let first = exprs.next()?;
    if is_block(&first) {
        exprs.next()?;
    }
    Some(first)
}

// A loop body or macro body can follow an optional block or token tree of the same kind.
pub(crate) fn second_or_first<N>(mut children: impl Iterator<Item = N>) -> Option<N> {
    let first = children.next();
    children.next().or(first)
}

impl ast::ForExpr {
    pub fn iterable(&self) -> Option<ast::Expr> {
        block_head::<ast::Expr>(support::children::<ast::Expr>(self.syntax()), |expr| {
            matches!(expr, ast::Expr::BlockExpr(_))
        })
    }
}

impl ast::HasLoopBody for ast::ForExpr {
    fn loop_body(&self) -> Option<ast::BlockExpr> {
        second_or_first::<ast::BlockExpr>(support::children::<ast::BlockExpr>(self.syntax()))
    }
}

impl ast::WhileExpr {
    pub fn condition(&self) -> Option<ast::Expr> {
        block_head::<ast::Expr>(support::children::<ast::Expr>(self.syntax()), |expr| {
            matches!(expr, ast::Expr::BlockExpr(_))
        })
    }
}

impl ast::HasLoopBody for ast::WhileExpr {
    fn loop_body(&self) -> Option<ast::BlockExpr> {
        second_or_first::<ast::BlockExpr>(support::children::<ast::BlockExpr>(self.syntax()))
    }
}

impl ast::MatchGuard {
    pub fn condition(&self) -> Option<ast::Expr> {
        support::child(&self.syntax)
    }
}

impl ast::MatchArm {
    /// Returns the expected ancestor kind on malformed or detached syntax.
    pub fn parent_match(&self) -> Result<ast::MatchExpr, SyntaxKind> {
        self.syntax()
            .parent()
            .and_then(|it| it.parent())
            .and_then(ast::MatchExpr::cast)
            .ok_or(SyntaxKind::MATCH_EXPR)
    }
}

impl From<ast::Item> for ast::AnyHasAttrs {
    fn from(node: ast::Item) -> Self {
        Self::new(node)
    }
}

impl From<ast::AssocItem> for ast::AnyHasAttrs {
    fn from(node: ast::AssocItem) -> Self {
        Self::new(node)
    }
}

impl ast::OrPat {
    pub fn leading_pipe(&self) -> Option<SyntaxToken> {
        self.syntax
            .children_with_tokens()
            .find(|it| !it.kind().is_trivia())
            .and_then(NodeOrToken::into_token)
            .filter(|it| it.kind() == SyntaxKind::PIPE)
    }
}

#[derive(Debug, Clone)]
pub enum CfgAtomKey {
    True,
    False,
    Ident(SyntaxToken),
}

impl ast::CfgAtom {
    pub fn key(&self) -> Option<CfgAtomKey> {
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
pub struct TokenTreeChildren {
    iter: SyntaxElementChildren,
}

impl TokenTreeChildren {
    #[inline]
    pub fn new(tt: &ast::TokenTree) -> Self {
        let mut iter = tt.syntax.children_with_tokens();
        iter.next(); // Bump the opening delimiter.
        Self { iter }
    }
}

#[inline]
pub(crate) fn token_tree_next<N, T, Tree>(
    iter: &mut impl Iterator<Item = NodeOrToken<N, T>>,
    cast: impl Fn(N) -> Option<Tree>,
    kind: impl Fn(&T) -> SyntaxKind,
) -> Option<NodeOrToken<Tree, T>> {
    iter.find_map(|item| match item {
        NodeOrToken::Node(node) => cast(node).map(NodeOrToken::Node),
        NodeOrToken::Token(token) => (!matches!(
            kind(&token),
            SyntaxKind::WHITESPACE | SyntaxKind::COMMENT | SyntaxKind::R_PAREN | SyntaxKind::R_BRACK | SyntaxKind::R_CURLY
        ))
        .then_some(NodeOrToken::Token(token)),
    })
}

impl Iterator for TokenTreeChildren {
    type Item = NodeOrToken<ast::TokenTree, SyntaxToken>;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        token_tree_next(&mut self.iter, ast::TokenTree::cast, |token| token.kind())
    }
}
