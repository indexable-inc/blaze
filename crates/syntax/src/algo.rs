//! Collection of assorted algorithms for syntax trees.

use crate::{
    AstNode, Direction, NodeOrToken, SyntaxElement, SyntaxKind, SyntaxNode, SyntaxToken, TextRange,
    TextSize,
};

/// Returns ancestors of the node at the offset, sorted by length. This should
/// do the right thing at an edge, e.g. when searching for expressions at `{
/// $0foo }` we will get the name reference instead of the whole block, which
/// we would get if we just did `find_token_at_offset(...).flat_map(|t|
/// t.parent().ancestors())`.
pub fn ancestors_at_offset(
    node: &SyntaxNode,
    offset: TextSize,
) -> impl Iterator<Item = SyntaxNode> {
    let mut tokens = if node.text_range().contains_inclusive(offset) {
        node.token_at_offset(offset)
    } else {
        crate::TokenAtOffset::None
    };
    // An offset touches at most two leaves. Merge their parent chains, left first on ties.
    let mut left = tokens.next().and_then(|token| token.parent());
    let mut right = tokens.next().and_then(|token| token.parent());
    core::iter::from_fn(move || {
        let head = match (&left, &right) {
            (None, None) => return None,
            (None, Some(_)) => &mut right,
            (Some(_), None) => &mut left,
            (Some(l), Some(r)) => {
                if r.text_range().len() < l.text_range().len() { &mut right } else { &mut left }
            }
        };
        let next = head.take()?;
        *head = next.parent();
        Some(next)
    })
}

#[test]
fn adjacent_items_give_two_ordered_ancestor_chains() {
    let parse = crate::SourceFile::parse("struct A;struct B;", crate::Edition::CURRENT);
    let root = parse.syntax_node();
    let mut ancestors = ancestors_at_offset(&root, TextSize::new(9));
    for expected in ["struct A;", "struct B;"] {
        let Some(node) = ancestors.next() else { panic!("missing ancestor for {expected}") };
        assert_eq!(node.text().to_string(), expected);
    }
    assert_eq!(ancestors.next().as_ref(), Some(&root));
    assert_eq!(ancestors.next().as_ref(), Some(&root));
    assert!(ancestors.next().is_none());
}

/// Finds a node of specific Ast type at offset. Note that this is slightly
/// imprecise: if the cursor is strictly between two nodes of the desired type,
/// as in
///
/// ```ignore
/// struct Foo {}|struct Bar;
/// ```
///
/// then the shorter node will be silently preferred.
pub fn find_node_at_offset<N: AstNode>(syntax: &SyntaxNode, offset: TextSize) -> Option<N> {
    ancestors_at_offset(syntax, offset).find_map(N::cast)
}

pub fn find_node_at_range<N: AstNode>(syntax: &SyntaxNode, range: TextRange) -> Option<N> {
    if !syntax.text_range().contains_range(range) {
        return None;
    }
    syntax.covering_element(range).ancestors().find_map(N::cast)
}

/// Skip to next non `trivia` token
pub fn skip_trivia_token(token: SyntaxToken, direction: Direction) -> Option<SyntaxToken> {
    skip_tokens(token, direction, SyntaxKind::is_trivia)
}
/// Skip to next non `whitespace` token
pub fn skip_whitespace_token(token: SyntaxToken, direction: Direction) -> Option<SyntaxToken> {
    skip_tokens(token, direction, |kind| kind == SyntaxKind::WHITESPACE)
}

fn skip_tokens(
    mut token: SyntaxToken,
    direction: Direction,
    skip: impl Fn(SyntaxKind) -> bool,
) -> Option<SyntaxToken> {
    while skip(token.kind()) {
        token = match direction {
            Direction::Next => token.next_token()?,
            Direction::Prev => token.prev_token()?,
        }
    }
    Some(token)
}

/// Finds the first sibling in the given direction which is not `trivia`
pub fn non_trivia_sibling(element: SyntaxElement, direction: Direction) -> Option<SyntaxElement> {
    return match element {
        NodeOrToken::Node(node) => node.siblings_with_tokens(direction).skip(1).find(not_trivia),
        NodeOrToken::Token(token) => token.siblings_with_tokens(direction).skip(1).find(not_trivia),
    };

    fn not_trivia(element: &SyntaxElement) -> bool {
        match element {
            NodeOrToken::Node(_) => true,
            NodeOrToken::Token(token) => !token.kind().is_trivia(),
        }
    }
}

pub fn least_common_ancestor(u: &SyntaxNode, v: &SyntaxNode) -> Option<SyntaxNode> {
    if u == v {
        return Some(u.clone());
    }

    let u_depth = u.ancestors().count();
    let v_depth = v.ancestors().count();
    let keep = u_depth.min(v_depth);

    let u_candidates = u.ancestors().skip(u_depth - keep);
    let v_candidates = v.ancestors().skip(v_depth - keep);
    let (res, _) = u_candidates.zip(v_candidates).find(|(x, y)| x == y)?;
    Some(res)
}

pub fn neighbor<T: AstNode>(me: &T, direction: Direction) -> Option<T> {
    me.syntax().siblings(direction).skip(1).find_map(T::cast)
}

pub fn has_errors(node: &SyntaxNode) -> bool {
    node.children().any(|it| it.kind() == SyntaxKind::ERROR)
}

pub fn previous_non_trivia_token(e: impl Into<SyntaxElement>) -> Option<SyntaxToken> {
    let token = match e.into() {
        SyntaxElement::Node(n) => n.first_token()?,
        SyntaxElement::Token(t) => t,
    }
    .prev_token()?;
    skip_trivia_token(token, Direction::Prev)
}

pub fn next_non_trivia_token(e: impl Into<SyntaxElement>) -> Option<SyntaxToken> {
    let token = match e.into() {
        SyntaxElement::Node(n) => n.last_token()?,
        SyntaxElement::Token(t) => t,
    }
    .next_token()?;
    skip_trivia_token(token, Direction::Next)
}
