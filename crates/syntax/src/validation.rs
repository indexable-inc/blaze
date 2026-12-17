//! This module implements syntax validation that the parser doesn't handle.
//!
//! A failed validation emits a diagnostic.

mod block;

use parser::unescape::{EscapeError, Mode, check_for_errors};
use syntax_tree::Direction;

use crate::{
    SyntaxError,
    SyntaxKind::{BLOCK_EXPR, CONST, FN, INT_NUMBER, TYPE_ALIAS},
    T, TextRange, TextSize, WalkEvent, match_ast,
    view::{
        self as ast, AstNode, HasAttrs as _, HasVisibility as _, IsString as _, LiteralKind, Node,
        RangeItem as _, Token,
    },
};

pub(crate) fn validate(root: Node<'_>, errors: &mut Vec<SyntaxError>) {
    let _p = blaze_trace::info_span!(target: "blaze", "parser::validate").entered();
    // FIXME:
    // * Add validation of doc comments are being attached to nodes

    let mut chains = Vec::new();
    let mut prefixes = Vec::new();
    for node in root.descendants() {
        validate_node(node, errors, &mut chains, &mut prefixes);
    }
}

/// [`validate`] for an outline: `lazies` are its lazy nodes, by range and number in preorder.
/// A lazy node and what is in it are validated when `body` says so, which first adds the
/// body's parser errors; `body` is asked before anything walks into the node.
pub(crate) fn validate_outline(
    root: Node<'_>,
    lazies: &[(TextRange, u32)],
    mut body: impl FnMut(u32, &mut Vec<SyntaxError>) -> bool,
    errors: &mut Vec<SyntaxError>,
) {
    let _p = blaze_trace::info_span!(target: "blaze", "parser::validate_outline").entered();
    let mut lazies = lazies.iter().peekable();
    let mut chains = Vec::new();
    let mut prefixes = Vec::new();
    let mut preorder = root.preorder();
    while let Some(event) = preorder.next() {
        let WalkEvent::Enter(node) = event else { continue };
        if let Some(&&(range, at)) = lazies.peek() {
            if node.kind() == BLOCK_EXPR && node.text_range() == range {
                lazies.next();
                preorder.skip_subtree();
                if body(at, errors) {
                    validate(node, errors);
                }
                continue;
            }
        }
        validate_node(node, errors, &mut chains, &mut prefixes);
    }
}

/// Dispatch only the kinds with a check. Each checked type is a single kind.
fn validate_node<'t>(
    node: Node<'t>,
    errors: &mut Vec<SyntaxError>,
    chains: &mut Vec<(Node<'t>, bool)>,
    prefixes: &mut Vec<(Node<'t>, bool)>,
) {
    use crate::SyntaxKind as K;
    macro_rules! dispatch {
        ($($kind:ident => $ty:ident($it:ident) => $res:expr,)*) => {
            let kind = node.kind();
            $(if kind == K::$kind {
                debug_assert_eq!(<ast::$ty<'_> as AstNode<'_>>::kind(), K::$kind);
                let $it = ast::$ty::cast(node).expect("the kind casts");
                $res;
                return;
            })*
        };
    }
    dispatch! {
        LITERAL => Literal(it) => validate_literal(it, errors),
        CONST => Const(it) => validate_const(it, errors),
        BLOCK_EXPR => BlockExpr(it) => block::validate_block_expr(it, errors),
        FIELD_EXPR => FieldExpr(it) => validate_numeric_name(it.name_ref(), errors),
        RECORD_EXPR_FIELD => RecordExprField(it) => validate_numeric_name(it.name_ref(), errors),
        VISIBILITY => Visibility(it) => validate_visibility(it, errors),
        RANGE_EXPR => RangeExpr(it) => validate_range_expr(it, errors),
        PATH_SEGMENT => PathSegment(it) => validate_path_keywords(it, errors, prefixes),
        REF_TYPE => RefType(it) => validate_object_bounds(it.ty(), errors),
        PTR_TYPE => PtrType(it) => validate_object_bounds(it.ty(), errors),
        FN_PTR_TYPE => FnPtrType(it) => validate_object_bounds(it.ret_type().and_then(|ret| ret.ty()), errors),
        MACRO_RULES => MacroRules(it) => validate_macro_rules(it, errors),
        LET_EXPR => LetExpr(it) => validate_let_expr(it, errors, chains),
        DYN_TRAIT_TYPE => DynTraitType(it) => errors.extend(validate_trait_object_ty(it)),
        IMPL_TRAIT_TYPE => ImplTraitType(it) => errors.extend(validate_impl_object_ty(it)),
    }
}

fn rustc_unescape_error_to_string(err: &EscapeError) -> (&'static str, bool) {
    use EscapeError as EE;

    #[rustfmt::skip]
    let err_message = match err {
        EE::ZeroChars => {
            "Literal must not be empty"
        }
        EE::MoreThanOneChar => {
            "Literal must be one character long"
        }
        EE::LoneSlash => {
            "Character must be escaped: `\\`"
        }
        EE::InvalidEscape => {
            "Invalid escape"
        }
        EE::BareCarriageReturn | EE::BareCarriageReturnInRawString => {
            "Character must be escaped: `\r`"
        }
        EE::EscapeOnlyChar => {
            "Escape character `\\` must be escaped itself"
        }
        EE::TooShortHexEscape => {
            "ASCII hex escape code must have exactly two digits"
        }
        EE::InvalidCharInHexEscape => {
            "ASCII hex escape code must contain only hex characters"
        }
        EE::OutOfRangeHexEscape => {
            "ASCII hex escape code must be at most 0x7F"
        }
        EE::NoBraceInUnicodeEscape => {
            "Missing `{` to begin the unicode escape"
        }
        EE::InvalidCharInUnicodeEscape => {
            "Unicode escape must contain only hex characters and underscores"
        }
        EE::EmptyUnicodeEscape => {
            "Unicode escape must not be empty"
        }
        EE::UnclosedUnicodeEscape => {
            "Missing `}` to terminate the unicode escape"
        }
        EE::LeadingUnderscoreUnicodeEscape => {
            "Unicode escape code must not begin with an underscore"
        }
        EE::OverlongUnicodeEscape => {
            "Unicode escape code must have at most 6 digits"
        }
        EE::LoneSurrogateUnicodeEscape => {
            "Unicode escape code must not be a surrogate"
        }
        EE::OutOfRangeUnicodeEscape => {
            "Unicode escape code must be at most 0x10FFFF"
        }
        EE::UnicodeEscapeInByte => {
            "Byte literals must not contain unicode escapes"
        }
        EE::NonAsciiCharInByte  => {
            "Byte literals must not contain non-ASCII characters"
        }
        EE::NulInCStr  => {
            "C strings literals must not contain null characters"
        }
        EE::UnskippedWhitespaceWarning => "Whitespace after this escape is not skipped",
        EE::MultipleSkippedLinesWarning => "Multiple lines are skipped by this escape",

    };

    (err_message, err.is_fatal())
}

fn validate_literal(literal: ast::Literal<'_>, acc: &mut Vec<SyntaxError>) {
    use crate::SyntaxKind::{
        BYTE, BYTE_STRING, CHAR, C_STRING, FALSE_KW, FLOAT_NUMBER, F_STRING, REGEX_STRING,
        STRING, TRUE_KW,
    };
    use crate::ast::expr_ext::{leading_token, literal_kind};

    // Public tree builders may supply nodes without the parser's shape guarantees.
    let Some(token) = leading_token!(literal.syntax()) else {
        acc.push(SyntaxError::new("Missing literal token", literal.syntax().text_range()));
        return;
    };
    let kind = literal_kind!(token, {
        acc.push(SyntaxError::new("Invalid literal token", token.text_range()));
        return;
    });
    let mode = match kind {
        LiteralKind::String(s) if s.is_raw() => Mode::RawStr,
        LiteralKind::ByteString(s) if s.is_raw() => Mode::RawByteStr,
        LiteralKind::CString(s) if s.is_raw() => Mode::RawCStr,
        LiteralKind::String(_) => Mode::Str,
        LiteralKind::ByteString(_) => Mode::ByteStr,
        LiteralKind::CString(_) => Mode::CStr,
        LiteralKind::Char(_) => Mode::Char,
        LiteralKind::Byte(_) => Mode::Byte,
        LiteralKind::FString(_)
        | LiteralKind::RegexString(_)
        | LiteralKind::IntNumber(_)
        | LiteralKind::FloatNumber(_)
        | LiteralKind::Bool(_) => return,
    };

    // The lexer diagnoses missing quotes. Use the same byte origin for slicing and
    // reporting, including the prefix and any raw delimiter hashes.
    let text = token.text();
    let quote = if mode.in_double_quotes() { '"' } else { '\'' };
    let Some(open) = text.find(quote) else { return };
    let start = open + 1;
    let Some(end) = text.rfind(quote) else { return };
    let Some(contents) = text.get(start..end) else { return };
    check_for_errors(contents, mode, |range, err| {
        let (message, is_err) = rustc_unescape_error_to_string(&err);
        if is_err {
            let span = token.text_range();
            let off = start.checked_add(range.start).and_then(|n| {
                let Ok(relative) = TextSize::try_from(n) else { return None };
                span.start().checked_add(relative)
            });
            // Keep the diagnostic on the whole literal if its precise location is invalid.
            let location = off.filter(|&at| at <= span.end()).map_or(span, TextRange::empty);
            acc.push(SyntaxError::new(message, location));
        }
    });
}

pub(crate) fn validate_block_structure(root: Node<'_>) {
    // alloc: a structure check for the fuzz harness
    let mut stack = Vec::new();
    for node in root.descendants_with_tokens() {
        if node.kind() == T!['{'] {
            stack.push(node);
        } else if node.kind() == T!['}'] {
            if let Some(pair) = stack.pop() {
                assert_eq!(
                    node.parent(),
                    pair.parent(),
                    "\nunpaired curlies:\n{}\n{:#?}\n",
                    root.text(),
                    root,
                );
                assert!(
                    node.next_sibling_or_token().is_none()
                        && pair.prev_sibling_or_token().is_none(),
                    "\nfloating curlies at {:?}\nfile:\n{}\nerror:\n{}\n",
                    node,
                    root.text(),
                    node,
                );
            }
        }
    }
}

fn validate_numeric_name(name_ref: Option<ast::NameRef<'_>>, errors: &mut Vec<SyntaxError>) {
    if let Some(int_token) =
        int_token(name_ref).filter(|t| t.text().chars().any(|c| !c.is_ascii_digit()))
    {
        errors.push(SyntaxError::new(
            "Tuple (struct) field access is only allowed through \
                decimal integers with no underscores or suffix",
            int_token.text_range(),
        ));
    }

    fn int_token(name_ref: Option<ast::NameRef<'_>>) -> Option<Token<'_>> {
        name_ref?.syntax().first_child_or_token()?.into_token().filter(|it| it.kind() == INT_NUMBER)
    }
}

fn validate_visibility(vis: ast::Visibility<'_>, errors: &mut Vec<SyntaxError>) {
    let path_without_in_token = if let Some(inner) = vis.visibility_inner() {
        inner.in_token().is_none()
            && inner
                .path()
                .and_then(|p| p.as_single_name_ref())
                .and_then(|n| n.ident_token())
                .is_some()
    } else {
        false
    };
    if path_without_in_token {
        errors
            .push(SyntaxError::new("incorrect visibility restriction", vis.syntax().text_range()));
    }
    let parent = match vis.syntax().parent() {
        Some(it) => it,
        None => return,
    };
    if !matches!(parent.kind(), FN | CONST | TYPE_ALIAS) {
        return;
    }

    let impl_def = match parent.parent().and_then(|it| it.parent()).and_then(ast::Impl::cast) {
        Some(it) => it,
        None => return,
    };
    // FIXME: disable validation if there's an attribute, since some proc macros use this syntax.
    // ideally the validation would run only on the fully expanded code, then this wouldn't be necessary.
    if impl_def.trait_().is_some() && impl_def.attrs().next().is_none() {
        errors
            .push(SyntaxError::new("Unnecessary visibility qualifier", vis.syntax().text_range()));
    }
}

fn validate_range_expr(expr: ast::RangeExpr<'_>, errors: &mut Vec<SyntaxError>) {
    if expr.op_kind() == Some(ast::RangeOp::Inclusive) && expr.end().is_none() {
        errors.push(SyntaxError::new(
            "An inclusive range must have an end expression",
            expr.syntax().text_range(),
        ));
    }
}

fn validate_path_keywords<'t>(
    segment: ast::PathSegment<'t>,
    errors: &mut Vec<SyntaxError>,
    prefixes: &mut Vec<(Node<'t>, bool)>,
) {
    let Some(path) = segment.syntax().parent().and_then(ast::Path::cast) else {
        errors.push(SyntaxError::new("Path segment outside a path", segment.syntax().text_range()));
        return;
    };
    let is_path_start = segment.coloncolon_token().is_none() && path.qualifier().is_none();
    if let Some(token) = segment.self_token() {
        let is_last_segment = path.parent_path().is_none();
        if !is_path_start && !is_last_segment {
            errors.push(SyntaxError::new(
                "The `self` keyword is only allowed at the start or at the end of a path",
                token.text_range(),
            ));
        }
    } else if let Some(token) =
        segment.crate_token().filter(|_| !is_path_start || has_use_prefix(path, prefixes))
    {
        errors.push(SyntaxError::new(
            "The `crate` keyword is only allowed as the first segment of a path",
            token.text_range(),
        ));
    }

    fn has_use_prefix<'a>(mut path: ast::Path<'a>, prefixes: &mut Vec<(Node<'a>, bool)>) -> bool {
        // Siblings in nested pathless lists share the same prefix search. Keep only
        // enclosing lists in preorder, with the innermost shared list on top.
        let range = path.syntax().text_range();
        while prefixes.last().map_or(false, |(list, _)| !list.text_range().contains_range(range)) {
            prefixes.pop();
        }
        let cached = prefixes.last().copied();
        let start = prefixes.len();
        let mut found = false;
        for node in path.syntax().ancestors().skip(1) {
            match_ast! {
                match node {
                    ast::UseTree(it) => if let Some(tree_path) = it.path() {
                        // Even a top-level path exists within a `UseTree` so we must explicitly
                        // allow our path but disallow anything else
                        if tree_path != path {
                            found = true;
                            break;
                        }
                    },
                    ast::UseTreeList(_) => {
                        if let Some((list, result)) = cached {
                            if node == list {
                                found = result;
                                break;
                            }
                        }
                        prefixes.push((node, false));
                    },
                    ast::Path(parent) => path = parent,
                    _ => break,
                }
            };
        }
        prefixes[start..].reverse();
        for (_, result) in &mut prefixes[start..] {
            *result = found;
        }
        found
    }
}

fn validate_object_bounds(ty: Option<ast::Type<'_>>, errors: &mut Vec<SyntaxError>) {
    if let Some(ast::Type::DynTraitType(ty)) = ty {
        errors.extend(validate_trait_object_ty_plus(ty));
    } else if let Some(ast::Type::ImplTraitType(ty)) = ty {
        errors.extend(validate_impl_object_ty_plus(ty));
    }
}

fn validate_trait_object_ty(ty: ast::DynTraitType<'_>) -> Option<SyntaxError> {
    let tbl = ty.type_bound_list()?;
    let no_bounds = tbl.bounds().filter_map(|it| it.ty()).next().is_none();

    match no_bounds {
        true => Some(SyntaxError::new(
            "At least one trait is required for an object type",
            ty.syntax().text_range(),
        )),
        false => None,
    }
}

fn validate_impl_object_ty(ty: ast::ImplTraitType<'_>) -> Option<SyntaxError> {
    let tbl = ty.type_bound_list()?;
    let no_bounds = tbl.bounds().filter_map(|it| it.ty()).next().is_none();

    match no_bounds {
        true => Some(SyntaxError::new(
            "At least one trait is required for an object type",
            ty.syntax().text_range(),
        )),
        false => None,
    }
}

/// The first token from `token` on in `direction` that is not trivia: `algo::skip_trivia_token`.
fn skip_trivia_token(mut token: Token<'_>, direction: Direction) -> Option<Token<'_>> {
    while token.kind().is_trivia() {
        token = match direction {
            Direction::Next => token.next_token()?,
            Direction::Prev => token.prev_token()?,
        }
    }
    Some(token)
}

// FIXME: This is not a validation error, this is a context dependent parse error
fn validate_trait_object_ty_plus(ty: ast::DynTraitType<'_>) -> Option<SyntaxError> {
    let dyn_token = ty.dyn_token()?;
    let preceding_token = skip_trivia_token(dyn_token.prev_token()?, Direction::Prev)?;
    let tbl = ty.type_bound_list()?;
    let more_than_one_bound = tbl.bounds().nth(1).is_some();

    if more_than_one_bound && !matches!(preceding_token.kind(), T!['('] | T![<] | T![=]) {
        Some(SyntaxError::new("ambiguous `+` in a type", ty.syntax().text_range()))
    } else {
        None
    }
}

// FIXME: This is not a validation error, this is a context dependent parse error
fn validate_impl_object_ty_plus(ty: ast::ImplTraitType<'_>) -> Option<SyntaxError> {
    let dyn_token = ty.impl_token()?;
    let preceding_token = skip_trivia_token(dyn_token.prev_token()?, Direction::Prev)?;
    let tbl = ty.type_bound_list()?;
    let more_than_one_bound = tbl.bounds().nth(1).is_some();

    if more_than_one_bound && !matches!(preceding_token.kind(), T!['('] | T![<] | T![=]) {
        Some(SyntaxError::new("ambiguous `+` in a type", ty.syntax().text_range()))
    } else {
        None
    }
}

fn validate_macro_rules(mac: ast::MacroRules<'_>, errors: &mut Vec<SyntaxError>) {
    if let Some(vis) = mac.visibility() {
        errors.push(SyntaxError::new(
            "visibilities are not allowed on `macro_rules!` items",
            vis.syntax().text_range(),
        ));
    }
}

fn validate_const(const_: ast::Const<'_>, errors: &mut Vec<SyntaxError>) {
    if let Some(mut_token) = const_
        .const_token()
        .and_then(|t| t.next_token())
        .and_then(|t| skip_trivia_token(t, Direction::Next))
        .filter(|t| t.kind() == T![mut])
    {
        errors.push(SyntaxError::new("const globals cannot be mutable", mut_token.text_range()));
    }
}

fn validate_let_expr<'t>(
    let_: ast::LetExpr<'t>,
    errors: &mut Vec<SyntaxError>,
    chains: &mut Vec<(Node<'t>, bool)>,
) {
    // A left-associated chain of N lets otherwise checks N + (N-1) + ... parents.
    // In preorder, a binary ancestor left behind can never be visited again.
    let range = let_.syntax().text_range();
    while chains.last().map_or(false, |(node, _)| !node.text_range().contains_range(range)) {
        chains.pop();
    }
    let cached = chains.last().copied();
    let start = chains.len();
    let mut allowed = false;
    for node in let_.syntax().ancestors().skip(1) {
        if let Some((parent, result)) = cached {
            if parent == node {
                allowed = result;
                break;
            }
        }
        let kind = node.kind();
        if ast::ParenExpr::can_cast(kind) {
            continue;
        }
        if let Some(it) = ast::BinExpr::cast(node) {
            chains.push((node, false));
            if it.op_kind() == Some(ast::BinaryOp::LogicOp(ast::LogicOp::And)) {
                continue;
            }
            break;
        }
        allowed = ast::IfExpr::can_cast(kind)
            || ast::WhileExpr::can_cast(kind)
            || ast::MatchGuard::can_cast(kind);
        break;
    }
    // Store outermost first so the next let can stop at its closest shared ancestor.
    chains[start..].reverse();
    for (_, result) in &mut chains[start..] {
        *result = allowed;
    }
    if !allowed {
        errors.push(SyntaxError::new("`let` expressions are not supported here", range));
    }
}
