//! One type from its text alone: the parser's own type entry ([`parser::TopEntryPoint::Type`])
//! fed to the lowering's machine in [`Mode::Type`], so a type read from text (an unexpanded
//! type macro's input, `core::pattern_type!(u32 is 1..)`'s `u32`) lowers to the same
//! [`TypeRef`] tree, node for node, a signature's type of that text does.

use core::fmt;

use blaze_own::Alloc;
use parser::{Extensions, LexedStr, Step, SyntaxKind};

use crate::body::expand::Expand;
use crate::body::machine::{Machine, Mode};
use crate::body::{Cfg, Edition, Need, ZirBody, feed, parser_edition};

/// Why a text is not lowered as one type. Offsets are bytes into the text; `token` is the
/// text of the token there (empty at the text's end).
#[derive(Debug)]
pub enum TypeTextRefused<'a, 't> {
    /// No token at all (nothing, or whitespace and comments).
    Empty,
    /// A type and then more: `token`, at `offset`, is the first token after it.
    Trailing { offset: u32, token: &'t str },
    /// The lexer or the parser met an error at `offset`: no type is made from a text that is
    /// not one.
    Syntax { offset: u32, token: &'t str },
    /// The lowering met `cfg` atoms not known yet (a fn pointer's `#[cfg]` parameter).
    Need(Need<'a>),
}

impl fmt::Display for TypeTextRefused<'_, '_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TypeTextRefused::Empty => {
                f.write_str("lower_type_text: the text holds no type (no token)")
            }
            TypeTextRefused::Trailing { offset, token } => {
                write!(f, "lower_type_text: tokens after the type, from `{token}` at byte {offset}")
            }
            TypeTextRefused::Syntax { offset, token } => {
                write!(f, "lower_type_text: not a type: a syntax error at `{token}`, byte {offset}")
            }
            TypeTextRefused::Need(need) => {
                write!(f, "lower_type_text: {} cfg atoms not known yet", need.atoms.len())
            }
        }
    }
}

/// Lowers `text`, one type and nothing else, to a record whose [`crate::body::ZirBodyView::type_root`] is
/// its root: a [`TypeRef`] tree with paths as path rows and no body scope, as a signature's
/// type of the same text. A macro call in it is kept as the unexpanded type-macro row a
/// signature's is (nothing is expanded here).
///
/// Oversized inputs are refused as syntax errors at the offset limit.
///
/// [`TypeRef`]: crate::body::TypeRef
pub fn lower_type_text<'a, 't>(
    text: &'t str,
    edition: Edition,
    cfg: &mut dyn Cfg,
    alloc: Alloc<'a>,
) -> Result<ZirBody<'a, 't>, TypeTextRefused<'a, 't>> {
    lower_type_text_with_extensions(text, edition, Extensions::NONE, cfg, alloc)
}

/// [`lower_type_text`] with the enclosing item's syntax extensions.
pub fn lower_type_text_with_extensions<'a, 't>(
    text: &'t str,
    edition: Edition,
    extensions: Extensions,
    cfg: &mut dyn Cfg,
    alloc: Alloc<'a>,
) -> Result<ZirBody<'a, 't>, TypeTextRefused<'a, 't>> {
    lower_type(text, edition, extensions, cfg, None, None, alloc)
}

/// As [`lower_type_text`], with each macro call in the type expanded through `expand` and its
/// expansion lowered in place (core's `pattern_type!(T is PAT)` becomes a
/// [`crate::body::TypeRef::Pat`]). A signature is lowered unexpanded; its reader expands a type
/// macro's own text through this.
pub fn lower_type_text_expanding<'a, 't>(
    text: &'t str,
    edition: Edition,
    cfg: &mut dyn Cfg,
    expand: &mut dyn Expand,
    alloc: Alloc<'a>,
) -> Result<ZirBody<'a, 't>, TypeTextRefused<'a, 't>> {
    lower_type_text_expanding_with_extensions(text, edition, Extensions::NONE, cfg, expand, alloc)
}

/// [`lower_type_text_expanding`] with the enclosing item's syntax extensions.
pub fn lower_type_text_expanding_with_extensions<'a, 't>(
    text: &'t str,
    edition: Edition,
    extensions: Extensions,
    cfg: &mut dyn Cfg,
    expand: &mut dyn Expand,
    alloc: Alloc<'a>,
) -> Result<ZirBody<'a, 't>, TypeTextRefused<'a, 't>> {
    expand.begin_body();
    lower_type(text, edition, extensions, cfg, Some(expand), None, alloc)
}

/// [`lower_type_text_expanding`] of a type that is a slice of the text of an item a macro
/// wrote (`marks.text()`, the type's own text): each of its words keeps its mark beside the
/// text, as [`crate::body::lower_body_expanding_marked`] keeps a body's (drive.md, "A token keeps
/// its mark"). So a word the type passes to a macro call it holds keeps its mark through that
/// call's expansion, and a path of the expansion made of such words resolves where the mark
/// says ([`crate::body::ZirBodyView::mark_of_path`]). objc2 0.6's `define_class!` writes the field type
/// `$crate::__fallback_if_not_set! { (<NSView as $crate::ClassType>::__SubclassingType) (..) }`
/// in the calling crate; the item text spells both `$crate` as `crate`, their crate (objc2)
/// in the marks alone. Lexed afresh with no marks, the expansion's `crate::ClassType` named the
/// CALLING crate (blaze-shell), nothing was there, and the struct's head was refused ("a path
/// did not resolve"): 2026-11-28, check-11, 1,322 heads behind it.
pub fn lower_type_text_expanding_marked<'a, 't>(
    marks: crate::body::mark_site::ItemMarks<'t>,
    edition: Edition,
    cfg: &mut dyn Cfg,
    expand: &mut dyn Expand,
    alloc: Alloc<'a>,
) -> Result<ZirBody<'a, 't>, TypeTextRefused<'a, 't>> {
    lower_type_text_expanding_marked_with_extensions(marks, edition, Extensions::NONE, cfg, expand, alloc)
}

/// [`lower_type_text_expanding_marked`] with the enclosing item's syntax extensions.
pub fn lower_type_text_expanding_marked_with_extensions<'a, 't>(
    marks: crate::body::mark_site::ItemMarks<'t>,
    edition: Edition,
    extensions: Extensions,
    cfg: &mut dyn Cfg,
    expand: &mut dyn Expand,
    alloc: Alloc<'a>,
) -> Result<ZirBody<'a, 't>, TypeTextRefused<'a, 't>> {
    expand.begin_body();
    lower_type(marks.text(), edition, extensions, cfg, Some(expand), Some(marks), alloc)
}

fn lower_type<'a, 't>(
    text: &'t str,
    edition: Edition,
    extensions: Extensions,
    cfg: &mut dyn Cfg,
    expand: Option<&mut dyn Expand>,
    marks: Option<crate::body::mark_site::ItemMarks<'t>>,
    alloc: Alloc<'a>,
) -> Result<ZirBody<'a, 't>, TypeTextRefused<'a, 't>> {
    let end = offset(text.len());
    let malformed = || TypeTextRefused::Syntax { offset: end, token: "" };
    if end == super::NONE {
        return Err(malformed());
    }
    let pe = parser_edition(edition);
    let lexed = LexedStr::new(pe, text);
    if let Some((i, _)) = lexed.errors().next() {
        return Err(syntax_at_lexed(text, &lexed, i));
    }
    if (0..lexed.len()).all(|i| lexed.kind(i).is_trivia()) {
        return Err(TypeTextRefused::Empty);
    }
    let mut input = lexed.to_input(pe);
    // A standalone metatype has no surrounding function.
    // Keep the ordinary parser's trailing-token and error handling for other inputs.
    if input.tokens().len() == 1 && input.tokens().kind(0) == SyntaxKind::TYPE_KW {
        input.clear();
        input.push_ident(SyntaxKind::IDENT, pe);
    }
    let tokens = input.tokens().with_extensions(extensions).with_verification(super::verification(text, cfg));
    let output = parser::TopEntryPoint::Type.parse(tokens);
    // The entry wraps a type with tokens after it in one `ERROR` node; a token directly in
    // that node is the first after the type. An error step names the token it stands before.
    let mut depth = 0usize;
    let mut wrapped = false;
    let mut consumed = 0usize;
    for (n, step) in output.iter().enumerate() {
        match step {
            Step::Enter { kind } => {
                if n == 0 && kind == SyntaxKind::ERROR {
                    wrapped = true;
                }
                depth = depth.checked_add(1).ok_or_else(malformed)?;
                if depth > super::machine::MAX_FRAME_DEPTH {
                    let (offset, token) = input_token_at(text, &lexed, consumed);
                    return Err(TypeTextRefused::Syntax { offset, token });
                }
            }
            Step::Exit => depth = depth.checked_sub(1).ok_or_else(malformed)?,
            Step::Token { n_input_tokens, .. } => {
                if wrapped && depth == 1 {
                    let (offset, token) = input_token_at(text, &lexed, consumed);
                    return Err(TypeTextRefused::Trailing { offset, token });
                }
                consumed = consumed.checked_add(usize::from(n_input_tokens)).ok_or_else(malformed)?;
            }
            Step::FloatSplit { ends_in_dot } => {
                // As in feed::float_split, one token closes one field for
                // `0.` or both fields for `0.0`.
                consumed = consumed.checked_add(1).ok_or_else(malformed)?;
                depth = depth.checked_sub(if ends_in_dot { 1 } else { 2 }).ok_or_else(malformed)?;
            }
            Step::Error { .. } => {
                let (offset, token) = input_token_at(text, &lexed, consumed);
                return Err(TypeTextRefused::Syntax { offset, token });
            }
        }
    }
    if depth != 0 || consumed > lexed.len() {
        return Err(malformed());
    }
    let mut m = Machine::new(text, Mode::Type, edition, extensions, cfg, None, alloc);
    if let Some(marks) = marks {
        m.mark_item(marks);
    }
    match expand {
        Some(expand) => feed::feed_expanding(&mut m, &lexed, &output, 0, expand),
        None => feed::feed(&mut m, &lexed, &output, 0),
    }
    m.finish().map_err(TypeTextRefused::Need)
}

/// The offset and text of the `n`th input token (the `n`th token that is not trivia), or the
/// text's end and `""` past the last.
fn input_token_at<'t>(text: &'t str, lexed: &LexedStr<'_>, n: usize) -> (u32, &'t str) {
    let mut seen = 0usize;
    for i in 0..lexed.len() {
        if lexed.kind(i).is_trivia() {
            continue;
        }
        if seen == n {
            let r = lexed.text_range(i);
            return (offset(r.start), text.get(r).unwrap_or(""));
        }
        seen += 1;
    }
    (offset(text.len()), "")
}

fn syntax_at_lexed<'a, 't>(
    text: &'t str,
    lexed: &LexedStr<'_>,
    i: usize,
) -> TypeTextRefused<'a, 't> {
    if i >= lexed.len() {
        return TypeTextRefused::Syntax { offset: offset(text.len()), token: "" };
    }
    let r = lexed.text_range(i);
    TypeTextRefused::Syntax { offset: offset(r.start), token: text.get(r).unwrap_or("") }
}

fn offset(at: usize) -> u32 {
    u32::try_from(at).unwrap_or(u32::MAX)
}

#[cfg(test)]
#[test]
fn standalone_type_and_constant_keep_enclosing_effect_policy() -> Result<(), &'static str> {
    use crate::body::{DiagKind, NoModule, Range, TestCfg, lower_anon_const_with_extensions};

    let alloc = blaze_own::testing::heap().alloc();
    let item = "N = || -> i32 / {r#AlLoC} { 1 }";
    let range = Range::new(4, offset(item.len()));
    for extensions in [Extensions::NONE, Extensions::BLAZE_2027] {
        let ty = lower_type_text_with_extensions(
            "fn() / {r#AlLoC}", Edition::E2024, extensions, &mut TestCfg, alloc,
        ).map_err(|_| "type refused")?;
        let constant = lower_anon_const_with_extensions(
            item, range, Edition::E2024, extensions, &mut TestCfg, &mut NoModule, alloc,
        ).map_err(|_| "constant refused")?;
        for view in [ty.view(), constant.view()] {
            let mut diags = view.diags();
            if extensions == Extensions::BLAZE_2027 {
                let diag = diags.next().ok_or("missing diagnostic")?.map_err(|_| "bad diagnostic")?;
                assert_eq!(diag.kind, DiagKind::CapabilityInEffectRow);
                assert_eq!(view.text_at(diag.range).map_err(|_| "bad range")?, "r#AlLoC");
            }
            assert!(diags.next().is_none());
        }
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn split_tuple_fields_preserve_the_type_boundary() -> Result<(), &'static str> {
    struct NoCfg;
    impl Cfg for NoCfg {
        fn atom(&mut self, _: &str, _: Option<&str>) -> crate::body::CfgAnswer {
            panic!("unexpected cfg")
        }
    }

    let alloc = blaze_own::testing::heap().alloc();
    for text in ["[u8; ((1usize,),).0.0] extra", "[u8; ((1usize,),).0. 0] extra"] {
        let ty = text.strip_suffix(" extra").ok_or("missing trailing text")?;
        let body = lower_type_text(ty, Edition::E2024, &mut NoCfg, alloc)
            .map_err(|_| "failed to lower tuple projection")?;
        assert!(body.view().type_root().is_some());
        assert!(matches!(
            lower_type_text(text, Edition::E2024, &mut NoCfg, alloc),
            Err(TypeTextRefused::Trailing { offset: at, token: "extra" })
                if at == offset(ty.len() + 1)
        ), "{text}");
    }
    Ok(())
}
