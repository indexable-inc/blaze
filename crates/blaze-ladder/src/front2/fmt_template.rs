//! Each `format_args!` template of a body as the code builder reads it
//! ([`blaze_build::Adts::format_template`]): its literal texts, escapes and `{{`/`}}`
//! processed, and its placeholders in order, from the lowering's `FormatArgs` row (blaze-zir
//! form.rs: the template's range, its `FmtPiece::Text` ranges in the template's SOURCE and its
//! `FmtPiece::Arg` spec ranges; fmt.rs `format_args_of` cuts them; `format_args_nl!` sets
//! `newline`, "a `\n` follows the last piece").
//!
//! A text range is the template's source: in a non-raw string its escapes are the string
//! literal's (the Reference, "String literals": `\n`, `\t`, `\\`, `\"`, `\x7F`, `\u{..}`, a
//! line continuation), in a raw one (`r"..."`, `r#"..."#`) there are none; in both `{{` is one
//! `{` and `}}` one `}` (core::fmt's doc, "Escaping"). Which it is is read from the expression's
//! text: the template is its first string token. A placeholder's spec (its text after `:`)
//! is unescaped the same way and handed on whole; the builder encodes its options.
//!
//! A template this cannot make (an escape the unescaper refuses, a text that is not UTF-8, a
//! range the view does not hold, a template not found as the expression's first string) has
//! no row: the builder refuses that `format_args!` by name ("whose template the world does not
//! give"), never a guessed text.

use std::boxed::Box;
use std::string::String;
use std::vec::Vec;

use blaze_build::FmtPiece;
use blaze_zir::body::{Expr as LExpr, FmtPiece as LPiece, ZirBodyView};
use blaze_own::{Alloc, FixedVec};
use blaze_typeck::ExprId;

use super::body::Body;
use crate::front_words::string_bytes;

/// One template: its pieces, whose texts point into `text`; both in the allocator the
/// program keeps its literals in ([`templates`]).
pub(crate) struct Template {
    /// SAFETY: every `Text` here borrows from `text`'s buffer, which is never mutated,
    /// replaced or freed while `self` lives (the field is private and only read; moving the
    /// `Box` moves its pointer, never the buffer; its allocator is `'static`). The `'static`
    /// is never handed out: [`Template::pieces`] ties each borrow to `&self`.
    pieces: Box<[FmtPiece<'static>], Alloc<'static>>,
    /// The joined texts, UTF-8 (each piece pushed as whole `str`s by `push_text`).
    text: Box<[u8], Alloc<'static>>,
}

impl Template {
    pub(crate) fn pieces(&self) -> &[FmtPiece<'_>] {
        let _ = &self.text;
        &self.pieces
    }
}

/// The pinned `rt::Argument` constructor for `t` (library/core/src/fmt/rt.rs, `impl
/// Argument<'_>`: `new_display<T: Display>(x: &T)`, `new_debug`, ...; `from_usize` for a
/// count): the same names as blaze-build walk/fmt.rs `argument_new_name`, which its refusal
/// prints.
pub(crate) const fn argument_new_name(t: blaze_typeck::FmtTrait) -> &'static str {
    use blaze_typeck::FmtTrait;
    match t {
        FmtTrait::Display => "new_display",
        FmtTrait::Debug => "new_debug",
        FmtTrait::LowerHex => "new_lower_hex",
        FmtTrait::UpperHex => "new_upper_hex",
        FmtTrait::Octal => "new_octal",
        FmtTrait::Binary => "new_binary",
        FmtTrait::LowerExp => "new_lower_exp",
        FmtTrait::UpperExp => "new_upper_exp",
        FmtTrait::Pointer => "new_pointer",
        FmtTrait::Count => "from_usize",
    }
}

/// How many formatting traits there are ([`blaze_typeck::FmtTrait`]'s variants): the most
/// [`placeholder_traits`] answers.
pub(crate) const FMT_TRAITS: usize = 10;

/// The formatting traits `body`'s `format_args!` placeholders ask, each once, in
/// [`blaze_typeck::FmtTrait`]'s order: what the builder will call an `rt::Argument`
/// constructor for. A use list outside the column is the checker's `Malformed` refusal (such a
/// body never checked), so it is not read here.
pub(crate) fn placeholder_traits(body: &Body<'_>) -> FixedVec<blaze_typeck::FmtTrait, FMT_TRAITS> {
    use blaze_typeck::FmtTrait;
    const ALL: [FmtTrait; FMT_TRAITS] = [
        FmtTrait::Display,
        FmtTrait::Debug,
        FmtTrait::LowerHex,
        FmtTrait::UpperHex,
        FmtTrait::Octal,
        FmtTrait::Binary,
        FmtTrait::LowerExp,
        FmtTrait::UpperExp,
        FmtTrait::Pointer,
        FmtTrait::Count,
    ];
    let view = body.typeck.view(blaze_typeck::PTys::EMPTY);
    let mut seen = [false; ALL.len()];
    for x in view.exprs.iter() {
        let blaze_typeck::Expr::FormatArgs { uses, .. } = *x else { continue };
        let (start, len) = (uses.start as usize, uses.len as usize);
        let Some(list) = view.fmt_uses.get(start..start.saturating_add(len)) else { continue };
        for u in list {
            if let Some(slot) = ALL.iter().position(|&t| t == u.trait_).and_then(|i| seen.get_mut(i)) {
                *slot = true;
            }
        }
    }
    let mut out = FixedVec::new();
    // Each of the `FMT_TRAITS` traits at most once: the capacity is never passed.
    let _ = out.try_extend(ALL.iter().zip(seen).filter(|(_, s)| *s).map(|(&t, _)| t));
    out
}

/// Why core's `rt::Argument` constructor for a placeholder was not found (rule 19: each names
/// the constructor).
#[derive(Debug)]
pub enum ArgumentNewFail {
    /// The program declares no `#[lang = "format_argument"]` type.
    NoArgumentType { name: &'static str },
    /// `Argument`'s library key has no checker key of its own (rule 21).
    Key { name: &'static str, clash: super::keys::KeyClash },
    /// Asking `Argument`'s inherent items of the name refused (an impl header, a gap).
    Fill { name: &'static str, error: super::check::CheckFail },
    /// An inherent impl of `Argument` that may declare the name is refused.
    RefusedImpl { name: &'static str, impl_: blaze_id::ItemKey, why: Box<str> },
    /// No inherent fn of `Argument` has the name, or two do.
    Count { name: &'static str, found: usize },
}

impl core::fmt::Display for ArgumentNewFail {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            ArgumentNewFail::NoArgumentType { name } => write!(f, "`format_args!` needs `rt::Argument::{name}`, and the program declares no `#[lang = \"format_argument\"]` type"),
            ArgumentNewFail::Key { name, clash } => write!(f, "`format_args!` needs `rt::Argument::{name}`: the key of `Argument`: {clash}"),
            ArgumentNewFail::Fill { name, error } => write!(f, "`format_args!` needs `rt::Argument::{name}`: asking `Argument`'s inherent items of that name: {error}"),
            ArgumentNewFail::RefusedImpl { name, impl_, why } => write!(f, "`format_args!` needs `rt::Argument::{name}`: the inherent impl {impl_:x} of `Argument` is refused: {why}"),
            ArgumentNewFail::Count { name, found } => write!(f, "`format_args!` needs `rt::Argument::{name}`: `Argument`'s inherent impls declare {found} fns of that name, not one"),
        }
    }
}

/// Core's `rt::Argument` constructor for `t` (library/core/src/fmt/rt.rs, `impl Argument<'_>`),
/// THE ONE lookup both programs make (rule 30): `Argument`'s inherent items named
/// [`argument_new_name`], asked of the impl index as the checker asks any `Type::name` path
/// (`Fill::Inherent`: the candidate impls' headers made, over the solved names or over each
/// crate's records alike). The answer stays in `r.buckets`, where the program's seam getter
/// `fmt_argument_new` reads it ([`argument_new_answered`]).
pub(crate) fn argument_new<'n, S: super::source::NamesSource<'n>>(r: &mut super::check::Records<'_, 'n, S>, owner: blaze_typeck::ItemKey, t: blaze_typeck::FmtTrait) -> Result<blaze_typeck::ItemKey, ArgumentNewFail> {
    let name = argument_new_name(t);
    let Some(adt) = r.index.lang("format_argument") else { return Err(ArgumentNewFail::NoArgumentType { name }) };
    // Filed in the key map, so the inherent fill finds the type's crate (as const_inherent.rs).
    let k = r.keys.item(adt).map_err(|clash| ArgumentNewFail::Key { name, clash })?;
    let (shape, n) = (blaze_typeck::Shape::Adt(k), blaze_typeck::Name::of(name));
    super::check::make_for(r, super::world_items::Fill::Inherent(shape, n), owner).map_err(|error| ArgumentNewFail::Fill { name, error })?;
    if let Some((impl_, why)) = r.buckets.as_ref().and_then(|b| b.inherent_gap(shape, n)) {
        return Err(ArgumentNewFail::RefusedImpl { name, impl_, why });
    }
    let found = argument_fns(r.buckets.as_ref(), shape, n);
    match found {
        (Some(f), 1) => Ok(f),
        (_, found) => Err(ArgumentNewFail::Count { name, found }),
    }
}

/// The answer [`argument_new`] left in the impl index: the one inherent fn, `None` when the
/// question was not asked or does not name exactly one fn (the builder then refuses naming the
/// constructor). Reads only; the seam getter of both programs.
pub(crate) fn argument_new_answered(index: &super::index::Index<'_>, buckets: Option<&super::buckets::Buckets>, t: blaze_typeck::FmtTrait) -> Option<blaze_typeck::ItemKey> {
    let adt = super::keys::checker_of(index.lang("format_argument")?);
    match argument_fns(buckets, blaze_typeck::Shape::Adt(adt), blaze_typeck::Name::of(argument_new_name(t))) {
        (Some(f), 1) => Some(f),
        (None, _) | (Some(_), 0 | 2..) => None,
    }
}

/// The first fn among the answered inherent items `(shape, n)` and how many distinct fns.
fn argument_fns(buckets: Option<&super::buckets::Buckets>, shape: blaze_typeck::Shape, n: blaze_typeck::Name) -> (Option<blaze_typeck::ItemKey>, usize) {
    let Some(items) = buckets.and_then(|b| b.inherent(shape, n)) else { return (None, 0) };
    let mut fns = items.iter().filter(|a| matches!(a.kind, blaze_typeck::AssocKind::Fn { .. })).map(|a| a.item);
    let Some(first) = fns.next() else { return (None, 0) };
    // One fn counted by its key: two entries of one key are one fn.
    (Some(first), 1 + fns.filter(|&k| k != first).count())
}

/// A `format_args!` whose lowering's rows the view does not hold: a malformed lowering, never
/// a template "not made" (the module doc's refusals are of what the text writes).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct TemplateUnread {
    pub expr: ExprId,
    pub what: &'static str,
}

/// Every `format_args!` of `body` whose template could be made, by expression, sorted; `Err`
/// for the first whose lowering's rows could not be read. All in `alloc`, the allocator the
/// program keeps the body's literals in (program.rs `Literals`).
pub(crate) fn templates(body: &Body<'_>, alloc: Alloc<'static>) -> Result<Vec<(ExprId, Template), Alloc<'static>>, TemplateUnread> {
    let view = body.lowered.view();
    let mut out = Vec::new_in(alloc);
    let typed = body.typeck.view(blaze_typeck::PTys::EMPTY);
    for (e, x) in typed.exprs.iter().enumerate() {
        let blaze_typeck::Expr::FormatArgs { .. } = x else { continue };
        let expr = ExprId(u32::try_from(e).map_err(|_| TemplateUnread {
            expr: ExprId(u32::MAX),
            what: "format expression index exceeds the expression ID space",
        })?);
        let id = typed.source_expr(expr);
        if let Some(t) = template(&view, id, alloc).map_err(|error| TemplateUnread {
            expr,
            what: error.what,
        })? {
            out.push((id, t));
        }
    }
    Ok(out)
}

/// A piece before its text is placed: a range of the joined text, or a placeholder.
enum Part {
    Text(usize, usize),
    Arg(usize, usize),
}

/// The `map_err` of a view read of `expr`'s lowering that failed, naming `what`. A generic fn,
/// not a closure: the view's reads fail with two error types (`BadRow`, `TextAt`), and a
/// closure's parameter would take the first one's.
fn unread_at<E>(expr: ExprId, what: &'static str) -> impl FnOnce(E) -> TemplateUnread {
    move |_| TemplateUnread { expr, what }
}

/// `Ok(None)`: the text is one the module doc refuses (the builder names it); `Err`: a row of
/// the lowering the view does not hold. The template's text and pieces are in `alloc`, as is
/// the scratch of its cutting.
fn template(view: &ZirBodyView<'_>, id: ExprId, alloc: Alloc<'static>) -> Result<Option<Template>, TemplateUnread> {
    let LExpr::FormatArgs { row } = view.expr(id).map_err(unread_at(id, "its expression row"))? else {
        return Err(TemplateUnread { expr: id, what: "its expression row, which is no `FormatArgs`" });
    };
    let f = view.format_args(view.row(row).map_err(unread_at(id, "its `FormatArgs` row"))?).map_err(unread_at(id, "its `FormatArgs` row"))?;
    let source = view.text_at(f.template).map_err(unread_at(id, "its template's text"))?;
    let whole = view.text_at(view.expr_range(id).map_err(unread_at(id, "its range"))?).map_err(unread_at(id, "its text"))?;
    let Some(raw) = is_raw(whole, source) else { return Ok(None) };
    let mut text: Vec<u8, Alloc<'static>> = Vec::new_in(alloc);
    let mut parts: Vec<Part, Alloc<'static>> = Vec::new_in(alloc);
    for &n in view.rows(f.pieces).map_err(unread_at(id, "its pieces"))? {
        match view.fmt_piece(n).map_err(unread_at(id, "a piece"))? {
            LPiece::Text(r) => {
                let start = text.len();
                if push_text(view.text_at(r).map_err(unread_at(id, "a piece's text"))?, raw, &mut text, alloc).is_none() {
                    return Ok(None);
                }
                if text.len() > start {
                    parts.push(Part::Text(start, text.len()));
                }
            }
            LPiece::Arg { spec, .. } => {
                // The spec's escapes are the template string's, processed the same way.
                let start = text.len();
                if push_text(view.text_at(spec).map_err(unread_at(id, "a placeholder's spec"))?, raw, &mut text, alloc).is_none() {
                    return Ok(None);
                }
                parts.push(Part::Arg(start, text.len()));
            }
        }
    }
    if f.newline {
        let start = text.len();
        text.push(b'\n');
        parts.push(Part::Text(start, text.len()));
    }
    let text: Box<[u8], Alloc<'static>> = text.into_boxed_slice();
    let mut pieces = Vec::with_capacity_in(parts.len(), alloc);
    // The parts' ranges were cut from `text` above at char boundaries (`push_text` pushes whole
    // `str`s), so the text is UTF-8 and each range is in it: an invariant, named if it ever
    // breaks.
    let cut = TemplateUnread { expr: id, what: "a piece's range in the joined text (an invariant of `template`)" };
    let joined = core::str::from_utf8(&text).map_err(|_| cut)?;
    for p in parts.iter() {
        pieces.push(match *p {
            Part::Text(s, e) => {
                let piece: *const str = joined.get(s..e).ok_or(cut)?;
                // SAFETY: `piece` points into `text`'s heap buffer, which the `Template` made
                // below owns unchanged for as long as it holds `pieces` (its field doc).
                FmtPiece::Text(unsafe { &*piece })
            }
            Part::Arg(s, e) => {
                let spec: *const str = joined.get(s..e).ok_or(cut)?;
                // SAFETY: as for `Text` above: `spec` points into `text`'s heap buffer, which
                // the `Template` made below owns unchanged for as long as it holds `pieces`.
                FmtPiece::Arg { spec: unsafe { &*spec } }
            }
        });
    }
    Ok(Some(Template { pieces: pieces.into_boxed_slice(), text }))
}

/// Whether the template whose contents are `source` is a raw string in `whole`, the
/// expression's text: its first `"` opens the template (a `format_args!`'s first argument),
/// preceded by `r` and `#`s for a raw one. `None` when the contents do not follow that quote.
fn is_raw(whole: &str, source: &str) -> Option<bool> {
    let q = whole.find('"')?;
    if !whole.get(q + 1..)?.starts_with(source) {
        return None;
    }
    let before = whole.get(..q)?.trim_end_matches('#');
    let raw = before.strip_suffix('r').is_some_and(|prefix| !prefix.ends_with(|c: char| c.is_alphanumeric() || c == '_'));
    Some(raw)
}

/// Appends the output of template text `src` to `out`: `{{` and `}}` as one brace each, then
/// (in a non-raw string) its escapes processed; whole UTF-8 `str`s only. `scratch` holds the
/// unescaped bytes for the call.
fn push_text(src: &str, raw: bool, out: &mut Vec<u8, Alloc<'_>>, scratch: Alloc<'_>) -> Option<()> {
    let mut braces = String::with_capacity(src.len() + 2);
    if !raw {
        braces.push('"');
    }
    let mut rest = src;
    while let Some(c) = rest.chars().next() {
        let doubled = (c == '{' && rest.starts_with("{{")) || (c == '}' && rest.starts_with("}}"));
        braces.push(c);
        rest = rest.get(if doubled { 2 } else { c.len_utf8() }..)?;
    }
    if raw {
        let mut ok = true;
        parser::unescape::check_raw_str(&braces, |_, unit| match unit {
            Ok(c) => out.extend_from_slice(c.encode_utf8(&mut [0u8; 4]).as_bytes()),
            Err(_) => ok = false,
        });
        return ok.then_some(());
    }
    braces.push('"');
    let bytes = string_bytes(&braces, scratch)?;
    out.extend_from_slice(core::str::from_utf8(&bytes).ok()?.as_bytes());
    Some(())
}
