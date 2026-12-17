//! Where a path in expanded text is resolved, by the mark of its first segment: the ONE
//! function for it (drive.md, "A token keeps its mark", ruled 21:27; rule 30). Its three uses
//! are `$crate` (the crate the mark's definition is in), a name a `macro` item's body writes
//! (resolved where the macro is defined), and a body macro call's own name; every resolver of
//! a body's paths (blaze-ladder front2 `ScopedBy` and `BodyWorld::path`) asks it and nothing else.
//!
//! The rules (the Reference, "Macros By Example", Hygiene: "By default, all identifiers
//! referred to in a macro expansion are looked up as if they appeared at the invocation
//! site", with `$crate` the exception, "the crate where the macro was defined"; a `macro`
//! item is def-site, rustc's opaque transparency):
//! - `$crate` names the crate of its token's mark's definition; a `$crate` with no mark is
//!   refused by name ([`SiteRefused::UnmarkedDollarCrate`]): it is in no expansion.
//! - a path whose first segment's mark is opaque (a `macro` item's, or a token a macro made
//!   def-site) is resolved in the definition's module;
//! - every other path (no mark: the call's own text; a `macro_rules!`'s semi-opaque mark; a
//!   transparent one) is resolved at the CALL, the module the body is in. An ITEM name a
//!   `macro_rules!` writes resolves at the call (only locals, labels and `$crate` are
//!   def-site there, and locals and labels are the lowering's, never a module's).
//!
//! Sans-IO. [`column_of_copy`] allocates through the caller's capability.

use blaze_expand::Transparency;
use blaze_own::{Alloc, DropWith, LinearGuard, cap::Vec};
use blaze_surface::{CrateItemKey, ItemKey};

/// A token's mark as an expansion's text keeps it: its one home is blaze-expand's origin
/// column.
pub use blaze_expand::origin_column::TextMark;

/// A `crate` keyword rendered for another crate's `$crate` keeps an opaque mark.
pub fn root_mark(krate: CrateItemKey, edition: blaze_surface::Edition) -> TextMark {
    TextMark {
        site: blaze_expand::DefSite { krate, module: None },
        transparency: Transparency::Opaque,
        edition,
        local_inner: false,
        hygiene: 0,
    }
}

/// What a path's first segment says of its crate root, by its mark.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Root {
    /// The root of this crate (a definition's, by the mark).
    Crate(CrateItemKey),
    /// The root of the crate whose text holds the path.
    Here,
    /// The segment is no crate root (`self`, `super`, a name): resolved as before.
    NotARoot,
}

/// The crate root a path whose first segment is `first`, with `mark`, names. THE one
/// resolver-by-mark of a crate root: blaze-scope's path resolution
/// and the front end's `body::mark_site::site_of` (token-mark-1) both ask it.
///
/// - `$crate`: the mark's definition crate for a non-transparent (`SemiOpaque` or `Opaque`) mark;
///   with a transparent mark (`include!`, `Span::call_site()`) or no mark, the crate whose text
///   holds it (tokio 1.53.2's `doc! { macro_rules! try_join { .. $crate .. } }`, target-lexicon's
///   `mod triple { include!("src/triple.rs"); }` whose included file defines `macro_rules! triple`).
///   A body has no unmarked `$crate`: `site_of` refuses it first.
/// - `crate`: an opaque mark's crate (a `macro` item's, and the renderer's `$crate`, [`root_mark`]);
///   a semi-opaque or transparent mark, or none: [`Root::Here`].
pub fn root_by_mark(first: &str, mark: Option<TextMark>) -> Root {
    match first {
        "$crate" => match mark {
            Some(m) if m.transparency != Transparency::Transparent => Root::Crate(m.site.krate),
            Some(_) | None => Root::Here,
        },
        "crate" => match mark {
            Some(m) if m.transparency == Transparency::Opaque => Root::Crate(m.site.krate),
            Some(_) | None => Root::Here,
        },
        _ => Root::NotARoot,
    }
}

/// An expansion text and its origin column: the mark of a token by its place.
#[derive(Clone, Copy, Debug)]
pub struct TextMarks<'t> {
    pub text: &'t str,
    pub column: blaze_expand::origin_column::OriginsRef<'t>,
}

/// Why a segment has no answer from [`TextMarks::mark_of`] (rule: blaze-scope crate_roots.rs).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MarkMiss {
    /// The segment is not a slice of the text the marks are of: a path the lowering made from
    /// other text; asking it would read another token's mark.
    NotInText { len: u32 },
}

impl core::fmt::Display for MarkMiss {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            MarkMiss::NotInText { len } => write!(
                f,
                "a path segment of {len} bytes is not in the expansion text its marks are of (blaze-scope crate_roots.rs)"
            ),
        }
    }
}

impl<'t> TextMarks<'t> {
    /// The mark of the token that starts at byte `start` of `self.text`; `None` when no row starts
    /// there (a token as written at the call keeps none).
    pub fn mark_at(&self, start: u32) -> Option<TextMark> {
        // Rows are sorted by start and do not overlap (blaze-expand `OriginsRef::open` checked).
        let (mut lo, mut hi) = (0usize, self.column.len());
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let row = self.column.row(mid);
            if row.start == start {
                return row.mark;
            }
            if row.start < start {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        None
    }

    /// The mark of the token that starts where `segment` (a slice of the text) starts; `None`
    /// when no row starts there (a token as written at the call keeps none).
    pub fn mark_of(&self, segment: &str) -> Result<Option<TextMark>, MarkMiss> {
        let len = u32::try_from(segment.len()).unwrap_or(u32::MAX);
        let start = offset_in(self.text, segment).ok_or(MarkMiss::NotInText { len })?;
        Ok(self.mark_at(start))
    }
}

/// The offset of a borrowed slice within its original text.
pub(super) fn offset_in(text: &str, part: &str) -> Option<u32> {
    // Stage-0 supports pointer casts. The slices may come from unrelated allocations.
    let (base, at) = (text.as_ptr() as usize, part.as_ptr() as usize);
    let offset = at.checked_sub(base)?;
    if offset.checked_add(part.len())? > text.len() {
        return None;
    }
    u32::try_from(offset).ok()
}

/// The marks of an item's own text when a macro wrote the item: `text` is a slice of the
/// expansion text `marks` are of, checked once by [`ItemMarks::of`] (rule 74), so a lowering
/// that takes this type reads each word's mark at its own place and no other text can be
/// lowered with these marks. The renderer writes another crate's `$crate` in an item text as
/// the word `crate` and keeps its crate in that word's mark (blaze-scope crate_roots
/// `root_mark`): a reader of the item's text alone would name the expanding crate.
#[derive(Clone, Copy, Debug)]
pub struct ItemMarks<'t> {
    text: &'t str,
    marks: TextMarks<'t>,
    /// Where `text` starts in `marks.text`.
    offset: u32,
}

impl<'t> ItemMarks<'t> {
    /// `text`'s marks, or why `text` is not a slice of the text `marks` are of.
    pub fn of(text: &'t str, marks: TextMarks<'t>) -> Result<ItemMarks<'t>, MarkMiss> {
        let len = u32::try_from(text.len()).unwrap_or(u32::MAX);
        let offset = offset_in(marks.text, text).ok_or(MarkMiss::NotInText { len })?;
        Ok(ItemMarks { text, marks, offset })
    }

    /// The item's text.
    pub fn text(&self) -> &'t str {
        self.text
    }

    /// Each marked token wholly inside the item's text: its start in the item's text and its
    /// mark, in ascending start (the column's rows are sorted and do not overlap).
    pub fn marked(&self) -> impl Iterator<Item = (u32, TextMark)> + '_ {
        let (from, len) = (self.offset, u32::try_from(self.text.len()).unwrap_or(u32::MAX));
        marks_in(self.marks.column, from, from.saturating_add(len))
    }
}

/// Item-relative marks from a rendered source's origin column.
pub(crate) fn marks_in(
    column: blaze_expand::origin_column::OriginsRef<'_>,
    from: u32,
    end: u32,
) -> impl Iterator<Item = (u32, TextMark)> + '_ {
    let (mut lo, mut hi) = (0usize, column.len());
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if column.row(mid).start < from {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    (lo..column.len())
        .map(move |i| column.row(i))
        .take_while(move |row| row.end <= end)
        .filter_map(move |row| Some((row.start.checked_sub(from)?, row.mark?)))
}

/// The marks' column of `text`, a copy of an expansion's text out of a lowered body (blaze-ladder
/// front2 locals.rs: a local item a macro call inside the body wrote, whose text has no column
/// of its own), from `marked` ([`crate::body::ZirBodyView::marks_in`]: each marked word's start in `text` and
/// its mark, ascending), written in the column's bytes (blaze-expand `OriginColumn::write`) for
/// `OriginsRef::open`. Only marks are read from it ([`ItemMarks::marked`], blaze-scope
/// `TextMarks::mark_of`); a copy has no place in its call's text, so each row's origin is
/// `TextOrigin::Made`. A row ends where its word does: `$crate`, `r#name`, a lifetime or a name
/// (identifier characters), else one character; never past the next row's start.
pub fn column_of_copy(
    text: &str,
    marked: &[(u32, TextMark)],
) -> Result<Vec<u8>, blaze_expand::origin_column::ColumnError> using alloc: Alloc<'_> {
    let mut column = blaze_expand::origin_column::OriginColumn::new_in(alloc);
    for (i, &(start, mark)) in marked.iter().enumerate() {
        let bad = blaze_expand::origin_column::ColumnError::Mark { mark: start };
        let next = match marked.get(i + 1) {
            Some(n) => usize::try_from(n.0).map_err(|_| bad)?,
            None => text.len(),
        };
        let start = usize::try_from(start).map_err(|_| bad)?;
        let rest = text.get(start..next).ok_or(bad)?;
        let lead = ["$", "r#", "'"].iter().find(|p| rest.starts_with(**p)).map_or(0, |p| p.len());
        // Adjacent marks may split one identifier. Scan each byte at most once.
        let body = rest.get(lead..).ok_or(bad)?.bytes()
            .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_')
            .count();
        let word = if lead == 0 && body == 0 {
            rest.chars().next().ok_or(bad)?.len_utf8()
        } else {
            lead + body
        };
        let end = start + word; // word is a prefix of text[start..next].
        column.push(
            start,
            end,
            blaze_expand::origin_column::TextOrigin::Made,
            Some(mark),
        )?;
    }
    let mut bytes = LinearGuard::new(Vec::new(), |bytes: Vec<u8>| bytes.drop_with(alloc));
    column.write(&mut bytes)?;
    Ok(LinearGuard::dismiss(bytes))
}

/// Where a path is read: the module its first segment is looked up in, and the crate its
/// `$crate` names when its first segment is `$crate`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PathSite {
    pub module: ItemKey,
    /// `Some` when the root is a definition's crate: `$crate`, or an opaque mark's `crate`
    /// (blaze-scope `crate_roots::root_by_mark`).
    pub dollar_crate: Option<CrateItemKey>,
}

/// A path whose mark gives it no site.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SiteRefused {
    /// `$crate` on a token no expansion wrote: the body's own text, or a call's input.
    UnmarkedDollarCrate,
    /// A relative path under an opaque mark whose definition records no module (a mark no
    /// `macro` item made): where its names are is not known, and the call's module is not
    /// taken in its place.
    OpaqueWithoutModule { krate: CrateItemKey },
}

impl core::fmt::Display for SiteRefused {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            SiteRefused::UnmarkedDollarCrate => {
                f.write_str("`$crate` outside an expansion (no mark names its crate)")
            }
            SiteRefused::OpaqueWithoutModule { krate } => {
                write!(
                    f,
                    "a relative path under a def-site mark of crate {krate:?} whose definition names no module (drive.md, \"A token keeps its mark\")"
                )
            }
        }
    }
}

/// Where a path is resolved: `mark` is its FIRST segment's token's mark (`None` for a token
/// of the text as written), `first` that segment's text, `absolute` whether it is written
/// with a leading `::` (or the lowering's `{{root}}`), `call` the module the body is in.
pub fn site_of(
    mark: Option<TextMark>,
    first: &str,
    absolute: bool,
    call: ItemKey,
) -> Result<PathSite, SiteRefused> {
    // A body has no unmarked `$crate` (blaze-expand marks every token it writes); a crate root
    // is read by blaze-scope's one resolver (token-mark-2): `$crate`, and a `crate` an
    // expansion's item text wrote for another crate's `$crate` (opaque, `root_mark`).
    if !absolute
        && first == "$crate"
        && mark.map_or(true, |m| m.transparency == Transparency::Transparent)
    {
        return Err(SiteRefused::UnmarkedDollarCrate);
    }
    let dollar_crate = match absolute {
        true => None,
        false => match root_by_mark(first, mark) {
            Root::Crate(k) => Some(k),
            Root::Here | Root::NotARoot => None,
        },
    };
    let dollar = dollar_crate.is_some();
    let module = match mark {
        Some(m) if m.transparency == Transparency::Opaque => match m.site.module {
            Some(module) => module,
            // A global path and `$crate` start at a crate, never at a module's names: the
            // module is read only for the crate it is in, the call's (the edition's extern
            // prelude), which is the body's.
            None if absolute || dollar => call,
            None => return Err(SiteRefused::OpaqueWithoutModule { krate: m.site.krate }),
        },
        Some(_) | None => call,
    };
    Ok(PathSite { module, dollar_crate })
}

/// If `mark` came from a `#[macro_export(local_inner_macros)]` macro and the path is a single
/// plain segment (`!absolute && segment_count == 1` and not a path keyword), returns the
/// defining crate to resolve the function-like macro call in (as `$crate::name!`).
///
/// Never applies to non-macro paths, multi-segment paths, absolute paths, or attribute/derive
/// paths (callers invoke this only for function-like macro calls).
pub fn local_inner_crate(
    mark: Option<TextMark>,
    first: &str,
    segment_count: usize,
    absolute: bool,
) -> Option<CrateItemKey> {
    if absolute
        || segment_count != 1
        || matches!(
            first,
            "$crate" | "crate" | "self" | "super" | "Self" | "{{root}}" | "<qualified>"
        )
    {
        return None;
    }
    mark.filter(|m| m.local_inner && m.transparency != Transparency::Transparent)
        .map(|m| m.site.krate)
}
