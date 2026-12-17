//! A path's crate root in an expansion's ITEM text, by its first segment's MARK (drive.md, "A
//! token keeps its mark"; piece token-mark-2). No spelled token: the text writes the
//! keyword `crate` where the expansion had another crate's `$crate`, and that token's row in the
//! text's origin column (blaze-expand origin_column.rs) carries the mark it resolves by.
//!
//! The rule is Rust's, one function ([`root_by_mark`]): the Reference, "Paths", "`$crate`":
//! "`$crate` is only used within macro transcribers, and can only be used as the first segment,
//! without a preceding `::`. `$crate` will expand to a path to access items from the top level
//! of the crate where the macro is defined, regardless of which crate the macro is invoked."
//! "Paths", "`crate`": "`crate` resolves the path relative to the current crate"; under a
//! macro's mark the current crate is where the mark says (the Reference, "Macros By Example",
//! "Hygiene": a `macro_rules!` is mixed site, so a plain `crate` it writes is the CALL's crate; a
//! `macro` item is definition site, so its `crate` is the definition's). So a `crate` the
//! renderer wrote for `$crate` of crate `k` carries [`root_mark`]: crate `k`'s root, opaque, and
//! the same one rule reads a `$crate`, a `crate` from a `macro` item and a plain `crate`.
//!
//! [`TextMarks`] finds a segment's mark (the segment is a slice of the text: its offset by
//! address, [`crate::expansion_origins::offset_in`]); [`remap`] carries a column into a text made
//! of copied slices of the expansion's (blaze-scope expanded_blocks.rs: a statement call's items,
//! a block's module), so a rewritten text keeps its marks. Sans-IO, no recursion; everything
//! allocated is in the caller's `alloc`.

#![forbid(unsafe_code)]

use blaze_expand::origin_column::{ColumnError, OriginColumn, OriginsRef, TextMark};
use blaze_id::CrateItemKey;
use blaze_own::cap::Vec;
use blaze_own::{Alloc, Bump};
pub use blaze_zir::body::mark_site::{MarkMiss, Root, TextMarks, root_by_mark, root_mark};

use crate::guarded::guard;

#[cfg(test)]
mod tests {
    use super::{Root, root_by_mark, root_mark};
    use blaze_expand::{DefSite, Edition, Transparency};
    use blaze_expand::origin_column::TextMark;
    use blaze_id::{ContentId, CrateItemKey};

    #[test]
    fn refuses_overflowing_copy_even_without_marks() {
        let (column, _) = super::OriginsRef::open(&[0; 8]).expect("empty origin column");
        for (from, to) in [(u32::MAX, 0), (0, u32::MAX)] {
            let copy = super::Copied { from, to, len: 1 };
            assert!(matches!(super::remap(column, &[copy], super::Alloc::global()), Err(super::ColumnError::TooLarge { .. })));
        }
    }

    /// The Reference, "Paths", "`$crate`" and "Macros By Example", "Hygiene": `$crate` names the
    /// defining crate; a `macro_rules!`'s plain `crate` the call's; the renderer's `crate` for
    /// another crate's `$crate` carries [`root_mark`] and reads as that crate. CONTROL: with a
    /// semi-opaque mark (the old meaning of a written `crate`) the third assertion fails.
    /// Expected: `test crate_roots::tests::a_root_by_its_mark ... ok`.
    #[test]
    fn a_root_by_its_mark() {
        let dep = CrateItemKey(ContentId([7; 32]));
        let rules = TextMark { site: DefSite { krate: dep, module: None }, transparency: Transparency::SemiOpaque, edition: Edition::E2021, local_inner: false, hygiene: 0 };
        let transparent = TextMark { site: DefSite { krate: dep, module: None }, transparency: Transparency::Transparent, edition: Edition::E2024, local_inner: false, hygiene: 0 };
        assert_eq!(root_by_mark("$crate", Some(rules)), Root::Crate(dep));
        let transparent = TextMark { site: DefSite { krate: dep, module: None }, transparency: Transparency::Transparent, edition: Edition::E2021, local_inner: false, hygiene: 0 };
        assert_eq!(root_by_mark("$crate", Some(transparent)), Root::Here);
        assert_eq!(root_by_mark("crate", Some(rules)), Root::Here);
        assert_eq!(root_by_mark("crate", Some(root_mark(dep, Edition::E2021))), Root::Crate(dep));
        assert_eq!(root_by_mark("$crate", Some(transparent)), Root::Here);
        assert_eq!(root_by_mark("crate", Some(transparent)), Root::Here);
        assert_eq!(root_by_mark("$crate", None), Root::Here);
        assert_eq!(root_by_mark("inner", Some(rules)), Root::NotARoot);
    }
}

/// A single macro definition an expansion writes holds `$crate` tokens from TWO DIFFERENT crates
/// (e.g. one `$crate` from crate `A` and another from crate `B` or from the expanding crate
/// `here`): a `MacroSrc` carries at most one uniform `dollar_crate` (token-mark-3), so a
/// definition mixing crates cannot be represented without silently mis-attributing one of them
/// and is refused by name. The Reference, "Macros By Example", "Hygiene": `$crate` names the
/// crate that defines the macro the token came from.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ForeignDollarCrate {
    /// A foreign crate whose `$crate` conflicts with another crate's `$crate` in the same definition.
    pub krate: CrateItemKey,
}

/// The uniform foreign crate that every `$crate` token across `slices` (each a slice of
/// `marks.text`, e.g. a `macro_rules!` body or a 2.0 `macro`'s params and body) names, relative
/// to `here` (the crate lowering the definition; token-mark-3):
/// - `Ok(None)`: no `$crate` token in `slices`, or every one names `here`;
/// - `Ok(Some(k))`: every `$crate` token in `slices` names the same foreign crate `k != here`;
/// - `Err(ForeignDollarCrate { krate })`: `slices` mix `$crate` tokens naming two different
///   crates (refused rather than silently mis-attributing either).
pub(crate) fn dollar_crate_in(marks: &TextMarks<'_>, slices: &[&str], here: CrateItemKey) -> Result<Option<CrateItemKey>, ForeignDollarCrate> {
    let mut seen: Option<CrateItemKey> = None;
    for &slice in slices {
        if !slice.contains("$crate") {
            continue;
        }
        let Some(from) = crate::expansion_origins::offset_in(marks.text, slice) else {
            continue;
        };
        let len = u32::try_from(slice.len()).unwrap_or(u32::MAX);
        let end = from.saturating_add(len);
        let (mut lo, mut hi) = (0usize, marks.column.len());
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            if marks.column.row(mid).start < from {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        let mut i = lo;
        while i < marks.column.len() {
            let row = marks.column.row(i);
            if row.start >= end {
                break;
            }
            if row.end <= end {
                let s = usize::try_from(row.start).unwrap_or(usize::MAX);
                let e = usize::try_from(row.end).unwrap_or(usize::MAX);
                if marks.text.get(s..e) == Some("$crate") {
                    let krate = match root_by_mark("$crate", row.mark) {
                        Root::Crate(k) => k,
                        Root::Here | Root::NotARoot => here,
                    };
                    match seen {
                        None => seen = Some(krate),
                        Some(prev) if prev != krate => {
                            let foreign = if krate == here { prev } else { krate };
                            return Err(ForeignDollarCrate { krate: foreign });
                        }
                        Some(_) => {}
                    }
                }
            }
            i += 1;
        }
    }
    Ok(seen.filter(|&k| k != here))
}

/// The column of an expansion text's origins (`ExpansionText::origins`), or why there is none:
/// a text whose renderer wrote a `crate` for another crate's `$crate` and keeps no column cannot
/// say which `crate` is whose, so its caller refuses it by name ([`RootsLost`]).
pub fn column_in<'a>(origins: &Result<&'a [u8], crate::expansion_origins::OriginsError>) -> Result<OriginsRef<'a>, RootsLost> {
    let bytes = origins.as_ref().map_err(|error| RootsLost::NoOrigins { error: *error })?;
    crate::expansion_origins::OriginsView::open(bytes).map(|view| view.column).map_err(|error| RootsLost::NoOrigins { error })
}

/// `column` carried into a rewritten text ([`remap`]), written and read back in place: its bytes
/// live in `alloc`, as the texts they mark do.
pub fn remapped<'a>(column: OriginsRef<'_>, copies: &[Copied], alloc: Bump<'a>) -> Result<OriginsRef<'a>, RootsLost> {
    let a = alloc.alloc();
    let moved = remap(column, copies, a).map_err(|error| RootsLost::Column { error })?;
    let mut bytes = guard(Vec::new(), a);
    with alloc = a { moved.write(&mut bytes.0) }.map_err(|error| RootsLost::Column { error })?;
    let bytes: &'a [u8] = alloc.alloc_slice_copy(&bytes.0);
    OriginsRef::open(bytes).map(|(column, _)| column).map_err(|error| RootsLost::Column { error })
}

/// Why an expansion text that writes another crate's root keeps no marks (rule: blaze-scope
/// crate_roots.rs): its `crate` tokens cannot be told apart, so the call is refused, never read
/// as the expanding crate's.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RootsLost {
    NoOrigins { error: crate::expansion_origins::OriginsError },
    Column { error: ColumnError },
}

impl core::fmt::Display for RootsLost {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            RootsLost::NoOrigins { error } => write!(f, "the expansion writes another crate's `$crate` and keeps no origin column: {error}"),
            RootsLost::Column { error } => write!(f, "the expansion writes another crate's `$crate` and its origin column does not carry over: {error}"),
        }
    }
}

/// One slice a rewritten text copied: `len` bytes from `from` in the expansion's text to `to`
/// in the new one.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Copied {
    pub from: u32,
    pub to: u32,
    pub len: u32,
}

/// `column` carried into a text made of `copies` (sorted by `to`, as written): each row wholly
/// inside a copied slice, moved with it; a row of no copied slice is not in the new text. The
/// rows stay sorted because the copies are written in order and do not overlap in the new text.
pub fn remap<'a>(column: OriginsRef<'_>, copies: &[Copied], alloc: Alloc<'a>) -> Result<OriginColumn<'a>, ColumnError> {
    let mut out = OriginColumn::new_in(alloc);
    for copy in copies {
        let copy_end = |start: u32| start.checked_add(copy.len).ok_or_else(|| ColumnError::TooLarge {
            at: usize::try_from(u64::from(start) + u64::from(copy.len)).unwrap_or(usize::MAX),
        });
        let end = copy_end(copy.from)?;
        copy_end(copy.to)?;
        // The first row at or after the slice's start.
        let (mut lo, mut hi) = (0usize, column.len());
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            if column.row(mid).start < copy.from {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        let mut i = lo;
        while i < column.len() {
            let row = column.row(i);
            if row.end > end {
                break;
            }
            // Both row endpoints lie in the copy and both copy ends fit u32.
            let shift = |at: u32| usize::try_from(at - copy.from + copy.to)
                .map_err(|_| ColumnError::TooLarge { at: usize::MAX });
            out.push(shift(row.start)?, shift(row.end)?, row.origin, row.mark)?;
            i += 1;
        }
    }
    Ok(out)
}
