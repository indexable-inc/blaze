//! An item declared inside a body has no independent names-record row. Identify
//! its source by its lexical chain of declarations under the nearest item or
//! member that does have a row. A macro preceding the declaration can change
//! the checker's ordinal by contributing more declarations, but cannot change
//! the ordinal of the declarations actually written in the enclosing text.

use super::{Anchor, LibKey, NamesSource, PositionGap, PositionSource, Start, checker_of, position_at, text_span};
use blaze_zir::file_items::OutlineScratch;
use blaze_zir::nested::{NestedEnd, NestedKind};
use blaze_id::{ContentId, CrateItemKey};
use blaze_mem::{Frame, Tag};
use blaze_own::{Alloc, Erased, cap::Vec};
use crate::guarded::Covariant;
use blaze_surface::{Edition, Range};
use blaze_typeck::ItemKey;

#[derive(Clone, Copy)]
enum Find {
    Declaration(u32),
    Key(ItemKey),
}

fn local_tag(kind: NestedKind) -> Option<&'static str> {
    match kind {
        NestedKind::Fn => Some("written local fn"),
        NestedKind::Const => Some("written local const"),
        NestedKind::Static => Some("written local static"),
        NestedKind::Impl | NestedKind::Use | NestedKind::ExternCrate
        | NestedKind::Struct | NestedKind::Enum | NestedKind::Union | NestedKind::Trait
        | NestedKind::TypeAlias | NestedKind::Mod | NestedKind::MacroRules
        | NestedKind::Macro | NestedKind::ExternBlock => None,
    }
}

/// Walk only declarations nested in this one body. For a known source byte
/// descend along its containing declarations only. For a key keep a second
/// match as a refusal, as for a library key whose first 16 bytes collide.
fn find(
    krate: CrateItemKey, top: LibKey, text: &str, edition: Edition, seek: Find, alloc: Alloc<'_>,
) -> Result<Option<(LibKey, u32)>, PositionGap> {
    let mut bodies = Covariant::new(Vec::new(), alloc);
    with alloc = alloc { bodies.push((top, 0u32, text)); }
    let mut found = None;
    let mut scratch = OutlineScratch::new_in(alloc);
    while let Some((parent, base, body)) = bodies.pop() {
        let nested = with alloc = alloc { blaze_zir::nested::scan(body) };
        if nested.end != NestedEnd::Whole {
            return Err(PositionGap::NoItem);
        }
        let mut ranks = blaze_hash::HashMap::new_in(alloc);
        for entry in nested.items.iter() {
            let Some(tag) = local_tag(entry.kind) else { continue };
            let at = base.checked_add(entry.range.start).ok_or(PositionGap::PastText)?;
            if matches!(seek, Find::Declaration(byte) if byte < at) {
                break;
            }
            let part = text_span(body, entry.range.start, entry.range.end).ok_or(PositionGap::PastText)?;
            let declaration = scratch.outline_item(part, edition, alloc);
            let item = declaration.items().first().ok_or(PositionGap::NoItem)?;
            let name = item.name.map(|r| item.text(part, r)).unwrap_or("_");
            let ordinal = ranks.entry((tag, name)).or_insert(0u32);
            let mut key = blaze_scope::task::key_of(krate, parent, tag, name, *ordinal);
            *key.0.0.get_mut(8).ok_or(PositionGap::NoItem)? |= LibKey::INNER;
            *ordinal = ordinal.checked_add(1).ok_or(PositionGap::NoItem)?;
            match seek {
                Find::Declaration(byte) if byte == at => return Ok(Some((key, at))),
                Find::Declaration(byte) if byte >= base.checked_add(entry.range.end).ok_or(PositionGap::PastText)? => continue,
                Find::Key(id) if checker_of(key) == id => {
                    if found.replace((key, at)).is_some() {
                        return Err(PositionGap::NoItem);
                    }
                }
                Find::Declaration(_) | Find::Key(_) => {}
            }
            // A nested body is a strict subrange. The total work list cannot
            // exceed the number of declarations in the top item's text.
            if part.len() >= body.len() {
                return Err(PositionGap::PastText);
            }
            with alloc = alloc { bodies.push((key, at, part)); }
        }
    }
    Ok(found)
}

/// The source key of the written local declared at byte `declaration` of `top`'s text (the
/// lowering's start of it), and the byte its site counts from: [`first_token`] of it, the start
/// [`find`] and the cold reading ([`in_source`]) give the same declaration.
pub(super) fn key_at<'n, S: NamesSource<'n>>(names: S, krate: usize, top: Anchor<'n>, declaration: u32, alloc: Alloc<'_>) -> Result<(LibKey, u32), PositionGap> {
    let text = top.text(names).ok_or(PositionGap::NoItem)?;
    let key = names.crate_key(krate).ok_or(PositionGap::NoItem)?;
    let edition = names.edition_of(krate).ok_or(PositionGap::NoItem)?;
    let first = first_token(text, declaration).ok_or(PositionGap::PastText)?;
    find(key, top.lib(), text, edition, Find::Declaration(first), alloc)?.ok_or(PositionGap::NoItem)
}

/// THE WRITTEN-LOCAL START RULE: the first byte of the first token at or after byte `byte` of
/// `text`, past whitespace and comments, doc comments among them. A local item as the lowering
/// ranges it starts at its first outer attribute, and a doc comment is one (the Reference,
/// "Comments", "Doc comments": `///` is the attribute `#[doc = ".."]`); the text scan [`find`]
/// keys declarations by (blaze-zir nested.rs `scan`) reads comments as whitespace, so
/// its declaration starts at the first token after them. curve25519-dalek 4.1.3's `fn m`, local
/// to `<&FieldElement51 as Mul>::mul` (field.rs:116, two `///` lines, then
/// `#[inline(always)]`), was ranged from its comment and matched no declaration of the scan, so
/// its overflow check had no `Location` (tempo's tests, t1530: 42 not run). The site of a
/// written local counts from this byte, warm ([`super::caller_site`], [`super::source_position`])
/// and cold ([`in_source`]) alike. Whitespace is Rust's (`Pattern_White_Space`, the Reference,
/// "Whitespace"); a block comment nests ("Comments"). `None`: `byte` is past the text or inside
/// a char, a block comment is not closed, or no token follows.
pub(super) fn first_token(text: &str, byte: u32) -> Option<u32> {
    let mut at = usize::try_from(byte).ok()?;
    // Each turn moves past at least one char; the text bounds the turns.
    for _ in 0..=text.len() {
        let rest = text.get(at..)?;
        let next = rest.as_bytes().get(1).copied();
        match rest.chars().next()? {
            c if matches!(c, '\t' | '\n' | '\u{b}' | '\u{c}' | '\r' | ' ' | '\u{85}' | '\u{200e}' | '\u{200f}' | '\u{2028}' | '\u{2029}') => at += c.len_utf8(),
            '/' if next == Some(b'/') => at += rest.find('\n').unwrap_or(rest.len()),
            '/' if next == Some(b'*') => {
                let bytes = rest.as_bytes();
                let mut depth = 0u32;
                let mut i = 0usize;
                loop {
                    match (bytes.get(i).copied(), bytes.get(i + 1).copied()) {
                        (Some(b'/'), Some(b'*')) => {
                            depth += 1;
                            i += 2;
                        }
                        (Some(b'*'), Some(b'/')) => {
                            depth -= 1;
                            i += 2;
                            if depth == 0 {
                                break;
                            }
                        }
                        (Some(_), Some(_)) => i += 1,
                        (None, _) | (Some(_), None) => return None,
                    }
                }
                at += i;
            }
            _ => return u32::try_from(at).ok(),
        }
    }
    None
}

/// Collects every written local declaration inside `top`'s `text` into `out`, marking a key
/// `None` on collision so [`in_source`] preserves exact ambiguity refusal.
fn collect_all<'n>(
    krate: CrateItemKey,
    top: LibKey,
    text: &str,
    edition: Edition,
    out: &mut blaze_hash::HashMap<ItemKey, Option<(LibKey, u32)>, Alloc<'n>>,
    alloc: Alloc<'_>,
    scratch: &mut OutlineScratch<'_>,
    outline_frame: &mut Frame,
) -> Result<(), PositionGap> {
    let mut bodies = Covariant::new(Vec::new(), alloc);
    with alloc = alloc { bodies.push((top, 0u32, text)); }
    while let Some((parent, base, body)) = bodies.pop() {
        let nested = with alloc = alloc { blaze_zir::nested::scan(body) };
        if nested.end != NestedEnd::Whole {
            return Err(PositionGap::NoItem);
        }
        let mut ranks = blaze_hash::HashMap::new_in(alloc);
        for entry in nested.items.iter() {
            let Some(tag) = local_tag(entry.kind) else { continue };
            let at = base.checked_add(entry.range.start).ok_or(PositionGap::PastText)?;
            let start = usize::try_from(entry.range.start).map_err(|_| PositionGap::PastText)?;
            let end = usize::try_from(entry.range.end).map_err(|_| PositionGap::PastText)?;
            let part = body.get(start..end).ok_or(PositionGap::PastText)?;
            let name = {
                let erased = Erased::new(&*outline_frame);
                let declaration = scratch.outline_item(part, edition, erased.handle());
                let item = declaration.items().first().ok_or(PositionGap::NoItem)?;
                item.name.map(|r| item.text(part, r)).unwrap_or("_")
            };
            // The name borrows the source text, so no outline allocation survives the reset.
            outline_frame.reset();
            let ordinal = ranks.entry((tag, name)).or_insert(0u32);
            let mut key = blaze_scope::task::key_of(krate, parent, tag, name, *ordinal);
            *key.0.0.get_mut(8).ok_or(PositionGap::NoItem)? |= LibKey::INNER;
            *ordinal = ordinal.checked_add(1).ok_or(PositionGap::NoItem)?;
            let id = checker_of(key);
            out.entry(id).and_modify(|slot| *slot = None).or_insert(Some((top, at)));
            if part.len() >= body.len() {
                return Err(PositionGap::PastText);
            }
            with alloc = alloc { bodies.push((key, at, part)); }
        }
    }
    Ok(())
}

impl<'n> crate::front2::source::Records<'n> {
    pub(in crate::front2) fn scan_local_starts<'a>(
        &'n self, krate: usize, map_alloc: Alloc<'a>,
    ) -> Result<blaze_hash::HashMap<ItemKey, Option<(LibKey, u32)>, Alloc<'a>>, PositionGap> {
        let names = self;
        let key = names.crate_key(krate).ok_or(PositionGap::NoItem)?;
        let edition = names.edition_of(krate).ok_or(PositionGap::NoItem)?;
        let mut out = blaze_hash::HashMap::new_in(map_alloc);
        // Written locals have no FileItems rows. Reuse one parser's columns
        // across all declaration fragments, independent of both reset frames.
        let mut scratch = OutlineScratch::new_in(map_alloc);
        let mut scan_frame = Frame::new(Tag::Parse).map_err(|_| PositionGap::NoItem)?;
        let mut outline_frame = Frame::new(Tag::Parse).map_err(|_| PositionGap::NoItem)?;
        names.enclosing_keys(krate, |lib| {
            let anchor = Anchor::from_lib(names, lib).ok_or(PositionGap::NoItem)?;
            let text = anchor.text(names).ok_or(PositionGap::NoItem)?;
            {
                let erased = Erased::new(&scan_frame);
                collect_all(key, lib, text, edition, &mut out, erased.handle(), &mut scratch, &mut outline_frame)?;
            }
            scan_frame.reset();
            Ok(())
        })?;
        if !self.log().is_empty() {
            return Err(PositionGap::NoItem);
        }
        Ok(out)
    }
}

/// A written local's key can arrive before its enclosing body is checked.
pub(super) fn in_source<'n, S: PositionSource<'n>>(
    names: S, krate: usize, wanted: ItemKey, site: u32, alloc: Alloc<'_>,
) -> Result<(u32, u32), PositionGap> {
    let key = names.crate_key(krate).ok_or(PositionGap::NoItem)?;
    let edition = names.edition_of(krate).ok_or(PositionGap::NoItem)?;
    let (top, old_start) = match names.cached_local_start(krate, wanted) {
        Some(hit) => {
            let (lib, start) = hit?;
            (Anchor::from_lib(names, lib).ok_or(PositionGap::NoItem)?, start)
        }
        None => {
            let mut found = None;
            let mut scan_frame = Frame::new(Tag::Parse).map_err(|_| PositionGap::NoItem)?;
            names.enclosing_keys(krate, |lib| {
                let anchor = Anchor::from_lib(names, lib).ok_or(PositionGap::NoItem)?;
                let text = anchor.text(names).ok_or(PositionGap::NoItem)?;
                let hit = {
                    let erased = Erased::new(&scan_frame);
                    find(key, lib, text, edition, Find::Key(wanted), erased.handle())?
                };
                scan_frame.reset();
                if let Some((_, start)) = hit {
                    if found.replace((anchor, start)).is_some() {
                        return Err(PositionGap::NoItem);
                    }
                }
                Ok(())
            })?;
            found.ok_or(PositionGap::NoItem)?
        }
    };
    let place = top.placement(names, alloc)?;
    let start = match place.2 {
        Start::Copied(_, body) => find(key, top.lib(), body, edition, Find::Key(wanted), alloc)?.ok_or(PositionGap::NoItem)?.1,
        Start::Byte(_) | Start::Entry(..) | Start::Invocation(_) | Start::CallItem(..)
        | Start::CopiedCall(..) | Start::MemberInvocation(..) => old_start,
    };
    position_at(names, place, start.checked_add(site).ok_or(PositionGap::PastText)?, alloc)
}

/// Only for fragments without a usable call origin. Prove ownership by the exact
/// key assigned by `blaze_scope::resolve::prepare_block`. Missing origins alone
/// prove nothing, and even a user-written module can have the renderer's name.
fn block_body_of<'n, S: PositionSource<'n>>(
    names: S, krate: usize, fragment: LibKey,
) -> Result<LibKey, PositionGap> {
    let crate_key = names.crate_key(krate).ok_or(PositionGap::NoItem)?;
    let mut parent = None;
    names.enclosing_keys(krate, |lib| {
        if blaze_scope::task::key_of(crate_key, lib, "blocks", "", 0) == fragment {
            if parent.replace(lib).is_some() {
                return Err(PositionGap::NoItem);
            }
        }
        Ok(())
    })?;
    parent.ok_or(PositionGap::NoFile)
}

/// A macro call written in a block of a body, placed in that body's own text. The names
/// library writes a source body's blocks as module text without a call origin
/// (resolve.rs `prepare_block`), so a call written there
/// (tempo's `#[derive(serde::Serialize)] struct BlockRef` in `fn serialize`; rand's
/// `const _: () = unsafe { impl_fill!(..) };`) has its site in the text the block's
/// rendering copied it from. `text` is the fragment `fragment`'s text and `at` gives a byte of
/// it (the call's site, `invoked_at`, read only for a body's blocks); the answer is the byte of
/// the body's text it was copied from, the body's text rendered again today (`module_text`,
/// the one renderer). A missing origin with no matching body remains `NoFile`.
/// Refused (`NoItem`): today's rendering is not the text the call was counted in, or the byte
/// is in no copied slice.
pub(super) fn block_call_site<'n, S: PositionSource<'n>>(
    names: S, krate: usize, fragment: LibKey, text: &str, at: impl FnOnce() -> Result<u32, PositionGap>, alloc: Alloc<'_>,
) -> Result<(Anchor<'n>, u32), PositionGap> {
    let lib = block_body_of(names, krate, fragment)?;
    let body = Anchor::from_lib(names, lib).ok_or(PositionGap::NoItem)?;
    let written = body.text(names).ok_or(PositionGap::NoItem)?;
    Ok((body, copied_from(written, text, at()?, alloc)?))
}

/// The byte of `body` that byte `at` of its blocks' module text `rendered` was copied from:
/// `body` rendered again (`blaze_scope::blocks::module_text`) must be `rendered`, else the
/// byte would be counted in another text (refused, `NoItem`, as a byte in no copied slice).
fn copied_from(body: &str, rendered: &str, at: u32, alloc: Alloc<'_>) -> Result<u32, PositionGap> {
    let nested = with alloc = alloc { blaze_zir::nested::scan(body) };
    if nested.end != NestedEnd::Whole {
        return Err(PositionGap::NoItem);
    }
    let mut copies = Covariant::new(Vec::new(), alloc);
    let today = blaze_scope::blocks::module_text(body, &nested, &mut |c| with alloc = alloc { copies.push(c); }, alloc);
    if today.as_str() != rendered {
        return Err(PositionGap::NoItem);
    }
    for copy in copies.iter().copied() {
        let end = copy.to.checked_add(copy.len).ok_or(PositionGap::PastText)?;
        if copy.to <= at && at < end {
            return copy.from.checked_add(at - copy.to).ok_or(PositionGap::PastText);
        }
    }
    Err(PositionGap::NoItem)
}

/// The scope solver renders item statements into block modules and keys that
/// fragment from the enclosing body's library key (resolve.rs `make_blocks`).
/// A copied method still denotes the method written in the function. Locate its
/// declaration in today's rendering by outline chain, then invert the renderer's
/// copy range. Whitespace inside the enclosing body can change either offset.
pub(super) fn copied_declaration<'n, S: PositionSource<'n>>(
    names: S, krate: usize, anchor: Anchor<'n>, call: LibKey, alloc: Alloc<'_>,
) -> Result<(Anchor<'n>, ContentId), PositionGap> {
    let original = names.expansion_text(krate, call).ok_or(PositionGap::NoFile)?;
    let edition = names.edition_of(krate).ok_or(PositionGap::NoFile)?;
    let lib = block_body_of(names, krate, call)?;
    let outline = blaze_zir::file_items::outline(original, edition, alloc);
    let parent = Anchor::from_lib(names, lib).ok_or(PositionGap::NoItem)?;
    let index = match anchor {
        Anchor::Item(lib) => names.place_of(lib).ok_or(PositionGap::NoItem)?.item,
        Anchor::Member { row, .. } => row.item,
    };
    let entry = outline.items().get(usize::try_from(index.0).map_err(|_| PositionGap::NoItem)?).ok_or(PositionGap::NoItem)?;
    Ok((parent, blaze_zir::item_chain(&outline, entry, original)))
}

/// The original source range of the declaration with this outline chain in the
/// block module rendered from today's enclosing body.
pub(super) fn written_range(body: &str, chain: ContentId, edition: Edition, alloc: Alloc<'_>) -> Result<Range, PositionGap> {
    let nested = with alloc = alloc { blaze_zir::nested::scan(body) };
    if nested.end != NestedEnd::Whole {
        return Err(PositionGap::NoItem);
    }
    let mut copies = Covariant::new(Vec::new(), alloc);
    let rendered = blaze_scope::blocks::module_text(body, &nested, &mut |c| with alloc = alloc { copies.push(c); }, alloc);
    // The one item of this chain in the block module's text as rendered now: an outline of
    // this small text alone (not a lookup in a record; the items record no longer finds an item
    // by chain, lane A4). Two items of one chain is no answer.
    let outline = blaze_zir::file_items::outline(&rendered, edition, alloc);
    let mut current = None;
    for item in outline.items() {
        if blaze_zir::item_chain(&outline, item, &rendered) == chain {
            if current.is_some() {
                return Err(PositionGap::NoItem);
            }
            current = Some(item.range);
        }
    }
    let range = current.ok_or(PositionGap::NoItem)?;
    for (idx, copy) in copies.iter().copied().enumerate() {
        let end = copy.to.checked_add(copy.len).ok_or(PositionGap::PastText)?;
        if !(copy.to <= range.start && range.start < end) {
            continue;
        }
        // An expression call whose statement carries outer attributes (e.g. reth's
        // `#[expect(clippy::needless_continue)] let events = stream_select!(..);`) is rendered
        // by `expanded_blocks::render` (`Event::Call`) as two copies separated by a synthetic
        // `\n`: the statement's attributes, then the call itself (plus optional synthetic `;`).
        // Rust places a function-like call at the call's own path (past outer attributes), so
        // return the call copy's written range in `body`.
        if let Some(next) = copies.as_slice().get(idx + 1).copied()
            .filter(|next| text_span(&rendered, end, next.to) == Some("\n"))
        {
            let next_end = next.to.checked_add(next.len).ok_or(PositionGap::PastText)?;
            let tail_ok = range.end <= next_end || text_span(&rendered, next_end, range.end) == Some(";");
            if range.end > next.to && tail_ok {
                let last = next_end.min(range.end);
                let start = next.from;
                let end = start.checked_add(last - next.to).ok_or(PositionGap::PastText)?;
                return Ok(Range::new(start, end));
            }
        }
        // A `(..)` or `[..]` call is copied and then given the `;` an item-position call ends
        // with (blaze-scope expanded_blocks.rs `render`, `Event::Call`): rand's tail call
        // `const _: () = unsafe { impl_fill!(..) };` is written `impl_fill!(..);`. That `;` is
        // the renderer's, no byte of the body: the call's written range ends with its copy.
        // Before (tempo t1855d), the item's range was never inside one copy, and every
        // expression call in a block had no place (`NoItem`).
        let last = if range.end <= end {
            range.end
        } else if text_span(&rendered, end, range.end) == Some(";") {
            end
        } else {
            return Err(PositionGap::NoItem);
        };
        let start = copy.from.checked_add(range.start - copy.to).ok_or(PositionGap::PastText)?;
        let end = start.checked_add(last - range.start).ok_or(PositionGap::PastText)?;
        return Ok(Range::new(start, end));
    }
    Err(PositionGap::NoItem)
}

#[cfg(test)]
mod tests {
    use super::{NamesSource, PositionGap, block_body_of, first_token, written_range};
    use blaze_surface::{Edition, ItemKind};

    #[test]
    fn only_the_enclosing_body_fragment_key_proves_a_block() {
        let (names, _, _) = crate::front2::tables::head_tests::world_of(
            "#![no_std]\npub fn outer() { mod __blaze_block_0 {} }",
        );
        let krate = crate::must_some(names.crate_key(0), "app key");
        let mut body = None;
        crate::must_ok(names.enclosing_keys(0, |key| {
            if names.name_of(key) == Some("outer") {
                body = Some(key);
            }
            Ok(())
        }), "enclosing bodies");
        let body = crate::must_some(body, "outer holds an item");
        let fragment = blaze_scope::task::key_of(krate, body, "blocks", "", 0);
        let block = blaze_scope::task::key_of(krate, fragment, "mod", "__blaze_block_0", 0);
        let named = blaze_scope::task::key_of(krate, block, "mod", "__blaze_block_0", 0);
        assert_eq!(block_body_of(names, 0, fragment), Ok(body));
        assert_eq!(block_body_of(names, 0, block), Err(PositionGap::NoFile));
        assert_eq!(block_body_of(names, 0, named), Err(PositionGap::NoFile));
    }

    /// An expression-position macro call whose enclosing `let` carries an outer attribute
    /// (`reth_node_builder`'s `#[expect(clippy::needless_continue)] let events = stream_select!(..);`):
    /// `expanded_blocks::render` copies the attribute and the call as two disjoint slices joined by
    /// a synthetic `\n`, plus a synthetic `;`. `written_range` must locate the call's exact written
    /// span in the body (past the attribute and `let events = `), matching both paren and brace calls.
    #[test]
    fn attributed_expr_macro_call_in_body_resolves_to_call_span() {
        let alloc = blaze_own::testing::heap().alloc();
        for call in ["stream_select!(a, b)", "stream_select! { a, b }"] {
            let body = format!("fn f() {{\n    #[expect(clippy::needless_continue)]\n    let events = {call};\n}}\n");
            let nested = with alloc = alloc { blaze_zir::nested::scan(&body) };
            let rendered = blaze_scope::blocks::module_text(&body, &nested, &mut |_| {}, alloc);
            let outline = blaze_zir::file_items::outline(&rendered, Edition::E2024, alloc);
            let macro_item = crate::must_some(outline
                .items()
                .iter()
                .find(|it| it.kind() == ItemKind::MacroCall), "macro call in rendered block module");
            let chain = blaze_zir::item_chain(&outline, macro_item, &rendered);
            let range = written_range(&body, chain, Edition::E2024, alloc)
                .unwrap_or_else(|e| panic!("attributed `{call}` must resolve: {e:?}"));
            assert_eq!(&body[blaze_own::blaze_int::idx(range.start)..blaze_own::blaze_int::idx(range.end)], call);
        }
    }

    /// curve25519-dalek's shape (two `///` lines, then `#[inline(always)]`): the declaration
    /// starts at the `#`, where the text scan starts it; a nested block comment and a plain
    /// `//` are skipped too. The control: a byte already at a token is that byte. An unclosed
    /// block comment, or no token after the comments, is no answer.
    #[test]
    fn a_declaration_starts_past_its_doc_comments() {
        let text = "    /// Helper.\n    /// Bits.\n    #[inline(always)]\n    fn m() {}";
        assert_eq!(first_token(text, 4), text.find("#[inline").map(|b| crate::must_ok(u32::try_from(b), "token offset")));
        let nested = "/* a /* b */ c */ // d\n\u{2028}fn m() {}";
        assert_eq!(first_token(nested, 0), nested.find("fn").map(|b| crate::must_ok(u32::try_from(b), "token offset")));
        let at = crate::must_ok(u32::try_from(crate::must_some(text.find("fn m"), "declaration")), "declaration offset");
        assert_eq!(first_token(text, at), Some(at));
        assert_eq!(first_token("/* open /* */ fn", 0), None);
        assert_eq!(first_token("/// only a comment", 0), None);
        std::println!("a local's declaration starts past its doc comments, at its first token");
    }
}
