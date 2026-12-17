//! `FileItems`' promises: a record reads back every value an outline holds, name for name and
//! attribute for attribute, its children walk the tree the parents say, and an entry whose
//! parent, descendants or ranges are not where they are said to be is refused.

use blaze_own::Alloc;

use crate::scratch::{ScratchString, ScratchVec, scratch_string};

use blaze_format::Aligned;
use blaze_id::ContentId;
use blaze_sim::{Broke, Config, Tape};

use super::{file, name, small};
use crate::error::BuildError;
use crate::file_items::{
    Attr, AttrKind, AttrSpan, ErrorOrigin, FileItems, FileItemsView, Item, ItemDetail, ItemFlags,
    SyntaxError,
};
use crate::kind::{ItemIndex, Range, WrittenVis};
use crate::path::Rename;

#[test]
fn item_flags_are_one_byte_with_only_the_low_four_bits_defined() {
    use blaze_format::Record;

    assert_eq!(core::mem::align_of::<ItemFlags>(), 1);
    assert_eq!(core::mem::size_of::<ItemFlags>(), 1);
    for byte in 0..=u8::MAX {
        let bytes = [byte];
        assert_eq!(ItemFlags::check(&bytes, &bytes).is_ok(), byte < 16);
        assert_eq!(ItemFlags::check_shallow(&bytes, &bytes).is_ok(), byte < 16);
        if let Some(flags) = ItemFlags::from_bits(byte) {
            assert_eq!(blaze_format::bytes_of_slice(&[flags]), &bytes[..]);
        }
    }
}

fn fixture_len(len: usize) -> u32 {
    let Ok(len) = u32::try_from(len) else { panic!("file fixture length exceeds u32") };
    len
}

/// A range inside an entry `len` bytes long.
fn range_in(tape: &Tape, len: u32) -> Range {
    let start = small(tape, len + 1, "range start");
    Range::new(start, start + small(tape, len - start + 1, "range len"))
}

fn maybe(tape: &Tape, len: u32, label: &'static str) -> Option<Range> {
    tape.coin(label).then(|| range_in(tape, len))
}

fn detail(tape: &Tape, len: u32) -> ItemDetail {
    let after = |first: Option<Range>, label: &'static str| {
        let start = first.map_or(0, |range| range.end);
        maybe(tape, len - start, label).map(|range| range.shifted(start))
    };
    match tape.below(9, "detail") {
        0 => ItemDetail::Fn { body_holds_items: tape.coin("holds items") },
        1 => ItemDetail::Mod { inline: tape.coin("inline"), path: maybe(tape, len, "path") },
        2 => ItemDetail::ExternCrate {
            rename: match tape.below(3, "rename") {
                0 => Rename::Same,
                1 => Rename::To(range_in(tape, len)),
                _ => Rename::Underscore,
            },
        },
        3 => {
            let path = maybe(tape, len, "path");
            ItemDetail::MacroCall { path, input: after(path, "input") }
        }
        4 => {
            let ty = maybe(tape, len, "ty");
            ItemDetail::Field { ty, default: after(ty, "default") }
        }
        5 => {
            let Ok(syntax) = u16::try_from(small(tape, 300, "syntax")) else { panic!("syntax draw exceeds u16") };
            ItemDetail::Unhandled { syntax }
        }
        6 => ItemDetail::Use { tree: maybe(tape, len, "tree") },
        7 => ItemDetail::MacroRules { exported: tape.coin("exported") },
        _ => ItemDetail::Impl,
    }
}

fn visibility(tape: &Tape, len: u32) -> WrittenVis<Range> {
    match tape.below(7, "visibility") {
        0 => WrittenVis::Private,
        1 => WrittenVis::Pub,
        2 => WrittenVis::Crate,
        3 => WrittenVis::Super,
        4 => WrittenVis::SelfOnly,
        5 => WrittenVis::In(range_in(tape, len)),
        _ => WrittenVis::WithoutIn(range_in(tape, len)),
    }
}

fn attr(tape: &Tape, text: &str, base: u32, previous: &mut u32, inner: &mut bool) -> Attr {
    let len = fixture_len(text.len()) - base;
    let mut range = range_in(tape, len - *previous).shifted(*previous);
    if range.shifted(base).get(text).is_none() {
        range = Range::new(*previous, len);
    }
    *previous = range.end;
    *inner |= tape.coin("inner");
    let kind = match tape.below(6, "attr kind") {
        0 => AttrKind::Doc,
        1 => AttrKind::Cfg,
        2 => AttrKind::CfgAttr,
        3 => AttrKind::Path { literal: range_in(tape, range.len()).shifted(range.start) },
        4 => AttrKind::MacroExport,
        _ => AttrKind::Other,
    };
    Attr { range, inner: *inner, kind }
}

/// The text each cfg attribute of `span` keeps, as `drawn` wrote it from `base`.
fn cfg_texts<'t>(drawn: &'t Drawn, span: AttrSpan, base: u32) -> impl Iterator<Item = (AttrKind, &'t str)> {
    drawn.attrs[span.to_usize()].iter().filter_map(move |attr| {
        if matches!(attr.kind, AttrKind::Cfg | AttrKind::CfgAttr) {
            Some((attr.kind, attr.range.shifted(base).of(drawn.text.0.as_str())))
        } else {
            None
        }
    })
}

fn id(tape: &Tape, label: &'static str) -> ContentId {
    let Ok(byte) = u8::try_from(small(tape, 256, label)) else { panic!("content ID draw exceeds u8") };
    ContentId([byte; 32])
}

/// One file's entries, drawn: a tree in preorder (each entry's descendants follow it, up to its
/// `end`), each entry's text its name then filler, and attributes and errors beside them.
struct Drawn {
    text: ScratchString<'static>,
    items: ScratchVec<'static, Item>,
    attrs: ScratchVec<'static, Attr>,
    file_attrs: AttrSpan,
    errors: ScratchVec<'static, SyntaxError>,
    messages: ScratchVec<'static, u8>,
    file_flags: ItemFlags,
}

fn drawn(tape: &Tape) -> Drawn {
    with alloc = blaze_own::testing::heap().alloc() {
        draw_file(tape)
    }
}

fn draw_file(tape: &Tape) -> Drawn using alloc: Alloc<'static> {
    let mut text = scratch_string(alloc);
    let mut items: ScratchVec<'static, Item> = ScratchVec::new_in(alloc);
    let mut attrs = ScratchVec::new_in(alloc);
    let mut open: ScratchVec<'static, u32> = ScratchVec::new_in(alloc);
    let count = small(tape, 12, "entries");
    for index in 0..count {
        let start = fixture_len(text.0.len());
        for _ in 0..small(tape, fixture_len(open.len()) + 1, "closed") {
            let Some(closed) = open.pop() else { panic!("closed more entries than were open") };
            let item = &mut items[ItemIndex(closed).at()];
            item.end = ItemIndex(index);
            item.range.end = start;
        }
        let named = tape.coin("named");
        let written = name(tape);
        if named {
            text.0.push_str(written);
        }
        for _ in 0..small(tape, 40, "filler") {
            text.0.push('.');
        }
        let len = fixture_len(text.0.len()) - start;
        let attrs_at = fixture_len(attrs.len());
        let (mut previous, mut inner) = (0, false);
        for _ in 0..small(tape, 3, "attributes") {
            attrs.push(attr(tape, text.0.as_str(), start, &mut previous, &mut inner));
        }
        let attrs_end = fixture_len(attrs.len());
        let name_len = fixture_len(written.len());
        let body = maybe(tape, len, "body");
        items.push(Item {
            detail: detail(tape, len),
            parent: open.last().copied().map(ItemIndex),
            end: ItemIndex(count),
            range: Range::new(start, start + len),
            name: named.then_some(Range::new(0, name_len)),
            visibility: visibility(tape, len),
            signature: Range::new(0, body.map_or(len, |range| range.start)),
            body,
            attrs: AttrSpan { start: attrs_at, end: attrs_end },
            disambiguator: small(tape, 4, "disambiguator"),
            hash: id(tape, "hash"),
            signature_hash: id(tape, "signature hash"),
            flags: flags(tape),
        });
        open.push(index);
    }
    let text_len = fixture_len(text.0.len());
    for &index in open.iter() {
        items[ItemIndex(index).at()].range.end = text_len;
    }
    let file_at = fixture_len(attrs.len());
    let (mut previous, mut inner) = (0, true);
    for _ in 0..small(tape, 3, "file attributes") {
        attrs.push(attr(tape, text.0.as_str(), 0, &mut previous, &mut inner));
    }
    let file_attrs = AttrSpan { start: file_at, end: fixture_len(attrs.len()) };
    let (mut errors, mut messages) = (ScratchVec::new_in(alloc), ScratchVec::new_in(alloc));
    for _ in 0..small(tape, 3, "errors") {
        let start = fixture_len(messages.len());
        messages.extend_from_slice(name(tape).as_bytes());
        let message = Range::new(start, fixture_len(messages.len()));
        let origin = match tape.coin("lexer") {
            true => ErrorOrigin::Lexer,
            false => ErrorOrigin::Parser,
        };
        errors.push(SyntaxError { range: range_in(tape, text_len), origin, message });
    }
    let file_flags = flags(tape);
    Drawn { text, items, attrs, file_attrs, errors, messages, file_flags }
}

impl Drawn {
    fn parts(&self) -> FileItems<'_> {
        FileItems {
            file: file(0),
            text: self.text.0.as_str(),
            items: &self.items,
            attrs: &self.attrs,
            file_attrs: self.file_attrs,
            errors: &self.errors,
            messages: &self.messages,
            file_flags: self.file_flags,
        }
    }
}

fn flags(tape: &Tape) -> ItemFlags {
    let Ok(bits) = u8::try_from(tape.below(16, "flags")) else { panic!("flag draw exceeds u8") };
    let Some(flags) = ItemFlags::from_bits(bits) else { panic!("four low bits must be valid flags") };
    flags
}

fn oracle(what: &str) -> Broke {
    Broke::Oracle(what.into())
}

/// Refinement: every value of a drawn file reads back as written, and each entry's
/// children are exactly the entries whose parent it is.
#[test]
fn file_items_read_back_every_value() {
    blaze_sim::check(Config::cases(300), |tape| {
        let drawn = drawn(tape);
        let bytes = drawn.parts().write(blaze_own::testing::heap().alloc()).map_err(|error| Broke::Oracle(error.to_string()))?;
        let buffer = Aligned::copy_from(&bytes);
        let view = FileItemsView::read(&buffer).map_err(|error| Broke::Oracle(error.to_string()))?;
        if view.file() != file(0) || !view.items().map(|entry| entry.item).eq(drawn.items.iter().copied()) {
            return Err(oracle("a file's entries read back other than written"));
        }
        for entry in view.items() {
            let name = entry.item.name.map_or("", |name| entry.text(drawn.text.0.as_str(), name));
            if entry.name != name {
                return Err(oracle("an entry's name read back other than its text"));
            }
            if !view.attrs(&entry).eq(drawn.attrs[entry.attrs.to_usize()].iter().copied()) {
                return Err(oracle("an entry's attributes read back other than written"));
            }
            if !view.cfgs(Some(&entry.item)).eq(cfg_texts(&drawn, entry.attrs, entry.range.start)) {
                return Err(oracle("an entry's cfg attributes' texts read back other than its own bytes"));
            }
        }
        if !view.cfgs(None).eq(cfg_texts(&drawn, drawn.file_attrs, 0)) {
            return Err(oracle("the file's cfg attributes' texts read back other than its own bytes"));
        }
        if !view.file_attrs().eq(drawn.attrs[drawn.file_attrs.to_usize()].iter().copied())
            || !view.errors().eq(drawn.errors.iter().copied())
        {
            return Err(oracle("the file's attributes or errors read back other than written"));
        }
        // The roll-up: the file's flags are its own and every entry's, and the flagged entries
        // are exactly those with a flag.
        let all = drawn.items.iter().fold(drawn.file_flags, |flags, item| flags | item.flags);
        let indices = (0..fixture_len(drawn.items.len())).map(ItemIndex);
        let entries = indices.clone().zip(drawn.items.iter());
        let flagged = entries.clone().filter(|(_, item)| !item.flags.is_empty()).map(|(index, item)| (index, item.flags));
        if view.flags() != all
            || view.own_flags() != drawn.file_flags
            || !view.flagged().eq(flagged.clone())
            || crate::flags_of_files([&view, &view]) != all
            || !crate::flagged_in_files([&view]).map(|(_, index, flags)| (index, flags)).eq(flagged)
        {
            return Err(oracle("a file's flags roll up other than its entries'"));
        }
        for error in drawn.errors.iter() {
            if view.message(error).as_bytes() != &drawn.messages[error.message.to_usize()] {
                return Err(oracle("an error's message read back other than written"));
            }
        }
        let parents = indices.map(Some);
        for parent in core::iter::once(None).chain(parents) {
            let written = entries.clone().filter(|(_, item)| item.parent == parent).map(|(index, _)| index);
            if !view.children(parent).map(|(index, _)| index).eq(written) {
                return Err(Broke::Oracle(format!("the children of {parent:?} are not the entries it parents")));
            }
        }
        Ok(())
    });
}

/// WHAT [`AttrRow`] 2 COSTS (D191: a cfg attribute's text for plan time): no byte a row (its
/// text is in the `literal` slot version 1 left zero), and a file with no `#[cfg]` or
/// `#[cfg_attr]` keeps no byte of text: its names table is its entries' names, as before. The
/// control: the same file with its cfg attributes kept holds exactly their bytes more.
///
/// [`AttrRow`]: crate::file_items::AttrRow
#[test]
fn a_cfg_attributes_text_is_the_only_byte_it_adds() {
    assert_eq!(core::mem::size_of::<crate::file_items::AttrRow>(), 20, "two ranges, `inner`, the kind and 2 bytes of padding: version 1's size");
    blaze_sim::check(Config::cases(200), |tape| {
        let mut drawn = drawn(tape);
        let names: usize = drawn.items.iter().map(|item| item.name.map_or(0, |name| crate::column::wide(name.len()))).sum();
        let texts: usize = drawn
            .items
            .iter()
            .map(|item| cfg_texts(&drawn, item.attrs, item.range.start).map(|(_, text)| text.len()).sum::<usize>())
            .sum::<usize>()
            + cfg_texts(&drawn, drawn.file_attrs, 0).map(|(_, text)| text.len()).sum::<usize>();
        let names_len = |drawn: &Drawn| -> Result<usize, Broke> {
            let bytes = drawn.parts().write(blaze_own::testing::heap().alloc()).map_err(|error| Broke::Oracle(error.to_string()))?;
            let buffer = Aligned::copy_from(&bytes);
            Ok(FileItemsView::read(&buffer).map_err(|error| Broke::Oracle(error.to_string()))?.names_len())
        };
        if names_len(&drawn)? != names + texts {
            return Err(oracle("a file's names table is not its names and its cfg attributes' texts"));
        }
        for attr in drawn.attrs.iter_mut() {
            if matches!(attr.kind, AttrKind::Cfg | AttrKind::CfgAttr) {
                attr.kind = AttrKind::Other;
            }
        }
        if names_len(&drawn)? != names {
            return Err(oracle("a file with no cfg attribute keeps a byte more than its names"));
        }
        Ok(())
    });
}

/// `fn f() {}` (or any one-letter name) as one entry.
pub(super) const F: Item = Item {
    detail: ItemDetail::Fn { body_holds_items: false },
    parent: None,
    end: ItemIndex(1),
    range: Range::new(0, 9),
    name: Some(Range::new(3, 4)),
    visibility: WrittenVis::Private,
    signature: Range::new(0, 6),
    body: Some(Range::new(7, 9)),
    attrs: AttrSpan { start: 0, end: 0 },
    disambiguator: 0,
    hash: ContentId([3; 32]),
    signature_hash: ContentId([4; 32]),
    flags: ItemFlags::NONE,
};

fn write_one(item: Item) -> Result<(), BuildError> {
    let parts = FileItems {
        file: file(0),
        text: "fn f() {}",
        items: &[item],
        attrs: &[],
        file_attrs: AttrSpan { start: 0, end: 0 },
        errors: &[],
        messages: &[],
        file_flags: ItemFlags::NONE,
    };
    parts.write(blaze_own::testing::heap().alloc()).map(|_| ())
}

/// The control is written; each fault, planted in it alone, is refused by name.
#[test]
fn an_entry_out_of_place_or_past_itself_is_refused() {
    assert_eq!(write_one(F), Ok(()));
    assert_eq!(write_one(Item { body: Some(Range::new(7, 10)), ..F }), Err(BuildError::PastItem { index: 0 }));
    assert!(write_one(Item { range: Range::new(0, 20), ..F }).is_ok(), "a range past the text is not the record's to refuse");
    assert_eq!(
        write_one(Item { range: Range::new(7, 16), ..F }),
        Err(BuildError::PastItem { index: 0 }),
        "a name past the text is",
    );
    assert!(matches!(write_one(Item { parent: Some(ItemIndex(0)), ..F }), Err(BuildError::BadIndex { index: 0, .. })));
    assert!(matches!(write_one(Item { end: ItemIndex(0), ..F }), Err(BuildError::BadIndex { index: 0, .. })));
    assert!(matches!(write_one(Item { end: ItemIndex(2), ..F }), Err(BuildError::BadIndex { index: 0, .. })));
    assert!(matches!(
        write_one(Item { attrs: AttrSpan { start: 0, end: 1 }, ..F }),
        Err(BuildError::BadIndex { table: "FileItems attrs", .. })
    ));
}

/// Replace just one field in an otherwise valid record. Even the corrupted
/// buffer must pass the format checks, so rejection exercises the view.
#[test]
fn file_items_refuses_misplaced_columns_and_spans() {
    use crate::column::{NONE, at_of, at_of_record};
    use crate::file_items::FileItemsRoot;
    use blaze_format::{Record, Slice, bytes_of_slice, open};

    fn refused<T: Record>(buffer: &[u8], field: &T, value: T) {
        let Ok(at) = usize::try_from(at_of_record(field, buffer)) else { panic!("field offset exceeds usize") };
        let replacement = bytes_of_slice(core::slice::from_ref(&value));
        let mut bytes = ScratchVec::from_slice_in(buffer, blaze_own::testing::heap().alloc());
        bytes[at..at + replacement.len()].copy_from_slice(replacement);
        let changed = Aligned::copy_from(&bytes);
        assert!(open::<FileItemsRoot>(&changed).is_ok(), "well-formed fields");
        assert!(FileItemsView::read(&changed).is_err(), "accepted change at byte {at}");
    }

    let parts = FileItems {
        file: file(0),
        text: "mod m {fn f() {}fn g() {}}",
        items: &[
            Item {
                detail: ItemDetail::Mod { inline: true, path: None },
                end: ItemIndex(3),
                range: Range::new(0, 26),
                name: Some(Range::new(4, 5)),
                body: Some(Range::new(6, 26)),
                attrs: AttrSpan { start: 0, end: 2 },
                ..F
            },
            Item {
                parent: Some(ItemIndex(0)),
                end: ItemIndex(2),
                range: Range::new(7, 16),
                attrs: AttrSpan { start: 2, end: 2 },
                ..F
            },
            Item {
                parent: Some(ItemIndex(0)),
                end: ItemIndex(3),
                range: Range::new(16, 25),
                attrs: AttrSpan { start: 2, end: 2 },
                ..F
            },
        ],
        attrs: &[
            Attr { range: Range::new(0, 2), inner: false, kind: AttrKind::Cfg },
            Attr { range: Range::new(2, 4), inner: false, kind: AttrKind::Other },
        ],
        file_attrs: AttrSpan::default(),
        errors: &[
            SyntaxError { range: Range::new(3, 4), origin: ErrorOrigin::Lexer, message: Range::new(0, 1) },
            SyntaxError { range: Range::new(5, 5), origin: ErrorOrigin::Parser, message: Range::new(1, 3) },
        ],
        messages: "aé".as_bytes(),
        file_flags: ItemFlags::NONE,
    };
    let Ok(bytes) = parts.write(blaze_own::testing::heap().alloc()) else { panic!("invalid fixture tree") };
    let buffer = Aligned::copy_from(&bytes);
    assert!(FileItemsView::read(&buffer).is_ok(), "invalid control");
    let Ok(root) = open::<FileItemsRoot>(&buffer) else { panic!("invalid file items root") };
    let Ok(items) = root.items.follow(&buffer) else { panic!("invalid items column") };
    let Ok(attrs) = root.attrs.follow(&buffer) else { panic!("invalid attributes column") };
    let Ok(errors) = root.errors.follow(&buffer) else { panic!("invalid errors column") };
    let Ok(names) = root.names.follow(&buffer) else { panic!("invalid names column") };
    let names = at_of(names, &buffer);
    let field = at_of_record(&root.messages, &buffer);
    refused(&buffer, &root.messages, Slice::between(field, names, 3));
    for (word, bad) in [
        (&items[0].end, 4),
        (&items[0].end, 2),
        (&items[1].parent, NONE),
        (&items[2].parent, 1),
        (&items[2].range.start, 15),
        (&items[2].range.end, 27),
        (&items[1].signature.start, 1),
        (&items[1].body.start, 5),
        (&items[1].body.end, 10),
        (&items[1].name.start, 5),
        (&items[1].name_text.at, 0),
        (&items[1].name_text.len, u32::MAX),
        (&items[0].attrs.end, 3),
        (&items[1].attrs.start, 1),
        (&attrs[1].range.start, 1),
        (&attrs[1].range.end, 27),
        (&attrs[0].literal.start, 2),
        (&errors[0].range.start, 5),
        (&errors[1].message.start, 0),
        (&errors[1].message.end, 2),
        (&errors[1].message.end, 4),
        (&errors[1].message.end, 1),
    ] {
        refused(&buffer, word, bad);
    }
    refused(&buffer, &attrs[0].inner, true);
}
