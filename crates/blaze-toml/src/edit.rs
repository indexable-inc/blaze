//! Edits that keep every byte they do not name: each is a splice of the text at a node's byte
//! range, and [`Edit::finish`] applies them all at once to a copy.
//!
//! The rule for a new entry: in a table with its own header (or the root), it goes on its own
//! line just after the section's last entry; in an inline table, after its last entry. A table
//! made only by keys (`[a.b]`'s `a`, or `a.b = 1`'s `a`) has no one place an entry belongs, so
//! setting a key in it is refused, as is setting a key that holds a table. A new array element
//! follows the array's layout: on its own line, indented like the others, in a multi-line
//! array; after `, ` in a one-line array; a trailing comma stays a trailing comma.

use core::{alloc::Allocator, fmt};

use blaze_data::Value;
use blaze_own::{Alloc, AllocFailure, DropWith, Erased, LinearGuard, String, cap, cap::Vec, replace_linear};
use blaze_text::{Dbg, DebugForm, Put, Show, Shown, Writes as _};

use crate::{
    doc::{Document, Item, Kind, NONE, Origin, Span, high, low, narrow, widen},
    write::{TextSink, WriteError, inline, key_to},
};

/// Why an edit was refused.
pub enum EditWhat<B: Allocator> {
    /// The item is from another document.
    OtherDocument,
    NotATable { kind: Kind },
    NotAnArray { kind: Kind },
    /// The key holds a table; set its keys instead.
    IsATable,
    /// The table or array has no one place to edit: one made only by keys, or an array of
    /// tables (whose elements are headers).
    NotEditable { origin: Origin },
    Index { index: usize, len: usize },
    /// Two edits touch one range.
    Overlap { at: usize },
    /// The value has no TOML form.
    Value(WriteError<B>),
    Alloc(AllocFailure),
}

/// An edit refused: the byte offset of what it named, and why.
pub struct EditError<B: Allocator> {
    pub at: usize,
    pub what: EditWhat<B>,
}

/// `the edit at byte N: why`.
impl<B: Allocator> Show for EditError<B> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("the edit at byte ").int(self.at).str(": ");
        match &self.what {
            EditWhat::OtherDocument => out.str("the item is from another document"),
            EditWhat::NotATable { kind } => out.str(kind.name()).str(" is not a table"),
            EditWhat::NotAnArray { kind } => out.str(kind.name()).str(" is not an array"),
            EditWhat::IsATable => out.str("the key holds a table; set the keys inside it"),
            EditWhat::NotEditable { origin } => out.str("a table or array of origin ").debug(origin).str(" has no one place to edit"),
            EditWhat::Index { index, len } => out.str("index ").int(*index).str(" is past the array's ").int(*len).str(" elements"),
            EditWhat::Overlap { at } => out.str("it overlaps another edit at byte ").int(*at),
            EditWhat::Value(error) => out.show(error),
            EditWhat::Alloc(error) => out.debug(error),
        };
    }
}

/// `EditError(the edit at byte N: why)`.
impl<B: Allocator> DebugForm for EditError<B> {
    fn debug_form(&self, out: &mut dyn Put) {
        out.str("EditError(").show(self).byte(b')');
    }
}

/// The bridges `core::error::Error` needs: the text is [`Show`]'s and [`DebugForm`]'s.
impl<B: Allocator> fmt::Display for EditError<B> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&Shown(self), f)
    }
}

impl<B: Allocator> fmt::Debug for EditError<B> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&Shown(Dbg(self)), f)
    }
}

impl<B: Allocator> core::error::Error for EditError<B> {}

struct Splice {
    /// The order it was asked in, which orders two inserts at one place.
    seq: usize,
    text: cap::String,
    /// Empty only for non-assignments. Even an empty key is written as `""`.
    key: core::ops::Range<usize>,
    span: Span,
    /// A header starts before EOF, leaving NONE free for root and inline keys.
    header: u32,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Splice>() == 64);

/// Edits to one [`Document`], applied together by [`Edit::finish`].
pub struct Edit<'d, 't, 'id, B: Allocator + Clone> {
    doc: &'d Document<'t, 'id>,
    splices: Vec<Splice>,
    alloc: B,
}

impl<B: Allocator + Clone> Drop for Edit<'_, '_, '_, B> {
    #[blaze::consumes]
    fn drop(&mut self) {
        let erased = Erased::new(&self.alloc);
        let owner = erased.handle();
        replace_linear(&mut self.splices, Vec::new()).drop_with_fn(owner, |splice| splice.text.drop_with(owner));
    }
}

fn blank(b: u8) -> bool {
    b == b' ' || b == b'\t'
}

/// The comma that follows byte `at`, a value's end in an array or an inline table, past
/// blanks, newlines and comments; none when the close or another value comes first.
fn comma_after(bytes: &[u8], mut at: usize) -> Option<usize> {
    loop {
        match bytes.get(at)? {
            b' ' | b'\t' | b'\n' | b'\r' => at += 1,
            b'#' => at += bytes.get(at..)?.iter().position(|&b| b == b'\n')?,
            b',' => return Some(at),
            _ => return None,
        }
    }
}

impl<'d, 't, 'id, B: Allocator + Clone> Edit<'d, 't, 'id, B> {
    /// No edits yet to `doc`; the edits' texts and the result in `alloc`.
    pub fn new_in(doc: &'d Document<'t, 'id>, alloc: B) -> Edit<'d, 't, 'id, B> {
        Edit { doc, splices: Vec::new(), alloc }
    }

    fn mine(&self, item: &Item<'_, '_, 'id>) -> Result<(), EditError<B>> {
        match core::ptr::eq(item.doc, self.doc) {
            true => Ok(()),
            false => Err(EditError { at: item.span().start, what: EditWhat::OtherDocument }),
        }
    }

    fn text_of<V: Allocator>(&self, value: &Value<V>, at: usize, scratch: Alloc<'_>) -> Result<cap::String, EditError<B>> {
        with alloc = scratch {
            let mut text = LinearGuard::new(cap::String::new(), |s| s.drop_with(scratch));
            inline(value, &mut TextSink(&mut text, scratch), &[], self.alloc.clone())
                .map_err(|error| EditError { at, what: EditWhat::Value(error) })?;
            Ok(LinearGuard::dismiss(text))
        }
    }

    // Retained text and its outer vector must both use Edit's allocator. A clone
    // can own a different heap. Borrow only the vector mutably while the handle lives.
    fn splice(
        splices: &mut Vec<Splice>,
        owner: Alloc<'_>,
        at: usize,
        end: usize,
        #[blaze::consumes] text: cap::String,
        assignment: Option<(core::ops::Range<usize>, u32)>,
    ) -> Result<(), EditError<B>> {
        let seq = splices.len();
        // Only source offsets are bounded by the document's u32 byte limit.
        let span = Span { start: narrow(at), end: narrow(end) };
        let (key, header) = assignment.unwrap_or((0..0, NONE));
        let result = with alloc = owner { splices.try_push(Splice { seq, text, key, span, header }) };
        if let Err(refused) = result {
            refused.value.text.drop_with(owner);
            return Err(EditError { at, what: EditWhat::Alloc(refused.why) });
        }
        Ok(())
    }

    /// The value at `item` becomes `value`; `item` must be a value, an inline table or a
    /// `[ ]` array.
    pub fn replace<V: Allocator>(&mut self, item: Item<'_, '_, 'id>, value: &Value<V>) -> Result<(), EditError<B>> {
        self.mine(&item)?;
        let span = item.span();
        match item.origin() {
            Origin::Value | Origin::Inline => {}
            origin @ (Origin::Header | Origin::Implicit | Origin::Dotted) => {
                return Err(EditError { at: span.start, what: EditWhat::NotEditable { origin } });
            }
        }
        let erased = Erased::new(&self.alloc);
        let scratch = erased.handle();
        with alloc = scratch {
            let text = self.text_of(value, span.start, scratch)?;
            Self::splice(&mut self.splices, scratch, span.start, span.end, text, None)
        }
    }

    /// `key = value` in `table`: the old value replaced if there is one, else a new entry by
    /// the rule in this module's docs.
    pub fn set<V: Allocator>(&mut self, table: Item<'_, '_, 'id>, key: &str, value: &Value<V>) -> Result<(), EditError<B>> {
        self.mine(&table)?;
        let span = table.span();
        if !table.is_table() {
            return Err(EditError { at: span.start, what: EditWhat::NotATable { kind: table.kind() } });
        }
        if let Some(old) = table.get(key) {
            return match old.origin() {
                Origin::Value | Origin::Inline => self.replace(old, value),
                Origin::Header | Origin::Implicit | Origin::Dotted => Err(EditError { at: old.key_span().start, what: EditWhat::IsATable }),
            };
        }
        let erased = Erased::new(&self.alloc);
        let scratch = erased.handle();
        with alloc = scratch {
            let mut text = LinearGuard::new(cap::String::new(), |s| s.drop_with(scratch));
            match table.origin() {
                Origin::Header => {
                    let at = crate::doc::widen(crate::doc::low(table.payload()));
                    let source = self.doc.text();
                    if at == source.len() && !source.is_empty() && !source.ends_with('\n') {
                        text.push('\n');
                    }
                    let start = text.len();
                    key_to(key, &mut TextSink(&mut text, scratch));
                    let written_key = start..text.len();
                    text.push_str(" = ");
                    inline(value, &mut TextSink(&mut text, scratch), &[], self.alloc.clone())
                        .map_err(|error| EditError { at, what: EditWhat::Value(error) })?;
                    text.push('\n');
                    let header = if table.id == 0 { NONE } else { narrow(span.start) };
                    Self::splice(&mut self.splices, scratch, at, at, LinearGuard::dismiss(text), Some((written_key, header)))?;
                }
                Origin::Inline => {
                    // After the last value written in it: before a trailing comma, a comment or
                    // a newline the table closes with, so the text stays TOML whichever it has.
                    // An empty one becomes `{ k = v }`; one holding only comments keeps them intact
                    // by inserting the new entry before the closing `}`.
                    let last = low(table.payload());
                    let invalid = || EditError::<B> { at: span.start, what: EditWhat::NotEditable { origin: Origin::Inline } };
                    let close = span.end.checked_sub(1).ok_or_else(invalid)?;
                    let bare = last == 0 && self.doc.text().get(span.start + 1..close).ok_or_else(invalid)?.trim().is_empty();
                    let (at, end, lead, tail) = match last {
                        0 if bare => (span.start, span.end, "{ ", " }"),
                        0 => {
                            let bytes = self.doc.text().as_bytes();
                            let mut before_close = close;
                            while before_close > span.start + 1 && bytes.get(before_close - 1).copied().is_some_and(blank) {
                                before_close -= 1;
                            }
                            // Claim the closing delimiter so a second first entry overlaps.
                            (before_close, span.end, "", "\n")
                        }
                        at => (widen(at), widen(at), ", ", ""),
                    };
                    text.push_str(lead);
                    let start = text.len();
                    key_to(key, &mut TextSink(&mut text, scratch));
                    let written_key = start..text.len();
                    text.push_str(" = ");
                    inline(value, &mut TextSink(&mut text, scratch), &[], self.alloc.clone())
                        .map_err(|error| EditError { at, what: EditWhat::Value(error) })?;
                    text.push_str(tail);
                    if last == 0 && !bare {
                        text.push_str(self.doc.text().get(at..end).ok_or_else(invalid)?);
                    }
                    Self::splice(&mut self.splices, scratch, at, end, LinearGuard::dismiss(text), Some((written_key, NONE)))?;
                }
                origin @ (Origin::Value | Origin::Implicit | Origin::Dotted) => {
                    return Err(EditError { at: span.start, what: EditWhat::NotEditable { origin } });
                }
            }
            Ok(())
        }
    }

    /// `value` appended to `array`.
    pub fn push<V: Allocator>(&mut self, array: Item<'_, '_, 'id>, value: &Value<V>) -> Result<(), EditError<B>> {
        let len = array.len();
        self.insert(array, len, value)
    }

    /// `value` put into `array` before element `index` (at `len`, appended).
    pub fn insert<V: Allocator>(&mut self, array: Item<'_, '_, 'id>, index: usize, value: &Value<V>) -> Result<(), EditError<B>> {
        self.mine(&array)?;
        let span = array.span();
        if !array.is_array() {
            return Err(EditError { at: span.start, what: EditWhat::NotAnArray { kind: array.kind() } });
        }
        if array.origin() != Origin::Value {
            return Err(EditError { at: span.start, what: EditWhat::NotEditable { origin: array.origin() } });
        }
        let len = array.len();
        if index > len {
            return Err(EditError { at: span.start, what: EditWhat::Index { index, len } });
        }
        let erased = Erased::new(&self.alloc);
        let scratch = erased.handle();
        with alloc = scratch {
            let item = LinearGuard::new(self.text_of(value, span.start, scratch)?, |s| s.drop_with(scratch));
            let source = self.doc.text();
            let bytes = source.as_bytes();
            let invalid = || EditError::<B> { at: span.start, what: EditWhat::NotEditable { origin: Origin::Value } };
            let Some(last) = len.checked_sub(1).and_then(|i| array.at(i)) else {
                let mut text = LinearGuard::new(cap::String::new(), |s| s.drop_with(scratch));
                let close = span.end.checked_sub(1).ok_or_else(invalid)?;
                if source.get(span.start + 1..close).ok_or_else(invalid)?.trim().is_empty() {
                    text.push('[');
                    text.push_str(item.as_str());
                    text.push(']');
                    Self::splice(&mut self.splices, scratch, span.start, span.end, LinearGuard::dismiss(text), None)?;
                } else {
                    let mut before_close = close;
                    while before_close > span.start + 1 && bytes.get(before_close - 1).copied().is_some_and(blank) {
                        before_close -= 1;
                    }
                    text.push_str(item.as_str());
                    text.push('\n');
                    text.push_str(source.get(before_close..span.end).ok_or_else(invalid)?);
                    Self::splice(&mut self.splices, scratch, before_close, span.end, LinearGuard::dismiss(text), None)?;
                }
                return Ok(());
            };
            // The layout, from the element `index` names or else the last: its line's indent when
            // it starts its line.
            let model = array.at(index).unwrap_or(last).span().start;
            let line_start = line_start(bytes, model).ok_or_else(invalid)?;
            let indent = source.get(line_start..model).ok_or_else(invalid)?;
            let multi = line_start > span.start && indent.bytes().all(blank);
            let mut text = LinearGuard::new(cap::String::new(), |s| s.drop_with(scratch));
            if index < len {
                text.push_str(item.as_str());
                match multi {
                    true => {
                        text.push_str(",\n");
                        text.push_str(indent);
                    }
                    false => text.push_str(", "),
                }
                Self::splice(&mut self.splices, scratch, model, model, LinearGuard::dismiss(text), None)?;
                return Ok(());
            }
            let end = last.span().end;
            match comma_after(bytes.get(..span.end).ok_or_else(invalid)?, end) {
                Some(comma) => {
                    match multi {
                        true => {
                            text.push('\n');
                            text.push_str(indent);
                        }
                        false => text.push(' '),
                    }
                    text.push_str(item.as_str());
                    text.push(',');
                    Self::splice(&mut self.splices, scratch, comma + 1, comma + 1, LinearGuard::dismiss(text), None)?;
                }
                None => {
                    text.push(',');
                    match multi {
                        true => {
                            text.push('\n');
                            text.push_str(indent);
                        }
                        false => text.push(' '),
                    }
                    text.push_str(item.as_str());
                    Self::splice(&mut self.splices, scratch, end, end, LinearGuard::dismiss(text), None)?;
                }
            }
            Ok(())
        }
    }

    /// `item` and everything under it gone, every other byte kept:
    /// - a key/value outside inline tables: its whole line, with a comment after the value;
    /// - a key/value in an inline table: the entry and one comma beside it (`{}` when it was
    ///   the only one);
    /// - a table made by headers or by dotted keys, an array of tables or an element of one:
    ///   the section of every header at or under it (from the header's line through its last
    ///   entry's line) and the line of every key/value under it outside those sections.
    ///
    /// A table made by dotted keys has no text but its keys: removing `b` of `a.b = 1`, the
    /// only key under `a`, removes `a` too. A table with a header stays, empty.
    ///
    /// Refused: the root, an array's element, and a table made by dotted keys inside an inline
    /// table, or a key under one (`x.y` of `{ x.y = 1 }`), whose entries need not be together.
    pub fn remove(&mut self, item: Item<'_, '_, 'id>) -> Result<(), EditError<B>> {
        self.mine(&item)?;
        let at = item.span().start;
        let Some(parent) = item.parent() else {
            return Err(EditError { at, what: EditWhat::NotEditable { origin: item.origin() } });
        };
        let mut enclosing = parent;
        while enclosing.kind() == Kind::Table && enclosing.origin() == Origin::Dotted {
            match enclosing.parent() {
                Some(up) => enclosing = up,
                None => break,
            }
        }
        match enclosing.origin() {
            // An array's element: arrays written `[ ]` are closed, and an element of an array
            // of tables is a table with a header (`Origin::Header` on the array).
            Origin::Value => Err(EditError { at, what: EditWhat::NotEditable { origin: Origin::Value } }),
            Origin::Inline => match parent.origin() == Origin::Inline && item.origin() != Origin::Dotted {
                true => self.remove_inline_entry(item, parent),
                false => Err(EditError { at, what: EditWhat::NotEditable { origin: Origin::Dotted } }),
            },
            Origin::Header | Origin::Dotted | Origin::Implicit => self.remove_lines(item),
        }
    }

    /// An inline table's entry and a comma beside it. Which comma is read from the text, not
    /// from the entry's place among its siblings: an entry of a dotted table (`a.c` after `x`
    /// in `{ a.b = 1, x = 2, a.c = 3 }`) stands between siblings, and a TOML 1.1 table has
    /// comments, newlines and a trailing comma between its entries.
    fn remove_inline_entry(&mut self, item: Item<'_, '_, 'id>, table: Item<'_, '_, 'id>) -> Result<(), EditError<B>> {
        let bytes = self.doc.text().as_bytes();
        let start = item.key_span().start;
        let end = item.span().end;
        let invalid = || EditError::<B> { at: start, what: EditWhat::NotEditable { origin: Origin::Inline } };
        let erased = Erased::new(&self.alloc);
        let scratch = erased.handle();
        with alloc = scratch {
            let mut text = LinearGuard::new(cap::String::new(), |s| s.drop_with(scratch));
            if let Some(comma) = comma_after(bytes, end) {
                // TOML 1.1 also allows comments before the separator.
                let gap = self.doc.text().get(end..comma).ok_or_else(invalid)?;
                if gap.contains('#') {
                    text.push_str(gap);
                }
                // The comma after it, and the blanks up to what follows.
                let mut until = comma + 1;
                while bytes.get(until).copied().is_some_and(blank) {
                    until += 1;
                }
                Self::splice(&mut self.splices, scratch, start, until, LinearGuard::dismiss(text), None)?;
            } else if high(table.payload()) != 0 {
                let before = widen(high(table.payload()));
                // The last written, with no comma after: the comma before it goes, and what
                // stood between the two (a comment, a newline) stays, less the entry's indent.
                let comma = comma_after(bytes.get(..start).ok_or_else(invalid)?, before).ok_or_else(invalid)?;
                let kept = self.doc.text().get(comma + 1..start).ok_or_else(invalid)?.trim_end_matches([' ', '\t']);
                text.push_str(kept);
                Self::splice(&mut self.splices, scratch, comma, end, LinearGuard::dismiss(text), None)?;
            } else {
                // The only one: `{}` in the table's place, unless a comment stands in it too.
                let span = table.span();
                let source = self.doc.text();
                let close = span.end.checked_sub(1).ok_or_else(invalid)?;
                let alone = source.get(span.start + 1..start).ok_or_else(invalid)?.trim().is_empty()
                    && source.get(end..close).ok_or_else(invalid)?.trim().is_empty();
                match alone {
                    true => {
                        text.push_str("{}");
                        Self::splice(&mut self.splices, scratch, span.start, span.end, LinearGuard::dismiss(text), None)?;
                    }
                    false => {
                        // Keep the comment but claim the close so an insertion at `end`
                        // cannot add a comma after the removed entry.
                        text.push_str(source.get(end..span.end).ok_or_else(invalid)?);
                        Self::splice(&mut self.splices, scratch, start, span.end, LinearGuard::dismiss(text), None)?;
                    }
                }
            }
            Ok(())
        }
    }

    /// The section of every header table at or under `item` and the line of every key/value
    /// at or under it, walked by the node columns without recursion; a line inside a removed
    /// section goes with the section.
    fn remove_lines(&mut self, item: Item<'_, '_, 'id>) -> Result<(), EditError<B>> {
        let nodes = &self.doc.nodes;
        let bytes = self.doc.text().as_bytes();
        let invalid = || EditError::<B> { at: item.span().start, what: EditWhat::NotEditable { origin: item.origin() } };
        let top = item.id;
        let mut at = top;
        let erased = Erased::new(&self.alloc);
        let scratch = erased.handle();
        with alloc = scratch {
            let mut ranges = LinearGuard::new(Vec::new(), |v| v.drop_with(scratch));
            loop {
                let row = nodes.get(widen(at)).ok_or_else(invalid)?;
                let (kind, origin) = (*row.kind, *row.origin);
                let span = row.span.range();
                match origin {
                    Origin::Header if kind == Kind::Table => {
                        let start = line_start(bytes, span.start).ok_or_else(invalid)?;
                        ranges.try_push((start, widen(low(*row.payload))))
                            .map_err(|err| EditError { at: start, what: EditWhat::Alloc(err.why) })?;
                    }
                    // A key/value starts its line (TOML puts each on its own line), after blanks;
                    // its key's first part is where the line's text starts.
                    Origin::Value | Origin::Inline => {
                        let start = line_start(bytes, row.key_span.range().start).ok_or_else(invalid)?;
                        ranges.try_push((start, line_end(bytes, span.end)))
                            .map_err(|err| EditError { at: start, what: EditWhat::Alloc(err.why) })?;
                    }
                    Origin::Header | Origin::Implicit | Origin::Dotted => {}
                }
                // Headers and key/values sit under tables and arrays of tables made by headers or
                // keys, never under a value or an inline table.
                let into = matches!(kind, Kind::Table | Kind::Array) && !matches!(origin, Origin::Value | Origin::Inline);
                let first = *row.first_child;
                if into && first != NONE {
                    at = first;
                    continue;
                }
                loop {
                    if at == top {
                        // Acquire space for the whole removal before publishing its first splice.
                        self.splices.try_reserve(ranges.len()).map_err(|error| EditError {
                            at: item.span().start,
                            what: EditWhat::Alloc(error),
                        })?;
                        ranges.as_mut_slice().sort_unstable();
                        let mut done = 0;
                        for (start, end) in ranges.as_slice() {
                            if *start < done {
                                // Inside a section already removed.
                                continue;
                            }
                            Self::splice(&mut self.splices, scratch, *start, *end, cap::String::new(), None)?;
                            done = *end;
                        }
                        return Ok(());
                    }
                    let row = nodes.get(widen(at)).ok_or_else(invalid)?;
                    let next = *row.next_sibling;
                    if next != NONE {
                        at = next;
                        break;
                    }
                    at = *row.parent;
                }
            }
        }
    }

    /// The text with every edit applied, in the edits' allocator.
    pub fn finish(self) -> Result<String<B>, EditError<B>> {
        let source = self.doc.text();
        // Validate ranges and assignments before allocating the result. Two insertions
        // at one position can share bytes but cannot both define the same TOML key.
        let erased = Erased::new(&self.alloc);
        let scratch = erased.handle();
        with alloc = scratch {
            // Sort references so Edit retains every linear text for teardown.
            let mut ordered = LinearGuard::new(Vec::<&Splice>::new(), |v| v.drop_with(scratch));
            for splice in self.splices.as_slice() {
                ordered.try_push(splice).map_err(|err| EditError {
                    at: widen(splice.span.start),
                    what: EditWhat::Alloc(err.why),
                })?;
            }
            ordered.as_mut_slice().sort_unstable_by_key(|s| (s.span.start, s.seq));
            let mut keys = LinearGuard::new(Vec::new(), |v| v.drop_with(scratch));
            let mut done = 0;
            let mut previous = 0..0;
            for &splice in ordered.as_slice() {
                let span = splice.span.range();
                let at = span.start;
                if at < done || source.get(span.clone()).is_none() {
                    return Err(EditError { at, what: EditWhat::Overlap { at: done } });
                }
                if !splice.key.is_empty() {
                    // A removed section ends exactly where an append would put its new key.
                    // Without the header, that key would belong to the preceding table.
                    if splice.header != NONE && previous.contains(&widen(splice.header)) {
                        return Err(EditError { at, what: EditWhat::Overlap { at: previous.start } });
                    }
                    let key = splice.text.as_str().get(splice.key.clone())
                        .ok_or(EditError { at, what: EditWhat::Overlap { at: done } })?;
                    keys.try_push((at, key))
                        .map_err(|err| EditError { at, what: EditWhat::Alloc(err.why) })?;
                }
                done = span.end;
                if !span.is_empty() {
                    previous = span;
                }
            }
            keys.as_mut_slice().sort_unstable();
            for pair in keys.as_slice().windows(2) {
                if let [left, right] = pair {
                    if left == right {
                        let at = left.0;
                        return Err(EditError { at, what: EditWhat::Overlap { at } });
                    }
                }
            }
            let mut out = String::new_in(self.alloc.clone());
            done = 0;
            for &splice in ordered.as_slice() {
                let at = widen(splice.span.start);
                let gap = source.get(done..at).ok_or(EditError { at, what: EditWhat::Overlap { at: done } })?;
                out.try_push_str(gap).map_err(|error| EditError { at: done, what: EditWhat::Alloc(error) })?;
                out.try_push_str(splice.text.as_str()).map_err(|error| EditError { at, what: EditWhat::Alloc(error) })?;
                done = widen(splice.span.end);
            }
            let tail = source.get(done..).ok_or(EditError { at: done, what: EditWhat::Overlap { at: done } })?;
            out.try_push_str(tail).map_err(|error| EditError { at: done, what: EditWhat::Alloc(error) })?;
            Ok(out)
        }
    }
}

/// The start of the line `at` is on.
fn line_start(bytes: &[u8], at: usize) -> Option<usize> {
    Some(bytes.get(..at)?.iter().rposition(|&b| b == b'\n').map_or(0, |i| i + 1))
}

/// Past the rest of the line from `from`: blanks, a comment, and the newline.
fn line_end(bytes: &[u8], from: usize) -> usize {
    let mut i = from;
    while bytes.get(i).copied().is_some_and(blank) {
        i += 1;
    }
    if bytes.get(i) == Some(&b'#') {
        while bytes.get(i).is_some_and(|&b| b != b'\n') {
            i += 1;
        }
    }
    if bytes.get(i) == Some(&b'\r') {
        i += 1;
    }
    if bytes.get(i) == Some(&b'\n') {
        i += 1;
    }
    i
}
