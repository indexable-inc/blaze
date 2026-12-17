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
use blaze_own::{String, Vec};
use blaze_text::{Dbg, DebugForm, Put, Show, Shown, Writes as _};

use crate::{
    doc::{Document, Item, Kind, NONE, Origin, low, widen},
    write::{WriteError, write_inline, write_key},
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

struct Splice<B: Allocator> {
    /// The order it was asked in, which orders two inserts at one place.
    seq: usize,
    at: usize,
    end: usize,
    text: String<B>,
    /// Canonical written key and the start of its section header, if any.
    key: Option<(core::ops::Range<usize>, Option<usize>)>,
}

/// Edits to one [`Document`], applied together by [`Edit::finish`].
pub struct Edit<'d, 't, 'id, B: Allocator + Clone> {
    doc: &'d Document<'t, 'id>,
    splices: Vec<Splice<B>, B>,
    alloc: B,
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
            b'#' => at += bytes[at..].iter().position(|&b| b == b'\n')?,
            b',' => return Some(at),
            _ => return None,
        }
    }
}

impl<'d, 't, 'id, B: Allocator + Clone> Edit<'d, 't, 'id, B> {
    /// No edits yet to `doc`; the edits' texts and the result in `alloc`.
    pub fn new_in(doc: &'d Document<'t, 'id>, alloc: B) -> Edit<'d, 't, 'id, B> {
        Edit { doc, splices: Vec::new_in(alloc.clone()), alloc }
    }

    fn mine(&self, item: &Item<'_, '_, 'id>) -> Result<(), EditError<B>> {
        match core::ptr::eq(item.doc, self.doc) {
            true => Ok(()),
            false => Err(EditError { at: item.span().start, what: EditWhat::OtherDocument }),
        }
    }

    fn text_of<V: Allocator>(&self, value: &Value<V>, at: usize) -> Result<String<B>, EditError<B>> {
        let mut text = String::new_in(self.alloc.clone());
        write_inline(value, &mut text).map_err(|error| EditError { at, what: EditWhat::Value(error) })?;
        Ok(text)
    }

    fn splice(&mut self, at: usize, end: usize, text: String<B>) {
        self.splice_entry(at, end, text, None);
    }

    fn splice_entry(&mut self, at: usize, end: usize, text: String<B>, key: Option<(core::ops::Range<usize>, Option<usize>)>) {
        let seq = self.splices.len();
        self.splices.push(Splice { seq, at, end, text, key });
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
        let text = self.text_of(value, span.start)?;
        self.splice(span.start, span.end, text);
        Ok(())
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
        let mut text = String::new_in(self.alloc.clone());
        match table.origin() {
            Origin::Header => {
                let at = crate::doc::widen(crate::doc::low(table.payload()));
                let source = self.doc.text();
                if at == source.len() && !source.is_empty() && !source.ends_with('\n') {
                    text.push('\n');
                }
                let start = text.len();
                write_key(key, &mut text);
                let written_key = start..text.len();
                text.push_str(" = ");
                write_inline(value, &mut text).map_err(|error| EditError { at, what: EditWhat::Value(error) })?;
                text.push('\n');
                let header = (table.id != 0).then_some(span.start);
                self.splice_entry(at, at, text, Some((written_key, header)));
            }
            Origin::Inline => {
                // After the last value written in it: before a trailing comma, a comment or
                // a newline the table closes with, so the text stays TOML whichever it has.
                // An empty one becomes `{ k = v }`; one holding only comments keeps them intact
                // by inserting the new entry before the closing `}`.
                let last = self.value_end_before(table.id, span.end);
                let bare = self.doc.text()[span.start + 1..span.end - 1].trim().is_empty();
                let (at, end, lead, tail) = match last {
                    Some(at) => (at, at, ", ", ""),
                    None if bare => (span.start, span.end, "{ ", " }"),
                    None => {
                        let bytes = self.doc.text().as_bytes();
                        let mut before_close = span.end - 1;
                        while before_close > span.start + 1 && blank(bytes[before_close - 1]) {
                            before_close -= 1;
                        }
                        // Claim the closing delimiter so a second first entry overlaps.
                        (before_close, span.end, "", "\n")
                    }
                };
                text.push_str(lead);
                let start = text.len();
                write_key(key, &mut text);
                let written_key = start..text.len();
                text.push_str(" = ");
                write_inline(value, &mut text).map_err(|error| EditError { at, what: EditWhat::Value(error) })?;
                text.push_str(tail);
                if last.is_none() && !bare {
                    text.push_str(&self.doc.text()[at..end]);
                }
                self.splice_entry(at, end, text, Some((written_key, None)));
            }
            origin @ (Origin::Value | Origin::Implicit | Origin::Dotted) => {
                return Err(EditError { at: span.start, what: EditWhat::NotEditable { origin } });
            }
        }
        Ok(())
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
        let item = self.text_of(value, span.start)?;
        let source = self.doc.text();
        let bytes = source.as_bytes();
        let Some(last) = array.children().last() else {
            let mut text = String::new_in(self.alloc.clone());
            if source[span.start + 1..span.end - 1].trim().is_empty() {
                text.push('[');
                text.push_str(item.as_str());
                text.push(']');
                self.splice(span.start, span.end, text);
            } else {
                let mut before_close = span.end - 1;
                while before_close > span.start + 1 && blank(bytes[before_close - 1]) {
                    before_close -= 1;
                }
                text.push_str(item.as_str());
                text.push('\n');
                text.push_str(&source[before_close..span.end]);
                self.splice(before_close, span.end, text);
            }
            return Ok(());
        };
        // The layout, from the element `index` names or else the last: its line's indent when
        // it starts its line.
        let model = array.at(index).unwrap_or(last).span().start;
        let line_start = line_start(bytes, model);
        let indent = &source[line_start..model];
        let multi = line_start > span.start && indent.bytes().all(blank);
        let mut text = String::new_in(self.alloc.clone());
        if index < len {
            text.push_str(item.as_str());
            match multi {
                true => {
                    text.push_str(",\n");
                    text.push_str(indent);
                }
                false => text.push_str(", "),
            }
            self.splice(model, model, text);
            return Ok(());
        }
        let end = last.span().end;
        match comma_after(&bytes[..span.end], end) {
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
                self.splice(comma + 1, comma + 1, text);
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
                self.splice(end, end, text);
            }
        }
        Ok(())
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
            Origin::Header | Origin::Dotted | Origin::Implicit => {
                self.remove_lines(item);
                Ok(())
            }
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
        let mut text = String::new_in(self.alloc.clone());
        if let Some(comma) = comma_after(bytes, end) {
            // TOML 1.1 also allows comments before the separator.
            let gap = &self.doc.text()[end..comma];
            if gap.contains('#') {
                text.push_str(gap);
            }
            // The comma after it, and the blanks up to what follows.
            let mut until = comma + 1;
            while bytes.get(until).copied().is_some_and(blank) {
                until += 1;
            }
            self.splice(start, until, text);
        } else if let Some(before) = self.value_end_before(table.id, start) {
            // The last written, with no comma after: the comma before it goes, and what
            // stood between the two (a comment, a newline) stays, less the entry's indent.
            let invalid = || EditError::<B> { at: start, what: EditWhat::NotEditable { origin: Origin::Inline } };
            let comma = comma_after(bytes.get(..start).ok_or_else(invalid)?, before).ok_or_else(invalid)?;
            let kept = self.doc.text().get(comma + 1..start).ok_or_else(invalid)?.trim_end_matches([' ', '\t']);
            text.push_str(kept);
            self.splice(comma, end, text);
        } else {
            // The only one: `{}` in the table's place, unless a comment stands in it too.
            let span = table.span();
            let source = self.doc.text();
            let alone = source[span.start + 1..start].trim().is_empty() && source[end..span.end - 1].trim().is_empty();
            match alone {
                true => {
                    text.push_str("{}");
                    self.splice(span.start, span.end, text);
                }
                false => {
                    // Keep the comment but claim the close so an insertion at `end`
                    // cannot add a comma after the removed entry.
                    text.push_str(&source[end..span.end]);
                    self.splice(start, span.end, text);
                }
            }
        }
        Ok(())
    }

    /// Where the last value written inside the inline table `table` before byte `limit` ends:
    /// the end of the entry before `limit`, whatever table of dotted keys it went into.
    fn value_end_before(&self, table: u32, limit: usize) -> Option<usize> {
        let nodes = &self.doc.nodes;
        let within = nodes.spans()[widen(table)].range();
        let mut last = None;
        for id in 0..nodes.spans().len() {
            let span = nodes.spans()[id].range();
            // A table of dotted keys has no text of its own; a value under it has.
            let dotted = nodes.kinds()[id] == Kind::Table && nodes.origins()[id] == Origin::Dotted;
            if !dotted && span.start > within.start && span.end <= limit && span.end < within.end {
                last = last.max(Some(span.end));
            }
        }
        last
    }

    /// The section of every header table at or under `item` and the line of every key/value
    /// at or under it, walked by the node columns without recursion; a line inside a removed
    /// section goes with the section.
    fn remove_lines(&mut self, item: Item<'_, '_, 'id>) {
        let nodes = &self.doc.nodes;
        let bytes = self.doc.text().as_bytes();
        let top = item.id;
        let mut at = top;
        let mut ranges = Vec::new_in(self.alloc.clone());
        loop {
            let i = widen(at);
            let (kind, origin) = (nodes.kinds()[i], nodes.origins()[i]);
            let span = nodes.spans()[i].range();
            match origin {
                Origin::Header if kind == Kind::Table => {
                    ranges.push((line_start(bytes, span.start), widen(low(nodes.payloads()[i]))));
                }
                // A key/value starts its line (TOML puts each on its own line), after blanks;
                // its key's first part is where the line's text starts.
                Origin::Value | Origin::Inline => {
                    ranges.push((line_start(bytes, nodes.key_spans()[i].range().start), line_end(bytes, span.end)));
                }
                Origin::Header | Origin::Implicit | Origin::Dotted => {}
            }
            // Headers and key/values sit under tables and arrays of tables made by headers or
            // keys, never under a value or an inline table.
            let into = matches!(kind, Kind::Table | Kind::Array) && !matches!(origin, Origin::Value | Origin::Inline);
            let first = nodes.first_children()[i];
            if into && first != NONE {
                at = first;
                continue;
            }
            loop {
                if at == top {
                    ranges.sort_unstable();
                    let mut done = 0;
                    for (start, end) in ranges.iter() {
                        if *start < done {
                            // Inside a section already removed.
                            continue;
                        }
                        self.splice(*start, *end, String::new_in(self.alloc.clone()));
                        done = *end;
                    }
                    return;
                }
                let next = nodes.next_siblings()[widen(at)];
                if next != NONE {
                    at = next;
                    break;
                }
                at = nodes.parents()[widen(at)];
            }
        }
    }

    /// The text with every edit applied, in the edits' allocator.
    pub fn finish(mut self) -> Result<String<B>, EditError<B>> {
        self.splices.sort_unstable_by_key(|s| (s.at, s.seq));
        let source = self.doc.text();
        // Validate ranges and assignments before allocating the result. Two insertions
        // at one position can share bytes but cannot both define the same TOML key.
        let mut keys = Vec::new_in(self.alloc.clone());
        let mut done = 0;
        let mut previous = 0..0;
        for splice in self.splices.iter() {
            if splice.at < done || source.get(splice.at..splice.end).is_none() {
                return Err(EditError { at: splice.at, what: EditWhat::Overlap { at: done } });
            }
            if let Some((range, header)) = &splice.key {
                // A removed section ends exactly where an append would put its new key.
                // Without the header, that key would belong to the preceding table.
                if header.is_some_and(|at| previous.contains(&at)) {
                    return Err(EditError { at: splice.at, what: EditWhat::Overlap { at: previous.start } });
                }
                keys.push((splice.at, &splice.text.as_str()[range.clone()]));
            }
            if splice.at < splice.end {
                previous = splice.at..splice.end;
            }
            done = splice.end;
        }
        keys.sort_unstable();
        for pair in keys.as_slice().windows(2) {
            if pair[0] == pair[1] {
                let at = pair[0].0;
                return Err(EditError { at, what: EditWhat::Overlap { at } });
            }
        }
        let mut out = String::new_in(self.alloc.clone());
        done = 0;
        for splice in self.splices.iter() {
            out.push_str(&source[done..splice.at]);
            out.push_str(splice.text.as_str());
            done = splice.end;
        }
        out.push_str(&source[done..]);
        Ok(out)
    }
}

/// The start of the line `at` is on.
fn line_start(bytes: &[u8], at: usize) -> usize {
    bytes[..at].iter().rposition(|&b| b == b'\n').map_or(0, |i| i + 1)
}

/// Past the rest of the line from `from`: blanks, a comment, and the newline.
fn line_end(bytes: &[u8], from: usize) -> usize {
    let mut i = from;
    while i < bytes.len() && blank(bytes[i]) {
        i += 1;
    }
    if i < bytes.len() && bytes[i] == b'#' {
        while i < bytes.len() && bytes[i] != b'\n' {
            i += 1;
        }
    }
    if i < bytes.len() && bytes[i] == b'\r' {
        i += 1;
    }
    if i < bytes.len() && bytes[i] == b'\n' {
        i += 1;
    }
    i
}
