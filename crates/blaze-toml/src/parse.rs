//! The reader: TOML 1.1 text to a [`Document`], line by line, one pass, no backtracking.

use core::alloc::Allocator;

use blaze_own::{
    Alloc, BrandedAlloc, Erased, LinearGuard,
    cap::{CompactString, CompactVec},
    planted::{NoPlant, Planted},
};

use crate::{
    Error, Expected, Limits, MOST_FLOAT_LEN, MOST_KEY_PARTS, TomlPlant, What,
    doc::{
        Date, Datetime, Document, Kind, NONE, Node, NodeRef, Nodes, Offset, Origin, Span, Text, Time, low, narrow, pack, widen,
    },
};

/// One part of a dotted key: its decoded text and where it is written.
#[derive(Clone, Copy)]
struct Part {
    text: Text,
    span: Span,
}

impl Part {
    const EMPTY: Part = Part { text: Text::EMPTY, span: Span { start: 0, end: 0 } };
}

/// What [`Parser::begin`] read: a whole scalar, or an opened array or inline table.
enum Began {
    Done(u32),
    Opened(u32),
}

/// Where the cursor stands in the innermost open array or inline table: at its start (or
/// after a comma), or after an element or entry.
#[derive(Clone, Copy)]
enum Within {
    Start,
    After,
}

/// The distinctions that matter when a path meets an existing key.
#[derive(Clone, Copy)]
enum Existing {
    Table(Origin),
    ArrayOfTables,
    ArrayValue,
    Scalar,
}

/// A dotted key's parts, in place.
struct Key {
    parts: [Part; MOST_KEY_PARTS],
    len: u8,
}

const _: () = assert!(MOST_KEY_PARTS <= 255);

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Key>() == 1284);

impl Key {
    fn split(&self) -> Option<(&Part, &[Part])> {
        self.parts.get(..usize::from(self.len))?.split_last()
    }
}

impl Document<'_, '_> {
    /// `text` read as TOML 1.1, within `limits`, in a freshly branded `alloc`, passed to `f`
    /// and freed on return or unwind.
    pub fn with_parsed<'t, A: Allocator, R>(
        text: &'t str,
        limits: Limits,
        alloc: A,
        f: impl for<'id> FnOnce(&Document<'t, 'id>) -> R,
    ) -> Result<R, Error> {
        Document::with_parsed_planted(text, limits, alloc, NoPlant, f)
    }

    /// [`Document::with_parsed`] with its plant seam: `plant` is [`NoPlant`] where it ships and
    /// a [`TomlPlant`] under a control (D165).
    pub fn with_parsed_planted<'t, A: Allocator, R>(
        text: &'t str,
        limits: Limits,
        alloc: A,
        plant: impl Planted<TomlPlant>,
        f: impl for<'id> FnOnce(&Document<'t, 'id>) -> R,
    ) -> Result<R, Error> {
        BrandedAlloc::scope(alloc, |balloc| {
            let doc = LinearGuard::new(
                Document::parse_in_planted(text, limits, balloc, plant)?,
                |d| d.free(balloc),
            );
            Ok(f(&*doc))
        })
    }
}

impl<'t, 'id> Document<'t, 'id> {
    /// `text` read as TOML 1.1, within `limits`, the document's columns in `alloc`.
    pub fn parse_in<A: Allocator>(
        text: &'t str,
        limits: Limits,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<Document<'t, 'id>, Error> {
        Document::parse_in_planted(text, limits, alloc, NoPlant)
    }

    /// [`Document::parse_in`] with its plant seam: `plant` is [`NoPlant`] where it ships and a
    /// [`TomlPlant`] under a control (D165).
    pub fn parse_in_planted<A: Allocator>(
        text: &'t str,
        limits: Limits,
        alloc: &BrandedAlloc<'id, A>,
        plant: impl Planted<TomlPlant>,
    ) -> Result<Document<'t, 'id>, Error> {
        let most = limits.most_bytes.min(widen(u32::MAX));
        if text.len() > most {
            return Err(Error { at: 0, what: What::TooLarge { len: text.len(), most } });
        }
        if limits.most_nodes == 0 {
            return Err(Error { at: 0, what: What::TooManyNodes { most: 0 } });
        }
        let mut doc = LinearGuard::new(
            Document {
                text,
                nodes: Nodes::new(),
                arena: CompactString::new(),
                datetimes: CompactVec::new(),
                index: CompactVec::new(),
            },
            move |d| d.free(alloc),
        );
        doc.nodes
            .try_push(
                alloc,
                Node {
                    kind: Kind::Table,
                    origin: Origin::Header,
                    parent: NONE,
                    key: Text::EMPTY,
                    key_span: Span { start: 0, end: 0 },
                    span: Span { start: 0, end: narrow(text.len()) },
                    payload: 0,
                    first_child: NONE,
                    last_child: NONE,
                    child_count: 0,
                    next_sibling: NONE,
                },
            )
            .map_err(|refused| Error { at: 0, what: What::Memory(refused.why) })?;
        let erased = Erased::new(alloc.alloc());
        let parser = Parser {
            doc: &mut *doc,
            at: 0,
            most_depth: limits.most_depth,
            most_nodes: limits.most_nodes.min(widen(NONE)),
            most_key_parts: limits.most_key_parts.min(MOST_KEY_PARTS),
            most_float_len: limits.most_float_len.min(MOST_FLOAT_LEN),
            plant,
        };

        let branded = alloc;
        with alloc = erased.handle() { parser.document(branded)? };
        Ok(LinearGuard::dismiss(doc))
    }
}

struct Parser<'t, 'd, 'id, P: Planted<TomlPlant>> {
    doc: &'d mut Document<'t, 'id>,
    at: usize,
    most_depth: usize,
    most_nodes: usize,
    most_key_parts: usize,
    most_float_len: usize,
    /// The planted bug, if any: asked where it would be.
    plant: P,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Parser<'_, '_, '_, NoPlant>>() == 48);

fn is_control(ch: char) -> bool {
    (ch < ' ' && ch != '\t') || ch == '\u{7f}'
}

fn bare(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'-'
}

fn days_in_month(year: u16, month: u8) -> u8 {
    match month {
        1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
        4 | 6 | 9 | 11 => 30,
        2 if year % 4 == 0 && (year % 100 != 0 || year % 400 == 0) => 29,
        2 => 28,
        _ => 0,
    }
}

impl<'t, 'id, P: Planted<TomlPlant>> Parser<'t, '_, 'id, P> {
    fn peek(&self) -> Option<u8> {
        self.doc.text.as_bytes().get(self.at).copied()
    }

    fn peek_at(&self, n: usize) -> Option<u8> {
        self.doc.text.as_bytes().get(self.at.checked_add(n)?).copied()
    }

    fn char_at(&self, at: usize) -> Option<char> {
        self.doc.text.get(at..)?.chars().next()
    }

    fn err(&self, at: usize, what: What) -> Error {
        Error { at, what }
    }

    /// The error for what stands at `at`, where `expected` was wanted.
    fn unexpected(&self, at: usize, expected: Expected) -> Error {
        match self.char_at(at) {
            None => self.err(at, What::End { expected }),
            Some(found) => self.err(at, What::Unexpected { found, expected }),
        }
    }

    fn node_bound(&self) -> Error {
        self.err(self.at, What::TooManyNodes { most: self.doc.nodes.len() })
    }

    fn node(&self, id: u32) -> Result<NodeRef<'_>, Error> {
        self.doc.nodes.get(widen(id)).ok_or_else(|| self.node_bound())
    }

    fn spaces(&mut self) {
        while let Some(b' ' | b'\t') = self.peek() {
            self.at += 1;
        }
    }

    /// A newline at the cursor, eaten.
    fn newline(&mut self) -> Result<bool, Error> {
        match self.peek() {
            Some(b'\n') => {
                self.at += 1;
                Ok(true)
            }
            Some(b'\r') if self.peek_at(1) == Some(b'\n') => {
                self.at += 2;
                Ok(true)
            }
            Some(b'\r') => Err(self.err(self.at, What::BareCarriageReturn)),
            Some(_) | None => Ok(false),
        }
    }

    /// A comment at the cursor, up to its newline (not eaten).
    fn comment(&mut self) -> Result<(), Error> {
        if self.peek() != Some(b'#') {
            return Ok(());
        }
        self.at += 1;
        while let Some(ch) = self.char_at(self.at) {
            match ch {
                '\n' => break,
                '\r' if self.peek_at(1) == Some(b'\n') => break,
                '\r' => return Err(self.err(self.at, What::BareCarriageReturn)),
                ch if is_control(ch) => return Err(self.err(self.at, What::Control { ch })),
                ch => self.at += ch.len_utf8(),
            }
        }
        Ok(())
    }

    /// Blanks, a comment, and the newline or the end of the text.
    fn end_of_line(&mut self) -> Result<(), Error> {
        self.spaces();
        self.comment()?;
        if self.peek().is_none() || self.newline()? {
            return Ok(());
        }
        Err(self.unexpected(self.at, Expected::EndOfLine))
    }

    /// Blanks, comments and newlines, as an array or an inline table allows between its parts.
    fn blanks(&mut self) -> Result<(), Error> {
        loop {
            self.spaces();
            self.comment()?;
            if !self.newline()? {
                return Ok(());
            }
        }
    }

    fn document<A: Allocator>(mut self, branded: &BrandedAlloc<'id, A>) -> Result<(), Error> using alloc: Alloc<'_> {
        let mut table = 0;
        loop {
            self.spaces();
            match self.peek() {
                None => return Ok(()),
                Some(b'#' | b'\n' | b'\r') => self.end_of_line()?,
                Some(b'[') => table = self.header(branded)?,
                Some(_) => {
                    self.keyval(table, branded)?;
                    self.end_of_line()?;
                    let end = match self.plant.has(TomlPlant::BodyEndShort) {
                        true => self.at.saturating_sub(1),
                        false => self.at,
                    };
                    let bound = self.node_bound();
                    *self.doc.nodes.payloads_mut().get_mut(widen(table)).ok_or(bound)? = u64::from(narrow(end));
                }
            }
        }
    }

    /// `[a.b]` or `[[a.b]]` and the rest of its line.
    fn header<A: Allocator>(&mut self, branded: &BrandedAlloc<'id, A>) -> Result<u32, Error> using alloc: Alloc<'_> {
        let start = self.at;
        self.at += 1;
        let array = self.peek() == Some(b'[');
        if array {
            self.at += 1;
        }
        self.spaces();
        let key = self.key()?;
        self.spaces();
        let close = match array {
            true => self.peek() == Some(b']') && self.peek_at(1) == Some(b']'),
            false => self.peek() == Some(b']'),
        };
        if !close {
            let expected = if array { Expected::CloseArrayHeader } else { Expected::CloseHeader };
            return Err(self.unexpected(self.at, expected));
        }
        self.at += if array { 2 } else { 1 };
        let span = Span { start: narrow(start), end: narrow(self.at) };
        let mut parent = 0;
        let (&last, init) = key.split().ok_or_else(|| self.unexpected(self.at, Expected::Key))?;
        for part in init {
            parent = self.descend_header(parent, *part, branded)?;
        }
        let table = match array {
            true => self.array_table(parent, last, span, branded)?,
            false => self.define_table(parent, last, span, branded)?,
        };
        self.end_of_line()?;
        let bound = self.node_bound();
        *self.doc.nodes.payloads_mut().get_mut(widen(table)).ok_or(bound)? = u64::from(narrow(self.at));
        Ok(table)
    }

    /// A dotted key: simple keys joined by `.`, blanks allowed around each dot.
    fn key(&mut self) -> Result<Key, Error> using alloc: Alloc<'_> {
        let mut key = Key { parts: [Part::EMPTY; MOST_KEY_PARTS], len: 0 };
        let most = self.most_key_parts;
        let mut slots = key.parts.iter_mut().take(most);
        loop {
            let slot = slots.next()
                .ok_or_else(|| self.err(self.at, What::KeyTooLong { most }))?;
            *slot = self.simple_key()?;
            key.len += 1;
            self.spaces();
            if self.peek() != Some(b'.') {
                return Ok(key);
            }
            self.at += 1;
            self.spaces();
        }
    }

    fn simple_key(&mut self) -> Result<Part, Error> using alloc: Alloc<'_> {
        let start = self.at;
        let text = match self.peek() {
            Some(b'"') => self.basic(false)?,
            Some(b'\'') => self.literal(false)?,
            Some(b) if bare(b) => {
                while self.peek().is_some_and(bare) {
                    self.at += 1;
                }
                Text { at: narrow(start), len: narrow(self.at - start), arena: false }
            }
            Some(_) | None => return Err(self.unexpected(start, Expected::Key)),
        };
        Ok(Part { text, span: Span { start: narrow(start), end: narrow(self.at) } })
    }

    /// `key = value` into `table`.
    fn keyval<A: Allocator>(&mut self, table: u32, branded: &BrandedAlloc<'id, A>) -> Result<(), Error> using alloc: Alloc<'_> {
        let (parent, last) = self.keyval_head(table, branded)?;
        self.value(parent, last, branded).map(|_| ())
    }

    /// `key =` of a key/value into `table`, up to its value: the table the value goes in (the
    /// last dotted one) and the key's last part, checked new there.
    fn keyval_head<A: Allocator>(&mut self, table: u32, branded: &BrandedAlloc<'id, A>) -> Result<(u32, Part), Error> using alloc: Alloc<'_> {
        let key = self.key()?;
        self.spaces();
        if self.peek() != Some(b'=') {
            return Err(self.unexpected(self.at, Expected::Equals));
        }
        self.at += 1;
        self.spaces();
        let mut parent = table;
        let (&last, init) = key.split().ok_or_else(|| self.unexpected(self.at, Expected::Key))?;
        for part in init {
            parent = self.descend_dotted(parent, *part, branded)?;
        }
        if let Some(existing) = self.doc.child(parent, self.doc.text_of(last.text)) {
            let first = self.first(existing)?;
            return Err(self.err(widen(last.span.start), What::Duplicate { first }));
        }
        Ok((parent, last))
    }

    /// Where node `id` was first written: its key, or itself for a keyless one.
    fn first(&self, id: u32) -> Result<usize, Error> {
        let node = self.node(id)?;
        let key = node.key_span;
        Ok(widen(if key.start == key.end { node.span.start } else { key.start }))
    }

    fn found(&self, parent: u32, part: Part) -> Result<Option<(u32, Existing)>, Error> {
        let Some(id) = self.doc.child(parent, self.doc.text_of(part.text)) else {
            return Ok(None);
        };
        let node = self.node(id)?;
        let origin = *node.origin;
        let existing = match *node.kind {
            Kind::Table => Existing::Table(origin),
            Kind::Array => match origin {
                Origin::Header => Existing::ArrayOfTables,
                Origin::Value | Origin::Inline | Origin::Implicit | Origin::Dotted => Existing::ArrayValue,
            },
            Kind::String | Kind::Integer | Kind::Float | Kind::Bool | Kind::Datetime => Existing::Scalar,
        };
        Ok(Some((id, existing)))
    }

    /// A step of a header's key that is not its last: a table on the way, made if missing.
    fn descend_header<A: Allocator>(&mut self, parent: u32, part: Part, branded: &BrandedAlloc<'id, A>) -> Result<u32, Error> using alloc: Alloc<'_> {
        let at = widen(part.span.start);
        match self.found(parent, part)? {
            None => self.add(Kind::Table, Origin::Implicit, parent, part, part.span, 0, branded),
            Some((id, Existing::Table(Origin::Inline) | Existing::ArrayValue)) => {
                Err(self.err(at, What::Closed { first: self.first(id)? }))
            }
            Some((id, Existing::Table(Origin::Implicit | Origin::Header | Origin::Dotted))) => Ok(id),
            Some((id, Existing::ArrayOfTables)) => Ok(*self.node(id)?.last_child),
            Some((id, Existing::Table(Origin::Value) | Existing::Scalar)) => Err(self.err(at, What::NotATable { first: self.first(id)? })),
        }
    }

    /// A key/value's key part that is not its last: a dotted table, made if missing.
    fn descend_dotted<A: Allocator>(&mut self, parent: u32, part: Part, branded: &BrandedAlloc<'id, A>) -> Result<u32, Error> using alloc: Alloc<'_> {
        let at = widen(part.span.start);
        match self.found(parent, part)? {
            None => self.add(Kind::Table, Origin::Dotted, parent, part, part.span, 0, branded),
            Some((id, Existing::Table(Origin::Dotted))) => Ok(id),
            Some((id, Existing::Table(Origin::Implicit))) => {
                let bound = self.node_bound();
                *self.doc.nodes.origins_mut().get_mut(widen(id)).ok_or(bound)? = Origin::Dotted;
                Ok(id)
            }
            Some((id, Existing::Table(Origin::Inline) | Existing::ArrayValue)) => {
                Err(self.err(at, What::Closed { first: self.first(id)? }))
            }
            Some((id, Existing::Table(Origin::Header | Origin::Value))) => Err(self.err(at, What::Redefined { first: self.first(id)? })),
            Some((id, Existing::Scalar | Existing::ArrayOfTables)) => Err(self.err(at, What::NotATable { first: self.first(id)? })),
        }
    }

    /// The table `[a.b]` defines.
    fn define_table<A: Allocator>(&mut self, parent: u32, part: Part, span: Span, branded: &BrandedAlloc<'id, A>) -> Result<u32, Error> using alloc: Alloc<'_> {
        let at = widen(part.span.start);
        match self.found(parent, part)? {
            None => self.add(Kind::Table, Origin::Header, parent, part, span, 0, branded),
            Some((id, Existing::Table(Origin::Implicit))) => {
                let bound = self.node_bound();
                *self.doc.nodes.origins_mut().get_mut(widen(id)).ok_or(bound)? = Origin::Header;
                *self.doc.nodes.spans_mut().get_mut(widen(id)).ok_or(bound)? = span;
                Ok(id)
            }
            Some((id, Existing::Table(Origin::Inline | Origin::Dotted | Origin::Header | Origin::Value)
                | Existing::ArrayValue | Existing::ArrayOfTables)) => {
                Err(self.err(at, What::Redefined { first: self.first(id)? }))
            }
            Some((id, Existing::Scalar)) => Err(self.err(at, What::NotATable { first: self.first(id)? })),
        }
    }

    /// A new element of the array of tables `[[a.b]]` names.
    fn array_table<A: Allocator>(&mut self, parent: u32, part: Part, span: Span, branded: &BrandedAlloc<'id, A>) -> Result<u32, Error> using alloc: Alloc<'_> {
        let array = match self.found(parent, part)? {
            None => self.add(Kind::Array, Origin::Header, parent, part, span, 0, branded)?,
            Some((id, Existing::ArrayOfTables)) => id,
            Some((id, Existing::Table(Origin::Implicit | Origin::Header | Origin::Dotted | Origin::Inline | Origin::Value)
                | Existing::ArrayValue | Existing::Scalar)) => {
                let first = self.first(id)?;
                return Err(self.err(widen(part.span.start), What::NotAnArrayOfTables { first }));
            }
        };
        let element = Part { text: Text::EMPTY, span: part.span };
        self.add(Kind::Table, Origin::Header, array, element, span, 0, branded)
    }

    fn require_node_room(&self, at: usize) -> Result<(), Error> {
        let most = self.most_nodes;
        if self.doc.nodes.len() >= most {
            return Err(self.err(at, What::TooManyNodes { most }));
        }
        Ok(())
    }

    /// A node under `parent`, last among its children.
    fn add<A: Allocator>(&mut self, kind: Kind, origin: Origin, parent: u32, key: Part, span: Span, payload: u64, branded: &BrandedAlloc<'id, A>) -> Result<u32, Error> using alloc: Alloc<'_> {
        self.require_node_room(widen(span.start))?;
        let bound = self.node_bound();
        let nodes = &mut self.doc.nodes;
        let id = narrow(nodes.len());
        nodes
            .try_push(
                branded,
                Node {
                    kind,
                    origin,
                    parent,
                    key: key.text,
                    key_span: key.span,
                    span,
                    payload,
                    first_child: NONE,
                    last_child: NONE,
                    child_count: 0,
                    next_sibling: NONE,
                },
            )
            .map_err(|refused| Error { at: widen(span.start), what: What::Memory(refused.why) })?;
        let parent = widen(parent);
        let row = nodes.get(parent).ok_or(bound)?;
        let keyed = *row.kind == Kind::Table;
        let last = *row.last_child;
        let link = match last {
            NONE => nodes.first_children_mut().get_mut(parent),
            last => nodes.next_siblings_mut().get_mut(widen(last)),
        };
        *link.ok_or(bound)? = id;
        *nodes.last_children_mut().get_mut(parent).ok_or(bound)? = id;
        let count = nodes.child_counts_mut().get_mut(parent).ok_or(bound)?;
        *count = count.checked_add(1).ok_or(bound)?;
        if keyed {
            self.doc.index.try_push(id)
                .map_err(|refused| Error { at: widen(span.start), what: What::Memory(refused.why) })?;
            self.doc.sort_new_run().ok_or(bound)?;
        }
        Ok(id)
    }

    /// A value under `parent`, keyed by `key` (empty for an array's element). Arrays and
    /// inline tables nest without recursion: the innermost open one is `open`, and the node
    /// tree's parent links are the stack, so no depth the limits accept overflows this stack.
    fn value<A: Allocator>(&mut self, parent: u32, key: Part, branded: &BrandedAlloc<'id, A>) -> Result<u32, Error> using alloc: Alloc<'_> {
        let top = match self.begin(parent, key, 0, branded)? {
            Began::Done(id) => return Ok(id),
            Began::Opened(id) => id,
        };
        let mut depth = 1;
        let mut open = top;
        let mut at = Within::Start;
        loop {
            let array = *self.node(open)?.kind == Kind::Array;
            let (closer, expected) = match array {
                true => (b']', Expected::CommaOrEndArray),
                false => (b'}', Expected::CommaOrEndInline),
            };
            // One layout for both: TOML 1.1 gave an inline table the newlines, comments and
            // trailing comma an array has, and Cargo reads 1.1.
            if !array && matches!(at, Within::After) {
                // The last two value ends in source order, even for interleaved dotted
                // keys. Appending needs the last, removing the final entry needs both.
                let bound = self.node_bound();
                let ends = self.doc.nodes.payloads_mut().get_mut(widen(open)).ok_or(bound)?;
                *ends = pack(low(*ends), narrow(self.at));
            }
            self.blanks()?;
            let close = match at {
                Within::Start => self.peek() == Some(closer),
                Within::After => match self.peek() {
                    // A comma, then an element or entry or (a trailing comma) the close.
                    Some(b',') => {
                        self.at += 1;
                        at = Within::Start;
                        continue;
                    }
                    Some(b) if b == closer => true,
                    Some(_) | None => return Err(self.unexpected(self.at, expected)),
                },
            };
            if close {
                self.at += 1;
                let bound = self.node_bound();
                self.doc.nodes.spans_mut().get_mut(widen(open)).ok_or(bound)?.end = narrow(self.at);
                depth -= 1;
                if open == top {
                    return Ok(top);
                }
                open = self.enclosing(open)?;
                at = Within::After;
                continue;
            }
            let began = match array {
                true => {
                    let here = Span { start: narrow(self.at), end: narrow(self.at) };
                    self.begin(open, Part { text: Text::EMPTY, span: here }, depth, branded)?
                }
                false => {
                    let (parent, last) = self.keyval_head(open, branded)?;
                    self.begin(parent, last, depth, branded)?
                }
            };
            match began {
                Began::Done(_) => at = Within::After,
                Began::Opened(id) => {
                    depth += 1;
                    open = id;
                    at = Within::Start;
                }
            }
        }
    }

    /// The array or inline table that `id`, an array or inline table inside another, is
    /// written in: its parent, past the dotted tables an inline table's keys made.
    fn enclosing(&self, id: u32) -> Result<u32, Error> {
        let mut at = *self.node(id)?.parent;
        loop {
            let node = self.node(at)?;
            if *node.kind != Kind::Table || *node.origin != Origin::Dotted {
                return Ok(at);
            }
            at = *node.parent;
        }
    }

    /// A value's start: a scalar read whole, or an array or inline table opened (its bracket
    /// eaten, its node added with its span's end still to set).
    fn begin<A: Allocator>(&mut self, parent: u32, key: Part, depth: usize, branded: &BrandedAlloc<'id, A>) -> Result<Began, Error> using alloc: Alloc<'_> {
        let start = self.at;
        // A scalar may fill the string arena or datetime column before add sees it.
        // Refuse it before scanning or allocating if it cannot enter the tree.
        self.require_node_room(start)?;
        let (kind, payload) = match self.peek() {
            Some(b'"') => {
                let multi = self.doc.text.as_bytes().get(start..).is_some_and(|tail| tail.starts_with(b"\"\"\""));
                let text = self.basic(multi)?;
                (Kind::String, pack(text.at, text.len))
            }
            Some(b'\'') => {
                let multi = self.doc.text.as_bytes().get(start..).is_some_and(|tail| tail.starts_with(b"'''"));
                let text = self.literal(multi)?;
                (Kind::String, pack(text.at, text.len))
            }
            Some(b't') => (Kind::Bool, self.word("true", 1)?),
            Some(b'f') => (Kind::Bool, self.word("false", 0)?),
            Some(open @ (b'[' | b'{')) => {
                if depth == self.most_depth {
                    return Err(self.err(self.at, What::TooDeep { most: self.most_depth }));
                }
                let (kind, origin) = match open {
                    b'[' => (Kind::Array, Origin::Value),
                    _ => (Kind::Table, Origin::Inline),
                };
                let at = narrow(start);
                let id = self.add(kind, origin, parent, key, Span { start: at, end: at }, 0, branded)?;
                self.at += 1;
                return Ok(Began::Opened(id));
            }
            Some(b'0'..=b'9') if self.is_datetime() => (Kind::Datetime, self.datetime()?),
            Some(b'+' | b'-' | b'0'..=b'9' | b'i' | b'n') => self.number()?,
            Some(_) | None => return Err(self.unexpected(start, Expected::Value)),
        };
        let span = Span { start: narrow(start), end: narrow(self.at) };
        self.add(kind, Origin::Value, parent, key, span, payload, branded).map(Began::Done)
    }

    fn word(&mut self, word: &'static str, payload: u64) -> Result<u64, Error> {
        for (i, &b) in word.as_bytes().iter().enumerate() {
            if self.peek_at(i) != Some(b) {
                return Err(self.unexpected(self.at + i, Expected::Value));
            }
        }
        self.at += word.len();
        Ok(payload)
    }


    /// The text's bytes `piece` appended to the arena; the allocator's refusal is the error at
    /// the cursor, never a panic (rule 20: the caller's job fails, not the process).
    fn arena_str(&mut self, piece: core::ops::Range<usize>) -> Result<(), Error> using alloc: Alloc<'_> {
        let at = self.at;
        let text = self.doc.text.get(piece).ok_or_else(|| self.unexpected(at, Expected::Quote))?;
        self.doc.arena.try_push_str(text).map_err(|why| Error { at, what: What::Memory(why) })
    }

    /// `ch` appended to the arena, as [`Parser::arena_str`].
    fn arena_char(&mut self, ch: char) -> Result<(), Error> using alloc: Alloc<'_> {
        let at = self.at;
        self.doc.arena.try_push(ch).map_err(|why| Error { at, what: What::Memory(why) })
    }

    /// A basic string (`"..."`, or `"""..."""` when `multi`) decoded into the arena.
    fn basic(&mut self, multi: bool) -> Result<Text, Error> using alloc: Alloc<'_> {
        let arena_start = self.doc.arena.len();
        self.at += if multi { 3 } else { 1 };
        if multi {
            self.newline()?;
        }
        let mut run = self.at;
        loop {
            match self.peek() {
                None => return Err(self.err(self.at, What::End { expected: Expected::Quote })),
                Some(b'"') => {
                    if !multi {
                        self.arena_str(run..self.at)?;
                        self.at += 1;
                        break;
                    }
                    let quotes = self.doc.text.as_bytes().iter().skip(self.at).take_while(|&&b| b == b'"').count();
                    if quotes < 3 {
                        self.at += quotes;
                        continue;
                    }
                    if quotes > 5 {
                        return Err(self.unexpected(self.at + 5, Expected::EndOfLine));
                    }
                    self.arena_str(run..self.at + quotes - 3)?;
                    self.at += quotes;
                    break;
                }
                Some(b'\\') => {
                    self.arena_str(run..self.at)?;
                    self.escape(multi)?;
                    run = self.at;
                }
                Some(b'\n') if multi => self.at += 1,
                Some(b'\r') if multi => {
                    if !self.newline()? {
                        return Err(self.err(self.at, What::BareCarriageReturn));
                    }
                }
                Some(_) => self.text_char()?,
            }
        }
        let len = self.doc.arena.len() - arena_start;
        Ok(Text { at: narrow(arena_start), len: narrow(len), arena: true })
    }

    /// One character of a string that is not a quote, escape or newline: refused if control.
    fn text_char(&mut self) -> Result<(), Error> {
        match self.char_at(self.at) {
            Some(ch) if is_control(ch) => Err(self.err(self.at, What::Control { ch })),
            Some(ch) => {
                self.at += ch.len_utf8();
                Ok(())
            }
            None => Err(self.err(self.at, What::End { expected: Expected::Quote })),
        }
    }

    /// The escape whose `\` is at the cursor, decoded into the arena.
    fn escape(&mut self, multi: bool) -> Result<(), Error> using alloc: Alloc<'_> {
        let at = self.at;
        let ch = match self.peek_at(1) {
            None => return Err(self.err(at + 1, What::End { expected: Expected::Quote })),
            Some(b'b') => '\u{8}',
            Some(b't') => '\t',
            Some(b'n') => '\n',
            Some(b'f') => '\u{c}',
            Some(b'r') => '\r',
            // TOML 1.1's two: escape, and a scalar of two hex digits.
            Some(b'e') => '\u{1b}',
            Some(b'x') => return self.unicode(2),
            Some(b'"') => '"',
            Some(b'\\') => '\\',
            Some(b'u') => return self.unicode(4),
            Some(b'U') => return self.unicode(8),
            Some(first @ (b' ' | b'\t' | b'\n' | b'\r')) if multi => {
                // A line-ending backslash: blanks, a newline, then every blank and newline go.
                self.at += 1;
                self.spaces();
                if !self.newline()? {
                    return Err(self.err(at + 1, What::BadEscape { found: char::from(first) }));
                }
                loop {
                    self.spaces();
                    if !self.newline()? {
                        return Ok(());
                    }
                }
            }
            Some(_) => {
                let escaped = at + 1;
                let found = self.char_at(escaped)
                    .ok_or_else(|| self.err(escaped, What::End { expected: Expected::Quote }))?;
                return Err(self.err(escaped, What::BadEscape { found }));
            }
        };
        self.arena_char(ch)?;
        self.at += 2;
        Ok(())
    }

    /// `\x` and two hex digits, `\u` and four, or `\U` and eight, at the cursor.
    fn unicode(&mut self, digits: usize) -> Result<(), Error> using alloc: Alloc<'_> {
        let start = self.at + 2;
        let mut value: u32 = 0;
        for i in 0..digits {
            let d = match self.doc.text.as_bytes().get(start + i).and_then(|&b| char::from(b).to_digit(16)) {
                Some(d) => d,
                None => return Err(self.unexpected(start + i, Expected::Hex)),
            };
            value = value * 16 + d;
        }
        match char::from_u32(value) {
            Some(ch) => self.arena_char(ch)?,
            None => return Err(self.err(self.at, What::NotAScalar { value })),
        }
        self.at = start + digits;
        Ok(())
    }

    /// A literal string (`'...'`, or `'''...'''` when `multi`) copied into the arena.
    fn literal(&mut self, multi: bool) -> Result<Text, Error> using alloc: Alloc<'_> {
        let arena_start = self.doc.arena.len();
        self.at += if multi { 3 } else { 1 };
        if multi {
            self.newline()?;
        }
        let start = self.at;
        loop {
            match self.peek() {
                None => return Err(self.err(self.at, What::End { expected: Expected::Quote })),
                Some(b'\'') => {
                    if !multi {
                        self.arena_str(start..self.at)?;
                        self.at += 1;
                        break;
                    }
                    let quotes = self.doc.text.as_bytes().iter().skip(self.at).take_while(|&&b| b == b'\'').count();
                    if quotes < 3 {
                        self.at += quotes;
                        continue;
                    }
                    if quotes > 5 {
                        return Err(self.unexpected(self.at + 5, Expected::EndOfLine));
                    }
                    self.arena_str(start..self.at + quotes - 3)?;
                    self.at += quotes;
                    break;
                }
                Some(b'\n') if multi => self.at += 1,
                Some(b'\r') if multi => {
                    if !self.newline()? {
                        return Err(self.err(self.at, What::BareCarriageReturn));
                    }
                }
                Some(_) => self.text_char()?,
            }
        }
        let len = self.doc.arena.len() - arena_start;
        Ok(Text { at: narrow(arena_start), len: narrow(len), arena: true })
    }

    /// Whether the digits at the cursor start a date (`1979-`) or a time (`07:`).
    fn is_datetime(&self) -> bool {
        let digits = self.doc.text.as_bytes().iter().skip(self.at).take_while(|b| b.is_ascii_digit()).count();
        matches!((digits, self.peek_at(digits)), (4, Some(b'-')) | (2, Some(b':')))
    }

    /// Two decimal digits, always in 0..=99.
    fn datetime_pair(&mut self) -> Result<u8, Error> {
        let mut value = 0u8;
        for _ in 0..2 {
            let Some(b @ b'0'..=b'9') = self.peek() else {
                return Err(self.unexpected(self.at, Expected::DatetimePart));
            };
            value = value * 10 + (b - b'0');
            self.at += 1;
        }
        Ok(value)
    }

    fn datetime_separator(&mut self, byte: u8) -> Result<(), Error> {
        match self.peek() == Some(byte) {
            true => {
                self.at += 1;
                Ok(())
            }
            false => Err(self.unexpected(self.at, Expected::DatetimePart)),
        }
    }

    /// A datetime of any of TOML's four forms, checked for a real date and time.
    fn datetime(&mut self) -> Result<u64, Error> using alloc: Alloc<'_> {
        let start = self.at;
        let no_such = |p: &Self| p.err(start, What::NoSuchDatetime);
        let mut dt = Datetime { date: None, time: None, offset: None };
        let mut want_time = true;
        if self.peek_at(4) == Some(b'-') {
            let year = u16::from(self.datetime_pair()?) * 100 + u16::from(self.datetime_pair()?);
            self.datetime_separator(b'-')?;
            let month = self.datetime_pair()?;
            self.datetime_separator(b'-')?;
            let day = self.datetime_pair()?;
            if month == 0 || day == 0 || day > days_in_month(year, month) {
                return Err(no_such(self));
            }
            dt.date = Some(Date { year, month, day });
            want_time = match self.peek() {
                Some(b'T' | b't') => {
                    self.at += 1;
                    true
                }
                Some(b' ')
                    if self.peek_at(1).is_some_and(|b| b.is_ascii_digit())
                        && self.peek_at(2).is_some_and(|b| b.is_ascii_digit())
                        && self.peek_at(3) == Some(b':') =>
                {
                    self.at += 1;
                    true
                }
                Some(_) | None => false,
            };
        }
        if want_time {
            let hour = self.datetime_pair()?;
            self.datetime_separator(b':')?;
            let minute = self.datetime_pair()?;
            let mut second = 0;
            let mut nanosecond = 0;
            // TOML 1.1: the seconds, and the fraction only they take, may be left out.
            if self.peek() == Some(b':') {
                self.at += 1;
                second = self.datetime_pair()?;
                if self.peek() == Some(b'.') {
                    self.at += 1;
                    if !self.peek().is_some_and(|b| b.is_ascii_digit()) {
                        return Err(self.unexpected(self.at, Expected::Digit));
                    }
                    // Keep at most nine places, then consume any remaining precision.
                    for _ in 0..9 {
                        nanosecond *= 10;
                        if let Some(d @ b'0'..=b'9') = self.peek() {
                            nanosecond += u32::from(d - b'0');
                            self.at += 1;
                        }
                    }
                    while self.peek().is_some_and(|b| b.is_ascii_digit()) {
                        self.at += 1;
                    }
                }
            }
            if hour > 23 || minute > 59 || second > 60 {
                return Err(no_such(self));
            }
            dt.time = Some(Time { hour, minute, second, nanosecond });
            if dt.date.is_some() {
                dt.offset = match self.peek() {
                    Some(b'Z' | b'z') => {
                        self.at += 1;
                        Some(Offset::Z)
                    }
                    Some(sign @ (b'+' | b'-')) => {
                        self.at += 1;
                        let hours = self.datetime_pair()?;
                        self.datetime_separator(b':')?;
                        let minutes = self.datetime_pair()?;
                        if hours > 23 || minutes > 59 {
                            return Err(no_such(self));
                        }
                        let total = i16::from(hours) * 60 + i16::from(minutes);
                        Some(Offset::Minutes(if sign == b'-' { -total } else { total }))
                    }
                    Some(_) | None => None,
                };
            }
        }
        let at = self.at;
        let Ok(index) = u64::try_from(self.doc.datetimes.len()) else {
            return Err(self.err(at, What::TooManyNodes { most: self.most_nodes }));
        };
        self.doc.datetimes.try_push(dt).map_err(|refused| Error { at, what: What::Memory(refused.why) })?;
        Ok(index)
    }

    /// Digits of `radix` with single `_`s between them, from `i`; the end.
    fn digits_underscored(&self, i: usize, radix: u32) -> Result<usize, Error> {
        let bytes = self.doc.text.as_bytes();
        let digit = |b: u8| char::from(b).is_digit(radix);
        if !bytes.get(i).copied().is_some_and(digit) {
            return Err(self.unexpected(i, Expected::Digit));
        }
        let mut j = i;
        while let Some(&b) = bytes.get(j) {
            if digit(b) {
                j += 1;
            } else if b == b'_' {
                if !bytes.get(j + 1).copied().is_some_and(digit) {
                    return Err(self.err(j, What::Underscore));
                }
                j += 1;
            } else {
                break;
            }
        }
        Ok(j)
    }

    /// An integer (any radix) or a float (with `inf` and `nan`) at the cursor.
    fn number(&mut self) -> Result<(Kind, u64), Error> {
        let bytes = self.doc.text.as_bytes();
        let start = self.at;
        let mut i = start;
        let sign = match self.peek() {
            Some(b @ (b'+' | b'-')) => {
                i += 1;
                Some(b)
            }
            Some(_) | None => None,
        };
        let negative = sign == Some(b'-');
        let most = self.most_float_len;
        // Pin the quiet NaN payload and sign even on targets with a different default NaN.
        for (word, bits) in [("inf", f64::INFINITY.to_bits()), ("nan", 0x7ff8_0000_0000_0000)] {
            if bytes.get(i..).is_some_and(|tail| tail.starts_with(word.as_bytes())) {
                let end = i + word.len();
                if end - start > most {
                    return Err(self.err(start, What::NumberTooLong { most }));
                }
                self.at = end;
                let sign_bit = if negative { 1u64 << 63 } else { 0 };
                return Ok((Kind::Float, bits | sign_bit));
            }
        }
        if sign.is_none() && bytes.get(i) == Some(&b'0') {
            let radix = match bytes.get(i + 1) {
                Some(b'x') => 16,
                Some(b'o') => 8,
                Some(b'b') => 2,
                Some(_) | None => 0,
            };
            if radix != 0 {
                let end = self.digits_underscored(i + 2, radix)?;
                let mut value: u64 = 0;
                let digits = bytes.get(i + 2..end).ok_or_else(|| self.unexpected(i + 2, Expected::Digit))?;
                for (offset, &b) in digits.iter().enumerate() {
                    if b == b'_' {
                        continue;
                    }
                    let Some(d) = char::from(b).to_digit(radix) else {
                        return Err(self.unexpected(i + 2 + offset, Expected::Digit));
                    };
                    value = match value.checked_mul(u64::from(radix)).and_then(|v| v.checked_add(u64::from(d))) {
                        Some(v) if v <= u64::from_ne_bytes(i64::MAX.to_ne_bytes()) => v,
                        Some(_) | None => return Err(self.err(start, What::IntegerOutOfRange)),
                    };
                }
                self.at = end;
                return Ok((Kind::Integer, value));
            }
        }
        let int_start = i;
        let int_end = self.digits_underscored(i, 10)?;
        if bytes.get(int_start) == Some(&b'0') && int_end - int_start > 1 {
            return Err(self.err(int_start, What::LeadingZero));
        }
        let mut end = int_end;
        let mut float = false;
        if bytes.get(end) == Some(&b'.') {
            float = true;
            end = self.digits_underscored(end + 1, 10)?;
        }
        if let Some(b'e' | b'E') = bytes.get(end) {
            float = true;
            end += 1;
            if let Some(b'+' | b'-') = bytes.get(end) {
                end += 1;
            }
            end = self.digits_underscored(end, 10)?;
        }
        self.at = end;
        if float {
            let mut buf = [0u8; MOST_FLOAT_LEN];
            let invalid = self.err(start, What::FloatOutOfRange);
            let number = bytes.get(start..end).ok_or(invalid)?;
            let mut slots = buf.iter_mut().take(most);
            let mut len = 0;
            for &b in number.iter().filter(|&&b| b != b'_') {
                *slots.next().ok_or_else(|| self.err(start, What::NumberTooLong { most }))? = b;
                len += 1;
            }
            let Ok(written) = core::str::from_utf8(buf.get(..len).ok_or(invalid)?) else {
                return Err(invalid);
            };
            return match written.parse::<f64>() {
                Ok(f) if f.is_finite() => Ok((Kind::Float, f.to_bits())),
                Ok(_) => Err(self.err(start, What::FloatOutOfRange)),
                Err(_) => Err(self.err(start, What::FloatOutOfRange)),
            };
        }
        let mut magnitude: u64 = 0;
        let digits = bytes.get(int_start..int_end).ok_or_else(|| self.unexpected(int_start, Expected::Digit))?;
        for &b in digits.iter().filter(|&&b| b != b'_') {
            magnitude = match magnitude.checked_mul(10).and_then(|m| m.checked_add(u64::from(b - b'0'))) {
                Some(m) => m,
                None => return Err(self.err(start, What::IntegerOutOfRange)),
            };
        }
        let value = match negative {
            true => 0i64.checked_sub_unsigned(magnitude),
            false => match i64::try_from(magnitude) {
                Ok(n) => Some(n),
                Err(_) => return Err(self.err(start, What::IntegerOutOfRange)),
            },
        };
        match value {
            Some(n) => Ok((Kind::Integer, u64::from_ne_bytes(n.to_ne_bytes()))),
            None => Err(self.err(start, What::IntegerOutOfRange)),
        }
    }
}
