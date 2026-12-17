//! Writing JSON: a [`Value`] by [`write_into`], or events by [`Writer`].
//!
//! Both are deterministic: equal inputs give equal bytes. A float is written in the shortest
//! form that reads back as the same `f64` (Rust's `{:?}`: `0.1`, `1.0`, `1e100`); a string
//! escapes `"`, `\` and the control characters (`\n`, `\t`, ... and `\u00XX` for the rest) and
//! writes everything else as UTF-8.

use core::{alloc::Allocator, fmt};

use blaze_data::{Order, Value, Visit, Walk};
use blaze_own::{
    Alloc, DropWith, Erased, LinearGuard, String, cap,
    planted::{NoPlant, Planted},
    replace_linear,
};
use blaze_text::{Put, Writes};

use crate::{Event, JsonPlant, Str, stack::Stack};

/// Blanks between tokens.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Style {
    /// None: `{"a":[1,2]}`.
    Compact,
    /// A newline before each entry, `indent` spaces per level, and `": "` after keys; an empty
    /// list or map stays `[]` or `{}`.
    Pretty { indent: u8 },
}

/// The order a map's keys are written in.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum KeyOrder {
    /// By key bytes (code-point order): the same map gives the same text however it was built.
    Sorted,
    /// As inserted: the text's order for a map read, the builder's for one built.
    Insertion,
}

/// What `Value::Bytes` is written as; JSON has no bytes, so there is no silent choice.
#[derive(Clone, Copy, Debug)]
pub enum BytesAs {
    /// A typed error naming the path.
    Refuse,
    /// A string in this base64 encoding.
    Base64(blaze_base64::Engine),
}

#[derive(Clone, Copy, Debug)]
pub struct WriteOptions {
    pub style: Style,
    pub keys: KeyOrder,
    pub bytes: BytesAs,
}

impl WriteOptions {
    /// Compact, keys sorted, bytes refused.
    pub const COMPACT: WriteOptions =
        WriteOptions { style: Style::Compact, keys: KeyOrder::Sorted, bytes: BytesAs::Refuse };
    /// Two-space indent, keys sorted, bytes refused.
    pub const PRETTY: WriteOptions =
        WriteOptions { style: Style::Pretty { indent: 2 }, keys: KeyOrder::Sorted, bytes: BytesAs::Refuse };
}

/// What JSON cannot say.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Unwritable {
    /// Bytes, under [`BytesAs::Refuse`] or on a base64 encoding failure.
    Bytes,
    /// An infinite or NaN float.
    NonFinite(f64),
}

/// A value JSON cannot say: the path to it (`a.b[3]`, empty for the root) and what.
pub struct WriteError<A: Allocator> {
    path: cap::String,
    storage: A,
    pub what: Unwritable,
}

impl<A: Allocator> WriteError<A> {
    /// The offending value's path, empty for the root.
    pub fn path(&self) -> &str {
        self.path.as_str()
    }
}

impl<A: Allocator> Drop for WriteError<A> {
    fn drop(&mut self) {
        let storage = Erased::new(&self.storage);
        replace_linear(&mut self.path, cap::String::new()).drop_with(storage.handle());
    }
}

impl<A: Allocator> blaze_text::Show for WriteError<A> {
    fn show<P: blaze_text::Put + ?Sized>(&self, out: &mut P) {
        let path = match self.path.is_empty() {
            true => "the value",
            false => self.path(),
        };
        match self.what {
            Unwritable::Bytes => out.str(path).str(": bytes have no JSON form; choose an encoding"),
            Unwritable::NonFinite(x) => out.str(path).str(": ").float(x).str(" has no JSON form"),
        };
    }
}

/// For `core::error::Error` and code still on `core::fmt`: the text is `Show`'s.
impl<A: Allocator> fmt::Display for WriteError<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&blaze_text::Shown(self), f)
    }
}

impl<A: Allocator> fmt::Debug for WriteError<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "WriteError({self})")
    }
}

impl<A: Allocator> core::error::Error for WriteError<A> {}

/// `value` as JSON text in `alloc`.
pub fn to_string_in<A: Allocator, B: Allocator + Clone>(
    value: &Value<A>,
    options: WriteOptions,
    alloc: B,
) -> Result<String<B>, WriteError<B>> {
    let mut out = String::new_in(alloc);
    write_into(value, &mut out, options)?;
    Ok(out)
}

/// `value` as JSON text appended to `out`; an error's path is made in `out`'s allocator. On an
/// error, `out` holds what was written before it.
///
/// The value is walked with its open containers on a stack in `out`'s allocator, so no depth
/// recurses.
pub fn write_into<A: Allocator, B: Allocator + Clone>(
    value: &Value<A>,
    out: &mut String<B>,
    options: WriteOptions,
) -> Result<(), WriteError<B>> {
    let scratch = out.allocator().clone();
    write_value(value, out, options, scratch, NoPlant)
}

/// A borrowed buffer for JSON tokens and the walker's formatted error paths.
struct Output<'o, 'a> {
    text: &'o mut cap::String,
    alloc: Alloc<'a>,
}

impl Put for Output<'_, '_> {
    fn put_str(&mut self, text: &str) {
        with alloc = self.alloc { self.text.push_str(text) };
    }
}

impl fmt::Write for Output<'_, '_> {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        self.put_str(text);
        Ok(())
    }
}

/// Encode with a selectable round-trip control. Release the returned text with
/// the same capability. The guard releases any partial text on a refused value.
pub fn to_string_planted<'a, A: Allocator>(
    value: &Value<A>,
    options: WriteOptions,
    plant: impl Planted<JsonPlant>,
) -> Result<cap::String, WriteError<Alloc<'a>>> using alloc: Alloc<'a> {
    let mut text = LinearGuard::new(cap::String::new(), |s: cap::String| s.drop_with(alloc));
    write_value(value, &mut Output { text: &mut *text, alloc }, options, alloc, plant)?;
    Ok(LinearGuard::dismiss(text))
}

fn write_value<A: Allocator, B: Allocator + Clone>(
    value: &Value<A>,
    out: &mut impl Put,
    options: WriteOptions,
    scratch: B,
    plant: impl Planted<JsonPlant>,
) -> Result<(), WriteError<B>> {
    let quote = match plant.has(JsonPlant::QuoteUnescaped) {
        true => Quote::Bare,
        false => Quote::Escaped,
    };
    let order = match options.keys {
        KeyOrder::Sorted => Order::Sorted,
        KeyOrder::Insertion => Order::Insertion,
    };
    let pretty = matches!(options.style, Style::Pretty { .. });
    let mut walk = Walk::new_in(value, order, &scratch);
    while let Some(visit) = walk.next() {
        match visit {
            Visit::Leaf(Value::Null) => out.put_str("null"),
            Visit::Leaf(Value::Bool(true)) => out.put_str("true"),
            Visit::Leaf(Value::Bool(false)) => out.put_str("false"),
            Visit::Leaf(Value::Int(n)) => {
                out.int(n.as_i128());
            }
            Visit::Leaf(Value::Float(x)) => float(*x, out).map_err(|what| fail(&scratch, &walk, what))?,
            Visit::Leaf(Value::Text(text)) => escape(text.as_str(), out, quote),
            Visit::Leaf(Value::Bytes(bytes)) => {
                bytes_into(bytes.as_slice(), out, options.bytes, quote).map_err(|what| fail(&scratch, &walk, what))?;
            }
            Visit::StartList(_) | Visit::Leaf(Value::List(_)) => out.put_byte(b'['),
            Visit::StartMap(_) | Visit::Leaf(Value::Map(_)) => out.put_byte(b'{'),
            Visit::Item(i) => {
                if i > 0 {
                    out.put_byte(b',');
                }
                newline(out, options.style, walk.depth());
            }
            Visit::Key(i, key) => {
                if i > 0 {
                    out.put_byte(b',');
                }
                newline(out, options.style, walk.depth());
                escape(key, out, quote);
                out.put_byte(b':');
                if pretty {
                    out.put_byte(b' ');
                }
            }
            Visit::EndList(len) | Visit::EndMap(len) => {
                if len > 0 {
                    newline(out, options.style, walk.depth());
                }
                out.put_byte(if matches!(visit, Visit::EndMap(_)) { b'}' } else { b']' });
            }
        }
    }
    Ok(())
}

fn fail<A: Allocator, B: Allocator + Clone>(scratch: &B, walk: &Walk<'_, A, &B>, what: Unwritable) -> WriteError<B> {
    let mut error = WriteError { path: cap::String::new(), storage: scratch.clone(), what };
    let storage = Erased::new(&error.storage);
    let mut out = Output { text: &mut error.path, alloc: storage.handle() };
    if walk.path_into(&mut out).is_err() {
        out.text.clear();
        out.put_str("<path formatting failed>");
    }
    error
}

fn newline(out: &mut impl Put, style: Style, depth: usize) {
    if let Style::Pretty { indent } = style {
        out.put_byte(b'\n');
        const SPACES: &str = "                                ";
        let mut remaining = depth.saturating_mul(usize::from(indent));
        while remaining >= SPACES.len() {
            out.put_str(SPACES);
            remaining -= SPACES.len();
        }
        if let Some(tail) = SPACES.get(..remaining) {
            out.put_str(tail);
        }
    }
}

fn bytes_into(
    bytes: &[u8],
    out: &mut impl Put,
    bytes_as: BytesAs,
    quote: Quote,
) -> Result<(), Unwritable> {
    let BytesAs::Base64(engine) = bytes_as else {
        return Err(Unwritable::Bytes);
    };
    out.put_byte(b'"');
    // Base64 alphabets are ASCII but can include quotes, backslashes and controls.
    // Each full chunk is 16 triples, so only the last can have padding.
    let mut buf = [0u8; 64];
    for chunk in bytes.chunks(48) {
        let Ok(n) = engine.encode_into(chunk, &mut buf) else {
            return Err(Unwritable::Bytes);
        };
        let encoded = buf.get(..n).ok_or(Unwritable::Bytes)?;
        let Ok(text) = core::str::from_utf8(encoded) else {
            return Err(Unwritable::Bytes);
        };
        escape_content(text, out, quote);
    }
    out.put_byte(b'"');
    Ok(())
}

/// The shortest text that reads back as `x`; non-finite floats have none.
fn float(x: f64, out: &mut impl Put) -> Result<(), Unwritable> {
    if !x.is_finite() {
        return Err(Unwritable::NonFinite(x));
    }
    out.float_debug(x);
    Ok(())
}

/// How a `"` inside a string is written: escaped, or bare under [`JsonPlant::QuoteUnescaped`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Quote {
    Escaped,
    Bare,
}

/// `text` as a JSON string.
fn escape(text: &str, out: &mut impl Put, quote: Quote) {
    out.put_byte(b'"');
    escape_content(text, out, quote);
    out.put_byte(b'"');
}

fn escape_content(text: &str, out: &mut impl Put, quote: Quote) {
    for run in text.split_inclusive(|ch: char| {
        ch <= '\u{1f}' || ch == '\\' || (ch == '"' && quote == Quote::Escaped)
    }) {
        let mut chars = run.chars();
        let Some(ch) = chars.next_back() else { continue };
        let b = u32::from(ch);
        let short = match ch {
            '"' if quote == Quote::Escaped => "\\\"",
            '\\' => "\\\\",
            '\n' => "\\n",
            '\r' => "\\r",
            '\t' => "\\t",
            '\u{8}' => "\\b",
            '\u{c}' => "\\f",
            '\0'..='\u{1f}' => "",
            _ => {
                out.put_str(run);
                continue;
            }
        };
        out.put_str(chars.as_str());
        if short.is_empty() {
            out.str("\\u").hex_fixed(b, 4);
        } else {
            out.put_str(short);
        }
    }
}

/// A misuse of the [`Writer`], or what JSON cannot say: the event's index and what.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct StreamError {
    /// The 0-based index of the event refused.
    pub event: usize,
    pub what: StreamWhat,
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum StreamWhat {
    /// A key where a value was wanted, or outside a map.
    KeyHere,
    /// A value where a map wanted a key.
    ValueWithoutKey,
    /// An end that closes nothing open, or the other kind.
    Unbalanced,
    /// An event after the top value was whole.
    AfterEnd,
    /// [`Writer::finish`] with a value open or none written.
    Unfinished,
    NonFinite(f64),
}

/// Events to compact JSON text, in the caller's key order, checked to make one well-formed
/// value. A [`Str`] read with escapes is copied as written (its escapes are valid JSON); a
/// [`Str::plain`] is escaped. Nesting past the first thousand levels is held in the scratch
/// allocator, so any depth is written without recursion.
pub struct Writer<'o, B: Allocator, S: Allocator> {
    out: &'o mut String<B>,
    stack: Stack<S>,
    due: Due,
    events: usize,
}

/// What the writer's place wants next.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Due {
    /// The top value, a list's first element or a map's first key: no `,` before it.
    First,
    /// A key was written and its value is wanted.
    AfterKey,
    /// Another element or key, after a `,`, or the open container's end.
    Next,
    /// The top value is whole: nothing more may come.
    Whole,
}

impl<'o, B: Allocator, S: Allocator> Writer<'o, B, S> {
    pub fn new_in(out: &'o mut String<B>, scratch: S) -> Writer<'o, B, S> {
        Writer { out, stack: Stack::new_in(scratch), due: Due::First, events: 0 }
    }

    fn refuse(&self, what: StreamWhat) -> StreamError {
        StreamError { event: self.events, what }
    }

    /// The separator before a value or key at this place, after checking it may stand here.
    fn before(&mut self, key: bool) -> Result<(), StreamError> {
        if self.due == Due::Whole {
            return Err(self.refuse(StreamWhat::AfterEnd));
        }
        let in_map = self.stack.top() == Some(true);
        let after_key = self.due == Due::AfterKey;
        if key && (!in_map || after_key) {
            return Err(self.refuse(StreamWhat::KeyHere));
        }
        if !key && in_map && !after_key {
            return Err(self.refuse(StreamWhat::ValueWithoutKey));
        }
        if self.due == Due::Next {
            self.out.push(',');
        }
        self.due = Due::Next;
        Ok(())
    }

    /// After a whole value: the top one ends the text.
    fn after_value(&mut self) {
        if self.stack.depth() == 0 {
            self.due = Due::Whole;
        }
    }

    pub fn event(&mut self, event: &Event<'_>) -> Result<(), StreamError> {
        match *event {
            Event::Key(key) => {
                self.before(true)?;
                string(key, self.out);
                self.out.push(':');
                self.due = Due::AfterKey;
            }
            Event::EndList | Event::EndMap => {
                let map = matches!(event, Event::EndMap);
                if matches!(self.due, Due::Whole | Due::AfterKey) || self.stack.top() != Some(map) {
                    return Err(self.refuse(StreamWhat::Unbalanced));
                }
                self.stack.pop();
                self.out.push(if map { '}' } else { ']' });
                self.due = Due::Next;
                self.after_value();
            }
            Event::StartList | Event::StartMap => {
                self.before(false)?;
                let map = matches!(event, Event::StartMap);
                self.stack.push(map).ok_or_else(|| self.refuse(StreamWhat::Unbalanced))?;
                self.out.push(if map { '{' } else { '[' });
                self.due = Due::First;
            }
            Event::Float(x) if !x.is_finite() => return Err(self.refuse(StreamWhat::NonFinite(x))),
            Event::Null => {
                self.before(false)?;
                self.out.push_str("null");
                self.after_value();
            }
            Event::Bool(b) => {
                self.before(false)?;
                self.out.push_str(if b { "true" } else { "false" });
                self.after_value();
            }
            Event::Int(n) => {
                self.before(false)?;
                self.out.int(n.as_i128());
                self.after_value();
            }
            Event::Float(x) => {
                self.before(false)?;
                self.out.float_debug(x);
                self.after_value();
            }
            Event::Text(text) => {
                self.before(false)?;
                string(text, self.out);
                self.after_value();
            }
        }
        self.events += 1;
        Ok(())
    }

    /// Checks that one whole value was written.
    pub fn finish(self) -> Result<(), StreamError> {
        match self.due {
            Due::Whole => Ok(()),
            Due::First | Due::AfterKey | Due::Next => Err(self.refuse(StreamWhat::Unfinished)),
        }
    }
}

fn string(text: Str<'_>, out: &mut impl Put) {
    match text.has_escapes() {
        true => {
            out.put_byte(b'"');
            out.put_str(text.raw());
            out.put_byte(b'"');
        }
        false => escape(text.raw(), out, Quote::Escaped),
    }
}
