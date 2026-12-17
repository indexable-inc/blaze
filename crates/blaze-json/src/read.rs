//! [`Reader`]: JSON text to [`Event`]s, one at a time.
//!
//! The reader checks the whole grammar as it goes (escapes and surrogate pairs included), so
//! a [`Str`] it hands out is known to decode; it does not see duplicate keys, which need
//! memory: [`read_in`](crate::read_in) checks those. It allocates only for nesting past the
//! first thousand levels.

use core::alloc::Allocator;

use blaze_data::Int;
use blaze_memchr::simd::{find_byte, find_json_string_special, skip_json_whitespace};
use blaze_own::String;

use crate::{Error, Expected, Limits, What, stack::Stack};

/// A string as written between its quotes, checked; decoded only when asked.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Str<'t> {
    raw: &'t str,
    // Every JSON escape shortens the spelling, including surrogate pairs.
    decoded_len: usize,
}

impl<'t> Str<'t> {
    const MAX_RESERVE: usize = 4096;

    /// Text to be written: no escapes in it yet (a writer escapes it).
    pub const fn plain(text: &'t str) -> Str<'t> {
        Str { raw: text, decoded_len: text.len() }
    }

    /// The text as written, escapes and all; for a [`Str::plain`], the text itself.
    pub fn raw(&self) -> &'t str {
        self.raw
    }

    pub fn has_escapes(&self) -> bool {
        self.decoded_len != self.raw.len()
    }

    /// The text borrowed, when it has no escapes.
    pub fn as_plain(&self) -> Option<&'t str> {
        (!self.has_escapes()).then_some(self.raw)
    }

    /// The decoded text appended to `out`.
    pub fn decode_into<A: Allocator>(&self, out: &mut String<A>) {
        if !self.has_escapes() {
            out.push_str(self.raw);
            return;
        }
        out.reserve(self.decoded_len.min(Self::MAX_RESERVE));
        let mut rest = self.raw;
        while let Some(i) = find_byte(rest.as_bytes(), b'\\') {
            // The reader accepted this exact escape. Keep the remaining text intact
            // if that invariant ever changes.
            let Ok((ch, end)) = escape(rest, i) else { break };
            let (Some(prefix), Some(tail)) = (rest.get(..i), rest.get(end..)) else { break };
            out.push_str(prefix);
            out.push(ch);
            rest = tail;
        }
        out.push_str(rest);
    }

    /// The decoded text in `alloc`.
    pub fn to_string_in<A: Allocator>(&self, alloc: A) -> String<A> {
        let mut out = String::with_capacity_in(self.decoded_len.min(Self::MAX_RESERVE), alloc);
        self.decode_into(&mut out);
        out
    }
}

/// The scalar and next byte offset for an escape starting at a backslash.
/// Both validation and decoding use the same surrogate and width checks.
fn escape(text: &str, i: usize) -> Result<(char, usize), Error> {
    let bytes = text.as_bytes();
    let ch = match bytes.get(i + 1) {
        Some(b'"') => '"',
        Some(b'\\') => '\\',
        Some(b'/') => '/',
        Some(b'b') => '\u{8}',
        Some(b'f') => '\u{c}',
        Some(b'n') => '\n',
        Some(b'r') => '\r',
        Some(b't') => '\t',
        Some(b'u') => {
            let unit = hex4(bytes, i + 2).map_err(|at| unexpected(text, at, Expected::Hex))?;
            let lone = Error { at: i, what: What::LoneSurrogate };
            let (scalar, end) = match unit {
                0xD800..=0xDBFF => {
                    if !matches!(bytes.get(i + 6..i + 8), Some(b"\\u")) {
                        return Err(lone);
                    }
                    let Ok(low @ 0xDC00..=0xDFFF) = hex4(bytes, i + 8) else { return Err(lone) };
                    (0x10000 + ((unit - 0xD800) << 10) + (low - 0xDC00), i + 12)
                }
                0xDC00..=0xDFFF => return Err(lone),
                _ => (unit, i + 6),
            };
            return Ok((char::from_u32(scalar).ok_or(lone)?, end));
        }
        None | Some(_) => {
            let what = match text.get(i + 1..).and_then(|rest| rest.chars().next()) {
                Some(found) => What::BadEscape { found },
                None => What::End { expected: Expected::Quote },
            };
            return Err(Error { at: i + 1, what });
        }
    };
    Ok((ch, i + 2))
}

fn unexpected(text: &str, at: usize, expected: Expected) -> Error {
    let what = match text.get(at..).and_then(|rest| rest.chars().next()) {
        None => What::End { expected },
        Some(found) => What::Unexpected { found, expected },
    };
    Error { at, what }
}

/// Four hex digits or the offset of the first missing or invalid digit.
fn hex4(bytes: &[u8], at: usize) -> Result<u32, usize> {
    let mut value = 0;
    for pos in at..at + 4 {
        let &d = bytes.get(pos).ok_or(pos)?;
        let v = match d {
            b'0'..=b'9' => d - b'0',
            b'a'..=b'f' => d - b'a' + 10,
            b'A'..=b'F' => d - b'A' + 10,
            _ => return Err(pos),
        };
        value = value * 16 + u32::from(v);
    }
    Ok(value)
}

/// One step of a JSON text.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Event<'t> {
    Null,
    Bool(bool),
    Int(Int),
    /// Finite.
    Float(f64),
    Text(Str<'t>),
    /// A map's key; its value's events follow.
    Key(Str<'t>),
    StartList,
    EndList,
    StartMap,
    EndMap,
}

/// An event and the byte offset it starts at.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Item<'t> {
    pub at: usize,
    pub event: Event<'t>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum State {
    /// A value: at the top, after `:`, or after `,` in a list.
    Value,
    /// Just after `[`.
    FirstInList,
    /// Just after `{`.
    FirstInMap,
    /// After `,` in a map.
    Key,
    /// After a whole value.
    AfterValue,
    /// Terminal. The reader's cursor now holds the diagnostic offset.
    Failed(What),
}

/// JSON text to [`Event`]s; see the module documentation.
pub struct Reader<'t, S: Allocator> {
    text: &'t str,
    at: usize,
    most_depth: usize,
    most_number_len: usize,
    stack: Stack<S>,
    state: State,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<State>() == 32);
#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Reader<'static, blaze_own::Alloc<'static>>>() == 240);

impl<'t, S: Allocator> Reader<'t, S> {
    /// A reader over `bytes`, refused when they are past the size limit or not UTF-8. Nesting
    /// past the first thousand levels is held in `scratch`, a bit a level, so any depth limit
    /// is accepted and none recurses.
    pub fn new_in(bytes: &'t [u8], limits: Limits, scratch: S) -> Result<Reader<'t, S>, Error> {
        if bytes.len() > limits.most_bytes {
            return Err(Error {
                at: 0,
                what: What::TooLarge { len: bytes.len(), most: limits.most_bytes },
            });
        }
        let text = match core::str::from_utf8(bytes) {
            Ok(text) => text,
            Err(error) => return Err(Error { at: error.valid_up_to(), what: What::Utf8 }),
        };
        Ok(Reader {
            text,
            at: 0,
            most_depth: limits.most_depth,
            most_number_len: limits.most_number_len,
            stack: Stack::new_in(scratch),
            state: State::Value,
        })
    }

    /// The text, as UTF-8.
    pub fn text(&self) -> &'t str {
        self.text
    }

    /// How many lists and maps are open.
    pub fn depth(&self) -> usize {
        self.stack.depth()
    }

    fn peek(&self) -> Option<u8> {
        self.text.as_bytes().get(self.at).copied()
    }

    fn err(&self, at: usize, what: What) -> Error {
        Error { at, what }
    }

    /// The error for what stands at `at`, where `expected` was wanted.
    fn unexpected(&self, at: usize, expected: Expected) -> Error {
        unexpected(self.text, at, expected)
    }

    fn spaces(&mut self) {
        if let Some(rest) = self.text.as_bytes().get(self.at..) {
            self.at += skip_json_whitespace(rest);
        }
    }

    /// The next event, or `None` once the top value is whole and only blanks follow.
    /// An error is terminal. Later calls return it without rescanning or accepting a suffix.
    pub fn next(&mut self) -> Result<Option<Item<'t>>, Error> {
        let result = self.advance();
        if let Err(error) = result {
            self.at = error.at;
            self.state = State::Failed(error.what);
        }
        result
    }

    fn advance(&mut self) -> Result<Option<Item<'t>>, Error> {
        loop {
            if !matches!(self.state, State::Failed(_)) {
                self.spaces();
            }
            let at = self.at;
            match self.state {
                State::Failed(what) => return Err(Error { at, what }),
                State::AfterValue => match (self.stack.top(), self.peek()) {
                    (None, None) => return Ok(None),
                    (None, Some(_)) => return Err(self.unexpected(at, Expected::End)),
                    (Some(true), Some(b',')) => {
                        self.at += 1;
                        self.state = State::Key;
                    }
                    (Some(false), Some(b',')) => {
                        self.at += 1;
                        self.state = State::Value;
                    }
                    (Some(true), Some(b'}')) => return Ok(Some(self.close(Event::EndMap))),
                    (Some(false), Some(b']')) => return Ok(Some(self.close(Event::EndList))),
                    (Some(true), None | Some(_)) => return Err(self.unexpected(at, Expected::CommaOrEndMap)),
                    (Some(false), None | Some(_)) => return Err(self.unexpected(at, Expected::CommaOrEndList)),
                },
                State::FirstInList if self.peek() == Some(b']') => {
                    return Ok(Some(self.close(Event::EndList)));
                }
                State::FirstInMap if self.peek() == Some(b'}') => {
                    return Ok(Some(self.close(Event::EndMap)));
                }
                State::FirstInMap | State::Key => {
                    let expected = if self.state == State::Key { Expected::Key } else { Expected::KeyOrEndMap };
                    if self.peek() != Some(b'"') {
                        return Err(self.unexpected(at, expected));
                    }
                    let key = self.string()?;
                    self.spaces();
                    if self.peek() != Some(b':') {
                        return Err(self.unexpected(self.at, Expected::Colon));
                    }
                    self.at += 1;
                    self.state = State::Value;
                    return Ok(Some(Item { at, event: Event::Key(key) }));
                }
                State::Value | State::FirstInList => {
                    let expected = if self.state == State::FirstInList { Expected::ValueOrEndList } else { Expected::Value };
                    return self.value(expected).map(Some);
                }
            }
        }
    }

    /// The `]` or `}` at the cursor.
    fn close(&mut self, event: Event<'t>) -> Item<'t> {
        let at = self.at;
        self.at += 1;
        self.stack.pop();
        self.state = State::AfterValue;
        Item { at, event }
    }

    fn open(&mut self, map: bool) -> Result<(), Error> {
        if self.stack.depth() == self.most_depth {
            return Err(self.err(self.at, What::TooDeep { most: self.most_depth }));
        }
        self.stack.push(map).ok_or(Error {
            at: self.at,
            what: What::TooDeep { most: self.most_depth },
        })?;
        self.at += 1;
        self.state = match map {
            true => State::FirstInMap,
            false => State::FirstInList,
        };
        Ok(())
    }

    fn value(&mut self, expected: Expected) -> Result<Item<'t>, Error> {
        let at = self.at;
        let event = match self.peek() {
            Some(b'{') => {
                self.open(true)?;
                return Ok(Item { at, event: Event::StartMap });
            }
            Some(b'[') => {
                self.open(false)?;
                return Ok(Item { at, event: Event::StartList });
            }
            Some(b'"') => Event::Text(self.string()?),
            Some(b't') => self.literal("true", Event::Bool(true))?,
            Some(b'f') => self.literal("false", Event::Bool(false))?,
            Some(b'n') => self.literal("null", Event::Null)?,
            Some(b'-' | b'0'..=b'9') => self.number()?,
            None | Some(_) => return Err(self.unexpected(at, expected)),
        };
        self.state = State::AfterValue;
        Ok(Item { at, event })
    }

    fn literal(&mut self, word: &'static str, event: Event<'t>) -> Result<Event<'t>, Error> {
        for (i, &b) in word.as_bytes().iter().enumerate() {
            let at = self.at + i;
            if self.text.as_bytes().get(at) != Some(&b) {
                return Err(self.unexpected(at, Expected::Literal(word)));
            }
        }
        self.at += word.len();
        Ok(event)
    }

    /// The string whose `"` is at the cursor, checked.
    fn string(&mut self) -> Result<Str<'t>, Error> {
        let bytes = self.text.as_bytes();
        let start = self.at + 1;
        let mut i = start;
        let mut saved = 0;
        loop {
            if let Some(rest) = bytes.get(i..) {
                i += find_json_string_special(rest);
            }
            match bytes.get(i) {
                None => return Err(self.err(i, What::End { expected: Expected::Quote })),
                Some(b'"') => break,
                Some(b'\\') => {
                    let (ch, end) = escape(self.text, i)?;
                    saved += end - i - ch.len_utf8();
                    i = end;
                }
                // Apart from quotes and escapes, the scan stops at control bytes.
                Some(&byte) => return Err(self.err(i, What::Control { byte })),
            }
        }
        self.at = i + 1;
        let raw = self.text.get(start..i).ok_or_else(|| self.err(start, What::Utf8))?;
        Ok(Str { raw, decoded_len: raw.len() - saved })
    }

    /// The number at the cursor: `-? (0 | [1-9][0-9]*) (. [0-9]+)? ([eE] [+-]? [0-9]+)?`.
    fn number(&mut self) -> Result<Event<'t>, Error> {
        let bytes = self.text.as_bytes();
        let start = self.at;
        let mut i = start;
        let negative = bytes.get(i) == Some(&b'-');
        if negative {
            i += 1;
        }
        let most = self.most_number_len;
        let digits = |i: usize| {
            let consumed = i.checked_sub(start).ok_or_else(|| self.unexpected(i, Expected::Digit))?;
            let remaining = most.saturating_sub(consumed);
            let rest = bytes.get(i..).ok_or_else(|| self.unexpected(i, Expected::Digit))?;
            let n = rest.iter().take(remaining.saturating_add(1)).take_while(|b| b.is_ascii_digit()).count();
            if consumed > most || n > remaining {
                return Err(Error { at: start, what: What::NumberTooLong { most } });
            }
            Ok(n)
        };
        let int_digits = digits(i)?;
        if int_digits == 0 {
            return Err(self.unexpected(i, Expected::Digit));
        }
        if bytes.get(i) == Some(&b'0') && int_digits > 1 {
            return Err(self.err(i, What::LeadingZero));
        }
        let int_start = i;
        i += int_digits;
        let int_end = i;
        let mut float = false;
        if bytes.get(i) == Some(&b'.') {
            float = true;
            i += 1;
            let n = digits(i)?;
            if n == 0 {
                return Err(self.unexpected(i, Expected::Digit));
            }
            i += n;
        }
        if let Some(b'e' | b'E') = bytes.get(i) {
            float = true;
            i += 1;
            if let Some(b'+' | b'-') = bytes.get(i) {
                i += 1;
            }
            let n = digits(i)?;
            if n == 0 {
                return Err(self.unexpected(i, Expected::Digit));
            }
            i += n;
        }
        self.at = i;
        if float {
            let written = self.text.get(start..i).ok_or_else(|| self.err(start, What::Utf8))?;
            return match written.parse::<f64>() {
                Ok(f) if f.is_finite() => Ok(Event::Float(f)),
                Ok(_) | Err(_) => Err(self.err(start, What::FloatOutOfRange)),
            };
        }
        let mut magnitude: u64 = 0;
        let integer = bytes.get(int_start..int_end).ok_or_else(|| self.unexpected(int_start, Expected::Digit))?;
        for &d in integer {
            magnitude =
                match magnitude.checked_mul(10).and_then(|m| m.checked_add(u64::from(d - b'0'))) {
                    Some(m) => m,
                    None => return Err(self.err(start, What::IntegerOutOfRange)),
                };
        }
        match negative {
            false => Ok(Event::Int(Int::from_u64(magnitude))),
            true => match 0i64.checked_sub_unsigned(magnitude) {
                Some(n) => Ok(Event::Int(Int::from_i64(n))),
                None => Err(self.err(start, What::IntegerOutOfRange)),
            },
        }
    }
}
