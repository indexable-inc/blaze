//! The streaming form, as blaze-json's: bytes to [`Event`]s ([`Decoder`]) and events to
//! bytes ([`Encoder`]). A list's and a map's event carries its length, since CBOR's heads say
//! it first. Both hold the encoding rules: the decoder refuses what breaks them, the encoder
//! refuses an event that would (a key out of order is refused, not moved: a stream cannot be
//! reordered, and choosing quietly is not this crate's).

use core::{alloc::Allocator, cmp::Ordering, fmt};

use blaze_data::Int;
use blaze_own::{Erased, Vec, cap, replace_linear};

use crate::{Error, Limits, Reader, major, why, write};

/// One step of a value.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Event<'a> {
    Null,
    Bool(bool),
    Int(Int),
    Float(f64),
    Bytes(&'a [u8]),
    Text(&'a str),
    /// A map's key; its value's events follow.
    Key(&'a str),
    StartList { len: usize },
    EndList,
    StartMap { len: usize },
    EndMap,
}

/// An event and the offset it starts at.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Item<'a> {
    pub at: usize,
    pub event: Event<'a>,
}

/// What an open container takes next: one state, in place of a map flag and a key flag.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Due {
    /// A list's next item.
    Item,
    /// A map's next key.
    Key,
    /// The value of the map's key just read.
    Value,
}

impl Due {
    /// The state of a container opened as a map (`map`) or a list.
    fn opened(map: bool) -> Due {
        if map { Due::Key } else { Due::Item }
    }

    fn is_map(self) -> bool {
        self != Due::Item
    }

    /// The state after an item (a list's) or a value (a map's) was taken.
    fn after_item(self) -> Due {
        match self {
            Due::Item => Due::Item,
            Due::Key | Due::Value => Due::Key,
        }
    }
}

#[derive(Clone, Copy)]
struct Frame {
    /// Items (a map's: entries) still to come.
    left: usize,
    due: Due,
    /// The previous key's encoded bytes, as a range; empty before the first.
    prev: (usize, usize),
}

/// Keep teardown local to the frames so it never borrows the input or output.
struct Stack<A: Allocator> {
    frames: cap::Vec<Frame>,
    storage: A,
}

impl<A: Allocator> Stack<A> {
    fn new(storage: A) -> Self {
        Self { frames: cap::Vec::new(), storage }
    }
}

impl<A: Allocator> Drop for Stack<A> {
    fn drop(&mut self) {
        replace_linear(&mut self.frames, cap::Vec::new()).drop_with_fn(&self.storage, drop);
    }
}

/// Where a stream is in its one value.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Place {
    /// Nothing read or written yet.
    Before,
    /// The value has begun (it may also have ended: the stack says).
    Begun,
}

/// Bytes to events, one at a time, within [`Limits`]. A pull reader over the whole input (the
/// input is one record already in memory), not a `feed`/`finish` codec: see the crate's docs.
pub struct Decoder<'a, A: Allocator> {
    reader: Reader<'a>,
    limits: Limits,
    values_left: usize,
    /// One byte per unread head, including keys and siblings in all ancestors.
    heads_due: usize,
    payload_left: usize,
    stack: Stack<A>,
    place: Place,
}

/// `(new, prev)` keys' encodings compared: the rule's refusal if `new` is not after `prev`.
fn key_order(bytes: &[u8], start: usize, end: usize, prev: (usize, usize)) -> Result<(), &'static str> {
    let new = bytes.get(start..end).ok_or(why::KEY_ORDER)?;
    let prev = bytes.get(prev.0..prev.1).ok_or(why::KEY_ORDER)?;
    if prev.is_empty() {
        return Ok(());
    }
    match prev.cmp(new) {
        Ordering::Less => Ok(()),
        Ordering::Equal => Err(why::KEY_TWICE),
        Ordering::Greater => Err(why::KEY_ORDER),
    }
}

impl<'a, A: Allocator> Decoder<'a, A> {
    /// A decoder of `input`, its stack in `alloc`; an input past `limits.most_bytes` refused.
    pub fn new_in(input: &'a [u8], limits: Limits, alloc: A) -> Result<Decoder<'a, A>, Error> {
        if input.len() > limits.most_bytes {
            return Err(Error { at: 0, why: why::TOO_LARGE });
        }
        Ok(Decoder {
            reader: Reader::new(input),
            limits,
            values_left: Limits::MOST_VALUES - 1, // the root
            heads_due: 1,
            payload_left: limits.most_bytes.min(Limits::SHIPPED.most_bytes),
            stack: Stack::new(alloc),
            place: Place::Before,
        })
    }

    /// Where the next event starts.
    pub fn at(&self) -> usize {
        self.reader.at
    }

    fn fail<T>(&self, at: usize, why: &'static str) -> Result<T, Error> {
        Err(Error { at, why })
    }

    /// The next event; `None` once the one value has ended where the input does.
    pub fn next(&mut self) -> Result<Option<Item<'a>>, Error> {
        let at = self.reader.at;
        match self.stack.frames.as_slice().last() {
            Some(top) if top.left == 0 && top.due != Due::Value => {
                let map = top.due.is_map();
                self.stack.frames.pop();
                let event = if map { Event::EndMap } else { Event::EndList };
                return Ok(Some(Item { at, event }));
            }
            Some(top) if top.due == Due::Key => return self.key().map(Some),
            Some(_) => {}
            None if self.place == Place::Begun => {
                self.reader.end()?;
                return Ok(None);
            }
            None => {}
        }
        // Commit the parent only after a successful read. A container value
        // pushes a new frame, so remember the parent's index before reading.
        let parent = self.stack.frames.len().checked_sub(1);
        let item = self.value()?;
        self.heads_due -= 1;
        if let Some(index) = parent {
            let error = Error { at, why: why::END_IN_VALUE };
            let top = self.stack.frames.get_mut_at(index).ok_or(error)?;
            top.left = top.left.checked_sub(1).ok_or(error)?;
            top.due = top.due.after_item();
        } else {
            self.place = Place::Begun;
        }
        Ok(Some(item))
    }

    fn key(&mut self) -> Result<Item<'a>, Error> {
        let start = self.reader.at;
        match self.reader.input.get(start) {
            None => return self.fail(start, why::END_AT_VALUE),
            Some(first) if first >> 5 != major::TEXT => return self.fail(start, why::KEY_NOT_TEXT),
            Some(_) => {}
        }
        let (cap, reason) = self.payload_cap(why::TEXT_PAST_INPUT);
        let mut reader = self.payload_reader()?;
        let key = reader.text(cap, reason)?;
        let end = reader.at;
        let Some(top) = self.stack.frames.as_mut_slice().last_mut() else {
            return self.fail(start, why::NOT_MAP);
        };
        if let Err(why) = key_order(self.reader.input, start, end, top.prev) {
            return self.fail(start, why);
        }
        self.reader.at = end;
        self.payload_left -= key.len();
        self.heads_due -= 1;
        top.prev = (start, end);
        top.due = Due::Value;
        Ok(Item { at: start, event: Event::Key(key) })
    }

    // Leave one byte per pending head, including a key's value and all
    // ancestor siblings. Bound the whole string (head and payload) before
    // UTF-8 validation or an owned copy, keeping offsets input-relative.
    fn payload_reader(&self) -> Result<Reader<'a>, Error> {
        let at = self.reader.at;
        let error = Error { at, why: why::END_AT_VALUE };
        let pending = self.heads_due.checked_sub(1).ok_or(error)?;
        let end = self.reader.input.len().checked_sub(pending).ok_or(error)?;
        let input = self.reader.input.get(..end).ok_or(error)?;
        Ok(Reader { input, at })
    }

    // Check the budget at the head, before UTF-8 validation. When the rest of the
    // input fits, let Reader diagnose impossible lengths as truncated input.
    fn payload_cap(&self, past: &'static str) -> (usize, &'static str) {
        if self.payload_left < self.reader.input.len() - self.reader.at {
            (self.payload_left, why::TOO_MUCH_PAYLOAD)
        } else {
            (usize::MAX, past)
        }
    }

    fn open(&mut self, start: usize, len: usize, map: bool) -> Result<(), Error> {
        if self.stack.frames.len() >= self.limits.most_depth {
            self.reader.at = start;
            return self.fail(start, why::TOO_DEEP);
        }
        // Charge every child before exposing the length to a builder. Closing a
        // container keeps its children in the tree, so never refund these slots.
        let Some(left) = self.values_left.checked_sub(len) else {
            self.reader.at = start;
            return self.fail(start, why::TOO_MANY_VALUES);
        };
        // Reader checked the new count in isolation. Reserve space for siblings
        // too, without walking the stack. The current head retires in next().
        // At most two heads per charged value can be outstanding.
        let children = if map { 2 * len } else { len };
        if self.heads_due - 1 + children > self.reader.input.len() - self.reader.at {
            self.reader.at = start;
            return self.fail(start, if map { why::MAP_PAST_INPUT } else { why::ARRAY_PAST_INPUT });
        }
        let frame = Frame { left: len, due: Due::opened(map), prev: (0, 0) };
        let erased = Erased::new(&self.stack.storage);
        let pushed = with alloc = erased.handle() { self.stack.frames.try_push(frame) };
        if pushed.is_err() {
            self.reader.at = start;
            return self.fail(start, why::ALLOCATION);
        }
        self.values_left = left;
        self.heads_due += children;
        Ok(())
    }

    fn value(&mut self) -> Result<Item<'a>, Error> {
        let start = self.reader.at;
        let Some(&first) = self.reader.input.get(start) else {
            return self.fail(start, why::END_AT_VALUE);
        };
        let event = match first >> 5 {
            major::UINT => Event::Int(Int::from_u64(self.reader.uint()?)),
            major::NEGATIVE => {
                let n = self.reader.number(major::NEGATIVE, why::NOT_UINT)?;
                match i64::try_from(n) {
                    // -1 - n, which is !n for n in i64.
                    Ok(n) => Event::Int(Int::from_i64(!n)),
                    Err(_) => {
                        self.reader.at = start;
                        return self.fail(start, why::NEGATIVE_PAST_I64);
                    }
                }
            }
            major::BYTES => {
                let (cap, reason) = self.payload_cap(why::BYTES_PAST_INPUT);
                let mut reader = self.payload_reader()?;
                let bytes = reader.bytes(cap, reason)?;
                self.reader.at = reader.at;
                self.payload_left -= bytes.len();
                Event::Bytes(bytes)
            }
            major::TEXT => {
                let (cap, reason) = self.payload_cap(why::TEXT_PAST_INPUT);
                let mut reader = self.payload_reader()?;
                let text = reader.text(cap, reason)?;
                self.reader.at = reader.at;
                self.payload_left -= text.len();
                Event::Text(text)
            }
            major::ARRAY => {
                let len = self.reader.array(usize::MAX, why::ARRAY_PAST_INPUT)?;
                self.open(start, len, false)?;
                Event::StartList { len }
            }
            major::MAP => {
                let len = self.reader.map(usize::MAX, why::MAP_PAST_INPUT)?;
                self.open(start, len, true)?;
                Event::StartMap { len }
            }
            major::TAG => return self.fail(start, why::TAG),
            _ => self.simple(start, first)?,
        };
        Ok(Item { at: start, event })
    }

    fn simple(&mut self, start: usize, first: u8) -> Result<Event<'a>, Error> {
        let size = match first {
            write::FALSE => return self.step(Event::Bool(false)),
            write::TRUE => return self.step(Event::Bool(true)),
            write::NULL => return self.step(Event::Null),
            write::HALF => 2,
            write::SINGLE => 4,
            write::DOUBLE => 8,
            0xff => return self.fail(start, why::INDEFINITE),
            _ => return self.fail(start, why::SIMPLE),
        };
        self.reader.at += 1;
        let raw = match self.reader.take(size) {
            Ok(raw) => raw,
            Err(_) => {
                self.reader.at = start;
                return self.fail(start, why::END_IN_VALUE);
            }
        };
        let (x, refused) = match *raw {
            [a, b] => {
                let half = u16::from_be_bytes([a, b]);
                let x = write::from_half(half);
                (x, x.is_nan() && half != write::NAN_HALF)
            }
            [a, b, c, d] => {
                let x = f64::from(f32::from_be_bytes([a, b, c, d]));
                (x, x.is_nan() || write::to_half(x).is_some())
            }
            [a, b, c, d, e, f, g, h] => {
                let x = f64::from_be_bytes([a, b, c, d, e, f, g, h]);
                (x, x.is_nan() || write::to_half(x).is_some() || write::to_single(x).is_some())
            }
            _ => {
                self.reader.at = start;
                return self.fail(start, why::END_IN_VALUE);
            }
        };
        if refused {
            self.reader.at = start;
            let why = if x.is_nan() { why::NAN_NOT_CANONICAL } else { why::FLOAT_NOT_SHORTEST };
            return self.fail(start, why);
        }
        Ok(Event::Float(x))
    }

    fn step(&mut self, event: Event<'a>) -> Result<Event<'a>, Error> {
        self.reader.at += 1;
        Ok(event)
    }
}

#[test]
fn payload_is_charged_before_utf8_and_only_once() {
    let storage = blaze_own::Inline::<1024>::new();
    let bytes = [0xa1, 0x61, b'k', 0x82, 0x41, 1, 0x61, 0xff];
    let limits = Limits { most_bytes: usize::MAX, ..Limits::SHIPPED };
    let mut decoder = crate::must_ok(Decoder::new_in(&bytes, limits, &storage), "create decoder");
    assert_eq!(decoder.payload_left, Limits::SHIPPED.most_bytes);
    // Exercise the boundary without a 256 MiB fixture.
    decoder.payload_left = 2;
    for _ in 0..4 {
        assert!(crate::must_ok(decoder.next(), "decode event").is_some());
    }
    for _ in 0..2 {
        assert_eq!(decoder.next(), Err(Error { at: 6, why: why::TOO_MUCH_PAYLOAD }));
        assert_eq!(decoder.at(), 6);
        assert_eq!(decoder.payload_left, 0);
    }
}

/// `Ok` when `bytes` are exactly one value in this crate's encoding within `limits`: every
/// rule of the crate's docs held, keys text in their order and none twice, nothing after the
/// value. Otherwise the first offence and its offset, the [`Error`] [`crate::read_in`] gives
/// for the same bytes, barring allocation failures. Builds only the [`Decoder`]'s stack
/// of open containers, in `alloc`. The check a test or a peer holds bytes written by hand to
/// (blaze-launch's wire), with no type to read them into.
pub fn check<A: Allocator>(bytes: &[u8], limits: Limits, alloc: A) -> Result<(), Error> {
    let mut decoder = Decoder::new_in(bytes, limits, alloc)?;
    // The decoder answers `None` only once the one value has ended where the input does.
    while decoder.next()?.is_some() {}
    Ok(())
}

/// A misuse of the [`Encoder`]: the event's 0-based index and what.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct StreamError {
    pub event: usize,
    pub what: StreamWhat,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StreamWhat {
    /// A key where a value is due, or outside a map.
    KeyNotDue,
    /// A value where a map's key is due.
    KeyDue,
    /// More items than the list's or map's length.
    TooMany,
    /// An end before the length's items, or after a key with no value.
    TooFew,
    /// An end of a list in a map, or of a map in a list, or of nothing.
    Unbalanced,
    /// A key not after the one before it in the rule's order.
    KeyOrder,
    KeyTwice,
    /// An event after the one value ended.
    AfterEnd,
    /// `finish` before the value ended.
    Unfinished,
}

impl fmt::Display for StreamError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "CBOR event {}: {:?}", self.event, self.what)
    }
}

impl core::error::Error for StreamError {}

/// Events to deterministic bytes appended to `out`; its stack in its own allocator.
pub struct Encoder<'o, A: Allocator, S: Allocator> {
    out: &'o mut Vec<u8, A>,
    stack: Stack<S>,
    count: usize,
    written: Written,
}

/// Whether the encoder's one value is whole.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Written {
    /// Not yet begun, or begun and not ended.
    Open,
    /// Ended: any further event is refused.
    Whole,
}

impl Written {
    /// `Whole` once the stack of open containers is empty after an event.
    fn after(stack_empty: bool) -> Written {
        if stack_empty { Written::Whole } else { Written::Open }
    }
}

impl<'o, A: Allocator, S: Allocator> Encoder<'o, A, S> {
    pub fn new_in(out: &'o mut Vec<u8, A>, alloc: S) -> Encoder<'o, A, S> {
        Encoder { out, stack: Stack::new(alloc), count: 0, written: Written::Open }
    }

    fn fail(&self, what: StreamWhat) -> Result<(), StreamError> {
        Err(StreamError { event: self.count, what })
    }

    pub fn event(&mut self, event: &Event<'_>) -> Result<(), StreamError> {
        let Some(next) = self.count.checked_add(1) else { return self.fail(StreamWhat::TooMany) };
        let result = self.step(event);
        self.count = next;
        result
    }

    fn step(&mut self, event: &Event<'_>) -> Result<(), StreamError> {
        if self.written == Written::Whole {
            return self.fail(StreamWhat::AfterEnd);
        }
        let Some((head, payload)) = event.parts() else {
            let map = matches!(event, Event::EndMap);
            let Some(top) = self.stack.frames.as_slice().last() else { return self.fail(StreamWhat::Unbalanced) };
            if top.due.is_map() != map {
                return self.fail(StreamWhat::Unbalanced);
            }
            if top.left != 0 || top.due == Due::Value {
                return self.fail(StreamWhat::TooFew);
            }
            self.stack.frames.pop();
            self.written = Written::after(self.stack.frames.is_empty());
            return Ok(());
        };

        let start = self.out.len();
        if matches!(event, Event::Key(_)) {
            let Some(top) = self.stack.frames.as_mut_slice().last_mut() else { return self.fail(StreamWhat::KeyNotDue) };
            if top.due != Due::Key {
                return self.fail(StreamWhat::KeyNotDue);
            }
            if top.left == 0 {
                return self.fail(StreamWhat::TooMany);
            }
            head.append(self.out, payload);
            let end = self.out.len();
            if let Err(why) = key_order(self.out.as_slice(), start, end, top.prev) {
                self.out.truncate(start);
                let what = if why == why::KEY_TWICE { StreamWhat::KeyTwice } else { StreamWhat::KeyOrder };
                return self.fail(what);
            }
            top.prev = (start, end);
            top.due = Due::Value;
            return Ok(());
        }

        // Reserve a child frame before committing bytes or consuming a parent slot.
        if let Some(top) = self.stack.frames.as_slice().last() {
            if top.due == Due::Key {
                return self.fail(StreamWhat::KeyDue);
            }
            if top.left == 0 {
                return self.fail(StreamWhat::TooMany);
            }
        }
        let erased = Erased::new(&self.stack.storage);
        if matches!(event, Event::StartList { .. } | Event::StartMap { .. }) {
            with alloc = erased.handle() { self.stack.frames.reserve(1); }
        }
        head.append(self.out, payload);
        if let Some(top) = self.stack.frames.as_mut_slice().last_mut() {
            top.left -= 1;
            top.due = top.due.after_item();
        }
        if let Event::StartList { len } | Event::StartMap { len } = *event {
            let map = matches!(event, Event::StartMap { .. });
            with alloc = erased.handle() {
                self.stack.frames.push(Frame { left: len, due: Due::opened(map), prev: (0, 0) });
            }
        }
        self.written = Written::after(self.stack.frames.is_empty());
        Ok(())
    }

    /// The value is whole.
    pub fn finish(self) -> Result<(), StreamError> {
        match self.written {
            Written::Whole => Ok(()),
            Written::Open => Err(StreamError { event: self.count, what: StreamWhat::Unfinished }),
        }
    }
}
