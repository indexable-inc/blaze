//! A [`Value`] as TOML text.
//!
//! The key-order rule: keys in the map's insertion order, except that in each table its plain
//! entries come before its sub-tables and arrays of tables (TOML can not go back to a table once
//! a header has left it). A sub-table gets a `[a.b]` header when it has plain entries or is
//! empty; one holding only tables is left implicit. From [`DocumentOptions::inline_from_depth`]
//! on, every table is written inline. TOML has no null and no bytes, and its integers are i64:
//! each is refused with the path to it, never quietly dropped or changed.

use core::{alloc::Allocator, fmt};

use blaze_data::{Map, Order, Step, Value, Visit, Walk, write_step};
use blaze_own::{Alloc, DropWith, Erased, LinearGuard, String, cap, cap::Vec, replace_linear};
use blaze_text::{Dbg, DebugForm, Put, Show, Shown, Writes as _};

/// How [`write_document`] lays a document out.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct DocumentOptions {
    /// Tables this many keys deep or deeper are written `{ inline }`; the root is depth 0, so
    /// with 2, `[dependencies]` gets a header and `serde = { version = "1" }` stays inline, as
    /// Cargo's manifests are written. Paths exceeding MOST_KEY_PARTS also switch to inline form.
    pub inline_from_depth: usize,
}

impl DocumentOptions {
    pub const CARGO: DocumentOptions = DocumentOptions { inline_from_depth: 2 };
}

/// What TOML cannot say.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Unwritable {
    Null,
    Bytes,
    /// An integer past `i64::MAX`.
    Integer(u64),
}

/// A value TOML cannot say: the path to it (`a.b[3]`, empty for the root) and what.
pub struct WriteError<A: Allocator> {
    path: cap::String,
    owner: A,
    pub what: Unwritable,
}

impl<A: Allocator> WriteError<A> {
    /// Path to the offending value, empty for the root.
    pub fn path(&self) -> &str {
        self.path.as_str()
    }
}

impl<A: Allocator> Drop for WriteError<A> {
    #[blaze::consumes]
    fn drop(&mut self) {
        let erased = Erased::new(&self.owner);
        replace_linear(&mut self.path, cap::String::new()).drop_with(erased.handle());
    }
}

/// `a.b[3]: null has no TOML form`.
impl<A: Allocator> Show for WriteError<A> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        let path = match self.path.is_empty() {
            true => "the value",
            false => self.path(),
        };
        out.str(path).str(": ");
        match self.what {
            Unwritable::Null => out.str("null has no TOML form"),
            Unwritable::Bytes => out.str("bytes have no TOML form; encode them as text first"),
            Unwritable::Integer(n) => out.int(n).str(" is past TOML's i64 integers"),
        };
    }
}

/// `WriteError(a.b[3]: ...)`.
impl<A: Allocator> DebugForm for WriteError<A> {
    fn debug_form(&self, out: &mut dyn Put) {
        out.str("WriteError(").show(self).byte(b')');
    }
}

/// The bridges `core::error::Error` needs: the text is [`Show`]'s and [`DebugForm`]'s.
impl<A: Allocator> fmt::Display for WriteError<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&Shown(self), f)
    }
}

impl<A: Allocator> fmt::Debug for WriteError<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&Shown(Dbg(self)), f)
    }
}

impl<A: Allocator> core::error::Error for WriteError<A> {}

/// The error for `what` at the steps `prefix` (a document's table path) and then where `walk`
/// stands (inside an inline value).
fn fail<A: Allocator, B: Allocator + Clone>(
    owner: B,
    prefix: &[Step<'_>],
    walk: &Walk<'_, A, B>,
    what: Unwritable,
) -> WriteError<B> {
    let mut error = WriteError { path: cap::String::new(), owner, what };
    {
        let erased = Erased::new(&error.owner);
        let mut path = TextSink(&mut error.path, erased.handle());
        let written = prefix
            .iter()
            .try_fold(false, |before, step| write_step(&mut path, *step, before))
            .and_then(|before| walk.path_after(&mut path, before));
        if written.is_err() {
            path.put_str("<path formatting failed>");
        }
    }
    error
}

/// A capability borrowed only for the duration of one append.
pub(super) struct TextSink<'s, 'a>(pub(super) &'s mut cap::String, pub(super) Alloc<'a>);

impl Put for TextSink<'_, '_> {
    fn put_str(&mut self, text: &str) {
        with alloc = self.1 { self.0.push_str(text) }
    }
}

impl fmt::Write for TextSink<'_, '_> {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        self.put_str(text);
        Ok(())
    }
}

fn bare_key(key: &str) -> bool {
    !key.is_empty() && key.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
}

// Strings and keys are spelled as cargo prints them: `toml_edit`'s default representation
// (`toml_writer`'s `TomlStringBuilder::as_default` and `TomlKeyBuilder::as_default`), so a
// manifest, config value or lockfile blaze writes is cargo's bytes.

/// What a string holds that decides its spelling.
struct Metrics(u8);

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Metrics>() == 1);

impl Metrics {
    const SINGLE: u8 = 1;
    const DOUBLE: u8 = 2;
    const TRIPLE_SINGLE: u8 = 4;
    const TRIPLE_DOUBLE: u8 = 8;
    const BACKSLASH: u8 = 16;
    const NEWLINE: u8 = 32;
    const CONTROL: u8 = 64;

    fn of(text: &str) -> Metrics {
        let mut flags = 0;
        let mut previous = [0, 0];
        for &b in text.as_bytes() {
            flags |= match b {
                b'\'' if previous == [b; 2] => Self::TRIPLE_SINGLE,
                b'\'' => Self::SINGLE,
                b'"' if previous == [b; 2] => Self::TRIPLE_DOUBLE,
                b'"' => Self::DOUBLE,
                b'\\' => Self::BACKSLASH,
                b'\t' => 0,
                b'\n' => Self::NEWLINE,
                0..=0x1f | 0x7f => Self::CONTROL,
                _ => 0,
            };
            let [_, last] = previous;
            previous = [last, b];
        }
        Metrics(flags)
    }

    fn permits_unescaped(&self, form: StringForm) -> bool {
        let forbidden = match form {
            StringForm::Basic => Self::BACKSLASH | Self::DOUBLE | Self::NEWLINE,
            StringForm::Literal => Self::SINGLE | Self::NEWLINE,
            StringForm::MultiLineBasic => Self::BACKSLASH | Self::TRIPLE_DOUBLE,
            StringForm::MultiLineLiteral => Self::TRIPLE_SINGLE,
        };
        self.0 & (Self::CONTROL | forbidden) == 0
    }
}

/// A TOML string's four spellings.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StringForm {
    /// `"..."`, with escapes where needed.
    Basic,
    /// `'...'`: no escapes, so no `'`, newline or control character.
    Literal,
    /// `"""..."""`, a newline as itself.
    MultiLineBasic,
    /// `'''...'''`: no escapes, at most two `'` in a row.
    MultiLineLiteral,
}

impl StringForm {
    /// The form cargo writes `text` in: basic when it needs no escape, else literal, else a
    /// multi-line form, else an escaped basic string.
    pub fn of(text: &str) -> StringForm {
        let m = Metrics::of(text);
        if m.permits_unescaped(StringForm::Basic) {
            StringForm::Basic
        } else if m.permits_unescaped(StringForm::Literal) {
            StringForm::Literal
        } else if m.permits_unescaped(StringForm::MultiLineBasic) {
            StringForm::MultiLineBasic
        } else if m.permits_unescaped(StringForm::MultiLineLiteral) {
            StringForm::MultiLineLiteral
        } else if m.0 & Metrics::NEWLINE != 0 {
            StringForm::MultiLineBasic
        } else {
            StringForm::Basic
        }
    }

    /// Whether `text` can be spelled this way and read back as itself.
    pub fn holds(self, text: &str) -> bool {
        match self {
            StringForm::Basic | StringForm::MultiLineBasic => true,
            StringForm::Literal | StringForm::MultiLineLiteral => Metrics::of(text).permits_unescaped(self),
        }
    }
}

/// `text` as a TOML string value, in the form cargo writes it ([`StringForm::of`]).
pub fn write_string<B: Allocator>(text: &str, out: &mut String<B>) {
    write_string_as(text, StringForm::of(text), out);
}

/// `text` as a TOML string in `form`; refused, with nothing written, when the form cannot
/// hold it ([`StringForm::holds`]).
pub fn write_string_in_form(text: &str, form: StringForm, out: &mut cap::String) -> Result<(), StringForm>
    using alloc: Alloc<'_> {
    match form.holds(text) {
        true => {
            write_string_as(text, form, &mut TextSink(out, alloc));
            Ok(())
        }
        false => Err(form),
    }
}

fn write_string_as(text: &str, form: StringForm, out: &mut impl Put) {
    let delimiter = match form {
        StringForm::Literal => "'",
        StringForm::Basic => "\"",
        StringForm::MultiLineLiteral => "'''",
        StringForm::MultiLineBasic => "\"\"\"",
    };
    let multi_line = matches!(form, StringForm::MultiLineLiteral | StringForm::MultiLineBasic);
    out.put_str(delimiter);
    // A newline just after the opening delimiter is trimmed when read, so a text that has
    // newlines starts on the next line, as cargo writes it.
    if multi_line && text.contains('\n') {
        out.put_byte(b'\n');
    }
    match form {
        StringForm::Literal | StringForm::MultiLineLiteral => out.put_str(text),
        StringForm::Basic | StringForm::MultiLineBasic => escape(text, multi_line, out),
    }
    out.put_str(delimiter);
}

/// `text` in a basic string: `"` escaped past the run a multi-line string allows, the short
/// escapes, `\uXXXX` for the other control characters, a newline as itself in a multi-line one.
fn escape(text: &str, multi_line: bool, out: &mut impl Put) {
    let most_quotes = if multi_line { 2 } else { 0 };
    let mut quotes = 0;
    let mut run = 0;
    for (i, &b) in text.as_bytes().iter().enumerate() {
        if b == b'"' {
            quotes += 1;
            if quotes <= most_quotes {
                continue;
            }
            // An escaped quote ends the run, as toml_writer counts it.
            quotes = 0;
        } else {
            quotes = 0;
        }
        let short = match b {
            b'"' => "\\\"",
            b'\\' => "\\\\",
            b'\n' if multi_line => continue,
            b'\n' => "\\n",
            b'\r' => "\\r",
            b'\t' => "\\t",
            0x08 => "\\b",
            0x0C => "\\f",
            0x00..=0x1F | 0x7F => "",
            _ => continue,
        };
        if let Some(prefix) = text.get(run..i) {
            out.put_str(prefix);
        }
        match short.is_empty() {
            true => {
                out.str("\\u").hex_upper_fixed(b, 4);
            }
            false => out.put_str(short),
        }
        run = i + 1;
    }
    if let Some(tail) = text.get(run..) {
        out.put_str(tail);
    }
}

/// `key` as a TOML key, as cargo writes it: bare when it can be, else a basic string when it
/// needs no escape, else a literal one, else a basic string with escapes.
pub fn write_key<B: Allocator>(key: &str, out: &mut String<B>) {
    key_to(key, out);
}

pub(super) fn key_to(key: &str, out: &mut impl Put) {
    if bare_key(key) {
        out.put_str(key);
        return;
    }
    let m = Metrics::of(key);
    let form = if !m.permits_unescaped(StringForm::Basic) && m.permits_unescaped(StringForm::Literal) {
        StringForm::Literal
    } else {
        StringForm::Basic
    };
    write_string_as(key, form, out);
}

/// A dotted key, `a.b."c d"`: each part as [`write_key`] writes it, joined by `.`.
pub fn write_dotted_key<K: AsRef<str>>(parts: &[K], out: &mut cap::String) using alloc: Alloc<'_> {
    let out = &mut TextSink(out, alloc);
    for (i, part) in parts.iter().enumerate() {
        if i > 0 {
            out.put_byte(b'.');
        }
        key_to(part.as_ref(), out);
    }
}

/// `value` as an inline TOML value (`1`, `"x"`, `[1, 2]`, `{ a = 1 }`) appended to `out`,
/// walked with a stack in the same capability as the output.
pub fn write_inline<'a, A: Allocator>(value: &Value<A>, out: &mut cap::String) -> Result<(), WriteError<Alloc<'a>>>
    using alloc: Alloc<'a> {
    inline(value, &mut TextSink(out, alloc), &[], alloc)
}

/// [`write_inline`] for the value at the steps `prefix`, which an error's path starts with.
pub(super) fn inline<A: Allocator, B: Allocator + Clone>(
    value: &Value<A>,
    out: &mut impl Put,
    prefix: &[Step<'_>],
    owner: B,
) -> Result<(), WriteError<B>> {
    let mut walk = Walk::new_in(value, Order::Insertion, owner.clone());
    while let Some(visit) = walk.next() {
        match visit {
            Visit::Leaf(Value::Null) => return Err(fail(owner, prefix, &walk, Unwritable::Null)),
            Visit::Leaf(Value::Bytes(_)) => return Err(fail(owner, prefix, &walk, Unwritable::Bytes)),
            Visit::Leaf(Value::Bool(true)) => out.put_str("true"),
            Visit::Leaf(Value::Bool(false)) => out.put_str("false"),
            Visit::Leaf(Value::Int(n)) => {
                if let Some(unsigned) = n.as_u64() {
                    if i64::try_from(unsigned).is_err() {
                        return Err(fail(owner, prefix, &walk, Unwritable::Integer(unsigned)));
                    }
                }
                out.int(n.as_i128());
            }
            Visit::Leaf(Value::Float(x)) => float(*x, out),
            Visit::Leaf(Value::Text(text)) => write_string_as(text.as_str(), StringForm::of(text.as_str()), out),
            Visit::StartList(_) | Visit::Leaf(Value::List(_)) => out.put_byte(b'['),
            Visit::Item(i) => {
                if i > 0 {
                    out.put_str(", ");
                }
            }
            Visit::EndList(_) => out.put_byte(b']'),
            Visit::StartMap(map) => out.put_str(if map.is_empty() { "{" } else { "{ " }),
            Visit::Leaf(Value::Map(map)) => out.put_str(if map.is_empty() { "{" } else { "{ " }),
            Visit::Key(i, key) => {
                if i > 0 {
                    out.put_str(", ");
                }
                key_to(key, out);
                out.put_str(" = ");
            }
            Visit::EndMap(len) => out.put_str(if len == 0 { "}" } else { " }" }),
        }
    }
    Ok(())
}

fn float(x: f64, out: &mut impl Put) {
    if x.is_nan() {
        out.put_str(if x.is_sign_negative() { "-nan" } else { "nan" });
    } else if x.is_infinite() {
        out.put_str(if x < 0.0 { "-inf" } else { "inf" });
    } else {
        // Debug is the shortest text that reads back as `x`, always with a `.` or an `e`.
        out.float_debug(x);
    }
}

enum Entry<'v, A: Allocator> {
    Plain,
    Table(&'v Map<A>),
    Tables(Option<&'v Map<A>>),
}

#[derive(Clone, Copy)]
struct Path {
    depth: usize,
}

impl Path {
    fn child(self) -> Self {
        Self { depth: self.depth + 1 }
    }
}

fn entry<'v, A: Allocator>(value: &'v Value<A>, path: Path, options: DocumentOptions, element: usize) -> Entry<'v, A> {
    if path.depth >= options.inline_from_depth || path.depth > crate::MOST_KEY_PARTS {
        return Entry::Plain;
    }
    // A nonzero cursor is reached only after checking this immutable list once.
    match value {
        Value::Map(map) => Entry::Table(map),
        Value::List(list) if element != 0 || (!list.is_empty() && list.as_slice().iter().all(|v| matches!(v, Value::Map(_)))) => {
            Entry::Tables(list.as_slice().get(element).and_then(Value::as_map))
        }
        Value::List(_) | Value::Null | Value::Bool(_) | Value::Int(_) | Value::Float(_)
        | Value::Text(_) | Value::Bytes(_) => Entry::Plain,
    }
}

/// A table being written and the next entry and array element to visit.
struct Table<'v, A: Allocator> {
    map: &'v Map<A>,
    next: usize,
    element: usize,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Table<'_, Alloc<'_>>>() == 24);

// By hand: a derive would ask `A: Copy` of the allocator, which only the reference holds.
impl<A: Allocator> Clone for Table<'_, A> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<A: Allocator> Copy for Table<'_, A> {}

/// `map` as a TOML document appended to `out`, by the order rule in this module's docs. Tables
/// are walked with a stack, and the path in steps, in `out`'s allocator, so no depth recurses.
pub fn write_document<A: Allocator, B: Allocator + Clone>(
    map: &Map<A>,
    out: &mut String<B>,
    options: DocumentOptions,
) -> Result<(), WriteError<B>> {
    let erased = Erased::new(out.allocator().clone());
    let scratch = erased.handle();
    with alloc = scratch {
        let mut steps = LinearGuard::new(Vec::<Step<'_>>::new(), |v| v.drop_with(scratch));
        let mut stack = LinearGuard::new(Vec::new(), |v| v.drop_with(scratch));
        let root = Path { depth: 0 };
        plain(map, root, out, options, &mut steps)?;
        stack.push(Table { map, next: 0, element: 0 });
        while let Some((top, parents)) = stack.as_mut_slice().split_last_mut() {
            let table = *top;
            let Some((key, value)) = table.map.entry_at(table.next) else {
                // Each non-root table pushed a key followed by an optional array index.
                if !parents.is_empty() && matches!(steps.pop(), Some(Step::Index(_))) {
                    steps.pop();
                }
                stack.pop();
                continue;
            };
            let path = Path { depth: parents.len() + 1 };
            let (child, array) = match entry(value, path, options, table.element) {
                Entry::Plain => {
                    top.next += 1;
                    continue;
                }
                Entry::Table(child) => {
                    top.next += 1;
                    (child, false)
                }
                Entry::Tables(child) => match child {
                    None => {
                        top.next += 1;
                        top.element = 0;
                        continue;
                    }
                    Some(child) => {
                        top.element += 1;
                        (child, true)
                    }
                },
            };
            steps.push(Step::Key(key));
            let header_due = match array {
                true => true,
                false => {
                    child.is_empty() || child.iter().any(|(_, v)| matches!(entry(v, path.child(), options, 0), Entry::Plain))
                }
            };
            if header_due {
                header(out, steps.as_slice(), array);
            }
            if array {
                steps.push(Step::Index(table.element));
            }
            plain(child, path, out, options, &mut steps)?;
            stack.push(Table { map: child, next: 0, element: 0 });
        }
        Ok(())
    }
}

/// `[a.b]` or `[[a.b]]` for the table at `steps` (its keys; indices are not in a header).
fn header<B: Allocator>(out: &mut String<B>, steps: &[Step<'_>], array: bool) {
    if !out.is_empty() {
        out.push('\n');
    }
    out.push_str(if array { "[[" } else { "[" });
    let mut first = true;
    for step in steps {
        if let Step::Key(key) = step {
            if !first {
                out.push('.');
            }
            write_key(key, out);
            first = false;
        }
    }
    out.push_str(if array { "]]\n" } else { "]\n" });
}

/// The plain entries of `map`, a table at `depth` whose path is `steps`, as `key = value`
/// lines; `steps` is as it was after.
fn plain<'v, A: Allocator, B: Allocator + Clone>(
    map: &'v Map<A>,
    path: Path,
    out: &mut String<B>,
    options: DocumentOptions,
    steps: &mut Vec<Step<'v>>,
) -> Result<(), WriteError<B>> using alloc: Alloc<'_> {
    for (key, value) in map.iter() {
        if let Entry::Plain = entry(value, path.child(), options, 0) {
            write_key(key, out);
            out.push_str(" = ");
            steps.push(Step::Key(key));
            let owner = out.allocator().clone();
            let written = inline(value, out, steps.as_slice(), owner);
            steps.pop();
            written?;
            out.push('\n');
        }
    }
    Ok(())
}
