//! Typed reading: a [`Cursor`] is a value and the path to it, and every refusal is a
//! [`ShapeError`] naming that path: `a.b[3]: expected text, found integer`.
//!
//! The path is a chain of [`At`]s on the stack, one per step down, and is written out only when
//! an error is made, into the cursor's allocator; reading a value that fits allocates nothing
//! for the path.

#![blaze::sans_io]

use core::alloc::Allocator;
use core::{cell::RefCell, fmt, fmt::Write as _};

use blaze_own::{BTreeSet, Erased, String, Vec, cap, replace_linear};

use crate::{FromValue, Kind, Map, Value};

/// One step down from the root.
#[derive(Clone, Copy, Debug)]
pub enum Step<'p> {
    Root,
    Key(&'p str),
    Index(usize),
}

/// Where a value is: its step and the place it was stepped from.
#[derive(Clone, Copy)]
pub struct At<'p> {
    parent: Option<&'p At<'p>>,
    step: Step<'p>,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<At<'static>>() == 32);

const MAX_DEPTH: usize = 64;

impl fmt::Debug for At<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("At(")?;
        self.write_into(f)?;
        f.write_str(")")
    }
}

impl<'p> At<'p> {
    pub const ROOT: At<'static> = At { parent: None, step: Step::Root };

    pub fn key(&'p self, key: &'p str) -> At<'p> {
        At { parent: Some(self), step: Step::Key(key) }
    }

    pub fn index(&'p self, index: usize) -> At<'p> {
        At { parent: Some(self), step: Step::Index(index) }
    }

    /// The path as `a.b[3]`; a key that is not `[A-Za-z0-9_-]+` is quoted (`a."x.y"`); the
    /// root alone is empty.
    pub fn write_into<W: fmt::Write + ?Sized>(&self, out: &mut W) -> fmt::Result {
        // Include the first refused step in an error. Standalone paths can be
        // longer than a cursor path, so explicitly mark an omitted prefix.
        let mut steps = [Step::Root; MAX_DEPTH + 1];
        let mut at = self;
        for slot in &mut steps {
            let Some(parent) = at.parent else { break };
            *slot = at.step;
            at = parent;
        }
        let mut before = at.parent.is_some();
        if before {
            out.write_str("…")?;
        }
        for step in steps.iter().rev() {
            before = write_step(out, *step, before)?;
        }
        Ok(())
    }

    pub(crate) fn render_in<A: Allocator>(&self, alloc: A) -> String<A> {
        let mut out = String::new_in(alloc);
        if self.write_into(&mut out).is_err() {
            out.truncate(0);
            out.push_str("<could not format path>");
        }
        out
    }
}

/// One step of a path written as [`At::write_into`] writes it, after `before` (whether a step
/// was written already); says whether anything is written now. A walk that keeps its own
/// stack (a [`Walk`](crate::Walk), a writer's table stack) and no chain of `At`s writes its
/// path step by step with this.
pub fn write_step<W: fmt::Write + ?Sized>(out: &mut W, step: Step<'_>, before: bool) -> Result<bool, fmt::Error> {
    match step {
        Step::Root => Ok(before),
        Step::Key(key) => {
            if before {
                out.write_char('.')?;
            }
            let bare = !key.is_empty() && key.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-');
            match bare {
                true => out.write_str(key)?,
                false => write!(out, "{key:?}")?,
            }
            Ok(true)
        }
        Step::Index(index) => {
            write!(out, "[{index}]")?;
            Ok(true)
        }
    }
}

/// Why a value does not fit.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Shape {
    /// The value is a `found` where a `expected` was wanted.
    Expected { expected: Kind, found: Kind },
    /// A field that must be there is not; the path ends in its name.
    Missing,
    /// `count` keys of the map at the path that its reader did not take; the error's `note`
    /// names each (with the closest known name when one is near) and the known ones.
    UnknownFields { count: usize },
    /// Text naming no variant; the error's `note` names it, the closest variant when one is
    /// near, and the known ones.
    UnknownVariant,
    /// An integer outside the type's range (`300` for a `u8`), or a float an integer type
    /// cannot hold; `ty` is the type's name.
    OutOfRange { ty: &'static str },
    /// An index past a list of `len`.
    NoIndex { len: usize },
    /// Text (or bytes) of the right kind that does not read as `ty` (`"1.x.3"` for a version);
    /// the error's `note` says why, in the type's own words.
    Invalid { ty: &'static str },
}

/// A value that does not fit: the path to it, why, and for an unknown name the names (empty
/// otherwise).
pub struct ShapeError<A: Allocator> {
    pub path: String<A>,
    pub shape: Shape,
    /// For [`Shape::UnknownFields`] and [`Shape::UnknownVariant`]: what follows the path, as
    /// `unknown field "colour" (did you mean "color"?); known: "color", "size"`.
    pub note: String<A>,
}

impl<A: Allocator> fmt::Display for ShapeError<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let path = match self.path.is_empty() {
            true => "the value",
            false => self.path.as_str(),
        };
        match self.shape {
            Shape::Expected { expected, found } => {
                write!(f, "{path}: expected {expected}, found {found}")
            }
            Shape::Missing if self.note.is_empty() => write!(f, "{path}: missing"),
            Shape::Missing => write!(f, "{path}: missing ({})", self.note.as_str()),
            Shape::UnknownFields { .. } | Shape::UnknownVariant => write!(f, "{path}: {}", self.note.as_str()),
            Shape::OutOfRange { ty } => write!(f, "{path}: out of range for {ty}"),
            Shape::NoIndex { len } => write!(f, "{path}: past the end of a list of {len}"),
            Shape::Invalid { ty } => write!(f, "{path}: not a {ty}: {}", self.note.as_str()),
        }
    }
}

impl<A: Allocator> fmt::Debug for ShapeError<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "ShapeError({self})")
    }
}

impl<A: Allocator> core::error::Error for ShapeError<A> {}

impl<A: Allocator> ShapeError<A> {
    pub(crate) fn with_missing_hint(mut self, map: &Map<A>, key: &str) -> Self {
        // A present field can fail the cursor depth check. Preserve that diagnostic.
        if self.shape == Shape::Missing {
            let near = map.iter().map(|(k, _)| k).find(|k| closest(k, core::iter::once(key)).is_some());
            if let Some(near) = near {
                if write!(self.note, "found unknown field {near:?}").is_err() {
                    self.note.truncate(0);
                    self.note.push_str("could not format unknown field");
                }
            }
        }
        self
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum FieldPolicy {
    ReaderChoice,
    RejectExtra,
}

/// Membership for decoding, with first-request order retained for diagnostics.
pub(crate) struct Asked<A: Allocator> {
    names: cap::Vec<&'static str>,
    index: BTreeSet<&'static str, A>,
}

impl<A: Allocator> Asked<A> {
    pub(crate) fn new(alloc: A) -> Self {
        Self { names: cap::Vec::new(), index: BTreeSet::new_in(alloc) }
    }

    pub(crate) fn ask(&mut self, key: &'static str) {
        if self.index.insert(key) {
            let storage = Erased::new(self.index.allocator());
            with alloc = storage.handle() {
                self.names.push(key);
            }
        }
    }

    pub(crate) fn contains(&self, key: &str) -> bool {
        self.index.contains(key)
    }
}

impl<A: Allocator> Drop for Asked<A> {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.names, cap::Vec::new()).drop_with_fn(self.index.allocator(), drop);
    }
}

/// A value, the path to it, and the allocator errors and read values are made in.
pub struct Cursor<'v, 'p, A: Allocator + Clone> {
    value: &'v Value<A>,
    at: At<'p>,
    alloc: A,
    policy: FieldPolicy,
    // Only cursors enforce a depth limit. Standalone paths can be arbitrarily deep.
    depth: u8,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Cursor<'static, 'static, blaze_own::Alloc<'static>>>() == 56);

impl<'v, 'p, A: Allocator + Clone> Cursor<'v, 'p, A> {
    /// The root of `value`.
    pub fn root(value: &'v Value<A>, alloc: A) -> Cursor<'v, 'static, A> {
        Cursor { value, at: At::ROOT, alloc, policy: FieldPolicy::ReaderChoice, depth: 0 }
    }

    fn child<'q>(&self, value: &'v Value<A>, at: At<'q>) -> Result<Cursor<'v, 'q, A>, ShapeError<A>> {
        let child = Cursor { value, at, alloc: self.alloc.clone(), policy: self.policy, depth: self.depth + 1 };
        if usize::from(child.depth) > MAX_DEPTH {
            return Err(child.invalid("value", &"cursor nesting exceeds 64 steps"));
        }
        Ok(child)
    }

    /// Require struct readers at this cursor and its descendants to reject extra
    /// fields, including readers using `fields_allowing_extra` or `fields_lossy`.
    /// Custom readers traversing raw maps still validate their own keys.
    pub fn strict(&self) -> Cursor<'v, 'p, A> {
        Cursor {
            value: self.value, at: self.at, alloc: self.alloc.clone(),
            policy: FieldPolicy::RejectExtra, depth: self.depth,
        }
    }

    pub(crate) fn check_lossy_fields(&self, map: &'v Map<A>, asked: &Asked<A>) -> Result<(), ShapeError<A>> {
        if self.policy == FieldPolicy::RejectExtra {
            self.reject_extra(map, asked)?;
        }
        Ok(())
    }

    fn reject_extra(&self, map: &'v Map<A>, asked: &Asked<A>) -> Result<(), ShapeError<A>> {
        let storage = Erased::new(&self.alloc);
        with alloc = storage.handle() {
            let mut extra = cap::Vec::new();
            for (key, _) in map.iter() {
                if !asked.contains(key) {
                    extra.push(key);
                }
            }
            let result = if extra.is_empty() {
                Ok(())
            } else {
                let mut error = self.error(Shape::UnknownFields { count: extra.len() });
                note_unknown(&mut error.note, "field", extra.as_slice(), asked.names.iter().copied());
                Err(error)
            };
            extra.free();
            result
        }
    }

    pub fn value(&self) -> &'v Value<A> {
        self.value
    }

    pub fn at(&self) -> &At<'p> {
        &self.at
    }

    pub fn alloc(&self) -> &A {
        &self.alloc
    }

    /// An error about this value.
    pub fn error(&self, shape: Shape) -> ShapeError<A> {
        ShapeError { path: self.at.render_in(self.alloc.clone()), shape, note: String::new_in(self.alloc.clone()) }
    }

    /// An error saying this value does not read as `ty`, for `why` (a parser's own error).
    pub fn invalid(&self, ty: &'static str, why: &dyn fmt::Display) -> ShapeError<A> {
        let mut error = self.error(Shape::Invalid { ty });
        if fmt::write(&mut error.note, format_args!("{why}")).is_err() {
            // A caller-supplied Display can fail after writing only part of the reason.
            error.note.truncate(0);
            error.note.push_str("could not format error");
        }
        error
    }

    /// This map read as a struct, strictly: `read` takes each field from the [`Fields`], and
    /// then every key it did not take is refused, all named, with the path and the known names
    /// (`a.b: unknown field "colour" (did you mean "color"?); known: "color", "size"`). The
    /// check runs here, after `read`, so no reader can leave it out.
    pub fn fields<T, E: From<ShapeError<A>>>(
        &self,
        read: impl FnOnce(&Fields<'_, 'v, 'p, A>) -> Result<T, E>,
    ) -> Result<T, E> {
        let fields = Fields::new(self)?;
        let out = read(&fields)?;
        self.reject_extra(fields.map, &fields.asked.borrow())?;
        Ok(out)
    }

    /// [`fields`](Self::fields) with the strict check opted out of, visibly: the keys `read`
    /// did not take come back beside the value, in insertion order, for the caller to look at
    /// or name as discarded. Inside [`crate::decode_strict`] extra keys are always refused.
    pub fn fields_allowing_extra<T, E: From<ShapeError<A>>>(
        &self,
        read: impl FnOnce(&Fields<'_, 'v, 'p, A>) -> Result<T, E>,
    ) -> Result<(T, Extra<'v, A>), E> {
        let fields = Fields::new(self)?;
        let out = read(&fields)?;
        let asked = fields.asked.into_inner();
        let keys = match self.policy {
            FieldPolicy::RejectExtra => {
                self.reject_extra(fields.map, &asked)?;
                Vec::new_in(self.alloc.clone())
            }
            FieldPolicy::ReaderChoice => Vec::from_iter_in(
                fields.map.iter().filter_map(|(key, _)| (!asked.contains(key)).then_some(key)),
                self.alloc.clone(),
            ),
        };
        Ok((out, Extra { keys }))
    }

    /// This text as one of `known`, by its index; other text is refused naming it, the closest
    /// known name when one is near, and the known ones.
    pub fn one_of(&self, known: &[&str]) -> Result<usize, ShapeError<A>> {
        let text = self.text()?;
        if let Some(i) = known.iter().position(|k| *k == text) {
            return Ok(i);
        }
        let mut error = self.error(Shape::UnknownVariant);
        note_unknown(&mut error.note, "variant", &[text], known.iter().copied());
        Err(error)
    }

    /// A float, or an integer the float holds exactly: the one place an integer is read as a
    /// float, asked for by name (a `f64` field is strict).
    pub fn f64_or_int(&self) -> Result<f64, ShapeError<A>> {
        match self.value {
            Value::Float(f) => Ok(*f),
            Value::Int(n) => n.as_f64_exact().ok_or_else(|| self.error(Shape::OutOfRange { ty: "f64" })),
            Value::Null | Value::Bool(_) | Value::Text(_) | Value::Bytes(_) | Value::List(_) | Value::Map(_) => {
                Err(self.expected(Kind::Float))
            }
        }
    }

    /// An error that this value is no `expected`.
    pub fn expected(&self, expected: Kind) -> ShapeError<A> {
        self.error(Shape::Expected { expected, found: self.value.kind() })
    }

    /// This value read as a `T`.
    pub fn get<T: FromValue<A>>(&self) -> Result<T, ShapeError<A>> {
        T::from_value(self)
    }

    pub fn is_null(&self) -> bool {
        self.value.is_null()
    }

    pub fn bool(&self) -> Result<bool, ShapeError<A>> {
        self.value.as_bool().ok_or_else(|| self.expected(Kind::Bool))
    }

    pub fn text(&self) -> Result<&'v str, ShapeError<A>> {
        self.value.as_str().ok_or_else(|| self.expected(Kind::Text))
    }

    pub fn bytes(&self) -> Result<&'v [u8], ShapeError<A>> {
        self.value.as_bytes().ok_or_else(|| self.expected(Kind::Bytes))
    }

    pub fn list(&self) -> Result<&'v [Value<A>], ShapeError<A>> {
        self.value.as_list().ok_or_else(|| self.expected(Kind::List))
    }

    pub fn map(&self) -> Result<&'v Map<A>, ShapeError<A>> {
        self.value.as_map().ok_or_else(|| self.expected(Kind::Map))
    }

    /// The field `key` of this map, which must be there: a lookup in a map read as a
    /// dictionary. A struct is read with [`fields`](Self::fields), which refuses the keys it
    /// did not take.
    pub fn field<'q>(&'q self, key: &'q str) -> Result<Cursor<'v, 'q, A>, ShapeError<A>> {
        let map = self.map()?;
        let at = self.at.key(key);
        match map.get(key) {
            Some(value) => self.child(value, at),
            None => Err(self.child(self.value, at)?.error(Shape::Missing)),
        }
    }

    /// The field `key` of this map, if it is there.
    pub fn field_opt<'q>(&'q self, key: &'q str) -> Result<Option<Cursor<'v, 'q, A>>, ShapeError<A>> {
        let map = self.map()?;
        map.get(key).map(|value| self.child(value, self.at.key(key))).transpose()
    }

    /// The element `index` of this list.
    pub fn index<'q>(&'q self, index: usize) -> Result<Cursor<'v, 'q, A>, ShapeError<A>> {
        let list = self.list()?;
        match list.get(index) {
            Some(value) => self.child(value, self.at.index(index)),
            None => Err(self.error(Shape::NoIndex { len: list.len() })),
        }
    }

    /// Each element of this list, in order, given to `each` as a cursor.
    pub fn each<E: From<ShapeError<A>>>(
        &self,
        mut each: impl FnMut(Cursor<'v, '_, A>) -> Result<(), E>,
    ) -> Result<(), E> {
        let list = self.list()?;
        for (i, value) in list.iter().enumerate() {
            each(self.child(value, self.at.index(i))?)?;
        }
        Ok(())
    }

    /// Each entry of this map, in insertion order, given to `each` with its key.
    pub fn entries<E: From<ShapeError<A>>>(
        &self,
        mut each: impl FnMut(&'v str, Cursor<'v, '_, A>) -> Result<(), E>,
    ) -> Result<(), E> {
        let map = self.map()?;
        for (key, value) in map.iter() {
            each(key, self.child(value, self.at.key(key))?)?;
        }
        Ok(())
    }
}

/// The path and the value: `Cursor(a.b[3]: true)`.
impl<A: Allocator + Clone> fmt::Debug for Cursor<'_, '_, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("Cursor(")?;
        self.at.write_into(f)?;
        write!(f, ": {:?})", self.value)
    }
}

/// A map being read as a struct, inside [`Cursor::fields`]: each field is taken by name, and
/// what is not taken is refused when the read ends. The names are `'static`, as a struct's
/// field names are.
pub struct Fields<'c, 'v, 'p, A: Allocator + Clone> {
    cursor: &'c Cursor<'v, 'p, A>,
    map: &'v Map<A>,
    /// The names asked for, taken or not, in the order asked: the known names an error lists.
    asked: RefCell<Asked<A>>,
}

impl<'c, 'v, 'p, A: Allocator + Clone> Fields<'c, 'v, 'p, A> {
    fn new(cursor: &'c Cursor<'v, 'p, A>) -> Result<Fields<'c, 'v, 'p, A>, ShapeError<A>> {
        Ok(Fields { map: cursor.map()?, asked: RefCell::new(Asked::new(cursor.alloc.clone())), cursor })
    }

    fn ask(&self, key: &'static str) {
        self.asked.borrow_mut().ask(key);
    }

    /// The field `key`, which must be there; when it is not and a key near it is, the error
    /// says so (`a.color: missing (found unknown field "colour")`), since the unknown-field
    /// check that would name it comes only after the read.
    pub fn cursor(&self, key: &'static str) -> Result<Cursor<'v, '_, A>, ShapeError<A>> {
        self.ask(key);
        self.cursor.field(key).map_err(|error| error.with_missing_hint(self.map, key))
    }

    /// The field `key`, if it is there.
    pub fn cursor_opt(&self, key: &'static str) -> Result<Option<Cursor<'v, '_, A>>, ShapeError<A>> {
        self.ask(key);
        self.cursor.field_opt(key)
    }

    /// The field `key` read as a `T`; missing is an error naming its path.
    pub fn take<T: FromValue<A>>(&self, key: &'static str) -> Result<T, ShapeError<A>> {
        self.cursor(key)?.get()
    }

    /// The field `key` read as a `T`; `None` when it is missing or null.
    pub fn take_opt<T: FromValue<A>>(&self, key: &'static str) -> Result<Option<T>, ShapeError<A>> {
        match self.cursor_opt(key)? {
            Some(field) if !field.is_null() => field.get().map(Some),
            Some(_) | None => Ok(None),
        }
    }
}

/// The keys a struct's reader did not take, from [`Cursor::fields_allowing_extra`].
#[must_use = "the keys the reader did not take: look at them, or name them as discarded"]
pub struct Extra<'v, A: Allocator> {
    pub keys: Vec<&'v str, A>,
}

/// `unknown field "colour" (did you mean "color"?), "x"; known: "color", "size"` into `out`.
fn note_unknown<'k, A: Allocator>(
    out: &mut String<A>,
    what: &str,
    names: &[&str],
    known: impl Iterator<Item = &'k str> + Clone,
) {
    if write_unknown(out, what, names, known).is_err() {
        out.truncate(0);
        out.push_str("could not format unknown names");
    }
}

fn write_unknown<'k, A: Allocator>(
    out: &mut String<A>,
    what: &str,
    names: &[&str],
    known: impl Iterator<Item = &'k str> + Clone,
) -> fmt::Result {
    let plural = if names.len() == 1 { "" } else { "s" };
    write!(out, "unknown {what}{plural} ")?;
    for (i, name) in names.iter().enumerate() {
        if i > 0 {
            out.write_str(", ")?;
        }
        write!(out, "{name:?}")?;
        // Bound the product of unknown and known names spent on spelling hints.
        if let Some(near) = closest(name, known.clone().take(128)) {
            write!(out, " (did you mean {near:?}?)")?;
        }
    }
    out.write_str("; known: ")?;
    let mut any = false;
    for (i, name) in known.enumerate() {
        if i > 0 {
            out.write_str(", ")?;
        }
        write!(out, "{name:?}")?;
        any = true;
    }
    if !any {
        out.write_str("none")?;
    }
    Ok(())
}

/// The known name nearest `name` when it is near: at most two edits away, and fewer edits than
/// `name` has bytes; the first of the nearest on a tie.
pub(crate) fn closest<'k>(name: &str, known: impl Iterator<Item = &'k str>) -> Option<&'k str> {
    let mut best: Option<(usize, &'k str)> = None;
    for candidate in known {
        let Some(d) = distance(name.as_bytes(), candidate.as_bytes()) else { continue };
        if d <= 2 && d < name.len() && best.map_or(true, |(b, _)| d < b) {
            best = Some((d, candidate));
        }
    }
    best.map(|(_, candidate)| candidate)
}

/// The most bytes [`distance`] compares; a longer name gets no suggestion.
const MOST_NAME: usize = 64;

/// The edit distance (insertions, deletions, substitutions) between two names of at most
/// [`MOST_NAME`] bytes, in two rows on the stack.
fn distance(a: &[u8], b: &[u8]) -> Option<usize> {
    if a.len() > MOST_NAME || b.len() > MOST_NAME {
        return None;
    }
    let mut prev = [0usize; MOST_NAME + 1];
    let mut cur = [0usize; MOST_NAME + 1];
    for (j, slot) in prev.iter_mut().enumerate().take(b.len() + 1) {
        *slot = j;
    }
    for (i, &left) in a.iter().enumerate() {
        let (first, rest) = cur.split_first_mut()?;
        *first = i + 1;
        let mut prior = *first;
        for ((slot, &right), pair) in rest.iter_mut().zip(b).zip(prev.windows(2)) {
            let &[diagonal, above] = pair else { return None };
            let cost = usize::from(left != right);
            *slot = (above + 1).min(prior + 1).min(diagonal + cost);
            prior = *slot;
        }
        core::mem::swap(&mut prev, &mut cur);
    }
    prev.get(b.len()).copied()
}
