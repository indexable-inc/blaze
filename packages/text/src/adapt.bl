//! The one module that names `core::fmt`, both ways across the border:
//!
//! - [`Shown`] makes any [`Show`] a `Display`, for code that still formats with `{}`.
//! - [`PutDisplay::put_display`] writes a foreign `Display` (one from outside blaze) into a
//!   [`Put`] through `fmt::Arguments`, named so its cost shows at the call.

use core::fmt;

use crate::debug::Pretty;
use crate::parse::ParseError;
use crate::put::{Count, Put};
use crate::show::Show;

/// A [`Show`] as a `Display`: `format!("{}", Shown(&x))`.
#[derive(Clone, Copy)]
pub struct Shown<T>(pub T);

/// A `fmt::Formatter` as a [`Put`], keeping the first error it gave.
struct ToFormatter<'f, 'g> {
    f: &'f mut fmt::Formatter<'g>,
    result: fmt::Result,
}

impl Put for ToFormatter<'_, '_> {
    #[inline]
    fn put_str(&mut self, text: &str) {
        if self.result.is_ok() {
            self.result = self.f.write_str(text);
        }
    }
}

/// The text as `Formatter::pad` writes a string: a precision cuts it to that many characters,
/// then a width pads it with the fill on the side the alignment names (left when none named;
/// centred, the odd fill goes after). So a converted type in `{:>8}` or `{:.3}` of code not
/// yet moved prints as a `pad`-ing `Display` did. The `0` and `+` flags do nothing here, as
/// they do nothing to `pad`.
impl<T: Show> fmt::Display for Shown<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        shown(&self.0, f, false)
    }
}

/// [`Shown`]'s text, and its debug forms pretty when `pretty` (`{:#?}` of a `Debug` bridge).
fn shown<T: Show + ?Sized>(value: &T, f: &mut fmt::Formatter<'_>, pretty: bool) -> fmt::Result {
    let (width, precision, fill, align) = (f.width(), f.precision(), f.fill(), f.align());
    let mut out = ToFormatter { f, result: Ok(()) };
    let Some(width) = width else {
        show_upto(value, &mut out, precision, pretty);
        return out.result;
    };
    // Measured in characters, as `pad` measures, in the same layout.
    let mut count = Count::new();
    show_upto(value, &mut count, precision, pretty);
    let pad = width.saturating_sub(count.chars);
    let (before, after) = match align {
        Some(fmt::Alignment::Right) => (pad, 0),
        Some(fmt::Alignment::Center) => (pad / 2, pad - pad / 2),
        Some(fmt::Alignment::Left) | None => (0, pad),
    };
    let mut one = [0u8; 4];
    let fill = fill.encode_utf8(&mut one);
    for _ in 0..before {
        out.put_str(fill);
    }
    show_upto(value, &mut out, precision, pretty);
    for _ in 0..after {
        out.put_str(fill);
    }
    out.result
}

/// `value`'s text into `out`, cut after `precision` characters when there is one, its debug
/// forms pretty when `pretty`.
fn show_upto<T: Show + ?Sized>(value: &T, out: &mut dyn Put, precision: Option<usize>, pretty: bool) {
    match (precision, pretty) {
        (None, false) => value.show(out),
        (None, true) => value.show(&mut Pretty { inner: out }),
        (Some(left), false) => value.show(&mut Upto { inner: out, left }),
        (Some(left), true) => value.show(&mut Upto { inner: &mut Pretty { inner: out }, left }),
    }
}

/// A sink passing on at most `left` more characters and dropping the rest: `pad`'s precision.
struct Upto<'p> {
    inner: &'p mut dyn Put,
    left: usize,
}

impl Put for Upto<'_> {
    fn put_str(&mut self, text: &str) {
        if self.left == 0 {
            return;
        }
        match text.char_indices().nth(self.left) {
            // More than `left` characters: the first `left` of them.
            Some((end, _)) => {
                self.inner.put_str(&text[..end]);
                self.left = 0;
            }
            None => {
                self.left -= text.chars().count();
                self.inner.put_str(text);
            }
        }
    }

    #[inline]
    fn pretty(&self) -> bool {
        self.inner.pretty()
    }
}

/// What it wraps, so a value handed out as `Shown` for `{}` users is still a [`Show`] to a
/// chain.
impl<T: Show> Show for Shown<T> {
    #[inline]
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        self.0.show(out);
    }
}

/// The same text; `{:#?}` makes the debug forms inside it pretty, so a `Debug` bridged
/// through `Shown` to builders ([`crate::Writes::debug_struct`]) gives `core`'s pretty form.
impl<T: Show> fmt::Debug for Shown<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let pretty = f.alternate();
        shown(&self.0, f, pretty)
    }
}

/// A [`Put`] as a `fmt::Write`.
struct FromFormat<'p, P: Put + ?Sized>(&'p mut P);

impl<P: Put + ?Sized> fmt::Write for FromFormat<'_, P> {
    #[inline]
    fn write_str(&mut self, text: &str) -> fmt::Result {
        self.0.put_str(text);
        Ok(())
    }
}

/// Share the core Debug bridge with pointer formatting, including alternate padding.
pub(crate) fn put_debug<P: Put + ?Sized>(out: &mut P, value: &dyn fmt::Debug, pretty: bool) {
    use core::fmt::Write as _;
    let mut sink = FromFormat(out);
    let result = if pretty { write!(sink, "{value:#?}") } else { write!(sink, "{value:?}") };
    if result.is_err() {
        out.put_str("<Debug returned fmt::Error>");
    }
}

/// Writing a foreign `Display` through `core::fmt`.
pub trait PutDisplay: Put {
    /// `value`'s `Display` form, through `fmt::Arguments` (the slow path this crate exists to
    /// avoid: for values whose only text is a `Display`, such as another crate's error).
    ///
    /// # Panics
    ///
    /// When `value`'s `Display` returns an error while the sink did not: a `Display` impl
    /// that fails on its own is a bug in it.
    fn put_display(&mut self, value: &dyn fmt::Display) -> &mut Self {
        let mut out = FromFormat(self);
        if fmt::write(&mut out, format_args!("{value}")).is_err() {
            panic!("blaze_text::put_display: a `Display` impl returned an error on its own");
        }
        out.0
    }
}

impl<P: Put + ?Sized> PutDisplay for P {}

/// `format_args!(..)` as a [`Show`]: what keeps a `format_args!` caller of a writer that takes
/// a `Show` (bstd's `Out::line`) compiling until it is a chain. Through `core::fmt`, so it
/// costs what `{}` costs; text with no arguments goes straight to the sink.
///
/// # Panics
///
/// When a `Display` inside returns an error on its own (the sink here cannot fail): the
/// contract `alloc::string::ToString` also holds a `Display` to.
impl Show for fmt::Arguments<'_> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        if let Some(text) = self.as_str() {
            out.put_str(text);
            return;
        }
        if fmt::write(&mut FromFormat(out), *self).is_err() {
            panic!("blaze_text: a `Display` inside `format_args!` returned an error on its own");
        }
    }
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&Shown(self), f)
    }
}

impl core::error::Error for ParseError {}
