//! [`Writes`]: the chainable writers, on every [`Put`].

use crate::debug::{DebugList, DebugMap, DebugStruct, DebugTuple, column_padding};
use crate::float::Float;
use crate::int::{Digits, Integer, decimal, nibbles, radix_pow2_into, table};
use crate::put::{Count, Put};
use crate::show::Show;

/// The writers. Each appends to the sink and returns it, so a line reads left to right:
///
/// ```text
/// out.str("built ").int(n).str(" items in ").duration(ns).byte(b'\n');
/// ```
pub trait Writes: Put {
    /// `text` as it is.
    #[inline(always)]
    fn str(&mut self, text: &str) -> &mut Self {
        self.put_str(text);
        self
    }

    /// One ASCII byte (panics on a non-ASCII one: use [`Writes::char`]).
    #[inline(always)]
    fn byte(&mut self, byte: u8) -> &mut Self {
        self.put_byte(byte);
        self
    }

    #[inline]
    fn char(&mut self, c: char) -> &mut Self {
        let mut bytes = [0u8; 4];
        self.put_str(c.encode_utf8(&mut bytes));
        self
    }

    /// `true` or `false`.
    #[inline]
    fn bool(&mut self, b: bool) -> &mut Self {
        self.put_str(if b { "true" } else { "false" });
        self
    }

    /// Decimal, as `{}`.
    #[inline]
    fn int<I: Integer>(&mut self, x: I) -> &mut Self {
        self.put_str(decimal(x).as_str());
        self
    }

    /// Decimal right-aligned in `width` characters, `fill` before it, as `{:>width}` with a
    /// fill (`int_padded(n, 6, ' ')`).
    #[inline]
    fn int_padded<I: Integer>(&mut self, x: I, width: usize, fill: char) -> &mut Self {
        let digits = decimal(x);
        self.repeat(fill, width.saturating_sub(digits.len()));
        self.put_str(digits.as_str());
        self
    }

    /// Decimal zero-padded to `width` characters after the sign, as `{:0width}` (`-0042`).
    #[inline]
    fn int_zeros<I: Integer>(&mut self, x: I, width: usize) -> &mut Self {
        let mut digits = crate::int::Decimal::at_end();
        x.decimal_into(&mut digits);
        let sign = usize::from(x.negative());
        if x.negative() {
            self.put_byte(b'-');
        }
        self.repeat('0', width.saturating_sub(digits.len() + sign));
        self.put_str(digits.as_str());
        self
    }

    /// Lowercase hex with no prefix, as `{:x}` (two's complement for a negative value).
    #[inline]
    fn hex<I: Integer>(&mut self, x: I) -> &mut Self {
        self.radix(x, 4, false, 1)
    }

    /// Uppercase hex, as `{:X}`.
    #[inline]
    fn hex_upper<I: Integer>(&mut self, x: I) -> &mut Self {
        self.radix(x, 4, true, 1)
    }

    /// Lowercase hex, zero-padded to `width` digits, as `{:0width$x}` (`hex_fixed(b, 2)`).
    #[inline]
    fn hex_fixed<I: Integer>(&mut self, x: I, width: usize) -> &mut Self {
        self.radix(x, 4, false, width)
    }

    /// Uppercase hex, zero-padded to `width` digits, as `{:0width$X}` (`U+` and
    /// `hex_upper_fixed(c, 4)`).
    #[inline]
    fn hex_upper_fixed<I: Integer>(&mut self, x: I, width: usize) -> &mut Self {
        self.radix(x, 4, true, width)
    }

    /// Every hex digit of the type's width: `hex_full(7u32)` is `00000007`.
    #[inline]
    fn hex_full<I: Integer>(&mut self, x: I) -> &mut Self {
        self.radix(x, 4, false, nibbles::<I>())
    }

    /// Binary, as `{:b}`.
    #[inline]
    fn bin<I: Integer>(&mut self, x: I) -> &mut Self {
        self.radix(x, 1, false, 1)
    }

    /// Binary zero-padded to `width` digits.
    #[inline]
    fn bin_fixed<I: Integer>(&mut self, x: I, width: usize) -> &mut Self {
        self.radix(x, 1, false, width)
    }

    /// Octal, as `{:o}` (two's complement for a negative value). `{:#o}` is
    /// `.str("0o").oct(x)`, as `{:#x}` is `.str("0x").hex(x)`.
    #[inline]
    fn oct<I: Integer>(&mut self, x: I) -> &mut Self {
        self.radix(x, 3, false, 1)
    }

    /// Octal zero-padded to `width` digits, as `{:0width$o}`.
    #[inline]
    fn oct_fixed<I: Integer>(&mut self, x: I, width: usize) -> &mut Self {
        self.radix(x, 3, false, width)
    }

    /// Decimal with its sign always, as `{:+}`: `+0`, `+7`, `-7`.
    #[inline]
    fn int_signed<I: Integer>(&mut self, x: I) -> &mut Self {
        if !x.negative() {
            self.put_byte(b'+');
        }
        self.int(x)
    }

    /// [`Writes::float`] with its sign always, as `{:+}`: `+1.5`, `+0`, `-0`, `+inf`; `NaN`
    /// takes no sign, as in `core`.
    #[inline]
    fn float_signed<F: Float>(&mut self, x: F) -> &mut Self {
        if crate::float::plus_sign(x) {
            self.put_byte(b'+');
        }
        self.float(x)
    }

    /// The shortest round-trip digits with an exponent always, as `{:e}` (`upper`: `{:E}`):
    /// `1e0`, `1.5e-7`, `1.2345E3`, `0e0`, `-0e0`, `NaN`, `inf`.
    #[inline]
    fn exp<F: Float>(&mut self, x: F, upper: bool) -> &mut Self {
        crate::float::exp(x, upper, self);
        self
    }

    /// A thin pointer's address, as `{:p}`: `0x` and lowercase hex (`0x0` for null). A
    /// reference coerces (`.pointer(&x)`). A wide pointer (`*const [T]`, `*const dyn T`), which
    /// `{:p}` writes as `Pointer { addr: .., metadata: .. }`, has no writer: it does not build.
    #[inline]
    fn pointer<T: ?Sized + core::ptr::Pointee<Metadata = ()>>(&mut self, p: *const T) -> &mut Self {
        crate::adapt::put_debug(self, &p.cast::<()>(), false);
        self
    }

    #[doc(hidden)]
    #[inline]
    fn radix<I: Integer>(&mut self, x: I, shift: u32, upper: bool, width: usize) -> &mut Self {
        assert!((1..=4).contains(&shift), "radix shift must address the 16-digit table");
        let mut digits = Digits::at_end();
        radix_pow2_into(x.bits(), shift, table(upper), width, &mut digits);
        if width > digits.len() {
            self.repeat('0', width - digits.len());
        }
        self.put_str(digits.as_str());
        self
    }

    /// The shortest form that reads back as the same float, laid out as `{}`: plain decimal,
    /// no exponent, no forced point: `0.1`, `1`, `-0`, `10000000000000000`, `NaN`, `inf`.
    #[inline]
    fn float<F: Float>(&mut self, x: F) -> &mut Self {
        crate::float::display(x, self);
        self
    }

    /// The same digits laid out as `{:?}`: a point always (`1.0`), an exponent outside
    /// `1e-5..1e16` (`1e16`, `1.5e-7`).
    #[inline]
    fn float_debug<F: Float>(&mut self, x: F) -> &mut Self {
        crate::float::debug(x, self);
        self
    }

    /// `x` in `{:?}`'s layout, read from its type by reflection: `Point { x: 1, y: 2 }`,
    /// `Some("a\n")`, `[1, 2]`, `(1,)`; a type's own [`crate::DebugForm`] where it has one. No
    /// derive and no bound; what reflection cannot read stops the build naming the type.
    #[inline]
    fn debug<T: ?Sized>(&mut self, x: &T) -> &mut Self {
        let mut sink: &mut Self = self;
        crate::debug::debug(x, &mut sink);
        self
    }

    /// `x` in `{:#?}`'s layout: [`Writes::debug`]'s form with each field, entry and element
    /// on its own line, indented four spaces a level and ended by `,`, and an address with
    /// every hex digit; byte for byte `core`'s pretty form (the shapes are listed in the crate's
    /// tests, each against `format!("{:#?}")`).
    #[inline]
    fn debug_pretty<T: ?Sized>(&mut self, x: &T) -> &mut Self {
        let mut sink: &mut Self = self;
        crate::debug::debug(x, &mut crate::debug::Pretty { inner: &mut sink });
        self
    }

    /// `Name { a: 1, b: 2 }` (pretty in a pretty sink), the fields from `build`:
    /// `out.debug_struct("Pair", |s| s.field("a", &self.a).field("b", &self.b))`, in place of
    /// `f.debug_struct(..)..finish()`; `.non_exhaustive()` for `finish_non_exhaustive`.
    #[inline]
    fn debug_struct(
        &mut self,
        name: &str,
        build: impl for<'b, 'o> FnOnce(&'b mut DebugStruct<'o>) -> &'b mut DebugStruct<'o>,
    ) -> &mut Self {
        let mut sink: &mut Self = self;
        build(&mut DebugStruct::new(&mut sink, name)).finish();
        self
    }

    /// `Name(1, 2)`, the fields from `build`: `out.debug_tuple("Id", |t| t.field(&self.0))`.
    #[inline]
    fn debug_tuple(
        &mut self,
        name: &str,
        build: impl for<'b, 'o> FnOnce(&'b mut DebugTuple<'o>) -> &'b mut DebugTuple<'o>,
    ) -> &mut Self {
        let mut sink: &mut Self = self;
        build(&mut DebugTuple::new(&mut sink, name)).finish();
        self
    }

    /// `[a, b]`, the entries from `build`: `out.debug_list(|l| l.entries(self.iter()))`.
    #[inline]
    fn debug_list(&mut self, build: impl for<'b, 'o> FnOnce(&'b mut DebugList<'o>) -> &'b mut DebugList<'o>) -> &mut Self {
        let mut sink: &mut Self = self;
        build(&mut DebugList::new(&mut sink, b'[', b']')).finish();
        self
    }

    /// `{a, b}`, the entries from `build`: `out.debug_set(|s| s.entry(&a).entry(&b))`.
    #[inline]
    fn debug_set(&mut self, build: impl for<'b, 'o> FnOnce(&'b mut DebugList<'o>) -> &'b mut DebugList<'o>) -> &mut Self {
        let mut sink: &mut Self = self;
        build(&mut DebugList::new(&mut sink, b'{', b'}')).finish();
        self
    }

    /// `{k: v, k: v}`, the entries from `build`: `out.debug_map(|m| m.entries(self.iter()))`.
    #[inline]
    fn debug_map(&mut self, build: impl for<'b, 'o> FnOnce(&'b mut DebugMap<'o>) -> &'b mut DebugMap<'o>) -> &mut Self {
        let mut sink: &mut Self = self;
        build(&mut DebugMap::new(&mut sink)).finish();
        self
    }

    /// Exactly `places` places, rounded half to even from the exact value, as `{:.places}`.
    #[inline]
    fn float_fixed<F: Float>(&mut self, x: F, places: usize) -> &mut Self {
        crate::float::fixed::fixed(x, places, self);
        self
    }

    /// Each byte as two lowercase hex digits.
    #[inline]
    fn hex_bytes(&mut self, bytes: &[u8]) -> &mut Self {
        // blaze-hex's encode (sixteen bytes at a time by a vector table lookup), 32 bytes into a
        // 64-digit stack piece, each piece pushed as one `&str`.
        let mut piece = [0u8; 64];
        for chunk in bytes.chunks(32) {
            match blaze_hex::encode_into(chunk, &mut piece) {
                Ok(text) => self.put_str(text),
                Err(_) => unreachable!("64 digits hold 32 bytes"),
            }
        }
        self
    }

    /// Nanoseconds in human units: `850ns`, `1.25µs`, `12.5ms`, `1.50s`, `4m30s`, `2h05m`.
    #[inline]
    fn duration(&mut self, ns: u64) -> &mut Self {
        crate::human::duration(ns, self);
        self
    }

    /// Bytes in binary units: `512 B`, `1.50 KiB`, `12.3 MiB`.
    #[inline]
    fn byte_count(&mut self, bytes: u64) -> &mut Self {
        crate::human::byte_count(bytes, self);
        self
    }

    /// `text` as a quoted Rust string literal (`{:?}` of a `str`, ASCII controls alike).
    #[inline]
    fn escaped(&mut self, text: &str) -> &mut Self {
        self.put_byte(b'"');
        crate::escape::rust(text, self);
        self.put_byte(b'"');
        self
    }

    /// `text` as a quoted JSON string.
    #[inline]
    fn json_str(&mut self, text: &str) -> &mut Self {
        self.put_byte(b'"');
        crate::escape::json(text, self);
        self.put_byte(b'"');
        self
    }

    /// `fill` `n` times.
    #[inline]
    fn repeat(&mut self, fill: char, n: usize) -> &mut Self {
        // A counting sink can measure even a full-width run without replaying it.
        let count = Count { bytes: n.saturating_mul(fill.len_utf8()), chars: n };
        let newlines = if fill == '\n' { n } else { 0 };
        if n == 0 || self.put_count(count, newlines, newlines != 0) {
            return self;
        }
        let mut one = [0u8; 4];
        let one = fill.encode_utf8(&mut one);
        if one.len() == 1 && n > 1 {
            // Sixteen at a time.
            let mut block = crate::ascii::Ascii::<16>::at_start();
            for _ in 0..16 {
                block.back(one.as_bytes()[0]);
            }
            let mut left = n;
            while left >= 16 {
                self.put_str(block.as_str());
                left -= 16;
            }
            for _ in 0..left {
                self.put_str(one);
            }
            return self;
        }
        for _ in 0..n {
            self.put_str(one);
        }
        self
    }

    /// `value`'s [`Show`] form.
    #[inline]
    fn show<T: Show + ?Sized>(&mut self, value: &T) -> &mut Self {
        value.show(self);
        self
    }

    /// Each item's [`Show`] form, `sep` between them.
    #[inline]
    fn join<T: Show, I: IntoIterator<Item = T>>(&mut self, items: I, sep: &str) -> &mut Self {
        let mut first = true;
        for item in items {
            if !first {
                self.put_str(sep);
            }
            first = false;
            item.show(self);
        }
        self
    }

    /// `value` right-aligned in a column of `width` characters, as `{:>width}`.
    #[inline]
    fn right<T: Show + ?Sized>(&mut self, value: &T, width: usize) -> &mut Self {
        if let Some(pad) = column_padding(self, value, width, false) {
            self.repeat(' ', pad);
            value.show(self);
        }
        self
    }

    /// `value` centred in a column of `width` characters, as `{:^width}`: an odd space goes
    /// after it, as in `core`.
    #[inline]
    fn center<T: Show + ?Sized>(&mut self, value: &T, width: usize) -> &mut Self {
        if let Some(pad) = column_padding(self, value, width, true) {
            self.repeat(' ', pad / 2);
            value.show(self);
            self.repeat(' ', pad - pad / 2);
        }
        self
    }

    /// `value` left-aligned in a column of `width` characters, as `{:<width}`.
    #[inline]
    fn left<T: Show + ?Sized>(&mut self, value: &T, width: usize) -> &mut Self {
        if let Some(pad) = column_padding(self, value, width, true) {
            value.show(self);
            self.repeat(' ', pad);
        }
        self
    }
}

impl<P: Put + ?Sized> Writes for P {}

#[cfg(test)]
#[test]
fn repeated_fill_counts_bytes_and_scalars_independently() {
    let mut count = Count::new();
    count.repeat('🦀', usize::MAX / 4 + 1);
    assert_eq!(count.bytes, usize::MAX);
    assert_eq!(count.chars, usize::MAX / 4 + 1);
    count.repeat('\n', usize::MAX);
    assert_eq!(count.chars, usize::MAX);

    let mut width = Count::new();
    width.int_zeros(i128::MIN, usize::MAX);
    assert_eq!(width, Count { bytes: usize::MAX, chars: usize::MAX });
}
