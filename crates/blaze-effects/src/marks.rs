//! What an item's `blaze::` effect attributes declare (effect-check.md, "Rows and marks"), read
//! one attribute at a time while its head is lowered, and the two bytes the head record keeps.
//!
//! - `#[blaze::expect(w, ..)]` is exact: [`Declared::Exact`] of the listed words
//!   (`expect()` is the empty row).
//! - `#[blaze::pure]`, `#[blaze::noalloc]`, `#[blaze::nopanic]` and `#[blaze::nonblocking]` are
//!   bounds, intersected: [`Declared::Bound`] ([`Declared::from_marks`]).
//! - Anything else of that shape is a [`MarkError`], kept on the head and refused by the check
//!   with the item's name: never read as "unmarked" (rule 3).
//!
//! The same reader serves a type parameter's `#[blaze::pure] F` / `#[blaze::expect(..)] F`
//! once the lowered form keeps a parameter's attributes (effect-check.md, "Not built").
#![blaze::sans_io]

use core::fmt;

use blaze_ty::effect_ty::EffectSet;

use crate::check::Declared;

/// An effect attribute the reader could not take.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum MarkError {
    /// `#[blaze::expect]` or `#[blaze::expect = ..]`: the row is a parenthesized list.
    ExpectNeedsList,
    /// A word in `expect(..)` that is none of `panic`, `alloc`, `block`, `diverge`, `state`,
    /// `suspend`, `device`, `convergent` (`pure` is a bound, not a word: write `#[blaze::pure]`).
    UnknownWord,
    /// A word listed twice in one `expect(..)`.
    RepeatedWord,
    /// Two `expect(..)` on one item.
    ExpectTwice,
    /// `#[blaze::pure(..)]` (or `noalloc`, `nopanic`, `nonblocking` with arguments or a value):
    /// a bound mark is a bare path.
    MarkWithArgs,
    /// `expect(..)` and a bound on one item: the exact row already says everything the bound
    /// does, or contradicts it.
    ExactWithBound,
    /// `#[blaze::expect(device, ..)]` also lists a host-only effect (`alloc`, `block`, `suspend`).
    DeviceHostEffect,
}

impl MarkError {
    const ALL: [MarkError; 7] = [
        MarkError::ExpectNeedsList,
        MarkError::UnknownWord,
        MarkError::RepeatedWord,
        MarkError::ExpectTwice,
        MarkError::MarkWithArgs,
        MarkError::ExactWithBound,
        MarkError::DeviceHostEffect,
    ];

    /// Its byte in the head record (`1..=7`).
    pub const fn code(self) -> u8 {
        match self {
            MarkError::ExpectNeedsList => 1,
            MarkError::UnknownWord => 2,
            MarkError::RepeatedWord => 3,
            MarkError::ExpectTwice => 4,
            MarkError::MarkWithArgs => 5,
            MarkError::ExactWithBound => 6,
            MarkError::DeviceHostEffect => 7,
        }
    }

    fn of_code(code: u8) -> Option<MarkError> {
        MarkError::ALL.iter().copied().find(|e| e.code() == code)
    }
}

impl fmt::Display for MarkError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            MarkError::ExpectNeedsList => "`#[blaze::expect]` takes a parenthesized list of effect words: `#[blaze::expect(alloc, panic)]`",
            MarkError::UnknownWord => "`#[blaze::expect(..)]` names a word that is none of `panic`, `alloc`, `block`, `diverge`, `state`, `suspend`, `device`, `convergent`",
            MarkError::RepeatedWord => "`#[blaze::expect(..)]` lists one word twice",
            MarkError::ExpectTwice => "two `#[blaze::expect(..)]` on one item",
            MarkError::MarkWithArgs => "`#[blaze::pure]`, `noalloc`, `nopanic` and `nonblocking` take no arguments other than `(trusted = \"<reason>\")`",
            MarkError::ExactWithBound => "`#[blaze::expect(..)]` beside `pure`, `noalloc`, `nopanic` or `nonblocking`: the exact row says it all; keep one",
            MarkError::DeviceHostEffect => "`#[blaze::expect(device, ..)]` forbids host-only effects (`alloc`, `block`, `suspend`)",
        })
    }
}

/// What an item declares of its effects, as its head keeps it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ItemRow {
    /// No effect attribute: the check asks nothing of it.
    Unmarked,
    Declared(Declared),
    /// Bound mark(s) where a non-empty subset `trusted` of the forbidden words (`!bound`) carries
    /// `trusted = "<reason>"`: the item promises `bound` to callers, while `trusted` words are
    /// exempted from body checking (and masked from its settled summary).
    Trusted { bound: EffectSet, trusted: EffectSet },
    /// An attribute written wrong: the check refuses the item by name.
    Malformed(MarkError),
}

impl ItemRow {
    /// The head record's three bytes `[tag, row, trusted]`:
    /// - `tag == 0`: unmarked (`[0, 0, 0]`)
    /// - `tag == 1`: exact row (`[1, row.bits(), 0]`)
    /// - `tag == 2`: bound row (`[2, row.bits(), 0]`)
    /// - `tag == 3`: malformed (`[3, err.code(), 0]`)
    /// - `tag == 4`: trusted bound (`[4, bound.bits(), trusted.bits()]`)
    ///
    /// Three bytes avoid `u8` overflow across all 256 8-bit [`EffectSet`] patterns.
    pub const fn to_bytes(self) -> [u8; 3] {
        match self {
            ItemRow::Unmarked => [0, 0, 0],
            ItemRow::Declared(Declared::Exact(row)) => [1, row.bits(), 0],
            ItemRow::Declared(Declared::Bound(row)) => [2, row.bits(), 0],
            ItemRow::Malformed(e) => [3, e.code(), 0],
            ItemRow::Trusted { bound, trusted } => [4, bound.bits(), trusted.bits()],
        }
    }

    /// The inverse of [`ItemRow::to_bytes`]; `None` for three bytes it never writes.
    pub fn from_bytes(bytes: [u8; 3]) -> Option<ItemRow> {
        let [tag, row_bits, trusted_bits] = bytes;
        let row = || (EffectSet::from_bits(row_bits).bits() == row_bits).then_some(EffectSet::from_bits(row_bits));
        match tag {
            0 if row_bits == 0 && trusted_bits == 0 => Some(ItemRow::Unmarked),
            1 if trusted_bits == 0 => row().map(|r| ItemRow::Declared(Declared::Exact(r))),
            2 if trusted_bits == 0 => row().map(|r| ItemRow::Declared(Declared::Bound(r))),
            3 if trusted_bits == 0 => MarkError::of_code(row_bits).map(ItemRow::Malformed),
            4 => {
                let trusted = EffectSet::from_bits(trusted_bits);
                if trusted.bits() != trusted_bits || trusted.is_pure() {
                    return None;
                }
                let bound = row()?;
                if !bound.intersection(trusted).is_pure() {
                    return None;
                }
                Some(ItemRow::Trusted { bound, trusted })
            }
            _ => None,
        }
    }
}

/// How an attribute's arguments were written, as the lowered form tells it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Args<'t> {
    /// `#[blaze::x]`.
    None,
    /// `#[blaze::x(tokens)]`: the text inside and including the parentheses.
    Tokens(&'t str),
    /// `#[blaze::x = ..]` or another form.
    Other,
}

/// The effect attributes of one item, read in written order.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct MarksReader {
    pure: bool,
    noalloc: bool,
    nopanic: bool,
    nonblocking: bool,
    trusted: EffectSet,
    exact: Option<EffectSet>,
    error: Option<MarkError>,
}

impl Default for MarksReader {
    fn default() -> Self {
        MarksReader::new()
    }
}

impl MarksReader {
    pub const fn new() -> MarksReader {
        MarksReader {
            pure: false,
            noalloc: false,
            nopanic: false,
            nonblocking: false,
            trusted: EffectSet::PURE,
            exact: None,
            error: None,
        }
    }

    /// Reads one attribute whose path is `path` as written (`blaze::pure`, spaces around `::`
    /// allowed). Whether it was an effect mark (a path that is not one is left to its own
    /// reader, and changes nothing here).
    pub fn read(&mut self, path: &str, args: Args<'_>) -> bool {
        let Some(name) = blaze_name(path) else { return false };
        let (flag, forbids) = match name {
            "pure" => (&mut self.pure, EffectSet::HOST_ALL.difference(EffectSet::PURE_BOUND)),
            "noalloc" => (&mut self.noalloc, EffectSet::ALLOC),
            "nopanic" => (&mut self.nopanic, EffectSet::PANIC),
            "nonblocking" => (&mut self.nonblocking, EffectSet::BLOCK),
            "expect" => {
                let row = match args {
                    Args::Tokens(text) => expect_list(text),
                    Args::None | Args::Other => Err(MarkError::ExpectNeedsList),
                };
                match (row, self.exact) {
                    (Err(e), _) => self.fail(e),
                    (Ok(_), Some(_)) => self.fail(MarkError::ExpectTwice),
                    (Ok(r), None) => self.exact = Some(r),
                }
                return true;
            }
            _ => return false,
        };
        // A bound mark written twice is the same bound: intersection is idempotent.
        *flag = true;
        match args {
            Args::None => {}
            Args::Tokens(text) if is_trusted_arg(text) => {
                self.trusted = self.trusted.union(forbids);
            }
            Args::Tokens(_) | Args::Other => self.fail(MarkError::MarkWithArgs),
        }
        true
    }

    fn fail(&mut self, e: MarkError) {
        // The first error is the one named.
        self.error.get_or_insert(e);
    }

    /// What the attributes read declare.
    pub fn finish(self) -> ItemRow {
        if let Some(e) = self.error {
            return ItemRow::Malformed(e);
        }
        let bound = Declared::from_marks(self.pure, self.noalloc, self.nopanic, self.nonblocking);
        match (self.exact, bound) {
            (Some(_), Some(_)) => ItemRow::Malformed(MarkError::ExactWithBound),
            (Some(row), None) => ItemRow::Declared(Declared::Exact(row)),
            (None, Some(Declared::Bound(b))) if !self.trusted.is_pure() => {
                ItemRow::Trusted { bound: b, trusted: self.trusted }
            }
            (None, Some(b)) => ItemRow::Declared(b),
            (None, None) => ItemRow::Unmarked,
        }
    }
}

/// Checks whether a parenthesized token list has the exact form `(trusted = "<non-empty reason>")`
/// (with optional whitespace and optional trailing comma).
fn is_trusted_arg(text: &str) -> bool {
    let Some(inner) = text.trim().strip_prefix('(').and_then(|s| s.strip_suffix(')')) else {
        return false;
    };
    let inner = inner.trim();
    let inner = inner.strip_suffix(',').map_or(inner, str::trim);
    let Some((key, val)) = inner.split_once('=') else {
        return false;
    };
    key.trim() == "trusted" && is_nonempty_quoted_str(val.trim())
}

/// Whether `s` is a single well-formed double-quoted string literal with at least one
/// non-whitespace character (matching `front2/fn_attrs.rs`).
fn is_nonempty_quoted_str(s: &str) -> bool {
    let bytes = s.as_bytes();
    if bytes.len() < 2 || bytes[0] != b'"' {
        return false;
    }
    let mut i = 1usize;
    let mut has_non_ws = false;
    while i < bytes.len() {
        match bytes[i] {
            b'\\' => {
                i += 1;
                if i >= bytes.len() {
                    return false;
                }
                has_non_ws = true;
                i += 1;
            }
            b'"' => return i + 1 == bytes.len() && has_non_ws,
            b => {
                if !b.is_ascii_whitespace() {
                    has_non_ws = true;
                }
                i += 1;
            }
        }
    }
    false
}

/// The segment after `blaze::` of an attribute path as written, `None` for any other path.
fn blaze_name(path: &str) -> Option<&str> {
    let (tool, rest) = path.split_once("::")?;
    (tool.trim() == "blaze").then(|| rest.trim())
}

/// `(w, w, ..)`, a trailing comma allowed, to its row.
fn expect_list(text: &str) -> Result<EffectSet, MarkError> {
    let inner = text.trim().strip_prefix('(').and_then(|s| s.strip_suffix(')')).ok_or(MarkError::ExpectNeedsList)?;
    let mut row = EffectSet::PURE;
    let mut words = inner.split(',').map(str::trim).peekable();
    while let Some(word) = words.next() {
        if word.is_empty() {
            // `expect()` and one trailing comma; an empty word between two commas is not a word.
            if words.peek().is_none() {
                break;
            }
            return Err(MarkError::UnknownWord);
        }
        let one = EffectSet::from_word(word).ok_or(MarkError::UnknownWord)?;
        if row.contains(one) {
            return Err(MarkError::RepeatedWord);
        }
        row = row.union(one);
    }
    if !row.device_violations().is_pure() {
        return Err(MarkError::DeviceHostEffect);
    }
    Ok(row)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn row_of(attrs: &[(&str, Args<'_>)]) -> ItemRow {
        let mut r = MarksReader::new();
        for &(path, args) in attrs {
            r.read(path, args);
        }
        r.finish()
    }

    /// Each form to its row; each row survives the head record's two bytes. Flipped by
    /// `Declared::from_marks`'s `PURE_BOUND` start (the `pure` row) and by `expect_list`'s
    /// `union` (the exact row).
    #[test]
    fn each_form_reads_to_its_row_and_round_trips() {
        let pure = row_of(&[("blaze::pure", Args::None)]);
        assert_eq!(pure, ItemRow::Declared(Declared::Bound(EffectSet::PURE_BOUND)));
        let exact = row_of(&[("blaze :: expect", Args::Tokens("(alloc, panic,)"))]);
        assert_eq!(exact, ItemRow::Declared(Declared::Exact(EffectSet::ALLOC.union(EffectSet::PANIC))));
        let empty = row_of(&[("blaze::expect", Args::Tokens("()"))]);
        assert_eq!(empty, ItemRow::Declared(Declared::Exact(EffectSet::PURE)));
        // Bounds intersect: `pure` and `noalloc` leave `panic, diverge`.
        let both = row_of(&[("blaze::pure", Args::None), ("blaze::noalloc", Args::None)]);
        assert_eq!(both, ItemRow::Declared(Declared::Bound(EffectSet::PANIC.union(EffectSet::DIVERGE))));
        // Another tool's or a plain attribute is not read.
        assert_eq!(row_of(&[("inline", Args::None), ("clippy::pure", Args::None)]), ItemRow::Unmarked);
        for row in [ItemRow::Unmarked, pure, exact, empty, both, ItemRow::Malformed(MarkError::ExactWithBound)] {
            assert_eq!(ItemRow::from_bytes(row.to_bytes()), Some(row));
        }
        // Bytes no row writes are refused, never read as unmarked.
        assert_eq!(ItemRow::from_bytes([0, 1, 0]), None);
        assert_eq!(ItemRow::from_bytes([0, 0, 1]), None);
        assert_eq!(ItemRow::from_bytes([1, 0, 1]), None);
        assert_eq!(ItemRow::from_bytes([2, 0, 1]), None);
        assert_eq!(ItemRow::from_bytes([3, 0, 0]), None);
        assert_eq!(ItemRow::from_bytes([3, 1, 1]), None);
        assert_eq!(ItemRow::from_bytes([4, 0, 0]), None);
        assert_eq!(ItemRow::from_bytes([5, 0, 0]), None);
    }

    /// Exhaustive 256-bitpattern round-trip across every `[u8; 3]` `ItemRow` form: `Exact`,
    /// `Bound`, `Malformed`, and disjoint `Trusted` pairs (including `trusted.bits() >= 252`
    /// where the old `[u8; 2]` encoding overflowed `u8`).
    #[test]
    fn exhaustive_256_bitpattern_item_row_round_trip() {
        assert_eq!(ItemRow::from_bytes(ItemRow::Unmarked.to_bytes()), Some(ItemRow::Unmarked));
        for bits in 0u8..=255 {
            let set = EffectSet::from_bits(bits);
            let exact = ItemRow::Declared(Declared::Exact(set));
            assert_eq!(ItemRow::from_bytes(exact.to_bytes()), Some(exact), "exact {bits:#010b}");
            let bound = ItemRow::Declared(Declared::Bound(set));
            assert_eq!(ItemRow::from_bytes(bound.to_bytes()), Some(bound), "bound {bits:#010b}");
            if bits != 0 {
                // Disjoint complement: bound = !bits, trusted = bits.
                let comp = EffectSet::from_bits(!bits);
                let trusted = ItemRow::Trusted { bound: comp, trusted: set };
                assert_eq!(ItemRow::from_bytes(trusted.to_bytes()), Some(trusted), "trusted {bits:#010b}");
                // Overlapping bound & trusted must be rejected.
                assert_eq!(ItemRow::from_bytes([4, bits, bits]), None, "overlap {bits:#010b}");
            }
        }
        for err in MarkError::ALL {
            let m = ItemRow::Malformed(err);
            assert_eq!(ItemRow::from_bytes(m.to_bytes()), Some(m));
        }
    }

    /// `device` and `convergent` parse in `#[blaze::expect(..)]`; combining `device` with host
    /// `alloc`, `block`, or `suspend` is refused as `MarkError::DeviceHostEffect`.
    #[test]
    fn device_and_convergent_marks_parse_and_forbid_host_effects() {
        assert_eq!(
            row_of(&[("blaze::expect", Args::Tokens("(device)"))]),
            ItemRow::Declared(Declared::Exact(EffectSet::DEVICE))
        );
        assert_eq!(
            row_of(&[("blaze::expect", Args::Tokens("(device, convergent, state)"))]),
            ItemRow::Declared(Declared::Exact(EffectSet::DEVICE.union(EffectSet::CONVERGENT).union(EffectSet::STATE)))
        );
        assert_eq!(
            row_of(&[("blaze::expect", Args::Tokens("(convergent)"))]),
            ItemRow::Declared(Declared::Exact(EffectSet::CONVERGENT))
        );
        for bad in ["(device, alloc)", "(device, block)", "(device, suspend)", "(device, panic, alloc)"] {
            assert_eq!(
                row_of(&[("blaze::expect", Args::Tokens(bad))]),
                ItemRow::Malformed(MarkError::DeviceHostEffect),
                "bad device expect: {bad}"
            );
        }
    }

    /// Each wrong form is its own error, the first one named.
    #[test]
    fn wrong_forms_are_errors_not_unmarked() {
        let cases: [(&[(&str, Args<'_>)], MarkError); 7] = [
            (&[("blaze::expect", Args::None)], MarkError::ExpectNeedsList),
            (&[("blaze::expect", Args::Other)], MarkError::ExpectNeedsList),
            (&[("blaze::expect", Args::Tokens("(mutate)"))], MarkError::UnknownWord),
            (&[("blaze::expect", Args::Tokens("(pure)"))], MarkError::UnknownWord),
            (&[("blaze::expect", Args::Tokens("(alloc, alloc)"))], MarkError::RepeatedWord),
            (&[("blaze::pure", Args::Tokens("(x)"))], MarkError::MarkWithArgs),
            (&[("blaze::expect", Args::Tokens("(alloc)")), ("blaze::pure", Args::None)], MarkError::ExactWithBound),
        ];
        for (attrs, want) in cases {
            assert_eq!(row_of(attrs), ItemRow::Malformed(want), "{attrs:?}");
        }
        let twice = row_of(&[("blaze::expect", Args::Tokens("()")), ("blaze::expect", Args::Tokens("(panic)"))]);
        assert_eq!(twice, ItemRow::Malformed(MarkError::ExpectTwice));
    }

    /// `(trusted = "<non-empty reason>")` on bound marks round-trips through two bytes; empty or
    /// malformed arguments are still refused.
    #[test]
    fn trusted_bound_marks_parse_and_round_trip() {
        let trusted_pure = row_of(&[("blaze::pure", Args::Tokens("(\n    trusted = \"memoized SIMD dispatch\"\n)"))]);
        assert_eq!(
            trusted_pure,
            ItemRow::Trusted {
                bound: EffectSet::PURE_BOUND,
                trusted: EffectSet::HOST_ALL.difference(EffectSet::PURE_BOUND),
            }
        );
        assert_eq!(ItemRow::from_bytes(trusted_pure.to_bytes()), Some(trusted_pure));

        let mixed = row_of(&[
            ("blaze::noalloc", Args::None),
            ("blaze::nopanic", Args::Tokens("(trusted = \"prechecked non-null\")")),
        ]);
        assert_eq!(
            mixed,
            ItemRow::Trusted {
                bound: EffectSet::HOST_ALL.difference(EffectSet::ALLOC).difference(EffectSet::PANIC),
                trusted: EffectSet::PANIC,
            }
        );
        assert_eq!(ItemRow::from_bytes(mixed.to_bytes()), Some(mixed));

        for bad in ["()", "(trusted = \"\")", "(trusted = \"   \")", "(trusted = 1)", "(trusted = \"ok\", extra = \"no\")"] {
            assert_eq!(
                row_of(&[("blaze::pure", Args::Tokens(bad))]),
                ItemRow::Malformed(MarkError::MarkWithArgs),
                "bad trusted arg: {bad}"
            );
        }
        // Invalid trusted encodings (trusted bit overlaps allowed bound, or unknown tag) are refused.
        assert_eq!(ItemRow::from_bytes([4, EffectSet::HOST_ALL.bits(), EffectSet::PANIC.bits()]), None);
        assert_eq!(ItemRow::from_bytes([5, 0, 0]), None);
    }
}
