//! One static's data record, a DATUM (docs/plan/design/run.md, "Statics in the run"): the
//! value blaze-export's `Data` takes and the run's child places before any code names it.
//!
//! - `place`: where it lives once the program runs ([`Place`]): read-only (an immutable static
//!   with no interior mutability), writable (`static mut`, a type with `UnsafeCell`), or
//!   writable and all zero with no bytes kept.
//! - `align`: log2 of its alignment, at most [`MOST_ALIGN`] (a 4 KiB page).
//! - `bytes`: its first bytes; the value's other allocations (a slice or string literal it
//!   points at) are laid out after them by the maker, each a [`OWN_DATUM`] word away.
//! - `targets`: what its words name, by (space, symbol) as a code record's do: a function
//!   ([`Space::Func`]: its entry thunk), a static ([`Space::Static`]: its first byte), a
//!   vtable ([`Space::Vtable`]: its first word) or a C name ([`Space::Outside`]: the address
//!   the run binds the name to, a C table of function pointers in C code's data). A
//!   thread-local is refused by name ([`DatumError::Space`]) until it is built.
//! - `words`: 8-byte words of the bytes the placement fills: the address of `target` plus
//!   `addend`, or of the datum's own byte `addend` ([`OWN_DATUM`]).
//! - `names`: each C name target's name, in target order ([`Datum::outside`] adds one): the
//!   run binds a C name by its text, and a datum is read without the code record that made
//!   it, so the datum keeps the text itself, checked once on read to hash to its symbol
//!   ([`Symbol::of_name`]). A datum naming no C name has no names section: its bytes are those
//!   of the form before C names (`bzdata01`, the fourth count 0).
//!
//! [`Datum`] is the builder; [`Datum::seal`] checks it and puts it in its one canonical form
//! ([`SealedDatum`]), which alone encodes, so two builders write equal bytes (rule 25).
//! [`DatumView`] reads an encoded datum in place, checking the same rules once on bytes from a
//! store (rule 74). [`fill`] makes the placed bytes at an address against the run's words
//! ([`crate::place::Words`], the same seam a code record's placement asks).

use core::fmt;

use blaze_own::blaze_int::{Cast, idx as datum_index};
use blaze_own::cap::{BTreeMap, Vec};
use blaze_own::{Alloc, DropWith, LinearGuard, swap_linear};

use crate::ByteSink;
use crate::image::ImageError;
use crate::place::Words;
use crate::record::{Space, Symbol, Target, Word};

/// The first eight bytes of every encoded datum (`bzdata02` adds [`Space::WeakOutside`]).
pub const DATUM_MAGIC: [u8; 8] = *b"bzdata02";

/// A [`Word`]'s target meaning this datum's own byte `addend`.
pub const OWN_DATUM: u32 = u32::MAX;

/// Datums share the log2 alignment limit of code and relro parts.
pub const MOST_ALIGN: u8 = crate::record::MOST_PART_ALIGN;

/// The bytes before the sections: magic, place, align, six zero, length, four counts.
const HEAD: usize = 40;
const TARGET_ROW: usize = 40;
const WORD_ROW: usize = 16;
/// One C name's row in the names section: its text's start and length in the section's text.
const NAME_ROW: usize = 8;

/// Where a datum lives once the program runs (blaze-export input.rs `DataPlace`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Place {
    /// Never written by the program: an immutable static with no interior mutability.
    ReadOnly,
    /// Written by the program: `static mut`, a static whose type holds an `UnsafeCell`.
    Writable,
    /// Writable and every byte zero at start, `len` bytes: no bytes and no words kept.
    Zeroed { len: u64 },
}

impl Place {
    fn byte(self) -> u8 {
        match self {
            Place::ReadOnly => 0,
            Place::Writable => 1,
            Place::Zeroed { .. } => 2,
        }
    }
}

/// Why a datum was not sealed or does not read: the first broken rule, naming what it is about.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DatumError {
    /// The format signature is wrong or reserved framing bytes are nonzero.
    Magic,
    /// The head's counts need `need` bytes; there are `have`.
    Length { need: usize, have: usize },
    /// The place byte `byte` names no [`Place`].
    PlaceByte { byte: u8 },
    /// The alignment's log2 `align` is past [`MOST_ALIGN`].
    Align { align: u8 },
    /// A `Zeroed` datum keeps bytes or words, or another's length is not its bytes'.
    ZeroedHolds,
    /// A target of a space a datum does not name yet (a thread-local).
    Space { space: Space, symbol: Symbol },
    /// A C name target `symbol` with no name kept: a target added with [`Datum::target`]
    /// instead of [`Datum::outside`], or a names section with fewer rows than C name targets.
    NoName { symbol: Symbol },
    /// The C name's bytes are malformed at `cause.valid_up_to()` within the name.
    NameUtf8 { symbol: Symbol, cause: core::str::Utf8Error },
    /// The decoded C name does not hash to `symbol` ([`Symbol::of_name`]).
    NameWrong { symbol: Symbol },
    /// The names section is not its one form (`why`): rows not end to end, text past the rows,
    /// padding not zero, or a section where the datum names no C name.
    Names { why: &'static str },
    /// Target `row` has the space byte `byte`.
    SpaceByte { row: u32, byte: u8 },
    /// A word at `at` names a target index the datum does not list.
    NoSuchTarget { at: u32, target: u32 },
    /// A word at `at` is not 8-aligned, or the datum holding it is aligned below 8.
    WordMisaligned { at: u32 },
    /// A word at `at` is not inside the datum's `len` bytes.
    WordOutside { at: u32, len: u32 },
    /// Two words overlap at `at`.
    WordsOverlap { at: u32 },
    /// An own word at `at` addresses byte `addend`, past the datum's `len` bytes.
    OwnOutside { at: u32, addend: i64, len: u32 },
    /// Targets not sorted and unique on bytes from a store.
    TargetsOrder,
    /// A part (`what`) longer than a `u32` counts.
    TooLarge { what: &'static str },
}

impl fmt::Display for DatumError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let form = "a static's data record (blaze-code datum.rs; run.md, \"Statics in the run\")";
        match *self {
            DatumError::Magic => write!(f, "the bytes are not {form}: invalid `bzdata02` magic or reserved padding"),
            DatumError::Length { need, have } => write!(f, "{form}'s head counts {need} bytes; it has {have}"),
            DatumError::PlaceByte { byte } => write!(f, "{form} has the unknown place {byte}"),
            DatumError::Align { align } => write!(f, "{form} asks an alignment of 2^{align}, past a page (2^{MOST_ALIGN})"),
            DatumError::ZeroedHolds => write!(f, "{form}: a zeroed datum keeps no bytes or words, and another's length is its bytes'"),
            DatumError::Space { space, symbol } => write!(f, "{form} names {space:?} {symbol}: a static's value naming a thread-local is not placed yet"),
            DatumError::NoName { symbol } => write!(f, "{form} names C name {symbol} and keeps no name for it (a C name is added with `Datum::outside`)"),
            DatumError::NameUtf8 { symbol, cause } => write!(f, "{form} has invalid UTF-8 for C name {symbol}: {cause}"),
            DatumError::NameWrong { symbol } => write!(f, "{form} keeps a C name that does not hash to {symbol}"),
            DatumError::Names { why } => write!(f, "{form}'s names section is not its one form: {why}"),
            DatumError::SpaceByte { row, byte } => write!(f, "{form}'s target {row} has the unknown space {byte}"),
            DatumError::NoSuchTarget { at, target } => write!(f, "{form}'s word at {at} names target {target}, which it does not list"),
            DatumError::WordMisaligned { at } => write!(f, "{form}'s word at {at} is not 8-aligned in an 8-aligned datum"),
            DatumError::WordOutside { at, len } => write!(f, "{form}'s word at {at} is past its {len} bytes"),
            DatumError::WordsOverlap { at } => write!(f, "{form} has two words at {at}"),
            DatumError::OwnOutside { at, addend, len } => write!(f, "{form}'s word at {at} addresses its own byte {addend}, past its {len} bytes"),
            DatumError::TargetsOrder => write!(f, "{form}'s targets are not sorted, each once"),
            DatumError::TooLarge { what } => write!(f, "{form}'s {what} is longer than a u32 counts"),
        }
    }
}

impl core::error::Error for DatumError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        if let DatumError::NameUtf8 { cause, .. } = self {
            Some(cause)
        } else {
            None
        }
    }
}

/// A datum being built. Targets may be added in any order and more than once;
/// [`Datum::seal`] sorts, merges and renumbers them. Grow the public vectors
/// under the same allocator passed to [`Datum::new_in`].
pub struct Datum<'a> {
    pub place: Place,
    /// log2 of the alignment.
    pub align: u8,
    pub bytes: Vec<u8>,
    pub targets: Vec<Target>,
    pub words: Vec<Word>,
    names: LinearGuard<Names<'a>, for<'b> fn(Names<'b>)>,
}

/// The builder indexes unique spellings by symbol. The seal writes one row per
/// outside target, including distinct strong and weak references to the same name.
#[blaze::linear]
struct Names<'a> {
    index: BTreeMap<Symbol, (u32, u32)>,
    rows: Vec<(u32, u32)>,
    text: Vec<u8>,
    alloc: Alloc<'a>,
}

impl<'a> Names<'a> {
    fn new_in(alloc: Alloc<'a>) -> LinearGuard<Self, for<'b> fn(Names<'b>)> {
        let names = Self { index: BTreeMap::new(), rows: Vec::new(), text: Vec::new(), alloc };
        let release: for<'b> fn(Names<'b>) = release_names;
        LinearGuard::new(names, release)
    }
}

fn release_names(#[blaze::consumes] names: Names<'_>) {
    let Names { index, rows, text, alloc } = names;
    let _text = LinearGuard::new(text, |v| v.drop_with(alloc));
    let _rows = LinearGuard::new(rows, |v| v.drop_with(alloc));
    index.drop_with(alloc);
}

impl Drop for Datum<'_> {
    fn drop(&mut self) {
        with alloc = self.names.alloc {
            self.bytes.clear_and_free();
            self.targets.clear_and_free();
            self.words.clear_and_free();
        }
    }
}

impl<'a> Datum<'a> {
    pub fn new_in(place: Place, align: u8, alloc: Alloc<'a>) -> Datum<'a> {
        Datum {
            place,
            align,
            bytes: Vec::new(),
            targets: Vec::new(),
            words: Vec::new(),
            names: Names::new_in(alloc),
        }
    }

    /// `target`'s index, for a word made before [`Datum::seal`]. A C name is added with
    /// [`Datum::outside`], which keeps its text; one added here is refused at the seal
    /// ([`DatumError::NoName`]).
    pub fn target(&mut self, target: Target) -> u32 {
        let index = target_index(self.targets.len());
        with alloc = self.names.alloc { self.targets.push(target); }
        index
    }

    /// C name `name`'s index as a target ([`Space::Outside`], [`Symbol::of_name`]), its text
    /// kept for the run's binding, for a word made before [`Datum::seal`].
    pub fn outside(&mut self, name: &str) -> u32 {
        self.outside_in(Space::Outside, name)
    }

    /// Weak C name `name`'s index as a target ([`Space::WeakOutside`], [`Symbol::of_name`]), its
    /// text kept for the run's binding (resolves to 0 when undefined).
    pub fn weak_outside(&mut self, name: &str) -> u32 {
        self.outside_in(Space::WeakOutside, name)
    }

    fn outside_in(&mut self, space: Space, name: &str) -> u32 {
        let symbol = Symbol::of_name(name);
        if !self.names.index.contains_key(&symbol) {
            // A length past a u32 is refused at the seal (`TooLarge`); saturated here.
            let start = u32::try_from(self.names.text.len()).unwrap_or(u32::MAX);
            let len = u32::try_from(name.len()).unwrap_or(u32::MAX);
            with alloc = self.names.alloc {
                self.names.text.extend_from_slice(name.as_bytes());
                let _ = self.names.index.insert(symbol, (start, len));
            }
        }
        self.target(Target { space, symbol })
    }

    /// The datum in its one canonical form: targets sorted and unique (every word renumbered),
    /// words sorted by offset, one name per C name target in target order; every rule checked
    /// once here.
    pub fn seal(self) -> Result<SealedDatum<'a>, DatumError> {
        with alloc = self.names.alloc { self.seal_in() }
    }

    fn seal_in(mut self) -> Result<SealedDatum<'a>, DatumError> using alloc: Alloc<'a> {
        let (place, align) = (self.place, self.align);
        let Datum { bytes, targets, words, names, .. } = &mut self;
        if u32::try_from(names.text.len()).is_err() {
            return Err(DatumError::TooLarge { what: "C names' text" });
        }
        if align > MOST_ALIGN {
            return Err(DatumError::Align { align });
        }
        let len = match place {
            Place::Zeroed { len } => {
                if !bytes.is_empty() || !words.is_empty() {
                    return Err(DatumError::ZeroedHolds);
                }
                len
            }
            Place::ReadOnly | Place::Writable => Cast::<usize, u64>::widen(bytes.len()),
        };
        let len = u32::try_from(len).map_err(|_| DatumError::TooLarge { what: "length" })?;
        // Public vectors may have been populated directly, bypassing target().
        u32::try_from(targets.len()).map_err(|_| DatumError::TooLarge { what: "target count" })?;
        u32::try_from(words.len()).map_err(|_| DatumError::TooLarge { what: "word count" })?;
        for t in targets.iter() {
            allowed(*t)?;
        }
        let mut order = LinearGuard::new(Vec::<u32>::with_capacity(targets.len()), |v| v.drop_with(alloc));
        for i in 0..targets.len() {
            order.push(target_index(i));
        }
        order.sort_unstable_by(|&a, &b| targets[datum_index(a)].cmp(&targets[datum_index(b)]));
        let mut renumber = LinearGuard::new(Vec::from_elem(0u32, targets.len()), |v| v.drop_with(alloc));
        let mut sorted = LinearGuard::new(Vec::with_capacity(targets.len()), |v| v.drop_with(alloc));
        for &old in order.iter() {
            let old = datum_index(old);
            let t = targets[old];
            if sorted.last() != Some(&t) {
                sorted.push(t);
            }
            renumber[old] = target_index(sorted.len().strict_sub(1));
        }
        for word in words.iter_mut() {
            if word.target == OWN_DATUM {
                continue;
            }
            match renumber.get(datum_index(word.target)) {
                Some(&new) => word.target = new,
                None => return Err(DatumError::NoSuchTarget { at: word.at, target: word.target }),
            }
        }
        words.sort_unstable_by_key(|w| w.at);
        check_words(words.iter().copied(), align, len, sorted.len())?;
        // One name per C name target, in target order, end to end: the canonical section
        // (equal data write equal bytes however their names were added).
        let mut kept = Names::new_in(alloc);
        // Strong and weak targets can repeat one spelling. The wire count
        // includes each copy and its row, even when the index held it once.
        let mut remaining = datum_index(u32::MAX);
        for t in sorted.iter().filter(|t| t.space.is_outside()) {
            let Some(&(start, name_len)) = names.index.get(&t.symbol) else {
                return Err(DatumError::NoName { symbol: t.symbol });
            };
            remaining = remaining.checked_sub(NAME_ROW)
                .and_then(|bytes| bytes.checked_sub(datum_index(name_len)))
                .ok_or(DatumError::TooLarge { what: "C names section" })?;
            let start = datum_index(start);
            let text = names.text.get(start..).and_then(|tail| tail.get(..datum_index(name_len)))
                .ok_or(DatumError::Names { why: "a C name extends past its text" })?;
            if text.contains(&0) {
                return Err(DatumError::Names { why: "a C name contains NUL" });
            }
            let at = section_count(kept.text.len());
            kept.text.extend_from_slice(text);
            kept.rows.push((at, name_len));
        }
        if matches!(place, Place::Zeroed { .. }) && !kept.rows.is_empty() {
            return Err(DatumError::ZeroedHolds);
        }
        swap_linear(targets, &mut *sorted);
        self.names = kept;
        Ok(SealedDatum(self))
    }
}

/// A target a datum may name (the module doc).
fn allowed(t: Target) -> Result<(), DatumError> {
    match t.space {
        Space::Func | Space::Static | Space::Vtable | Space::Outside | Space::WeakOutside => Ok(()),
        Space::Tls => Err(DatumError::Space { space: t.space, symbol: t.symbol }),
    }
}

/// The names section's length: a row per C name, then their texts end to end.
fn names_len(rows: usize, text: usize) -> usize {
    // Seal charged every row and spelling against the u32 section budget.
    rows.strict_mul(NAME_ROW).strict_add(text)
}

fn section_count(value: usize) -> u32 {
    Cast::<usize, u32>::narrow_or_stop(value)
}

fn target_index(value: usize) -> u32 {
    let index = section_count(value);
    assert!(index != OWN_DATUM, "datum target index reserved for OWN_DATUM");
    index
}

/// The words' rules over words sorted by offset: each 8-aligned in an 8-aligned datum, inside
/// it, none overlapping, each target listed, each own address inside.
fn check_words(words: impl Iterator<Item = Word>, align: u8, len: u32, targets: usize) -> Result<(), DatumError> {
    let mut next = 0u64;
    for word in words {
        if word.at % 8 != 0 || align < 3 {
            return Err(DatumError::WordMisaligned { at: word.at });
        }
        if u64::from(word.at) < next {
            return Err(DatumError::WordsOverlap { at: word.at });
        }
        next = u64::from(word.at).strict_add(8);
        if next > u64::from(len) {
            return Err(DatumError::WordOutside { at: word.at, len });
        }
        match word.target {
            OWN_DATUM if word.addend < 0 || word.addend.cast_unsigned() > u64::from(len) => {
                return Err(DatumError::OwnOutside { at: word.at, addend: word.addend, len });
            }
            OWN_DATUM => {}
            index if datum_index(index) >= targets => return Err(DatumError::NoSuchTarget { at: word.at, target: index }),
            _ => {}
        }
    }
    Ok(())
}

/// A datum in its canonical form ([`Datum::seal`]): the only form that encodes.
pub struct SealedDatum<'a>(Datum<'a>);

impl<'a> SealedDatum<'a> {
    pub fn datum(&self) -> &Datum<'a> {
        &self.0
    }

    /// The datum's bytes, appended to `out` ([`DatumView`] says the layout). Equal sealed data
    /// write equal bytes.
    pub fn encode(&self, out: &mut impl ByteSink) {
        let d = &self.0;
        let start = out.bytes_mut().len();
        out.extend_from_slice(&DATUM_MAGIC);
        out.push(d.place.byte());
        out.push(d.align);
        out.extend_from_slice(&[0; 6]);
        let len = match d.place {
            Place::Zeroed { len } => len,
            Place::ReadOnly | Place::Writable => Cast::<usize, u64>::widen(d.bytes.len()),
        };
        out.extend_from_slice(&len.to_le_bytes());
        let names = names_len(d.names.rows.len(), d.names.text.len());
        for count in [d.bytes.len(), d.targets.len(), d.words.len(), names] {
            out.extend_from_slice(&section_count(count).to_le_bytes());
        }
        out.extend_from_slice(&d.bytes);
        while out.bytes_mut().len() % 8 != start % 8 {
            out.push(0);
        }
        for t in d.targets.iter() {
            out.push(t.space.byte());
            out.extend_from_slice(&[0; 7]);
            out.extend_from_slice(&t.symbol.0);
        }
        for w in d.words.iter() {
            out.extend_from_slice(&w.at.to_le_bytes());
            out.extend_from_slice(&w.target.to_le_bytes());
            out.extend_from_slice(&w.addend.to_le_bytes());
        }
        // The names section (sealed: one row per C name target, in target order, end to end),
        // padded to 8; absent when the datum names no C name.
        for &(start, name_len) in d.names.rows.iter() {
            out.extend_from_slice(&start.to_le_bytes());
            out.extend_from_slice(&name_len.to_le_bytes());
        }
        out.extend_from_slice(&d.names.text);
        while out.bytes_mut().len() % 8 != start % 8 {
            out.push(0);
        }
    }
}

fn get32(b: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(crate::field(b, at))
}

fn get64(b: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(crate::field(b, at))
}

/// An encoded datum read in place. Layout (little-endian): `DATUM_MAGIC`; place `u8` (0
/// read-only, 1 writable, 2 zeroed), align `u8`, six zero bytes; `len: u64` (its bytes'
/// length, or a zeroed datum's); four `u32` counts (bytes, targets, words, 0); the bytes padded
/// to 8; targets (space `u8`, 7 zero bytes, symbol 32); words (`at: u32`, `target: u32`,
/// `addend: i64`); then, when the fourth count `n` is not 0, the names section of `n` bytes
/// padded to 8: one row (`start: u32`, `len: u32`) per C name target in target order, then
/// their texts end to end (row `k`'s text at `start` of the texts).
#[derive(Clone, Copy)]
pub struct DatumView<'b> {
    bytes: &'b [u8],
    place: Place,
    align: u8,
    data: &'b [u8],
    targets: &'b [[u8; TARGET_ROW]],
    words: &'b [[u8; WORD_ROW]],
    /// The names section's rows and texts (empty when the datum names no C name).
    name_rows: &'b [[u8; NAME_ROW]],
    name_text: &'b [u8],
    /// The index of the first C name target (`Space::Outside` or `Space::WeakOutside`): they sort
    /// last (`Outside` then `WeakOutside`), so target `first_outside + k` is row `k`'s.
    first_outside: usize,
    /// The index of the first `Space::WeakOutside` target (`first_outside <= first_weak <= targets`).
    /// Both `first_outside..first_weak` and `first_weak..targets` are strictly sorted by symbol.
    first_weak: usize,
}

impl<'b> DatumView<'b> {
    /// Reads the datum that is exactly `bytes`, checking every rule [`Datum::seal`] checks, once.
    pub fn read(bytes: &'b [u8]) -> Result<DatumView<'b>, DatumError> {
        if bytes.len() < HEAD {
            return Err(DatumError::Length { need: HEAD, have: bytes.len() });
        }
        if bytes[..8] != DATUM_MAGIC || bytes[10..16] != [0; 6] {
            return Err(DatumError::Magic);
        }
        let align = bytes[9];
        if align > MOST_ALIGN {
            return Err(DatumError::Align { align });
        }
        let len = get64(bytes, 16);
        let count_bytes = datum_index(get32(bytes, 24));
        let count_targets = datum_index(get32(bytes, 28));
        let count_words = datum_index(get32(bytes, 32));
        let count_names = datum_index(get32(bytes, 36));
        let place = match bytes[8] {
            0 => Place::ReadOnly,
            1 => Place::Writable,
            2 => Place::Zeroed { len },
            byte => return Err(DatumError::PlaceByte { byte }),
        };
        let consistent = match place {
            Place::Zeroed { .. } => count_bytes == 0 && count_words == 0 && count_names == 0,
            Place::ReadOnly | Place::Writable => len == Cast::<usize, u64>::widen(count_bytes),
        };
        if !consistent {
            return Err(DatumError::ZeroedHolds);
        }
        let len = u32::try_from(len).map_err(|_| DatumError::TooLarge { what: "length" })?;
        let overflow = DatumError::TooLarge { what: "encoded datum" };
        let padded = count_bytes.checked_add(7).ok_or(overflow)? & !7;
        let targets_at = HEAD.checked_add(padded).ok_or(overflow)?;
        let words_at = targets_at.checked_add(count_targets.checked_mul(TARGET_ROW).ok_or(overflow)?).ok_or(overflow)?;
        let names_at = words_at.checked_add(count_words.checked_mul(WORD_ROW).ok_or(overflow)?).ok_or(overflow)?;
        let need = names_at.checked_add(count_names.checked_add(7).ok_or(overflow)? & !7).ok_or(overflow)?;
        if need != bytes.len() {
            return Err(DatumError::Length { need, have: bytes.len() });
        }
        let (before_names, padded_names) = bytes.split_at(names_at);
        let (before_words, words) = before_names.split_at(words_at);
        let (before_targets, targets) = before_words.split_at(targets_at);
        let (data, padding) = before_targets.split_at(HEAD).1.split_at(count_bytes);
        if padding.iter().any(|&byte| byte != 0) {
            return Err(DatumError::Magic);
        }
        // The checked lengths above are exact multiples of their row widths.
        let targets = targets.as_chunks::<TARGET_ROW>().0;
        let words = words.as_chunks::<WORD_ROW>().0;
        let (names, padding) = padded_names.split_at(count_names);
        if padding.iter().any(|&byte| byte != 0) {
            return Err(DatumError::Names { why: "its padding is not zero" });
        }
        let mut last: Option<Target> = None;
        let mut first_outside = count_targets;
        let mut first_weak = count_targets;
        for (row, target) in targets.iter().enumerate() {
            if target[1..8] != [0; 7] {
                return Err(DatumError::Magic);
            }
            let byte = target[0];
            let Some(space) = Space::from_byte(byte) else {
                return Err(DatumError::SpaceByte { row: section_count(row), byte });
            };
            let t = Target { space, symbol: target_symbol(target) };
            allowed(t)?;
            if last.is_some_and(|before| before >= t) {
                return Err(DatumError::TargetsOrder);
            }
            if space.is_outside() && first_outside == count_targets {
                first_outside = row;
            }
            if space == Space::WeakOutside && first_weak == count_targets {
                first_weak = row;
            }
            last = Some(t);
        }
        // The C name targets sort last (`Outside` then `WeakOutside`), so they are rows
        // `first_outside..`; each has its row.
        let outside = targets.split_at(first_outside).1;
        if outside.is_empty() && count_names != 0 {
            return Err(DatumError::Names { why: "the datum names no C name" });
        }
        if let Some(missing) = outside.get(names.len() / NAME_ROW) {
            return Err(DatumError::NoName { symbol: target_symbol(missing) });
        }
        let (rows, name_text) = names.split_at(outside.len().strict_mul(NAME_ROW));
        let name_rows = rows.as_chunks::<NAME_ROW>().0;
        let mut rest = name_text;
        for (row, target) in name_rows.iter().zip(outside) {
            let start = datum_index(get32(row, 0));
            let name_len = datum_index(get32(row, 4));
            if start != name_text.len().strict_sub(rest.len()) {
                return Err(DatumError::Names { why: "its rows are not end to end over its texts" });
            }
            let Some((text, tail)) = rest.split_at_checked(name_len) else {
                return Err(DatumError::Names { why: "its rows are not end to end over its texts" });
            };
            rest = tail;
            let symbol = target_symbol(target);
            if text.contains(&0) {
                return Err(DatumError::Names { why: "a C name contains NUL" });
            }
            let name = core::str::from_utf8(text).map_err(|cause| DatumError::NameUtf8 { symbol, cause })?;
            if Symbol::of_name(name) != symbol {
                return Err(DatumError::NameWrong { symbol });
            }
        }
        if !rest.is_empty() {
            return Err(DatumError::Names { why: "its texts run past its rows" });
        }
        let view = DatumView { bytes, place, align, data, targets, words, name_rows, name_text, first_outside, first_weak };
        check_words((0..count_words).map(|i| view.word(i)), align, len, count_targets)?;
        Ok(view)
    }

    /// The name kept for C name target `symbol` (checked on read to hash to it), by halving
    /// over the `Space::Outside` and `Space::WeakOutside` target ranges; `None` when the datum
    /// does not name it.
    pub fn name(&self, symbol: Symbol) -> Option<&'b str> {
        let outside = self.targets.split_at(self.first_outside).1;
        let split = self.first_weak.strict_sub(self.first_outside);
        let (strong, weak) = outside.split_at(split);
        let (strong_names, weak_names) = self.name_rows.split_at(split);
        for (targets, rows) in [(strong, strong_names), (weak, weak_names)] {
            if let Ok(i) = targets.binary_search_by_key(&symbol, target_symbol) {
                let row = rows.get(i)?;
                let start = datum_index(get32(row, 0));
                let len = datum_index(get32(row, 4));
                let text = self.name_text.split_at(start).1.split_at(len).0;
                let Ok(name) = core::str::from_utf8(text) else {
                    unreachable!("DatumView::read validated each name");
                };
                return Some(name);
            }
        }
        None
    }

    /// The whole encoding: equal data are equal bytes.
    pub fn encoded(&self) -> &'b [u8] {
        self.bytes
    }

    pub fn place(&self) -> Place {
        self.place
    }

    /// The alignment in bytes.
    pub fn align(&self) -> u64 {
        1u64.strict_shl(u32::from(self.align))
    }

    /// Its length in memory: its bytes', or a zeroed datum's.
    pub fn len(&self) -> u64 {
        match self.place {
            Place::Zeroed { len } => len,
            Place::ReadOnly | Place::Writable => Cast::<usize, u64>::widen(self.data.len()),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Its first bytes before the words are filled (empty for a zeroed datum).
    pub fn bytes(&self) -> &'b [u8] {
        self.data
    }

    pub fn targets(&self) -> usize {
        self.targets.len()
    }

    pub fn target(&self, i: usize) -> Target {
        assert!(i < self.targets.len(), "datum target index out of range");
        let row = &self.targets[i];
        let Some(space) = Space::from_byte(row[0]) else {
            unreachable!("DatumView::read checked every target's space byte");
        };
        Target { space, symbol: target_symbol(row) }
    }

    pub fn words(&self) -> usize {
        self.words.len()
    }

    pub fn word(&self, i: usize) -> Word {
        assert!(i < self.words.len(), "datum word index out of range");
        let row = &self.words[i];
        Word { at: get32(row, 0), target: get32(row, 4), addend: get64(row, 8).cast_signed() }
    }
}

fn target_symbol(row: &[u8; TARGET_ROW]) -> Symbol {
    Symbol(crate::field(row, 8))
}

/// Why a datum was not filled, naming the static.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FillError {
    /// The buffer is not the datum's bytes' size.
    Size { symbol: Symbol, want: usize, got: usize },
    /// `at` is not on the datum's alignment.
    Misaligned { symbol: Symbol, at: u64, align: u64 },
    /// A word names a target the run's words do not bind.
    Word { symbol: Symbol, why: ImageError },
}

impl fmt::Display for FillError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            FillError::Size { symbol, want, got } => write!(f, "static {symbol}: the buffer is {got} bytes, its datum's are {want}"),
            FillError::Misaligned { symbol, at, align } => write!(f, "static {symbol}: placed at {at:#x}, not on its {align}-byte alignment"),
            FillError::Word { symbol, why } => write!(f, "static {symbol}: {why}"),
        }
    }
}

impl core::error::Error for FillError {}

/// Static `symbol`'s datum `datum` made at `at`: its bytes copied into `out` (the write view's
/// bytes at `at`) and every word filled: a target's value from `words` ([`Words::value`]: a
/// fn's entry thunk, a static's or vtable's address, the address a C name is bound to, whose
/// text the run's words read from [`DatumView::name`]) or the datum's own byte, plus the addend.
/// Deterministic: the same datum, `at` and answers give the same bytes.
pub fn fill(datum: &DatumView<'_>, symbol: Symbol, at: u64, words: &mut dyn Words, out: &mut [u8]) -> Result<(), FillError> {
    let want = datum.bytes().len();
    if out.len() != want {
        return Err(FillError::Size { symbol, want, got: out.len() });
    }
    if !at.is_multiple_of(datum.align()) {
        return Err(FillError::Misaligned { symbol, at, align: datum.align() });
    }
    if datum.len().checked_sub(1).is_some_and(|last| at.checked_add(last).is_none()) {
        return Err(FillError::Word {
            symbol,
            why: ImageError::OutOfReach { symbol, at, what: "datum extent" },
        });
    }
    out.copy_from_slice(datum.bytes());
    for w in 0..datum.words() {
        let word = datum.word(w);
        let base = match word.target {
            OWN_DATUM => at,
            index => words.value(datum.target(datum_index(index))).map_err(|why| FillError::Word { symbol, why })?,
        };
        let value = base.checked_add_signed(word.addend).ok_or(FillError::Word {
            symbol,
            why: ImageError::OutOfReach { symbol, at: u64::from(word.at), what: "datum address plus addend" },
        })?;
        let off = datum_index(word.at);
        crate::put_field(out, off, value.to_le_bytes());
    }
    Ok(())
}

#[cfg(test)]
mod count_tests {
    use super::{DATUM_MAGIC, DatumError, DatumView, HEAD, OWN_DATUM, datum_index, target_index};

    #[test]
    fn datum_alignment_stops_at_one_page() {
        let mut bytes = [0u8; HEAD];
        bytes[..8].copy_from_slice(&DATUM_MAGIC);
        bytes[9] = 12;
        assert_eq!(DatumView::read(&bytes).map(|view| view.align()), Ok(4096));
        bytes[9] = 13;
        assert_eq!(DatumView::read(&bytes).err(), Some(DatumError::Align { align: 13 }));
    }

    #[test]
    #[should_panic(expected = "reserved for OWN_DATUM")]
    fn target_index_cannot_alias_self() {
        target_index(datum_index(OWN_DATUM));
    }

    #[cfg(target_pointer_width = "64")]
    #[test]
    #[should_panic(expected = "usize value does not fit in u32")]
    fn section_count_cannot_truncate() {
        super::section_count(datum_index(u32::MAX) + 1);
    }
}
