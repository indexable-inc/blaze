//! The one new code record's on-disk form, `bzcode10` (D100 point 11; D106 added the declared
//! instances, declared.rs, and the closing digest; `bzcode08` the trap rows, the parts'
//! alignments and the source-position slots, record/mod.rs): [`seal`] puts an
//! [`Emitted`] in its one canonical form and checks every rule of it once, [`encode`] writes a
//! [`Sealed`] record's bytes, [`read`] reads them in place as a [`RecordView`], checking every tag
//! and every rule again (bytes from a store or a fetch are checked once, here: rule 74), and
//! `place` (place.rs) makes a view code at an address.
//!
//! What [`seal`] SORTS (the order is canonical, not the caller's, so two builders of one record
//! write equal bytes: rule 25): the targets by (space, symbol), each kept once, every index into
//! them renumbered; the relro words by offset; the landing pads by (start, len, landing,
//! action); the unwind rows by (start, len, landing, action); the names by symbol, each once, the
//! text rebuilt in that order and a name no target uses dropped; the trap rows by offset, each
//! subject's discriminants past its count zeroed; the source-position slots by (part, offset).
//!
//! What [`seal`] REFUSES unsorted, each by its own [`FormError`] variant (piece 0's rows say the
//! caller sorts them): the relocations by (offset, part), at most one a byte; the loop headers by
//! offset; each header's live values by value; the polls by offset; the positions by offset;
//! the read list by fact, unique. Inline frames: a parent before its children.
//!
//! The ranges checked: every relocation's field inside its part (code or relro) and on its
//! alignment, its kind in the part it completes, an import-word kind never on the record's own
//! code or relro and never with an addend, an address kind never on a thread-local, an outside
//! name never with an addend; every relro word inside the relro part, 8-aligned, apart from
//! every other word and from every `Abs64` relocation; every pad and unwind row inside the code
//! (the rows also by blaze-code unwind.rs's rules); every loop header and poll in the code, every
//! header's live range inside the live list, every poll's header a loop; every position in the
//! code and naming a frame; every inline frame's parent before it; every name's text inside
//! the text and UTF-8; every outside target named; each part's alignment from its least
//! (blaze-code's `LEAST_CODE_ALIGN`, `LEAST_RELRO_ALIGN`) to a page; every trap row a whole
//! instruction of the code, one a `brk`, its held register at most `x30`; every subject row a
//! trap row's, rising; every source-position slot 4-aligned, inside its part, four zero bytes
//! there, once, and sharing no byte with a relocation's field or a relro word.
//!
//! Layout (little-endian; every section starts 8-aligned from the record's first byte): `MAGIC`;
//! `frame: u32` (the frame's size below the frame record); the unwind frame word (blaze-code
//! unwind.rs's `Frame::word`, 0 for none); nineteen `u32` counts (code bytes, relro bytes,
//! targets, relocations, words, pads, unwind rows, loop headers, live values, polls, inline
//! frames, positions, reads, names, declared instances, trap rows, subjects, source-position
//! slots, text bytes); `flags: u32` (0 or [`FLAG_X86_64`]); `code_align: u8`, `relro_align: u8`
//! (log2), two zero bytes; a reserved `u32` (0); then the sections in that order, each zero-padded to 8; then the
//! DIGEST: 32 bytes of BLAKE3
//! (domain [`DIGEST_DOMAIN`]) over every byte before it, so any changed byte of a shared record
//! is refused ([`FormError::Digest`]). The names' text holds the C names, then the declared
//! names, in row order, tiling it exactly. A record of another form number (`bzcode03`, or
//! blaze-code's `bzcode07`) is refused naming both numbers ([`FormError::OtherForm`]): an old
//! record is reported and rebuilt, never migrated (rule 26).
//!
//! | section | row |
//! |---|---|
//! | target (40) | space `u8`, 7 zero, symbol 32 |
//! | relocation (24) | `at: u32`, in relro `u8` (0 or 1), kind `u8`, scale `u8` (PageOff12's; else 0), 0 `u8`, `target: u32`, 0 `u32`, `addend: i64` |
//! | word (16) | `at: u32`, `target: u32`, `addend: i64` |
//! | pad (16) | `start`, `len`, `landing`, `action`, each `u32` |
//! | unwind row (16) | `start`, `len`, `landing`, the action's code, each `u32` |
//! | loop header (12) | `at`, `first`, `count`, each `u32` |
//! | live value (12) | `value: u32`, place `u8` (0 cell, 1 register, 2 slot), register `u8`, 0 `u16`, `sp_offset: u32` |
//! | poll (8) | `at: u32`, `header: u32` |
//! | inline frame (48) | `parent`, `call_lo`, `call_hi`, 0, each `u32`; instance 32 |
//! | position (16) | `at`, `frame`, `span_lo`, `span_hi`, each `u32` |
//! | read (64) | fact 32, digest 32 |
//! | name (40) | symbol 32, text `at: u32`, `len: u32` |
//! | declared instance (64) | symbol 32, `item: u128`, kind `u8`, 3 zero, name `at: u32`, `len: u32`, 4 zero (declared.rs) |
//! | trap row (32) | `at: u32`, kind `u8` (blaze-code `TrapKind`), held tag `u8` (0 unknown, 1 register, 2 stack), held register `u8` (tag 1; else 0), 0 `u8`, `site: u32` (`u32::MAX` none), held stack offset `u32` (tag 2; else 0), `item: u128` (0 with no site) |
//! | subject (88) | its trap row's `at: u32`, `count: u32`, `item: u128`, eight `u64` discriminants (past `count` 0) |
//! | source-position slot (32) | `item: u128`, `site: u32`, `at: u32`, part `u8` (0 code, 1 relro), field `u8` (0 line, 1 column), 6 zero |
//!
//! Relocation kinds by byte: Page21 0, PageOff12 1, Branch26 2, GotPage21 3, GotPageOff12 4, Abs64
//! 5, Pc32 6, GotPc32 7 (piece 0's discriminants).

use core::fmt;

use blaze_code::record::{
    Held, InstanceKey, LEAST_CODE_ALIGN, LEAST_RELRO_ALIGN, MOST_PART_ALIGN, OWN_CODE, OWN_RELRO, Pad, PositionField,
    PositionPart, PositionRow, Read, SUBJECT_SHOWN, Space, Subject, Symbol, Target, TrapKind, TrapRow, Word,
};
use blaze_code::unwind::{Action, Frame, INST, Row, Unwind, UnwindError, from_raw_rows};
use blaze_ids::Hasher;
use blaze_own::blaze_int::{Cast, idx};
use blaze_own::{Alloc, DropWith, LinearGuard, cap, replace_linear};

use super::declared::{self, Declared, DeclaredKind, DeclaredRow};
use super::{Emitted, InlineFrame, Live, LoopHeader, OUTERMOST, Place, Poll, Position, Reloc, RelocKind};
use crate::Reg;

/// The first eight bytes of every encoded record of this form: the ONE place its number is
/// (`bzcode10` adds [`Space::WeakOutside`], skipping `09` which belongs to `blaze-code`).
pub const MAGIC: [u8; 8] = *b"bzcode10";

/// [`MAGIC`]'s number, for [`FormError::OtherForm`].
const FORM_NUMBER: u8 = (MAGIC[6] - b'0') * 10 + (MAGIC[7] - b'0');

/// The bytes before the sections: magic, frame, unwind word, nineteen counts, flags, the
/// alignments' word, reserved (104: the first section starts 8-aligned).
const HEAD: usize = 8 + 4 + 4 + 4 * SECTIONS + 4 + 4 + 4;
const SECTIONS: usize = 19;
/// The head's offsets of the flags, the alignments' word and the reserved word.
const FLAGS_AT: usize = 16 + 4 * SECTIONS;
const ALIGNS_AT: usize = FLAGS_AT + 4;
const RESERVED_AT: usize = ALIGNS_AT + 4;

/// Flag bit in the `bzcode10` header `flags` word marking a variable-length x86-64 code record
/// (1-byte instruction granularity for loops, polls, unwind rows, and 2-byte `ud2` traps;
/// ARM64 records keep `flags == 0` and strict 4-byte `INST` alignment).
pub const FLAG_X86_64: u32 = 1 << 0;

/// The digest that ends every record: its bytes and its hash domain.
const DIGEST: usize = 32;
const DIGEST_DOMAIN: &str = "blaze-tier code record bzcode10 digest";

const CODE: usize = 0;
const RELRO: usize = 1;
const TARGETS: usize = 2;
const RELOCS: usize = 3;
const WORDS: usize = 4;
const PADS: usize = 5;
const ROWS: usize = 6;
const LOOPS: usize = 7;
const LIVE: usize = 8;
const POLLS: usize = 9;
const FRAMES: usize = 10;
const POSITIONS: usize = 11;
const READS: usize = 12;
const NAMES: usize = 13;
const DECLARED: usize = 14;
const TRAPS: usize = 15;
const SUBJECTS: usize = 16;
const SLOTS: usize = 17;
const TEXT: usize = 18;

/// A trap row, a subject row and a source-position slot's row in bytes.
const TRAP_ROW: usize = 32;
const SUBJECT_ROW: usize = 24 + 8 * SUBJECT_SHOWN;
const SLOT_ROW: usize = 32;

/// A trap row's site field meaning none (its item is then 0).
const NO_SITE: u32 = u32::MAX;
/// The highest general register a [`Held::Reg`] names (`x30`).
const MOST_HELD_REG: u8 = 30;

/// Each section's row in bytes (1 for the byte sections).
const ROW: [usize; SECTIONS] =
    [1, 1, 40, 24, 16, 16, 16, 12, 12, 8, 48, 16, 64, 40, declared::ROW_BYTES, TRAP_ROW, SUBJECT_ROW, SLOT_ROW, 1];

/// Each section's name, for [`FormError::Tag`] and [`FormError::TooLarge`].
const SECTION_NAME: [&str; SECTIONS] = [
    "code",
    "relro part",
    "targets",
    "relocations",
    "relro words",
    "landing pads",
    "unwind rows",
    "loop headers",
    "live values",
    "polls",
    "inline frames",
    "positions",
    "read list",
    "names",
    "declared instances",
    "trap rows",
    "trap subjects",
    "source-position slots",
    "names' text",
];

/// Why a record was not sealed or not read: the first broken rule, naming the offset, row or
/// symbol it is about. Offsets are the record's (item-relative: rule 71).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FormError {
    /// A part (`what`) longer than a `u32` counts.
    TooLarge { what: &'static str },
    /// The bytes do not start with [`MAGIC`].
    Magic,
    /// The head's counts need `need` bytes; there are `have`.
    Length { need: u64, have: u64 },
    /// The head's flags word contains unknown bits.
    Flags { flags: u32 },
    /// Unknown tag or nonzero reserved byte. Padding uses the row just past the section.
    Tag { section: &'static str, row: u32, byte: u8 },
    /// Target `row` is not after the target before it (targets are sorted and unique).
    TargetsUnsorted { row: u32 },
    /// A relocation or word at `at` names a target index the record does not have.
    NoSuchTarget { at: u32, target: u32 },
    /// The relocation at `at` is not after the one before it by (offset, part).
    RelocsUnsorted { at: u32 },
    /// The relocation at `at` overlaps the one before it in its part.
    RelocsOverlap { at: u32 },
    /// The relocation at `at` is invalid for the record's architecture or its part
    /// (`Abs64` in relro, every other kind in code).
    RelocPart { at: u32, kind: RelocKind },
    /// The relocation at `at` is not on its kind's alignment.
    RelocMisaligned { at: u32, kind: RelocKind },
    /// The relocation at `at` runs past its part.
    RelocOutside { at: u32, kind: RelocKind },
    /// A `PageOff12` at `at` scales by `1 << scale` past 16 bytes.
    RelocScale { at: u32, scale: u8 },
    /// An import-word relocation at `at` names the record's own code or relro (they have no
    /// import word) or carries an addend (a word is loaded whole).
    RelocImport { at: u32 },
    /// An address relocation at `at` names a thread-local, whose word holds an offset, not an
    /// address.
    RelocTlsAddress { at: u32 },
    /// A relocation or word at `at` names an outside name with an addend: `dlsym` binds a name,
    /// not a name plus an offset.
    OutsideAddend { at: u32 },
    /// A relro word at `at` is not 8-aligned.
    WordMisaligned { at: u32 },
    /// A relro word at `at` is past the relro part's `relro` bytes.
    WordOutside { at: u32, relro: u32 },
    /// Two relro words overlap at `at`.
    WordsOverlap { at: u32 },
    /// A relro word and an `Abs64` relocation overlap at `at`.
    WordRelocOverlap { at: u32 },
    /// A landing pad from `start`, or its landing, is not inside the code.
    PadOutside { start: u32 },
    /// The unwind frame or rows break blaze-code unwind.rs's rules.
    Unwind(UnwindError),
    /// The loop header at `at` is not after the one before it.
    LoopsUnsorted { at: u32 },
    /// The loop header at `at` is not inside the code.
    LoopOutside { at: u32 },
    /// Loop header `header`'s live range runs past the list or a nonempty range starts out of order.
    LiveRange { header: u32 },
    /// Loop header `header`'s live values are not sorted by value, each once.
    LiveUnsorted { header: u32 },
    /// The poll at `at` is not after the one before it.
    PollsUnsorted { at: u32 },
    /// The poll at `at` (two instructions) is not inside the code or not on an instruction.
    PollOutside { at: u32 },
    /// The poll at `at` names loop `header`, which the record does not have.
    PollHeader { at: u32, header: u32 },
    /// Inline frame `frame` names a parent that is not before it.
    FrameParent { frame: u32, parent: u32 },
    /// Inline frame `frame`'s call span ends before it starts.
    FrameSpan { frame: u32 },
    /// The position at `at` is not after the one before it.
    PositionsUnsorted { at: u32 },
    /// The position at `at` is not inside the code.
    PositionOutside { at: u32 },
    /// The position at `at` names inline frame `frame`, which the record does not have.
    PositionFrame { at: u32, frame: u32 },
    /// The position at `at` has a span that ends before it starts.
    PositionSpan { at: u32 },
    /// Read `row` is not after the read before it by fact (the list is sorted and unique).
    ReadsUnsorted { row: u32 },
    /// Name `row` is not after the name before it by symbol.
    NamesUnsorted { row: u32 },
    /// The name of `symbol` is out of bounds, invalid as a UTF-8 C name, or conflicts with a duplicate.
    NameText { symbol: Symbol },
    /// A name is kept for `symbol` and no outside target is it.
    NameUnused { symbol: Symbol },
    /// An outside target `symbol` has no name kept.
    NameMissing { symbol: Symbol },
    /// The bytes are a code record of form `bzcode{found}`; this blaze reads `bzcode{reads}`
    /// only. An old record is reported and rebuilt, never migrated (rule 26).
    OtherForm { found: u8, reads: u8 },
    /// The closing digest is not the digest of the bytes before it: a changed byte.
    Digest,
    /// The head's reserved word is not 0.
    Reserved { word: u32 },
    /// Row `row` of `section` (the C names, then the declared names) does not start where the
    /// one before it ends in the names' text, or the rows do not end at the text's end.
    TextLayout { section: &'static str, row: u32 },
    /// The declared name of `symbol` is past the text the producer gave.
    DeclaredText { symbol: Symbol },
    /// Two different declared rows have the symbol `symbol`.
    DeclaredTwice { symbol: Symbol },
    /// Declared row `row` is not after the one before it by symbol.
    DeclaredUnsorted { row: u32 },
    /// The declared row of `symbol` has an item or a name its kind does not take
    /// (declared.rs's table).
    DeclaredShape { symbol: Symbol, kind: DeclaredKind },
    /// A row declares `symbol` as a `kind`, and no target of that kind's space is it.
    DeclaredUnused { symbol: Symbol, kind: DeclaredKind },
    /// The in-program target `symbol` in `space` has no declared row.
    DeclaredMissing { symbol: Symbol, space: Space },
    /// The target `symbol` is in `space` and its declared row is a `kind` of another space.
    DeclaredSpace { symbol: Symbol, space: Space, kind: DeclaredKind },
    /// The `part`'s (`"code"` or `"relro part"`) alignment `align` (log2) is below its least
    /// (blaze-code's `LEAST_CODE_ALIGN`, `LEAST_RELRO_ALIGN`) or past a page (`MOST_PART_ALIGN`).
    Align { part: &'static str, align: u8 },
    /// The trap row at `at` is not after the one before it (sorted by offset, one a `brk`).
    TrapsUnsorted { at: u32 },
    /// The trap row's `brk` at `at` is not a whole instruction of the code.
    TrapOutside { at: u32 },
    /// The trap row at `at` names site byte `u32::MAX`, the form's word for no site.
    TrapSite { at: u32 },
    /// The trap row at `at` names a register outside the target's general registers.
    HeldReg { at: u32, reg: u8 },
    /// The trap row at `at`'s subject keeps a nonzero discriminant past its count (one form:
    /// rule 25).
    SubjectRest { at: u32 },
    /// Subject row `row` is not after the one before it, or no trap row is at its offset.
    SubjectRow { row: u32 },
    /// The `part`'s source-position slot at `at` is not 4-aligned.
    SlotMisaligned { part: PositionPart, at: u32 },
    /// The `part`'s four-byte source-position slot at `at` runs past the part.
    SlotOutside { part: PositionPart, at: u32 },
    /// The `part`'s source-position slot at `at` is not four zero bytes in the record.
    SlotNonzero { part: PositionPart, at: u32 },
    /// The source-position slot at (`part`, `at`) is not after the one before it (each slot once).
    SlotsUnsorted { part: PositionPart, at: u32 },
    /// The `part`'s source-position slot at `at` shares a byte with a relocation or relro word.
    SlotOverlapsReference { part: PositionPart, at: u32 },
}

impl fmt::Display for FormError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let rule = "(blaze-tier record/form.rs, D100 point 11)";
        match *self {
            FormError::TooLarge { what } => write!(f, "a code record's {what} is longer than a u32 counts {rule}"),
            FormError::Magic => write!(f, "the bytes are not a code record: no `bzcode` head {rule}"),
            FormError::Length { need, have } => write!(f, "a code record's head counts {need} bytes; it has {have} {rule}"),
            FormError::Flags { flags } => write!(f, "a code record's flags {flags:#x} contain unknown bits {rule}"),
            FormError::Tag { section, row, byte } => write!(f, "a code record's {section} row {row} has invalid tag or reserved byte {byte} {rule}"),
            FormError::TargetsUnsorted { row } => write!(f, "a code record's target {row} is not after the one before it {rule}"),
            FormError::NoSuchTarget { at, target } => {
                write!(f, "a code record's reference at {at} names target {target}, which the record does not list {rule}")
            }
            FormError::RelocsUnsorted { at } => write!(f, "a code record's relocation at {at} is not after the one before it {rule}"),
            FormError::RelocsOverlap { at } => write!(f, "a code record's relocation at {at} overlaps the one before it {rule}"),
            FormError::RelocPart { at, kind } => write!(f, "a code record's {kind:?} relocation at {at} is invalid for its architecture or part {rule}"),
            FormError::RelocMisaligned { at, kind } => write!(f, "a code record's {kind:?} relocation at {at} is misaligned {rule}"),
            FormError::RelocOutside { at, kind } => write!(f, "a code record's {kind:?} relocation at {at} runs past its part {rule}"),
            FormError::RelocScale { at, scale } => write!(f, "a code record's page offset at {at} scales by 2^{scale}, past 16 bytes {rule}"),
            FormError::RelocImport { at } => {
                write!(f, "a code record's import-word relocation at {at} names its own code or relro, or has an addend {rule}")
            }
            FormError::RelocTlsAddress { at } => {
                write!(f, "a code record's relocation at {at} takes the address of a thread-local, whose word is an offset {rule}")
            }
            FormError::OutsideAddend { at } => {
                write!(f, "a code record's reference at {at} names an outside symbol with an addend; a name is bound by `dlsym` alone {rule}")
            }
            FormError::WordMisaligned { at } => write!(f, "a code record's relro word at {at} is not 8-aligned {rule}"),
            FormError::WordOutside { at, relro } => write!(f, "a code record's relro word at {at} is past its {relro} relro bytes {rule}"),
            FormError::WordsOverlap { at } => write!(f, "a code record has two relro words at {at} {rule}"),
            FormError::WordRelocOverlap { at } => write!(f, "a code record's relro word and Abs64 relocation overlap at {at} {rule}"),
            FormError::PadOutside { start } => write!(f, "a code record's landing pad from {start} is not inside its code {rule}"),
            FormError::Unwind(error) => write!(f, "{error}"),
            FormError::LoopsUnsorted { at } => write!(f, "a code record's loop header at {at} is not after the one before it {rule}"),
            FormError::LoopOutside { at } => write!(f, "a code record's loop header at {at} is not inside its code {rule}"),
            FormError::LiveRange { header } => write!(f, "a code record's loop header {header} has an out-of-bounds or out-of-order live range {rule}"),
            FormError::LiveUnsorted { header } => {
                write!(f, "a code record's loop header {header} has live values not sorted by value, each once {rule}")
            }
            FormError::PollsUnsorted { at } => write!(f, "a code record's poll at {at} is not after the one before it {rule}"),
            FormError::PollOutside { at } => write!(f, "a code record's poll at {at} is not two instructions of its code {rule}"),
            FormError::PollHeader { at, header } => write!(f, "a code record's poll at {at} names loop {header}, which it does not have {rule}"),
            FormError::FrameParent { frame, parent } => {
                write!(f, "a code record's inline frame {frame} names parent {parent}, which is not before it {rule}")
            }
            FormError::FrameSpan { frame } => write!(f, "a code record's inline frame {frame} has a call span that ends before it starts {rule}"),
            FormError::PositionsUnsorted { at } => write!(f, "a code record's position at {at} is not after the one before it {rule}"),
            FormError::PositionOutside { at } => write!(f, "a code record's position at {at} is not inside its code {rule}"),
            FormError::PositionFrame { at, frame } => {
                write!(f, "a code record's position at {at} names inline frame {frame}, which it does not have {rule}")
            }
            FormError::PositionSpan { at } => write!(f, "a code record's position at {at} has a span that ends before it starts {rule}"),
            FormError::ReadsUnsorted { row } => write!(f, "a code record's read {row} is not after the one before it by fact {rule}"),
            FormError::NamesUnsorted { row } => write!(f, "a code record's name {row} is not after the one before it by symbol {rule}"),
            FormError::NameText { symbol } => write!(f, "a code record's name of {symbol} is out of bounds, invalid as a UTF-8 C name, or conflicts with a duplicate {rule}"),
            FormError::NameUnused { symbol } => write!(f, "a code record keeps a name for {symbol}, which no outside target is {rule}"),
            FormError::NameMissing { symbol } => write!(f, "a code record names the outside symbol {symbol} but keeps no name for it {rule}"),
            FormError::OtherForm { found, reads } => write!(
                f,
                "a `bzcode{found:02}` code record: this blaze reads only `bzcode{reads:02}`; an old record is reported and rebuilt, never migrated (rule 26) {rule}"
            ),
            FormError::Digest => write!(f, "a code record's closing digest does not match its bytes: a byte changed in the store or on the way {rule}"),
            FormError::Reserved { word } => write!(f, "a code record's reserved head word is {word:#x}, not 0 {rule}"),
            FormError::TextLayout { section, row } => {
                write!(f, "a code record's {section} row {row} does not start where the one before it ends in the names' text {rule}")
            }
            FormError::DeclaredText { symbol } => write!(f, "the declared name of {symbol} is past the text it was given (blaze-tier record/declared.rs, D106)"),
            FormError::DeclaredTwice { symbol } => write!(f, "a code record declares {symbol} twice, differently (blaze-tier record/declared.rs, D106)"),
            FormError::DeclaredUnsorted { row } => write!(f, "a code record's declared row {row} is not after the one before it by symbol (blaze-tier record/declared.rs, D106)"),
            FormError::DeclaredShape { symbol, kind } => {
                write!(f, "a code record declares {symbol} as a {kind} with an item or a name a {kind} does not take (blaze-tier record/declared.rs, D106)")
            }
            FormError::DeclaredUnused { symbol, kind } => write!(
                f,
                "a code record declares {symbol} as a {kind}, and no target of its code is it: a walk would follow a symbol the code never names (blaze-tier record/declared.rs, D106)"
            ),
            FormError::DeclaredMissing { symbol, space } => write!(
                f,
                "a code record's code names {symbol} ({space:?}) and its section does not declare it: a walk could not make its key (blaze-tier record/declared.rs, D106)"
            ),
            FormError::DeclaredSpace { symbol, space, kind } => {
                write!(f, "a code record's target {symbol} is in {space:?} and is declared as a {kind} (blaze-tier record/declared.rs, D106)")
            }
            FormError::Align { part, align } => write!(
                f,
                "a code record's {part} asks an alignment of 2^{align}: below its least (code 2^{LEAST_CODE_ALIGN}, relro 2^{LEAST_RELRO_ALIGN}) or past a page (2^{MOST_PART_ALIGN}) {rule}"
            ),
            FormError::TrapsUnsorted { at } => write!(f, "a code record's trap row at {at} is not after the one before it {rule}"),
            FormError::TrapOutside { at } => write!(f, "a code record's trap row at {at} is not an instruction of its code {rule}"),
            FormError::TrapSite { at } => write!(f, "a code record's trap row at {at} names site {NO_SITE}, the form's word for no site {rule}"),
            FormError::HeldReg { at, reg } => {
                write!(f, "a code record's trap row at {at} names invalid general register {reg} for its architecture {rule}")
            }
            FormError::SubjectRest { at } => {
                write!(f, "a code record's trap row at {at} keeps a nonzero discriminant past its subject's count {rule}")
            }
            FormError::SubjectRow { row } => {
                write!(f, "a code record's subject row {row} is not after the one before it or is no trap row's {rule}")
            }
            FormError::SlotMisaligned { part, at } => write!(f, "a code record's {part:?} source-position slot at {at} is not 4-aligned {rule}"),
            FormError::SlotOutside { part, at } => write!(f, "a code record's {part:?} source-position slot at {at} runs past its part {rule}"),
            FormError::SlotNonzero { part, at } => {
                write!(f, "a code record's {part:?} source-position slot at {at} is not four zero bytes {rule}")
            }
            FormError::SlotsUnsorted { part, at } => {
                write!(f, "a code record's {part:?} source-position slot at {at} is not after the one before it {rule}")
            }
            FormError::SlotOverlapsReference { part, at } => {
                write!(f, "a code record's {part:?} source-position slot at {at} shares a byte with a relocation or relro word {rule}")
            }
        }
    }
}

impl core::error::Error for FormError {}

/// A record in its one canonical form ([`seal`]): the only form that encodes.
pub struct Sealed<'a> {
    record: Emitted<'a>,
    /// The unwind frame's word (`Frame::word`), 0 for none: computed once by the seal.
    unwind_word: u32,
    counts: [u32; SECTIONS],
}

impl<'a> Sealed<'a> {
    pub fn record(&self) -> &Emitted<'a> {
        &self.record
    }

    pub fn into_record(self) -> Emitted<'a> {
        self.record
    }

    /// Whether this sealed record carries [`FLAG_X86_64`] (variable-length x86-64 instructions).
    pub fn is_x86_64(&self) -> bool {
        self.record.is_x86_64
    }
}

/// `e` in its one canonical form: the module's documentation lists what is sorted and what is
/// refused. Every rule of the form is checked here once, so a [`Sealed`] needs no check again
/// (rule 74). The scratch lists are in the record's own allocator (the one its lists are in).
///
/// Records containing `x86_64` relocations (`Pc32` / `GotPc32`) are automatically tagged with
/// [`FLAG_X86_64`] so variable-length instruction offsets are accepted for loops, polls, unwind
/// rows, and traps; ARM64 records keep strict 4-byte alignment verification.
pub fn seal<'a>(e: Emitted<'a>) -> Result<Sealed<'a>, FormError> {
    let is_x64 = e.is_x86_64 || e.relocs.iter().any(|r| matches!(r.kind, RelocKind::Pc32 | RelocKind::GotPc32));
    with alloc = e.alloc { seal_for_arch(e, is_x64) }
}

/// Like [`seal`], explicitly marking a record as variable-length x86-64 ([`FLAG_X86_64`]) even
/// when it contains zero relocations (e.g. a leaf function with `ud2` traps or loop headers).
pub fn seal_x86_64<'a>(e: Emitted<'a>) -> Result<Sealed<'a>, FormError> {
    with alloc = e.alloc { seal_for_arch(e, true) }
}

fn section_name(section: usize) -> &'static str {
    SECTION_NAME.get(section).copied().unwrap_or("section")
}

/// A wire offset and a wire length are both u32. Compare their full sum before narrowing.
fn extent(at: u32, len: u32) -> u64 {
    u64::from(at).strict_add(u64::from(len))
}

fn section_count(section: usize, len: usize) -> Result<u32, FormError> {
    u32::try_from(len).map_err(|_| FormError::TooLarge { what: section_name(section) })
}

fn seal_for_arch<'a>(mut e: Emitted<'a>, is_x64: bool) -> Result<Sealed<'a>, FormError> using alloc: Alloc<'a> {
    e.is_x86_64 = is_x64;
    e.finish_emission()?;
    let lengths: [usize; SECTIONS] = [
        e.code.len(),
        e.relro.len(),
        e.targets.len(),
        e.relocs.len(),
        e.words.len(),
        e.pads.len(),
        e.unwind.len(),
        e.loops.len(),
        e.live.len(),
        e.polls.len(),
        e.frames.len(),
        e.positions.len(),
        e.reads.len(),
        e.names.len(),
        e.declared.len(),
        e.traps.len(),
        subjects_of(&e.traps),
        e.position_slots.len(),
        e.text.len(),
    ];
    let mut counts = [0u32; SECTIONS];
    for (section, (out, len)) in counts.iter_mut().zip(lengths).enumerate() {
        *out = section_count(section, len)?;
    }
    if e.targets.iter().zip(e.targets.iter().skip(1)).all(|(a, b)| a < b) {
        // Identity numbering needs no scratch. Preserve the original error
        // order before words are sorted or names are rebuilt.
        let relocs = e.relocs.iter().map(|r| (r.at, r.target));
        let words = e.words.iter().map(|w| (w.at, w.target));
        for (at, target) in relocs.chain(words) {
            if target != OWN_CODE && target != OWN_RELRO && idx(target) >= e.targets.len() {
                return Err(FormError::NoSuchTarget { at, target });
            }
        }
    } else {
        // The targets by value through an index list; equal targets become one; every index renumbered.
        // finish_emission bounded the target count before these scratch allocations.
        let too_many = FormError::TooLarge { what: section_name(TARGETS) };
        let mut order = LinearGuard::new(cap::Vec::<u32>::with_capacity(e.targets.len()), move |v| v.drop_with(alloc));
        for i in 0..e.targets.len() {
            order.push(u32::try_from(i).map_err(|_| too_many)?);
        }
        let target = |index: u32| e.targets.get(idx(index));
        order.sort_unstable_by(|&a, &b| target(a).cmp(&target(b)));
        let mut renumber = LinearGuard::new(cap::Vec::from_elem(0u32, e.targets.len()), move |v| v.drop_with(alloc));
        let mut sorted = LinearGuard::new(cap::Vec::with_capacity(e.targets.len()), move |v| v.drop_with(alloc));
        for &old in order.iter() {
            let old = idx(old);
            let &t = e.targets.get(old).ok_or(too_many)?;
            if sorted.last() != Some(&t) {
                sorted.push(t);
            }
            let last = sorted.len().checked_sub(1).ok_or(too_many)?;
            *renumber.get_mut(old).ok_or(too_many)? = u32::try_from(last).map_err(|_| too_many)?;
        }
        drop(order);
        for reloc in e.relocs.iter_mut() {
            if reloc.target == OWN_CODE || reloc.target == OWN_RELRO {
                continue;
            }
            let missing = FormError::NoSuchTarget { at: reloc.at, target: reloc.target };
            let index = idx(reloc.target);
            reloc.target = *renumber.get(index).ok_or(missing)?;
        }
        for word in e.words.iter_mut() {
            if word.target == OWN_CODE || word.target == OWN_RELRO {
                continue;
            }
            let missing = FormError::NoSuchTarget { at: word.at, target: word.target };
            let index = idx(word.target);
            word.target = *renumber.get(index).ok_or(missing)?;
        }
        drop(renumber);
        replace_linear(&mut e.targets, LinearGuard::dismiss(sorted)).drop_with(alloc);
    }
    e.words.sort_unstable_by_key(|w| (w.at, w.target, w.addend));
    e.pads.sort_unstable_by_key(|p| (p.start, p.len, p.landing, p.action));
    e.unwind.sort_unstable_by_key(|r| (r.start, r.len, r.landing, r.action.code()));
    // Trap rows by offset (two at one offset are refused below); a subject's discriminants past
    // the ones it keeps are 0 (one form: rule 25). Slots by (part, offset).
    e.traps.sort_unstable_by_key(|t| t.at);
    for trap in e.traps.iter_mut() {
        if let Some(subject) = trap.subject.as_mut() {
            for (index, d) in (0u32..).zip(subject.discriminants.iter_mut()) {
                if index >= subject.count {
                    *d = 0;
                }
            }
        }
    }
    e.position_slots.sort_unstable_by_key(|s| (s.part, s.at));
    // Names by symbol, each once, the text rebuilt in that order; a name no outside target uses
    // is dropped (the check below refuses an outside target with none).
    let mut names = LinearGuard::new(replace_linear(&mut e.names, cap::Vec::new()), move |v| v.drop_with(alloc));
    let text = LinearGuard::new(replace_linear(&mut e.text, cap::Vec::new()), move |v| v.drop_with(alloc));
    names.sort_unstable_by_key(|n| n.0);
    for group in names.chunk_by(|a, b| a.0 == b.0) {
        let Some((&(symbol, start, len), others)) = group.split_first() else { continue };
        let used = e.targets.binary_search(&Target { space: Space::Outside, symbol }).is_ok()
            || e.targets.binary_search(&Target { space: Space::WeakOutside, symbol }).is_ok();
        if !used {
            continue;
        }
        let name = |at: u32, len: u32| super::text_bytes(&text, at, len).ok_or(FormError::NameText { symbol });
        let bytes = name(start, len)?;
        for &(_, other, size) in others {
            if (other, size) != (start, len) && name(other, size)? != bytes {
                return Err(FormError::NameText { symbol });
            }
        }
        let (at, len) = declared::text_range(e.text.len(), bytes.len())?;
        e.text.extend_from_slice(bytes);
        e.names.push((symbol, at, len));
    }
    drop(names);
    // The declared rows by symbol, equal rows merged, their names after the C names.
    declared::seal_rows(&mut e, &text)?;
    drop(text);
    let unwind_word = match e.unwind_frame {
        Some(frame) => frame.word().map_err(FormError::Unwind)?,
        None => 0,
    };
    // Store the canonical counts after merging targets and rebuilding names.
    counts[TARGETS] = section_count(TARGETS, e.targets.len())?;
    counts[NAMES] = section_count(NAMES, e.names.len())?;
    counts[DECLARED] = section_count(DECLARED, e.declared.len())?;
    counts[TEXT] = section_count(TEXT, e.text.len())?;
    check(&Mem(&e))?;
    Ok(Sealed { record: e, unwind_word, counts })
}

/// Owned encoding. Only the allocator, independent of the input record, must stay live.
pub struct RecordBytes<'a>(cap::Vec<u8>, Alloc<'a>);

impl RecordBytes<'_> {
    /// Transfer the buffer to an owner that will release it with the original allocator.
    pub fn into_vec(mut self) -> cap::Vec<u8> {
        replace_linear(&mut self.0, cap::Vec::new())
    }

    /// Borrow the complete encoded record, including its digest.
    pub fn as_slice(&self) -> &[u8] {
        self.0.as_slice()
    }

    pub fn as_mut_slice(&mut self) -> &mut [u8] {
        self.0.as_mut_slice()
    }
}

impl Drop for RecordBytes<'_> {
    fn drop(&mut self) {
        with alloc = self.1 { self.0.clear_and_free(); }
    }
}

/// Encode directly into a fresh buffer whose guard releases it through the same allocator.
pub fn encoded<'a>(s: &Sealed<'_>, alloc: Alloc<'a>) -> RecordBytes<'a> {
    let mut out = RecordBytes(cap::Vec::new(), alloc);
    encode(s, &mut out);
    out
}

/// Append-only record output. The slice must expose the full buffer so the digest
/// can cover exactly the bytes appended by this call.
pub trait RecordSink {
    fn as_slice(&self) -> &[u8];
    fn extend_from_slice(&mut self, bytes: &[u8]);
    fn push(&mut self, byte: u8);
}

impl<T> RecordSink for T
where
    T: core::ops::Index<core::ops::RangeFull, Output = [u8]> + for<'b> Extend<&'b u8>,
{
    fn as_slice(&self) -> &[u8] {
        &self[..]
    }
    fn extend_from_slice(&mut self, bytes: &[u8]) {
        self.extend(bytes);
    }
    fn push(&mut self, byte: u8) {
        self.extend(core::slice::from_ref(&byte));
    }
}

impl RecordSink for RecordBytes<'_> {
    fn as_slice(&self) -> &[u8] {
        RecordBytes::as_slice(self)
    }
    fn extend_from_slice(&mut self, bytes: &[u8]) {
        with alloc = self.1 { self.0.extend_from_slice(bytes) }
    }
    fn push(&mut self, byte: u8) {
        with alloc = self.1 { self.0.push(byte) }
    }
}

/// `s`'s bytes, appended to `out` (the module's documentation says the layout). Equal sealed
/// records write equal bytes.
pub fn encode(s: &Sealed<'_>, out: &mut impl RecordSink) {
    let r = &s.record;
    let start = out.as_slice().len();
    out.extend_from_slice(&MAGIC);
    put32(out, r.frame);
    put32(out, s.unwind_word);
    for count in s.counts {
        put32(out, count);
    }
    // The flags, the alignments' word, the reserved word.
    put32(out, if s.is_x86_64() { FLAG_X86_64 } else { 0 });
    out.extend_from_slice(&[r.code_align, r.relro_align, 0, 0]);
    put32(out, 0);
    out.extend_from_slice(&r.code);
    pad8(out, start);
    out.extend_from_slice(&r.relro);
    pad8(out, start);
    for t in r.targets.iter() {
        out.push(t.space.wire_byte());
        out.extend_from_slice(&[0; 7]);
        out.extend_from_slice(&t.symbol.0);
    }
    for x in r.relocs.iter() {
        let (kind, scale) = kind_byte(x.kind);
        put32(out, x.at);
        out.extend_from_slice(&[u8::from(x.in_relro), kind, scale, 0]);
        put32(out, x.target);
        put32(out, 0);
        out.extend_from_slice(&x.addend.to_le_bytes());
    }
    for w in r.words.iter() {
        put32(out, w.at);
        put32(out, w.target);
        out.extend_from_slice(&w.addend.to_le_bytes());
    }
    for p in r.pads.iter() {
        for v in [p.start, p.len, p.landing, p.action] {
            put32(out, v);
        }
    }
    for row in r.unwind.iter() {
        for v in [row.start, row.len, row.landing, row.action.code()] {
            put32(out, v);
        }
    }
    for h in r.loops.iter() {
        for v in [h.at, h.first, h.count] {
            put32(out, v);
        }
    }
    pad8(out, start);
    for l in r.live.iter() {
        let (tag, reg, offset) = match l.place {
            Place::Cell { sp_offset } => (0u8, 0u8, sp_offset),
            Place::Reg(reg) => (1, reg.0, 0),
            Place::Slot { sp_offset } => (2, 0, sp_offset),
        };
        put32(out, l.value);
        out.extend_from_slice(&[tag, reg, 0, 0]);
        put32(out, offset);
    }
    pad8(out, start);
    for p in r.polls.iter() {
        put32(out, p.at);
        put32(out, p.header);
    }
    for fr in r.frames.iter() {
        for v in [fr.parent, fr.call_lo, fr.call_hi, 0] {
            put32(out, v);
        }
        out.extend_from_slice(&fr.instance.0);
    }
    for p in r.positions.iter() {
        for v in [p.at, p.frame, p.span_lo, p.span_hi] {
            put32(out, v);
        }
    }
    for read in r.reads.iter() {
        out.extend_from_slice(&read.fact);
        out.extend_from_slice(&read.digest);
    }
    for &(symbol, at, len) in r.names.iter() {
        out.extend_from_slice(&symbol.0);
        put32(out, at);
        put32(out, len);
    }
    for row in r.declared.iter() {
        declared::put_row(out, row);
    }
    for t in r.traps.iter() {
        put_trap(out, t);
    }
    // The subjects, one per trap row that has one, in the rows' order (by offset).
    for t in r.traps.iter() {
        let Some(subject) = t.subject else { continue };
        put32(out, t.at);
        put32(out, subject.count);
        out.extend_from_slice(&subject.item.to_le_bytes());
        for d in subject.discriminants {
            out.extend_from_slice(&d.to_le_bytes());
        }
    }
    for s in r.position_slots.iter() {
        out.extend_from_slice(&s.item.to_le_bytes());
        put32(out, s.site);
        put32(out, s.at);
        out.push(position_part_byte(s.part));
        out.push(position_field_byte(s.field));
        out.extend_from_slice(&[0; 6]);
    }
    out.extend_from_slice(&r.text);
    pad8(out, start);
    let sum = digest(&out.as_slice()[start..]);
    out.extend_from_slice(&sum);
}

/// How many trap rows have a subject: the subjects section's rows.
fn subjects_of(traps: &[TrapRow]) -> usize {
    traps.iter().filter(|t| t.subject.is_some()).count()
}

/// A trap row (32): `at: u32`, kind `u8`, held tag `u8` (0 unknown, 1 a register, 2 a stack
/// slot), held register `u8`, 0 `u8`, `site: u32` ([`NO_SITE`] for none), held stack offset
/// `u32`, `item: u128` (0 for none).
fn put_trap(out: &mut impl RecordSink, t: &TrapRow) {
    let (tag, reg, offset) = match t.held {
        Held::Unknown => (0u8, 0u8, 0u32),
        Held::Reg(reg) => (1, reg, 0),
        Held::Stack(offset) => (2, 0, offset),
    };
    put32(out, t.at);
    out.extend_from_slice(&[t.kind.wire_byte(), tag, reg, 0]);
    let (item, site) = t.site.unwrap_or((0, NO_SITE));
    put32(out, site);
    put32(out, offset);
    out.extend_from_slice(&item.to_le_bytes());
}

/// Whether a trap row's bytes are of the one form [`put_trap`] writes: a known kind and held
/// tag, the zero byte, the register only under tag 1, the offset only under tag 2, the item 0
/// where the site is none. [`FormError::Tag`] reports the first wrong byte.
fn check_trap_bytes(b: &[u8], row: usize) -> Result<(), FormError> {
    let [kind, tag, reg, zero] = try_field::<4>(b, 4)?;
    if TrapKind::from_wire_byte(kind).is_none() {
        return Err(tag_error(TRAPS, row, kind));
    }
    if tag > 2 {
        return Err(tag_error(TRAPS, row, tag));
    }
    if zero != 0 || (tag != 1 && reg != 0) {
        return Err(tag_error(TRAPS, row, if zero != 0 { zero } else { reg }));
    }
    if tag != 2 {
        if let Some(byte) = try_field::<4>(b, 12)?.into_iter().find(|&x| x != 0) {
            return Err(tag_error(TRAPS, row, byte));
        }
    }
    if try_get32(b, 8)? == NO_SITE {
        if let Some(byte) = try_field::<16>(b, 16)?.into_iter().find(|&x| x != 0) {
            return Err(tag_error(TRAPS, row, byte));
        }
    }
    Ok(())
}

/// A trap row's bytes as the row (its subject `None`: the view adds it).
fn trap_of_bytes(b: &[u8]) -> TrapRow {
    let [kind, tag, reg, _] = get32(b, 4).to_le_bytes();
    let Some(kind) = TrapKind::from_wire_byte(kind) else {
        unreachable!("read checked every trap row's kind byte");
    };
    let held = match tag {
        0 => Held::Unknown,
        1 => Held::Reg(reg),
        _ => Held::Stack(get32(b, 12)),
    };
    let site = match get32(b, 8) {
        NO_SITE => None,
        site => Some((u128::from_le_bytes(bytes16(b, 16)), site)),
    };
    TrapRow { at: get32(b, 0), kind, site, held, subject: None }
}

/// Whether a slot row's bytes are of the one form: a known part and field, six zero bytes.
fn check_slot_bytes(b: &[u8], row: usize) -> Result<(), FormError> {
    let [part, field_tag] = try_field::<2>(b, 24)?;
    if part > 1 {
        return Err(tag_error(SLOTS, row, part));
    }
    if field_tag > 1 {
        return Err(tag_error(SLOTS, row, field_tag));
    }
    match try_field::<6>(b, 26)?.into_iter().find(|&x| x != 0) {
        Some(byte) => Err(tag_error(SLOTS, row, byte)),
        None => Ok(()),
    }
}

fn slot_of_bytes(b: &[u8]) -> PositionRow {
    let [part, field_tag] = field::<2>(b, 24);
    let part = match part {
        0 => PositionPart::Code,
        _ => PositionPart::Relro,
    };
    let field = match field_tag {
        0 => PositionField::Line,
        _ => PositionField::Col,
    };
    PositionRow { part, at: get32(b, 20), item: u128::from_le_bytes(bytes16(b, 0)), site: get32(b, 16), field }
}

/// The closing digest of a record's bytes before it.
fn digest(bytes: &[u8]) -> [u8; DIGEST] {
    let mut h = Hasher::new(DIGEST_DOMAIN);
    h.update(bytes);
    h.finish().0
}

/// The number of a `bzcodeNN` head; `None` for bytes that are no code record's head.
fn form_number(head: &[u8]) -> Option<u8> {
    let digit = |b: u8| b.checked_sub(b'0').filter(|d| *d < 10);
    match head {
        [b'b', b'z', b'c', b'o', b'd', b'e', tens, ones] => digit(*tens)?.checked_mul(10)?.checked_add(digit(*ones)?),
        _ => None,
    }
}

fn put32(out: &mut impl RecordSink, v: u32) {
    out.extend_from_slice(&v.to_le_bytes());
}

fn pad8(out: &mut impl RecordSink, start: usize) {
    while out.as_slice().len() % 8 != start % 8 {
        out.push(0);
    }
}

fn up8(n: u64) -> Option<u64> {
    Some(n.checked_add(7)? & !7)
}

fn try_field<const N: usize>(b: &[u8], at: usize) -> Result<[u8; N], FormError> {
    b.get(at..).and_then(|tail| tail.first_chunk::<N>()).copied().ok_or_else(|| short_field(b, at, N))
}

fn short_field(b: &[u8], at: usize, width: usize) -> FormError {
    if let Some(end) = at.checked_add(width) {
        if let (Ok(need), Ok(have)) = (u64::try_from(end), u64::try_from(b.len())) {
            return FormError::Length { need, have };
        }
    }
    FormError::TooLarge { what: "record" }
}

fn try_get32(b: &[u8], at: usize) -> Result<u32, FormError> {
    try_field(b, at).map(u32::from_le_bytes)
}

// Only used with the fixed header or a complete row of the declared width.
// All field offsets are layout constants, independent of wire values.
fn field<const N: usize>(b: &[u8], at: usize) -> [u8; N] {
    match try_field(b, at) {
        Ok(bytes) => bytes,
        Err(error) => unreachable!("field exceeds fixed record layout: {error:?}"),
    }
}

pub(super) fn get32(b: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(field(b, at))
}

fn get64(b: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(field(b, at))
}

pub(super) fn bytes32(b: &[u8], at: usize) -> [u8; 32] {
    field(b, at)
}

pub(super) fn bytes16(b: &[u8], at: usize) -> [u8; 16] {
    field(b, at)
}

/// A kind's byte and its scale byte.
pub(super) fn kind_byte(kind: RelocKind) -> (u8, u8) {
    match kind {
        RelocKind::Page21 => (0, 0),
        RelocKind::PageOff12 { scale } => (1, scale),
        RelocKind::Branch26 => (2, 0),
        RelocKind::GotPage21 => (3, 0),
        RelocKind::GotPageOff12 => (4, 0),
        RelocKind::Abs64 => (5, 0),
        RelocKind::Pc32 => (6, 0),
        RelocKind::GotPc32 => (7, 0),
    }
}

/// The kind a kind byte and scale byte name; `None` for a byte no kind has or a scale on a kind
/// that has none.
fn kind_of(kind: u8, scale: u8) -> Option<RelocKind> {
    let kind = match kind {
        0 => RelocKind::Page21,
        1 => return Some(RelocKind::PageOff12 { scale }),
        2 => RelocKind::Branch26,
        3 => RelocKind::GotPage21,
        4 => RelocKind::GotPageOff12,
        5 => RelocKind::Abs64,
        6 => RelocKind::Pc32,
        7 => RelocKind::GotPc32,
        _ => return None,
    };
    (scale == 0).then_some(kind)
}

const fn position_part_byte(part: PositionPart) -> u8 {
    match part {
        PositionPart::Code => 0,
        PositionPart::Relro => 1,
    }
}

const fn position_field_byte(field: PositionField) -> u8 {
    match field {
        PositionField::Line => 0,
        PositionField::Col => 1,
    }
}

/// The bytes a relocation's kind completes.
pub(super) fn field_len(kind: RelocKind) -> u32 {
    match kind {
        RelocKind::Abs64 => 8,
        RelocKind::Page21 | RelocKind::PageOff12 { .. } | RelocKind::Branch26
        | RelocKind::GotPage21 | RelocKind::GotPageOff12 | RelocKind::Pc32 | RelocKind::GotPc32 => 4,
    }
}

/// Whether the kind completes an import word (a GOT entry) rather than an address.
pub(super) fn is_import(kind: RelocKind) -> bool {
    matches!(kind, RelocKind::GotPage21 | RelocKind::GotPageOff12 | RelocKind::GotPc32)
}

/// An encoded record read in place ([`read`]): every tag and every rule checked once, so the
/// accessors only need to check caller-supplied indices. Indexed accessors panic
/// if the index is outside the corresponding section's row count.
#[derive(Clone, Copy)]
pub struct RecordView<'b> {
    bytes: &'b [u8],
    frame: u32,
    unwind_frame: Option<Frame>,
    flags: u32,
    code_align: u8,
    relro_align: u8,
    /// Each section's used bytes (the byte sections without their padding).
    parts: [&'b [u8]; SECTIONS],
}

/// A store admission proof. The store and this crate are siblings. The adapter
/// lives at their common caller (see `blaze_cas::admit_code_extent!`).
///
/// # Safety
/// Return exactly the immutable code record authenticated by the store. In
/// particular a detached digest paired with caller-supplied bytes is insufficient.
/// The mapping must remain immutable for all of `'a`. The outer proof replaces
/// only the digest check. The tier independently validates every row before use.
// SAFETY: a safe downstream implementation could authenticate arbitrary machine
// code. Only the adapter holding the store's opaque code extent may attest to it.
pub unsafe trait AuthenticatedCode<'a> {
    fn into_bytes(self) -> &'a [u8];
}

/// A specific immutable record whose row tags and cross-references have also
/// been checked. An extent digest alone cannot establish those invariants.
#[derive(Clone, Copy)]
pub struct VerifiedRecordBytes<'a>(&'a [u8]);

impl<'a> VerifiedRecordBytes<'a> {
    pub fn bytes(self) -> &'a [u8] {
        self.0
    }
}

#[cfg(test)]
mod verified_tests {
    use crate::tests::must_ok;
    use super::super::form_tests::every;
    use super::{
        ALIGNS_AT, AuthenticatedCode, CODE, DIGEST, FLAGS_AT, FORM_NUMBER, FRAMES, FormError, HEAD, LIVE,
        MAGIC, RELOCS, RELRO, RESERVED_AT, RecordBytes, SECTIONS, TARGETS, VerifiedRecordBytes, admit_record, digest,
        encoded, get32, read, read_preverified, seal, up8,
    };

    struct Admitted<'a>(&'a [u8]);

    // SAFETY: the simulated store only lends the exact fixture covered by its
    // independent extent digest. The inner trailer may deliberately be stale.
    unsafe impl<'a> AuthenticatedCode<'a> for Admitted<'a> {
        fn into_bytes(self) -> &'a [u8] { self.0 }
    }

    fn fixture() -> RecordBytes<'static> {
        let alloc = blaze_own::testing::heap().alloc();
        encoded(&must_ok(seal(every(alloc))), alloc)
    }

    #[test]
    fn target_and_trap_rows_use_canonical_wire_tags() {
        let alloc = blaze_own::testing::heap().alloc();
        let sealed = must_ok(seal(every(alloc)));
        let bytes = encoded(&sealed, alloc);
        let view = must_ok(read(bytes.as_slice()));
        for (i, target) in sealed.record().targets.iter().enumerate() {
            assert_eq!(view.row_of(TARGETS, i)[0], target.space.wire_byte());
            assert_eq!(view.target(i).space, target.space);
        }
        for (i, trap) in sealed.record().traps.iter().enumerate() {
            assert_eq!(view.row_of(super::TRAPS, i)[4], trap.kind.wire_byte());
            assert_eq!(view.trap(i).map(|row| row.kind), Some(trap.kind));
        }
    }

    #[test]
    fn padding_rejects_an_unrepresentable_end() {
        assert_eq!(up8(0), Some(0));
        assert_eq!(up8(1), Some(8));
        assert_eq!(up8(u64::MAX - 7), Some(u64::MAX - 7));
        assert_eq!(up8(u64::MAX - 6), None);
    }

    #[test]
    #[should_panic(expected = "record row index out of bounds")]
    fn oversized_target_index_cannot_alias_row_zero() {
        let bytes = fixture();
        // Multiplying this index by the target stride (40) would wrap to zero.
        let _ = must_ok(read(bytes.as_slice())).target(usize::MAX / 8 + 1);
    }

    #[test]
    #[should_panic(expected = "live range out of bounds")]
    fn forged_header_cannot_extend_past_the_live_list() {
        let bytes = fixture();
        let view = must_ok(read(bytes.as_slice()));
        let _ = view.live_of(super::LoopHeader { at: 0, first: u32::MAX, count: 1 });
    }

    #[test]
    fn authenticated_code_skips_the_inner_digest_but_checks_tags_once() {
        use blaze_ids::extent::{ExtentKind, ExtentRef, STORE_EXTENT_ALIGNMENT};

        let mut bytes = fixture();
        let full = must_ok(read(bytes.as_slice()));
        let warm = must_ok(read_preverified(full.verified_bytes()));
        assert!(core::ptr::eq(full.bytes(), warm.bytes()));
        assert_eq!(full.parts, warm.parts);
        assert_eq!(full.frame, warm.frame);
        assert_eq!(full.unwind_frame, warm.unwind_frame);
        assert_eq!(full.flags, warm.flags);
        assert_eq!(full.code_align(), warm.code_align());
        assert_eq!(full.relro_align(), warm.relro_align());

        let padded = |len: usize| {
            let Some(size) = up8(must_ok(u64::try_from(len))) else {
                panic!("fixture padding overflow");
            };
            must_ok(usize::try_from(size))
        };
        let targets_at = HEAD + padded(full.code().len()) + padded(full.relro().len());
        bytes.as_mut_slice()[HEAD] ^= 1;
        assert_eq!(read(bytes.as_slice()).err(), Some(FormError::Digest));
        let extent = ExtentRef::new(ExtentKind::ReadOnly, STORE_EXTENT_ALIGNMENT, bytes.as_slice());
        assert!(extent.matches_bytes(bytes.as_slice()));
        let proof = must_ok(admit_record(Admitted(bytes.as_slice())));
        let reopened = must_ok(read_preverified(proof));
        assert_eq!(reopened.code()[0], bytes.as_slice()[HEAD]);
        assert_eq!(read(bytes.as_slice()).err(), Some(FormError::Digest));

        bytes.as_mut_slice()[targets_at] = 255;
        let extent = ExtentRef::new(ExtentKind::ReadOnly, STORE_EXTENT_ALIGNMENT, bytes.as_slice());
        assert!(extent.matches_bytes(bytes.as_slice()));
        assert!(matches!(admit_record(Admitted(bytes.as_slice())), Err(FormError::Tag { row: 0, byte: 255, .. })));

        // A correct inner digest must not bypass validation on the untrusted path either.
        let body = bytes.as_slice().len() - DIGEST;
        let sum = digest(&bytes.as_slice()[..body]);
        bytes.as_mut_slice()[body..].copy_from_slice(&sum);
        assert!(matches!(read(bytes.as_slice()), Err(FormError::Tag { row: 0, byte: 255, .. })));
    }

    #[test]
    fn untrusted_reader_refuses_noncanonical_bytes_even_with_a_matching_digest() {
        let mut bytes = fixture();
        let view = must_ok(read(bytes.as_slice()));
        let mut start = [0usize; SECTIONS];
        let mut at = HEAD;
        for (section, part) in view.parts.iter().enumerate() {
            start[section] = at;
            at = (at + part.len() + 7) & !7;
        }
        let padding = start[CODE] + view.code().len();
        assert!(padding < start[RELRO], "fixture must have padding after code");
        let raw = bytes.as_mut_slice();
        let body = raw.len() - DIGEST;
        for offset in [padding, start[TARGETS] + 1, start[RELOCS] + 7, start[RELOCS] + 12, start[LIVE] + 6, start[FRAMES] + 12] {
            assert_eq!(raw[offset], 0);
            raw[offset] = 1;
            let sum = digest(&raw[..body]);
            raw[body..].copy_from_slice(&sum);
            assert!(matches!(read(raw), Err(FormError::Tag { byte: 1, .. })));
            raw[offset] = 0;
        }
    }

    #[test]
    fn warm_reader_checks_unwind_flags_alignments_and_reserved_bytes() {
        let mut bytes = fixture();
        let raw = bytes.as_mut_slice();
        for at in [15, FLAGS_AT, ALIGNS_AT, ALIGNS_AT + 1, ALIGNS_AT + 2, ALIGNS_AT + 3, RESERVED_AT] {
            let saved = raw[at];
            raw[at] = 255;
            assert!(read_preverified(VerifiedRecordBytes(raw)).is_err());
            raw[at] = saved;
        }
    }

    #[test]
    fn even_a_planted_proof_cannot_bypass_the_directory() {
        let mut bytes = fixture();
        for end in 0..bytes.as_slice().len() {
            let planted = VerifiedRecordBytes(&bytes.as_slice()[..end]);
            assert!(matches!(read_preverified(planted), Err(FormError::Length { .. })));
        }
        let raw = bytes.as_mut_slice();
        raw[0] = 0;
        assert_eq!(read_preverified(VerifiedRecordBytes(raw)).err(), Some(FormError::Magic));
        raw[..8].copy_from_slice(b"bzcode09");
        assert_eq!(read_preverified(VerifiedRecordBytes(raw)).err(),
            Some(FormError::OtherForm { found: 9, reads: FORM_NUMBER }));
        raw[..8].copy_from_slice(&MAGIC);
        for section in 0..SECTIONS {
            let at = 16 + 4 * section;
            let count = get32(raw, at);
            raw[at..at + 4].copy_from_slice(&u32::MAX.to_le_bytes());
            assert!(matches!(read_preverified(VerifiedRecordBytes(raw)), Err(FormError::Length { .. })));
            raw[at..at + 4].copy_from_slice(&count.to_le_bytes());
        }
    }
}

/// Validate the record format once on admission from authenticated storage.
/// The enclosing extent covers the whole record, including its trailing digest.
pub fn admit_record<'a>(proof: impl AuthenticatedCode<'a>) -> Result<VerifiedRecordBytes<'a>, FormError> {
    let view = layout(prefix(proof.into_bytes())?)?;
    validate_rows(&view)?;
    Ok(view.verified_bytes())
}

/// Reopen a validated immutable record. Only the fixed directory is visited.
pub fn read_preverified(proof: VerifiedRecordBytes<'_>) -> Result<RecordView<'_>, FormError> {
    let view = layout(prefix(proof.bytes())?)?;
    check_alignments(view.code_align, view.relro_align)?;
    Ok(view)
}

/// Reads exactly one untrusted record. Check the digest before interpreting any
/// counts or rows, retaining the wire reader's error precedence.
pub fn read(bytes: &[u8]) -> Result<RecordView<'_>, FormError> {
    let bytes = prefix(bytes)?;
    let (body, trailer) = bytes.split_last_chunk::<DIGEST>().ok_or(FormError::Digest)?;
    if digest(body).as_slice() != trailer {
        return Err(FormError::Digest);
    }
    let view = layout(bytes)?;
    validate_rows(&view)?;
    Ok(view)
}

fn prefix(bytes: &[u8]) -> Result<&[u8], FormError> {
    let least = Cast::<usize, u64>::widen(HEAD + DIGEST);
    let have = Cast::<usize, u64>::widen(bytes.len());
    let head = bytes.get(..MAGIC.len()).ok_or(FormError::Length { need: least, have })?;
    if head != MAGIC.as_slice() {
        return Err(match form_number(head) {
            Some(found) => FormError::OtherForm { found, reads: FORM_NUMBER },
            None => FormError::Magic,
        });
    }
    if have < least {
        return Err(FormError::Length { need: least, have });
    }
    Ok(bytes)
}

// All callers have checked the fixed prefix and trailer. The largest possible
// sum of the 19 padded u32 counts times their fixed strides fits in u64.
fn layout(bytes: &[u8]) -> Result<RecordView<'_>, FormError> {
    let oversized = FormError::TooLarge { what: "record" };
    let have = Cast::<usize, u64>::widen(bytes.len());
    let frame = try_get32(bytes, 8)?;
    let unwind_frame = Frame::of_word(try_get32(bytes, 12)?).map_err(FormError::Unwind)?;
    let flags = try_get32(bytes, FLAGS_AT)?;
    if flags & !FLAG_X86_64 != 0 {
        return Err(FormError::Flags { flags });
    }
    // The alignments' word: code, relro, two zero bytes.
    let aligns = try_get32(bytes, ALIGNS_AT)?;
    let [code_align, relro_align, _, _] = aligns.to_le_bytes();
    let after_aligns = aligns & 0xFFFF_0000;
    if after_aligns != 0 {
        return Err(FormError::Reserved { word: after_aligns });
    }
    let reserved = try_get32(bytes, RESERVED_AT)?;
    if reserved != 0 {
        return Err(FormError::Reserved { word: reserved });
    }
    let mut spans = [(0u64, 0u64); SECTIONS];
    let mut at = Cast::<usize, u64>::widen(HEAD);
    for (i, ((span, width), what)) in spans.iter_mut().zip(ROW).zip(SECTION_NAME).enumerate() {
        let error = FormError::TooLarge { what };
        let count = u64::from(try_get32(bytes, 16usize.strict_add(i.strict_mul(4)))?);
        let stride = Cast::<usize, u64>::widen(width);
        let used = count.checked_mul(stride).ok_or(error)?;
        let end = at.checked_add(used).ok_or(error)?;
        *span = (at, end);
        at = up8(end).ok_or(error)?;
    }
    let trailer = Cast::<usize, u64>::widen(DIGEST);
    let need = at.checked_add(trailer).ok_or(oversized)?;
    if need != have {
        return Err(FormError::Length { need, have });
    }
    let mut parts: [&[u8]; SECTIONS] = [&[]; SECTIONS];
    for (part, (start, end)) in parts.iter_mut().zip(spans) {
        let error = FormError::Length { need, have };
        let start = usize::try_from(start).map_err(|_| error)?;
        let end = usize::try_from(end).map_err(|_| error)?;
        *part = bytes.get(start..end).ok_or(error)?;
    }
    let view = RecordView { bytes, frame, unwind_frame, flags, code_align, relro_align, parts };
    super::checked_target_count(view.targets())?;
    Ok(view)
}

fn tag_error(section: usize, row: usize, byte: u8) -> FormError {
    match u32::try_from(row) {
        Ok(row) => FormError::Tag { section: section_name(section), row, byte },
        Err(_) => FormError::TooLarge { what: section_name(section) },
    }
}

fn validate_rows(view: &RecordView<'_>) -> Result<(), FormError> {
    let parts = &view.parts;
    // The writer zeroes unused fields and inter-section padding. Check them
    // once at admission, keeping warm opens independent of body pages.
    let zeros = |section: usize, row: usize, bytes: &[u8]| {
        for &byte in bytes {
            if byte != 0 {
                return Err(tag_error(section, row, byte));
            }
        }
        Ok(())
    };
    let mut at = HEAD;
    for (section, part) in parts.iter().enumerate() {
        let error = FormError::TooLarge { what: section_name(section) };
        let end = at.checked_add(part.len()).ok_or(error)?;
        at = end.checked_add(7).ok_or(error)? & !7;
        zeros(section, view.rows_of(section), view.bytes.get(end..at).ok_or(error)?)?;
    }
    for row in 0..view.rows_of(TARGETS) {
        let b = view.try_row_of(TARGETS, row)?;
        let [space] = try_field::<1>(b, 0)?;
        if Space::from_wire_byte(space).is_none() {
            return Err(tag_error(TARGETS, row, space));
        }
        zeros(TARGETS, row, &try_field::<7>(b, 1)?)?;
    }
    for row in 0..view.rows_of(RELOCS) {
        let b = view.try_row_of(RELOCS, row)?;
        let [part, kind, scale, pad] = try_field::<4>(b, 4)?;
        if part > 1 {
            return Err(tag_error(RELOCS, row, part));
        }
        if kind_of(kind, scale).is_none() {
            return Err(tag_error(RELOCS, row, kind));
        }
        zeros(RELOCS, row, &[pad])?;
        zeros(RELOCS, row, &try_field::<4>(b, 12)?)?;
    }
    for row in 0..view.rows_of(ROWS) {
        let code = try_get32(view.try_row_of(ROWS, row)?, 12)?;
        if Action::of_code(code).is_none() {
            return Err(tag_error(ROWS, row, code.min(255).to_le_bytes()[0]));
        }
    }
    for row in 0..view.rows_of(LIVE) {
        let b = view.try_row_of(LIVE, row)?;
        let [place] = try_field::<1>(b, 4)?;
        match place {
            0 | 2 => zeros(LIVE, row, &try_field::<3>(b, 5)?)?,
            1 => zeros(LIVE, row, &try_field::<6>(b, 6)?)?,
            byte => return Err(tag_error(LIVE, row, byte)),
        }
    }
    for row in 0..view.rows_of(FRAMES) {
        zeros(FRAMES, row, &try_field::<4>(view.try_row_of(FRAMES, row)?, 12)?)?;
    }
    for row in 0..view.rows_of(DECLARED) {
        if let Err(byte) = declared::check_row_bytes(view.try_row_of(DECLARED, row)?) {
            return Err(tag_error(DECLARED, row, byte));
        }
    }
    for row in 0..view.rows_of(TRAPS) {
        check_trap_bytes(view.try_row_of(TRAPS, row)?, row)?;
    }
    for row in 0..view.rows_of(SLOTS) {
        check_slot_bytes(view.try_row_of(SLOTS, row)?, row)?;
    }
    // Each subject row after the one before it and at a trap row's offset, so the view's
    // `trap` finds a row's subject by halving and none is left over. The trap rows' order is
    // `check`'s; a subject row is searched among them only after it held.
    for row in 0..view.rows_of(SUBJECTS) {
        let at = try_get32(view.try_row_of(SUBJECTS, row)?, 0)?;
        if row > 0 && try_get32(view.try_row_of(SUBJECTS, row - 1)?, 0)? >= at {
            return Err(FormError::SubjectRow { row: section_count(SUBJECTS, row)? });
        }
    }
    check(view)?;
    for row in 0..view.rows_of(SUBJECTS) {
        let at = try_get32(view.try_row_of(SUBJECTS, row)?, 0)?;
        if search(view.traps(), |i| get32(view.row_of(TRAPS, i), 0), &at).is_none() {
            return Err(FormError::SubjectRow { row: section_count(SUBJECTS, row)? });
        }
    }
    Ok(())
}

impl<'b> RecordView<'b> {
    pub fn verified_bytes(&self) -> VerifiedRecordBytes<'b> {
        VerifiedRecordBytes(self.bytes)
    }

    /// The whole encoding: equal records are equal bytes.
    pub fn bytes(&self) -> &'b [u8] {
        self.bytes
    }

    /// The frame's size in bytes below the frame record.
    pub fn frame(&self) -> u32 {
        self.frame
    }

    pub fn unwind_frame(&self) -> Option<Frame> {
        self.unwind_frame
    }

    /// Whether this record carries [`FLAG_X86_64`] (variable-length x86-64 instructions).
    pub fn is_x86_64(&self) -> bool {
        self.flags & FLAG_X86_64 != 0
    }

    pub fn code(&self) -> &'b [u8] {
        self.parts[CODE]
    }

    pub fn relro(&self) -> &'b [u8] {
        self.parts[RELRO]
    }

    fn section(&self, section: usize) -> Result<(&'b [u8], core::num::NonZeroUsize), FormError> {
        let error = FormError::TooLarge { what: section_name(section) };
        let part = self.parts.get(section).copied().ok_or(error)?;
        let width = ROW.get(section).copied().and_then(core::num::NonZeroUsize::new).ok_or(error)?;
        Ok((part, width))
    }

    fn rows_of(&self, section: usize) -> usize {
        // Only section constants and indices from iterating the directory reach here.
        match self.section(section) {
            Ok((part, width)) => part.len() / width,
            Err(error) => unreachable!("invalid record section: {error:?}"),
        }
    }

    fn try_row_of(&self, section: usize, i: usize) -> Result<&'b [u8], FormError> {
        let (part, width) = self.section(section)?;
        let width = width.get();
        let start = i.checked_mul(width).ok_or(FormError::TooLarge { what: section_name(section) })?;
        part.get(start..).and_then(|tail| tail.get(..width)).ok_or_else(|| short_field(part, start, width))
    }

    fn row_of(&self, section: usize, i: usize) -> &'b [u8] {
        match self.try_row_of(section, i) {
            Ok(row) => row,
            Err(error) => panic!("record row index out of bounds: {error:?}"),
        }
    }

    pub fn targets(&self) -> usize {
        self.rows_of(TARGETS)
    }

    pub fn target(&self, i: usize) -> Target {
        let b = self.row_of(TARGETS, i);
        let [space] = field::<1>(b, 0);
        let Some(space) = Space::from_wire_byte(space) else {
            unreachable!("read checked every target's space byte");
        };
        Target { space, symbol: Symbol(bytes32(b, 8)) }
    }

    pub fn relocs(&self) -> usize {
        self.rows_of(RELOCS)
    }

    pub fn reloc(&self, i: usize) -> Reloc {
        let b = self.row_of(RELOCS, i);
        let [part, kind, scale, _] = get32(b, 4).to_le_bytes();
        let Some(kind) = kind_of(kind, scale) else {
            unreachable!("read checked every relocation's kind and scale bytes");
        };
        Reloc { at: get32(b, 0), in_relro: part == 1, kind, target: get32(b, 8), addend: i64::from_le_bytes(field(b, 16)) }
    }

    pub fn words(&self) -> usize {
        self.rows_of(WORDS)
    }

    pub fn word(&self, i: usize) -> Word {
        let b = self.row_of(WORDS, i);
        Word { at: get32(b, 0), target: get32(b, 4), addend: i64::from_le_bytes(field(b, 8)) }
    }

    pub fn pads(&self) -> usize {
        self.rows_of(PADS)
    }

    pub fn pad(&self, i: usize) -> Pad {
        let b = self.row_of(PADS, i);
        Pad { start: get32(b, 0), len: get32(b, 4), landing: get32(b, 8), action: get32(b, 12) }
    }

    pub fn unwind_rows(&self) -> usize {
        self.rows_of(ROWS)
    }

    pub fn unwind_row(&self, i: usize) -> Row {
        let b = self.row_of(ROWS, i);
        let Some(action) = Action::of_code(get32(b, 12)) else {
            unreachable!("read checked every unwind row's action");
        };
        Row { start: get32(b, 0), len: get32(b, 4), landing: get32(b, 8), action }
    }

    pub fn loops(&self) -> usize {
        self.rows_of(LOOPS)
    }

    pub fn loop_header(&self, i: usize) -> LoopHeader {
        let b = self.row_of(LOOPS, i);
        LoopHeader { at: get32(b, 0), first: get32(b, 4), count: get32(b, 8) }
    }

    pub fn lives(&self) -> usize {
        self.rows_of(LIVE)
    }

    pub fn live(&self, i: usize) -> Live {
        let b = self.row_of(LIVE, i);
        let [place, reg] = field::<2>(b, 4);
        let place = match place {
            0 => Place::Cell { sp_offset: get32(b, 8) },
            1 => Place::Reg(Reg(reg)),
            2 => Place::Slot { sp_offset: get32(b, 8) },
            _ => unreachable!("read checked every live value's place byte"),
        };
        Live { value: get32(b, 0), place }
    }

    /// Header `header`'s live values, in place: `live[first..first + count]` as indices.
    ///
    /// # Panics
    /// Panics if the supplied header's range is outside this record's live values.
    pub fn live_of(&self, header: LoopHeader) -> core::ops::Range<usize> {
        match header.live_range(self.lives()) {
            Some(range) => range,
            None => panic!("live range out of bounds"),
        }
    }

    pub fn polls(&self) -> usize {
        self.rows_of(POLLS)
    }

    pub fn poll(&self, i: usize) -> Poll {
        let b = self.row_of(POLLS, i);
        Poll { at: get32(b, 0), header: get32(b, 4) }
    }

    pub fn inline_frames(&self) -> usize {
        self.rows_of(FRAMES)
    }

    pub fn inline_frame(&self, i: usize) -> Option<InlineFrame> {
        (i < self.inline_frames()).then(|| Rows::inline_frame(self, i))
    }

    pub fn positions(&self) -> usize {
        self.rows_of(POSITIONS)
    }

    pub fn position(&self, i: usize) -> Option<Position> {
        (i < self.positions()).then(|| Rows::position_row(self, i))
    }

    pub fn reads(&self) -> usize {
        self.rows_of(READS)
    }

    pub fn read_row(&self, i: usize) -> Option<Read> {
        (i < self.reads()).then(|| Rows::read_row(self, i))
    }

    pub fn names(&self) -> usize {
        self.rows_of(NAMES)
    }

    /// Name `i`: its symbol and its text's start and length in the text.
    pub fn name_row(&self, i: usize) -> Option<(Symbol, u32, u32)> {
        (i < self.names()).then(|| Rows::name_row(self, i))
    }

    /// The name kept for an outside target's symbol, by halving over the sorted names.
    pub fn name(&self, symbol: Symbol) -> Option<&'b str> {
        let i = search(self.names(), |i| Rows::name_row(self, i).0, &symbol)?;
        let (_, at, len) = self.name_row(i)?;
        let bytes = super::text_bytes(self.parts[TEXT], at, len)?;
        match core::str::from_utf8(bytes) {
            Ok(name) => Some(name),
            Err(_) => None,
        }
    }

    /// The count of declared instances (D106: what a walk follows from this record).
    pub fn declared_count(&self) -> usize {
        self.rows_of(DECLARED)
    }

    /// Declared row `i`, its name borrowed from the record's bytes.
    pub fn declared(&self, i: usize) -> Declared<'b> {
        declared::view_of(self.declared_raw(i), self.parts[TEXT])
    }

    /// The declared row of `symbol` (a target's), by halving over the sorted rows.
    pub fn declared_of(&self, symbol: Symbol) -> Option<Declared<'b>> {
        let i = search(self.declared_count(), |i| self.declared_raw(i).symbol, &symbol)?;
        Some(self.declared(i))
    }

    fn declared_raw(&self, i: usize) -> DeclaredRow {
        declared::row_of_bytes(self.row_of(DECLARED, i))
    }

    /// log2 of the alignment the code's first byte must be placed at ([`Emitted::code_align`]).
    pub fn code_align(&self) -> u8 {
        self.code_align
    }

    /// log2 of the alignment the relro part's first byte must be placed at.
    pub fn relro_align(&self) -> u8 {
        self.relro_align
    }

    pub fn traps(&self) -> usize {
        self.rows_of(TRAPS)
    }

    /// Trap row `i` (by offset), with its subject.
    pub fn trap(&self, i: usize) -> Option<TrapRow> {
        (i < self.traps()).then(|| Rows::trap(self, i))
    }

    /// The trap row of the `brk` at code offset `at`, by halving: what a fault at that
    /// instruction ended (blaze-code trap.rs's question of a record).
    pub fn trap_at(&self, at: u32) -> Option<TrapRow> {
        let i = search(self.traps(), |i| get32(self.row_of(TRAPS, i), 0), &at)?;
        self.trap(i)
    }

    /// The count of source-position slots: the placer's `values` hold one `u32` for each.
    pub fn position_slots(&self) -> usize {
        self.rows_of(SLOTS)
    }

    /// Source-position slot `i`, in (part, offset) order: the order of the placer's `values`.
    pub fn position_slot(&self, i: usize) -> PositionRow {
        slot_of_bytes(self.row_of(SLOTS, i))
    }

    /// Zero-copy [`Unwind`] view over this record's unwind frame and rows (AArch64 or x86-64).
    pub fn unwind(&self) -> Result<Unwind<'b>, UnwindError> {
        let code_len = get32(self.bytes, 16 + 4 * CODE);
        from_raw_rows(self.unwind_frame, self.parts[ROWS], code_len, self.is_x86_64())
    }

    /// The record back in memory, in `alloc`: what was sealed, so sealing it again encodes to
    /// these bytes.
    pub fn to_emitted<'a>(&self, alloc: Alloc<'a>) -> Emitted<'a> {
        with alloc = alloc {
            let mut e = Emitted::new_in(alloc);
            e.is_x86_64 = self.is_x86_64();
            e.code.extend_from_slice(self.code());
            e.relro.extend_from_slice(self.relro());
            e.frame = self.frame;
            e.unwind_frame = self.unwind_frame;
            for i in 0..self.targets() {
                e.targets.push(self.target(i));
            }
            for i in 0..self.relocs() {
                e.relocs.push(self.reloc(i));
            }
            for i in 0..self.words() {
                e.words.push(self.word(i));
            }
            for i in 0..self.pads() {
                e.pads.push(self.pad(i));
            }
            for i in 0..self.unwind_rows() {
                e.unwind.push(self.unwind_row(i));
            }
            for i in 0..self.loops() {
                e.loops.push(self.loop_header(i));
            }
            for i in 0..self.lives() {
                e.live.push(self.live(i));
            }
            for i in 0..self.polls() {
                e.polls.push(self.poll(i));
            }
            for i in 0..self.inline_frames() {
                e.frames.push(Rows::inline_frame(self, i));
            }
            for i in 0..self.positions() {
                e.positions.push(self.position_row(i));
            }
            for i in 0..self.reads() {
                e.reads.push(Rows::read_row(self, i));
            }
            for i in 0..self.names() {
                e.names.push(Rows::name_row(self, i));
            }
            for i in 0..self.declared_count() {
                e.declared.push(self.declared_raw(i));
            }
            e.text.extend_from_slice(self.parts[TEXT]);
            e.code_align = self.code_align;
            e.relro_align = self.relro_align;
            for i in 0..self.traps() {
                e.traps.push(Rows::trap(self, i));
            }
            for i in 0..self.position_slots() {
                e.position_slots.push(self.position_slot(i));
            }
            e
        }
    }
}

/// The index of `key` among `n` sorted values `get(0..n)`.
fn search<T: Ord>(n: usize, get: impl Fn(usize) -> T, key: &T) -> Option<usize> {
    let (mut lo, mut hi) = (0usize, n);
    while lo < hi {
        let mid = lo.midpoint(hi);
        match get(mid).cmp(key) {
            core::cmp::Ordering::Less => lo = mid.strict_add(1),
            core::cmp::Ordering::Greater => hi = mid,
            core::cmp::Ordering::Equal => return Some(mid),
        }
    }
    None
}

/// A record's rows as the form's rules read them: a sealed record in memory ([`Mem`]) and an
/// encoded one ([`RecordView`]) are checked by the one [`check`].
trait Rows {
    fn is_x86_64(&self) -> bool;
    fn frame_of_unwind(&self) -> Option<Frame>;
    fn targets(&self) -> usize;
    fn target(&self, i: usize) -> Target;
    fn relocs(&self) -> usize;
    fn reloc(&self, i: usize) -> Reloc;
    fn words(&self) -> usize;
    fn word(&self, i: usize) -> Word;
    fn pads(&self) -> usize;
    fn pad(&self, i: usize) -> Pad;
    fn unwind_rows(&self) -> usize;
    fn unwind_row(&self, i: usize) -> Row;
    fn loops(&self) -> usize;
    fn loop_header(&self, i: usize) -> LoopHeader;
    fn lives(&self) -> usize;
    fn live(&self, i: usize) -> Live;
    fn polls(&self) -> usize;
    fn poll(&self, i: usize) -> Poll;
    fn inline_frames(&self) -> usize;
    fn inline_frame(&self, i: usize) -> InlineFrame;
    fn positions(&self) -> usize;
    fn position_row(&self, i: usize) -> Position;
    fn reads(&self) -> usize;
    fn read_row(&self, i: usize) -> Read;
    fn names(&self) -> usize;
    fn name_row(&self, i: usize) -> (Symbol, u32, u32);
    fn declared_rows(&self) -> usize;
    fn declared_row(&self, i: usize) -> DeclaredRow;
    fn text(&self) -> &[u8];
    /// (code, relro) alignments, log2.
    fn aligns(&self) -> (u8, u8);
    fn traps(&self) -> usize;
    fn trap(&self, i: usize) -> TrapRow;
    fn slots(&self) -> usize;
    fn slot(&self, i: usize) -> PositionRow;
    fn code_bytes(&self) -> &[u8];
    fn relro_bytes(&self) -> &[u8];
}

/// A record in memory after the seal's sorting; every length fits a `u32` (checked first).
struct Mem<'r, 'a>(&'r Emitted<'a>);

impl Rows for Mem<'_, '_> {
    fn is_x86_64(&self) -> bool {
        self.0.is_x86_64
    }
    fn frame_of_unwind(&self) -> Option<Frame> {
        self.0.unwind_frame
    }
    fn targets(&self) -> usize {
        self.0.targets.len()
    }
    fn target(&self, i: usize) -> Target {
        self.0.targets[i]
    }
    fn relocs(&self) -> usize {
        self.0.relocs.len()
    }
    fn reloc(&self, i: usize) -> Reloc {
        self.0.relocs[i]
    }
    fn words(&self) -> usize {
        self.0.words.len()
    }
    fn word(&self, i: usize) -> Word {
        self.0.words[i]
    }
    fn pads(&self) -> usize {
        self.0.pads.len()
    }
    fn pad(&self, i: usize) -> Pad {
        self.0.pads[i]
    }
    fn unwind_rows(&self) -> usize {
        self.0.unwind.len()
    }
    fn unwind_row(&self, i: usize) -> Row {
        self.0.unwind[i]
    }
    fn loops(&self) -> usize {
        self.0.loops.len()
    }
    fn loop_header(&self, i: usize) -> LoopHeader {
        self.0.loops[i]
    }
    fn lives(&self) -> usize {
        self.0.live.len()
    }
    fn live(&self, i: usize) -> Live {
        self.0.live[i]
    }
    fn polls(&self) -> usize {
        self.0.polls.len()
    }
    fn poll(&self, i: usize) -> Poll {
        self.0.polls[i]
    }
    fn inline_frames(&self) -> usize {
        self.0.frames.len()
    }
    fn inline_frame(&self, i: usize) -> InlineFrame {
        self.0.frames[i]
    }
    fn positions(&self) -> usize {
        self.0.positions.len()
    }
    fn position_row(&self, i: usize) -> Position {
        self.0.positions[i]
    }
    fn reads(&self) -> usize {
        self.0.reads.len()
    }
    fn read_row(&self, i: usize) -> Read {
        self.0.reads[i]
    }
    fn names(&self) -> usize {
        self.0.names.len()
    }
    fn name_row(&self, i: usize) -> (Symbol, u32, u32) {
        self.0.names[i]
    }
    fn declared_rows(&self) -> usize {
        self.0.declared.len()
    }
    fn declared_row(&self, i: usize) -> DeclaredRow {
        self.0.declared[i]
    }
    fn text(&self) -> &[u8] {
        &self.0.text
    }
    fn aligns(&self) -> (u8, u8) {
        (self.0.code_align, self.0.relro_align)
    }
    fn traps(&self) -> usize {
        self.0.traps.len()
    }
    fn trap(&self, i: usize) -> TrapRow {
        self.0.traps[i]
    }
    fn slots(&self) -> usize {
        self.0.position_slots.len()
    }
    fn slot(&self, i: usize) -> PositionRow {
        self.0.position_slots[i]
    }
    fn code_bytes(&self) -> &[u8] {
        &self.0.code
    }
    fn relro_bytes(&self) -> &[u8] {
        &self.0.relro
    }
}

impl Rows for RecordView<'_> {
    fn is_x86_64(&self) -> bool {
        RecordView::is_x86_64(self)
    }
    fn frame_of_unwind(&self) -> Option<Frame> {
        self.unwind_frame
    }
    fn targets(&self) -> usize {
        RecordView::targets(self)
    }
    fn target(&self, i: usize) -> Target {
        RecordView::target(self, i)
    }
    fn relocs(&self) -> usize {
        RecordView::relocs(self)
    }
    fn reloc(&self, i: usize) -> Reloc {
        RecordView::reloc(self, i)
    }
    fn words(&self) -> usize {
        RecordView::words(self)
    }
    fn word(&self, i: usize) -> Word {
        RecordView::word(self, i)
    }
    fn pads(&self) -> usize {
        RecordView::pads(self)
    }
    fn pad(&self, i: usize) -> Pad {
        RecordView::pad(self, i)
    }
    fn unwind_rows(&self) -> usize {
        RecordView::unwind_rows(self)
    }
    fn unwind_row(&self, i: usize) -> Row {
        RecordView::unwind_row(self, i)
    }
    fn loops(&self) -> usize {
        RecordView::loops(self)
    }
    fn loop_header(&self, i: usize) -> LoopHeader {
        RecordView::loop_header(self, i)
    }
    fn lives(&self) -> usize {
        RecordView::lives(self)
    }
    fn live(&self, i: usize) -> Live {
        RecordView::live(self, i)
    }
    fn polls(&self) -> usize {
        RecordView::polls(self)
    }
    fn poll(&self, i: usize) -> Poll {
        RecordView::poll(self, i)
    }
    fn inline_frames(&self) -> usize {
        RecordView::inline_frames(self)
    }
    fn inline_frame(&self, i: usize) -> InlineFrame {
        let b = self.row_of(FRAMES, i);
        InlineFrame { parent: get32(b, 0), call_lo: get32(b, 4), call_hi: get32(b, 8), instance: InstanceKey(bytes32(b, 16)) }
    }
    fn positions(&self) -> usize {
        RecordView::positions(self)
    }
    fn position_row(&self, i: usize) -> Position {
        let b = self.row_of(POSITIONS, i);
        Position { at: get32(b, 0), frame: get32(b, 4), span_lo: get32(b, 8), span_hi: get32(b, 12) }
    }
    fn reads(&self) -> usize {
        RecordView::reads(self)
    }
    fn read_row(&self, i: usize) -> Read {
        let b = self.row_of(READS, i);
        Read { fact: bytes32(b, 0), digest: bytes32(b, 32) }
    }
    fn names(&self) -> usize {
        RecordView::names(self)
    }
    fn name_row(&self, i: usize) -> (Symbol, u32, u32) {
        let b = self.row_of(NAMES, i);
        (Symbol(bytes32(b, 0)), get32(b, 32), get32(b, 36))
    }
    fn declared_rows(&self) -> usize {
        self.declared_count()
    }
    fn declared_row(&self, i: usize) -> DeclaredRow {
        self.declared_raw(i)
    }
    fn text(&self) -> &[u8] {
        self.parts[TEXT]
    }
    fn aligns(&self) -> (u8, u8) {
        (self.code_align, self.relro_align)
    }
    fn traps(&self) -> usize {
        RecordView::traps(self)
    }
    fn trap(&self, i: usize) -> TrapRow {
        let mut row = trap_of_bytes(self.row_of(TRAPS, i));
        let found = search(self.rows_of(SUBJECTS), |k| get32(self.row_of(SUBJECTS, k), 0), &row.at);
        row.subject = found.map(|k| {
            let b = self.row_of(SUBJECTS, k);
            let mut discriminants = [0u64; SUBJECT_SHOWN];
            for (offset, d) in (24..SUBJECT_ROW).step_by(8).zip(&mut discriminants) {
                *d = get64(b, offset);
            }
            Subject { item: u128::from_le_bytes(bytes16(b, 8)), count: get32(b, 4), discriminants }
        });
        row
    }
    fn slots(&self) -> usize {
        self.position_slots()
    }
    fn slot(&self, i: usize) -> PositionRow {
        self.position_slot(i)
    }
    fn code_bytes(&self) -> &[u8] {
        self.parts[CODE]
    }
    fn relro_bytes(&self) -> &[u8] {
        self.parts[RELRO]
    }
}

#[derive(Clone, Copy)]
enum Arch {
    Arm64,
    X86_64,
}

const fn reloc_valid_for_arch(arch: Arch, kind: RelocKind) -> bool {
    use RelocKind::{Abs64, Branch26, GotPage21, GotPageOff12, GotPc32, Page21, PageOff12, Pc32};
    match (arch, kind) {
        (Arch::Arm64, Page21 | PageOff12 { .. } | Branch26 | GotPage21 | GotPageOff12 | Abs64) => true,
        (Arch::Arm64, Pc32 | GotPc32) => false,
        (Arch::X86_64, Pc32 | GotPc32 | Abs64) => true,
        (Arch::X86_64, Page21 | PageOff12 { .. } | Branch26 | GotPage21 | GotPageOff12) => false,
    }
}

#[cfg(test)]
mod arch_reloc_tests {
    use crate::tests::must_ok;
    use super::{
        Arch, DIGEST, Emitted, FLAGS_AT, FLAG_X86_64, FormError, Reloc, RelocKind, Space, Symbol, Target,
        digest, encoded, read, reloc_valid_for_arch, seal,
    };

    const ARM_ONLY: [RelocKind; 5] = [
        RelocKind::Page21,
        RelocKind::PageOff12 { scale: 3 },
        RelocKind::Branch26,
        RelocKind::GotPage21,
        RelocKind::GotPageOff12,
    ];
    const X64_ONLY: [RelocKind; 2] = [RelocKind::Pc32, RelocKind::GotPc32];

    #[test]
    fn relocation_matrix() {
        for kind in ARM_ONLY {
            assert!(reloc_valid_for_arch(Arch::Arm64, kind));
            assert!(!reloc_valid_for_arch(Arch::X86_64, kind));
        }
        for kind in X64_ONLY {
            assert!(!reloc_valid_for_arch(Arch::Arm64, kind));
            assert!(reloc_valid_for_arch(Arch::X86_64, kind));
        }
        assert!(reloc_valid_for_arch(Arch::Arm64, RelocKind::Abs64));
        assert!(reloc_valid_for_arch(Arch::X86_64, RelocKind::Abs64));
    }

    fn reject_retagged(kind: RelocKind, addend: i64, flags: u32) {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut e = Emitted::new_in(alloc);
            e.code.extend_from_slice(&[0; 4]);
            let symbol = Symbol::of_name("puts");
            e.targets.push(Target { space: Space::Outside, symbol });
            e.text.extend_from_slice(b"puts");
            e.names.push((symbol, 0, 4));
            e.relocs.push(Reloc { at: 0, in_relro: false, kind, target: 0, addend });
            let mut bytes = encoded(&must_ok(seal(e)), alloc);
            let raw = bytes.as_mut_slice();
            must_ok(read(raw));
            raw[FLAGS_AT..FLAGS_AT + 4].copy_from_slice(&flags.to_le_bytes());
            let body = raw.len() - DIGEST;
            let sum = digest(&raw[..body]);
            raw[body..].copy_from_slice(&sum);
            assert_eq!(read(raw).err(), Some(FormError::RelocPart { at: 0, kind }));
        }
    }

    #[test]
    fn arm64_records_reject_x86_64_relocations() {
        for kind in X64_ONLY {
            reject_retagged(kind, -4, 0);
        }
    }

    #[test]
    fn x86_64_records_reject_arm64_relocations() {
        for kind in ARM_ONLY {
            reject_retagged(kind, 0, FLAG_X86_64);
        }
    }

    #[test]
    fn live_ranges_share_sorted_prefixes_without_rescanning_or_skipping_the_boundary() {
        use super::{Live, LoopHeader, Place, Reg};
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let make = |first, last| {
                let mut e = Emitted::new_in(alloc);
                e.code.extend_from_slice(&[0; 12]);
                for value in [0, 1, 2, last] {
                    e.live.push(Live { value, place: Place::Reg(Reg(9)) });
                }
                e.loops.push(LoopHeader { at: 0, first: 1, count: 2 });
                e.loops.push(LoopHeader { at: 4, first: 1, count: 2 });
                e.loops.push(LoopHeader { at: 8, first, count: 2 });
                seal(e)
            };
            assert!(make(2, 3).is_ok());
            assert_eq!(make(2, 2).err(), Some(FormError::LiveUnsorted { header: 2 }));
            assert_eq!(make(0, 3).err(), Some(FormError::LiveRange { header: 2 }));

            let mut e = Emitted::new_in(alloc);
            e.code.extend_from_slice(&[0; 5]);
            e.loops.push(LoopHeader { at: 4, first: 0, count: 0 });
            assert_eq!(seal(e).err(), Some(FormError::LoopOutside { at: 4 }));
        }
    }

    #[test]
    fn register_numbers_must_exist_on_the_record_architecture() {
        use super::{Held, Live, Place, Reg, TrapKind, TrapRow};
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            for (x64, reg) in [(false, 31), (false, 64), (true, 16), (true, 48)] {
                let mut e = Emitted::new_in(alloc);
                e.is_x86_64 = x64;
                e.live.push(Live { value: 0, place: Place::Reg(Reg(reg)) });
                assert_eq!(seal(e).err(), Some(FormError::Tag { section: "live values", row: 0, byte: reg }));
            }
            let mut e = Emitted::new_in(alloc);
            e.is_x86_64 = true;
            e.code.extend_from_slice(&[0x0f, 0x0b]);
            e.traps.push(TrapRow { at: 0, kind: TrapKind::Intrinsic, site: None, held: Held::Reg(16), subject: None });
            assert_eq!(seal(e).err(), Some(FormError::HeldReg { at: 0, reg: 16 }));
        }
    }

    #[test]
    fn padless_frames_require_a_prologue_at_seal_and_whole_instructions_at_launch() {
        use super::{Frame, UnwindError};
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            for (x64, len) in [(false, 4), (true, 3)] {
                let mut e = Emitted::new_in(alloc);
                e.is_x86_64 = x64;
                e.code.resize(len, 0);
                e.unwind_frame = Some(Frame::PLAIN);
                assert!(matches!(seal(e).err(), Some(FormError::Unwind(UnwindError::CodeShape { .. }))));
            }
            let mut e = Emitted::new_in(alloc);
            e.is_x86_64 = false;
            e.code.resize(9, 0);
            e.unwind_frame = Some(Frame::PLAIN);
            let bytes = encoded(&must_ok(seal(e)), alloc);
            assert!(matches!(
                must_ok(read(bytes.as_slice())).unwind(),
                Err(UnwindError::CodeShape { code: 9, prologue: 8 })
            ));
        }
    }

    #[test]
    fn win64_saves_round_trip_but_cannot_be_unwound_as_sysv() {
        use super::{Frame, UnwindError};
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut e = Emitted::new_in(alloc);
            e.is_x86_64 = true;
            e.frame = 16;
            e.code.extend_from_slice(&[0x55, 0x48, 0x89, 0xe5, 0x57, 0x56, 0x5e, 0x5f, 0x5d, 0xc3]);
            let frame = Frame { x_pairs: 0, d_pairs: 3 };
            e.unwind_frame = Some(frame);
            let bytes = encoded(&must_ok(seal(e)), alloc);
            let view = must_ok(read(bytes.as_slice()));
            assert_eq!(view.unwind_frame(), Some(frame));
            assert!(matches!(view.unwind(), Err(UnwindError::FrameBits { .. })));
        }
    }

    #[test]
    fn both_landing_tables_require_whole_instructions_and_disjoint_ranges() {
        use super::{Action, Frame, Row, UnwindError};
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let make = || {
                let mut e = Emitted::new_in(alloc);
                e.code.extend_from_slice(&[0; 17]);
                e.unwind_frame = Some(Frame::PLAIN);
                e
            };
            let row = Row { start: 8, len: 4, landing: 16, action: Action::Cleanup };
            for raw in [true, false] {
                let mut e = make();
                if raw { e.pads.push(row.pad()); } else { e.unwind.push(row); }
                assert!(matches!(seal(e), Err(FormError::Unwind(UnwindError::PadLanding { landing: 16, .. }))));
            }
            let mut e = make();
            let pad = Row { landing: 12, ..row }.pad();
            e.pads.push(pad);
            e.pads.push(pad);
            assert_eq!(seal(e).err(), Some(FormError::Unwind(UnwindError::PadsOverlap { start: 8 })));
            let mut e = make();
            e.pads.push(super::Pad { action: 99, ..pad });
            assert_eq!(seal(e).err(), Some(FormError::Unwind(UnwindError::PadAction { start: 8, action: 99 })));
        }
    }

    #[test]
    fn c_names_reject_nul_and_prove_text_tiling_before_decoding() {
        use super::{HEAD, NAMES, ROW, TARGETS};
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut e = Emitted::new_in(alloc);
            e.outside("puts\0alias");
            assert_eq!(seal(e).err(), Some(FormError::NameText { symbol: Symbol::of_name("puts\0alias") }));

            let mut e = Emitted::new_in(alloc);
            e.outside("puts");
            e.outside("exit");
            let mut bytes = encoded(&must_ok(seal(e)), alloc);
            let raw = bytes.as_mut_slice();
            let names = HEAD + 2 * ROW[TARGETS];
            let offset = names + ROW[NAMES] + 32;
            raw[offset..offset + 4].copy_from_slice(&0u32.to_le_bytes());
            raw[names + 2 * ROW[NAMES]] = 255;
            let body = raw.len() - DIGEST;
            let sum = digest(&raw[..body]);
            raw[body..].copy_from_slice(&sum);
            assert_eq!(read(raw).err(), Some(FormError::TextLayout { section: "names", row: 1 }));
        }
    }
}

/// Every rule of the form (the module's documentation lists them), once, in one place: the seal
/// runs it on the sorted record, [`read`] on the bytes.
fn check(r: &impl Rows) -> Result<(), FormError> {
    let is_x64 = r.is_x86_64();
    let arch = if is_x64 { Arch::X86_64 } else { Arch::Arm64 };
    let code = section_count(CODE, r.code_bytes().len())?;
    let relro = section_count(RELRO, r.relro_bytes().len())?;
    for i in 1..r.targets() {
        if r.target(i - 1) >= r.target(i) {
            return Err(FormError::TargetsUnsorted { row: section_count(TARGETS, i)? });
        }
    }
    let target_of = |at: u32, index: u32| -> Result<Target, FormError> {
        let slot = idx(index);
        match slot < r.targets() {
            true => Ok(r.target(slot)),
            false => Err(FormError::NoSuchTarget { at, target: index }),
        }
    };
    // Relocations: sorted by (offset, part), each field inside its part, apart from the one
    // before it in that part.
    let mut prev: Option<(u32, bool)> = None;
    let (mut code_end, mut relro_end) = (0u64, 0u64);
    for i in 0..r.relocs() {
        let x = r.reloc(i);
        let key = (x.at, x.in_relro);
        if prev.is_some_and(|p| p >= key) {
            return Err(FormError::RelocsUnsorted { at: x.at });
        }
        prev = Some(key);
        if x.in_relro != (x.kind == RelocKind::Abs64) || !reloc_valid_for_arch(arch, x.kind) {
            return Err(FormError::RelocPart { at: x.at, kind: x.kind });
        }
        if let RelocKind::PageOff12 { scale } = x.kind {
            if scale > 4 {
                return Err(FormError::RelocScale { at: x.at, scale });
            }
        }
        let align = match x.kind {
            RelocKind::Abs64 => 8,
            RelocKind::Pc32 | RelocKind::GotPc32 => 1,
            RelocKind::Page21 | RelocKind::PageOff12 { .. } | RelocKind::Branch26
            | RelocKind::GotPage21 | RelocKind::GotPageOff12 => INST,
        };
        if !x.at.is_multiple_of(align) {
            return Err(FormError::RelocMisaligned { at: x.at, kind: x.kind });
        }
        let end = extent(x.at, field_len(x.kind));
        let part = if x.in_relro { relro } else { code };
        if end > u64::from(part) {
            return Err(FormError::RelocOutside { at: x.at, kind: x.kind });
        }
        let previous_end = if x.in_relro { &mut relro_end } else { &mut code_end };
        if u64::from(x.at) < *previous_end {
            return Err(FormError::RelocsOverlap { at: x.at });
        }
        *previous_end = end;
        let import = is_import(x.kind);
        // x86-64 `Pc32`/`GotPc32` relocations follow ELF's `S + A - P` convention where the
        // 4-byte displacement sits at the end of the instruction (`RIP = P + 4`), so a zero
        // symbol offset is encoded as `addend == -4` (as emitted by `blaze-emit/src/opt/x86_64.rs`).
        let zero_addend: i64 = match x.kind {
            RelocKind::Pc32 | RelocKind::GotPc32 => -4,
            RelocKind::Page21 | RelocKind::PageOff12 { .. } | RelocKind::Branch26
            | RelocKind::GotPage21 | RelocKind::GotPageOff12 | RelocKind::Abs64 => 0,
        };
        match x.target {
            OWN_CODE | OWN_RELRO => {
                if import {
                    return Err(FormError::RelocImport { at: x.at });
                }
            }
            index => {
                let target = target_of(x.at, index)?;
                if import && x.addend != zero_addend {
                    return Err(FormError::RelocImport { at: x.at });
                }
                if target.space == Space::Tls && !import && x.kind != RelocKind::Abs64 {
                    return Err(FormError::RelocTlsAddress { at: x.at });
                }
                if target.space.is_outside() && x.addend != zero_addend {
                    return Err(FormError::OutsideAddend { at: x.at });
                }
            }
        }
    }
    // Relro words: sorted, 8-aligned, inside, apart.
    let mut next = 0u64;
    for i in 0..r.words() {
        let w = r.word(i);
        if w.at % 8 != 0 {
            return Err(FormError::WordMisaligned { at: w.at });
        }
        if u64::from(w.at) < next {
            return Err(FormError::WordsOverlap { at: w.at });
        }
        next = extent(w.at, 8);
        if next > u64::from(relro) {
            return Err(FormError::WordOutside { at: w.at, relro });
        }
        if w.target != OWN_CODE && w.target != OWN_RELRO {
            let target = target_of(w.at, w.target)?;
            if target.space.is_outside() && w.addend != 0 {
                return Err(FormError::OutsideAddend { at: w.at });
            }
        }
    }
    // A relro word and an Abs64 relocation never share a byte: both lists are sorted by offset.
    let mut w = 0usize;
    for i in 0..r.relocs() {
        if w == r.words() {
            break;
        }
        let x = r.reloc(i);
        if !x.in_relro {
            continue;
        }
        let (lo, hi) = (u64::from(x.at), extent(x.at, field_len(x.kind)));
        while w < r.words() && extent(r.word(w).at, 8) <= lo {
            w = w.strict_add(1);
        }
        if w < r.words() && u64::from(r.word(w).at) < hi {
            return Err(FormError::WordRelocOverlap { at: x.at });
        }
    }
    check_unwind(r, code, is_x64)?;
    // Reg::hw masks to five bits. Reject aliases before a poll can read a
    // different register, even for rows no header currently references.
    for i in 0..r.lives() {
        if let Place::Reg(Reg(reg)) = r.live(i).place {
            let valid = match arch {
                Arch::Arm64 => matches!(reg, 0..=30 | 32..=63),
                Arch::X86_64 => matches!(reg, 0..=15 | 32..=47),
            };
            if !valid {
                return Err(FormError::Tag {
                    section: section_name(LIVE),
                    row: section_count(LIVE, i)?,
                    byte: reg,
                });
            }
        }
    }
    // Emitters append lives in header order. Shared sorted slices are fine:
    // with monotone starts, only the suffix beyond sorted_end needs checking,
    // including the comparison across that boundary.
    let mut last_start = 0usize;
    let mut sorted_end = 0usize;
    for i in 0..r.loops() {
        let h = r.loop_header(i);
        if i > 0 && r.loop_header(i - 1).at >= h.at {
            return Err(FormError::LoopsUnsorted { at: h.at });
        }
        if h.at >= code || (!is_x64 && (h.at % INST != 0 || code - h.at < INST)) {
            return Err(FormError::LoopOutside { at: h.at });
        }
        let header = section_count(LOOPS, i)?;
        let range = h.live_range(r.lives()).ok_or(FormError::LiveRange { header })?;
        let (from, to) = (range.start, range.end);
        if from == to {
            continue;
        }
        if from < last_start {
            return Err(FormError::LiveRange { header });
        }
        last_start = from;
        for k in from.strict_add(1).max(sorted_end)..to {
            if r.live(k.strict_sub(1)).value >= r.live(k).value {
                return Err(FormError::LiveUnsorted { header });
            }
        }
        sorted_end = sorted_end.max(to);
    }
    for i in 0..r.polls() {
        let p = r.poll(i);
        if i > 0 && r.poll(i - 1).at >= p.at {
            return Err(FormError::PollsUnsorted { at: p.at });
        }
        let poll_outside = if is_x64 {
            p.at >= code
        } else {
            p.at % INST != 0 || extent(p.at, 2 * INST) > u64::from(code)
        };
        if poll_outside {
            return Err(FormError::PollOutside { at: p.at });
        }
        if !matches!(usize::try_from(p.header), Ok(header) if header < r.loops()) {
            return Err(FormError::PollHeader { at: p.at, header: p.header });
        }
    }
    // The position map.
    for i in 0..r.inline_frames() {
        let fr = r.inline_frame(i);
        let frame = section_count(FRAMES, i)?;
        if fr.parent != OUTERMOST && fr.parent >= frame {
            return Err(FormError::FrameParent { frame, parent: fr.parent });
        }
        if fr.call_lo > fr.call_hi {
            return Err(FormError::FrameSpan { frame });
        }
    }
    let mut previous_at = None;
    for i in 0..r.positions() {
        let p = r.position_row(i);
        if previous_at.is_some_and(|at| at >= p.at) {
            return Err(FormError::PositionsUnsorted { at: p.at });
        }
        previous_at = Some(p.at);
        if p.at >= code {
            return Err(FormError::PositionOutside { at: p.at });
        }
        if p.frame != OUTERMOST && !matches!(usize::try_from(p.frame), Ok(frame) if frame < r.inline_frames()) {
            return Err(FormError::PositionFrame { at: p.at, frame: p.frame });
        }
        if p.span_lo > p.span_hi {
            return Err(FormError::PositionSpan { at: p.at });
        }
    }
    for i in 1..r.reads() {
        if r.read_row(i - 1).fact >= r.read_row(i).fact {
            return Err(FormError::ReadsUnsorted { row: section_count(READS, i)? });
        }
    }
    let (code_align, relro_align) = r.aligns();
    check_alignments(code_align, relro_align)?;
    check_traps(r, code, is_x64)?;
    check_slots(r)?;
    // Prove text tiling before walking the bytes of each C name. Otherwise
    // many overlapping rows can force repeated scans of the entire text.
    declared::check(
        r.declared_rows(),
        |i| r.declared_row(i),
        r.targets(),
        |i| r.target(i),
        r.names(),
        |i| r.name_row(i),
        r.text().len(),
    )?;
    check_names(r)
}

fn check_alignments(code_align: u8, relro_align: u8) -> Result<(), FormError> {
    if !(LEAST_CODE_ALIGN..=MOST_PART_ALIGN).contains(&code_align) {
        return Err(FormError::Align { part: "code", align: code_align });
    }
    if !(LEAST_RELRO_ALIGN..=MOST_PART_ALIGN).contains(&relro_align) {
        return Err(FormError::Align { part: "relro part", align: relro_align });
    }
    Ok(())
}

/// The unwind frame and rows by blaze-code unwind.rs's rules (its `read`, on this form's rows).
/// On variable-length x86-64 (`is_x64`), 1-byte instruction granularity replaces ARM64's 4-byte
/// `INST` alignment and the minimum prologue is `push rbp; mov rbp, rsp` (4B) plus saved GPRs.
fn check_unwind(r: &impl Rows, code: u32, is_x64: bool) -> Result<(), FormError> {
    let rows = r.unwind_rows();
    let prologue = match r.frame_of_unwind() {
        Some(frame) => if is_x64 { frame.x64_prologue() } else { frame.prologue() },
        None if rows == 0 => 0,
        None => return Err(FormError::Unwind(UnwindError::PadsWithoutFrame {
            pads: section_count(ROWS, rows)?,
        })),
    };
    // Consumers may use either table. Validate each independently, including
    // records with raw landing pads but no unwind description.
    let check_row = |row: Row, end: u64| -> Result<u64, FormError> {
        if row.len == 0 || (!is_x64 && (row.start % INST != 0 || row.len % INST != 0)) {
            return Err(FormError::Unwind(UnwindError::PadShape { start: row.start, len: row.len }));
        }
        if row.start < prologue {
            return Err(FormError::Unwind(UnwindError::PadInPrologue { start: row.start, prologue }));
        }
        let past = extent(row.start, row.len);
        if past > u64::from(code) {
            return Err(FormError::Unwind(UnwindError::PadOutside { start: row.start, len: row.len, code }));
        }
        if u64::from(row.start) < end {
            return Err(FormError::Unwind(UnwindError::PadsOverlap { start: row.start }));
        }
        let landing_ok = match row.action {
            Action::Continue => row.landing == 0,
            Action::Cleanup | Action::Catch | Action::Terminate => {
                row.landing != 0 && row.landing >= prologue && row.landing < code
                    && (is_x64 || (row.landing % INST == 0 && extent(row.landing, INST) <= u64::from(code)))
            }
        };
        if !landing_ok {
            return Err(FormError::Unwind(UnwindError::PadLanding { start: row.start, landing: row.landing, action: row.action }));
        }
        Ok(past)
    };
    let mut end = 0u64;
    for i in 0..r.pads() {
        let Pad { start, len, landing, action } = r.pad(i);
        if extent(start, len) > u64::from(code) || landing >= code {
            return Err(FormError::PadOutside { start });
        }
        let action = Action::of_code(action).ok_or(FormError::Unwind(UnwindError::PadAction { start, action }))?;
        end = check_row(Row { start, len, landing, action }, end)?;
    }
    end = 0;
    for i in 0..rows {
        end = check_row(r.unwind_row(i), end)?;
    }
    // Frame::word and Frame::of_word already checked the portable bit layout.
    // Win64 uses d_pairs for extra saves. Only RecordView::unwind knows to
    // enforce the SysV restriction at launch, including for padless frames.
    // Inline rodata after `ret` can leave AArch64 code.len() unaligned at seal
    // time. RecordView::unwind checks the full instruction shape at launch.
    if r.frame_of_unwind().is_some() && code < prologue {
        return Err(FormError::Unwind(UnwindError::CodeShape { code, prologue }));
    }
    Ok(())
}

fn subject_tail_is_zero(subject: &Subject) -> bool {
    (0u32..).zip(subject.discriminants.iter()).all(|(index, &d)| index < subject.count || d == 0)
}

/// Trap rows: by offset, one a `brk` (ARM64, 4B aligned) or `ud2` (x86-64, 2B unaligned), each
/// inside the code, no site the form's word for none, no held register past `x30`/`r15`, no subject
/// discriminant kept past its count.
fn check_traps(r: &impl Rows, code: u32, is_x64: bool) -> Result<(), FormError> {
    let min_trap_len = if is_x64 { 2 } else { INST };
    for i in 0..r.traps() {
        let t = r.trap(i);
        if i > 0 && r.trap(i - 1).at >= t.at {
            return Err(FormError::TrapsUnsorted { at: t.at });
        }
        if (!is_x64 && t.at % INST != 0) || extent(t.at, min_trap_len) > u64::from(code) {
            return Err(FormError::TrapOutside { at: t.at });
        }
        if let Some((_, NO_SITE)) = t.site {
            return Err(FormError::TrapSite { at: t.at });
        }
        if let Held::Reg(reg) = t.held {
            let last = if is_x64 { 15 } else { MOST_HELD_REG };
            if reg > last {
                return Err(FormError::HeldReg { at: t.at, reg });
            }
        }
        if let Some(subject) = &t.subject {
            if !subject_tail_is_zero(subject) {
                return Err(FormError::SubjectRest { at: t.at });
            }
        }
    }
    Ok(())
}

/// Source-position slots: by (part, offset), each once, 4-aligned, inside its part, four zero
/// bytes there, and sharing no byte with a relocation's field or a relro word (the placer
/// writes both; neither may overwrite the other).
fn check_slots(r: &impl Rows) -> Result<(), FormError> {
    let slots = r.slots();
    for i in 0..slots {
        let s = r.slot(i);
        let (part, at) = (s.part, s.at);
        if i > 0 {
            let prev = r.slot(i - 1);
            if (prev.part, prev.at) >= (part, at) {
                return Err(FormError::SlotsUnsorted { part, at });
            }
        }
        if at % 4 != 0 {
            return Err(FormError::SlotMisaligned { part, at });
        }
        let bytes = match part {
            PositionPart::Code => r.code_bytes(),
            PositionPart::Relro => r.relro_bytes(),
        };
        let start = idx(at);
        match bytes.get(start..).and_then(|tail| tail.get(..4)) {
            None => return Err(FormError::SlotOutside { part, at }),
            Some(slot) if slot != [0; 4] => return Err(FormError::SlotNonzero { part, at }),
            Some(_) => {}
        }
    }
    if slots == 0 {
        return Ok(());
    }
    // The first slot at or after the 4-byte slot holding a reference's first byte is the only
    // one it can share a byte with (the slots are sorted, 4 bytes, 4-aligned, apart).
    // References are monotone within each part. Words start a separate
    // relro walk so relocation errors still take precedence.
    let overlap = |cursor: &mut usize, part: PositionPart, at: u32, len: u32| -> Result<(), FormError> {
        let key = (part, at & !3);
        while *cursor < slots {
            let s = r.slot(*cursor);
            if (s.part, s.at) >= key {
                if s.part == part && u64::from(s.at) < extent(at, len) {
                    return Err(FormError::SlotOverlapsReference { part, at: s.at });
                }
                break;
            }
            *cursor = cursor.strict_add(1);
        }
        Ok(())
    };
    let mut code = 0;
    let mut relro = 0;
    for i in 0..r.relocs() {
        let x = r.reloc(i);
        if x.in_relro {
            overlap(&mut relro, PositionPart::Relro, x.at, field_len(x.kind))?;
        } else {
            overlap(&mut code, PositionPart::Code, x.at, field_len(x.kind))?;
        }
    }
    let mut words = 0;
    for i in 0..r.words() {
        overlap(&mut words, PositionPart::Relro, r.word(i).at, 8)?;
    }
    Ok(())
}

/// Names: sorted by symbol and unique, each inside the text and NUL-free UTF-8, each an outside target's,
/// and every outside target named.
fn check_names(r: &impl Rows) -> Result<(), FormError> {
    let text = r.text();
    for i in 0..r.names() {
        let (symbol, at, len) = r.name_row(i);
        if i > 0 && r.name_row(i - 1).0 >= symbol {
            return Err(FormError::NamesUnsorted { row: section_count(NAMES, i)? });
        }
        let bytes = super::text_bytes(text, at, len).ok_or(FormError::NameText { symbol })?;
        if bytes.contains(&0) || core::str::from_utf8(bytes).is_err() {
            return Err(FormError::NameText { symbol });
        }
        let used = search(r.targets(), |t| r.target(t), &Target { space: Space::Outside, symbol }).is_some()
            || search(r.targets(), |t| r.target(t), &Target { space: Space::WeakOutside, symbol }).is_some();
        if !used {
            return Err(FormError::NameUnused { symbol });
        }
    }
    for t in 0..r.targets() {
        let target = r.target(t);
        if target.space.is_outside() && search(r.names(), |n| r.name_row(n).0, &target.symbol).is_none() {
            return Err(FormError::NameMissing { symbol: target.symbol });
        }
    }
    Ok(())
}
