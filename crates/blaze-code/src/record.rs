//! Leaf record value types shared by `bzcode10` (`blaze-tier::record`) and data records
//! ([`crate::datum`]): targets (`Space`, `Symbol`, `Target`), relro words (`Word`), landing pads
//! (`Pad`), alignment bounds, trap metadata (`TrapKind`, `Held`, `Subject`, `TrapRow`,
//! `TrapSource`), and item-relative source-position slots (`PositionPart`, `PositionField`,
//! `PositionRow`).
//!
//! The unified code record format (`bzcode10`: `Emitted`, `Sealed`, `RecordView`, `seal`,
//! `encode`, `read`, `place`) lives in `blaze-tier::record`.

use core::fmt;

use blaze_ids::Hasher;

/// The least alignment, as log2, of a record's code: 16 bytes.
pub const LEAST_CODE_ALIGN: u8 = 4;
/// The least alignment, as log2, of a record's relro part: 8 bytes, its words'.
pub const LEAST_RELRO_ALIGN: u8 = 3;
/// The most alignment, as log2, a part may ask: a 4 KiB page, the least page a target has;
/// `blaze_code::datum::MOST_ALIGN` is the same bound for statics.
pub const MOST_PART_ALIGN: u8 = 12;

/// A [`Word`] or relocation target meaning this record's own code: address of code byte `addend`.
pub const OWN_CODE: u32 = u32::MAX;
/// A [`Word`] or relocation target meaning this record's own relro part: address of relro byte
/// `addend`.
pub const OWN_RELRO: u32 = u32::MAX - 1;

const NAME_DOMAIN: &str = "blaze-code outside name 1";

/// What a target is, by an identity that does not move when the named thing's body is edited:
/// for a function its item's stable id and type arguments by content; for an outside name the
/// hash of the name ([`Symbol::of_name`]).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Symbol(pub [u8; 32]);

/// What one instance is compiled from: its plan's key.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct InstanceKey(pub [u8; 32]);

/// A function body's code identity: what running it can depend on. A change to it is an edit of
/// that body.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct CodeId(pub [u8; 32]);

/// One fact a compile read and the digest it had: the record's read list (read-addressed.md).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Read {
    pub fact: [u8; 32],
    pub digest: [u8; 32],
}

impl Symbol {
    /// The symbol of a C library name.
    pub fn of_name(name: &str) -> Symbol {
        Symbol(Hasher::new(NAME_DOMAIN).update(name.as_bytes()).finish().0)
    }
}

impl fmt::Display for Symbol {
    /// The first 12 hex digits.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&blaze_hex::Hex(&self.0[..6]), f)
    }
}

/// The kind of thing a target is. The order is the encoding's and the sort's.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum Space {
    /// A function instance: its import word holds its body's address.
    Func = 0,
    /// A static: its address.
    Static = 1,
    /// A vtable: its address.
    Vtable = 2,
    /// A thread-local: its import word holds its offset in a thread's block, not an address.
    Tls = 3,
    /// A C library name, bound at start by `dlsym`; the record keeps the name.
    Outside = 4,
    /// A weak C library name (`#[linkage = "extern_weak"]`), bound at start by `dlsym` or
    /// resolved to 0 (null) when undefined; the record keeps the name.
    WeakOutside = 5,
}

impl Space {
    /// All target spaces in wire order.
    pub const ALL: [Space; 6] = [Self::Func, Self::Static, Self::Vtable, Self::Tls, Self::Outside, Self::WeakOutside];

    /// The tag stored in a record.
    pub const fn wire_byte(self) -> u8 {
        match self {
            Space::Func => 0,
            Space::Static => 1,
            Space::Vtable => 2,
            Space::Tls => 3,
            Space::Outside => 4,
            Space::WeakOutside => 5,
        }
    }

    /// Decode a target space, rejecting unknown tags.
    pub const fn from_wire_byte(b: u8) -> Option<Self> {
        match b {
            0 => Some(Self::Func),
            1 => Some(Self::Static),
            2 => Some(Self::Vtable),
            3 => Some(Self::Tls),
            4 => Some(Self::Outside),
            5 => Some(Self::WeakOutside),
            _ => None,
        }
    }

    pub(crate) const fn byte(self) -> u8 {
        self.wire_byte()
    }

    pub const fn from_byte(byte: u8) -> Option<Space> {
        Self::from_wire_byte(byte)
    }

    /// Whether this target names a C library symbol (strong or weak), whose text the record keeps.
    pub const fn is_outside(self) -> bool {
        matches!(self, Space::Outside | Space::WeakOutside)
    }
}

/// What a relocation or relro word names.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Target {
    pub space: Space,
    pub symbol: Symbol,
}

/// An 8-byte word of the relro part filled at placement/link time: the address of `target` plus
/// `addend` (a thread-local's offset plus `addend`), or of this record's own code or relro byte
/// `addend` ([`OWN_CODE`], [`OWN_RELRO`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Word {
    /// The word's offset in the relro part (8-aligned).
    pub at: u32,
    pub target: u32,
    pub addend: i64,
}

/// The part containing a source-position slot, in canonical sort order.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
#[repr(u8)]
pub enum PositionPart {
    Code = 0,
    Relro = 1,
}

/// Which one-based number of the site's source position the slot will hold.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum PositionField {
    Line = 0,
    Col = 1,
}

impl PositionField {
    pub fn value(self, (line, col): (u32, u32)) -> u32 {
        match self {
            Self::Line => line,
            Self::Col => col,
        }
    }
}

/// A four-byte, little-endian slot that placement fills. `site` counts bytes from the first
/// byte of `item`'s text. Only the placed copy holds the corresponding line or column.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PositionRow {
    pub part: PositionPart,
    pub at: u32,
    pub item: u128,
    pub site: u32,
    pub field: PositionField,
}

/// A landing pad: a call in `[start, start + len)` that unwinds lands at `landing` with
/// `action`, all offsets from the code's first byte.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Pad {
    pub start: u32,
    pub len: u32,
    pub landing: u32,
    pub action: u32,
}

/// Which construct an `unreachable`'s trap ends: what the walk that built the function knew
/// when it wrote the `unreachable`. The order is the encoding's.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum TrapKind {
    /// A `match` whose scrutinee matched none of its arms.
    MatchNoArm = 0,
    /// A `let`-`else` whose `else` block ran to its end (it must diverge).
    LetElse = 1,
    /// An expression of type `!` produced a value.
    NeverValue = 2,
    /// A call typed to never return (`-> !`) returned.
    AfterDivergingCall = 3,
    /// `core::intrinsics::unreachable` was called (as `core::hint::unreachable_unchecked` does).
    Intrinsic = 4,
    /// An enum's discriminant was none of its variants'.
    Discriminant = 5,
    /// A slice's length matched none of the slice patterns.
    SliceLength = 6,
    /// An `asm!` block marked `noreturn` ran to its end.
    NoreturnAsm = 7,
    /// The body's end, past its last live statement, was reached.
    BodyEnd = 8,
    /// A panic call the build made (a bounds, arithmetic, validity or unwinding check's) returned.
    AfterPanic = 9,
}

impl TrapKind {
    /// All trap constructs in wire order.
    pub const ALL: [TrapKind; 10] = [
        Self::MatchNoArm,
        Self::LetElse,
        Self::NeverValue,
        Self::AfterDivergingCall,
        Self::Intrinsic,
        Self::Discriminant,
        Self::SliceLength,
        Self::NoreturnAsm,
        Self::BodyEnd,
        Self::AfterPanic,
    ];

    /// The construct tag stored in a trap row.
    pub const fn wire_byte(self) -> u8 {
        match self {
            Self::MatchNoArm => 0,
            Self::LetElse => 1,
            Self::NeverValue => 2,
            Self::AfterDivergingCall => 3,
            Self::Intrinsic => 4,
            Self::Discriminant => 5,
            Self::SliceLength => 6,
            Self::NoreturnAsm => 7,
            Self::BodyEnd => 8,
            Self::AfterPanic => 9,
        }
    }

    /// Decode a trap construct, rejecting unknown tags.
    pub const fn from_wire_byte(b: u8) -> Option<Self> {
        match b {
            0 => Some(Self::MatchNoArm),
            1 => Some(Self::LetElse),
            2 => Some(Self::NeverValue),
            3 => Some(Self::AfterDivergingCall),
            4 => Some(Self::Intrinsic),
            5 => Some(Self::Discriminant),
            6 => Some(Self::SliceLength),
            7 => Some(Self::NoreturnAsm),
            8 => Some(Self::BodyEnd),
            9 => Some(Self::AfterPanic),
            _ => None,
        }
    }

    /// The construct, as the end of a sentence that starts with it (`the `match` at F:L:C`).
    pub fn construct(self) -> &'static str {
        match self {
            TrapKind::MatchNoArm => "the `match`",
            TrapKind::LetElse => "the `let`-`else`",
            TrapKind::NeverValue => "the `!`-typed expression",
            TrapKind::AfterDivergingCall => "the call of a fn typed `-> !`",
            TrapKind::Intrinsic => "the call of `core::intrinsics::unreachable`",
            TrapKind::Discriminant => "the read of the enum's discriminant",
            TrapKind::SliceLength => "the slice pattern",
            TrapKind::NoreturnAsm => "the `noreturn` `asm!` block",
            TrapKind::BodyEnd => "the body",
            TrapKind::AfterPanic => "the check's panic call",
        }
    }

    /// What happened there, after [`TrapKind::construct`] and its place.
    pub fn happened(self) -> &'static str {
        match self {
            TrapKind::MatchNoArm => "took no arm",
            TrapKind::LetElse => "ran its `else` to the end (it must diverge)",
            TrapKind::NeverValue => "produced a value",
            TrapKind::AfterDivergingCall => "returned",
            TrapKind::Intrinsic => "ran (as `unreachable_unchecked` does): the caller promised it never would",
            TrapKind::Discriminant => "found no variant's discriminant",
            TrapKind::SliceLength => "matched no length",
            TrapKind::NoreturnAsm => "ran to its end",
            TrapKind::BodyEnd => "ran past its last live statement",
            TrapKind::AfterPanic => "returned",
        }
    }
}

/// Where the value a trap's construct switched on is when its trap strikes: what the emitter
/// knows of the code it made, never a guess.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Held {
    /// Not known: the trap is not reached from one switch alone, or the value is not kept.
    Unknown,
    /// In general register `xN` (`N` up to 30).
    Reg(u8),
    /// In the 8 bytes at `sp + offset`.
    Stack(u32),
}

/// How many of an enum's discriminants a [`Subject`] keeps.
pub const SUBJECT_SHOWN: usize = 8;

/// The enum whose discriminant a [`TrapKind::Discriminant`] trap read, as the layout the build
/// used has it: what the report names and lists next to the value read. A function of the
/// layout, an input of the code too (rule 25).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Subject {
    /// The enum's item (its `ItemKey`'s bits), for the one printer of an item.
    pub item: u128,
    /// How many variants the enum has.
    pub count: u32,
    /// The first `min(count, SUBJECT_SHOWN)` variants' discriminants, as the switch compares
    /// them (masked to 64 bits); the rest are 0 (sealed so).
    pub discriminants: [u64; SUBJECT_SHOWN],
}

impl Subject {
    /// The discriminants kept.
    pub fn shown(&self) -> &[u64] {
        &self.discriminants[..usize::try_from(self.count).unwrap_or(usize::MAX).min(SUBJECT_SHOWN)]
    }
}

/// One `unreachable`'s trap in the code: WHICH construct it ends.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TrapRow {
    /// The trap instruction's offset from the code's first byte.
    pub at: u32,
    pub kind: TrapKind,
    /// The construct's place, item-relative (rule 71): the item whose text holds it (the body's
    /// owner, by its `ItemKey`'s bits) and its first byte counted from the item's first byte;
    /// for one inside a macro's expansion its outermost call's. `None`: the build did not know.
    pub site: Option<(u128, u32)>,
    /// Where the value the construct switched on is when the trap strikes (the emitter's).
    pub held: Held,
    /// The enum whose discriminant was read (the build's, for a [`TrapKind::Discriminant`]).
    pub subject: Option<Subject>,
}

/// What a build knows of one `unreachable` it wrote, before the code exists: its `ordinal`
/// among the function's `unreachable` instructions in layout order, its kind, site and subject.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TrapSource {
    pub ordinal: u32,
    pub kind: TrapKind,
    pub site: Option<(u128, u32)>,
    pub subject: Option<Subject>,
}

#[cfg(test)]
mod tests {
    use super::{Space, TrapKind};

    #[test]
    fn space_wire_tags_are_stable() {
        use Space::{Func, Outside, Static, Tls, Vtable, WeakOutside};
        assert_eq!(Space::ALL, [Func, Static, Vtable, Tls, Outside, WeakOutside]);
        for (tag, space) in (0u8..=5).zip(Space::ALL) {
            assert_eq!(space.wire_byte(), tag);
            assert_eq!(space.byte(), tag);
            assert_eq!(Space::from_wire_byte(space.wire_byte()), Some(space));
            assert_eq!(Space::from_byte(space.wire_byte()), Some(space));
        }
        for tag in 6u8..=255 {
            assert_eq!(Space::from_wire_byte(tag), None);
            assert_eq!(Space::from_byte(tag), None);
        }
    }

    #[test]
    fn trap_kind_wire_tags_are_stable() {
        use TrapKind::{
            AfterDivergingCall, AfterPanic, BodyEnd, Discriminant, Intrinsic, LetElse, MatchNoArm,
            NeverValue, NoreturnAsm, SliceLength,
        };
        assert_eq!(
            TrapKind::ALL,
            [MatchNoArm, LetElse, NeverValue, AfterDivergingCall, Intrinsic, Discriminant, SliceLength, NoreturnAsm, BodyEnd, AfterPanic]
        );
        for (tag, kind) in (0u8..=9).zip(TrapKind::ALL) {
            assert_eq!(kind.wire_byte(), tag);
            assert_eq!(TrapKind::from_wire_byte(kind.wire_byte()), Some(kind));
        }
        for tag in 10u8..=255 {
            assert_eq!(TrapKind::from_wire_byte(tag), None);
        }
    }
}
