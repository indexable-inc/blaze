//! The set operations against a model over the plain integer (`all` is the OR of
//! the declared flags; `complement`, `!` and `from_bits_truncate` keep only those bits), the
//! text form against bitflags' own outputs, and a planted-bug control (rule 53): a complement
//! that keeps undeclared bits, which the oracle must catch.

use core::fmt::{self, Write};

use blaze_sim::{Broke, Config, Tape};

use crate::{FlagBits, FlagSet, Flags, iter, parser};

struct SetMarker;
type Set = FlagSet<SetMarker, u8>;

impl Set {
    const A: Self = Self::bit(1 << 0);
    const B: Self = Self::bit(1 << 1);
    const AB: Self = Self::A.union(Self::B);
    const C: Self = Self::bit(1 << 3);
    #[cfg(any())]
    const RESERVED: Self = Self::bit(1 << 6);
    const HIGH: Self = Self::bit(1 << 7);
}

impl FlagBits for SetMarker {
    type Repr = u8;
    const TYPE_NAME: &'static str = "Set";
    const ALL: u8 = Set::mask_of(Self::FLAGS);
    const FLAGS: &'static [(&'static str, Set)] = &[
        ("A", Set::A),
        ("B", Set::B),
        ("AB", Set::AB),
        ("C", Set::C),
        #[cfg(any())]
        ("RESERVED", Set::RESERVED),
        ("HIGH", Set::HIGH),
    ];
}

// A caller's own non-Copy type can still use the iterators and text writer directly.
#[derive(PartialEq, Eq, Debug)]
struct Own(u16);

impl Own {
    const X: Self = Self(1 << 0);
    #[cfg(any())]
    const RESERVED: Self = Self(1 << 4);
    const Y: Self = Self(1 << 9);
}

impl Flags for Own {
    type Bits = u16;
    const FLAGS: &'static [(&'static str, Self)] = &[
        ("X", Self::X),
        #[cfg(any())]
        ("RESERVED", Self::RESERVED),
        ("Y", Self::Y),
    ];

    fn bits(&self) -> u16 {
        self.0
    }

    fn from_bits_retain(bits: u16) -> Self {
        Self(bits)
    }
}

type Wide = FlagSet<Own, u16>;

impl FlagBits for Own {
    type Repr = u16;
    const TYPE_NAME: &'static str = "Wide";
    const ALL: u16 = Wide::mask_of(<Self as FlagBits>::FLAGS);
    const FLAGS: &'static [(&'static str, Wide)] = &[
        ("X", Wide::bit(Self::X.0)),
        #[cfg(any())]
        ("RESERVED", Wide::bit(Self::RESERVED.0)),
        ("Y", Wide::bit(Self::Y.0)),
    ];
}

// The set operations work in a constant, with the test's `Ops` trait in scope.
const _: () = assert!(Set::A.union(Set::C).contains(Set::C) && Set::all().bits() == SET_ALL);

/// The declared bits of `Set`, written out: the model's `all`.
const SET_ALL: u8 = 0b1000_1011;

/// The operations the oracle checks, so a planted copy can stand in for `Set`. `bits` takes
/// `&self` as the inherent one does: a by-value `bits` in scope would be picked before the
/// inherent `const fn` on a by-value receiver (`Set::A.bits()` in a constant).
trait Ops: Copy {
    fn from_bits_retain(bits: u8) -> Self;
    fn bits(&self) -> u8;
    fn complement(self) -> Self;
}

impl Ops for Set {
    fn from_bits_retain(bits: u8) -> Set {
        Set::from_bits_retain(bits)
    }
    fn bits(&self) -> u8 {
        Set::bits(self)
    }
    fn complement(self) -> Set {
        Set::complement(self)
    }
}

/// `Set` with a complement that forgets to drop undeclared bits: the planted bug.
#[derive(Clone, Copy)]
struct KeepsUndeclared(Set);

impl Ops for KeepsUndeclared {
    fn from_bits_retain(bits: u8) -> KeepsUndeclared {
        KeepsUndeclared(Set::from_bits_retain(bits))
    }
    fn bits(&self) -> u8 {
        Set::bits(&self.0)
    }
    fn complement(self) -> KeepsUndeclared {
        KeepsUndeclared(Set::from_bits_retain(!self.0.bits()))
    }
}

// The largest diagnostic has two u8 operands and two Option<u8> results.
struct Text {
    bytes: [u8; 128],
    len: usize,
}

impl Text {
    fn new() -> Self {
        Self { bytes: [0; 128], len: 0 }
    }

    fn as_str(&self) -> Result<&str, fmt::Error> {
        let bytes = self.bytes.get(..self.len).ok_or(fmt::Error)?;
        core::str::from_utf8(bytes).map_err(|_| fmt::Error)
    }
}

impl Write for Text {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        let end = self.len.checked_add(text.len()).ok_or(fmt::Error)?;
        self.bytes.get_mut(self.len..end).ok_or(fmt::Error)?.copy_from_slice(text.as_bytes());
        self.len = end;
        Ok(())
    }
}

fn failure(why: fmt::Arguments<'_>) -> Broke {
    let mut text = Text::new();
    if text.write_fmt(why).is_err() {
        return Broke::oracle("flag diagnostic exceeded its buffer");
    }
    match text.as_str() {
        Ok(message) => Broke::oracle(message),
        Err(_) => Broke::oracle("invalid UTF-8 in flag diagnostic"),
    }
}

fn same<T: PartialEq + fmt::Debug>(what: fmt::Arguments<'_>, got: T, want: T) -> Result<(), Broke> {
    if got == want { Ok(()) } else { Err(failure(format_args!("{what}: got {got:?}, the model {want:?}"))) }
}

/// The refinement: each operation on two drawn sets is the model's on their bits.
fn case<O: Ops>(tape: &Tape) -> Result<(), Broke> {
    let (a, b) = (tape.int_in(0u8..=255, "a"), tape.int_in(0u8..=255, "b"));
    let (x, y) = (Set::from_bits_retain(a), Set::from_bits_retain(b));
    same(format_args!("{a:#x} | {b:#x}"), (x | y).bits(), a | b)?;
    same(format_args!("{a:#x} & {b:#x}"), (x & y).bits(), a & b)?;
    same(format_args!("{a:#x} ^ {b:#x}"), (x ^ y).bits(), a ^ b)?;
    same(format_args!("{a:#x} - {b:#x}"), (x - y).bits(), a & !b)?;
    same(format_args!("{a:#x} without {b:#x}"), x.without(y).bits(), a & !b)?;
    same(format_args!("{a:#x} union {b:#x}"), x.union(y).bits(), a | b)?;
    same(format_args!("!{a:#x}"), (!x).bits(), !a & SET_ALL)?;
    same(format_args!("complement of {a:#x}"), O::from_bits_retain(a).complement().bits(), !a & SET_ALL)?;
    same(format_args!("{a:#x} contains {b:#x}"), x.contains(y), a & b == b)?;
    same(format_args!("{a:#x} intersects {b:#x}"), x.intersects(y), a & b != 0)?;
    same(format_args!("from_bits {a:#x}"), Set::from_bits(a).map(|s| s.bits()), (a & !SET_ALL == 0).then_some(a))?;
    same(format_args!("from_bits_truncate {a:#x}"), Set::from_bits_truncate(a).bits(), a & SET_ALL)?;
    same(format_args!("{a:#x} is_all"), x.is_all(), a & SET_ALL == SET_ALL)?;
    let mut z = x;
    z.insert(y);
    same(format_args!("insert {b:#x} into {a:#x}"), z.bits(), a | b)?;
    z.remove(y);
    same(format_args!("remove {b:#x}"), z.bits(), (a | b) & !b)?;
    z.set(y, true);
    z.toggle(x);
    same(format_args!("set {b:#x}, toggle {a:#x}"), z.bits(), (((a | b) & !b) | b) ^ a)?;
    // The iterator yields flags whose union is the set, and collecting it rebuilds the set.
    same(format_args!("iter of {a:#x}"), x.iter().collect::<Set>().bits(), a)?;
    for (name, _) in x.iter_names() {
        let flag = Set::from_name(name).ok_or_else(|| failure(format_args!("no flag named {name}")))?;
        same(format_args!("{name} in {a:#x}"), x.contains(flag), true)?;
    }
    Ok(())
}

#[test]
fn disabled_flags_leave_their_bits_unknown() {
    let reserved = Set::from_bits_retain(1 << 6);
    assert_eq!(Set::from_name("RESERVED"), None);
    assert_eq!(Set::from_bits(reserved.bits()), None);
    assert_eq!(Set::from_bits_truncate(reserved.bits()), Set::empty());
    assert_eq!(!reserved, Set::all());
    assert!(reserved.contains(Set::empty()));
    assert!(!reserved.intersects(Set::all()));
    assert_eq!(reserved.iter_names().next(), None);
    assert_eq!(Wide::from_name("RESERVED"), None);
    assert_eq!(Wide::from_name("Y"), Some(Wide::bit(Own::Y.bits())));
    assert_eq!((!Wide::empty()).bits(), 0b10_0000_0001);
    let mut names = iter::IterNames::new(&Own::from_bits_retain(Own::Y.bits() | (1 << 4)));
    assert_eq!(names.next(), Some(("Y", Own::Y)));
    assert_eq!(names.next(), None);
    assert_eq!(names.remaining(), Own(1 << 4));
}

#[test]
fn unknown_bits_are_yielded_once_and_only_truncated_on_request() {
    for bits in 0..=u8::MAX {
        let retained = Set::from_bits_retain(bits);
        let known = Set::from_bits_truncate(bits);
        let unknown = bits & !SET_ALL;
        assert_eq!(known.bits(), bits & SET_ALL);
        assert_eq!(Set::from_bits(bits).is_none(), unknown != 0);
        assert_eq!(Set::from_bits_checked(bits), Set::from_bits(bits));
        let mut flags = retained.iter();
        for flag in known.iter() {
            assert_eq!(flags.next(), Some(flag));
        }
        if unknown != 0 {
            assert_eq!(flags.next(), Some(Set::from_bits_retain(unknown)));
        }
        assert_eq!(flags.next(), None);
    }
}

#[test]
fn the_set_operations_are_the_models() {
    blaze_sim::check(Config::cases(512), case::<Set>);
    let mut flags = Wide::all() | Wide::from_bits_retain(0x80);
    flags &= Wide::from_bits_retain(0x81);
    assert_eq!(flags.bits(), 0x81);
}

#[derive(Clone, Copy, Debug)]
enum Plant {
    Clean,
    ComplementKeepsUndeclared,
}

#[test]
fn the_oracle_catches_a_complement_that_keeps_undeclared_bits() {
    let run = |tape: &Tape, plant: Plant| match plant {
        Plant::Clean => case::<Set>(tape),
        Plant::ComplementKeepsUndeclared => case::<KeepsUndeclared>(tape),
    };
    blaze_sim::control(Config::cases(512), Plant::Clean, Plant::ComplementKeepsUndeclared, "the model", run);
}

/// The text forms bitflags 2 prints, for the cases its own tests name: the empty set, one
/// flag, a composite flag that adds no bit, and bits no flag names.
#[test]
fn debug_is_bitflags_text_form() -> fmt::Result {
    for (flags, expected) in [
        (Set::empty(), "Set(0x0)"),
        (Set::A, "Set(A)"),
        (Set::A | Set::B, "Set(A | B)"),
        (Set::AB | Set::C, "Set(A | B | C)"),
        (Set::from_bits_retain(0b0100_0001), "Set(A | 0x40)"),
        (Set::from_bits_retain(0b0100_0000), "Set(0x40)"),
    ] {
        let mut text = Text::new();
        write!(text, "{flags:?}")?;
        assert_eq!(text.as_str()?, expected);
    }
    let mut text = Text::new();
    parser::to_writer(&Own(Own::X.bits() | Own::Y.bits()), &mut text)?;
    assert_eq!(text.as_str()?, "X | Y");
    assert_eq!(<Own as Flags>::FLAGS.len(), 2);
    assert_eq!(Wide::all().bits(), 0b10_0000_0001);
    assert_eq!(Wide::from_bits(1 << 4), None);
    Ok(())
}
