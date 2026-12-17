//! The `bzcode08` form: a round trip of a record with every section, each list the caller sorts
//! refused unsorted by its own variant, each rule of the trap, alignment and slot columns
//! refused by its own variant, and `from_v1` placed against blaze-code's `place` and
//! `place_resolved` as the oracle. Each test prints the line its doc comment names.

use blaze_code::a64::adrp_ldr_target;
use blaze_code::image::ImageError;
use blaze_code::place::{At, Words};
use blaze_code::record::{
    Held, InstanceKey, OWN_CODE, OWN_RELRO, Pad, PositionField, PositionPart, PositionRow, Read, Space,
    Subject, Symbol, Target, TrapKind, TrapRow, Word,
};
use blaze_code::unwind::{Action, Frame, Row};
use blaze_own::Alloc;

use super::form::{FLAG_X86_64, FormError, encode, encoded, read, seal, seal_x86_64};
use super::place::{place, place_resolved, trap_at};
use super::{Declare, DeclaredKind, Declares, Emitted, InlineFrame, Live, LoopHeader, OUTERMOST, Place, Poll, Position, Reloc, RelocKind, declare};
use crate::Reg;
use crate::tests::must_ok;

const STP_FRAME: u32 = 0xA9BF_7BFD;
const MOV_FP: u32 = 0x9100_03FD;
const ADRP_X16: u32 = 0x9000_0010;
const LDR_X16: u32 = 0xF940_0210;
const BLR_X16: u32 = 0xD63F_0200;
const ADRP_X0: u32 = 0x9000_0000;
const ADD_X0: u32 = 0x9100_0000;
const ADRP_X1: u32 = 0x9000_0001;
const LDR_X1: u32 = 0xF940_0021;
const ADRP_X2: u32 = 0x9000_0002;
const LDR_X2: u32 = 0xF940_0042;
const BL: u32 = 0x9400_0000;
const LDR_XZR_X16: u32 = 0xF940_021F;
const LDP_FRAME: u32 = 0xA8C1_7BFD;
const RET: u32 = 0xD65F_03C0;

fn func(name: &str) -> Target {
    Target { space: Space::Func, symbol: Symbol::of_name(name) }
}

fn outside(name: &str) -> Target {
    Target { space: Space::Outside, symbol: Symbol::of_name(name) }
}

/// These tests' declarer: each fn target an instance named by its symbol's bytes, each static a
/// static (the section itself is declared_tests.rs's subject).
struct BySymbol;

impl Declares for BySymbol {
    fn declared(&self, t: Target) -> Option<Declare<'_>> {
        match t.space {
            Space::Func => Some(Declare { kind: DeclaredKind::Instance, item: 1, name: b"an instance" }),
            Space::Static => Some(Declare { kind: DeclaredKind::Static, item: 2, name: b"" }),
            Space::Vtable | Space::Tls | Space::Outside | Space::WeakOutside => None,
        }
    }
}

/// A record with every section: a call through a GOT pair, a relro address, a direct `bl`, a
/// poll, relro words of each kind and an `Abs64`, a pad and its unwind row, a loop with three
/// live values, two inline frames, two positions, two reads, an outside name and one unused name.
/// The targets come unsorted and with a duplicate (the call names the duplicate).
pub(super) fn every(alloc: Alloc<'static>) -> Emitted<'static> {
    with alloc = alloc {
        let mut e = Emitted::new_in(alloc);
        for inst in [STP_FRAME, MOV_FP, ADRP_X16, LDR_X16, BLR_X16, ADRP_X0, ADD_X0, BL, ADRP_X16, LDR_XZR_X16, LDP_FRAME, RET] {
            e.code.extend_from_slice(&inst.to_le_bytes());
        }
        e.relro.extend_from_slice(&[0; 24]);
        e.frame = 16;
        for t in [func("g"), func("f"), Target { space: Space::Static, symbol: Symbol::of_name("poll page") }, outside("puts"), func("f")] {
            e.targets.push(t);
        }
        let (g, f_dup, poll, puts) = (0u32, 4u32, 2u32, 3u32);
        for r in [
            Reloc { at: 8, in_relro: false, kind: RelocKind::GotPage21, target: f_dup, addend: 0 },
            Reloc { at: 12, in_relro: false, kind: RelocKind::GotPageOff12, target: f_dup, addend: 0 },
            Reloc { at: 16, in_relro: true, kind: RelocKind::Abs64, target: puts, addend: 0 },
            Reloc { at: 20, in_relro: false, kind: RelocKind::Page21, target: OWN_RELRO, addend: 8 },
            Reloc { at: 24, in_relro: false, kind: RelocKind::PageOff12 { scale: 0 }, target: OWN_RELRO, addend: 8 },
            Reloc { at: 28, in_relro: false, kind: RelocKind::Branch26, target: g, addend: 0 },
            Reloc { at: 32, in_relro: false, kind: RelocKind::Page21, target: poll, addend: 0 },
            Reloc { at: 36, in_relro: false, kind: RelocKind::PageOff12 { scale: 3 }, target: poll, addend: 0 },
        ] {
            e.relocs.push(r);
        }
        e.words.push(Word { at: 8, target: OWN_CODE, addend: 0 });
        e.words.push(Word { at: 0, target: g, addend: 4 });
        e.pads.push(Pad { start: 16, len: 4, landing: 40, action: Action::Cleanup.code() });
        e.unwind_frame = Some(Frame::PLAIN);
        e.unwind.push(Row { start: 16, len: 4, landing: 40, action: Action::Cleanup });
        e.loops.push(LoopHeader { at: 20, first: 0, count: 3 });
        e.live.push(Live { value: 3, place: Place::Reg(Reg(19)) });
        e.live.push(Live { value: 7, place: Place::Cell { sp_offset: 16 } });
        e.live.push(Live { value: 9, place: Place::Slot { sp_offset: 32 } });
        e.polls.push(Poll { at: 32, header: 0 });
        e.frames.push(InlineFrame { parent: OUTERMOST, instance: InstanceKey([7; 32]), call_lo: 10, call_hi: 20 });
        e.frames.push(InlineFrame { parent: 0, instance: InstanceKey([8; 32]), call_lo: 3, call_hi: 5 });
        e.positions.push(Position { at: 0, frame: OUTERMOST, span_lo: 0, span_hi: 40 });
        e.positions.push(Position { at: 8, frame: 1, span_lo: 1, span_hi: 2 });
        e.reads.push(Read { fact: [1; 32], digest: [2; 32] });
        e.reads.push(Read { fact: [3; 32], digest: [4; 32] });
        e.text.extend_from_slice(b"unusedputs");
        e.names.push((Symbol::of_name("unused"), 0, 6));
        e.names.push((Symbol::of_name("puts"), 6, 4));
        // The bzcode08 columns: the parts' alignments, two trap rows out of order (one with a
        // subject keeping a discriminant past its count, which the seal zeroes), and a slot in each
        // part (a zero word after the code, one after the relro words), out of order.
        e.code_align = 6;
        e.relro_align = 4;
        e.traps.push(TrapRow {
            at: 44,
            kind: TrapKind::Discriminant,
            site: Some((0x55, 7)),
            held: Held::Reg(3),
            subject: Some(Subject { item: 0x66, count: 2, discriminants: [1, 5, 9, 0, 0, 0, 0, 0] }),
        });
        e.traps.push(TrapRow { at: 40, kind: TrapKind::BodyEnd, site: None, held: Held::Stack(24), subject: None });
        e.code.extend_from_slice(&[0; 4]);
        e.relro.extend_from_slice(&[0; 8]);
        e.position_slots.push(PositionRow { part: PositionPart::Relro, at: 24, item: 0x77, site: 3, field: PositionField::Col });
        e.position_slots.push(PositionRow { part: PositionPart::Code, at: 48, item: 0x77, site: 3, field: PositionField::Line });
        must_ok(declare(&mut e, &BySymbol));
        e
    }
}

/// Prints `bzcode03: a record with every section reads back and encodes to equal bytes`.
/// Fails if a section is not written, read or sealed alike (the second encoding differs), or if
/// the seal does not merge the duplicate target, renumber the call, or drop the unused name.
#[test]
fn every_section_round_trips_to_equal_bytes() {
    let alloc = blaze_own::testing::heap().alloc();
    let sealed = must_ok(seal(every(alloc)));
    let first = encoded(&sealed, alloc);
    let mut appended = encoded(&sealed, alloc);
    super::form::RecordSink::push(&mut appended, 0xff);
    let start = appended.as_slice().len();
    encode(&sealed, &mut appended);
    assert_eq!(&appended.as_slice()[start..], first.as_slice());
    let view = must_ok(read(first.as_slice()));
    assert_eq!(view.targets(), 4, "the duplicate target is merged");
    assert_eq!(view.relocs(), 8);
    let call = view.reloc(0);
    assert_eq!(view.target(must_ok(usize::try_from(call.target))), func("f"), "the call's index is renumbered");
    assert_eq!(view.names(), 1, "the unused name is dropped");
    assert_eq!(view.name(Symbol::of_name("puts")), Some("puts"));
    assert_eq!(view.word(0), Word { at: 0, target: view.word(0).target, addend: 4 }, "words sorted by offset");
    assert_eq!(view.lives(), 3);
    assert_eq!(view.live(2).place, Place::Slot { sp_offset: 32 });
    assert_eq!(view.inline_frame(1).map(|row| row.instance), Some(InstanceKey([8; 32])));
    assert_eq!(view.read_row(1), Some(Read { fact: [3; 32], digest: [4; 32] }));
    assert_eq!(view.inline_frame(view.inline_frames()), None);
    assert_eq!(view.read_row(view.reads()), None);
    assert_eq!(view.position(view.positions()), None);
    assert_eq!(view.name_row(view.names()), None);
    assert_eq!(view.trap(usize::MAX), None);
    assert_eq!(view.unwind_frame(), Some(Frame::PLAIN));
    assert_eq!((view.code_align(), view.relro_align()), (6, 4), "the parts' alignments");
    assert_eq!(view.traps(), 2);
    assert_eq!(view.trap(0), Some(TrapRow { at: 40, kind: TrapKind::BodyEnd, site: None, held: Held::Stack(24), subject: None }), "trap rows by offset");
    let subject = view.trap_at(44).and_then(|t| t.subject);
    assert_eq!(subject.map(|s| s.discriminants), Some([1, 5, 0, 0, 0, 0, 0, 0]), "the subject, zeroed past its count");
    assert_eq!(view.trap_at(44).map(|t| (t.site, t.held)), Some((Some((0x55, 7)), Held::Reg(3))));
    assert_eq!(view.trap_at(42), None, "no trap row between");
    assert_eq!(view.position_slots(), 2);
    assert_eq!((view.position_slot(0).part, view.position_slot(0).at), (PositionPart::Code, 48), "slots by (part, offset)");
    assert_eq!(view.position_slot(1).field, PositionField::Col);
    let again = must_ok(seal(view.to_emitted(alloc)));
    let second = encoded(&again, alloc);
    assert_eq!(first.as_slice(), second.as_slice(), "the second encoding differs");
}

#[test]
fn duplicate_outside_names_must_agree_before_merging() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let symbol = Symbol::of_name("puts");
        let mut same = every(alloc);
        let at = must_ok(u32::try_from(same.text.len()));
        same.text.extend_from_slice(b"puts");
        same.names.push((symbol, at, 4));
        assert_eq!(must_ok(seal(same)).record().names.len(), 1);

        for (start, len) in [(0, 6), (u32::MAX, 4), (6, u32::MAX)] {
            let mut e = every(alloc);
            e.names.push((symbol, start, len));
            assert_eq!(seal(e).err(), Some(FormError::NameText { symbol }));
        }
    }
}

/// Prints `bzcode03: each unsorted list is refused by its own variant`. Fails if a list the
/// caller sorts is sorted quietly or refused under another list's name (the control seals).
#[test]
fn each_unsorted_list_is_refused_by_its_own_variant() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        assert!(seal(every(alloc)).is_ok(), "the control record seals");

        let mut e = every(alloc);
        e.relocs.swap(0, 1);
        assert_eq!(seal(e).err(), Some(FormError::RelocsUnsorted { at: 8 }));

        let mut e = every(alloc);
        e.loops.push(LoopHeader { at: 4, first: 0, count: 0 });
        assert_eq!(seal(e).err(), Some(FormError::LoopsUnsorted { at: 4 }));

        let mut e = every(alloc);
        e.live.swap(0, 1);
        assert_eq!(seal(e).err(), Some(FormError::LiveUnsorted { header: 0 }));

        let mut e = every(alloc);
        e.polls.push(Poll { at: 8, header: 0 });
        assert_eq!(seal(e).err(), Some(FormError::PollsUnsorted { at: 8 }));

        let mut e = every(alloc);
        e.positions.swap(0, 1);
        assert_eq!(seal(e).err(), Some(FormError::PositionsUnsorted { at: 0 }));

        let mut e = every(alloc);
        e.reads.swap(0, 1);
        assert_eq!(seal(e).err(), Some(FormError::ReadsUnsorted { row: 1 }));

        let mut e = every(alloc);
        e.reads.push(Read { fact: [3; 32], digest: [9; 32] });
        assert_eq!(seal(e).err(), Some(FormError::ReadsUnsorted { row: 2 }), "a repeated fact is refused too");
    }
}

/// Prints `bzcode08: each broken rule of the new columns is refused by its own variant`. Fails
/// if an alignment out of range, a trap row off the code, twice at one `brk`, with the form's
/// word for no site or a register past x30, or a slot misaligned, outside, not zero, twice, or
/// on a relocation's or a relro word's bytes seals (the control seals).
#[test]
fn each_broken_column_rule_is_refused_by_its_own_variant() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        assert!(seal(every(alloc)).is_ok(), "the control record seals");
        let refused = |change: &dyn Fn(&mut Emitted<'static>)| {
            let mut e = every(alloc);
            change(&mut e);
            seal(e).err()
        };
        assert_eq!(refused(&|e| e.code_align = 3), Some(FormError::Align { part: "code", align: 3 }));
        assert_eq!(refused(&|e| e.relro_align = 13), Some(FormError::Align { part: "relro part", align: 13 }));
        let trap = |at, site, held| TrapRow { at, kind: TrapKind::MatchNoArm, site, held, subject: None };
        assert_eq!(refused(&|e| e.traps.push(trap(2, None, Held::Unknown))), Some(FormError::TrapOutside { at: 2 }));
        assert_eq!(refused(&|e| e.traps.push(trap(52, None, Held::Unknown))), Some(FormError::TrapOutside { at: 52 }));
        assert_eq!(refused(&|e| e.traps.push(trap(40, None, Held::Unknown))), Some(FormError::TrapsUnsorted { at: 40 }));
        assert_eq!(refused(&|e| e.traps.push(trap(4, Some((1, u32::MAX)), Held::Unknown))), Some(FormError::TrapSite { at: 4 }));
        assert_eq!(refused(&|e| e.traps.push(trap(4, None, Held::Reg(31)))), Some(FormError::HeldReg { at: 4, reg: 31 }));
        let slot = |part, at| PositionRow { part, at, item: 1, site: 0, field: PositionField::Line };
        let (code, relro) = (PositionPart::Code, PositionPart::Relro);
        assert_eq!(refused(&|e| e.position_slots.push(slot(relro, 26))), Some(FormError::SlotMisaligned { part: relro, at: 26 }));
        assert_eq!(refused(&|e| e.position_slots.push(slot(relro, 32))), Some(FormError::SlotOutside { part: relro, at: 32 }));
        assert_eq!(refused(&|e| e.position_slots.push(slot(code, 0))), Some(FormError::SlotNonzero { part: code, at: 0 }));
        assert_eq!(refused(&|e| e.position_slots.push(slot(relro, 24))), Some(FormError::SlotsUnsorted { part: relro, at: 24 }));
        // Relro 16..24 is the `Abs64`'s, 0..8 a word's: zero bytes, so only the reference rule stops them.
        assert_eq!(refused(&|e| e.position_slots.push(slot(relro, 20))), Some(FormError::SlotOverlapsReference { part: relro, at: 20 }));
        assert_eq!(refused(&|e| e.position_slots.push(slot(relro, 4))), Some(FormError::SlotOverlapsReference { part: relro, at: 4 }));
    }
}

/// The run's reservation: the slot words at `TABLE`, the thunk words 64 KiB after them (another
/// page: a call and a load of one target reach different pages), the thunks, the code area.
const TABLE: u64 = 0x1_0000_0000;
const THUNK_WORDS: u64 = TABLE + 0x1_0000;
const THUNKS: u64 = 0x2_0000_0000;
const CODE: u64 = TABLE + 0x4000_0000;

/// The run's table over `f` (0), `g` (1) and the C name `puts` (2).
struct Table;

impl Table {
    fn index(target: Target) -> Result<u64, ImageError> {
        match target {
            t if t == func("f") => Ok(0),
            t if t == func("g") => Ok(1),
            t if t == outside("puts") => Ok(2),
            other => Err(ImageError::Unbound { target: other }),
        }
    }
}

impl Words for Table {
    fn word(&mut self, target: Target, call: bool) -> Result<u64, ImageError> {
        let base = if call { TABLE } else { THUNK_WORDS };
        Ok(base + 8 * Table::index(target)?)
    }

    fn value(&mut self, target: Target) -> Result<u64, ImageError> {
        Ok(THUNKS + 16 * Table::index(target)?)
    }
}

/// An AArch64 `Emitted` record covering every relocation kind: `call f; x1 = &g; x0 = &relro[8];
/// x2 = &puts; ret`, with relro words `&g + 4`, its own code and `&puts`.
fn arm64_emitted(alloc: Alloc<'static>) -> Emitted<'static> {
    with alloc = alloc {
        let mut r = Emitted::new_in(alloc);
        for inst in [ADRP_X16, LDR_X16, BLR_X16, ADRP_X1, LDR_X1, ADRP_X0, ADD_X0, ADRP_X2, LDR_X2, RET] {
            r.code.extend_from_slice(&inst.to_le_bytes());
        }
        r.relro.extend_from_slice(&[0; 24]);
        let f = r.target(func("f"));
        let g = r.target(func("g"));
        let puts = r.outside("puts");
        r.relocs.push(Reloc { at: 0, in_relro: false, kind: RelocKind::GotPage21, target: f, addend: 0 });
        r.relocs.push(Reloc { at: 4, in_relro: false, kind: RelocKind::GotPageOff12, target: f, addend: 0 });
        r.relocs.push(Reloc { at: 12, in_relro: false, kind: RelocKind::GotPage21, target: g, addend: 0 });
        r.relocs.push(Reloc { at: 16, in_relro: false, kind: RelocKind::GotPageOff12, target: g, addend: 0 });
        r.relocs.push(Reloc { at: 20, in_relro: false, kind: RelocKind::Page21, target: OWN_RELRO, addend: 8 });
        r.relocs.push(Reloc { at: 24, in_relro: false, kind: RelocKind::PageOff12 { scale: 0 }, target: OWN_RELRO, addend: 8 });
        r.relocs.push(Reloc { at: 28, in_relro: false, kind: RelocKind::GotPage21, target: puts, addend: 0 });
        r.relocs.push(Reloc { at: 32, in_relro: false, kind: RelocKind::GotPageOff12, target: puts, addend: 0 });
        r.words.push(Word { at: 0, target: g, addend: 4 });
        r.words.push(Word { at: 8, target: OWN_CODE, addend: 0 });
        r.words.push(Word { at: 16, target: puts, addend: 0 });
        r
    }
}

fn inst(code: &[u8], at: usize) -> u32 {
    u32::from_le_bytes([code[at], code[at + 1], code[at + 2], code[at + 3]])
}

#[test]
fn arm64_place_routes_calls_loads_relro_and_words() {
    let alloc = blaze_own::testing::heap().alloc();
    let at = At { code: CODE + 0x40, relro: CODE + 0x8000 };
    let symbol = Symbol::of_name("h");

    let mut emitted = arm64_emitted(alloc);
    must_ok(declare(&mut emitted, &BySymbol));
    let sealed = must_ok(seal(emitted));
    let new_bytes = encoded(&sealed, alloc);
    let view = must_ok(read(new_bytes.as_slice()));
    let mut code = [0u8; 40];
    let mut relro = [0u8; 24];
    must_ok(place(&view, symbol, at, &mut Table, &mut code, &mut relro));

    assert_eq!(adrp_ldr_target(inst(&code, 0), inst(&code, 4), at.code), Some(TABLE), "call loads f's slot word");
    assert_eq!(adrp_ldr_target(inst(&code, 12), inst(&code, 16), at.code + 12), Some(THUNK_WORDS + 8), "load reaches g's thunk word");
    assert_eq!(adrp_ldr_target(inst(&code, 28), inst(&code, 32), at.code + 28), Some(THUNK_WORDS + 16), "outside load reaches puts's word");
    assert_eq!(u64::from_le_bytes(must_ok(relro[0..8].try_into())), THUNKS + 16 + 4);
    assert_eq!(u64::from_le_bytes(must_ok(relro[8..16].try_into())), at.code);
    assert_eq!(u64::from_le_bytes(must_ok(relro[16..24].try_into())), THUNKS + 32);
}

#[test]
fn bzcode10_carries_alignments_traps_and_places_position_slots() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let at = At { code: CODE + 0x40, relro: CODE + 0x8000 };
        let symbol = Symbol::of_name("h");
        let mut emitted = arm64_emitted(alloc);
        emitted.code.extend_from_slice(&[0; 4]);
        emitted.relro.extend_from_slice(&[0; 8]);
        emitted.position_slots.push(PositionRow { part: PositionPart::Relro, at: 24, item: 0x21, site: 9, field: PositionField::Col });
        emitted.position_slots.push(PositionRow { part: PositionPart::Code, at: 40, item: 0x21, site: 9, field: PositionField::Line });
        emitted.code_align = 5;
        emitted.relro_align = 4;
        let subject = Subject { item: 0x44, count: 3, discriminants: [0, 1, 2, 0, 0, 0, 0, 0] };
        let trap = TrapRow { at: 36, kind: TrapKind::Discriminant, site: Some((0x21, 4)), held: Held::Reg(9), subject: Some(subject) };
        emitted.traps.push(trap);
        let values: [u8; 8] = [12, 0, 0, 0, 34, 0, 0, 0];

        must_ok(declare(&mut emitted, &BySymbol));
        let sealed = must_ok(seal(emitted));
        let new_bytes = encoded(&sealed, alloc);
        let view = must_ok(read(new_bytes.as_slice()));
        assert_eq!((view.code_align(), view.relro_align()), (5, 4), "the alignments carried");
        assert_eq!(view.traps(), 1);
        assert_eq!(view.trap(0), Some(trap), "the trap row carried whole, its subject too");
        assert_eq!(view.position_slots(), 2);
        let mut code = [0u8; 44];
        let mut relro = [0u8; 32];
        must_ok(place_resolved(&view, symbol, at, &mut Table, &mut code, &mut relro, &values));
        assert_eq!((inst(&code, 40), inst(&relro, 24)), (12, 34), "the line in the code's slot, the column in relro's");

        let no_answers = place(&view, symbol, at, &mut Table, &mut code, &mut relro);
        assert!(matches!(no_answers, Err(blaze_code::place::PlaceError::PositionBytes { rows: 2, bytes: 0, .. })), "slots with no answers are refused");
        let zero = place_resolved(&view, symbol, at, &mut Table, &mut code, &mut relro, &[0; 8]);
        assert!(matches!(zero, Err(blaze_code::place::PlaceError::Site(ImageError::ZeroPosition { .. }))), "an answer of 0 is refused");
        let off = At { code: CODE + 0x50, relro: at.relro };
        let misaligned = place_resolved(&view, symbol, off, &mut Table, &mut code, &mut relro, &values);
        assert!(matches!(misaligned, Err(blaze_code::place::PlaceError::Misaligned { align: 32, .. })), "code off its 32-byte alignment is refused");
    }
}

/// `Space::WeakOutside` round-trips through `bzcode10`, skips `DeclaredRow`,
/// refuses nonzero addends, and refuses `bzcode08` as `OtherForm { got: 8, want: 10 }`.
#[test]
fn weak_outside_round_trips_through_bzcode10() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let mut emitted = Emitted::new_in(alloc);
        for inst in [0x9000_0000u32, 0xF940_0000, 0xD65F_03C0] {
            emitted.code.extend_from_slice(&inst.to_le_bytes());
        }
        let w_idx = emitted.weak_outside("posix_spawn_file_actions_addchdir");
        emitted.relocs.push(Reloc { at: 0, in_relro: false, kind: RelocKind::GotPage21, target: w_idx, addend: 0 });
        emitted.relocs.push(Reloc { at: 4, in_relro: false, kind: RelocKind::GotPageOff12, target: w_idx, addend: 0 });
        assert!(declare(&mut emitted, &BySymbol).is_ok(), "declare must skip Space::WeakOutside");
        let Ok(sealed) = seal(emitted) else { panic!("bzcode10 must seal Space::WeakOutside") };
        let bytes = encoded(&sealed, alloc);
        assert_eq!(&bytes.as_slice()[..8], b"bzcode10");

        let Ok(view) = read(bytes.as_slice()) else { panic!("bzcode10 must read back") };
        let sym = Symbol::of_name("posix_spawn_file_actions_addchdir");
        assert_eq!(view.targets(), 1);
        assert_eq!(view.target(0), Target { space: Space::WeakOutside, symbol: sym });
        assert_eq!(view.name(sym), Some("posix_spawn_file_actions_addchdir"));

        // Control: nonzero addend on Space::WeakOutside is refused.
        let mut bad = view.to_emitted(alloc);
        bad.relro.resize(8, 0);
        bad.words.push(Word { at: 0, target: 0, addend: 4 });
        assert_eq!(seal(bad).err(), Some(FormError::OutsideAddend { at: 0 }));

        // Older bzcode08 is refused as OtherForm { got: 8, want: 10 }.
        let mut old = bytes;
        old.as_mut_slice()[..8].copy_from_slice(b"bzcode08");
        assert_eq!(read(old.as_slice()).err(), Some(FormError::OtherForm { found: 8, reads: 10 }));
    }
}

#[test]
fn x86_64_pc32_and_got_pc32_require_minus_four_addend_for_imports_and_outside() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let sym = Symbol::of_name("puts");
        let make = |kind: RelocKind, addend: i64| {
            let mut e = Emitted::new_in(alloc);
            e.code.extend_from_slice(&[0xFF, 0x15, 0, 0, 0, 0, 0xC3]);
            e.targets.push(Target { space: Space::Outside, symbol: sym });
            e.text.extend_from_slice(b"puts");
            e.names.push((sym, 0, 4));
            e.relocs.push(Reloc { at: 2, in_relro: false, kind, target: 0, addend });
            seal(e)
        };

        assert!(make(RelocKind::GotPc32, -4).is_ok(), "GotPc32 with ELF -4 next-RIP addend must seal");
        assert!(make(RelocKind::Pc32, -4).is_ok(), "outside Pc32 with ELF -4 next-RIP addend must seal");
        assert_eq!(make(RelocKind::GotPc32, 0).err(), Some(FormError::RelocImport { at: 2 }));
        assert_eq!(make(RelocKind::GotPc32, 4).err(), Some(FormError::RelocImport { at: 2 }));
        assert_eq!(make(RelocKind::Pc32, 0).err(), Some(FormError::OutsideAddend { at: 2 }));
        assert_eq!(make(RelocKind::Pc32, 4).err(), Some(FormError::OutsideAddend { at: 2 }));
    }
}

/// Variable-length x86-64 `bzcode10` sealing and round-trip: unaligned loops, polls, unwind rows
/// (over the 4-byte `push rbp; mov rbp, rsp` prologue), and 2-byte `ud2` traps seal and decode
/// cleanly while ARM64 records still enforce strict 4-byte `INST` alignment and x86-64 still
/// rejects traps/pads running past code or into the prologue.
#[test]
fn x86_64_variable_length_bzcode10_seals_and_keeps_arm64_strict() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        // 23-byte x86-64 body (not a multiple of 4!):
        //  0..4:   55 48 89 E5           push rbp; mov rbp, rsp
        //  4..5:   90                    nop
        //  5..11:  FF 15 00 00 00 00     call [rip + f@GOTPCREL] (disp at 7, loop header at 5, unwind row 5..11)
        // 11..13:  90 90                 nop; nop (poll at 11)
        // 13..19:  90 90 90 90 90 90     landing pad at 13
        // 19..21:  0F 0B                 ud2 trap at 19 (unaligned, 2 bytes!)
        // 21..23:  5D C3                 pop rbp; ret
        let build_x64 = || {
            let mut e = Emitted::new_in(alloc);
            e.code.extend_from_slice(&[
                0x55, 0x48, 0x89, 0xE5, 0x90, 0xFF, 0x15, 0, 0, 0, 0, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90,
                0x0F, 0x0B, 0x5D, 0xC3,
            ]);
            e.frame = 16;
            e.unwind_frame = Some(Frame::PLAIN);
            e.targets.push(func("f"));
            e.relocs.push(Reloc { at: 7, in_relro: false, kind: RelocKind::GotPc32, target: 0, addend: -4 });
            e.loops.push(LoopHeader { at: 5, first: 0, count: 0 });
            e.polls.push(Poll { at: 11, header: 0 });
            e.unwind.push(Row { start: 5, len: 6, landing: 13, action: Action::Cleanup });
            e.traps.push(TrapRow { at: 19, kind: TrapKind::Intrinsic, site: None, held: Held::Unknown, subject: None });
            must_ok(declare(&mut e, &BySymbol));
            e
        };

        let sealed = must_ok(seal(build_x64()));
        assert!(sealed.is_x86_64(), "Pc32/GotPc32 record must auto-tag FLAG_X86_64");
        assert!(sealed.record().is_x86_64);
        let first = encoded(&sealed, alloc);
        let view = must_ok(read(first.as_slice()));
        assert!(view.is_x86_64());
        assert_eq!(view.loop_header(0).at, 5);
        assert_eq!(view.poll(0).at, 11);
        assert_eq!(view.unwind_row(0), Row { start: 5, len: 6, landing: 13, action: Action::Cleanup });
        assert_eq!(view.trap(0).map(|row| row.at), Some(19));

        // Canonical round-trip encodes to byte-identical output.
        let again = must_ok(seal(view.to_emitted(alloc)));
        let second = encoded(&again, alloc);
        assert_eq!(first.as_slice(), second.as_slice());

        // Zero-relocation x86-64 leaf sealed via `seal_x86_64` also allows unaligned 2-byte `ud2` traps.
        let mut leaf = Emitted::new_in(alloc);
        leaf.code.extend_from_slice(&[0x48, 0x85, 0xF6, 0x75, 0x02, 0x0F, 0x0B, 0xC3]);
        leaf.traps.push(TrapRow { at: 5, kind: TrapKind::Intrinsic, site: None, held: Held::Unknown, subject: None });
        let leaf_sealed = must_ok(seal_x86_64(leaf));
        let leaf_bytes = encoded(&leaf_sealed, alloc);
        let leaf_view = must_ok(read(leaf_bytes.as_slice()));
        assert!(leaf_view.is_x86_64());
        assert_eq!(leaf_view.trap(0).map(|row| row.at), Some(5));
        let resealed = must_ok(seal(leaf_sealed.into_record()));
        assert_eq!(encoded(&resealed, alloc).as_slice(), leaf_bytes.as_slice());

        // Planted-bug control 1: same unaligned trap/loop/poll/unwind WITHOUT x86-64 flag/relocs (ARM64) is refused!
        let mut arm_trap = Emitted::new_in(alloc);
        arm_trap.code.extend_from_slice(&[0; 16]);
        arm_trap.traps.push(TrapRow { at: 5, kind: TrapKind::Intrinsic, site: None, held: Held::Unknown, subject: None });
        assert_eq!(seal(arm_trap).err(), Some(FormError::TrapOutside { at: 5 }));

        let mut arm_loop = Emitted::new_in(alloc);
        arm_loop.code.extend_from_slice(&[0; 16]);
        arm_loop.loops.push(LoopHeader { at: 6, first: 0, count: 0 });
        assert_eq!(seal(arm_loop).err(), Some(FormError::LoopOutside { at: 6 }));

        let mut arm_poll = Emitted::new_in(alloc);
        arm_poll.code.extend_from_slice(&[0; 16]);
        arm_poll.loops.push(LoopHeader { at: 0, first: 0, count: 0 });
        arm_poll.polls.push(Poll { at: 2, header: 0 });
        assert_eq!(seal(arm_poll).err(), Some(FormError::PollOutside { at: 2 }));

        let mut arm_unwind = Emitted::new_in(alloc);
        arm_unwind.code.extend_from_slice(&[0; 24]);
        arm_unwind.unwind_frame = Some(Frame::PLAIN);
        arm_unwind.unwind.push(Row { start: 10, len: 4, landing: 16, action: Action::Cleanup });
        assert!(matches!(seal(arm_unwind).err(), Some(FormError::Unwind(blaze_code::unwind::UnwindError::PadShape { start: 10, len: 4 }))));

        // Planted-bug control 2: x86-64 still refuses trap running past code (only 1 byte left for 2-byte ud2).
        let mut past_trap = build_x64();
        past_trap.traps.push(TrapRow { at: 22, kind: TrapKind::Intrinsic, site: None, held: Held::Unknown, subject: None });
        assert_eq!(seal(past_trap).err(), Some(FormError::TrapOutside { at: 22 }));

        // Planted-bug control 3: x86-64 still refuses unwind pad inside 4-byte prologue.
        let mut in_prologue = build_x64();
        in_prologue.unwind[0].start = 3;
        assert!(matches!(
            seal(in_prologue).err(),
            Some(FormError::Unwind(blaze_code::unwind::UnwindError::PadInPrologue { start: 3, prologue: 4 }))
        ));

        // Planted-bug control 4: unknown header flag bit (beyond FLAG_X86_64) is refused on read.
        let mut bad_flags = first;
        let flags_off = 16 + 4 * 19;
        let bad_word = (FLAG_X86_64 | (1 << 1)).to_le_bytes();
        bad_flags.as_mut_slice()[flags_off..flags_off + 4].copy_from_slice(&bad_word);
        // Recompute closing digest so only the flags check rejects it.
        let body = bad_flags.as_slice().len() - 32;
        let mut h = blaze_ids::Hasher::new("blaze-tier code record bzcode10 digest");
        h.update(&bad_flags.as_slice()[..body]);
        let digest = h.finish().0;
        bad_flags.as_mut_slice()[body..].copy_from_slice(&digest);
        assert_eq!(read(bad_flags.as_slice()).err(), Some(FormError::Flags { flags: FLAG_X86_64 | (1 << 1) }));
    }
}

/// In-memory JIT placement for x86-64 `Pc32` and `GotPc32`:
/// - `Pc32` (`call rel32`, `lea [rip+disp32]`) patches `target + addend - pc` (`target - (pc + 4)`)
/// - `GotPc32` routes `call/jmp [rip+disp32]` (`FF 15`/`FF 25`) to the callee's slot word (`TABLE`),
///   and `mov r64, [rip+disp32]` (`48/4C 8B`) to the target's entry thunk word (`THUNK_WORDS`)
/// - Out-of-range displacements (> ±2 GiB) and invalid GOT opcodes are refused by name.
#[test]
fn x86_64_place_patches_pc32_and_got_pc32_and_refuses_out_of_range() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        // 0..5:   E8 00 00 00 00          call g         (Pc32 at 1, addend -4 -> THUNKS + 16)
        // 5..12:  48 8D 05 00 00 00 00    lea rax, [rip] (Pc32 at 8, OWN_RELRO, addend 8 - 4 -> at.relro + 8)
        // 12..18: FF 15 00 00 00 00       call [rip + f] (GotPc32 at 14, addend -4 -> slot word TABLE)
        // 18..25: 4C 8B 25 00 00 00 00    mov r12, [rip + f] (GotPc32 at 21, addend -4 -> thunk word THUNK_WORDS)
        // 25..31: FF 25 00 00 00 00       jmp [rip + g]  (GotPc32 at 27, addend -4 -> slot word TABLE + 8)
        let mut e = Emitted::new_in(alloc);
        e.code.extend_from_slice(&[
            0xE8, 0, 0, 0, 0,
            0x48, 0x8D, 0x05, 0, 0, 0, 0,
            0xFF, 0x15, 0, 0, 0, 0,
            0x4C, 0x8B, 0x25, 0, 0, 0, 0,
            0xFF, 0x25, 0, 0, 0, 0,
        ]);
        e.relro.extend_from_slice(&[0; 16]);
        e.targets.push(func("f")); // 0
        e.targets.push(func("g")); // 1
        e.relocs.push(Reloc { at: 1, in_relro: false, kind: RelocKind::Pc32, target: 1, addend: -4 });
        e.relocs.push(Reloc { at: 8, in_relro: false, kind: RelocKind::Pc32, target: OWN_RELRO, addend: 4 });
        e.relocs.push(Reloc { at: 14, in_relro: false, kind: RelocKind::GotPc32, target: 0, addend: -4 });
        e.relocs.push(Reloc { at: 21, in_relro: false, kind: RelocKind::GotPc32, target: 0, addend: -4 });
        e.relocs.push(Reloc { at: 27, in_relro: false, kind: RelocKind::GotPc32, target: 1, addend: -4 });
        must_ok(declare(&mut e, &BySymbol));
        let sealed = must_ok(seal(e));
        let bytes = encoded(&sealed, alloc);
        let view = must_ok(read(bytes.as_slice()));

        // Local x86-64 JIT reservation within ±2 GiB small code model:
        // slot words at 0x1_0000_0000, thunk words at +64 KiB, entry thunks at +256 MiB, code at +128 MiB.
        const X64_TABLE: u64 = 0x1_0000_0000;
        const X64_THUNK_WORDS: u64 = X64_TABLE + 0x1_0000;
        const X64_THUNKS: u64 = X64_TABLE + 0x1000_0000;
        const X64_CODE: u64 = X64_TABLE + 0x0800_0000;
        struct X64Table;
        impl Words for X64Table {
            fn word(&mut self, target: Target, call: bool) -> Result<u64, ImageError> {
                let base = if call { X64_TABLE } else { X64_THUNK_WORDS };
                Ok(base + 8 * Table::index(target)?)
            }
            fn value(&mut self, target: Target) -> Result<u64, ImageError> {
                Ok(X64_THUNKS + 16 * Table::index(target)?)
            }
        }

        let at = At { code: X64_CODE + 0x100, relro: X64_CODE + 0x2000 };
        let symbol = Symbol::of_name("x64_jit_fn");
        let mut code = [0u8; 31];
        let mut relro = [0u8; 16];
        must_ok(place(&view, symbol, at, &mut X64Table, &mut code, &mut relro));

        let rip_target = |off: usize| -> u64 {
            let disp = i32::from_le_bytes([code[off], code[off + 1], code[off + 2], code[off + 3]]);
            let next_ip = at.code + must_ok(u64::try_from(off + 4));
            next_ip.wrapping_add_signed(i64::from(disp))
        };
        assert_eq!(rip_target(1), X64_THUNKS + 16, "Pc32 call rel32 must reach g's entry thunk");
        assert_eq!(rip_target(8), at.relro + 8, "Pc32 lea [rip+disp32] must reach OWN_RELRO + 8");
        assert_eq!(rip_target(14), X64_TABLE, "GotPc32 call [rip+disp32] (FF 15) must reach f's SLOT word");
        assert_eq!(rip_target(21), X64_THUNK_WORDS, "GotPc32 mov r12, [rip+disp32] (4C 8B 25) must reach f's THUNK word");
        assert_eq!(rip_target(27), X64_TABLE + 8, "GotPc32 jmp [rip+disp32] (FF 25) must reach g's SLOT word");

        // Planted-bug control 1: placement > ±2 GiB away refuses with OutOfReach!
        let far_at = At { code: X64_TABLE + 0x1_0000_0000 + 0x100, relro: X64_TABLE + 0x1_0000_2000 };
        let out_of_reach = place(&view, symbol, far_at, &mut X64Table, &mut code, &mut relro);
        assert!(
            matches!(out_of_reach, Err(blaze_code::place::PlaceError::Site(ImageError::OutOfReach { .. }))),
            "x86-64 disp32 past ±2 GiB must be refused as OutOfReach, got {out_of_reach:?}"
        );

        // Planted-bug control 2: invalid opcode before GotPc32 is refused as NotInstruction!
        let mut bad_got = Emitted::new_in(alloc);
        bad_got.code.extend_from_slice(&[0x90, 0x90, 0x90, 0, 0, 0, 0, 0xC3]);
        bad_got.targets.push(func("f"));
        bad_got.relocs.push(Reloc { at: 3, in_relro: false, kind: RelocKind::GotPc32, target: 0, addend: -4 });
        must_ok(declare(&mut bad_got, &BySymbol));
        let bad_sealed = must_ok(seal(bad_got));
        let bad_bytes = encoded(&bad_sealed, alloc);
        let bad_view = must_ok(read(bad_bytes.as_slice()));
        let mut bad_code = [0u8; 8];
        let mut empty_relro = [];
        let bad_res = place(&bad_view, symbol, at, &mut X64Table, &mut bad_code, &mut empty_relro);
        assert!(
            matches!(bad_res, Err(blaze_code::place::PlaceError::Site(ImageError::NotInstruction { .. }))),
            "GotPc32 on non-call/jmp/mov bytes must be refused as NotInstruction, got {bad_res:?}"
        );
    }
}

#[test]
fn trap_at_names_after_call_for_arm64_and_x86_64() {
    use blaze_code::trap::{ABORT, Reason, TrapAt, UNREACHABLE};

    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let callee = Symbol([0x5a; 32]);
        let mut a64 = Emitted::new_in(alloc);
        for word in [ADRP_X16, LDR_X16, BLR_X16, 0xd420_0000 | (UNREACHABLE << 5), 0xd503_201f, 0xd420_0000 | (ABORT << 5)] {
            a64.code.extend_from_slice(&word.to_le_bytes());
        }
        let t = a64.target(Target { space: Space::Func, symbol: callee });
        a64.relocs.push(Reloc { at: 0, in_relro: false, kind: RelocKind::GotPage21, target: t, addend: 0 });
        a64.relocs.push(Reloc { at: 4, in_relro: false, kind: RelocKind::GotPageOff12, target: t, addend: 0 });
        must_ok(declare(&mut a64, &BySymbol));
        let a64_bytes = encoded(&must_ok(seal(a64)), alloc);
        let a64_view = must_ok(read(a64_bytes.as_slice()));
        assert_eq!(trap_at(&a64_view, 12), Some(TrapAt { reason: Reason::Unreachable, after_call: Some(callee), construct: None }));
        assert_eq!(trap_at(&a64_view, 20), Some(TrapAt { reason: Reason::Abort, after_call: None, construct: None }));
        assert_eq!(trap_at(&a64_view, 16), None);
        assert_eq!(trap_at(&a64_view, 14), None);

        // x86-64: `call [rip+disp32]` (FF 15 ..) at 0..6 followed immediately by `ud2` (0F 0B) at 6..8.
        let mut x64 = Emitted::new_in(alloc);
        x64.is_x86_64 = true;
        x64.code.extend_from_slice(&[0xFF, 0x15, 0, 0, 0, 0, 0x0F, 0x0B, 0x90]);
        let t = x64.target(Target { space: Space::Func, symbol: callee });
        x64.relocs.push(Reloc { at: 2, in_relro: false, kind: RelocKind::GotPc32, target: t, addend: -4 });
        must_ok(declare(&mut x64, &BySymbol));
        let x64_bytes = encoded(&must_ok(seal(x64)), alloc);
        let x64_view = must_ok(read(x64_bytes.as_slice()));
        assert_eq!(trap_at(&x64_view, 6), Some(TrapAt { reason: Reason::Unreachable, after_call: Some(callee), construct: None }));
        assert_eq!(trap_at(&x64_view, 8), None);
    }
}

#[test]
fn placement_rejects_wrapped_and_overlapping_run_ranges_before_writing() {
    let alloc = blaze_own::testing::heap().alloc();
    let mut e = arm64_emitted(alloc);
    must_ok(declare(&mut e, &BySymbol));
    let bytes = encoded(&must_ok(seal(e)), alloc);
    let view = must_ok(read(bytes.as_slice()));
    for at in [
        At { code: u64::MAX - 15, relro: CODE },
        At { code: CODE, relro: u64::MAX - 7 },
        At { code: CODE, relro: CODE + 32 },
    ] {
        let mut code = [0x55; 40];
        let mut relro = [0xaa; 24];
        assert!(place(&view, Symbol::of_name("extent"), at, &mut Table, &mut code, &mut relro).is_err());
        assert_eq!(code, [0x55; 40]);
        assert_eq!(relro, [0xaa; 24]);
    }
}

#[test]
fn placement_checks_absolute_and_rip_relative_effective_addresses() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let at = At { code: 0, relro: 128 };
        let symbol = Symbol::of_name("underflow");
        for kind in [RelocKind::Abs64, RelocKind::Branch26, RelocKind::Pc32] {
            let mut e = Emitted::new_in(alloc);
            e.code.extend_from_slice(&BL.to_le_bytes());
            e.relro.extend_from_slice(&[0; 8]);
            let in_relro = kind == RelocKind::Abs64;
            let addend = if kind == RelocKind::Pc32 { -5 } else { -4 };
            e.relocs.push(Reloc { at: 0, in_relro, kind, target: OWN_CODE, addend });
            let bytes = encoded(&must_ok(seal(e)), alloc);
            let view = must_ok(read(bytes.as_slice()));
            assert!(place(&view, symbol, at, &mut Table, &mut [0; 4], &mut [0; 8]).is_err());
        }
        let mut e = Emitted::new_in(alloc);
        e.code.extend_from_slice(&RET.to_le_bytes());
        e.relro.extend_from_slice(&[0; 8]);
        e.words.push(Word { at: 0, target: OWN_CODE, addend: -1 });
        let bytes = encoded(&must_ok(seal(e)), alloc);
        let view = must_ok(read(bytes.as_slice()));
        assert!(place(&view, symbol, at, &mut Table, &mut [0; 4], &mut [0; 8]).is_err());
    }
}

#[test]
fn arm64_call_recognition_requires_two_whole_instructions_and_a_link() {
    use super::place::{calls, page_offset};

    let mut pair = [0; 8];
    pair[..4].copy_from_slice(&LDR_X16.to_le_bytes());
    pair[4..].copy_from_slice(&BLR_X16.to_le_bytes());
    assert!(calls(&pair, 0));
    assert!(!calls(&pair[..3], 0));
    assert!(!calls(&pair, u32::MAX - 3));
    pair[..4].copy_from_slice(&ADRP_X16.to_le_bytes());
    assert!(!calls(&pair, 0));

    let symbol = Symbol::of_name("branch");
    assert!(page_offset(0xf980_0000, 3, 0, 0, symbol).is_err()); // PRFM
    assert!(page_offset(0x7dc0_0000, 1, 0, 0, symbol).is_err()); // reserved SIMD
    assert!(page_offset(0x3dc0_0000, 4, 16, 0, symbol).is_ok()); // LDR Q
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        for (branch, callee) in [(BL, Some(symbol)), (0x1400_0000, None)] {
            let mut e = Emitted::new_in(alloc);
            e.code.extend_from_slice(&branch.to_le_bytes());
            e.code.extend_from_slice(&0xd420_0000u32.to_le_bytes());
            let target = e.target(Target { space: Space::Func, symbol });
            e.relocs.push(Reloc { at: 0, in_relro: false, kind: RelocKind::Branch26, target, addend: 0 });
            must_ok(declare(&mut e, &BySymbol));
            let bytes = encoded(&must_ok(seal(e)), alloc);
            let view = must_ok(read(bytes.as_slice()));
            assert_eq!(trap_at(&view, 4).map(|trap| trap.after_call), Some(callee));
        }
    }
}

#[test]
fn arm64_got_tracks_each_page_once_and_refuses_invalid_register_pairs() {
    use blaze_code::place::PlaceError;

    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let at = At { code: CODE, relro: 0 };
        let symbol = Symbol::of_name("got");
        for (page, load, space) in [
            (ADRP_X16 | 31, LDR_X16 | (31 << 5), Space::Func),
            (ADRP_X16, LDR_X16, Space::Tls),
        ] {
            let mut e = Emitted::new_in(alloc);
            let target = e.target(Target { space, symbol: func("f").symbol });
            for inst in [page, load, BLR_X16] {
                e.code.extend_from_slice(&inst.to_le_bytes());
            }
            e.relocs.push(Reloc { at: 0, in_relro: false, kind: RelocKind::GotPage21, target, addend: 0 });
            e.relocs.push(Reloc { at: 4, in_relro: false, kind: RelocKind::GotPageOff12, target, addend: 0 });
            must_ok(declare(&mut e, &super::BasicDeclares));
            let bytes = encoded(&must_ok(seal(e)), alloc);
            let view = must_ok(read(bytes.as_slice()));
            let result = place(&view, symbol, at, &mut Table, &mut [0; 12], &mut []);
            assert!(matches!(result, Err(PlaceError::Site(ImageError::NotInstruction { .. }))));
        }

        // Interleave two page registers, repeatedly loading x2 from x1.
        let mut e = Emitted::new_in(alloc);
        let f = e.target(func("f"));
        let g = e.target(func("g"));
        for (at, inst, kind, target) in [
            (0, ADRP_X1, RelocKind::GotPage21, f),
            (4, ADRP_X16, RelocKind::GotPage21, g),
            (8, LDR_X1 + 1, RelocKind::GotPageOff12, f),
            (12, LDR_X1 + 1, RelocKind::GotPageOff12, f),
            (16, LDR_X16, RelocKind::GotPageOff12, g),
        ] {
            e.code.extend_from_slice(&inst.to_le_bytes());
            e.relocs.push(Reloc { at, in_relro: false, kind, target, addend: 0 });
        }
        e.code.extend_from_slice(&BLR_X16.to_le_bytes());
        must_ok(declare(&mut e, &BySymbol));
        let bytes = encoded(&must_ok(seal(e)), alloc);
        let view = must_ok(read(bytes.as_slice()));
        let mut code = [0; 24];
        must_ok(place(&view, symbol, at, &mut Table, &mut code, &mut []));
        assert_eq!(adrp_ldr_target(inst(&code, 0), inst(&code, 12), CODE), Some(THUNK_WORDS));
        assert_eq!(adrp_ldr_target(inst(&code, 4), inst(&code, 16), CODE + 4), Some(TABLE + 8));
    }
}

#[test]
fn arm64_got_requires_the_page_register_to_survive_until_the_load() {
    use blaze_code::place::PlaceError;

    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        // Keep g's thunk within BL range so only a lost page can reject the call.
        let at = At { code: THUNKS - 0x1_0000, relro: 0 };
        let symbol = Symbol::of_name("got");
        for (base, middle, survives) in [
            (1u32, None, true),
            (1, Some(BL), false),
            (1, Some(BL | 2), false), // unrelocated bl .+8
            (1, Some(BLR_X16), false),
            (1, Some(0xD280_0001), false), // movz x1, #0
            (1, Some(0xD280_0003), true), // movz x3, #0
            (1, Some(0xF900_03E3), true), // str x3, [sp]
            (1, Some(0xF900_03E1), true), // str x1, [sp]
            (1, Some(0xB940_03E1), false), // ldr w1, [sp]
            (1, Some(0xB940_03E3), true), // ldr w3, [sp]
            (1, Some(0x3D80_03E1), true), // str q1, [sp]
            (1, Some(0x3DC0_03E1), true), // ldr q1, [sp]
            (1, Some(0xF9C0_03E3), false), // reserved unsigned-offset encoding
            (19, Some(BL), true),
            (19, Some(0x1400_0002), false), // b .+8
        ] {
            let mut e = Emitted::new_in(alloc);
            let target = e.target(func("f"));
            let page = ADRP_X0 | base;
            let load = 0xF940_0002 | (base << 5); // ldr x2, [base]
            e.code.extend_from_slice(&page.to_le_bytes());
            e.relocs.push(Reloc { at: 0, in_relro: false, kind: RelocKind::GotPage21, target, addend: 0 });
            if middle == Some(BL) {
                let other = e.target(func("g"));
                e.relocs.push(Reloc { at: 4, in_relro: false, kind: RelocKind::Branch26, target: other, addend: 0 });
            }
            let (second, third, offset) = match middle {
                Some(inst) => (inst, load, 8),
                None => (load, RET, 4),
            };
            e.code.extend_from_slice(&second.to_le_bytes());
            e.code.extend_from_slice(&third.to_le_bytes());
            e.relocs.push(Reloc { at: offset, in_relro: false, kind: RelocKind::GotPageOff12, target, addend: 0 });
            must_ok(declare(&mut e, &BySymbol));
            let bytes = encoded(&must_ok(seal(e)), alloc);
            let view = must_ok(read(bytes.as_slice()));
            let result = place(&view, symbol, at, &mut Table, &mut [0; 12], &mut []);
            if survives {
                must_ok(result);
            } else {
                assert!(matches!(result, Err(PlaceError::Site(ImageError::NotInstruction { .. }))));
            }
        }
    }
}

#[test]
fn got_cannot_use_a_redefined_page_or_a_patched_x86_opcode() {
    use blaze_code::place::PlaceError;

    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let at = At { code: CODE, relro: 0 };
        let symbol = Symbol::of_name("got");
        for (instruction, replacement) in [
            (ADRP_X1, RelocKind::Page21),
            (ADRP_X1, RelocKind::GotPage21),
            (ADD_X0 | 1, RelocKind::PageOff12 { scale: 0 }), // add x1, x0, #lo12
        ] {
            let mut e = Emitted::new_in(alloc);
            let target = e.target(func("f"));
            for (at, inst, kind) in [
                (0, ADRP_X1, RelocKind::GotPage21),
                (4, instruction, replacement),
                (8, LDR_X1, RelocKind::GotPageOff12),
            ] {
                e.code.extend_from_slice(&inst.to_le_bytes());
                e.relocs.push(Reloc { at, in_relro: false, kind, target, addend: 0 });
            }
            must_ok(declare(&mut e, &BySymbol));
            let bytes = encoded(&must_ok(seal(e)), alloc);
            let view = must_ok(read(bytes.as_slice()));
            let result = place(&view, symbol, at, &mut Table, &mut [0; 12], &mut []);
            assert!(matches!(result, Err(PlaceError::Site(ImageError::NotInstruction { .. }))));
        }

        let mut e = Emitted::new_in(alloc);
        let target = e.target(func("f"));
        e.code.extend_from_slice(&[0; 8]);
        // The first displacement writes FF 15 immediately before the second.
        e.relocs.push(Reloc { at: 0, in_relro: false, kind: RelocKind::Pc32, target: OWN_CODE, addend: 0x15ff_0000 });
        e.relocs.push(Reloc { at: 4, in_relro: false, kind: RelocKind::GotPc32, target, addend: -4 });
        must_ok(declare(&mut e, &BySymbol));
        let bytes = encoded(&must_ok(seal_x86_64(e)), alloc);
        let view = must_ok(read(bytes.as_slice()));
        let result = place(&view, symbol, at, &mut Table, &mut [0; 8], &mut []);
        assert!(matches!(result, Err(PlaceError::Site(ImageError::NotInstruction { .. }))));
    }
}

#[test]
fn tls_words_allow_negative_offsets_but_reject_signed_overflow() {
    struct Tls;
    impl Words for Tls {
        fn word(&mut self, target: Target, _call: bool) -> Result<u64, ImageError> {
            Err(ImageError::Unbound { target })
        }

        fn value(&mut self, target: Target) -> Result<u64, ImageError> {
            assert_eq!(target.space, Space::Tls);
            Ok(1)
        }
    }

    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let at = At { code: CODE, relro: TABLE };
        let symbol = Symbol::of_name("tls");
        for addend in [-2, i64::MAX] {
            let mut e = Emitted::new_in(alloc);
            e.code.extend_from_slice(&RET.to_le_bytes());
            e.relro.extend_from_slice(&[0; 8]);
            let target = e.target(Target { space: Space::Tls, symbol });
            e.words.push(Word { at: 0, target, addend });
            must_ok(declare(&mut e, &super::BasicDeclares));
            let bytes = encoded(&must_ok(seal(e)), alloc);
            let view = must_ok(read(bytes.as_slice()));
            let mut relro = [0; 8];
            let result = place(&view, symbol, at, &mut Tls, &mut [0; 4], &mut relro);
            if addend == -2 {
                must_ok(result);
                assert_eq!(i64::from_le_bytes(relro), -1);
            } else {
                assert!(result.is_err());
            }
        }
    }
}

#[test]
fn got_load_consumes_its_destination_page_even_when_it_is_the_base() {
    use blaze_code::place::PlaceError;

    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let at = At { code: CODE, relro: 0 };
        for (second, kind) in [
            (LDR_X16, RelocKind::GotPageOff12),
            (ADRP_X1, RelocKind::GotPage21),
        ] {
            let mut e = Emitted::new_in(alloc);
            let target = e.target(func("f"));
            // Either x16 overwrites its own page, or a load from x1
            // overwrites x16 before x16's first use.
            let third = if kind == RelocKind::GotPage21 { 0xf940_0030 } else { LDR_X16 };
            for (at, inst, kind) in [
                (0, ADRP_X16, RelocKind::GotPage21),
                (4, second, kind),
                (8, third, RelocKind::GotPageOff12),
                (12, LDR_X16, RelocKind::GotPageOff12),
            ] {
                e.code.extend_from_slice(&inst.to_le_bytes());
                e.relocs.push(Reloc { at, in_relro: false, kind, target, addend: 0 });
            }
            must_ok(declare(&mut e, &BySymbol));
            let bytes = encoded(&must_ok(seal(e)), alloc);
            let view = must_ok(read(bytes.as_slice()));
            let result = place(&view, Symbol::of_name("load"), at, &mut Table, &mut [0; 16], &mut []);
            assert!(matches!(result, Err(PlaceError::Site(ImageError::NotInstruction { .. }))));
        }
    }
}
