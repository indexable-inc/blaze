//! The unwind rows round-trip and every cut or broken row is refused by name; the bytes
//! [`eh::entry`] makes for three hand-built functions are read back by a reader written here
//! from the documented forms (DWARF 5 section 6.4, "Call Frame Information", with the LSB's
//! `.eh_frame` changes; the Itanium C++ ABI's exception tables), whose LSDA steps are those of
//! the pinned library's `find_eh_action` (library/std/src/sys/personality/dwarf/eh.rs,
//! nightly-2026-10-27), quoted in eh.rs. A planted bug, a pad one instruction late, is caught.

use blaze_own::cap::Vec as CapVec;
use blaze_own::{Alloc, DropWith, FixedVec, LinearGuard};

use crate::eh::{self, EhError, Placed};
use crate::record::Pad;
use crate::unwind::{self, Action, Frame, Row, UnwindError};

const ENTRY_AT: u64 = 0x7000_0000;
const CODE_AT: u64 = 0x1_0000_4000;
const PERSONALITY: u64 = 0x1_0000_0100;

#[track_caller]
fn must_ok<T, E: core::fmt::Debug>(result: Result<T, E>, what: &str) -> T {
    match result {
        Ok(value) => value,
        Err(err) => panic!("{what}: {err:?}"),
    }
}

#[track_caller]
fn must_some<T>(value: Option<T>, what: &str) -> T {
    match value {
        Some(value) => value,
        None => panic!("{what}: found None"),
    }
}

/// Encodes raw 16-byte LE pad rows (the exact section layout of `bzcode10` `ROWS`).
fn encode_raw_pads(pads: &[Pad], out: &mut CapVec<u8>) using alloc: Alloc<'_> {
    out.clear();
    out.reserve(pads.len() * 16);
    for p in pads {
        out.extend_from_slice(&p.start.to_le_bytes());
        out.extend_from_slice(&p.len.to_le_bytes());
        out.extend_from_slice(&p.landing.to_le_bytes());
        out.extend_from_slice(&p.action.to_le_bytes());
    }
}

fn row(start: u32, landing: u32, action: Action) -> Row {
    Row { start, len: 4, landing, action }
}

/// Prints `unwind rows: frame and 3 rows back as written; 3 broken words and 8 broken rows refused`.
#[test]
fn rows_round_trip_and_every_break_is_refused() {
    let alloc = blaze_own::testing::heap().alloc();
    let frame = Frame { x_pairs: 0b10001, d_pairs: 0b0010 };
    let rows = [row(24, 60, Action::Cleanup), row(40, 0, Action::Continue), row(48, 64, Action::Catch)];
    let pads = rows.map(Row::pad);
    let mut raw_bytes = LinearGuard::new(CapVec::new(), |v| v.drop_with(alloc));
    with alloc = alloc { encode_raw_pads(&pads, &mut raw_bytes) }
    let read = must_ok(unwind::from_raw_rows(Some(frame), &raw_bytes, 24 * 4, false), "decode raw unwind rows");
    assert_eq!(read.frame(), Some(frame));
    assert!((0..read.rows()).map(|i| read.row(i)).eq(rows));
    let word = must_ok(frame.word(), "encode frame word");
    assert_eq!(must_ok(Frame::of_word(word), "decode frame word"), Some(frame));

    assert_eq!(Frame::of_word(0x2000_0000), Err(UnwindError::FrameForm { word: 0x2000_0000, form: 2 }));
    assert_eq!(Frame::of_word(0x1000_0020), Err(UnwindError::FrameBits { word: 0x1000_0020 }));
    assert!(matches!(Frame { x_pairs: 0x20, d_pairs: 0 }.word(), Err(UnwindError::FrameBits { .. })));

    let pad = |start, len, landing, action| Pad { start, len, landing, action };
    let cases: [(Option<Frame>, &[Pad], UnwindError); 8] = [
        (None, &[pad(8, 4, 0, 0)], UnwindError::PadsWithoutFrame { pads: 1 }),
        (Some(Frame::PLAIN), &[pad(8, 4, 16, 9)], UnwindError::PadAction { start: 8, action: 9 }),
        (Some(Frame::PLAIN), &[pad(8, 0, 0, 0)], UnwindError::PadShape { start: 8, len: 0 }),
        (Some(Frame::PLAIN), &[pad(10, 4, 0, 0)], UnwindError::PadShape { start: 10, len: 4 }),
        (Some(Frame::PLAIN), &[pad(4, 4, 0, 0)], UnwindError::PadInPrologue { start: 4, prologue: 8 }),
        (Some(Frame::PLAIN), &[pad(8, 8, 0, 0), pad(12, 4, 0, 0)], UnwindError::PadsOverlap { start: 12 }),
        (Some(Frame::PLAIN), &[pad(8, 4, 0, 1)], UnwindError::PadLanding { start: 8, landing: 0, action: Action::Cleanup }),
        (Some(Frame::PLAIN), &[pad(8, 4, 16, 0)], UnwindError::PadLanding { start: 8, landing: 16, action: Action::Continue }),
    ];
    for (frame, pads, want) in &cases {
        with alloc = alloc { encode_raw_pads(pads, &mut raw_bytes) }
        let got = unwind::from_raw_rows(*frame, &raw_bytes, 8 * 4, false).err();
        assert_eq!(got, Some(*want), "rows {pads:?}");
    }
}

// The reader: DWARF 5 section 6.4 and the LSB's `.eh_frame`, then `find_eh_action`'s steps.

struct Bytes<'a> {
    b: &'a [u8],
    at: usize,
}

impl Bytes<'_> {
    fn u8(&mut self) -> u8 {
        self.at += 1;
        self.b[self.at - 1]
    }
    fn u32(&mut self) -> u32 {
        self.at += 4;
        u32::from_le_bytes(must_ok(self.b[self.at - 4..self.at].try_into(), "four bytes for u32"))
    }
    fn u64(&mut self) -> u64 {
        self.at += 8;
        u64::from_le_bytes(must_ok(self.b[self.at - 8..self.at].try_into(), "eight bytes for u64"))
    }
    fn uleb(&mut self) -> u64 {
        must_ok(blaze_leb128::read_u64(self.b, &mut self.at), "a ULEB128")
    }
    fn sleb(&mut self) -> i64 {
        must_ok(blaze_leb128::read_i64(self.b, &mut self.at), "an SLEB128")
    }
}

/// What the reader found for one pc: the frame address rule, the saved registers' offsets from
/// it, and the FDE's facts.
#[derive(Debug)]
struct Unwound {
    cfa: (u64, i64),
    // FP/LR, five integer pairs and four floating-point pairs cover both ABIs.
    saved: FixedVec<(u64, i64), 20>,
    pc_begin: u64,
    pc_range: u64,
    personality: Option<u64>,
    lsda: Option<u64>,
}

/// Reads the run of entries in `b` (at `ENTRY_AT`): one CIE, one FDE, then a zero length; runs
/// the CIE's and the FDE's instructions up to `pc`.
fn unwind_at(b: &[u8], pc: u64) -> Unwound {
    let mut r = Bytes { b, at: 0 };
    let cie_len = must_ok(usize::try_from(r.u32()), "CIE length fits usize");
    let cie_end = 4 + cie_len;
    assert_eq!(r.u32(), 0, "CIE id");
    assert_eq!(r.u8(), 1, "CIE version");
    let aug_start = r.at;
    while r.u8() != 0 {}
    let aug = &b[aug_start..r.at - 1];
    let code_align = r.uleb();
    let data_align = r.sleb();
    let ret_reg = r.uleb();
    assert!(ret_reg == 30 || ret_reg == 16, "unexpected return address register {ret_reg}");
    assert_eq!(aug[0], b'z');
    let aug_len = must_ok(usize::try_from(r.uleb()), "CIE augmentation length fits usize");
    let aug_end = r.at + aug_len;
    let mut personality = None;
    let mut has_lsda = false;
    for &c in &aug[1..] {
        match c {
            b'P' => {
                assert_eq!(r.u8(), eh::ABSPTR);
                personality = Some(r.u64());
            }
            b'L' => {
                assert_eq!(r.u8(), eh::ABSPTR);
                has_lsda = true;
            }
            b'R' => assert_eq!(r.u8(), eh::ABSPTR),
            other => panic!("augmentation letter {}", char::from(other)),
        }
    }
    assert_eq!(r.at, aug_end);
    let cie_program = (r.at, cie_end);
    r.at = cie_end;
    let fde = r.at;
    let fde_len = must_ok(usize::try_from(r.u32()), "FDE length fits usize");
    let fde_end = fde + 4 + fde_len;
    let back = must_ok(usize::try_from(r.u32()), "CIE pointer offset fits usize");
    assert_eq!(fde + 4 - back, 0, "the FDE's CIE pointer reaches its CIE");
    let pc_begin = r.u64();
    let pc_range = r.u64();
    let aug_len = must_ok(usize::try_from(r.uleb()), "FDE augmentation length fits usize");
    let lsda = match has_lsda {
        true => {
            assert_eq!(aug_len, 8);
            Some(r.u64())
        }
        false => {
            assert_eq!(aug_len, 0);
            None
        }
    };
    let fde_program = (r.at, fde_end);
    let terminator = must_ok(b[fde_end..fde_end + 4].try_into(), "four bytes for the terminator");
    assert_eq!(u32::from_le_bytes(terminator), 0, "the run ends");
    let mut cfa = (0u64, 0i64);
    let mut saved = FixedVec::<(u64, i64), 20>::new();
    let mut loc = pc_begin;
    'run: for (start, end) in [cie_program, fde_program] {
        let mut p = Bytes { b, at: start };
        while p.at < end {
            let op = p.u8();
            match (op & 0xc0, op) {
                (0x40, _) => {
                    loc += u64::from(op & 0x3f) * code_align;
                    if loc > pc {
                        break 'run;
                    }
                }
                (0x80, _) => {
                    let off = p.uleb().cast_signed() * data_align;
                    saved.retain(|s| s.0 != u64::from(op & 0x3f));
                    must_ok(saved.push((u64::from(op & 0x3f), off)), "saved register count");
                }
                (_, eh::CFA_OFFSET_EXTENDED) => {
                    let reg = p.uleb();
                    let off = p.uleb().cast_signed() * data_align;
                    saved.retain(|s| s.0 != reg);
                    must_ok(saved.push((reg, off)), "saved register count");
                }
                (_, eh::CFA_DEF_CFA) => cfa = (p.uleb(), p.uleb().cast_signed()),
                (_, eh::CFA_DEF_CFA_REGISTER) => cfa.0 = p.uleb(),
                (_, eh::CFA_DEF_CFA_OFFSET) => cfa.1 = p.uleb().cast_signed(),
                (_, eh::CFA_NOP) => {}
                _ => panic!("call frame instruction {op:#x}"),
            }
        }
    }
    // Registers are unique (each is retained out before it is pushed), so unstable is exact.
    saved.sort_unstable();
    Unwound { cfa, saved, pc_begin, pc_range, personality, lsda }
}

/// `EHAction`, as `find_eh_action` gives it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Found {
    None,
    Cleanup(u64),
    Catch(u64),
    Filter(u64),
    Terminate,
}

/// `find_eh_action` over the LSDA at address `lsda` in `b` (at `ENTRY_AT`), for a call whose
/// return address is `ret`: `ip` is `ret - 1` ("The return address points 1 byte past the call
/// instruction").
fn find_action(b: &[u8], lsda: u64, func_start: u64, ret: u64) -> Found {
    let ip = ret - 1;
    let mut r = Bytes { b, at: must_ok(usize::try_from(lsda - ENTRY_AT), "LSDA offset fits usize") };
    let start_encoding = r.u8();
    assert_eq!(start_encoding, eh::OMIT);
    let lpad_base = func_start;
    let ttype_encoding = r.u8();
    if ttype_encoding != eh::OMIT {
        r.uleb();
    }
    let call_site_encoding = r.u8();
    assert_eq!(call_site_encoding, eh::UDATA4);
    let call_site_table_length = must_ok(usize::try_from(r.uleb()), "call-site table length fits usize");
    let action_table = r.at + call_site_table_length;
    while r.at < action_table {
        let cs_start = u64::from(r.u32());
        let cs_len = u64::from(r.u32());
        let cs_lpad = u64::from(r.u32());
        let cs_action_entry = r.uleb();
        if ip < func_start + cs_start {
            break;
        }
        if ip < func_start + cs_start + cs_len {
            if cs_lpad == 0 {
                return Found::None;
            }
            let lpad = lpad_base + cs_lpad;
            if cs_action_entry == 0 {
                return Found::Cleanup(lpad);
            }
            let offset = must_ok(usize::try_from(cs_action_entry), "action entry offset fits usize");
            let mut a = Bytes { b, at: action_table + offset - 1 };
            let ttype_index = a.sleb();
            let next_action = a.sleb();
            return match (next_action, ttype_index) {
                (n, _) if n != 0 => Found::Catch(lpad),
                (_, 0) => Found::Cleanup(lpad),
                (_, t) if t > 0 => Found::Catch(lpad),
                _ => Found::Filter(lpad),
            };
        }
    }
    Found::Terminate
}

/// What each row's call should find: `Found` for an unwind out of the call at `start`.
fn expected(row: Row) -> Found {
    let lpad = CODE_AT + u64::from(row.landing);
    match row.action {
        Action::Continue => Found::None,
        Action::Cleanup => Found::Cleanup(lpad),
        Action::Catch => Found::Catch(lpad),
        Action::Terminate => Found::Filter(lpad),
    }
}

/// Builds `rows`' entry (its pads written as `planted` says) and checks every call: each row's
/// call (its return address the instruction after it) finds its action; a call at `unlisted`
/// finds `Terminate`. Gives the first mismatch.
fn check(insts: u32, frame: Frame, rows: &[Row], planted: &[Row], unlisted: &[u32]) -> Result<Unwound, (u32, Found, Found)> {
    let alloc = blaze_own::testing::heap().alloc();
    let read = must_ok(unwind::of_rows(Some(frame), planted, insts * 4), "validate planted unwind rows");
    let mut out = LinearGuard::new(CapVec::new(), |v| v.drop_with(alloc));
    let placed = Placed { entry_at: ENTRY_AT, code_at: CODE_AT, personality: Some(PERSONALITY) };
    let made = must_ok(eh::entry(&read, placed, &mut (&mut *out, alloc)), "encode unwind entry");
    let b = out;
    let body = unwind_at(&b, CODE_AT + u64::from(frame.prologue()));
    assert_eq!((body.pc_begin, body.pc_range), (CODE_AT, u64::from(insts) * 4));
    assert_eq!(body.lsda, made.lsda.map(|at| ENTRY_AT + must_ok(u64::try_from(at), "LSDA offset fits u64")));
    for r in rows {
        let found = match body.lsda {
            Some(lsda) => find_action(&b, lsda, body.pc_begin, CODE_AT + u64::from(r.start + r.len)),
            None => Found::None,
        };
        if found != expected(*r) {
            return Err((r.start, found, expected(*r)));
        }
    }
    for &at in unlisted {
        let lsda = must_some(body.lsda, "expected LSDA address");
        let found = find_action(&b, lsda, body.pc_begin, CODE_AT + u64::from(at) + 4);
        if found != Found::Terminate {
            return Err((at, found, Found::Terminate));
        }
    }
    Ok(body)
}

/// Prints `eh: 3 functions' CIE, FDE and LSDA read back as the personality reads them`.
#[test]
fn three_functions_read_back() {
    let alloc = blaze_own::testing::heap().alloc();
    // One: a frame and no pads: `zR`, no personality, no LSDA.
    let read = must_ok(unwind::of_rows(Some(Frame::PLAIN), &[], 8 * 4), "validate plain frame");
    let mut out = LinearGuard::new(CapVec::new(), |v| v.drop_with(alloc));
    let placed = Placed { entry_at: ENTRY_AT, code_at: CODE_AT, personality: None };
    let made = must_ok(eh::entry(&read, placed, &mut (&mut *out, alloc)), "encode plain frame entry");
    assert_eq!(made.lsda, None);
    let at0 = unwind_at(&out, CODE_AT);
    assert_eq!((at0.cfa, at0.saved.len(), at0.personality, at0.lsda), ((31, 0), 0, None, None));
    let at1 = unwind_at(&out, CODE_AT + 4);
    assert_eq!((at1.cfa, &at1.saved[..]), ((31, 16), &[(29, -16), (30, -8)][..]));
    let body = unwind_at(&out, CODE_AT + 20);
    assert_eq!((body.cfa, &body.saved[..]), ((29, 16), &[(29, -16), (30, -8)][..]));

    // Two: a cleanup and a call that unwinds on; the call at 32 has no row.
    let rows = [row(12, 0, Action::Continue), row(20, 40, Action::Cleanup)];
    let body = must_ok(check(16, Frame::PLAIN, &rows, &rows, &[32]), "check cleanup and continue actions");
    assert_eq!(body.personality, Some(PERSONALITY));

    // Three: saved pairs, a catch, a terminate and a cleanup.
    let frame = Frame { x_pairs: 0b101, d_pairs: 0b1 };
    let rows = [row(24, 60, Action::Catch), row(36, 72, Action::Terminate), row(48, 64, Action::Cleanup)];
    let body = must_ok(check(20, frame, &rows, &rows, &[52]), "check saved pairs and actions");
    let want = [(19, -24), (20, -32), (23, -40), (24, -48), (29, -16), (30, -8), (72, -56), (73, -64)];
    assert_eq!((body.cfa, &body.saved[..]), ((29, 16), &want[..]));

    // No frame, no entry; a landing with no routine, refused.
    let read = must_ok(unwind::of_rows(None, &[], 4 * 4), "validate empty rows without a frame");
    assert_eq!(eh::entry(&read, placed, &mut (&mut *out, alloc)), Err(EhError::NoFrame));
    let one_row = [row(20, 40, Action::Cleanup)];
    let read = must_ok(unwind::of_rows(Some(Frame::PLAIN), &one_row, 16 * 4), "validate cleanup row");
    assert_eq!(eh::entry(&read, placed, &mut (&mut *out, alloc)), Err(EhError::NoPersonality));
}

#[test]
fn x86_64_eh_entry_encodes_sysv_amd64_cfa_and_lsda() {
    let alloc = blaze_own::testing::heap().alloc();
    // Saved rbx (bit 0) + r12 (bit 1): prologue is push rbp (1) + mov rbp,rsp (3) + push rbx (1) + push r12 (2) = 7 bytes.
    let frame = Frame { x_pairs: 0b00011, d_pairs: 0 };
    assert_eq!(frame.x64_prologue(), 7);
    let rows = [Row { start: 7, len: 5, landing: 19, action: Action::Cleanup }];
    let u = must_ok(unwind::of_rows_x86_64(Some(frame), &rows, 32), "validate x86-64 unwind rows");
    let mut out = LinearGuard::new(CapVec::new(), |v| v.drop_with(alloc));
    let placed = Placed { entry_at: ENTRY_AT, code_at: CODE_AT, personality: Some(PERSONALITY) };
    let made = must_ok(eh::entry(&u, placed, &mut (&mut *out, alloc)), "encode x86-64 entry");
    let entry_state = unwind_at(&out, CODE_AT);
    assert_eq!((entry_state.cfa, &entry_state.saved[..]), ((7, 8), &[(16, -8)][..]));
    let after_push_rbp = unwind_at(&out, CODE_AT + 1);
    assert_eq!((after_push_rbp.cfa, &after_push_rbp.saved[..]), ((7, 16), &[(6, -16), (16, -8)][..]));
    let body = unwind_at(&out, CODE_AT + 7);
    assert_eq!((body.cfa, &body.saved[..]), ((6, 16), &[(3, -24), (6, -16), (12, -32), (16, -8)][..]));
    assert_eq!(body.lsda, made.lsda.map(|at| ENTRY_AT + must_ok(u64::try_from(at), "LSDA offset fits u64")));
    let lsda = must_some(body.lsda, "expected LSDA address");
    assert_eq!(find_action(&out, lsda, CODE_AT, CODE_AT + 12), Found::Cleanup(CODE_AT + 19));
}

/// Prints `eh: a pad one instruction late is caught: the call at 20 finds Terminate, not Cleanup(..)`.
#[test]
fn a_pad_one_instruction_late_is_caught() {
    let rows = [row(20, 40, Action::Cleanup)];
    let late = [Row { start: 24, ..rows[0] }];
    must_ok(check(16, Frame::PLAIN, &rows, &rows, &[]), "check original cleanup row");
    let caught = match check(16, Frame::PLAIN, &rows, &late, &[]) {
        Err(mismatch) => mismatch,
        Ok(body) => panic!("expected a mismatch for the late pad: {body:?}"),
    };
    assert_eq!(caught, (20, Found::Terminate, Found::Cleanup(CODE_AT + 40)));
}

#[test]
fn placed_ranges_must_fit_through_the_end_of_the_entry() {
    let alloc = blaze_own::testing::heap().alloc();
    let mut out = LinearGuard::new(CapVec::new(), |v| v.drop_with(alloc));
    let plain = must_ok(unwind::of_rows(Some(Frame::PLAIN), &[], 32), "validate plain frame");
    let placed = Placed { entry_at: ENTRY_AT, code_at: u64::MAX - 31, personality: None };
    assert_eq!(eh::entry(&plain, placed, &mut (&mut *out, alloc)), Err(EhError::TooLarge { what: "code end" }));
    let placed = Placed { entry_at: u64::MAX - 7, code_at: CODE_AT, personality: None };
    assert_eq!(eh::entry(&plain, placed, &mut (&mut *out, alloc)), Err(EhError::TooLarge { what: "entry end" }));

    // Ten rows take 130 bytes, crossing the first ULEB length boundary.
    let mut rows = [row(8, 48, Action::Catch); 10];
    for (i, r) in rows.iter_mut().enumerate() {
        r.start += 4 * must_ok(u32::try_from(i), "row index fits u32");
    }
    let u = must_ok(unwind::of_rows(Some(Frame::PLAIN), &rows, 52), "validate ten catch rows");
    let mut at = Placed { entry_at: ENTRY_AT, code_at: CODE_AT, personality: Some(PERSONALITY) };
    let made = must_ok(eh::entry(&u, at, &mut (&mut *out, alloc)), "encode ten catch rows");
    let offset = must_some(made.lsda, "expected LSDA offset");
    let lsda = ENTRY_AT + must_ok(u64::try_from(offset), "LSDA offset fits u64");
    assert_eq!(find_action(&out, lsda, CODE_AT, CODE_AT + 48), Found::Catch(CODE_AT + 48));
    at.entry_at = u64::MAX - must_ok(u64::try_from(out.len()), "entry length fits u64");
    assert_eq!(eh::entry(&u, at, &mut (&mut *out, alloc)), Ok(made));
    at.entry_at += 1;
    assert_eq!(eh::entry(&u, at, &mut (&mut *out, alloc)), Err(EhError::TooLarge { what: "entry end" }));
}

#[test]
#[should_panic(expected = "invalid AArch64 frame bits")]
fn a64_program_rejects_unknown_saves() {
    let alloc = blaze_own::testing::heap().alloc();
    let mut out = LinearGuard::new(CapVec::new(), |v| v.drop_with(alloc));
    eh::frame_program(Frame { x_pairs: 32, d_pairs: 0 }, &mut (&mut *out, alloc));
}

#[test]
#[should_panic(expected = "System V AMD64 has no saved D pairs")]
fn x64_program_rejects_arm_saves() {
    let alloc = blaze_own::testing::heap().alloc();
    let mut out = LinearGuard::new(CapVec::new(), |v| v.drop_with(alloc));
    eh::x64_frame_program(Frame { x_pairs: 0, d_pairs: 1 }, &mut (&mut *out, alloc));
}
