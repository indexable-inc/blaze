//! THE ONE HOME of the trap codes blaze's generated code carries (rule 30), and what each means
//! when a run dies on one (rule 19: a crash names the thing).
//!
//! A trap in a code record is an AArch64 `brk #imm16`: LIR's `trap code` is its own immediate
//! (blaze-emit pass.rs refuses a LIR code at or past [`DIV_ZERO`]), and the emitter's own traps
//! (`unreachable`, a division's checks) take the codes from [`DIV_ZERO`] up. So the reason a
//! program stopped on a trap is read from the instruction it stopped on. WHICH construct an
//! `unreachable` ends is not in the instruction: the record's trap table holds it (record.rs
//! `TrapRow`, data only, the key unchanged by it). What a code means is [`Reason`]; what a trap
//! at an offset of a record is, with the call it follows when it ends a call to a fn that never
//! returns and its trap row, is [`at`].
//!
//! Every producer names its code from here: blaze-emit's `BRK_*`, blaze-build's
//! `ABORT_TRAP`, `NO_MEMORY_TRAP`, `SET_FAILED_TRAP` and `BAD_ROW_TRAP`. blaze-lir's coroutine
//! codes (`RESUMED_TRAP`, `TAG_TRAP`) are held equal to [`ASYNC_RESUMED`] and [`NO_STATE`] by
//! blaze-emit's trap_codes_tests.rs (blaze-lir depends on no crate that could hold them).

use crate::record::{Symbol, TrapRow};

/// `core::intrinsics::abort` (and `abort_immediate`), and a zero-sized `offset_from`.
pub const ABORT: u32 = 0xfe00;
/// A thread's thread-local table or copy could not be allocated (blaze-build tls.rs).
pub const NO_MEMORY: u32 = 0xfe01;
/// `pthread_setspecific` failed in the thread-local getter (blaze-build tls/index.rs).
pub const SET_FAILED: u32 = 0xfe02;
/// A thread-local descriptor's row whose initial bytes exceed its size (blaze-build
/// tls/index.rs).
pub const BAD_ROW: u32 = 0xfe03;
/// `pthread_key_create` failed during thread-local startup (blaze-export start.rs).
pub const KEY_CREATE_FAILED: u32 = 0xfe04;
/// A coroutine's `poll` of a state that returned or panicked (blaze-lir coroutine.rs
/// `RESUMED_TRAP`).
pub const ASYNC_RESUMED: u32 = 0xfe10;
/// A coroutine's tag that names no state (blaze-lir coroutine.rs `TAG_TRAP`).
pub const NO_STATE: u32 = 0xfe11;
/// The tenant exhausted its deterministic instruction budget.
pub const OUT_OF_FUEL: u32 = 0xfe12;
/// A division or remainder by zero (the emitter's check).
pub const DIV_ZERO: u32 = 0xff00;
/// A signed division of the least value by -1 (the emitter's check).
pub const DIV_OVERFLOW: u32 = 0xff01;
/// LIR's `unreachable`: a point the compiler was told is never reached.
pub const UNREACHABLE: u32 = 0xff02;

/// What a trap code means.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Reason {
    Abort,
    NoMemory,
    SetFailed,
    BadRow,
    KeyCreateFailed,
    AsyncResumed,
    NoState,
    OutOfFuel,
    DivZero,
    DivOverflow,
    Unreachable,
    /// A code no producer of this tree names: a LIR `trap` written with a code of its own.
    Other(u32),
}

impl Reason {
    /// All assigned trap reasons in ascending code order.
    pub const ALL_KNOWN: [Reason; 11] = [
        Self::Abort,
        Self::NoMemory,
        Self::SetFailed,
        Self::BadRow,
        Self::KeyCreateFailed,
        Self::AsyncResumed,
        Self::NoState,
        Self::OutOfFuel,
        Self::DivZero,
        Self::DivOverflow,
        Self::Unreachable,
    ];

    pub const fn of(code: u32) -> Reason {
        match code {
            ABORT => Reason::Abort,
            NO_MEMORY => Reason::NoMemory,
            SET_FAILED => Reason::SetFailed,
            BAD_ROW => Reason::BadRow,
            KEY_CREATE_FAILED => Reason::KeyCreateFailed,
            ASYNC_RESUMED => Reason::AsyncResumed,
            NO_STATE => Reason::NoState,
            OUT_OF_FUEL => Reason::OutOfFuel,
            DIV_ZERO => Reason::DivZero,
            DIV_OVERFLOW => Reason::DivOverflow,
            UNREACHABLE => Reason::Unreachable,
            other => Reason::Other(other),
        }
    }

    /// The code itself.
    pub const fn code(self) -> u32 {
        match self {
            Reason::Abort => ABORT,
            Reason::NoMemory => NO_MEMORY,
            Reason::SetFailed => SET_FAILED,
            Reason::BadRow => BAD_ROW,
            Reason::KeyCreateFailed => KEY_CREATE_FAILED,
            Reason::AsyncResumed => ASYNC_RESUMED,
            Reason::NoState => NO_STATE,
            Reason::OutOfFuel => OUT_OF_FUEL,
            Reason::DivZero => DIV_ZERO,
            Reason::DivOverflow => DIV_OVERFLOW,
            Reason::Unreachable => UNREACHABLE,
            Reason::Other(code) => code,
        }
    }

    /// The symbolic name of the trap code, or `OTHER` for an unnamed code.
    pub const fn symbol_name(self) -> &'static str {
        match self {
            Self::Abort => "ABORT",
            Self::NoMemory => "NO_MEMORY",
            Self::SetFailed => "SET_FAILED",
            Self::BadRow => "BAD_ROW",
            Self::KeyCreateFailed => "KEY_CREATE_FAILED",
            Self::AsyncResumed => "ASYNC_RESUMED",
            Self::NoState => "NO_STATE",
            Self::OutOfFuel => "OUT_OF_FUEL",
            Self::DivZero => "DIV_ZERO",
            Self::DivOverflow => "DIV_OVERFLOW",
            Self::Unreachable => "UNREACHABLE",
            Self::Other(_) => "OTHER",
        }
    }

    /// What it says in a report.
    pub const fn says(self) -> &'static str {
        match self {
            Reason::Abort => "an abort (`core::intrinsics::abort`: a panic with no unwinder, a `#[panic_handler]` that aborts, or Rust std's `process::abort`)",
            Reason::NoMemory => "a thread's thread-local table could not be allocated",
            Reason::SetFailed => "`pthread_setspecific` failed in the thread-local getter",
            Reason::BadRow => "a thread-local descriptor row is malformed (its initial bytes exceed its size)",
            Reason::KeyCreateFailed => "`pthread_key_create` failed during thread-local startup",
            Reason::AsyncResumed => "a coroutine (`async fn`) resumed after it completed or panicked",
            Reason::NoState => "a coroutine's state tag names no state",
            Reason::DivZero => "a division or remainder by zero",
            Reason::DivOverflow => "a signed division overflowed (the least value by -1)",
            Reason::Unreachable => "an `unreachable` reached (code the compiler holds is never run)",
            Reason::Other(_) => "a `trap` with a code no producer of blaze names",
            Reason::OutOfFuel => "the tenant exhausted its deterministic instruction budget",
        }
    }
}

// Reject duplicate or out-of-order assignments even in builds without tests.
const _: () = {
    let mut known: &[Reason] = &Reason::ALL_KNOWN;
    while let [first, rest @ ..] = known {
        if let [second, ..] = rest {
            assert!(first.code() < second.code());
        }
        known = rest;
    }
};

/// The immediate of `brk #imm16`, when `word` is one.
pub const fn brk(word: u32) -> Option<u32> {
    if word & 0xffe0_001f == 0xd420_0000 {
        Some((word >> 5) & 0xffff)
    } else {
        None
    }
}

/// Whether `word` is `blr xN`.
pub const fn is_blr(word: u32) -> bool {
    word & 0xffff_fc1f == 0xd63f_0000
}

/// Whether `bytes` starts with an x86-64 `ud2` trap instruction (`0x0f 0x0b`).
pub fn is_ud2(bytes: &[u8]) -> bool {
    matches!(bytes, [0x0f, 0x0b, ..])
}

/// A trap found at an offset of a record's code.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TrapAt {
    pub reason: Reason,
    /// The fn whose call ends just before the trap: the call returned, and the code after it
    /// is a trap (the callee's type says it never returns, or the call is an abort's). `None`
    /// when the instruction before the trap is not one of the record's call sites.
    pub after_call: Option<Symbol>,
    /// The record's trap row for the trap instruction (WHICH construct it ends), when it has one.
    pub construct: Option<TrapRow>,
}

#[cfg(test)]
mod tests {
    use super::{
        ABORT, ASYNC_RESUMED, BAD_ROW, DIV_OVERFLOW, DIV_ZERO, KEY_CREATE_FAILED, NO_MEMORY,
        NO_STATE, OUT_OF_FUEL, Reason, SET_FAILED, UNREACHABLE, brk, is_blr, is_ud2,
    };

    #[test]
    fn known_reasons_match_the_trap_table() {
        let cases = [
            (0xfe00, "ABORT"),
            (0xfe01, "NO_MEMORY"),
            (0xfe02, "SET_FAILED"),
            (0xfe03, "BAD_ROW"),
            (0xfe04, "KEY_CREATE_FAILED"),
            (0xfe10, "ASYNC_RESUMED"),
            (0xfe11, "NO_STATE"),
            (0xfe12, "OUT_OF_FUEL"),
            (0xff00, "DIV_ZERO"),
            (0xff01, "DIV_OVERFLOW"),
            (0xff02, "UNREACHABLE"),
        ];
        assert_eq!(Reason::ALL_KNOWN.len(), cases.len());
        for (i, (&reason, expected)) in Reason::ALL_KNOWN.iter().zip(cases).enumerate() {
            let name = reason.symbol_name();
            assert_eq!((reason.code(), name), expected);
            assert_eq!(Reason::of(reason.code()), reason);
            assert!(!name.is_empty());
            assert_ne!(name, "OTHER");
            assert!(Reason::ALL_KNOWN.iter().take(i).all(|prior| prior.symbol_name() != name));
            assert!(!reason.says().is_empty());
        }
    }

    /// `brk #imm`, `blr xN`, and `ud2` are told from other encodings; each named code reads back
    /// as itself and an unnamed one as `Other`.
    #[test]
    fn trap_codes_read_back_from_their_instructions() {
        for (code, reason, name) in [
            (ABORT, Reason::Abort, "ABORT"),
            (NO_MEMORY, Reason::NoMemory, "NO_MEMORY"),
            (SET_FAILED, Reason::SetFailed, "SET_FAILED"),
            (BAD_ROW, Reason::BadRow, "BAD_ROW"),
            (KEY_CREATE_FAILED, Reason::KeyCreateFailed, "KEY_CREATE_FAILED"),
            (ASYNC_RESUMED, Reason::AsyncResumed, "ASYNC_RESUMED"),
            (NO_STATE, Reason::NoState, "NO_STATE"),
            (OUT_OF_FUEL, Reason::OutOfFuel, "OUT_OF_FUEL"),
            (DIV_ZERO, Reason::DivZero, "DIV_ZERO"),
            (DIV_OVERFLOW, Reason::DivOverflow, "DIV_OVERFLOW"),
            (UNREACHABLE, Reason::Unreachable, "UNREACHABLE"),
            (7, Reason::Other(7), "OTHER"),
        ] {
            let word = 0xd420_0000 | (code << 5);
            assert_eq!(brk(word), Some(code), "brk #{code:#x}");
            assert_eq!(Reason::of(code), reason);
            assert_eq!(Reason::of(code).code(), code);
            assert_eq!(reason.symbol_name(), name);
        }
        // `ret` and `nop` are no traps.
        assert_eq!(brk(0xd65f_03c0), None);
        assert_eq!(brk(0xd503_201f), None);
        assert!(is_blr(0xd63f_0200), "blr x16");
        assert!(!is_blr(0xd65f_03c0), "ret is no call");
        assert!(is_ud2(&[0x0f, 0x0b, 0x90]), "ud2");
        assert!(!is_ud2(&[0x90, 0xc3]), "nop; ret is no ud2");
    }
}
