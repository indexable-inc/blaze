//! Both Fast and the cell emitter take a routine table for an `f128` add. Each record
//! names `__addtf3` and runs with that routine bound. An empty table must produce a
//! legalization error naming the missing routine.

use crate::test_support::{must_ok, must_ok_msg};
use blaze_code::image::ImageError;
use blaze_code::place::{At, PlaceError, Words};
use blaze_code::record::{Space, Symbol, Target};
use blaze_launch_rt::exec::Executable;
use blaze_lir::legalize::{LegalizeError, SoftFloat};
use blaze_lir::{Flags, Op, Ty};
use blaze_own::Alloc;
use blaze_tier::record::{encoded, place, read, seal};
use blaze_tier::{Emitted, Machine, Named, Names, Outside, RoutinePlaces};

use super::{POLL_PAGE_ROOM, carve_poll_page, host_arm64};
use crate::POLL_PAGE;
use crate::tests::{addr_u64, one};
use crate::{EmitProfile, Isa, Os, RecordEmitError, emit_opt_record_with_profile, emit_record};

// SAFETY: compiler_builtins passes binary128 in q0 and q1, returning q0 on AArch64.
unsafe extern "C" {
    fn __addtf3(a: f128, b: f128) -> f128;
}

/// 1.0, 2.0 and 3.0 as binary128 bits (quad_run_tests.rs's table: exponent bias 16383).
const ONE: u128 = 0x3fff << 112;
const TWO: u128 = 0x4000 << 112;
const THREE: u128 = 0x4000_8 << 108;

/// The caller's names: every routine `routines` binds is the function reference at its place,
/// named by its C name; nothing else is named (the function under test names nothing itself).
struct Quad {
    routines: RoutinePlaces,
}

impl Quad {
    /// Bind each routine at its index in the routine mask.
    fn all() -> Quad {
        let mut routines = RoutinePlaces::NONE;
        for r in SoftFloat::ALL {
            routines.bind(r, r.bit().trailing_zeros());
        }
        Quad { routines }
    }

    /// No routine bound: the control.
    fn none() -> Quad {
        Quad { routines: RoutinePlaces::NONE }
    }
}

impl Names for Quad {
    fn name(&self, of: Outside) -> Option<Named<'_>> {
        match of {
            Outside::Func(place) => SoftFloat::ALL.into_iter().find(|&r| self.routines.place(r) == Some(place)).map(|r| Named::C(r.symbol())),
            Outside::Static(_) | Outside::Vtable(_) | Outside::Tls(_) | Outside::TlsDesc | Outside::TlsGetter => None,
        }
    }

    fn routines(&self) -> RoutinePlaces {
        self.routines
    }
}

/// `fn(a: f128, b: f128) -> f128 { a + b }`.
fn add() -> blaze_lir::Func<impl core::alloc::Allocator + Clone> {
    one(&[Ty::F128, Ty::F128], Ty::F128, |b, v| b.binary(Op::Fadd, Flags::NONE, v[0], v[1]))
}

/// The cell emitter's target for the same host as the Fast profile.
fn isa(machine: Machine) -> Isa {
    let os = match machine.os {
        blaze_tier::Os::MacOs => Os::MacOs,
        blaze_tier::Os::Linux => Os::Linux,
        blaze_tier::Os::Windows => Os::Windows,
        blaze_tier::Os::Device => panic!("the routine test requires a host target"),
    };
    Isa { arch: machine.arch, lse: machine.features & Machine::LSE != 0, os }
}

/// `e` sealed and encoded: the bytes two records are compared by.
fn bytes(e: Emitted<'static>, what: &str) -> blaze_tier::record::RecordBytes<'static> {
    let sealed = seal(e).unwrap_or_else(|error| panic!("{what}: the record does not seal: {error}"));
    encoded(&sealed, Alloc::global())
}

/// The run's answers: the poll page and `__addtf3` by their C names, the routine through one
/// import word; anything else is unbound, by name.
struct Bound {
    page: u64,
    /// The address of the 8-byte word holding `__addtf3`'s address.
    word: u64,
}

fn is_c(target: Target, name: &str) -> bool {
    target.space == Space::Outside && target.symbol == Symbol::of_name(name)
}

impl Words for Bound {
    fn word(&mut self, target: Target, _call: bool) -> Result<u64, ImageError> {
        match is_c(target, SoftFloat::AddTf3.symbol()) {
            true => Ok(self.word),
            false => Err(ImageError::Unbound { target }),
        }
    }

    fn value(&mut self, target: Target) -> Result<u64, ImageError> {
        if is_c(target, POLL_PAGE) {
            return Ok(self.page);
        }
        match is_c(target, SoftFloat::AddTf3.symbol()) {
            true => Ok(addr_u64(__addtf3 as *const ())),
            false => Err(ImageError::Unbound { target }),
        }
    }
}

/// `record` read and placed by the one new placer: its code where it runs, then in the data its
/// relro part 8-aligned and the import word after it.
fn placed(record: &[u8], name: &str) -> Executable {
    let view = read(record).unwrap_or_else(|error| panic!("the {name} tier's record does not read back: {error}"));
    let relro_len = view.relro().len();
    let align = 1usize << view.relro_align();
    let symbol = Symbol::of_name("blaze-emit tier_tests::routines: the f128 add");
    let mut done: Result<(), PlaceError> = Ok(());
    let exec = must_ok_msg(Executable::written(view.code().len(), POLL_PAGE_ROOM + relro_len + align + 16, |code, data| {
        let (page, rest) = carve_poll_page(data);
        let skip = (align - rest.as_ptr().addr() % align) % align;
        let word_at = super::import_word_offset(skip, relro_len);
        rest[word_at..word_at + 8].copy_from_slice(&addr_u64(__addtf3 as *const ()).to_le_bytes());
        let word = addr_u64(rest[word_at..].as_ptr());
        let relro = &mut rest[skip..skip + relro_len];
        let at = At { code: addr_u64(code.as_ptr()), relro: addr_u64(relro.as_ptr()) };
        let mut words = Bound { page, word };
        done = place(&view, symbol, at, &mut words, code, relro);
    }), "the code maps");
    done.unwrap_or_else(|error| panic!("the {name} tier's record does not place: {error}"));
    exec
}

/// `exec` called on 1.0 and 2.0: the sum's bits.
fn sum_of_one_and_two(exec: &Executable) -> u128 {
    // SAFETY: a placed C function of two quads (q0, q1) returning one (q0), its import word this
    // binary's `__addtf3`; mapped while `exec` lives.
    let f: extern "C" fn(f128, f128) -> f128 = unsafe { exec.as_fn() };
    f(f128::from_bits(ONE), f128::from_bits(TWO)).to_bits()
}

#[test]
fn both_emitters_use_the_supplied_routine_table() {
    let machine = host_arm64();
    let func = add();
    let verified = must_ok_msg(blaze_lir::verify(func.view()), "the test's function is LIR");
    let names = Quad::all();
    let alloc = Alloc::global();
    let emit_fast = |names: &Quad| {
        emit_opt_record_with_profile(verified, names, &names.routines, machine, EmitProfile::Fast, &[], alloc)
            .map(|(record, _, called)| (record, called))
    };
    let emit_cell = |names: &Quad| emit_record(verified, names, &names.routines, isa(machine), alloc);
    for (name, made) in [("Fast", emit_fast(&names)), ("cell emitter", emit_cell(&names))] {
        let (record, called) = made.unwrap_or_else(|error| panic!("{name} refused the bound f128 add: {error}"));
        assert!(called.iter().eq([SoftFloat::AddTf3]), "{name} calls __addtf3 only: {called:?}");
        let encoded = bytes(record, name);
        let read_back = must_ok(read(encoded.as_slice()));
        assert!((0..read_back.targets()).any(|i| is_c(read_back.target(i), SoftFloat::AddTf3.symbol())),
            "{name} named no __addtf3 target");
        let got = sum_of_one_and_two(&placed(encoded.as_slice(), name));
        assert_eq!(got, THREE, "{name}: 1.0 + 2.0 = {got:#034x}");
    }

    let none = Quad::none();
    for (name, made) in [("Fast", emit_fast(&none)), ("cell emitter", emit_cell(&none))] {
        match made {
            Err(RecordEmitError::Legalize(LegalizeError::NoRoutine(SoftFloat::AddTf3))) => {}
            Err(error) => panic!("{name}, no routine bound: the wrong refusal: {error}"),
            Ok(_) => panic!("{name} emitted an f128 add with no routine bound"),
        }
    }
}
