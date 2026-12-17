//! Tier fuzzing (docs/plan/design/backend-next.md, (e)): random LIR programs run through
//! every tier, each outcome compared with the reference evaluator's ([`crate::eval`]) on the
//! built function. The tiers today are the evaluator on the function's record read in place
//! and on its text form parsed back; a backend reading LIR (the stencils, LLVM) joins as a
//! [`Tier`]. A planted tier that miscompiles `sub` as `add` must be caught, or the oracle is
//! not trusted (rule `dst-not-review`). The evaluator's own semantics are pinned by cases
//! worked by hand first.
//!
//! The programs are the crate's one generator's flat programs ([`crate::random::flat`] with
//! [`random::FULL`]): up to 6 blocks of up to 12 operations, forward edges only besides
//! counted self-loops, so every program ends; every value is mixed into an accumulator the
//! last block returns, so a wrong value anywhere shows. Division by zero traps and every tier
//! must trap alike.

use alloc::{format, string::String, string::ToString};
use blaze_format::Aligned;
use blaze_own::testing::TestHeap;
use blaze_sim::{Broke, Config, Tape};

use crate::{
    tests::must_ok_msg,
    View,
    builder::{BuildError, Builder, Full, MemAttrs, Param, Variadic},
    eval::{self, EvalError, Outcome, Trap, Val},
    flags::{Flags, IntCond},
    func::{BlockKind, Conv, Func, SlotKind, Value},
    op::Op,
    parse, persist, print,
    random,
    ty::Ty,
};

/// Instructions a run may take: far past what a generated program runs, so only a broken
/// loop (a miscompiled counter) runs out.
const FUEL: u64 = 100_000;

/// A random program and the arguments of its run; valid by construction, so a refusal is the
/// generator's bug.
fn program(tape: &Tape) -> Result<random::FlatProgram<TestHeap>, BuildError> {
    random::flat(tape, &random::FULL, TestHeap)
}

/// One way to run a function: what a backend is, to the harness.
trait Tier {
    fn name(&self) -> &'static str;
    fn run(&self, view: View<'_>, args: &[Val]) -> Result<Outcome<TestHeap>, String>;
}

fn evaluated(view: View<'_>, args: &[Val]) -> Result<Outcome<TestHeap>, String> {
    eval::run_in(view, args, FUEL, TestHeap).map_err(|why| why.to_string())
}

/// The function's record, written and read back in place.
struct Record;

impl Tier for Record {
    fn name(&self) -> &'static str {
        "the record read in place"
    }

    fn run(&self, view: View<'_>, args: &[Val]) -> Result<Outcome<TestHeap>, String> {
        let bytes = persist::to_bytes_in(&view, TestHeap);
        let aligned = Aligned::copy_from(&bytes);
        let read = persist::read(&aligned).map_err(|why| format!("{why:?}"))?;
        evaluated(read, args)
    }
}

/// The function's text form, parsed back.
struct Text;

impl Tier for Text {
    fn name(&self) -> &'static str {
        "the text form parsed back"
    }

    fn run(&self, view: View<'_>, args: &[Val]) -> Result<Outcome<TestHeap>, String> {
        let func = parse::parse_in(&print(view), TestHeap).map_err(|why| format!("{why:?}"))?;
        evaluated(func.view(), args)
    }
}

/// The planted miscompile: a backend that emits the function's first `sub` as `add`.
struct SubAsAdd;

impl Tier for SubAsAdd {
    fn name(&self) -> &'static str {
        "a backend that emits the first `sub` as `add`"
    }

    fn run(&self, view: View<'_>, args: &[Val]) -> Result<Outcome<TestHeap>, String> {
        let mut func = view.to_func_in(TestHeap);
        if let Some(at) = func.ops.iter().position(|&it| it == Op::Sub.to_byte()) {
            func.ops[at] = Op::Add.to_byte();
        }
        evaluated(func.view(), args)
    }
}

#[derive(Clone, Copy, Debug)]
enum Plant {
    None,
    SubAsAdd,
}

/// The generator's own contract: every program it makes builds and verifies.
fn verifies(tape: &Tape) -> Result<(), Broke> {
    match program(tape) {
        Ok(_) => Ok(()),
        Err(why) => Err(Broke::Oracle(format!("a generated program does not verify: {why:?}"))),
    }
}

#[test]
fn every_generated_program_verifies() {
    blaze_sim::check(Config::cases(512), verifies);
}

/// The first finding (seed 0, case 1): a constant a terminator's arguments made after the mix
/// was mixed again by the next block, which it does not dominate.
#[test]
fn a_value_made_by_a_terminator_stays_in_its_block() {
    let mut values = [0; 52];
    values[..18].copy_from_slice(&[1, 0, 1, 0, 1, 0, 5, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1]);
    values[43] = 4;
    values[51] = 4;
    let tape = Tape::replay(&values);
    if let Err(Broke::Oracle(why) | Broke::Harness(why)) = verifies(&tape) {
        panic!("{why}");
    }
}

/// Every tier runs a random program as the evaluator runs the built function.
fn tiers_agree(tape: &Tape, plant: Plant) -> Result<(), Broke> {
    let generated = program(tape)
        .map_err(|why| Broke::Harness(format!("a generated program does not build: {why:?}")))?;
    let view = generated.func().view();
    let args = generated.args();
    let reference = eval::run_in(view, args, FUEL, TestHeap)
        .map_err(|why: EvalError| Broke::Harness(format!("the evaluator refused a generated program: {why}")))?;
    if let Outcome::Undefined { .. } = reference {
        return Err(Broke::Harness(format!("a generated program is undefined: {reference:?}")));
    }
    let planted: &[&dyn Tier] = match plant {
        Plant::None => &[],
        Plant::SubAsAdd => &[&SubAsAdd],
    };
    let tiers: [&dyn Tier; 2] = [&Record, &Text];
    for tier in tiers.iter().chain(planted) {
        let outcome = tier.run(view, args).map_err(|why| Broke::Harness(format!("{}: {why}", tier.name())))?;
        if outcome != reference {
            return Err(Broke::Oracle(format!(
                "{} differs from the reference: {outcome:?} against {reference:?}\n{}",
                tier.name(),
                print(view)
            )));
        }
    }
    Ok(())
}

/// The refinement: every LIR tier produces the exact same outcome as the reference LIR evaluator on generated well-formed programs.
#[test]
fn every_tier_agrees_with_the_evaluator() {
    blaze_sim::check(Config::cases(512), |tape| tiers_agree(tape, Plant::None));
}

#[test]
fn the_oracle_catches_a_miscompiled_sub() {
    blaze_sim::control(Config::cases(512), Plant::None, Plant::SubAsAdd, "differs from the reference", tiers_agree);
}

/// `f(params) = body(params)`, returning the one value `body` gives, of type `ret`.
fn one(params: &[Ty], ret: Ty, body: impl FnOnce(&mut Builder<TestHeap, Full>, &[Value]) -> Value) -> Func<TestHeap> {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let arena = blaze_own::Erased::new(TestHeap);
    let scratch = arena.handle();
    let mut sig_params = crate::guard_vec(blaze_own::cap::Vec::new(), scratch);
    sig_params.extend_from_iter(params.iter().map(|&ty| Param::of(ty)));
    let sig = b.sig(Conv::C, Variadic::No, &sig_params, &[Param::of(ret)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let mut values = crate::guard_vec(blaze_own::cap::Vec::new(), scratch);
    values.extend_from_iter(params.iter().map(|&ty| b.param(ty)));
    let value = body(&mut b, &values);
    b.ret(&[value]);
    must_ok_msg(b.finish_checked(), "a hand-built function builds")
}

fn ran(func: &Func<TestHeap>, args: &[u128]) -> Outcome<TestHeap> {
    let arena = blaze_own::Erased::new(TestHeap);
    let scratch = arena.handle();
    let mut inputs = crate::guard_vec(blaze_own::cap::Vec::new(), scratch);
    inputs.extend_from_iter(args.iter().map(|&it| Val::Int(it)));
    must_ok_msg(eval::run_in(func.view(), &inputs, FUEL, TestHeap), "the evaluator runs it")
}

fn returned(value: u128) -> Outcome<TestHeap> {
    Outcome::Returned([Val::Int(value)].to_vec_in(TestHeap))
}

/// `a op b` of type `ty`.
fn binary(ty: Ty, op: Op, a: u128, b: u128) -> Outcome<TestHeap> {
    let func = one(&[ty, ty], ty, |b, v| b.binary(op, Flags::NONE, v[0], v[1]));
    ran(&func, &[a, b])
}

#[test]
fn the_evaluator_keeps_lirs_stated_semantics() {
    // Division by zero and `MIN / -1` trap; `MIN % -1` is 0.
    assert_eq!(binary(Ty::I32, Op::Udiv, 7, 0), Outcome::<TestHeap>::Trapped(Trap::DivByZero));
    assert_eq!(binary(Ty::I8, Op::Sdiv, 0x80, 0xff), Outcome::<TestHeap>::Trapped(Trap::DivOverflow));
    assert_eq!(binary(Ty::I8, Op::Srem, 0x80, 0xff), returned(0));
    assert_eq!(binary(Ty::I8, Op::Sdiv, 0xf9, 2), returned(0xfd), "-7 / 2 is -3");
    // A shift masks its amount.
    assert_eq!(binary(Ty::I32, Op::Shl, 1, 33), returned(2));
    assert_eq!(binary(Ty::I8, Op::Ashr, 0x80, 9), returned(0xc0));
    assert_eq!(binary(Ty::I16, Op::Rotl, 0x8001, 17), returned(0x0003));
    // The high halves, at 128 bits too.
    assert_eq!(binary(Ty::I128, Op::Umulhi, u128::MAX, u128::MAX), returned(u128::MAX - 1));
    assert_eq!(binary(Ty::I128, Op::Smulhi, u128::MAX, u128::MAX), returned(0), "-1 * -1");
    assert_eq!(binary(Ty::I64, Op::Smulhi, 1 << 63, 1 << 63), returned(1 << 62));
    assert_eq!(binary(Ty::I8, Op::SaddSat, 100, 100), returned(127));
    assert_eq!(binary(Ty::I8, Op::SsubSat, 0x80, 1), returned(0x80));
    assert_eq!(binary(Ty::I8, Op::UaddSat, 200, 100), returned(255));
    let unary = |ty: Ty, op: Op, a: u128| ran(&one(&[ty], ty, |b, v| b.unary(op, Flags::NONE, v[0])), &[a]);
    assert_eq!(unary(Ty::I32, Op::Clz, 0), returned(32));
    assert_eq!(unary(Ty::I16, Op::Ctz, 0), returned(16));
    assert_eq!(unary(Ty::I32, Op::Bswap, 0x1122_3344), returned(0x4433_2211));
    assert_eq!(unary(Ty::I8, Op::Bitrev, 1), returned(0x80));
    // `sadd_overflow` of `127 + 1` in i8: -128, overflowed.
    let flag = one(&[Ty::I8, Ty::I8], Ty::I1, |b, v| {
        let pair = b.overflow(Op::SaddOverflow, v[0], v[1]);
        b.project(pair, 1)
    });
    assert_eq!(ran(&flag, &[127, 1]), returned(1));
    assert_eq!(ran(&flag, &[127, 0x80]), returned(0));
    let wide = one(&[Ty::I128, Ty::I128], Ty::I1, |b, v| {
        let pair = b.overflow(Op::UmulOverflow, v[0], v[1]);
        b.project(pair, 1)
    });
    assert_eq!(ran(&wide, &[1 << 64, 1 << 64]), returned(1));
    assert_eq!(ran(&wide, &[1 << 63, 2]), returned(0));
    // A load of bytes nothing stored is undefined.
    let uninit = one(&[], Ty::I32, |b, _| {
        let slot = b.slot(4, 2, SlotKind::Temp);
        let at = b.slot_addr(slot);
        b.load(Ty::I32, Flags::NONE, at, 0, MemAttrs::aligned(2))
    });
    assert!(matches!(ran(&uninit, &[]), Outcome::Undefined { .. }));
}

#[test]
fn the_evaluator_follows_switches_and_counted_loops() {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I32)], &[Param::of(Ty::I32)]);
    b.set_signature(sig);
    let [entry, looped, done, other] = [(); 4].map(|_| b.create_block(BlockKind::Normal));
    b.begin(entry);
    let n = b.param(Ty::I32);
    let zero = b.iconst(Ty::I32, 0);
    let two = b.iconst(Ty::I32, 2);
    let (start, ended) = ([zero, n], [two]);
    b.switch(n, (other, &[]), &[(3, (looped, &start[..])), (5, (done, &ended[..]))]);
    // looped(sum, k): sum += k, k -= 1, again while k != 0.
    b.begin(looped);
    let (sum, k) = (b.param(Ty::I32), b.param(Ty::I32));
    let sum = b.binary(Op::Add, Flags::NONE, sum, k);
    let one = b.iconst(Ty::I32, 1);
    let k = b.binary(Op::Sub, Flags::NONE, k, one);
    let zero = b.iconst(Ty::I32, 0);
    let again = b.icmp(IntCond::Ne, k, zero);
    b.br(Flags::NONE, again, (looped, &[sum, k]), (done, &[sum]));
    b.begin(done);
    let result = b.param(Ty::I32);
    b.ret(&[result]);
    b.begin(other);
    b.trap(7);
    let func = must_ok_msg(b.finish_checked(), "a hand-built function builds");
    assert_eq!(ran(&func, &[3]), returned(6), "3 + 2 + 1");
    assert_eq!(ran(&func, &[5]), returned(2));
    assert_eq!(ran(&func, &[4]), Outcome::<TestHeap>::Trapped(Trap::Code(7)));
    let few = must_ok_msg(eval::run_in(func.view(), &[Val::Int(3)], 4, TestHeap), "the evaluator runs it");
    assert_eq!(few, Outcome::<TestHeap>::OutOfFuel);
}
