//! Differential checks for the verified AIR entry and its sealed Apple Silicon image.
#![cfg(all(feature = "jit-runner", target_arch = "aarch64", target_os = "macos"))]

use core::fmt;
use blaze_air::native_host::{NativeError, NativeFunction};
use blaze_air::{compile, AirFunc, StageB};
use blaze_sim::{Broken, Config, Planted, Tape};
use blaze_own::{DropWith, Heap, LinearGuard};
use blaze_zir::ZirFile;

type Check = Result<(), Broken<Divergence>>;

#[derive(Debug)]
enum Divergence {
    NativeValue { args: Vec<i64>, native: i64, interpreted: i64, expected: i64 },
}

impl fmt::Display for Divergence {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NativeValue { args, native, interpreted, expected } => {
                write!(f, "{args:?}: native {native}, interpreter {interpreted}, Rust {expected}")
            }
        }
    }
}

blaze_sim::plants! {
    enum NativePlant breaks Divergence {
        None,
        CorruptReturn => Divergence::NativeValue { .. },
    }
}

fn program(source: &str) -> LinearGuard<AirFunc<StageB>, impl FnOnce(AirFunc<StageB>)> {
    let source = format!("#![no_std]\n{source}");
    let alloc = Heap::process().alloc();
    let file = LinearGuard::new(
        with alloc = alloc { ZirFile::parse(&source) }.expect("parse fixture"),
        |file: ZirFile| file.drop_with(alloc),
    );
    let item = (0..file.item_count()).find(|&i| file.item_name_text(i) == "fixture")
        .expect("fixture item");
    let stage_a = with alloc = alloc { compile(&file, item) }.expect("lower real source to AIR");
    let identity = stage_a.buffer_identity();
    let stage_b = with alloc = alloc { stage_a.lower() }.expect("check Stage A ownership and lower in place");
    assert_eq!(identity, stage_b.buffer_identity());
    LinearGuard::new(stage_b, move |air: AirFunc<StageB>| air.drop_with(alloc))
}

fn compare(
    air: &AirFunc<StageB>,
    args: &[i64],
    expected: i64,
    plant: impl Planted<NativePlant>,
) -> Check {
    let alloc = Heap::process().alloc();
    let proof = with alloc = alloc { air.verify() }
        .map_err(|why| why.describe(alloc, |why| Broken::Harness(format!("verify Stage B: {why}"))))?;
    let native = NativeFunction::new(&proof, alloc)
        .map_err(|why| Broken::Harness(format!("emit and map AArch64: {why}")))?;
    assert_eq!(native.stats().lir_op_allocs, 0);
    assert!(native.stats().lir_ops_streamed > 0);
    let interpreted = with alloc = alloc { proof.evaluate(args) }
        .map_err(|why| why.describe(alloc, |why| Broken::Harness(format!("interpret Stage B: {why}"))))?;
    let interpreted = LinearGuard::new(interpreted, |outcome: blaze_air::Outcome| outcome.drop_with(alloc));
    assert!(interpreted.drops.is_empty());
    let mut native = native.call(args)
        .map_err(|why| Broken::Harness(format!("execute AArch64: {why}")))?;
    if plant.has(NativePlant::CorruptReturn) {
        native ^= 1;
    }
    if native != expected || native != interpreted.value {
        return Err(Broken::Oracle(Divergence::NativeValue {
            args: args.to_vec(), native, interpreted: interpreted.value, expected,
        }));
    }
    Ok(())
}

const SIGNED: &str = "
fn fixture(x: i64, y: i64, s: i64) -> i64 {
    let p = (x + y) * (x - y);
    let q = x / y;
    let r = x % y;
    if !(x <= y) { ((p ^ q) << s) | r } else { (p & q) >> s }
}";
const UNSIGNED: &str = "
fn fixture(x: u64, y: u64, s: u64) -> u64 {
    if x > y { (x >> s) ^ (x / y) } else { x % y }
}";

#[test]
fn signed_unsigned_arithmetic_bitwise_and_comparisons() {
    let signed = program(SIGNED);
    let unsigned = program(UNSIGNED);
    blaze_sim::check(Config::cases(128), |tape| {
        let x = tape.int_in(-100_i64..=100, "signed dividend");
        let y = tape.int_in(1_i64..=20, "positive divisor");
        let s = tape.int_in(0_i64..=7, "shift");
        let product = x.pow(2) - y.pow(2);
        let quotient = x / y;
        let expected = if x > y {
            ((product ^ quotient) << s) | (x - quotient * y)
        } else {
            (product & quotient) >> s
        };
        compare(&signed, &[x, y, s], expected, blaze_sim::NoPlant)?;
        let ux = x as u64;
        let uy = y as u64;
        let expected = if ux > uy { (ux >> s) ^ (ux / uy) } else { ux - (ux / uy) * uy };
        compare(&unsigned, &[x, y, s], expected as i64, blaze_sim::NoPlant)
    });
}

#[test]
fn branches_while_and_loop_with_break_and_continue() {
    let air = program("
        fn fixture(n: i64) -> i64 {
            let mut i = 0;
            let mut total = 0;
            while i < n {
                i = i + 1;
                if i % 2 == 0 { continue; }
                total = total + i;
            }
            loop {
                if total >= 30 { break; }
                total = total + 3;
            }
            total
        }
    ");
    blaze_sim::check(Config::cases(96), |tape| {
        let n = tape.int_in(0_i64..=30, "iteration count");
        let sum: i64 = (1..=n).step_by(2).sum();
        let delta = (30 - sum).max(0);
        compare(&air, &[n], sum + ((delta + 2) / 3) * 3, blaze_sim::NoPlant)
    });
}

#[test]
fn structs_methods_closures_and_inlined_calls() {
    let air = program("
        struct Meter(i64);
        impl Meter {
            fn adjust(&mut self, n: i64) { self.0 = self.0 + n; }
            fn value(&self) -> i64 { self.0 }
        }
        fn twice(n: i64) -> i64 { n + n }
        fn fixture(x: i64, y: i64) -> i64 {
            let mut meter = Meter(x);
            let initial = meter.0;
            meter.adjust(y);
            let adjusted = meter.value();
            let inspect = |n| adjusted + n;
            twice(inspect(initial))
        }
    ");
    assert!(air.ops.contains(&blaze_air::Op::CallArg));
    blaze_sim::check(Config::cases(96), |tape| {
        let x = tape.int_in(-100_i64..=100, "initial field");
        let y = tape.int_in(-100_i64..=100, "adjustment");
        compare(&air, &[x, y], 4 * x + 2 * y, blaze_sim::NoPlant)
    });
}

#[test]
fn enum_dispatch_uses_tag_and_payload() {
    let air = program("
        enum Case { Empty, Pair(i64, i64) }
        fn fixture(x: i64, y: i64, empty: bool) -> i64 {
            let value = if empty { Case::Empty } else { Case::Pair(x, y) };
            match value {
                Case::Empty => 19,
                Case::Pair(a, b) => a - b,
            }
        }
    ");
    blaze_sim::check(Config::cases(96), |tape| {
        let x = tape.int_in(-100_i64..=100, "first field");
        let y = tape.int_in(-100_i64..=100, "second field");
        compare(&air, &[x, y, 0], x - y, blaze_sim::NoPlant)?;
        compare(&air, &[x, y, 1], 19, blaze_sim::NoPlant)
    });
}

#[test]
fn shared_and_mutable_local_borrows() {
    let air = program("
        fn fixture(mut x: i64, y: i64) -> i64 {
            let r = &x;
            let before = *r;
            let m = &mut x;
            *m = y;
            before - *m
        }
    ");
    blaze_sim::check(Config::cases(96), |tape| {
        let x = tape.int_in(-100_i64..=100, "borrowed value");
        let y = tape.int_in(-100_i64..=100, "replacement");
        compare(&air, &[x, y], x - y, blaze_sim::NoPlant)
    });
}

#[test]
fn scalar_abi_and_checked_errors() {
    let alloc = Heap::process().alloc();
    let sum = program("
        fn fixture(a: i64, b: i64, c: i64, d: i64, e: i64, f: i64, g: i64, h: i64) -> i64 {
            a + b + c + d + e + f + g + h
        }
    ");
    compare(&sum, &[1, 2, 3, 4, 5, 6, 7, 8], 36, blaze_sim::NoPlant).expect("eight arguments");
    let zero = program("fn fixture() -> i64 { 42 }");
    compare(&zero, &[], 42, blaze_sim::NoPlant).expect("zero arguments");
    for (expression, inputs) in [
        ("x / y", [[i64::MIN, -1], [1, 0]]),
        ("x % y", [[i64::MIN, -1], [1, 0]]),
        ("x << y", [[1, -1], [1, 64]]),
        ("x >> y", [[1, -1], [1, 64]]),
        ("x + y", [[i64::MAX, 1], [i64::MIN, -1]]),
    ] {
        let source = format!("fn fixture(x: i64, y: i64) -> i64 {{ {expression} }}");
        let air = program(&source);
        let proof = with alloc = alloc { air.verify() }.expect("verified checked arithmetic");
        let native = NativeFunction::new(&proof, alloc).expect("native checked arithmetic");
        assert_eq!(native.stats().lir_op_allocs, 0);
        for args in inputs {
            let result = with alloc = alloc { proof.evaluate(&args) };
            let error = match result {
                Err(error) => error,
                Ok(outcome) => {
                    outcome.drop_with(alloc);
                    panic!("{expression} {args:?}: expected an AIR arithmetic error");
                }
            };
            let inst = error.describe(alloc, |error| match error {
                blaze_air::Error::Arithmetic { inst } => *inst,
                _ => panic!("{expression} {args:?}: expected an AIR arithmetic error, got {error}"),
            });
            assert!(matches!(native.call(&args), Err(NativeError::Arithmetic { inst: site }) if site as usize == inst),
                "{expression} {args:?}: expected a native arithmetic error at {inst}");
        }
    }
}

#[test]
fn planted_wrong_native_return_is_detected() {
    let air = program("fn fixture(x: i64) -> i64 { x ^ 15 }");
    blaze_sim::controls(Config::cases(32), |tape: &Tape, plant: NativePlant| {
        let x = tape.int_in(-100_i64..=100, "input");
        compare(&air, &[x], x ^ 15, plant)
    });
}
