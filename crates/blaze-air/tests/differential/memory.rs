use super::{
    Divergence, Observation, compare, evaluate, execute, lower_fixture, reject_air, rejected,
};
use blaze_air::{Error, Op};
use blaze_sim::{Broken, Config, Planted, Tape};
use blaze_zir::{DropWith, Heap};

blaze_sim::plants! {
    enum ArrayPlant breaks Divergence {
        None,
        StoreOriginalValue => Divergence::Value { .. },
    }
}

fn arrays(tape: &Tape, plant: impl Planted<ArrayPlant>) -> Result<(), Broken<Divergence>> {
    let x = tape.int_in(-100_i64..=100, "initial element");
    let index = tape.index(3, "element to replace");
    let source = "#![no_std]
fn fixture(x: i64, replacement: i64, i: usize) -> i64 {
    let mut a = [x, x + 1, x + 2];
    a[i] = replacement;
    a[i]
}";
    let mut stage_b = lower_fixture(source)?;
    if plant.has(ArrayPlant::StoreOriginalValue) {
        let value = stage_b
            .ops
            .iter()
            .enumerate()
            .find_map(|(i, op)| {
                (*op == Op::Param && stage_b.extra[stage_b.data[i] as usize] == 0)
                    .then_some(i as u32)
            })
            .expect("fixture has a first parameter");
        let store = stage_b
            .ops
            .iter()
            .position(|op| *op == Op::SetIndex)
            .expect("fixture stores an array element");
        let operand = stage_b.data[store] as usize + 2;
        stage_b.extra[operand] = value;
    }
    let replacement = x + 1000;
    let mut reference = [x, x + 1, x + 2];
    reference[index] = replacement;
    let actual = execute(source, &stage_b, &[x, replacement, index as i64])?
        .map_err(|why| reject_air("execute array", source, why))?;
    compare(
        source,
        Observation { value: reference[index], drops: Vec::new() },
        actual,
        blaze_sim::NoPlant,
    )
}

#[test]
fn array_indexed_writes_match_rust() {
    blaze_sim::check(Config::cases(128), |tape| arrays(tape, blaze_sim::NoPlant));
}

#[test]
fn controls_detect_wrong_array_store_operands() {
    blaze_sim::controls(Config::cases(32), |tape, plant: ArrayPlant| arrays(tape, plant));
}

blaze_sim::plants! {
    enum SlicePlant breaks Divergence {
        None,
        ShiftWindow => Divergence::Value { .. },
    }
}

fn slices(tape: &Tape, plant: impl Planted<SlicePlant>) -> Result<(), Broken<Divergence>> {
    let source = "#![no_std]
fn fixture(x: i64, i: usize) -> i64 {
    let a = [x, x + 1, x + 2, x + 3];
    let s = &a[1..3];
    s[i]
}";
    let mut air = lower_fixture(source)?;
    if plant.has(SlicePlant::ShiftWindow) {
        let slice = air.ops.iter().position(|op| *op == Op::Slice).expect("fixture slices");
        let operands = air.data[slice] as usize;
        for bound in [air.extra[operands + 1], air.extra[operands + 2]] {
            let bound = bound as usize;
            assert_eq!(air.ops[bound], Op::Const);
            let operand = air.data[bound] as usize;
            air.extra[operand] -= 1;
        }
    }
    let x = tape.int_in(-100_i64..=100, "first element");
    let i = tape.index(5, "index including out-of-bounds");
    let reference = [x, x + 1, x + 2, x + 3][1..3].get(i).copied();
    match (reference, execute(source, &air, &[x, i as i64])?) {
        (None, Err(error @ Error::Bounds { .. })) => {
            error.drop_with(Heap::process().alloc());
            Ok(())
        }
        (Some(value), Ok(actual)) => {
            compare(source, Observation { value, drops: Vec::new() }, actual, blaze_sim::NoPlant)
        }
        (_, Err(why)) => Err(reject_air("slice bounds parity", source, why)),
        (_, Ok(actual)) => Err(rejected("slice bounds parity", source, format_args!("{actual:?}"))),
    }
}

#[test]
fn slice_bounds_and_reads_match_rust() {
    blaze_sim::check(Config::cases(128), |tape| slices(tape, blaze_sim::NoPlant));
}

#[test]
fn controls_detect_wrong_slice_window() {
    blaze_sim::controls(Config::cases(32), |tape, plant: SlicePlant| slices(tape, plant));
}

#[test]
fn raw_local_read_and_write_match_rust() {
    let source = "#![no_std]
fn fixture(x: i64, replacement: i64) -> i64 {
    let mut local = x;
    let p = &raw mut local;
    unsafe { *p = replacement; *p }
}";
    blaze_sim::check(Config::cases(128), |tape| {
        let mut local = tape.int_in(-100_i64..=100, "initial value");
        let replacement = tape.int_in(-100_i64..=100, "replacement");
        let args = [local, replacement];
        let pointer = &raw mut local;
        // SAFETY: the unaliased local outlives both accesses.
        let value = unsafe {
            *pointer = replacement;
            *pointer
        };
        compare(
            source,
            Observation { value, drops: Vec::new() },
            evaluate(source, &args)?,
            blaze_sim::NoPlant,
        )
    });
}
