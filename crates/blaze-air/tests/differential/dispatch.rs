use super::{Divergence, compare, compile_fixture, control::ReplayStream, execute, lower_in_place, rejected};
use blaze_air::{AirFunc, AirToSink, Error, Op, Outcome, StageB, Ty};
use blaze_sim::{Broken, Config, Planted, Tape};

#[path = "closures.rs"]
mod closures;

blaze_sim::plants! {
    enum DispatchPlant breaks Divergence {
        None,
        WrongMethod => Divergence::Value { .. },
    }
}

const SOURCE: &str = "
struct Meter(i64);
trait Readout {
    fn read(&self, x: i64) -> i64;
    fn biased(&self, x: i64) -> i64 { self.read(x) + 10 }
    fn unbiased(&self, x: i64) -> i64 { self.read(x) - 10 }
}
impl Meter {
    fn new(x: i64) -> Self { Meter(x) }
    fn read(&self, x: i64) -> i64 { self.0 - x }
    fn adjust(&mut self, x: i64) { self.0 = self.0 + x; }
    fn finish(self) -> i64 { self.0 }
}
impl Readout for Meter {
    fn read(&self, x: i64) -> i64 { self.0 + x }
}
fn fixture(x: i64, y: i64) -> i64 {
    let mut meter: Meter = Meter::new(x);
    let initial = Meter::read(&meter, y);
    meter.adjust(y);
    let biased = meter.biased(y);
    let unbiased = meter.unbiased(y);
    Meter::finish(meter) + 3 * biased + unbiased + initial
}
";

fn reference(x: i64, y: i64) -> i64 {
    let inherent_read = x - y;
    let adjusted = x + y;
    let trait_read = adjusted + y;
    adjusted + 3 * (trait_read + 10) + (trait_read - 10) + inherent_read
}

fn methods(tape: &Tape, plant: impl Planted<DispatchPlant>) -> Result<(), Broken<Divergence>> {
    let x = tape.int_in(-100_i64..=100, "initial field");
    let y = tape.int_in(-100_i64..=100, "method argument");
    let mut stage_a = compile_fixture(SOURCE)?;
    if plant.has(DispatchPlant::WrongMethod) {
        // The two default bodies end in `self.read(x) +/- 10`. Run the other
        // default body at the first call site by replacing its final operation.
        let sites: Vec<_> = (0..stage_a.ops.len()).filter(|&i| {
            stage_a.ops[i] == Op::Const && stage_a.extra[stage_a.data[i] as usize] == 10
        }).collect();
        let [biased, unbiased] = sites.as_slice() else { panic!("expected both default bodies"); };
        assert_eq!(stage_a.ops[biased + 1], Op::Add);
        assert_eq!(stage_a.ops[unbiased + 1], Op::Sub);
        stage_a.ops[biased + 1] = stage_a.ops[unbiased + 1];
    }
    let stage_b = lower_in_place(SOURCE, stage_a)?;
    assert_dispatch(SOURCE, &stage_b, &[x, y], reference(x, y))
}

fn assert_dispatch(source: &str, stage_b: &AirFunc<StageB>, args: &[i64], expected: i64)
    -> Result<(), Broken<Divergence>>
{
    let direct = execute(source, stage_b, args)?;
    let proof = stage_b.verify().map_err(|why| rejected("verify dispatch", source, why))?;
    let mut stream = ReplayStream { air: AirFunc::new(Vec::new(), Ty::Unit) };
    AirToSink::emit(&proof, &mut stream).map_err(|why| rejected("stream dispatch", source, why))?;
    let replay = lower_in_place(source, stream.air)?;
    let replay = replay.verify().map_err(|why| rejected("verify replay", source, why))?;
    for result in [direct, replay.evaluate(args)] {
        compare(
            source,
            Outcome { value: expected, drops: Vec::new() },
            result.map_err(|why| rejected("evaluate dispatch", source, why))?,
            blaze_sim::NoPlant,
        )?;
    }
    Ok(())
}

#[test]
fn trait_impl_method_dispatch_matches_rust() {
    blaze_sim::check(Config::cases(128), |tape| methods(tape, blaze_sim::NoPlant));

    let immutable = SOURCE.replace("let mut meter:", "let meter:");
    let stage_a = compile_fixture(&immutable).expect("resolve immutable receiver");
    assert!(matches!(stage_a.lower(), Err(Error::Immutable { .. })));

    let consumed = SOURCE.replace("Meter::finish(meter) +", "meter.finish() + meter.read(y) +");
    let stage_a = compile_fixture(&consumed).expect("resolve consumed receiver");
    assert!(matches!(stage_a.lower(), Err(Error::Uninitialized { .. })));
}

#[test]
fn controls_detect_wrong_method_dispatch() {
    blaze_sim::controls(Config::cases(32), |tape, plant: DispatchPlant| methods(tape, plant));
}
