use crate::{Broken, Config, Divergence, Op, Planted, Tape, compile_fixture, lower_in_place};
use super::assert_dispatch;

blaze_sim::plants! {
    enum ClosurePlant breaks Divergence {
        None,
        WrongCapture => Divergence::Value { .. },
    }
}

fn closures(tape: &Tape, plant: impl Planted<ClosurePlant>) -> Result<(), Broken<Divergence>> {
    let x = tape.int_in(-100_i64..=100, "captured value");
    let step = tape.int_in(1_i64..=20, "nonzero difference");
    let arg = tape.int_in(-20_i64..=20, "closure argument");
    let y = x + step;
    let borrow = |n| x + n;
    let shared = borrow(arg) + borrow(arg + 1);
    let mut owned_source = x;
    let own = move |n| owned_source + n;
    owned_source = y;
    let owned = own(arg) + owned_source;
    for (body, capture_op, expected) in [
        ("let f = |n| x + n; f(n) + f(n + 1)", Op::BorrowPlace, shared),
        ("let f = move |n| x + n; x = y; f(n) + x", Op::LoadPlace, owned),
    ] {
        let source = format!("fn fixture(mut x: i64, y: i64, n: i64) -> i64 {{ {body} }}");
        let mut stage_a = compile_fixture(&source)?;
        if plant.has(ClosurePlant::WrongCapture) {
            let capture = stage_a.ops.iter().enumerate().find_map(|(i, op)| {
                let offset = stage_a.data[i] as usize;
                (*op == capture_op && stage_a.extra[offset] == 0).then_some(offset)
            }).ok_or_else(|| Broken::Harness("expected a capture of the first parameter".into()))?;
            stage_a.extra[capture] = 1;
        }
        let stage_b = lower_in_place(&source, stage_a)?;
        assert_dispatch(&source, &stage_b, &[x, y, arg], expected)?;
    }
    Ok(())
}

#[test]
fn closures_and_captures_match_rust() {
    blaze_sim::check(Config::cases(128), |tape| closures(tape, blaze_sim::NoPlant));
}

#[test]
fn controls_detect_wrong_closure_capture() {
    blaze_sim::controls(Config::cases(32), |tape, plant: ClosurePlant| closures(tape, plant));
}

#[test]
fn closure_capture_loans_and_moves_are_checked() {
    use crate::{Error, evaluate};
    use blaze_own::{Heap, LinearGuard};

    let mutable = "fn fixture(mut x: i64) -> i64 { let mut f = |n| { x = x + n; x }; f(2); f(3) }";
    assert_eq!(evaluate(mutable, &[10]).expect("exclusive capture").value, 15);
    let shadowed = "fn fixture(x: i64) -> i64 { let f = |y| { let x = y; x }; f(9) + x }";
    assert_eq!(evaluate(shadowed, &[2]).expect("shadowed capture").value, 11);
    let initializer = "fn fixture(x: i64) -> i64 { let f = |y| { let x = x + y; x }; f(9) }";
    assert_eq!(evaluate(initializer, &[2]).expect("captured initializer").value, 11);
    let explicit = "fn fixture(x: i64) -> i64 { let f = |y: i64| -> i64 { return *(&x) + y; }; f(9) }";
    assert_eq!(evaluate(explicit, &[2]).expect("explicit closure return").value, 11);

    let shared = "fn fixture(mut x: i64) -> i64 { let f = |n| x + n; x = 1; f(0) }";
    let alloc = Heap::process().alloc();
    let stage_a = compile_fixture(shared).expect("shared capture");
    let error = with alloc = alloc { LinearGuard::dismiss(stage_a).lower() }
        .map(crate::guard_air).err().expect("reject conflicting loan");
    assert!(error.describe(alloc, |error| matches!(error, Error::BorrowConflict { .. })));
    let moved = "fn fixture(mut x: i64) -> i64 { let r = &mut x; let f = move |n| *r + n; *r + f(0) }";
    let stage_a = compile_fixture(moved).expect("moved capture");
    let error = with alloc = alloc { LinearGuard::dismiss(stage_a).lower() }
        .map(crate::guard_air).err().expect("reject used move");
    assert!(error.describe(alloc, |error| matches!(error, Error::Uninitialized { .. })));
}
