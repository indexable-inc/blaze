//! Source-to-verified-AIR differential checks.
//!
//! The reference answers below are derived from integer identities and Rust ownership rules;
//! neither the ZIR nor AIR interpreter supplies an expected answer. Every generated source must
//! parse and compile: unsupported syntax is a failure, never a discarded simulation case.

use core::fmt;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

#[path = "differential/control.rs"]
mod control;
#[path = "differential/declarations.rs"]
mod declarations;
#[path = "differential/dispatch.rs"]
mod dispatch;
#[path = "differential/memory.rs"]
mod memory;
#[cfg(feature = "jit-runner")]
#[path = "../src/bin/blaze_two_ir/corpus.rs"]
mod corpus;

use blaze_air::{
    AirFunc, AirInstruction, AirLayout, AirToSink, Error, Op, Place, SsaSink, StageA, StageB, Ty,
    compile,
};
use blaze_sim::{Broken, Config, Planted, Tape};
use blaze_own::{Alloc, DropWith, Heap, LinearGuard};
use blaze_zir::ZirFile;

#[derive(Debug)]
struct Observation {
    value: i64,
    drops: Vec<u32>,
}

fn observe(outcome: blaze_air::Outcome, alloc: Alloc<'_>) -> Observation {
    let outcome = LinearGuard::new(outcome, |outcome: blaze_air::Outcome| outcome.drop_with(alloc));
    Observation { value: outcome.value, drops: outcome.drops.as_slice().to_vec() }
}

type AirGuard<S> = LinearGuard<AirFunc<S>, fn(AirFunc<S>)>;

fn guard_air<S>(air: AirFunc<S>) -> AirGuard<S> {
    let free: fn(AirFunc<S>) = |air| air.drop_with(Heap::process().alloc());
    LinearGuard::new(air, free)
}

fn expect_lower_error(stage_a: AirGuard<StageA>, alloc: Alloc<'_>, context: &str) -> Error {
    let result = with alloc = alloc { LinearGuard::dismiss(stage_a).lower() };
    match result {
        Err(error) => error,
        Ok(stage_b) => {
            stage_b.drop_with(alloc);
            panic!("{context}: expected lowering to fail");
        }
    }
}

blaze_sim::plants! {
    enum MatchPlant breaks Divergence {
        None,
        WrongArm => Divergence::Value { .. },
        WrongPayload => Divergence::Value { .. },
    }
}

blaze_sim::plants! {
    enum QuestionPlant breaks Divergence {
        None,
        MissingDrop => Divergence::Drops { .. },
        ReversedDrops => Divergence::Drops { .. },
    }
}

#[derive(Debug)]
enum Divergence {
    Rejected { phase: &'static str, source: String, why: String },
    Value { source: String, expected: i64, actual: i64 },
    Drops { source: String, expected: Vec<u32>, actual: Vec<u32> },
    BufferMoved { source: String },
    Verdict { source: String, expected: &'static str, actual: String },
}

impl fmt::Display for Divergence {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Rejected { phase, source, why } => write!(f, "{phase} rejected {source}: {why}"),
            Self::Value { source, expected, actual } => {
                write!(f, "{source}: returned {actual}, expected {expected}")
            }
            Self::Drops { source, expected, actual } => {
                write!(f, "{source}: drops {actual:?}, expected {expected:?}")
            }
            Self::BufferMoved { source } => write!(f, "Stage A to B moved the buffer for {source}"),
            Self::Verdict { source, expected, actual } => {
                write!(f, "{source}: verdict {actual}, expected {expected}")
            }
        }
    }
}

#[derive(Clone, Copy)]
enum Verdict {
    Accept,
    BorrowConflict,
    Moved,
}

impl Verdict {
    fn name(self) -> &'static str {
        match self {
            Self::Accept => "accept",
            Self::BorrowConflict => "borrow conflict",
            Self::Moved => "use after move",
        }
    }

    fn matches(self, result: &Result<(), Error>) -> bool {
        match (self, result) {
            (Self::Accept, Ok(())) => true,
            (Self::BorrowConflict, Err(Error::BorrowConflict { .. })) => true,
            (Self::Moved, Err(Error::Uninitialized { .. })) => true,
            _ => false,
        }
    }
}

struct OwnershipFixture {
    body: &'static str,
    verdict: Verdict,
    reference: fn(i64) -> i64,
}

// These verdicts come from Rust's aliasing and move rules. In particular, &mut i64 is not
// Copy, although i64 is; moving the reference must not accidentally become an integer copy.
const OWNERSHIP: &[OwnershipFixture] = &[
    OwnershipFixture {
        body: "let r = &x; let s = &x; *r + *s",
        verdict: Verdict::Accept,
        reference: |x| 2 * x,
    },
    OwnershipFixture {
        body: "let r = &mut x; *r = *r + 1; *r",
        verdict: Verdict::Accept,
        reference: |x| x + 1,
    },
    OwnershipFixture {
        body: "let r = &mut x; let s = r; *s",
        verdict: Verdict::Accept,
        reference: |x| x,
    },
    OwnershipFixture {
        body: "let r = &x; let s = r; *r + *s",
        verdict: Verdict::Accept,
        reference: |x| 2 * x,
    },
    OwnershipFixture {
        body: "let r = &x; let y = *r; x = y + 1; x",
        verdict: Verdict::Accept,
        reference: |x| x + 1,
    },
    OwnershipFixture {
        body: "let y = { let r = &x; *r }; x = y + 1; x",
        verdict: Verdict::Accept,
        reference: |x| x + 1,
    },
    OwnershipFixture {
        body: "let r = &x; let s = &mut x; *r + *s",
        verdict: Verdict::BorrowConflict,
        reference: |x| x,
    },
    OwnershipFixture {
        body: "let r = &mut x; let s = &mut x; *r + *s",
        verdict: Verdict::BorrowConflict,
        reference: |x| x,
    },
    OwnershipFixture {
        body: "let r = &mut x; let s = r; *r + *s",
        verdict: Verdict::Moved,
        reference: |x| x,
    },
];

fn ownership(tape: &Tape) -> Result<(), Broken<Divergence>> {
    let alloc = Heap::process().alloc();
    let fixture = &OWNERSHIP[tape.index(OWNERSHIP.len(), "ownership fixture")];
    let x = tape.int_in(-100_i64..=100, "borrowed value");
    let source = format!("#![no_std]\nfn fixture(mut x: i64) -> i64 {{ {} }}", fixture.body);
    let file = LinearGuard::new(
        with alloc = alloc { ZirFile::parse(&source) }
            .map_err(|why| rejected("parse", &source, format!("{why:?}")))?,
        |file: ZirFile| file.drop_with(alloc),
    );
    let item = (0..file.item_kind.len())
        .find(|&index| file.item_name_text(index) == "fixture")
        .ok_or_else(|| Broken::Harness(format!("fixture missing from directory: {source}")))?;
    let verdict = with alloc = alloc {
        compile(&file, item)
            .and_then(|stage_a| stage_a.lower())
            .and_then(|stage_b| guard_air(stage_b).verify().map(|_| ()))
    };
    if !fixture.verdict.matches(&verdict) {
        let actual = match verdict {
            Ok(()) => "Ok(())".to_owned(),
            Err(why) => why.describe(alloc, |why| format!("Err({why:?})")),
        };
        return Err(Broken::Oracle(Divergence::Verdict {
            source,
            expected: fixture.verdict.name(),
            actual,
        }));
    }
    if let Err(why) = verdict {
        why.drop_with(alloc);
    }
    if matches!(fixture.verdict, Verdict::Accept) {
        let actual = evaluate(&source, &[x])?;
        compare(
            &source,
            Observation { value: (fixture.reference)(x), drops: Vec::new() },
            actual,
            blaze_sim::NoPlant,
        )?;
    }
    Ok(())
}

#[test]
fn borrow_and_move_verdicts_match_independent_rust_fixtures() {
    blaze_sim::check(Config::cases(512), ownership);
}

#[test]
fn loop_results_match_a_closed_form_reference() {
    blaze_sim::check(Config::cases(256), |tape| {
        let n = tape.int_in(0_i64..=32, "loop bound");
        let source = "#![no_std]\nfn fixture(n: i64) -> i64 { let mut i = 0; let mut sum = 0; while i < n { sum = sum + i; i = i + 1; } sum }";
        compare(
            source,
            Observation { value: n * (n - 1) / 2, drops: Vec::new() },
            evaluate(source, &[n])?,
            blaze_sim::NoPlant,
        )
    });
}

#[test]
fn scalar_ranges_match_rust_iteration() {
    let exclusive = "fn fixture(a: i64, b: i64) -> i64 { let mut n = 0; for _i in a..b { n = n + 1; } n }";
    let inclusive = "fn fixture(a: i64, b: i64) -> i64 { let mut n = 0; for mut i in a..=b { i = i & 0; n = n + i + 1; } n }";
    blaze_sim::check(Config::cases(256), |tape| -> Result<(), Broken<Divergence>> {
        let a = tape.int_in(-8_i64..=8, "range start");
        let b = tape.int_in(-8_i64..=8, "range end");
        for (source, count) in [(exclusive, (a..b).count()), (inclusive, (a..=b).count())] {
            compare(
                source,
                Observation { value: count as i64, drops: Vec::new() },
                evaluate(source, &[a, b])?,
                blaze_sim::NoPlant,
            )?;
        }
        Ok(())
    });
    for bound in [i64::MIN, i64::MAX] {
        assert_eq!(evaluate(inclusive, &[bound, bound]).expect("inclusive endpoint").value, 1);
        assert_eq!(evaluate(exclusive, &[bound, bound]).expect("empty range").value, 0);
    }
}

#[test]
fn scalar_let_conditions_match_rust_patterns() {
    let source = "fn fixture(mut x: i64, yes: bool) -> i64 { while let -1 = x { x = x + 1; } if let true = yes { x + 1 } else { x } }";
    blaze_sim::check(Config::cases(256), |tape| {
        let x = tape.int_in(-4_i64..=4, "scrutinee");
        let yes = tape.index(2, "bool scrutinee") != 0;
        let expected = if x == -1 { 0 } else { x } + i64::from(yes);
        compare(
            source,
            Observation { value: expected, drops: Vec::new() },
            evaluate(source, &[x, i64::from(yes)])?,
            blaze_sim::NoPlant,
        )
    });
}

blaze_sim::plants! {
    /// Remove or reorder real drop operations before the checked stage transition.
    enum DropPlant breaks Divergence {
        None,
        MissingDrop => Divergence::Drops { .. },
        ReversedDrops => Divergence::Drops { .. },
    }
}

fn conditional_drops(
    tape: &Tape,
    plant: impl Planted<DropPlant>,
) -> Result<(), Broken<Divergence>> {
    let alloc = Heap::process().alloc();
    with alloc = alloc { conditional_drops_in(tape, plant) }
}

fn conditional_drops_in(
    tape: &Tape,
    plant: impl Planted<DropPlant>,
) -> Result<(), Broken<Divergence>> using alloc: Alloc<'_> {
    // AIR's public construction seam lets us exercise nonempty destruction traces without
    // assuming a source-level resource intrinsic. The independent model is a scope stack:
    // the outer token always exists, the inner token exists only on the taken branch.
    let inner_live = tape.one_in(2, "initialize inner token");
    let outer = tape.int_in(1_u32..=1_000, "outer drop id");
    let inner = outer + 1_000;
    let value = tape.int_in(-100_i64..=100, "drop fixture value");
    let mut air = guard_air(AirFunc::<StageA>::new(&[Ty::Bool, Ty::I64], Ty::I64));
    air.places.push(Place { ty: Ty::I64, mutable: false, drop_id: Some(outer) });
    air.places.push(Place { ty: Ty::I64, mutable: false, drop_id: Some(inner) });
    let condition = air.push(Op::Param, Ty::Bool, &[0]);
    let input = air.push(Op::Param, Ty::I64, &[1]);
    air.push(Op::StorageLive, Ty::Unit, &[0]);
    air.push(Op::StorageLive, Ty::Unit, &[1]);
    air.push(Op::StorePlace, Ty::Unit, &[0, input]);
    let branch = air.push(Op::Branch, Ty::Unit, &[condition, 0, 0]);
    let taken = u32::try_from(air.ops.len()).expect("tiny fixture fits u32");
    air.block_starts.push(taken);
    air.block_kinds.push(0);
    air.push(Op::StorePlace, Ty::Unit, &[1, input]);
    let taken_jump = air.push(Op::Jump, Ty::Unit, &[0]);
    let skipped = u32::try_from(air.ops.len()).expect("tiny fixture fits u32");
    air.block_starts.push(skipped);
    air.block_kinds.push(0);
    let skipped_jump = air.push(Op::Jump, Ty::Unit, &[0]);
    let joined = u32::try_from(air.ops.len()).expect("tiny fixture fits u32");
    air.block_starts.push(joined);
    air.block_kinds.push(0);
    let inner_drop = air.push(Op::DropPlace, Ty::Unit, &[1]);
    let outer_drop = air.push(Op::DropPlace, Ty::Unit, &[0]);
    air.push(Op::Return, Ty::Unit, &[input]);
    let branch_data =
        usize::try_from(air.data[usize::try_from(branch).expect("tiny instruction index")])
            .expect("tiny operand index");
    air.extra[branch_data + 1] = taken;
    air.extra[branch_data + 2] = skipped;
    for jump in [taken_jump, skipped_jump] {
        let data =
            usize::try_from(air.data[usize::try_from(jump).expect("tiny instruction index")])
                .expect("tiny operand index");
        air.extra[data] = joined;
    }
    let inner_drop = usize::try_from(inner_drop).expect("tiny instruction index");
    let outer_drop = usize::try_from(outer_drop).expect("tiny instruction index");
    if plant.has(DropPlant::MissingDrop) {
        // StorageDead has the same operand shape but omits destruction of the live token.
        air.ops[inner_drop] = Op::StorageDead;
    }
    if plant.has(DropPlant::ReversedDrops) {
        let inner_operand = usize::try_from(air.data[inner_drop]).expect("tiny operand index");
        let outer_operand = usize::try_from(air.data[outer_drop]).expect("tiny operand index");
        air.extra.swap(inner_operand, outer_operand);
    }
    let source = "conditional drop AIR fixture";
    let identity = air.buffer_identity();
    let lowered = guard_air(LinearGuard::dismiss(air).lower()
        .map_err(|why| reject_air("drop lowering", source, why))?);
    if identity != lowered.buffer_identity() {
        return Err(Broken::Oracle(Divergence::BufferMoved { source: source.to_owned() }));
    }
    let proof = lowered.verify().map_err(|why| reject_air("drop verification", source, why))?;
    let actual = proof
        .evaluate(&[i64::from(inner_live), value])
        .map(|outcome| observe(outcome, alloc))
        .map_err(|why| reject_air("drop evaluation", source, why))?;
    let expected =
        Observation { value, drops: if inner_live { vec![inner, outer] } else { vec![outer] } };
    compare(source, expected, actual, blaze_sim::NoPlant)
}

#[test]
fn conditional_drop_flags_and_order_match_a_scope_stack() {
    blaze_sim::check(Config::cases(512), |tape| conditional_drops(tape, blaze_sim::NoPlant));
}

#[test]
fn typed_controls_detect_missing_and_reordered_real_drop_ops() {
    blaze_sim::controls(Config::cases(64), |tape, plant: DropPlant| conditional_drops(tape, plant));
}

blaze_sim::plants! {
    /// Corruptions at the differential observation seam, each judged by its own invariant.
    enum ObservationPlant breaks Divergence {
        None,
        WrongValue => Divergence::Value { .. },
        ExtraDrop => Divergence::Drops { .. },
    }
}

fn rejected(phase: &'static str, source: &str, why: impl fmt::Display) -> Broken<Divergence> {
    Broken::Oracle(Divergence::Rejected { phase, source: source.to_owned(), why: why.to_string() })
}

fn reject_air(phase: &'static str, source: &str, why: Error) -> Broken<Divergence> {
    why.describe(Heap::process().alloc(), |why| rejected(phase, source, why))
}

fn reject_record(
    phase: &'static str,
    source: &str,
    why: blaze_air::AirRecordError,
) -> Broken<Divergence> {
    let why = LinearGuard::new(why, |why: blaze_air::AirRecordError| {
        why.drop_with(Heap::process().alloc());
    });
    rejected(phase, source, &*why)
}

struct CheckStream<'a> {
    air: &'a AirFunc<StageB>,
    index: usize,
    block: usize,
}

impl SsaSink for CheckStream<'_> {
    type Error = &'static str;

    fn begin_function(&mut self, layout: AirLayout<'_>) -> Result<(), Self::Error> {
        if !core::ptr::eq(layout.params, self.air.params.as_slice())
            || layout.return_ty != self.air.return_ty
            || layout.metadata != self.air.metadata
            || !core::ptr::eq(layout.places, self.air.places.as_slice())
            || !core::ptr::eq(layout.block_starts, self.air.block_starts.as_slice())
            || !core::ptr::eq(layout.block_kinds, self.air.block_kinds.as_slice())
        {
            return Err("function layout changed during emission");
        }
        Ok(())
    }

    fn begin_block(&mut self, label: u32, kind: u8) -> Result<(), Self::Error> {
        if self.air.block_starts.get(self.block) != Some(&label)
            || self.air.block_kinds.get(self.block) != Some(&kind)
            || label as usize != self.index
        {
            return Err("block header changed during emission");
        }
        self.block += 1;
        Ok(())
    }

    fn instruction(&mut self, instruction: AirInstruction<'_>) -> Result<(), Self::Error> {
        let i = self.index;
        if i >= self.air.ops.len()
            || self.air.block_starts.get(self.block).is_some_and(|&label| label as usize <= i)
        {
            return Err("instruction emitted outside its block");
        }
        let end = self.air.data.get(i + 1).map_or(self.air.extra.len(), |&end| end as usize);
        let operands = &self.air.extra[self.air.data[i] as usize..end];
        if instruction != (AirInstruction {
            index: i as u32,
            op: self.air.ops[i],
            ty: self.air.tys[i],
            flags: self.air.flags[i],
            operands,
            attrs: self.air.attrs[i],
            loc: self.air.locs[i],
        }) || instruction.operands.as_ptr() != operands.as_ptr()
        {
            return Err("instruction changed or operand words were copied during emission");
        }
        self.index += 1;
        Ok(())
    }

    fn end_function(&mut self) -> Result<(), Self::Error> {
        if self.index != self.air.ops.len() || self.block != self.air.block_starts.len() {
            return Err("incomplete AIR stream");
        }
        Ok(())
    }
}

fn compile_fixture(source: &str) -> Result<AirGuard<StageA>, Broken<Divergence>> {
    let alloc = Heap::process().alloc();
    let file = LinearGuard::new(
        with alloc = alloc { ZirFile::parse(source) }
            .map_err(|why| rejected("parse", source, format!("{why:?}")))?,
        |file: ZirFile| file.drop_with(alloc),
    );
    let item = (0..file.item_kind.len())
        .find(|&index| file.item_name_text(index) == "fixture")
        .ok_or_else(|| Broken::Harness(format!("fixture missing from directory: {source}")))?;
    with alloc = alloc { compile(&file, item) }
        .map(guard_air)
        .map_err(|why| reject_air("compile", source, why))
}

fn lower_fixture(source: &str) -> Result<AirGuard<StageB>, Broken<Divergence>> {
    lower_in_place(source, compile_fixture(source)?)
}

fn lower_in_place(
    source: &str,
    stage_a: AirGuard<StageA>,
) -> Result<AirGuard<StageB>, Broken<Divergence>> {
    let alloc = Heap::process().alloc();
    let identity = stage_a.buffer_identity();
    let stage_b = with alloc = alloc { LinearGuard::dismiss(stage_a).lower() }
        .map(guard_air)
        .map_err(|why| reject_air("lower", source, why))?;
    if identity != stage_b.buffer_identity() {
        return Err(Broken::Oracle(Divergence::BufferMoved { source: source.to_owned() }));
    }
    Ok(stage_b)
}

fn execute(
    source: &str,
    stage_b: &AirFunc<StageB>,
    args: &[i64],
) -> Result<Result<Observation, Error>, Broken<Divergence>> {
    let alloc = Heap::process().alloc();
    let proof = with alloc = alloc { stage_b.verify() }
        .map_err(|why| reject_air("verify", source, why))?;
    let mut stream = CheckStream { air: stage_b, index: 0, block: 0 };
    AirToSink::emit(&proof, &mut stream).map_err(|why| rejected("stream", source, why))?;
    Ok(with alloc = alloc { proof.evaluate(args) }.map(|outcome| observe(outcome, alloc)))
}

fn evaluate(source: &str, args: &[i64]) -> Result<Observation, Broken<Divergence>> {
    let stage_b = lower_fixture(source)?;
    execute(source, &stage_b, args)?.map_err(|why| reject_air("evaluate", source, why))
}

fn compare(
    source: &str,
    expected: Observation,
    mut actual: Observation,
    plant: impl Planted<ObservationPlant>,
) -> Result<(), Broken<Divergence>> {
    if plant.has(ObservationPlant::WrongValue) {
        actual.value = actual.value.wrapping_add(1);
    }
    if plant.has(ObservationPlant::ExtraDrop) {
        actual.drops.push(u32::MAX);
    }
    if actual.value != expected.value {
        return Err(Broken::Oracle(Divergence::Value {
            source: source.to_owned(),
            expected: expected.value,
            actual: actual.value,
        }));
    }
    if actual.drops != expected.drops {
        return Err(Broken::Oracle(Divergence::Drops {
            source: source.to_owned(),
            expected: expected.drops,
            actual: actual.drops,
        }));
    }
    Ok(())
}

fn arithmetic(
    tape: &Tape,
    plant: impl Planted<ObservationPlant>,
) -> Result<(), Broken<Divergence>> {
    // Small signed operands exercise both branches without making overflow policy an oracle.
    let x = tape.int_in(-100_i64..=100, "x");
    let y = tape.int_in(-100_i64..=100, "y");
    let offset = tape.int_in(1_i64..=20, "offset");
    let family = tape.index(4, "integer identity");
    let (body, expected) = match family {
        // Difference of squares: the reference deliberately uses another expression tree.
        0 => ("let a = x - y; let b = x + y; a * b".to_owned(), x * x - y * y),
        // Recover the minimum without evaluating the generated branch expression.
        1 => ("if x < y { x } else { y }".to_owned(), (x + y - (x - y).abs()) / 2),
        2 => (format!("let a = x + {offset}; let b = y - {offset}; a + b"), x + y),
        // Negation and precedence, with a reference expanded algebraically.
        _ => (format!("-(x - y) * {offset}"), y * offset - x * offset),
    };
    // Put the draws into the source, so the search compiles distinct programs rather than
    // repeatedly compiling one body and varying only its interpreter arguments.
    let source = format!("#![no_std]\nfn fixture() -> i64 {{ let x = {x}; let y = {y}; {body} }}");
    let actual = evaluate(&source, &[])?;
    compare(&source, Observation { value: expected, drops: Vec::new() }, actual, plant)
}

#[test]
fn generated_integer_programs_match_an_independent_reference() {
    blaze_sim::check(Config::cases(2_048), |tape| arithmetic(tape, blaze_sim::NoPlant));
}

#[test]
fn typed_controls_detect_wrong_values_and_drop_traces() {
    blaze_sim::controls(Config::cases(64), |tape, plant: ObservationPlant| arithmetic(tape, plant));
}

#[test]
fn air_to_sink_borrows_reopened_record_columns() {
    let alloc = Heap::process().alloc();
    let source = "fn fixture(x: i64) -> i64 { if x > 0 { x + 1 } else { x - 1 } }";
    let file = LinearGuard::new(
        with alloc = alloc { ZirFile::parse(source) }.expect("fixture parses"),
        |file: ZirFile| file.drop_with(alloc),
    );
    let stage_a = with alloc = alloc { compile(&file, 0) }.expect("fixture compiles");
    let identity = stage_a.buffer_identity();
    let stage_b = guard_air(with alloc = alloc { stage_a.lower() }.expect("fixture lowers"));
    assert_eq!(identity, stage_b.buffer_identity());
    let proof = with alloc = alloc { stage_b.verify() }.expect("fixture verifies");
    let bytes = proof.to_record(blaze_format::Own(alloc));
    let reopened = guard_air(with alloc = alloc { AirFunc::<StageB>::read_record(&bytes) }
        .expect("fixture record reopens"));
    let proof = with alloc = alloc { reopened.verify() }.expect("fixture record verifies");
    let mut stream = CheckStream { air: &reopened, index: 0, block: 0 };

    ALLOCATIONS.with(|count| count.set(0));
    let layout = core::hint::black_box(Layout::new::<u8>());
    // SAFETY: this is a nonzero layout. Release the allocation with the same layout.
    let probe = core::hint::black_box(unsafe { std::alloc::alloc(layout) });
    assert!(!probe.is_null());
    let observed = ALLOCATIONS.with(|count| count.replace(0));
    unsafe { std::alloc::dealloc(probe, layout) };
    let result = AirToSink::emit(&proof, &mut stream);
    let used = ALLOCATIONS.with(|count| count.get());
    result.expect("the emitted stream matches the original columns");
    // Blaze's launcher can supply the process allocator. Only interpret the
    // counter on launchers where the positive control reaches this allocator.
    match observed {
        0 => eprintln!("allocation counter unavailable in this launcher; checked borrowed columns"),
        1 => assert_eq!(used, 0),
        count => panic!("allocator probe counted {count} allocations, expected one"),
    }
}

thread_local! {
    static ALLOCATIONS: Cell<usize> = const { Cell::new(0) };
}

struct CountingAllocator;

// SAFETY: all pointers and layouts pass through unchanged to System.
unsafe impl GlobalAlloc for CountingAllocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let _ = ALLOCATIONS.try_with(|count| count.set(count.get().wrapping_add(1)));
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        let _ = ALLOCATIONS.try_with(|count| count.set(count.get().wrapping_add(1)));
        unsafe { System.realloc(ptr, layout, new_size) }
    }
}

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

#[test]
fn backend_proof_refuses_a_stage_a_operation_in_stage_b() {
    let alloc = Heap::process().alloc();
    let source = "#![no_std]\nfn fixture(x: i64) -> i64 { let y = x + 1; y }";
    let file = LinearGuard::new(
        with alloc = alloc { ZirFile::parse(source) }.expect("valid scalar fixture"),
        |file: ZirFile| file.drop_with(alloc),
    );
    let item = (0..file.item_kind.len())
        .find(|&index| file.item_name_text(index) == "fixture")
        .expect("fixture function");
    let mut stage_b = guard_air(with alloc = alloc {
        compile(&file, item).expect("compile").lower().expect("lower")
    });
    with alloc = alloc { stage_b.verify() }.expect("uncorrupted Stage B verifies");
    let instruction =
        stage_b.ops.iter().position(|op| *op == Op::Store).expect("a real lowered local store");
    // Same operand shape and type; the stage boundary alone must refuse the leaked op.
    stage_b.ops[instruction] = Op::StorePlace;
    let Err(error) = (with alloc = alloc { stage_b.verify() }) else {
        panic!("expected verification to reject a Stage A opcode");
    };
    assert!(error.describe(alloc, |error| matches!(error, Error::Stage { inst } if *inst == instruction)));
}

#[cfg(feature = "jit-runner")]
#[test]
fn real_binary_runs_the_leaf_smoke() {
    // This is the real production entry point, so a library-only implementation cannot pass.
    // The outer `blaze test` invocation must also carry its own timeout.
    let result = std::process::Command::new("timeout")
        .args(["120s", env!("CARGO_BIN_EXE_blaze-two-ir")])
        .output()
        .expect("run the blaze-two-ir binary with a deadline");
    assert!(
        result.status.success(),
        "status: {}\nstdout:\n{}\nstderr:\n{}",
        result.status,
        String::from_utf8_lossy(&result.stdout),
        String::from_utf8_lossy(&result.stderr)
    );
    let stdout = String::from_utf8(result.stdout).expect("UTF-8 smoke report");
    assert!(stdout.contains("blaze-ids: parsed "), "{stdout}");
    assert!(
        stdout.contains("lowered and verified below in place; 9 reference evaluations passed"),
        "{stdout}"
    );
    assert!(stdout.contains("blaze-int: parsed "), "{stdout}");
    assert!(stdout.contains("blaze-int: parsed 3 real source files"), "{stdout}");
    for (name, count) in [("blaze-ids", 18), ("blaze-int", 3)] {
        let report = format!("{name}: checked BZZIR01 and signature invariance for {count} sources");
        assert!(stdout.contains(&report), "{stdout}");
    }
}

#[cfg(feature = "jit-runner")]
fn verify_production_corpus(name: &'static str, min_files: usize, min_items: usize) {
    let cwd = std::env::current_dir().expect("working directory");
    let root = cwd.ancestors()
        .find(|path| path.join("crates/blaze-air/Cargo.toml").is_file())
        .expect("locate corpus workspace");
    let counts = corpus::verify(root, &[name], Heap::process()).expect("verify corpus");
    let [count] = counts.as_slice() else { panic!("expected one corpus crate") };
    assert_eq!(count.name, name, "{count:?}");
    assert_eq!(count.verified_files, count.files, "{count:?}");
    assert!(count.files >= min_files, "expected at least {min_files} files: {count:?}");
    assert!(count.items >= min_items, "expected at least {min_items} items: {count:?}");
    assert_eq!(count.lowered + count.rejected, count.functions, "{count:?}");
    assert!(count.native_emitted <= count.lowered, "{count:?}");
    assert!(count.lowered > 0, "{count:?}");
}

#[cfg(feature = "jit-runner")]
#[test]
fn production_cas_corpus() {
    verify_production_corpus("blaze-cas", 47, 4827);
}

#[cfg(feature = "jit-runner")]
#[test]
fn production_std_corpus() {
    verify_production_corpus("blaze-std", 426, 27067);
}

#[cfg(feature = "jit-runner")]
#[test]
fn production_core_corpus() {
    verify_production_corpus("blaze-core", 156, 13268);
}
