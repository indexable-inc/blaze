use super::*;
use std::cell::RefCell;

const MATCH: &str = "
enum Tag { A(i64), B(i64, i64), C, D }
fn fixture(kind: i64, x: i64, y: i64) -> i64 {
    let tag = if kind == 0 { Tag::A(x) }
        else if kind == 1 { Tag::B(x, y) }
        else if kind == 2 { Tag::C }
        else { Tag::D };
    match tag {
        Tag::A(value) if value > 0 => value + 100,
        Tag::A(0) => 20,
        Tag::A(value) => match value { -1 => -51, _ => value - 50 },
        Tag::B(left, right) => left - right,
        Tag::C => 17,
        _ => 31,
    }
}
";

enum Tag {
    A(i64),
    B(i64, i64),
    C,
    D,
}

fn rust_match(tag: Tag) -> i64 {
    match tag {
        Tag::A(value) if value > 0 => value + 100,
        Tag::A(0) => 20,
        Tag::A(value) => value - 50,
        Tag::B(left, right) => left - right,
        Tag::C => 17,
        Tag::D => 31,
    }
}

fn operand<S>(air: &AirFunc<S>, inst: usize, arg: usize) -> usize {
    air.data[inst] as usize + arg
}

fn with_record<T>(
    source: &str,
    air: &AirFunc<StageB>,
    run: impl FnOnce(&AirFunc<StageB>) -> Result<T, Broken<Divergence>>,
) -> Result<T, Broken<Divergence>> {
    let alloc = Heap::process().alloc();
    let proof = with alloc = alloc { air.verify() }
        .map_err(|why| reject_air("verify", source, why))?;
    let bytes = proof.to_record(blaze_format::Own(alloc));
    let reopened = with alloc = alloc { AirFunc::<StageB>::read_record(&bytes) }
        .map(guard_air)
        .map_err(|why| reject_record("read BZAIR01", source, why))?;
    run(&reopened)
}

pub(super) struct ReplayStream {
    alloc: Alloc<'static>,
    air: Option<AirGuard<StageA>>,
}

impl ReplayStream {
    pub(super) fn new(alloc: Alloc<'static>) -> Self {
        Self { alloc, air: None }
    }

    pub(super) fn finish(self) -> AirGuard<StageA> {
        self.air.expect("completed replay has a function")
    }
}

impl SsaSink for ReplayStream {
    type Error = &'static str;

    fn begin_function(&mut self, layout: AirLayout<'_>) -> Result<(), Self::Error> {
        let alloc = self.alloc;
        with alloc = alloc {
            let mut air = guard_air(AirFunc::new(layout.params, layout.return_ty));
            air.metadata = layout.metadata;
            air.places.extend_from_slice(layout.places);
            air.block_starts.clear();
            air.block_kinds.clear();
            self.air = Some(air);
        }
        Ok(())
    }

    fn begin_block(&mut self, label: u32, kind: u8) -> Result<(), Self::Error> {
        let air = self.air.as_mut().ok_or("emitted block before function header")?;
        if label as usize != air.ops.len() {
            return Err("emitted block label does not match the program position");
        }
        let alloc = self.alloc;
        with alloc = alloc {
            air.block_starts.push(label);
            air.block_kinds.push(kind);
        }
        Ok(())
    }

    fn instruction(&mut self, instruction: AirInstruction<'_>) -> Result<(), Self::Error> {
        let air = self.air.as_mut().ok_or("emitted instruction before function header")?;
        let alloc = self.alloc;
        let index = with alloc = alloc {
            air.push(instruction.op, instruction.ty, instruction.operands)
        };
        if index != instruction.index {
            return Err("emitted SSA index does not match the program position");
        }
        let i = index as usize;
        air.flags[i] = instruction.flags;
        air.attrs[i] = instruction.attrs;
        air.locs[i] = instruction.loc;
        Ok(())
    }

    fn end_function(&mut self) -> Result<(), Self::Error> {
        Ok(())
    }
}

fn match_case(
    tape: &Tape,
    plant: impl Planted<MatchPlant>,
) -> Result<(), Broken<Divergence>> {
    let x = tape.int_in(1_i64..=100, "positive payload");
    let y = x + tape.int_in(1_i64..=100, "distinct second payload");
    let mut air = compile_fixture(MATCH)?;
    if plant.has(MatchPlant::WrongArm) {
        let ctor = air.ops.iter().enumerate().find(|&(i, op)| {
            *op == Op::EnumStart && air.extra[operand(&air, i, 0)] == 2
        }).expect("unit variant C constructor").0;
        let tag = operand(&air, ctor, 0);
        air.extra[tag] = 3;
    }
    if plant.has(MatchPlant::WrongPayload) {
        let payload = air.ops.iter().enumerate().find(|&(i, op)| {
            *op == Op::Payload && air.extra[operand(&air, i, 1)] == 1
        }).expect("right payload extraction").0;
        let field = operand(&air, payload, 1);
        air.extra[field] = 0;
    }
    let lowered = lower_in_place(MATCH, air)?;
    with_record(MATCH, &lowered, |air| {
        let alloc = Heap::process().alloc();
        let proof = with alloc = alloc { air.verify() }
            .map_err(|why| reject_air("verify match", MATCH, why))?;
        let mut stream = ReplayStream::new(alloc);
        AirToSink::emit(&proof, &mut stream).map_err(|why| rejected("stream match", MATCH, why))?;
        let replay = lower_in_place(MATCH, stream.finish())?;
        let replay = with alloc = alloc { replay.verify() }
            .map_err(|why| reject_air("verify replay", MATCH, why))?;
        for (kind, input, tag) in [
            (0, x, Tag::A(x)),
            (0, 0, Tag::A(0)),
            (0, -x, Tag::A(-x)),
            (1, x, Tag::B(x, y)),
            (2, x, Tag::C),
            (3, x, Tag::D),
        ] {
            let args = [kind, input, y];
            let expected = rust_match(tag);
            for entry in [&proof, &replay] {
                let result = with alloc = alloc { entry.evaluate(&args) };
                compare(
                    MATCH,
                    Observation { value: expected, drops: Vec::new() },
                    observe(result.map_err(|why| reject_air("evaluate match", MATCH, why))?, alloc),
                    blaze_sim::NoPlant,
                )?;
            }
        }
        Ok(())
    })
}

#[test]
fn match_enum_destructuring_matches_rust() {
    blaze_sim::check(Config::cases(128), |tape| match_case(tape, blaze_sim::NoPlant));
}

#[test]
fn controls_detect_wrong_match_arm_or_payload() {
    blaze_sim::controls(Config::cases(32), |tape, plant: MatchPlant| match_case(tape, plant));
}

const QUESTION: &str = "
enum Reply { Ok(i64), Err(i64) }
fn fixture(ok: bool, input: i64) -> Reply {
    let _outer = 101;
    let value = {
        let _inner = 201;
        let reply = if ok { Reply::Ok(input) } else { Reply::Err(input - 1) };
        let v = reply?;
        let _after = 202;
        v
    };
    Reply::Ok(value + 1)
}
";

const OPTION: &str = "
enum Maybe { Some(i64), None }
fn fixture(some: bool, input: i64) -> Maybe {
    let _outer = 101;
    let value = {
        let _inner = 201;
        let maybe = if some { Maybe::Some(input) } else { Maybe::None };
        let v = maybe?;
        let _after = 202;
        v
    };
    Maybe::Some(value + 1)
}
";

struct Tracked<'a>(u32, &'a RefCell<Vec<u32>>);

impl Drop for Tracked<'_> {
    fn drop(&mut self) {
        self.1.borrow_mut().push(self.0);
    }
}

fn rust_question(ok: bool, input: i64, trace: &RefCell<Vec<u32>>) -> Result<i64, i64> {
    let _outer = Tracked(101, trace);
    let value = {
        let _inner = Tracked(201, trace);
        let reply = if ok { Ok(input) } else { Err(input - 1) };
        let v = reply?;
        let _after = Tracked(202, trace);
        v
    };
    Ok(value + 1)
}

fn rust_option(some: bool, input: i64, trace: &RefCell<Vec<u32>>) -> Option<i64> {
    let _outer = Tracked(101, trace);
    let value = {
        let _inner = Tracked(201, trace);
        let v = some.then_some(input)?;
        let _after = Tracked(202, trace);
        v
    };
    Some(value + 1)
}

fn track_fixture_locals(air: &mut AirFunc<StageA>) {
    // AIR places carry the test destructor identity. Use the store's constant SSA
    // operand to identify source locals independently of compiler slot numbering.
    for (inst, &op) in air.ops.iter().enumerate() {
        if op != Op::StorePlace {
            continue;
        }
        let value = air.extra[operand(air, inst, 1)] as usize;
        if air.ops[value] != Op::Const {
            continue;
        }
        let id = air.extra[operand(air, value, 0)];
        if matches!(id, 101 | 201 | 202) && air.extra[operand(air, value, 1)] == 0 {
            let place = air.extra[operand(air, inst, 0)] as usize;
            air.places[place].drop_id = Some(id);
        }
    }
}

fn plant_question(air: &mut AirFunc<StageA>, plant: impl Planted<QuestionPlant>) {
    if !plant.has(QuestionPlant::MissingDrop) && !plant.has(QuestionPlant::ReversedDrops) {
        return;
    }
    let (a, b) = air.block_starts.iter().copied().enumerate().find_map(|(block, start)| {
        let end = air.block_starts.get(block + 1).map_or(air.ops.len(), |&end| end as usize);
        if air.ops[end - 1] != Op::Return {
            return None;
        }
        let drop = |id| (start as usize..end).find(|&inst| {
            air.ops[inst] == Op::DropPlace
                && air.places[air.extra[operand(air, inst, 0)] as usize].drop_id == Some(id)
        });
        Some((drop(201)?, drop(101)?))
    }).expect("early return drops inner and outer locals");
    if plant.has(QuestionPlant::MissingDrop) {
        air.ops[a] = Op::StorageDead;
    } else {
        assert_eq!(air.ops[a + 1], Op::StorageDead);
        assert_eq!(air.ops[b + 1], Op::StorageDead);
        let a_drop = operand(air, a, 0);
        let b_drop = operand(air, b, 0);
        let a_dead = operand(air, a + 1, 0);
        let b_dead = operand(air, b + 1, 0);
        air.extra.swap(a_drop, b_drop);
        air.extra.swap(a_dead, b_dead);
    }
}

fn question_case(
    option: bool,
    input: i64,
    plant: impl Planted<QuestionPlant>,
) -> Result<(), Broken<Divergence>> {
    let source = if option { OPTION } else { QUESTION };
    let mut air = compile_fixture(source)?;
    track_fixture_locals(&mut air);
    plant_question(&mut air, plant);
    let lowered = lower_in_place(source, air)?;
    with_record(source, &lowered, |air| {
        let alloc = Heap::process().alloc();
        let proof = with alloc = alloc { air.verify() }
            .map_err(|why| reject_air("verify question", source, why))?;
        let mut stream = CheckStream { air, index: 0, block: 0 };
        AirToSink::emit(&proof, &mut stream).map_err(|why| rejected("stream question", source, why))?;
        for ok in [false, true] {
            let trace = RefCell::new(Vec::new());
            let (variant, tag, value) = if option {
                match rust_option(ok, input, &trace) {
                    Some(value) => ("Some", 0, value),
                    None => ("None", 1, 0),
                }
            } else {
                match rust_question(ok, input, &trace) {
                    Ok(value) => ("Ok", 0, value),
                    Err(value) => ("Err", 1, value),
                }
            };
            let (actual, actual_tag) = with alloc = alloc {
                proof.evaluate_tagged(&[i64::from(ok), input])
            }.map_err(|why| reject_air("evaluate question", source, why))?;
            let actual = observe(actual, alloc);
            if actual_tag != Some(tag) {
                return Err(Broken::Oracle(Divergence::Verdict {
                    source: source.to_owned(),
                    expected: variant,
                    actual: format!("discriminant {actual_tag:?}"),
                }));
            }
            compare(
                source,
                Observation { value, drops: trace.into_inner() },
                actual,
                blaze_sim::NoPlant,
            )?;
        }
        Ok(())
    })
}

#[test]
fn question_mark_early_return_drops_lifo() {
    blaze_sim::check(Config::cases(128), |tape| {
        let input = tape.int_in(-100_i64..=100, "enum payload");
        question_case(false, input, blaze_sim::NoPlant)?;
        question_case(true, input, blaze_sim::NoPlant)
    });
}

#[test]
fn controls_detect_wrong_question_mark_drop_order() {
    blaze_sim::controls(Config::cases(32), |tape, plant: QuestionPlant| {
        question_case(false, tape.int_in(-100_i64..=100, "result payload"), plant)
    });
}

const USING: &str = "
struct Cap(i64);
fn leaf(x: i64) using cap: Cap -> i64 { x - cap.0 }
fn middle(x: i64) using { cap: Cap } -> i64 { leaf(x + 2) }
fn fixture(x: i64) using cap: Cap -> i64 { middle(x * 3) }
";

struct Cap(i64);

fn rust_leaf(x: i64, cap: &Cap) -> i64 {
    x - cap.0
}

fn rust_middle(x: i64, cap: &Cap) -> i64 {
    rust_leaf(x + 2, cap)
}

struct CapabilityStream<'a> {
    columns: CheckStream<'a>,
    capability: Ty,
    forwarded_to: [Option<u32>; 2],
}

impl SsaSink for CapabilityStream<'_> {
    type Error = &'static str;

    fn begin_function(&mut self, layout: AirLayout<'_>) -> Result<(), Self::Error> {
        if layout.params != [Ty::I64, self.capability] {
            return Err("missing explicit capability parameter");
        }
        self.columns.begin_function(layout)
    }

    fn begin_block(&mut self, label: u32, kind: u8) -> Result<(), Self::Error> {
        self.columns.begin_block(label, kind)
    }

    fn instruction(&mut self, instruction: AirInstruction<'_>) -> Result<(), Self::Error> {
        if instruction.op == Op::CallArg {
            let &[callee, arg, value] = instruction.operands else {
                return Err("call argument must identify a callee, slot, and SSA value");
            };
            if self.columns.air.tys.get(value as usize) == Some(&self.capability) {
                if arg != 1 {
                    return Err("capability passed in the wrong slot");
                }
                let slot = self.forwarded_to.iter_mut().find(|slot| slot.is_none())
                    .ok_or("too many forwarded capabilities")?;
                *slot = Some(callee);
            }
        }
        self.columns.instruction(instruction)
    }

    fn end_function(&mut self) -> Result<(), Self::Error> {
        let [Some(first), Some(second)] = self.forwarded_to else {
            return Err("missing a downstream capability argument");
        };
        if first == second {
            return Err("capability arguments should target distinct callees");
        }
        self.columns.end_function()
    }
}

#[test]
fn using_capability_threading_matches_rust() {
    blaze_sim::check(Config::cases(128), |tape| {
        let x = tape.int_in(-100_i64..=100, "ordinary argument");
        let cap = Cap(tape.int_in(-100_i64..=100, "capability value"));
        let air = lower_fixture(USING)?;
        with_record(USING, &air, |air| {
            let alloc = Heap::process().alloc();
            let &[Ty::I64, capability @ Ty::Capability(_)] = air.params.as_slice() else {
                return Err(rejected("capability signature", USING, "expected i64 and capability"));
            };
            let proof = with alloc = alloc { air.verify() }
                .map_err(|why| reject_air("verify using", USING, why))?;
            let mut stream = CapabilityStream {
                columns: CheckStream { air, index: 0, block: 0 },
                capability,
                forwarded_to: [None; 2],
            };
            AirToSink::emit(&proof, &mut stream).map_err(|why| rejected("stream using", USING, why))?;
            let actual = with alloc = alloc { proof.evaluate(&[x, cap.0]) }
                .map(|outcome| observe(outcome, alloc))
                .map_err(|why| reject_air("evaluate using", USING, why))?;
            compare(
                USING,
                Observation { value: rust_middle(x * 3, &cap), drops: Vec::new() },
                actual,
                blaze_sim::NoPlant,
            )
        })
    });
}
