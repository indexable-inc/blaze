//! The coroutine pass ([`crate::coroutine`]) against its oracle (docs/plan/design/coroutines.md,
//! "Proof by simulation"; decision D73: "the LIR pass is tested the same way, on LIR").
//!
//! One interpreter gives the operations their meaning; two drivers use it. The direct run is
//! the body as the builder wrote it: one frame alive from the first poll to the end, a
//! `suspend` being "this poll returned its values; the next poll's context replaces the
//! context parameter; go on at the resume block, or at the cancel block if the state is
//! dropped here". The machine run keeps only the state between polls: a new frame for each
//! call of `poll`, then `drop` when the schedule cancels. A pointer into the frame of an
//! earlier call is a fault, as is a load of bytes nothing wrote. For random bodies (slots,
//! stores and loads, a slot's address held in a value and in memory, calls of `observe`,
//! branches with a joined value, counted loops with a suspend inside, early returns) and
//! every schedule (to the end; dropped before the first poll; dropped after the n-th
//! Pending), the two traces are equal.
//!
//! `crate::eval` is not used: it has no calls, no pointers in memory and no memory outside
//! the frame, so the interpreter here is the test's own, for the operations the generator and
//! the pass write and no other.
//!
//! The rules tested are the Reference's (Await expressions): "If the call to poll returns
//! Poll::Pending, then the future returns Poll::Pending, suspending its state so that, when
//! the surrounding async context is re-polled, execution returns to step 3", and
//! (Destructors) "When control flow leaves a drop scope all variables associated to that
//! scope are dropped": the cancel path is the builder's, and the pass must run exactly it.

use crate::tests::must_ok_msg;
use core::alloc::Allocator;

use blaze_own::testing::TestHeap;

use blaze_sim::{Broke, Config, Tape, check, control};

use crate::{
    Block, BlockKind, BuildError, Builder, Flags, Full, Func, IntCond, Op, Ty, Value, View,
    builder::{MemAttrs, Param, Variadic},
    coroutine::{CoroutineError, PANICKED, Plant, Saved, Shape, Split, StateField, split, split_planted},
    func::{Conv, RefId, RefKind, SigId, SlotId, SlotKind},
    op::Target,
    parse_in, print, verify,
};

/// The bytes of the two `i64` upvars every body here has.
const PREFIX: u32 = 16;
/// The first of a body's two returns: `Poll`'s tag as these bodies write it.
const PENDING: u64 = 0;
const READY: u64 = 1;
/// The entry parameters: the state pointer, then the context.
const STATE: u32 = 0;
const CX: usize = 1;
const FUEL: u64 = 200_000;

type Fault = &'static str;
const UNINIT: Fault = "a load of uninitialised bytes";
const UNDEF: Fault = "a use of an undefined value";
const OLD_FRAME: Fault = "a pointer into the frame of an earlier poll";
const DIVERGED: &str = "the two runs diverged";
const FAULTED: &str = "the machine run faulted";
/// The machine's check after an unwind (ASYNC.md D-A5).
const POISONED: Fault = "after an unwind the tag must be PANICKED (2)";
/// The exception `may_unwind` throws: what its landing block's parameter holds.
const EXCEPTION: u64 = 0xe0;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Val {
    Int(u64),
    Ptr { region: u32, at: i64 },
    Undef,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Byte {
    Uninit,
    Int(u8),
    /// Byte `part` of a pointer.
    Ptr { region: u32, at: i64, part: u8 },
}

/// The state (region 0), or one slot of one frame.
struct Region {
    bytes: Vec<Byte>,
    live: bool,
}

#[derive(Clone, PartialEq, Eq, Debug)]
enum Event {
    Observe(u64),
    /// What a poll returned.
    Out(Vec<u64>),
    Cancelled,
    Trap(u32),
    /// The machine was polled more often than the body yields.
    Overrun,
    /// A `resume`: the unwind left the poll.
    Unwound,
}

struct World {
    regions: Vec<Region>,
    trace: Vec<Event>,
    fuel: u64,
}

/// One call's values and its slots' regions.
struct Frame {
    values: Vec<Option<Val>>,
    slots: Vec<u32>,
}

enum Stop {
    Returned(Vec<u64>),
    Suspended { resume: Block, cancel: Block, pending: Vec<u64> },
    Cancelled,
    Trapped(u32),
    /// A `resume`: the unwind left the call.
    Unwound,
}

impl World {
    /// A state of `state_bytes` bytes whose first sixteen are the upvars.
    fn new(state_bytes: usize, upvars: [u64; 2]) -> World {
        let mut bytes = vec![Byte::Uninit; state_bytes];
        for (i, upvar) in upvars.iter().enumerate() {
            for (j, byte) in upvar.to_le_bytes().into_iter().enumerate() {
                bytes[8 * i + j] = Byte::Int(byte);
            }
        }
        World { regions: vec![Region { bytes, live: true }], trace: Default::default(), fuel: FUEL }
    }

    fn frame(&mut self, view: View<'_>) -> Frame {
        let mut slots = Vec::new();
        for rec in view.slots {
            slots.push(must_ok_msg(u32::try_from(self.regions.len()), "test region count"));
            self.regions.push(Region { bytes: vec![Byte::Uninit; crate::index(rec.size)], live: true });
        }
        Frame { values: vec![None; view.len()], slots }
    }

    /// A call returned: its frame is gone.
    fn end(&mut self, frame: &Frame) {
        for &region in &frame.slots {
            self.regions[crate::index(region)].live = false;
        }
    }

    fn span(&mut self, ptr: Val, offset: i32, bytes: usize) -> Result<&mut [Byte], Fault> {
        match ptr {
            Val::Ptr { region, at } => {
                let region = &mut self.regions[crate::index(region)];
                if !region.live {
                    return Err(OLD_FRAME);
                }
                let first = at.checked_add(i64::from(offset)).ok_or("address overflow")?;
                let Ok(first) = usize::try_from(first) else { return Err("an access out of its region") };
                let end = first.checked_add(bytes).ok_or("address overflow")?;
                region.bytes.get_mut(first..end).ok_or("an access out of its region")
            }
            Val::Undef => Err(UNDEF),
            Val::Int(_) => Err("an integer used as a pointer"),
        }
    }

    fn load(&mut self, ptr: Val, offset: i32, ty: Ty) -> Result<Val, Fault> {
        if ty == Ty::PTR {
            let bytes = self.span(ptr, offset, 8)?;
            return match bytes[0] {
                Byte::Uninit => Err(UNINIT),
                Byte::Int(_) => Err("a pointer loaded from integer bytes"),
                Byte::Ptr { region, at, .. } => {
                    let whole = bytes.iter().enumerate().all(|(i, &byte)| byte == Byte::Ptr { region, at, part: must_ok_msg(u8::try_from(i), "pointer byte") });
                    if whole { Ok(Val::Ptr { region, at }) } else { Err("a pointer loaded from parts of two") }
                }
            };
        }
        let bytes = self.span(ptr, offset, crate::index(ty.bits(64) / 8))?;
        let mut value = 0u64;
        for (i, &byte) in bytes.iter().enumerate() {
            match byte {
                Byte::Int(byte) => value |= u64::from(byte) << (8 * i),
                Byte::Uninit => return Err(UNINIT),
                Byte::Ptr { .. } => return Err("an integer loaded from pointer bytes"),
            }
        }
        Ok(Val::Int(value))
    }

    fn store(&mut self, value: Val, ty: Ty, ptr: Val, offset: i32) -> Result<(), Fault> {
        match value {
            Val::Undef => Err(UNDEF),
            Val::Ptr { region, at } => {
                for (i, byte) in self.span(ptr, offset, 8)?.iter_mut().enumerate() {
                    *byte = Byte::Ptr { region, at, part: must_ok_msg(u8::try_from(i), "pointer byte") };
                }
                Ok(())
            }
            Val::Int(value) => {
                for (i, byte) in self.span(ptr, offset, crate::index(ty.bits(64) / 8))?.iter_mut().enumerate() {
                    *byte = Byte::Int(value.to_le_bytes()[i]);
                }
                Ok(())
            }
        }
    }
}

fn get(frame: &Frame, value: Value) -> Result<Val, Fault> {
    frame.values[value.index()].ok_or("a use of a value this run never made")
}

fn int(frame: &Frame, value: Value) -> Result<u64, Fault> {
    match get(frame, value)? {
        Val::Int(it) => Ok(it),
        Val::Undef => Err(UNDEF),
        Val::Ptr { .. } => Err("a pointer used as an integer"),
    }
}

fn mask(value: u64, ty: Ty) -> u64 {
    match ty.bits(64) {
        64.. => value,
        bits => value & ((1u64 << bits) - 1),
    }
}

/// The target's parameters take its arguments, all read before any is written.
fn enter(frame: &mut Frame, view: View<'_>, to: Target<'_>) -> Result<Block, Fault> {
    let mut args = blaze_own::LinearGuard::new(
        blaze_own::cap::Vec::new(),
        move |v: blaze_own::cap::Vec<Val>| with alloc = blaze_own::testing::heap().alloc() { v.free() },
    );
    for value in to.args.iter() {
        with alloc = blaze_own::testing::heap().alloc() { args.push(get(frame, value)?) };
    }
    for (param, &arg) in view.params(to.block).zip(args.iter()) {
        frame.values[param] = Some(arg);
    }
    Ok(to.block)
}

fn ints(frame: &Frame, values: crate::op::Values<'_>) -> Result<Vec<u64>, Fault> {
    values.iter().map(|value| int(frame, value)).collect()
}

/// Runs `view` in `frame` from `block`, whose parameters are set, to where the call stops.
fn run(world: &mut World, view: View<'_>, frame: &mut Frame, mut block: Block) -> Result<Stop, Fault> {
    loop {
        let mut next = None;
        for inst in view.params(block).end..view.block(block).end {
            world.fuel = world.fuel.checked_sub(1).ok_or("out of fuel")?;
            let op = view.op(inst);
            let ty = view.ty(Value(must_ok_msg(u32::try_from(inst), "instruction index")));
            let mut o = view.operands(inst);
            let made = match op {
                Op::Iconst => {
                    let word = o.imm();
                    Some(Val::Int(if ty.bits(64) > 32 { u64::from_ne_bytes(i64::from(i32::from_ne_bytes(word.to_ne_bytes())).to_ne_bytes()) } else { u64::from(word) }))
                }
                Op::IconstWide => {
                    let words = o.constant();
                    let lo = u64::from(words.first().copied().unwrap_or(0));
                    let hi = u64::from(words.get(1).copied().unwrap_or(0));
                    Some(Val::Int(lo | (hi << 32)))
                }
                Op::Uninit => Some(Val::Undef),
                Op::Add | Op::Sub => {
                    let (a, b) = (int(frame, o.value())?, int(frame, o.value())?);
                    Some(Val::Int(mask(if op == Op::Add { a.wrapping_add(b) } else { a.wrapping_sub(b) }, ty)))
                }
                Op::Icmp => {
                    let cond = o.int_cond();
                    let (a, b) = (int(frame, o.value())?, int(frame, o.value())?);
                    let yes = match cond {
                        IntCond::Eq => a == b,
                        IntCond::Ne => a != b,
                        IntCond::Ult => a < b,
                        IntCond::Ule | IntCond::Ugt | IntCond::Uge
                        | IntCond::Slt | IntCond::Sle | IntCond::Sgt | IntCond::Sge => {
                            return Err("a condition the test's interpreter has not");
                        }
                    };
                    Some(Val::Int(u64::from(yes)))
                }
                Op::Zext => Some(Val::Int(int(frame, o.value())?)),
                Op::Trunc => Some(Val::Int(mask(int(frame, o.value())?, ty))),
                Op::SlotAddr => Some(Val::Ptr { region: frame.slots[o.slot().index()], at: 0 }),
                Op::SlotLive | Op::SlotDead => {
                    let region = frame.slots[o.slot().index()];
                    world.regions[crate::index(region)].bytes.fill(Byte::Uninit);
                    None
                }
                Op::PtrAdd => {
                    let ptr = get(frame, o.value())?;
                    let by = int(frame, o.value())?;
                    match ptr {
                        Val::Ptr { region, at } => Some(Val::Ptr { region, at: at.wrapping_add(i64::from_ne_bytes(by.to_ne_bytes())) }),
                        Val::Undef => return Err(UNDEF),
                        Val::Int(_) => return Err("an integer used as a pointer"),
                    }
                }
                Op::Load => {
                    let ptr = get(frame, o.value())?;
                    Some(world.load(ptr, o.offset(), ty)?)
                }
                Op::Store => {
                    let stored = o.value();
                    let value = get(frame, stored)?;
                    let ptr = get(frame, o.value())?;
                    world.store(value, view.ty(stored), ptr, o.offset())?;
                    None
                }
                // The one callee: `observe(i64)`.
                Op::Call => {
                    o.reference();
                    o.sig();
                    let seen = int(frame, o.values().get(0))?;
                    world.trace.push(Event::Observe(seen));
                    None
                }
                Op::Jump => {
                    next = Some(enter(frame, view, o.target())?);
                    None
                }
                Op::Br => {
                    let cond = int(frame, o.value())?;
                    let (then, otherwise) = (o.target(), o.target());
                    next = Some(enter(frame, view, if cond != 0 { then } else { otherwise })?);
                    None
                }
                Op::Switch => {
                    let scrutinee = o.value();
                    let on = int(frame, scrutinee)?;
                    let default = o.target();
                    let to = o.cases(scrutinee).find(|(words, _)| u64::from(words[0]) == on).map_or(default, |(_, to)| to);
                    next = Some(enter(frame, view, to)?);
                    None
                }
                Op::Return => return Ok(Stop::Returned(ints(frame, o.values())?)),
                Op::Trap => return Ok(Stop::Trapped(o.imm())),
                Op::Suspend => {
                    o.imm();
                    let (resume, cancel) = (o.block(), o.block());
                    return Ok(Stop::Suspended { resume, cancel, pending: ints(frame, o.values())? });
                }
                Op::Cancelled => return Ok(Stop::Cancelled),
                // The one invoked callee: `may_unwind(i64)`, which observes its argument and
                // unwinds when it is odd (coroutine_unwind_tests.rs).
                Op::Invoke => {
                    o.reference();
                    o.sig();
                    let (normal, unwind) = (o.block(), o.block());
                    let seen = int(frame, o.values().get(0))?;
                    world.trace.push(Event::Observe(seen));
                    if seen % 2 == 1 {
                        frame.values[view.params(unwind).start] = Some(Val::Int(EXCEPTION));
                        next = Some(unwind);
                    } else {
                        next = Some(normal);
                    }
                    None
                }
                Op::Resume => match get(frame, o.value())? {
                    Val::Int(EXCEPTION) => return Ok(Stop::Unwound),
                    Val::Int(_) | Val::Ptr { .. } | Val::Undef => {
                        return Err("a `resume` of something not the exception");
                    }
                },
                Op::Param | Op::Fconst | Op::FconstWide | Op::Vconst | Op::Null | Op::Mul | Op::Neg
                | Op::Udiv | Op::Sdiv | Op::Urem | Op::Srem | Op::And | Op::Or | Op::Xor | Op::Not
                | Op::Shl | Op::Lshr | Op::Ashr | Op::Rotl | Op::Rotr | Op::Umulhi | Op::Smulhi
                | Op::UaddSat | Op::SaddSat | Op::UsubSat | Op::SsubSat | Op::Umin | Op::Umax | Op::Smin
                | Op::Smax | Op::UaddOverflow | Op::SaddOverflow | Op::UsubOverflow | Op::SsubOverflow
                | Op::UmulOverflow | Op::SmulOverflow | Op::Clz | Op::Ctz | Op::Popcnt | Op::Bswap
                | Op::Bitrev | Op::Fcmp | Op::Select | Op::Sext | Op::Fpext | Op::Fptrunc | Op::FptoUi
                | Op::FptoSi | Op::UitoFp | Op::SitoFp | Op::Bitcast | Op::Fadd | Op::Fsub | Op::Fmul
                | Op::Fdiv | Op::Frem | Op::FminNum | Op::FmaxNum | Op::Fminimum | Op::Fmaximum
                | Op::Fcopysign | Op::Fneg | Op::Fabs | Op::Sqrt | Op::Floor | Op::Ceil | Op::Ftrunc
                | Op::Nearest | Op::Fround | Op::Fma | Op::Fmuladd | Op::Freeze | Op::Assume
                | Op::PtrAddr | Op::Expose | Op::FromExposed | Op::PtrWithAddr | Op::FuncAddr
                | Op::DataAddr | Op::TlsAddr | Op::Memcpy | Op::Memmove | Op::Memset | Op::Memcmp
                | Op::AtomicLoad | Op::AtomicStore | Op::AtomicRmw | Op::Cmpxchg | Op::Fence | Op::Splat
                | Op::Extract | Op::Insert | Op::Shuffle | Op::Swizzle | Op::ReduceAdd | Op::ReduceMul
                | Op::ReduceAnd | Op::ReduceOr | Op::ReduceXor | Op::ReduceUmin | Op::ReduceUmax
                | Op::ReduceSmin | Op::ReduceSmax | Op::ReduceFadd | Op::ReduceFmul | Op::ReduceFmin
                | Op::ReduceFmax | Op::Bitmask | Op::MaskedLoad | Op::MaskedStore | Op::Gather
                | Op::Scatter | Op::CallIndirect | Op::TargetIntrinsic | Op::Asm | Op::Project
                | Op::FrameAddress | Op::ReturnAddress | Op::StackPointer | Op::Unreachable
                | Op::InvokeIndirect | Op::TailCall | Op::TailCallIndirect | Op::AsmBr
                | Op::AddrSpaceCast | Op::GpuBarrier | Op::SubgroupOp | Op::GpuBuiltin | Op::GpuDiscard
                | Op::GpuDeriv | Op::TexSample | Op::RayQuery | Op::DynAlloca | Op::StackSave
                | Op::StackRestore => {
                    return Err("an operation the test's interpreter has not");
                }
            };
            if let Some(value) = made {
                frame.values[inst] = Some(value);
            }
        }
        match next {
            Some(to) => block = to,
            None => return Err("a block that ends in no terminator"),
        }
    }
}

/// The body as it is written: `cancel` is `None` to run to the end, `Some(0)` to drop the
/// state before its first poll, `Some(n)` to drop it parked at its n-th Pending.
fn direct(view: View<'_>, shape: Shape, upvars: [u64; 2], cancel: Option<u32>) -> Result<Vec<Event>, Fault> {
    let mut world = World::new(crate::index(PREFIX), upvars);
    let mut frame = world.frame(view);
    frame.values[crate::index(STATE)] = Some(Val::Ptr { region: 0, at: 0 });
    if cancel == Some(0) {
        return match run(&mut world, view, &mut frame, shape.unresumed)? {
            Stop::Cancelled => {
                world.trace.push(Event::Cancelled);
                Ok(world.trace)
            }
            Stop::Returned(_) | Stop::Suspended { .. } | Stop::Trapped(_) | Stop::Unwound => {
                Err("an unresumed block that does not end in `cancelled`")
            }
        };
    }
    let (mut polls, mut yields) = (1u64, 0u32);
    frame.values[CX] = Some(Val::Int(polls));
    let mut block = Block(0);
    loop {
        match run(&mut world, view, &mut frame, block)? {
            Stop::Returned(values) => {
                world.trace.push(Event::Out(values));
                break;
            }
            Stop::Suspended { resume, cancel: to, pending } => {
                world.trace.push(Event::Out(pending));
                yields += 1;
                if cancel == Some(yields) {
                    block = to;
                } else {
                    // The next poll passes its own context.
                    polls += 1;
                    frame.values[CX] = Some(Val::Int(polls));
                    block = resume;
                }
            }
            Stop::Cancelled => {
                world.trace.push(Event::Cancelled);
                break;
            }
            Stop::Trapped(code) => {
                world.trace.push(Event::Trap(code));
                break;
            }
            Stop::Unwound => {
                world.trace.push(Event::Unwound);
                break;
            }
        }
    }
    Ok(world.trace)
}

/// The pass's outputs, driven as a state machine: `poll` until it is not Pending, or `drop`
/// where `cancel` says; a state that returned is dropped too, which must do nothing.
fn machine<A: Allocator>(split: &Split<A>, upvars: [u64; 2], cancel: Option<u32>, most_polls: u64) -> Result<Vec<Event>, Fault> {
    let (poll, glue) = (split.poll().view(), split.drop_fn().view());
    let layout = split.layout();
    let mut world = World::new(crate::index(layout.size), upvars);
    let state = Val::Ptr { region: 0, at: 0 };
    // Whoever makes the state stores `Unresumed`.
    world.store(Val::Int(0), layout.tag_ty, state, must_ok_msg(i32::try_from(layout.tag_offset), "tag offset"))?;
    let dropped = |world: &mut World| -> Result<(), Fault> {
        let mut frame = world.frame(glue);
        frame.values[0] = Some(state);
        let stop = run(world, glue, &mut frame, Block(0))?;
        world.end(&frame);
        match stop {
            Stop::Returned(values) if values.is_empty() => Ok(()),
            Stop::Trapped(code) => {
                world.trace.push(Event::Trap(code));
                Ok(())
            }
            Stop::Returned(_) | Stop::Suspended { .. } | Stop::Cancelled | Stop::Unwound => {
                Err("a drop glue that does not return")
            }
        }
    };
    if cancel == Some(0) {
        dropped(&mut world)?;
        world.trace.push(Event::Cancelled);
        return Ok(world.trace);
    }
    let (mut polls, mut yields) = (0u64, 0u32);
    loop {
        polls += 1;
        if polls > most_polls {
            world.trace.push(Event::Overrun);
            break;
        }
        let mut frame = world.frame(poll);
        frame.values[crate::index(STATE)] = Some(state);
        frame.values[CX] = Some(Val::Int(polls));
        let stop = run(&mut world, poll, &mut frame, Block(0))?;
        world.end(&frame);
        match stop {
            Stop::Returned(values) => {
                let ready = values.first() != Some(&PENDING);
                world.trace.push(Event::Out(values));
                if ready {
                    dropped(&mut world)?;
                    break;
                }
                yields += 1;
                if cancel == Some(yields) {
                    dropped(&mut world)?;
                    world.trace.push(Event::Cancelled);
                    break;
                }
            }
            Stop::Trapped(code) => {
                world.trace.push(Event::Trap(code));
                break;
            }
            // An unwind out of a poll leaves the state `Panicked`; the owner then drops the
            // future while the panic passes, and that drop must do nothing.
            Stop::Unwound => {
                world.trace.push(Event::Unwound);
                if world.load(state, must_ok_msg(i32::try_from(layout.tag_offset), "tag offset"), layout.tag_ty)? != Val::Int(u64::from(PANICKED)) {
                    return Err(POISONED);
                }
                dropped(&mut world)?;
                break;
            }
            Stop::Suspended { .. } | Stop::Cancelled => return Err("a `suspend` or `cancelled` left in an output"),
        }
    }
    Ok(world.trace)
}

/// Whether the body and its split agree on every schedule.
fn agree<A: Allocator>(view: View<'_>, shape: Shape, split: &Split<A>, upvars: [u64; 2]) -> Result<(), Broke> {
    let texts = || format!("{}\npoll:\n{}\ndrop:\n{}", print(view), print(split.poll().view()), print(split.drop_fn().view()));
    for (name, func) in [("poll", split.poll()), ("drop", split.drop_fn())] {
        verify(func.view()).map_err(|e| Broke::Oracle(format!("the {name} is not LIR: {e}\n{}", texts())))?;
        if func.ops.iter().any(|&op| op == Op::Suspend.to_byte() || op == Op::Cancelled.to_byte()) {
            return Err(Broke::Oracle(format!("a `suspend` or `cancelled` left in the {name}\n{}", texts())));
        }
    }
    let full = direct(view, shape, upvars, None).map_err(|f| Broke::Harness(format!("the direct run: {f}\n{}", texts())))?;
    let yields = full.iter().filter(|event| matches!(event, Event::Out(values) if values.first() == Some(&PENDING))).count();
    let yields = must_ok_msg(u32::try_from(yields), "yield count bounded by test fuel");
    let mut schedules = blaze_own::LinearGuard::new(
        blaze_own::cap::Vec::new(),
        move |v: blaze_own::cap::Vec<Option<u32>>| with alloc = blaze_own::testing::heap().alloc() { v.free() },
    );
    with alloc = blaze_own::testing::heap().alloc() { schedules.push(None) };
    for k in 0..=yields.min(4) {
        with alloc = blaze_own::testing::heap().alloc() { schedules.push(Some(k)) };
    }
    if yields > 4 {
        with alloc = blaze_own::testing::heap().alloc() { schedules.push(Some(yields)) };
    }
    for &cancel in schedules.iter() {
        let want = direct(view, shape, upvars, cancel)
            .map_err(|f| Broke::Harness(format!("the direct run: {f} (cancel {cancel:?})\n{}", texts())))?;
        let got = machine(split, upvars, cancel, u64::from(yields) + 2)
            .map_err(|f| Broke::Oracle(format!("{FAULTED}: {f} (cancel {cancel:?}, upvars {upvars:?})\n{}", texts())))?;
        if want != got {
            return Err(Broke::Oracle(format!(
                "{DIVERGED} (cancel {cancel:?}, upvars {upvars:?})\nthe body:    {want:?}\nthe machine: {got:?}\n{}",
                texts()
            )));
        }
    }
    Ok(())
}

/// The `i64` cells of each of a random body's integer slots.
const CELLS: u32 = 2;

/// A construct a random body is inside of.
enum Open {
    If { otherwise: Block, join: Block, in_else: bool, ints: usize, ptrs: usize },
    Loop { head: Block, exit: Block, i: Value, trips: u64 },
}

/// A random body being written. Every value in `ints` and `ptrs` dominates where the next
/// statement goes.
struct Gen<'t> {
    t: &'t Tape,
    b: Builder<TestHeap, Full>,
    state: Value,
    cx: Value,
    observe: RefId,
    observe_sig: SigId,
    /// The integer slots, every cell written in the entry block.
    slots: Vec<SlotId>,
    /// A slot that always holds a pointer to a cell.
    holder: SlotId,
    ints: Vec<Value>,
    /// Pointers to cells, held in values.
    ptrs: Vec<Value>,
    open: Vec<Open>,
    points: u32,
    /// Slots made live and dead inside one statement: the state must keep none.
    temps: Vec<SlotId>,
}

impl Gen<'_> {
    fn int(&self) -> Value {
        self.ints[must_ok_msg(usize::try_from(self.t.below(crate::size64(self.ints.len()), "an integer")), "test index")]
    }

    /// The address of a slot, made here, and a cell's offset in it.
    fn cell(&mut self) -> (Value, i32) {
        let slot = self.slots[must_ok_msg(usize::try_from(self.t.below(crate::size64(self.slots.len()), "a slot")), "test index")];
        let cell = must_ok_msg(i32::try_from(self.t.below(u64::from(CELLS), "a cell")), "test cell");
        (self.b.slot_addr(slot), 8 * cell)
    }

    fn observe(&mut self, value: Value) {
        self.b.call(Flags::NONE, self.observe, self.observe_sig, &[value]);
    }

    fn load(&mut self, ptr: Value, offset: i32) -> Value {
        self.b.load(Ty::I64, Flags::NONE, ptr, offset, MemAttrs::default())
    }

    fn store(&mut self, value: Value, ptr: Value, offset: i32) {
        self.b.store(Flags::NONE, value, ptr, offset, MemAttrs::default());
    }

    /// The pointer the holder holds.
    fn held(&mut self) -> Value {
        let holder = self.b.slot_addr(self.holder);
        self.b.load(Ty::PTR, Flags::NONE, holder, 0, MemAttrs::default())
    }

    /// A pointer to a cell, as a new value.
    fn pointer(&mut self) -> Value {
        let (slot, at) = self.cell();
        let by = self.b.iconst(Ty::I64, must_ok_msg(u128::try_from(at), "nonnegative cell offset"));
        self.b.ptr_add(Flags::NONE, slot, by)
    }

    /// Observes something a path can see: a value, a cell, what a held pointer points at.
    fn look(&mut self) {
        let seen = match self.t.below(4, "a look") {
            0 => self.int(),
            1 => {
                let (slot, at) = self.cell();
                self.load(slot, at)
            }
            2 if !self.ptrs.is_empty() => {
                let ptr = self.ptrs[must_ok_msg(usize::try_from(self.t.below(crate::size64(self.ptrs.len()), "a pointer")), "test index")];
                self.load(ptr, 0)
            }
            _ => {
                let ptr = self.held();
                self.load(ptr, 0)
            }
        };
        self.observe(seen);
    }

    /// A suspension point, its cancel path, and the resume block the body goes on in.
    fn suspend(&mut self) {
        let (resume, cancel) = (self.b.create_block(BlockKind::Normal), self.b.create_block(BlockKind::Normal));
        let pending = self.b.iconst(Ty::I64, u128::from(PENDING));
        self.b.suspend(self.points, resume, cancel, &[pending, pending]);
        self.points += 1;
        self.b.begin(cancel);
        let looks = self.t.below(3, "cancel looks");
        for _ in 0..looks {
            self.look();
        }
        self.b.cancelled();
        self.b.begin(resume);
    }

    fn open_if(&mut self) {
        if self.open.len() >= 3 {
            return;
        }
        let (a, b) = (self.int(), self.int());
        let cond = self.b.icmp(IntCond::Ult, a, b);
        let [then, otherwise, join] = [(); 3].map(|_| self.b.create_block(BlockKind::Normal));
        self.b.br(Flags::NONE, cond, (then, &[]), (otherwise, &[]));
        self.b.begin(then);
        self.open.push(Open::If { otherwise, join, in_else: false, ints: self.ints.len(), ptrs: self.ptrs.len() });
    }

    fn open_loop(&mut self) {
        if self.open.len() >= 3 {
            return;
        }
        let trips = 1 + self.t.below(3, "trips");
        let zero = self.b.iconst(Ty::I64, 0);
        let (head, exit) = (self.b.create_block(BlockKind::Normal), self.b.create_block(BlockKind::Normal));
        self.b.jump((head, &[zero]));
        self.b.begin(head);
        let i = self.b.param(Ty::I64);
        self.ints.push(i);
        self.open.push(Open::Loop { head, exit, i, trips });
    }

    /// Ends the innermost construct's current part: an `if`'s then arm (by an early return or
    /// at the join), its else arm, or a loop's body.
    fn close(&mut self) {
        let Some(top) = self.open.pop() else { return };
        match top {
            Open::If { otherwise, join, in_else: false, ints, ptrs } => {
                let value = self.int();
                if self.t.below(4, "an early return") == 0 {
                    let ready = self.b.iconst(Ty::I64, u128::from(READY));
                    self.b.ret(&[ready, value]);
                } else {
                    self.b.jump((join, &[value]));
                }
                self.ints.truncate(ints);
                self.ptrs.truncate(ptrs);
                self.b.begin(otherwise);
                self.open.push(Open::If { otherwise, join, in_else: true, ints, ptrs });
            }
            Open::If { join, ints, ptrs, .. } => {
                let value = self.int();
                self.b.jump((join, &[value]));
                self.ints.truncate(ints);
                self.ptrs.truncate(ptrs);
                self.b.begin(join);
                let joined = self.b.param(Ty::I64);
                self.ints.push(joined);
            }
            Open::Loop { head, exit, i, trips } => {
                let one = self.b.iconst(Ty::I64, 1);
                let next = self.b.binary(Op::Add, Flags::NONE, i, one);
                let most = self.b.iconst(Ty::I64, u128::from(trips));
                let again = self.b.icmp(IntCond::Ult, next, most);
                self.b.br(Flags::NONE, again, (head, &[next]), (exit, &[]));
                self.b.begin(exit);
            }
        }
    }

    /// A slot live for this statement alone.
    fn temp(&mut self) {
        let slot = self.b.slot(8, 3, SlotKind::Temp);
        self.temps.push(slot);
        self.b.slot_live(slot);
        let at = self.b.slot_addr(slot);
        let value = self.int();
        self.store(value, at, 0);
        let back = self.load(at, 0);
        self.b.slot_dead(slot);
        self.ints.push(back);
    }

    fn statement(&mut self) {
        match self.t.below(17, "a statement") {
            0 => {
                let value = self.b.iconst(Ty::I64, u128::from(self.t.below(100, "a constant")));
                self.ints.push(value);
            }
            1 => {
                let (a, b) = (self.int(), self.int());
                let sum = self.b.binary(Op::Add, Flags::NONE, a, b);
                self.ints.push(sum);
            }
            2 => {
                let value = self.int();
                let (slot, at) = self.cell();
                self.store(value, slot, at);
            }
            3 => {
                let (slot, at) = self.cell();
                let value = self.load(slot, at);
                self.ints.push(value);
            }
            4 => self.look(),
            5 => {
                let cx = self.cx;
                self.observe(cx);
            }
            // A cell's address held in a value.
            6 => {
                let ptr = self.pointer();
                self.ptrs.push(ptr);
            }
            7 => {
                if !self.ptrs.is_empty() {
                    let ptr = self.ptrs[must_ok_msg(usize::try_from(self.t.below(crate::size64(self.ptrs.len()), "a pointer")), "test index")];
                    let value = self.int();
                    self.store(value, ptr, 0);
                }
            }
            // A cell's address held in memory, and a write through it.
            8 => {
                let ptr = self.pointer();
                let holder = self.b.slot_addr(self.holder);
                self.b.store(Flags::NONE, ptr, holder, 0, MemAttrs::default());
            }
            9 => {
                let ptr = self.held();
                let value = self.int();
                self.store(value, ptr, 0);
            }
            10..=12 => self.suspend(),
            13 => self.open_if(),
            14 => self.open_loop(),
            15 => self.close(),
            _ => self.temp(),
        }
    }
}

/// A random body, its shape, and the slots the state must not keep.
struct Made {
    func: Func<TestHeap>,
    shape: Shape,
    temps: Vec<SlotId>,
}

/// `(state: ptr, cx: i64) -> (i64, i64)`: the returns are `Poll`'s tag and its value.
fn own_sig<A: Allocator + Clone>(b: &mut Builder<A, Full>) {
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::PTR), Param::of(Ty::I64)],
        &[Param::of(Ty::I64), Param::of(Ty::I64)],
    );
    b.set_signature(sig);
}

fn random_body(t: &Tape) -> Result<Made, BuildError> {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    own_sig(&mut b);
    let observe_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[]);
    let observe = b.reference(RefKind::Func, 0);
    let (entry, unresumed) = (b.create_block(BlockKind::Normal), b.create_block(BlockKind::Normal));
    b.begin(entry);
    let (state, cx) = (b.param(Ty::PTR), b.param(Ty::I64));
    let mut slots = Vec::new();
    for _ in 0..1 + t.below(3, "slots") {
        slots.push(b.slot(8 * CELLS, 3, SlotKind::Named));
    }
    let holder = b.slot(8, 3, SlotKind::Temp);
    let mut g = Gen {
        t,
        b,
        state,
        cx,
        observe,
        observe_sig,
        slots,
        holder,
        ints: Vec::new(),
        ptrs: Vec::new(),
        open: Vec::new(),
        points: 0,
        temps: Vec::new(),
    };
    // The upvars, read once; every cell and the holder, written before anything reads one.
    for at in [0, 8] {
        let state = g.state;
        let upvar = g.load(state, at);
        g.ints.push(upvar);
    }
    for s in 0..g.slots.len() {
        for cell in 0..CELLS {
            let slot = g.b.slot_addr(g.slots[s]);
            let value = g.b.iconst(Ty::I64, 10 * u128::from(crate::size64(s)) + u128::from(cell) + 1);
            g.store(value, slot, 8 * must_ok_msg(i32::try_from(cell), "test cell"));
        }
    }
    let first = g.b.slot_addr(g.slots[0]);
    let holder = g.b.slot_addr(g.holder);
    g.b.store(Flags::NONE, first, holder, 0, MemAttrs::default());
    let statements = t.below(40, "statements");
    for _ in 0..statements {
        g.statement();
    }
    while !g.open.is_empty() {
        g.close();
    }
    let value = g.int();
    let ready = g.b.iconst(Ty::I64, u128::from(READY));
    g.b.ret(&[ready, value]);
    // The unresumed block drops the upvars: here it shows them.
    g.b.begin(unresumed);
    for at in [0, 8] {
        let state = g.state;
        let upvar = g.load(state, at);
        g.observe(upvar);
    }
    g.b.cancelled();
    let Gen { b, temps, .. } = g;
    let func = b.finish_checked()?;
    // Blocks are numbered in the order they were begun: the unresumed block is the last.
    let unresumed = Block(must_ok_msg(u32::try_from(func.block_starts.len()), "LIR block count") - 1);
    Ok(Made { func, shape: Shape { state_param: STATE, prefix_size: PREFIX, prefix_align: 3, unresumed }, temps })
}

fn split_error(e: CoroutineError, view: View<'_>) -> Broke {
    use crate::coroutine::CoroutineError as Error;
    match e {
        Error::Output(..) => Broke::Oracle(format!("{e}\n{}", print(view))),
        Error::Allocation(_) | Error::StampStorage { .. } | Error::FramePacking { .. }
        | Error::Verify(_) | Error::State { .. } | Error::Shape { .. } | Error::Refused { .. }
        | Error::PointTwice { .. } | Error::PointRange { .. } | Error::CancelledOnResume { .. }
        | Error::SuspendOnCancel { .. } | Error::ReturnOnCancel { .. } | Error::Spill { .. }
        | Error::NotCarried { .. } | Error::TooLarge | Error::PastRegion { .. }
        | Error::ValueAcrossSuspend { .. } | Error::RegionTag { .. } | Error::RegionAlign { .. }
        | Error::UnnamedAcrossSuspend { .. } | Error::SlotName { .. } | Error::NameOutside { .. }
        | Error::NamesOverlap { .. } | Error::Panics { .. } => {
            Broke::Harness(format!("the pass refused: {e}\n{}", print(view)))
        }
    }
}

fn case(t: &Tape, plant: Plant) -> Result<(), Broke> {
    let made = random_body(t).map_err(|e| Broke::Harness(format!("the generator: {e}")))?;
    let view = made.func.view();
    let upvars = [t.below(50, "an upvar"), t.below(50, "an upvar")];
    let split = split_planted(view, made.shape, plant, TestHeap)
        .map_err(|e| split_error(e, view))?;
    for field in split.layout().fields.iter() {
        if let Saved::Slot(slot) = field.what {
            if made.temps.contains(&slot) {
                return Err(Broke::Oracle(format!("the state keeps {slot}, dead at every suspend\n{}", print(view))));
            }
        }
    }
    agree(view, made.shape, &split, upvars)
}

/// The Reference, Await expressions: "suspending its state so that, when the surrounding
/// async context is re-polled, execution returns to step 3". Prints "test
/// coroutine_tests::a_split_body_runs_as_its_body_on_every_schedule ... ok".
#[test]
fn a_split_body_runs_as_its_body_on_every_schedule() {
    check(Config::cases(400), |t| case(t, Plant::None));
}

/// Control: a slot whose address a suspend may carry, left on the stack, is read in the
/// frame of a later poll, where nothing wrote it.
#[test]
fn control_a_live_slot_left_out_of_the_state() {
    control(Config::cases(400), Plant::None, Plant::SlotLeftOut, UNINIT, case);
}

/// Control: a value the cancel path uses, not loaded from the state there.
#[test]
fn control_a_kept_value_not_reloaded_on_the_cancel_path() {
    control(Config::cases(400), Plant::None, Plant::NoReloadOnCancel, UNDEF, case);
}

/// Control: a suspend that returns before its tag is stored starts again from the top.
#[test]
fn control_the_tag_stored_after_the_return() {
    control(Config::cases(400), Plant::None, Plant::TagAfterReturn, DIVERGED, case);
}

/// Control: the tag of point `k` resuming at point `k + 1`.
#[test]
fn control_resuming_at_the_next_point() {
    control(Config::cases(400), Plant::None, Plant::ResumeNext, DIVERGED, case);
}

/// A hand-written body: one slot written before the suspend and read after it, one value
/// used after it on both paths, a constant used after it, and a slot first addressed after
/// it. The state is the sixteen bytes of upvars, the slot at 16, the value at 24 and an `i8`
/// tag at 32, forty bytes aligned to eight; the constant is made again and the late slot
/// stays on the stack of each function.
#[test]
fn the_state_holds_what_crosses_a_suspend_and_nothing_else() {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    own_sig(&mut b);
    let observe_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[]);
    let observe = b.reference(RefKind::Func, 0);
    let [entry, resume, cancel, unresumed] = [(); 4].map(|_| b.create_block(BlockKind::Normal));
    let (kept, late) = (b.slot(8, 3, SlotKind::Named), b.slot(8, 3, SlotKind::Temp));
    b.begin(entry);
    let (state, cx) = (b.param(Ty::PTR), b.param(Ty::I64));
    let at = b.slot_addr(kept);
    let upvar = b.load(Ty::I64, Flags::NONE, state, 0, MemAttrs::default());
    b.store(Flags::NONE, upvar, at, 0, MemAttrs::default());
    let sum = b.binary(Op::Add, Flags::NONE, upvar, cx);
    let seven = b.iconst(Ty::I64, 7);
    let pending = b.iconst(Ty::I64, u128::from(PENDING));
    b.suspend(0, resume, cancel, &[pending, pending]);
    b.begin(resume);
    let back = b.load(Ty::I64, Flags::NONE, at, 0, MemAttrs::default());
    let more = b.binary(Op::Add, Flags::NONE, back, sum);
    let most = b.binary(Op::Add, Flags::NONE, more, seven);
    let late_at = b.slot_addr(late);
    b.store(Flags::NONE, most, late_at, 0, MemAttrs::default());
    let last = b.load(Ty::I64, Flags::NONE, late_at, 0, MemAttrs::default());
    let ready = b.iconst(Ty::I64, u128::from(READY));
    b.ret(&[ready, last]);
    b.begin(cancel);
    b.call(Flags::NONE, observe, observe_sig, &[sum]);
    b.cancelled();
    b.begin(unresumed);
    b.cancelled();
    let func = must_ok_msg(b.finish_checked(), "the body is LIR");
    let shape = Shape { state_param: STATE, prefix_size: PREFIX, prefix_align: 3, unresumed: Block(3) };
    let split = must_ok_msg(split(func.view(), shape, TestHeap), "the body splits");
    let layout = split.layout();
    assert_eq!((layout.size, layout.align, layout.tag_offset, layout.tag_ty, layout.points), (40, 3, 32, Ty::I8, 1));
    assert_eq!(
        layout.fields.as_slice(),
        &[
            StateField { what: Saved::Slot(kept), offset: 16, size: 8, align: 3, ty: Ty::NONE },
            StateField { what: Saved::Value(sum), offset: 24, size: 8, align: 3, ty: Ty::I64 },
        ]
    );
    assert_eq!((split.poll().slots.len(), split.drop_fn().slots.len()), (1, 1));
    // Upvar 5, contexts 1 and 2: Pending, then Ready(5 + (5 + 1) + 7); cancelled at the
    // suspend, the cancel path sees 5 + 1.
    let direct_full = must_ok_msg(direct(func.view(), shape, [5, 9], None), "the body runs");
    assert_eq!(direct_full, [Event::Out(vec![PENDING, PENDING]), Event::Out(vec![READY, 18])]);
    let cancelled = must_ok_msg(machine(&split, [5, 9], Some(1), 3), "the machine runs");
    assert_eq!(cancelled, [Event::Out(vec![PENDING, PENDING]), Event::Observe(6), Event::Cancelled]);
    if let Err(broke) = agree(func.view(), shape, &split, [5, 9]) {
        panic!("{broke}");
    }
}

/// A `suspend` is LIR's text like any operation, and its blocks take no parameters.
#[test]
fn a_suspend_reads_back_and_its_blocks_take_no_parameters() {
    let body = |resume_takes: bool| {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        own_sig(&mut b);
        let [entry, resume, cancel] = [(); 3].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let (_state, cx) = (b.param(Ty::PTR), b.param(Ty::I64));
        b.suspend(0, resume, cancel, &[cx, cx]);
        b.begin(resume);
        if resume_takes {
            b.param(Ty::I64);
        }
        b.ret(&[cx, cx]);
        b.begin(cancel);
        b.cancelled();
        b.finish_checked()
    };
    let func = must_ok_msg(body(false), "a suspend to plain blocks is LIR");
    let text = print(func.view());
    assert!(text.contains("suspend 0") && text.contains("cancelled"), "{text}");
    assert_eq!(must_ok_msg(parse_in(&text, TestHeap), "the text parses").view(), func.view());
    let invalid = body(true);
    let Err(BuildError::Verify(error)) = invalid else {
        panic!("{invalid:?}");
    };
    assert_eq!(error.rule, "a suspend whose resume or cancel block has parameters or is a landing block");
}

/// The design's D7: a cancel path may not return a value, and a resume path may not reach
/// `cancelled`; both are refused by name.
#[test]
fn paths_that_end_the_wrong_way_are_refused() {
    let body = |cancel_returns: bool| {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        own_sig(&mut b);
        let [entry, resume, cancel, unresumed] = [(); 4].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let (_state, cx) = (b.param(Ty::PTR), b.param(Ty::I64));
        b.suspend(0, resume, cancel, &[cx, cx]);
        b.begin(resume);
        if cancel_returns {
            b.ret(&[cx, cx]);
        } else {
            b.cancelled();
        }
        b.begin(cancel);
        if cancel_returns {
            b.ret(&[cx, cx]);
        } else {
            b.cancelled();
        }
        b.begin(unresumed);
        b.cancelled();
        must_ok_msg(b.finish_checked(), "the body is LIR")
    };
    let shape = Shape { state_param: STATE, prefix_size: PREFIX, prefix_align: 3, unresumed: Block(3) };
    assert_eq!(split(body(true).view(), shape, TestHeap).err(), Some(CoroutineError::ReturnOnCancel { block: 2 }));
    assert_eq!(split(body(false).view(), shape, TestHeap).err(), Some(CoroutineError::CancelledOnResume { block: 1 }));
}

/// Drives a split coroutine (`poll` + `drop`) end-to-end inside `crate::eval::run_calls_in` over
/// a stack-allocated state slot of exact `(layout.size, layout.align)`, polling once for each
/// `cx` in `contexts`, then calling `drop(state)`, and returning every poll's `(tag, val)` pair.
fn eval_split_polls(split: &Split<TestHeap>, upvars: [u64; 2], contexts: &[u64]) -> Vec<(u64, u64)> {
    use crate::eval::{Bodies, BodyId, Outcome, Val as EvalVal, run_calls_in};

    const DRIVER_ID: BodyId = BodyId([0xd1; 32]);
    const POLL_ID: BodyId = BodyId([0xd2; 32]);
    const DROP_ID: BodyId = BodyId([0xd3; 32]);

    struct SplitBodies<'a> {
        poll: View<'a>,
        drop: View<'a>,
    }

    impl Bodies for SplitBodies<'_> {
        fn callee(&self, from: BodyId, reference: RefId) -> Option<(BodyId, View<'_>)> {
            match (from, reference) {
                (DRIVER_ID, RefId(0)) => Some((POLL_ID, self.poll)),
                (DRIVER_ID, RefId(1)) => Some((DROP_ID, self.drop)),
                _ => None,
            }
        }
    }

    let layout = split.layout();
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let ret_params = vec![Param::of(Ty::I64); contexts.len() * 2];
    let driver_sig = b.sig(Conv::C, Variadic::No, &[], &ret_params);
    b.set_signature(driver_sig);
    let poll_sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::PTR), Param::of(Ty::I64)],
        &[Param::of(Ty::I64), Param::of(Ty::I64)],
    );
    let drop_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[]);
    let poll_ref = b.reference(RefKind::Func, 0);
    let drop_ref = b.reference(RefKind::Func, 1);
    let state_slot = b.slot(layout.size, layout.align, SlotKind::Temp);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let state = b.slot_addr(state_slot);
    let u0 = b.iconst(Ty::I64, u128::from(upvars[0]));
    let u1 = b.iconst(Ty::I64, u128::from(upvars[1]));
    b.store(Flags::NONE, u0, state, 0, MemAttrs::default());
    b.store(Flags::NONE, u1, state, 8, MemAttrs::default());
    let zero_tag = b.iconst(layout.tag_ty, 0);
    b.store(Flags::NONE, zero_tag, state, must_ok_msg(i32::try_from(layout.tag_offset), "tag offset"), MemAttrs::default());

    let mut outs = Vec::with_capacity(contexts.len() * 2);
    for &cx_val in contexts {
        let cx = b.iconst(Ty::I64, u128::from(cx_val));
        let res = b.call(Flags::NONE, poll_ref, poll_sig, &[state, cx]);
        outs.push(b.project(res, 0));
        outs.push(b.project(res, 1));
    }
    b.call(Flags::NONE, drop_ref, drop_sig, &[state]);
    b.ret(&outs);

    let driver = must_ok_msg(b.finish_checked(), "eval driver is valid LIR");
    let bodies = SplitBodies { poll: split.poll().view(), drop: split.drop_fn().view() };
    let outcome = must_ok_msg(run_calls_in(driver.view(), DRIVER_ID, &[], FUEL, &bodies, TestHeap), "blaze_lir::eval must run split poll/drop");
    let Outcome::Returned(vals) = outcome else {
        panic!("expected Outcome::Returned from split coroutine eval, got {outcome:?}");
    };
    assert_eq!(vals.len(), contexts.len() * 2);
    vals.chunks_exact(2)
        .map(|pair| {
            let values = (pair[0], pair[1]);
            let (EvalVal::Int(tag), EvalVal::Int(val)) = values else {
                panic!("expected (Int, Int) from poll, got {values:?}");
            };
            (must_ok_msg(u64::try_from(tag), "i64 tag"), must_ok_msg(u64::try_from(val), "i64 value"))
        })
        .collect()
}

/// Returns the `(offset, offset + size)` byte range of saved SSA value `value` in `split.layout()`.
fn value_range_of(split: &Split<TestHeap>, value: Value) -> (u32, u32) {
    let field = split
        .layout()
        .fields
        .iter()
        .find(|f| f.what == Saved::Value(value))
        .unwrap_or_else(|| panic!("{value} is not saved in StateLayout: {:?}", split.layout().fields));
    assert_eq!(
        field.offset % (1u32 << field.align),
        0,
        "{value} offset {} is misaligned for 2^{}",
        field.offset,
        field.align
    );
    (field.offset, field.offset + field.size)
}

/// Rule 23 causal test: a multi-suspend coroutine with 3 disjoint cross-suspend SSA values
/// (`v0` across suspend 0, `v1` across suspend 1, `v2` across suspend 2) overlaps all three
/// onto a single 8-byte state slot (`StateLayout.size == 32`), strictly smaller than naive
/// uncolored packing (`Plant::NoOverlap`, `size == 48`), and evaluates bit-identically across
/// every suspend/resume transition under `crate::eval`.
#[test]
fn disjoint_cross_suspend_values_share_frame_slot_and_eval_bit_exact() {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    own_sig(&mut b);
    let [entry, r0, c0, r1, c1, r2, c2, unresumed] = [(); 8].map(|_| b.create_block(BlockKind::Normal));
    b.begin(entry);
    let (state, cx) = (b.param(Ty::PTR), b.param(Ty::I64));
    let u0 = b.load(Ty::I64, Flags::NONE, state, 0, MemAttrs::default());
    let v0 = b.binary(Op::Add, Flags::NONE, u0, cx);
    let pending = b.iconst(Ty::I64, u128::from(PENDING));
    b.suspend(0, r0, c0, &[pending, v0]);

    b.begin(r0);
    let k10 = b.iconst(Ty::I64, 10);
    let t0 = b.binary(Op::Add, Flags::NONE, v0, k10);
    let v1 = b.binary(Op::Add, Flags::NONE, t0, cx);
    b.suspend(1, r1, c1, &[pending, v1]);

    b.begin(r1);
    let k100 = b.iconst(Ty::I64, 100);
    let t1 = b.binary(Op::Add, Flags::NONE, v1, k100);
    let v2 = b.binary(Op::Add, Flags::NONE, t1, cx);
    b.suspend(2, r2, c2, &[pending, v2]);

    b.begin(r2);
    let u1 = b.load(Ty::I64, Flags::NONE, state, 8, MemAttrs::default());
    let s0 = b.binary(Op::Add, Flags::NONE, v2, u1);
    let out = b.binary(Op::Add, Flags::NONE, s0, cx);
    let ready = b.iconst(Ty::I64, u128::from(READY));
    b.ret(&[ready, out]);

    b.begin(c0);
    b.cancelled();
    b.begin(c1);
    b.cancelled();
    b.begin(c2);
    b.cancelled();
    b.begin(unresumed);
    b.cancelled();

    let func = must_ok_msg(b.finish_checked(), "disjoint multi-suspend coroutine is valid LIR");
    let unresumed_blk = Block(must_ok_msg(u32::try_from(func.block_starts.len()), "LIR block count") - 1);
    let shape = Shape { state_param: STATE, prefix_size: PREFIX, prefix_align: 3, unresumed: unresumed_blk };

    let colored = must_ok_msg(split(func.view(), shape, TestHeap), "colored split succeeds");
    let naive = must_ok_msg(split_planted(func.view(), shape, Plant::NoOverlap, TestHeap), "naive split succeeds");

    // Causal assertion: graph coloring packs all 3 disjoint `i64` values into offset 16
    // (16 prefix + 8 shared + 1 tag -> 32 bytes), strictly smaller than naive (16 + 24 + 1 -> 48).
    assert_eq!(colored.layout().size, 32, "colored layout must pack 3 disjoint i64s into 32 bytes");
    assert_eq!(naive.layout().size, 48, "naive uncolored layout must take 48 bytes");
    assert!(
        colored.layout().size < naive.layout().size,
        "colored StateLayout.size ({}) must be strictly smaller than naive ({})",
        colored.layout().size,
        naive.layout().size
    );
    assert_eq!(value_range_of(&colored, v0), (16, 24));
    assert_eq!(value_range_of(&colored, v1), (16, 24));
    assert_eq!(value_range_of(&colored, v2), (16, 24));
    assert_eq!((colored.layout().align, colored.layout().tag_offset, colored.layout().tag_ty), (3, 24, Ty::I8));

    // End-to-end execution under `blaze_lir::eval` across all suspend/resume transitions + drop:
    //   upvars = [5, 7], contexts = [1, 2, 3, 4]
    //   poll 1: v0 = 5 + 1 = 6             -> (PENDING, 6)
    //   poll 2: v1 = (6 + 10) + 2 = 18     -> (PENDING, 18)
    //   poll 3: v2 = (18 + 100) + 3 = 121  -> (PENDING, 121)
    //   poll 4: out = (121 + 7) + 4 = 132  -> (READY, 132)
    let expected = vec![(PENDING, 6), (PENDING, 18), (PENDING, 121), (READY, 132)];
    let got_colored = eval_split_polls(&colored, [5, 7], &[1, 2, 3, 4]);
    let got_naive = eval_split_polls(&naive, [5, 7], &[1, 2, 3, 4]);
    assert_eq!(got_colored, expected, "colored split must evaluate bit-identically across all polls");
    assert_eq!(got_colored, got_naive, "colored and naive splits must agree under blaze_lir::eval");

    if let Err(broke) = agree(func.view(), shape, &colored, [5, 7]) {
        panic!("{broke}");
    }
}

/// Interfering cross-suspend SSA values simultaneously live across the same suspend point
/// NEVER alias the same byte range, while a non-interfering value in a later phase still reuses
/// the dead value's offset cleanly.
#[test]
fn interfering_cross_suspend_values_never_alias_same_offset() {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    own_sig(&mut b);
    let [entry, r0, c0, r1, c1, unresumed] = [(); 6].map(|_| b.create_block(BlockKind::Normal));
    b.begin(entry);
    let (state, cx) = (b.param(Ty::PTR), b.param(Ty::I64));
    let u0 = b.load(Ty::I64, Flags::NONE, state, 0, MemAttrs::default());
    let u1 = b.load(Ty::I64, Flags::NONE, state, 8, MemAttrs::default());
    let v0 = b.binary(Op::Add, Flags::NONE, u0, cx);
    let v1 = b.binary(Op::Add, Flags::NONE, u1, cx);
    let pending = b.iconst(Ty::I64, u128::from(PENDING));
    // Both `v0` and `v1` are live across suspend 0.
    b.suspend(0, r0, c0, &[pending, v0]);

    b.begin(r0);
    // `v1`'s last use is here; `v0` stays live across suspend 1 alongside `v2`.
    let sum01 = b.binary(Op::Add, Flags::NONE, v0, v1);
    let v2 = b.binary(Op::Add, Flags::NONE, sum01, cx);
    b.suspend(1, r1, c1, &[pending, v2]);

    b.begin(r1);
    let sum02 = b.binary(Op::Add, Flags::NONE, v0, v2);
    let out = b.binary(Op::Add, Flags::NONE, sum02, cx);
    let ready = b.iconst(Ty::I64, u128::from(READY));
    b.ret(&[ready, out]);

    b.begin(c0);
    b.cancelled();
    b.begin(c1);
    b.cancelled();
    b.begin(unresumed);
    b.cancelled();

    let func = must_ok_msg(b.finish_checked(), "interfering coroutine is valid LIR");
    let unresumed_blk = Block(must_ok_msg(u32::try_from(func.block_starts.len()), "LIR block count") - 1);
    let shape = Shape { state_param: STATE, prefix_size: PREFIX, prefix_align: 3, unresumed: unresumed_blk };

    let colored = must_ok_msg(split(func.view(), shape, TestHeap), "colored split succeeds");
    let naive = must_ok_msg(split_planted(func.view(), shape, Plant::NoOverlap, TestHeap), "naive split succeeds");

    let r_v0 = value_range_of(&colored, v0);
    let r_v1 = value_range_of(&colored, v1);
    let r_v2 = value_range_of(&colored, v2);
    assert!(
        r_v0.1 <= r_v1.0 || r_v1.1 <= r_v0.0,
        "simultaneously live v0 {r_v0:?} and v1 {r_v1:?} across suspend 0 must not overlap"
    );
    assert!(
        r_v0.1 <= r_v2.0 || r_v2.1 <= r_v0.0,
        "simultaneously live v0 {r_v0:?} and v2 {r_v2:?} across suspend 1 must not overlap"
    );
    assert_eq!(r_v1, r_v2, "disjoint v1 and v2 should share a slot while avoiding live v0");
    assert_eq!(colored.layout().size, 40, "16 prefix + 8 (v0) + 8 (v1/v2) + tag -> 40 bytes");
    assert_eq!(naive.layout().size, 48, "naive uncolored layout takes 48 bytes");
    assert!(colored.layout().size < naive.layout().size);

    // upvars = [10, 20], contexts = [1, 2, 3]:
    //   poll 1: v0 = 11, v1 = 21             -> (PENDING, 11)
    //   poll 2: v2 = (11 + 21) + 2 = 34      -> (PENDING, 34)
    //   poll 3: out = (11 + 34) + 3 = 48     -> (READY, 48)
    let expected = vec![(PENDING, 11), (PENDING, 34), (READY, 48)];
    let got_colored = eval_split_polls(&colored, [10, 20], &[1, 2, 3]);
    let got_naive = eval_split_polls(&naive, [10, 20], &[1, 2, 3]);
    assert_eq!(got_colored, expected);
    assert_eq!(got_colored, got_naive);

    if let Err(broke) = agree(func.view(), shape, &colored, [10, 20]) {
        panic!("{broke}");
    }
}

/// Edge-case soundness test for spill-at-def / reload-at-first-use interference:
/// 1. Two values both spilled in `entry` before branching to disjoint suspend arms never alias.
/// 2. A value `v1` defined in a resume block BEFORE `v0`'s first reload in that block never
///    aliases `v0`, even though `v0` and `v1` are never live across the same suspend point.
#[test]
fn same_block_and_def_before_use_values_never_clobber_each_other() {
    // Part 1: branch split from entry.
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    own_sig(&mut b);
    let [entry, left, r_left, c_left, right, r_right, c_right, unresumed] =
        [(); 8].map(|_| b.create_block(BlockKind::Normal));
    b.begin(entry);
    let (state, cx) = (b.param(Ty::PTR), b.param(Ty::I64));
    let u0 = b.load(Ty::I64, Flags::NONE, state, 0, MemAttrs::default());
    let u1 = b.load(Ty::I64, Flags::NONE, state, 8, MemAttrs::default());
    let k100 = b.iconst(Ty::I64, 100);
    let v0 = b.binary(Op::Add, Flags::NONE, u1, cx);
    let v1 = b.binary(Op::Add, Flags::NONE, u1, k100);
    let zero = b.iconst(Ty::I64, 0);
    let pending = b.iconst(Ty::I64, u128::from(PENDING));
    let is_zero = b.icmp(IntCond::Eq, u0, zero);
    b.br(Flags::NONE, is_zero, (left, &[]), (right, &[]));

    b.begin(left);
    b.suspend(0, r_left, c_left, &[pending, v0]);
    b.begin(r_left);
    let out_l = b.binary(Op::Add, Flags::NONE, v0, cx);
    let ready_l = b.iconst(Ty::I64, u128::from(READY));
    b.ret(&[ready_l, out_l]);
    b.begin(c_left);
    b.cancelled();

    b.begin(right);
    b.suspend(1, r_right, c_right, &[pending, v1]);
    b.begin(r_right);
    let out_r = b.binary(Op::Add, Flags::NONE, v1, cx);
    let ready_r = b.iconst(Ty::I64, u128::from(READY));
    b.ret(&[ready_r, out_r]);
    b.begin(c_right);
    b.cancelled();

    b.begin(unresumed);
    b.cancelled();

    let func = must_ok_msg(b.finish_checked(), "branch-split coroutine is valid LIR");
    let shape = Shape {
        state_param: STATE,
        prefix_size: PREFIX,
        prefix_align: 3,
        unresumed: Block(must_ok_msg(u32::try_from(func.block_starts.len()), "LIR block count") - 1),
    };
    let split_branch = must_ok_msg(split(func.view(), shape, TestHeap), "branch-split splits");
    let r_v0 = value_range_of(&split_branch, v0);
    let r_v1 = value_range_of(&split_branch, v1);
    assert!(
        r_v0.1 <= r_v1.0 || r_v1.1 <= r_v0.0,
        "entry-spilled v0 {r_v0:?} and v1 {r_v1:?} must not alias across branch arms"
    );
    assert_eq!(eval_split_polls(&split_branch, [0, 7], &[10, 20]), vec![(PENDING, 17), (READY, 37)]);
    assert_eq!(eval_split_polls(&split_branch, [1, 7], &[10, 20]), vec![(PENDING, 107), (READY, 127)]);
    if let Err(broke) = agree(func.view(), shape, &split_branch, [0, 7]) {
        panic!("{broke}");
    }
    if let Err(broke) = agree(func.view(), shape, &split_branch, [1, 7]) {
        panic!("{broke}");
    }

    // Part 2: `v1` defined in `r0` before `v0`'s first reload in `r0`.
    let mut b2 = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    own_sig(&mut b2);
    let [e2, r0, c0, r1, c1, un2] = [(); 6].map(|_| b2.create_block(BlockKind::Normal));
    b2.begin(e2);
    let (s2, cx2) = (b2.param(Ty::PTR), b2.param(Ty::I64));
    let u0_2 = b2.load(Ty::I64, Flags::NONE, s2, 0, MemAttrs::default());
    let w0 = b2.binary(Op::Add, Flags::NONE, u0_2, cx2);
    let p2 = b2.iconst(Ty::I64, u128::from(PENDING));
    b2.suspend(0, r0, c0, &[p2, w0]);

    b2.begin(r0);
    let k100_2 = b2.iconst(Ty::I64, 100);
    let w1 = b2.binary(Op::Add, Flags::NONE, cx2, k100_2);
    let sum = b2.binary(Op::Add, Flags::NONE, w0, w1);
    b2.suspend(1, r1, c1, &[p2, sum]);

    b2.begin(r1);
    let out2 = b2.binary(Op::Add, Flags::NONE, w1, cx2);
    let rdy2 = b2.iconst(Ty::I64, u128::from(READY));
    b2.ret(&[rdy2, out2]);

    b2.begin(c0);
    b2.cancelled();
    b2.begin(c1);
    b2.cancelled();
    b2.begin(un2);
    b2.cancelled();

    let func2 = must_ok_msg(b2.finish_checked(), "def-before-use coroutine is valid LIR");
    let shape2 = Shape {
        state_param: STATE,
        prefix_size: PREFIX,
        prefix_align: 3,
        unresumed: Block(must_ok_msg(u32::try_from(func2.block_starts.len()), "LIR block count") - 1),
    };
    let split2 = must_ok_msg(split(func2.view(), shape2, TestHeap), "def-before-use splits");
    let r_w0 = value_range_of(&split2, w0);
    let r_w1 = value_range_of(&split2, w1);
    assert!(
        r_w0.1 <= r_w1.0 || r_w1.1 <= r_w0.0,
        "w1 {r_w1:?} spilled before w0 {r_w0:?} is first reloaded in r0 must not alias w0"
    );
    // upvars = [5, 0], contexts = [1, 2, 3]:
    //   poll 1: w0 = 5 + 1 = 6             -> (PENDING, 6)
    //   poll 2: w1 = 2 + 100 = 102, sum = 6 + 102 = 108 -> (PENDING, 108)
    //   poll 3: out = 102 + 3 = 105        -> (READY, 105)
    assert_eq!(
        eval_split_polls(&split2, [5, 0], &[1, 2, 3]),
        vec![(PENDING, 6), (PENDING, 108), (READY, 105)]
    );
    if let Err(broke) = agree(func2.view(), shape2, &split2, [5, 0]) {
        panic!("{broke}");
    }
}

/// Mixed-type disjoint cross-suspend values (`i64`, then `i32` + `i1`, then `i64`) reuse the same
/// aligned 8-byte window, preserve alignment and type safety, shrink `StateLayout.size` strictly
/// below naive uncolored packing, and evaluate bit-identically under `crate::eval`.
#[test]
fn mixed_type_disjoint_values_preserve_alignment_and_eval_bit_exact() {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    own_sig(&mut b);
    let [entry, r0, c0, r1, c1, r2, c2, unresumed] = [(); 8].map(|_| b.create_block(BlockKind::Normal));
    b.begin(entry);
    let (state, cx) = (b.param(Ty::PTR), b.param(Ty::I64));
    let u0 = b.load(Ty::I64, Flags::NONE, state, 0, MemAttrs::default());
    let v_i64 = b.binary(Op::Add, Flags::NONE, u0, cx);
    let pending = b.iconst(Ty::I64, u128::from(PENDING));
    b.suspend(0, r0, c0, &[pending, v_i64]);

    b.begin(r0);
    let v_i32 = b.convert(Op::Trunc, Flags::NONE, Ty::I32, v_i64);
    let k2 = b.iconst(Ty::I64, 2);
    let v_i1 = b.icmp(IntCond::Eq, cx, k2);
    let shown = b.convert(Op::Zext, Flags::NONE, Ty::I64, v_i32);
    b.suspend(1, r1, c1, &[pending, shown]);

    b.begin(r1);
    let ext32 = b.convert(Op::Zext, Flags::NONE, Ty::I64, v_i32);
    let ext1 = b.convert(Op::Zext, Flags::NONE, Ty::I64, v_i1);
    let sum = b.binary(Op::Add, Flags::NONE, ext32, ext1);
    let v_i64_b = b.binary(Op::Add, Flags::NONE, sum, cx);
    b.suspend(2, r2, c2, &[pending, v_i64_b]);

    b.begin(r2);
    let out = b.binary(Op::Add, Flags::NONE, v_i64_b, cx);
    let ready = b.iconst(Ty::I64, u128::from(READY));
    b.ret(&[ready, out]);

    b.begin(c0);
    b.cancelled();
    b.begin(c1);
    b.cancelled();
    b.begin(c2);
    b.cancelled();
    b.begin(unresumed);
    b.cancelled();

    let func = must_ok_msg(b.finish_checked(), "mixed-type coroutine is valid LIR");
    let shape = Shape {
        state_param: STATE,
        prefix_size: PREFIX,
        prefix_align: 3,
        unresumed: Block(must_ok_msg(u32::try_from(func.block_starts.len()), "LIR block count") - 1),
    };
    let colored = must_ok_msg(split(func.view(), shape, TestHeap), "mixed-type colored split succeeds");
    let naive = must_ok_msg(split_planted(func.view(), shape, Plant::NoOverlap, TestHeap), "mixed-type naive split succeeds");

    let r_a = value_range_of(&colored, v_i64);
    let r_32 = value_range_of(&colored, v_i32);
    let r_1 = value_range_of(&colored, v_i1);
    let r_b = value_range_of(&colored, v_i64_b);
    assert_eq!(r_a, (16, 24));
    assert_eq!(r_b, (16, 24));
    assert_eq!(r_32, (16, 20));
    assert_eq!(r_1, (20, 21));
    assert_eq!(colored.layout().size, 32);
    assert_eq!(naive.layout().size, 40);
    assert!(colored.layout().size < naive.layout().size);

    // upvars = [100, 0], contexts = [1, 2, 3, 4]:
    //   poll 1: v_i64 = 101                           -> (PENDING, 101)
    //   poll 2: v_i32 = 101, v_i1 = (2 == 2) = 1      -> (PENDING, 101)
    //   poll 3: v_i64_b = (101 + 1) + 3 = 105         -> (PENDING, 105)
    //   poll 4: out = 105 + 4 = 109                   -> (READY, 109)
    let expected = vec![(PENDING, 101), (PENDING, 101), (PENDING, 105), (READY, 109)];
    let got_colored = eval_split_polls(&colored, [100, 0], &[1, 2, 3, 4]);
    let got_naive = eval_split_polls(&naive, [100, 0], &[1, 2, 3, 4]);
    assert_eq!(got_colored, expected);
    assert_eq!(got_colored, got_naive);
    if let Err(broke) = agree(func.view(), shape, &colored, [100, 0]) {
        panic!("{broke}");
    }
}

/// A panic inside a poll (ASYNC.md D-A5), on this file's interpreter.
#[path = "coroutine_unwind_tests.rs"]
mod unwind;

/// Overlap of kept slots (ASYNC.md D-A6), on this file's interpreter.
#[path = "coroutine_overlap_tests.rs"]
mod overlap;

/// A split into a state laid out before the LIR, its slots named by the builder
/// (coroutine_region.rs; ASYNC.md P8, async-P8-4).
#[path = "coroutine_region_tests.rs"]
mod region;
