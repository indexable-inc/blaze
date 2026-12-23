//! A local pair delivers bytes in order, exactly once: whatever the writes and reads from
//! either end, with pipes that fill and reads that find nothing, each read gives the next
//! bytes written and not yet read, a write that stops half way says how many bytes it wrote,
//! and once an end is finished its peer reads what was left, then 0.
//!
//! A write to a full pipe and a read of an empty one wait for the other end, which in S1's
//! `Inline` layout never runs meanwhile: each such wait ends at its deadline, and the model
//! says which do.
//!
//! Plant: `drops_chunk`, a write behind unread bytes that says it wrote its chunk
//! and drops it.

use std::{collections::VecDeque, num::NonZero, time::Duration};

use blaze_sim::{Config, Tape};

use super::{CONTROL_SEEDS, root};
use crate::{
    Cx, Stopped,
    io::Io,
    net::local::{End, LocalKind, Pair, pair},
};

#[derive(Clone, Copy, Debug)]
enum Act {
    /// The first end (or the second) writes this many bytes.
    Write { by_first: bool, len: usize },
    /// The first end (or the second) reads at most this many.
    Read { by_first: bool, most: usize },
}

#[derive(Debug)]
struct Plan {
    seed: u64,
    capacity: NonZero<usize>,
    acts: Vec<Act>,
}

fn plan(tape: &Tape) -> Plan {
    let seed = tape.next_u64("sim seed");
    let capacity = NonZero::new(*tape.one_of(&[1usize, 4, 16, 64], "capacity")).expect("a test's capacity is not zero");
    let acts = (0..tape.int_in(1..=40u64, "acts"))
        .map(|_| match tape.coin("write") {
            true => Act::Write { by_first: tape.coin("by first"), len: tape.int_in(0..=24usize, "len") },
            false => Act::Read { by_first: tape.coin("by first"), most: tape.int_in(0..=24usize, "most") },
        })
        .collect();
    Plan { seed, capacity, acts }
}

/// A context for one call: it ends a millisecond from now, so a call that must wait for the
/// other end stops then.
fn brief(io: &Io, cx: &Cx) -> Result<Cx, String> {
    let clock = io.need_clock().map_err(|e| format!("harness: {e}"))?;
    Ok(cx.until(clock.after(Duration::from_millis(1))))
}

/// The plan's acts on the pair, each checked against the model: what each direction holds,
/// from the first end to the second and back.
fn acts(
    plan: &Plan,
    io: &Io,
    cx: &Cx,
    first: &End,
    second: &End,
    forth: &mut VecDeque<u8>,
    back: &mut VecDeque<u8>,
) -> Result<(), String> {
    let mut written: u8 = 0;
    for (at, &act) in plan.acts.iter().enumerate() {
        let short = brief(io, cx)?;
        match act {
            Act::Write { by_first, len } => {
                let (end, pipe) = if by_first { (first, &mut *forth) } else { (second, &mut *back) };
                let bytes: Vec<u8> = (0..len)
                    .map(|_| {
                        written = written.wrapping_add(1);
                        written
                    })
                    .collect();
                let room = plan.capacity.get() - pipe.len();
                let fits = len.min(room);
                match end.write_all(&short, &bytes) {
                    Ok(()) if fits == len => {}
                    Ok(()) => return Err(format!("act {at}: a write of {len} into room for {room} said it wrote them all")),
                    Err(error) if fits < len && error.moved == fits && matches!(error.kind, LocalKind::Stopped(Stopped::Deadline { .. })) => {}
                    Err(error) => return Err(format!("act {at}: a write of {len} into room for {room}: {error}")),
                }
                pipe.extend(&bytes[..fits]);
            }
            Act::Read { by_first, most } => {
                let (end, pipe) = if by_first { (first, &mut *back) } else { (second, &mut *forth) };
                let wanted = most.min(pipe.len());
                let mut into = short.bytes();
                match end.read(&short, most, &mut into) {
                    Ok(read) if read == wanted && (wanted > 0 || most == 0) => {
                        let model: Vec<u8> = pipe.drain(..read).collect();
                        if into.as_slice() != &model[..] {
                            return Err(format!(
                                "act {at}: a read gave {:?}, and the bytes written next were {model:?}",
                                into.as_slice()
                            ));
                        }
                    }
                    Err(error) if wanted == 0 && most > 0 && matches!(error.kind, LocalKind::Stopped(Stopped::Deadline { .. })) => {}
                    Ok(read) => return Err(format!("act {at}: a read of at most {most} gave {read} bytes with {} unread", pipe.len())),
                    Err(error) => return Err(format!("act {at}: a read of at most {most} with {} unread: {error}", pipe.len())),
                }
            }
        }
    }
    Ok(())
}

/// Everything left in `pipe`, read from `end` whose peer was finished: those bytes, then 0.
fn drained(cx: &Cx, end: &End, pipe: &VecDeque<u8>) -> Result<(), String> {
    let mut into = cx.bytes();
    // One read past the last byte: the 0 that says the peer finished. Bounded by the bytes.
    for _ in 0..=pipe.len() {
        match end.read(cx, 64, &mut into) {
            Ok(0) => break,
            Ok(_) => {}
            Err(error) => return Err(format!("a read after the peer finished: {error}")),
        }
    }
    let model: Vec<u8> = pipe.iter().copied().collect();
    if into.as_slice() != &model[..] {
        return Err(format!(
            "after its peer finished an end read {:?}, and the bytes left were {model:?}",
            into.as_slice()
        ));
    }
    match end.read(cx, 64, &mut into) {
        Ok(0) => Ok(()),
        Ok(read) => Err(format!("a read past the end of a finished peer's bytes gave {read} more")),
        Err(error) => Err(format!("a read past the end of a finished peer's bytes: {error}")),
    }
}

fn run(plan: &Plan, drops_chunk: bool) -> Result<(), String> {
    let io = crate::Io::sim(plan.seed);
    let cx = root(&io);
    let (mut forth, mut back) = (VecDeque::new(), VecDeque::new());
    // The ends are linear: the acts borrow them, then each is finished whatever they found.
    let Pair { mut first, mut second } = pair("test", plan.capacity);
    first.drops = drops_chunk;
    second.drops = first.drops;
    let acted = acts(plan, &io, &cx, &first, &second, &mut forth, &mut back);
    first.finish(&cx);
    let left = match acted {
        Ok(()) => drained(&cx, &second, &forth),
        Err(why) => Err(why),
    };
    // A write to an end that was finished is refused, not lost.
    let refused = match second.write_all(&cx, b"late") {
        Err(error) if error.kind == LocalKind::Closed && error.moved == 0 => Ok(()),
        Err(error) => Err(format!("a write to a finished end: {error}")),
        Ok(()) => Err("a write to a finished end said it wrote".to_owned()),
    };
    second.finish(&cx);
    left.and(refused)
}

/// The invariant: a local pair delivers bytes in order, exactly once. Each read gives the next
/// bytes written and not yet read, a write that stops half way says how many bytes it wrote,
/// and once an end is finished its peer reads what was left, then 0.
#[test]
fn a_local_pair_delivers_in_order_exactly_once() {
    blaze_sim::check(Config::cases(200), |tape| {
        let plan = plan(tape);
        if let Err(why) = run(&plan, false) {
            panic!("{why}\nreplay: plan {plan:?}");
        }
    });
}

#[test]
fn the_oracle_catches_a_dropped_chunk() {
    blaze_sim::control(Config::cases(CONTROL_SEEDS), false, true, "", |tape, drops_chunk| {
        let plan = plan(tape);
        run(&plan, drops_chunk).map_err(|why| blaze_sim::Broke::Oracle(format!("{why}\nplan {plan:?}")))
    });
}

#[test]
fn a_local_pair_has_the_capacity_it_was_given_and_write_all_says_how_far_it_got() {
    let io = Io::sim(15);
    let cx = root(&io);
    let clock = io.need_clock().expect("a clock");
    let Pair { first, second } = pair("explicit", NonZero::new(4).expect("a capacity"));
    let short = cx.until(clock.after(Duration::from_millis(1)));
    let stopped = first.write_all(&short, b"0123456").expect_err("seven bytes do not fit four");
    assert_eq!(stopped.moved, 4);
    let mut into = cx.bytes();
    assert_eq!(second.read(&cx, 16, &mut into).expect("a read"), 4);
    assert_eq!(into.as_slice(), b"0123");
    first.finish(&cx);
    second.finish(&cx);
}
