//! `Kv` against a model map, through crashes: after any sequence of puts, deletes and crashes
//! (with completions that come late), a get gives exactly what the model holds and a list
//! exactly its keys. A `put_synced` or a `delete_synced` that returned is kept by a crash,
//! whole: never a part of a value, never an older one. (What an unsynced put may lose is the
//! `durable` test's.)
//!
//! Plant: [`Plant::KvPutUnsynced`], a `put_synced` that publishes its value unsynced, which
//! a crash loses or tears.

use std::{collections::BTreeMap, time::Duration};

use blaze_core::sim::Faults;
use blaze_sim::{Config, Tape};

use super::{Plant, check, control, path, root};
use crate::{Key, Kv};
use blaze_runtime::{
    Cx,
    fs::ReadWrite,
    io::{Io, Limits, SimWorld},
};

const KEYS: [&str; 4] = ["alpha", "beta", "gamma.v2", "never"];

#[derive(Clone, Copy, Debug)]
enum Act {
    Put(usize, usize),
    Delete(usize),
    Get(usize),
    List,
    Crash,
}

#[derive(Debug)]
struct Plan {
    seed: u64,
    latency_us: u64,
    acts: Vec<Act>,
}

fn plan(tape: &Tape) -> Plan {
    let seed = tape.next_u64("sim seed");
    let latency_us = *tape.one_of(&[0, 50, 2_000], "latency us");
    let acts = (0..tape.int_in(1..=32u64, "acts"))
        .map(|_| match tape.int_in(0..=9u64, "act") {
            // "never" is never put: a key the store has not.
            0..=3 => Act::Put(tape.int_in(0..=2usize, "key"), tape.int_in(1..=64usize, "len")),
            4 => Act::Delete(tape.int_in(0..=3usize, "key")),
            5 | 6 => Act::Get(tape.int_in(0..=3usize, "key")),
            7 => Act::List,
            _ => Act::Crash,
        })
        .collect();
    Plan { seed, latency_us, acts }
}

fn key(at: usize) -> Key {
    Key::new(KEYS[at]).expect("a test's key")
}

/// That the store holds exactly what `model` does, by gets and by a list.
fn agrees(cx: &Cx, kv: &Kv<ReadWrite>, model: &BTreeMap<usize, Vec<u8>>, at: usize, when: &str) -> Result<(), String> {
    for (index, name) in KEYS.iter().enumerate() {
        let mut into = cx.bytes();
        let got = kv.get(cx, &key(index), &mut into).map_err(|e| format!("harness: act {at}: {e}"))?;
        let held = got.map(|read| &into.as_slice()[into.len() - read..]);
        if held != model.get(&index).map(Vec::as_slice) {
            return Err(format!(
                "act {at} ({when}): key {name} holds {:?}, and the model {:?}",
                held.map(<[u8]>::len),
                model.get(&index).map(Vec::len)
            ));
        }
        let has = kv.has(cx, &key(index)).map_err(|e| format!("harness: act {at}: {e}"))?;
        if has != model.contains_key(&index) {
            return Err(format!("act {at} ({when}): has({name}) is {has}, against the model"));
        }
    }
    let listed = kv.list(cx, cx.frame()).map_err(|e| format!("harness: act {at}: {e}"))?;
    let listed: Vec<&str> = listed.iter().map(Key::as_str).collect();
    let mut wanted: Vec<&str> = model.keys().map(|index| KEYS[*index]).collect();
    wanted.sort_unstable();
    if listed != wanted {
        return Err(format!("act {at} ({when}): the store lists {listed:?}, and the model {wanted:?}"));
    }
    Ok(())
}

fn run(plan: &Plan, plant: Plant) -> Result<(), String> {
    let mut world = SimWorld::new(plan.seed, Limits::USUAL);
    world.faults = Faults { max_latency: Duration::from_micros(plan.latency_us), ..Faults::default() };
    let io = Io::simulated(world);
    let cx = root(&io);
    let fs = io.need_fs().map_err(|e| format!("harness: {e}"))?;
    let dir = fs.open_dir(&cx, &path("store")).map_err(|e| format!("harness: {e}"))?;
    let mut kv = Kv::beneath(&dir);
    kv.unsynced = plant == Plant::KvPutUnsynced;
    let mut model: BTreeMap<usize, Vec<u8>> = BTreeMap::new();
    let mut written: u8 = 0;
    for (at, &act) in plan.acts.iter().enumerate() {
        match act {
            Act::Put(index, len) => {
                let value: Vec<u8> = (0..len)
                    .map(|_| {
                        written = written.wrapping_add(1);
                        written
                    })
                    .collect();
                kv.put_synced(&cx, &key(index), &value).map_err(|e| format!("harness: act {at}: {e}"))?;
                model.insert(index, value);
            }
            Act::Delete(index) => {
                kv.delete_synced(&cx, &key(index)).map_err(|e| format!("harness: act {at}: {e}"))?;
                model.remove(&index);
            }
            Act::Get(_) | Act::List => agrees(&cx, &kv, &model, at, "read")?,
            Act::Crash => {
                if !io.crash() {
                    return Err("harness: the world is not simulated".to_owned());
                }
                agrees(&cx, &kv, &model, at, "after a crash")?;
            }
        }
    }
    agrees(&cx, &kv, &model, plan.acts.len(), "at the end")?;
    // A read-only store reads the same, and its type has no put.
    let reader = kv.read_only();
    let mut into = cx.bytes();
    for (index, name) in KEYS.iter().enumerate() {
        let got = reader.get(&cx, &key(index), &mut into).map_err(|e| format!("harness: {e}"))?;
        if got.is_some() != model.contains_key(&index) {
            return Err(format!("the read-only store disagrees on key {name}"));
        }
    }
    Ok(())
}

/// The invariant: `Kv` agrees with a model map through crashes. A get gives exactly what the
/// model holds and a list exactly its keys; a `put_synced` or a `delete_synced` that returned
/// is kept by a crash, whole: never a part of a value, never an older one.
#[test]
fn kv_agrees_with_a_model_through_crashes() {
    blaze_sim::check(Config::cases(150), |tape| check(plan(tape), run));
}

#[test]
fn the_oracle_catches_a_put_without_a_sync() {
    control(Plant::KvPutUnsynced, plan, run);
}
