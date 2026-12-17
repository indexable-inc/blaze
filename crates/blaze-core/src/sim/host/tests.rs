//! Deterministic simulation tests of the host's effects: each runs a client on many seeds with
//! faults on, an oracle stating what the effect promises checked at every completion, and a
//! control per oracle that plants a bug in the simulation ([`Plant`]) and asserts some seed
//! catches it. A failing seed replays exactly: run its scenario with that seed.

use std::{
    collections::{BTreeMap, BTreeSet},
    net::SocketAddr,
    time::Duration,
};

use super::{Datagrams, Plant};
use crate::{
    Completion, DATAGRAM_MOST, Dgram, Done, Driver, Effect, FileName, RANDOM_MOST, Stream, Tag,
    dgram::{Batch, Ecn, Options, Slots},
    run_until_idle,
    sim::{Faults, Rng, Sim},
    wait::Deadline,
};

/// Seeds each scenario runs on.
const SEEDS: u64 = 200;

fn name(it: &str) -> FileName {
    crate::some(FileName::new(it))
}

/// `effects` and what each completion asks for next, run to the end with the simulation at
/// hand: at most this many polls, each waiting at most ten virtual seconds.
fn drive(
    sim: &mut Sim,
    effects: &mut Vec<Effect>,
    mut on: impl FnMut(&mut Sim, Completion, &mut Vec<Effect>),
) {
    let mut done = Vec::new();
    for _ in 0..100_000 {
        sim.submit(effects);
        if sim.in_flight() == 0 {
            return;
        }
        let until = Deadline::after(sim.now(), Duration::from_secs(10));
        sim.poll(&mut done, until);
        for completion in done.drain(..) {
            on(sim, completion, effects);
        }
    }
    panic!("the run did not end in 100000 polls");
}

/// What the runs of [`datagrams`] saw happen, so the test knows its faults were exercised.
#[derive(Default)]
struct Saw {
    reordered: bool,
    doubled: bool,
    lost: bool,
}

const SENT: u64 = 24;
const RECV: Tag = Tag(3);
const AFTER: Tag = Tag(4);
const FIRST_SEND: u64 = 100;

/// Two sockets on loopback; the first sends [`SENT`] datagrams, each its number, to the
/// second, which keeps a receive in flight; once every send is done and the network's delay
/// has passed, both are unbound. The oracle: each datagram received was sent, from the
/// sender's address, and arrives at most as often as the network copies one (twice).
fn datagrams(seed: u64, plant: Option<Plant>, saw: &mut Saw) -> Result<(), String> {
    let mut sim = Sim::new(seed, Faults { fail_one_in: 0, ..Faults::default() });
    sim.datagrams(Datagrams {
        lose_one_in: 5,
        duplicate_one_in: 4,
        max_delay: Duration::from_millis(1),
    });
    if let Some(plant) = plant {
        sim.plant(plant);
    }
    let loopback: SocketAddr = crate::ok("127.0.0.1:0".parse());
    let options = Options::default();
    let mut effects = vec![
        Effect::Bind { at: loopback, options, tag: Tag(1) },
        Effect::Bind { at: loopback, options, tag: Tag(2) },
    ];
    let mut bound: [Option<(Dgram, SocketAddr)>; 2] = [None, None];
    let mut sends_done = 0;
    let mut unbound = false;
    let mut copies = BTreeMap::<u64, u32>::new();
    let mut highest = None;
    let mut broke = None;
    drive(&mut sim, &mut effects, |_, Completion { tag, done }, effects| {
        let mut fail = |why: String| _ = broke.get_or_insert(format!("seed {seed}: {why}"));
        match (tag, done) {
            (Tag(n @ (1 | 2)), Done::Bound { sock, local, .. }) => {
                bound[usize::from(n == 2)] = Some((sock, local));
                if let [Some(_), Some((to, at))] = bound {
                    let (from, _) = crate::some(bound[0]);
                    let slots = Slots { most: 4, size: 64 };
                    effects.push(Effect::RecvFrom { sock: to, into: Batch::new(), slots, tag: RECV });
                    // Half one datagram per send, half in batches of four.
                    for n in 0..SENT / 2 {
                        let mut batch = Batch::new();
                        batch.push(at, Ecn::NotEct, &n.to_le_bytes());
                        effects.push(Effect::SendTo { sock: from, batch, tag: Tag(FIRST_SEND + n) });
                    }
                    for n in (SENT / 2..SENT).step_by(4) {
                        let mut batch = Batch::new();
                        for it in n..(n + 4).min(SENT) {
                            batch.push(at, Ecn::NotEct, &it.to_le_bytes());
                        }
                        effects.push(Effect::SendTo { sock: from, batch, tag: Tag(FIRST_SEND + n) });
                    }
                }
            }
            (Tag(n), Done::SentDatagrams(_)) if (FIRST_SEND..FIRST_SEND + SENT).contains(&n) => {
                sends_done += 1;
                if sends_done == SENT / 2 + SENT / 8 {
                    effects.push(Effect::Timer { after: Duration::from_millis(100), tag: AFTER });
                }
            }
            (RECV, Done::Datagrams(batch)) => {
                let (_, sender) = crate::some(bound[0]);
                if batch.is_empty() {
                    fail("a receive told no datagram".to_owned());
                }
                for (head, bytes) in batch.each() {
                    let from = head.peer;
                    if from != sender {
                        fail(format!("a datagram from {from}, sent from {sender}"));
                    }
                    let Ok(number) = <[u8; 8]>::try_from(bytes) else {
                        return fail(format!("a datagram of {} bytes, none was sent", bytes.len()));
                    };
                    let number = u64::from_le_bytes(number);
                    if number >= SENT {
                        fail(format!("datagram {number} arrived, never sent"));
                    }
                    let seen = copies.entry(number).or_default();
                    *seen += 1;
                    if *seen > 2 {
                        fail(format!("datagram {number} arrived {seen} times"));
                    }
                    saw.doubled |= *seen == 2;
                    saw.reordered |= highest.is_some_and(|it| number < it);
                    highest = highest.max(Some(number));
                }
                let (sock, _) = crate::some(bound[1]);
                let slots = Slots { most: 4, size: 64 };
                effects.push(Effect::RecvFrom { sock, into: batch, slots, tag: RECV });
            }
            (RECV, Done::DatagramsFailed { .. }) if unbound => {}
            (AFTER, Done::Fired) => {
                unbound = true;
                for (at, tag) in [(0, Tag(5)), (1, Tag(6))] {
                    let (sock, _) = crate::some(bound[at]);
                    effects.push(Effect::Unbind { sock, tag });
                }
            }
            (Tag(5 | 6), Done::Unbound) => {}
            (tag, done) => fail(format!("{tag:?} completed with {done:?}")),
        }
    });
    saw.lost |= crate::wide_len(copies.len()) < SENT;
    broke.map_or(Ok(()), Err)
}

#[test]
fn a_datagram_arrives_from_its_sender_at_most_as_often_as_the_network_copies_it() {
    let mut saw = Saw::default();
    for seed in 0..SEEDS {
        if let Err(why) = datagrams(seed, None, &mut saw) {
            panic!("{why}");
        }
    }
    assert!(saw.reordered && saw.doubled && saw.lost, "the network's faults were all exercised");
}

#[test]
fn a_datagram_too_long_or_to_a_socket_not_bound_is_refused_naming_it() {
    let mut sim = Sim::new(1, Faults::default());
    let at: SocketAddr = crate::ok("127.0.0.1:5000".parse());
    let mut answers = Vec::new();
    let options = Options::default();
    let mut effects = vec![Effect::Bind { at, options, tag: Tag(1) }];
    crate::ok(run_until_idle(&mut sim, &mut effects, |done, _| answers.push(done)));
    let Done::Bound { sock, local, .. } = crate::some(answers.pop()).done else { panic!("not bound") };
    assert_eq!(local, at);
    let mut long = Batch::new();
    long.push(at, Ecn::NotEct, &vec![0; DATAGRAM_MOST + 1]);
    let mut one = Batch::new();
    one.push(at, Ecn::NotEct, &[1]);
    let mut effects = vec![
        Effect::Bind { at, options, tag: Tag(2) },
        Effect::SendTo { sock, batch: long, tag: Tag(3) },
        Effect::SendTo { sock: Dgram(99), batch: one, tag: Tag(4) },
        Effect::Unbind { sock: Dgram(99), tag: Tag(5) },
    ];
    crate::ok(run_until_idle(&mut sim, &mut effects, |done, _| answers.push(done)));
    answers.sort_by_key(|it| it.tag);
    let said: Vec<String> = answers
        .into_iter()
        .map(|it| match it.done {
            Done::Failed(error) => error.0,
            Done::DatagramsFailed { error, .. } => error.to_string(),
            done => panic!("{:?} completed with {done:?}", it.tag),
        })
        .collect();
    assert!(said[0].contains("127.0.0.1:5000") && said[0].contains("in use"), "{}", said[0]);
    assert!(said[1].contains("127.0.0.1:5000") && said[1].contains("65508"), "{}", said[1]);
    assert!(said[2].contains("Dgram(99)"), "{}", said[2]);
    assert!(said[3].contains("Dgram(99)"), "{}", said[3]);
}

const READ: Tag = Tag(1);
const FIRST_WRITE: u64 = 1000;
const WRITES: u64 = 16;

/// A client that reads the standard input to its end, a read in flight at a time, as the
/// test gives it in pieces, while it writes [`WRITES`] pieces to the output and error, one in
/// four failing. The oracles: what the reads got, in the order told, is the input; each
/// stream holds the writes that succeeded, in the order asked, and nothing else.
fn stdio(seed: u64, plant: Option<Plant>) -> Result<(), String> {
    let mut sim = Sim::new(seed, Faults { fail_one_in: 4, ..Faults::default() });
    if let Some(plant) = plant {
        sim.plant(plant);
    }
    let mut rng = Rng::new(seed ^ 0x57d1);
    let input: Vec<u8> = (0..rng.below(300)).map(|_| rng.below(256).to_le_bytes()[0]).collect();
    let mut pieces: Vec<&[u8]> = input.chunks(1 + rng.index(40)).collect();
    pieces.reverse();
    let mut writes = BTreeMap::<u64, (Stream, Vec<u8>, Option<bool>)>::new();
    let mut effects = Vec::new();
    for n in 0..WRITES {
        let stream = if rng.coin() { Stream::Stdout } else { Stream::Stderr };
        let bytes: Vec<u8> = (0..rng.below(20)).map(|_| rng.below(256).to_le_bytes()[0]).collect();
        writes.insert(n, (stream, bytes.clone(), None));
        effects.push(Effect::WriteOut { stream, bytes, tag: Tag(FIRST_WRITE + n) });
    }
    let first = pieces.pop().unwrap_or_default();
    sim.stdin(first);
    if pieces.is_empty() {
        sim.stdin_ends();
    }
    let most = 1 + rng.index(16);
    effects.push(Effect::ReadStdin { most, into: Vec::new(), tag: READ });
    let mut read = Vec::new();
    let mut ended = false;
    let mut broke = None;
    drive(&mut sim, &mut effects, |sim, Completion { tag, done }, effects| {
        let mut fail = |why: String| _ = broke.get_or_insert(format!("seed {seed}: {why}"));
        match (tag, done) {
            (READ, Done::Read(bytes)) if bytes.is_empty() => ended = true,
            (READ, Done::Read(bytes)) => {
                if bytes.len() > most {
                    fail(format!("a read of at most {most} got {}", bytes.len()));
                }
                read.extend_from_slice(&bytes);
                if let Some(piece) = pieces.pop() {
                    sim.stdin(piece);
                }
                if pieces.is_empty() {
                    sim.stdin_ends();
                }
                effects.push(Effect::ReadStdin { most, into: Vec::new(), tag: READ });
            }
            (Tag(n), done) if (FIRST_WRITE..FIRST_WRITE + WRITES).contains(&n) => {
                let ok = match done {
                    Done::Sent(bytes) => bytes.is_empty(),
                    Done::Broken { error, .. } => {
                        if !error.0.contains("standard") {
                            fail(format!("a failed write says {error:?}, naming no stream"));
                        }
                        false
                    }
                    done => return fail(format!("{tag:?} completed with {done:?}")),
                };
                crate::some(writes.get_mut(&(n - FIRST_WRITE))).2 = Some(ok);
            }
            (tag, done) => fail(format!("{tag:?} completed with {done:?}")),
        }
    });
    if let Some(why) = broke {
        return Err(why);
    }
    if !ended || read != input {
        return Err(format!("seed {seed}: read {read:?} of the input {input:?}"));
    }
    for stream in [Stream::Stdout, Stream::Stderr] {
        let written: Vec<u8> = writes
            .values()
            .filter(|(it, _, ok)| *it == stream && *ok == Some(true))
            .flat_map(|(_, bytes, _)| bytes.iter().copied())
            .collect();
        if sim.output(stream) != written.as_slice() {
            return Err(format!(
                "seed {seed}: {stream} holds {:?}, its writes that succeeded {written:?}",
                sim.output(stream)
            ));
        }
    }
    Ok(())
}

#[test]
fn the_standard_streams_hold_what_succeeded_and_reads_get_the_input_in_order() {
    for seed in 0..SEEDS {
        if let Err(why) = stdio(seed, None) {
            panic!("{why}");
        }
    }
}

const NOW: Tag = Tag(1);
const PAUSE: Tag = Tag(2);
const DRAW: Tag = Tag(3);
const ROUNDS: usize = 20;

/// A client that asks the time and for random bytes, then waits a drawn while, [`ROUNDS`]
/// times, and asks for more than one draw gives once. The oracles: each wall time is the
/// start plus the virtual clock at some point between its ask and its answer, never before
/// the last; each draw is as long as asked, and no two are alike; the draw too long fails,
/// naming the most.
fn clock_and_random(seed: u64, plant: Option<Plant>) -> Result<(), String> {
    let mut sim = Sim::new(seed, Faults::default());
    if let Some(plant) = plant {
        sim.plant(plant);
    }
    let start = sim.wall_start();
    let mut rng = Rng::new(seed ^ 0x7a11);
    let mut asked_at = sim.now();
    let mut last = Duration::ZERO;
    let mut rounds = 0;
    let mut lens = Vec::new();
    let mut draws = BTreeSet::new();
    let len = 16 + rng.index(16);
    lens.push(len);
    let mut effects = vec![
        Effect::Now { tag: NOW },
        Effect::Random { len, tag: DRAW },
        Effect::Random { len: RANDOM_MOST + 1, tag: Tag(4) },
    ];
    let mut broke = None;
    drive(&mut sim, &mut effects, |sim, Completion { tag, done }, effects| {
        let mut fail = |why: String| _ = broke.get_or_insert(format!("seed {seed}: {why}"));
        match (tag, done) {
            (NOW, Done::Wall(wall)) => {
                let (low, high) = (start + asked_at, start + sim.now());
                if wall < low || wall > high {
                    fail(format!("the wall clock {wall:?}, outside {low:?}..={high:?}"));
                }
                if wall < last {
                    fail(format!("the wall clock went back from {last:?} to {wall:?}"));
                }
                last = wall;
                rounds += 1;
                if rounds < ROUNDS {
                    let after = Duration::from_micros(rng.below(5_000));
                    effects.push(Effect::Timer { after, tag: PAUSE });
                }
            }
            (PAUSE, Done::Fired) => {
                asked_at = sim.now();
                let len = 16 + rng.index(16);
                lens.push(len);
                effects.push(Effect::Now { tag: NOW });
                effects.push(Effect::Random { len, tag: DRAW });
            }
            (DRAW, Done::Random(bytes)) => {
                let asked = lens.remove(0);
                if bytes.len() != asked {
                    fail(format!("{} random bytes, {asked} asked for", bytes.len()));
                }
                if !draws.insert(bytes[..16.min(bytes.len())].to_vec()) {
                    fail(format!("a draw of random bytes repeated: {bytes:?}"));
                }
            }
            (Tag(4), Done::Failed(error)) if error.0.contains(&RANDOM_MOST.to_string()) => {}
            (tag, done) => fail(format!("{tag:?} completed with {done:?}")),
        }
    });
    broke.map_or(Ok(()), Err)
}

#[test]
fn the_wall_clock_moves_with_the_virtual_one_and_random_draws_differ() {
    for seed in 0..SEEDS {
        if let Err(why) = clock_and_random(seed, None) {
            panic!("{why}");
        }
    }
}

const DIRS: [&str; 3] = ["a", "a/b", "c"];
const FILES: [&str; 2] = ["a/b/f", "c/g"];
const OPS: usize = 40;

fn is_under(it: &str, dir: &str) -> bool {
    it == dir || it.strip_prefix(dir).is_some_and(|rest| rest.starts_with('/'))
}

/// The model's names: the directories made and the files written.
type Names = BTreeSet<&'static str>;

/// Whether the model has a file or a directory made under `dir`, not `dir` itself.
fn something_under(dir: &str, made: &Names, files: &Names) -> bool {
    made.iter().chain(files.iter()).any(|it| *it != dir && is_under(it, dir))
}

/// Whether the model has `dir` a directory: made (by a make of it, or by a write under it),
/// and not removed since. A directory stays when its last file goes, as a disk's does.
fn model_dir(dir: &str, made: &Names) -> bool {
    made.contains(dir)
}

/// A client that makes and removes directories and writes and removes files under them, one
/// at a time, one in six failing. The oracle, a model of the disk: each answer is what the
/// model says (a failure injected changing nothing), so no file goes but by a remove of it, a
/// write makes the directories it is under, and after each the simulated disk has the model's
/// files and directories.
fn dirs(seed: u64, plant: Option<Plant>) -> Result<(), String> {
    let mut sim = Sim::new(seed, Faults { fail_one_in: 6, ..Faults::default() });
    if let Some(plant) = plant {
        sim.plant(plant);
    }
    let mut rng = Rng::new(seed ^ 0xd125);
    let mut made = Names::new();
    let mut files = Names::new();
    for op in 0..OPS {
        let dir = DIRS[rng.index(DIRS.len())];
        let file = FILES[rng.index(FILES.len())];
        let (effect, expected) = match rng.below(4) {
            0 => {
                let parent_there =
                    dir.rsplit_once('/').map_or(true, |(parent, _)| model_dir(parent, &made));
                let ok = !model_dir(dir, &made) && parent_there;
                (Effect::MakeDir { dir: name(dir), tag: Tag(1) }, ok)
            }
            1 => {
                let ok = made.contains(dir) && !something_under(dir, &made, &files);
                (Effect::RemoveDir { dir: name(dir), tag: Tag(1) }, ok)
            }
            2 => (Effect::Write { file: name(file), bytes: b"x".to_vec(), tag: Tag(1) }, true),
            _ => (Effect::Remove { file: name(file), tag: Tag(1) }, true),
        };
        let what = format!("seed {seed}, op {op}: {effect:?}");
        let mut answer = None;
        run_until_idle(&mut sim, &mut vec![effect.clone()], |it, _| answer = Some(it.done))
            .map_err(|stalled| format!("{what}: {stalled:?}"))?;
        let ok = match answer {
            Some(Done::Failed(error)) if error.0.contains("injected") => continue,
            Some(Done::Failed(error)) => {
                let named = match &effect {
                    Effect::MakeDir { dir, .. } | Effect::RemoveDir { dir, .. } => dir.as_str(),
                    Effect::ReadAll { .. } | Effect::Read { .. } | Effect::ReadInto { .. }
                    | Effect::ReadMany { .. } | Effect::WriteFrom { .. } | Effect::ReadLink { .. }
                    | Effect::Append { .. } | Effect::Sync { .. } | Effect::Barrier { .. }
                    | Effect::WriteBack { .. } | Effect::SyncDir { .. } | Effect::Truncate { .. }
                    | Effect::Write { .. } | Effect::WriteUnsynced { .. } | Effect::List { .. }
                    | Effect::WriteAt { .. } | Effect::Rename { .. } | Effect::RenameUnsynced { .. }
                    | Effect::Mode { .. } | Effect::Seal { .. } | Effect::Private { .. }
                    | Effect::Times { .. } | Effect::Clone { .. } | Effect::CopyData { .. }
                    | Effect::Prewarm { .. } | Effect::Link { .. } | Effect::Stat { .. }
                    | Effect::Lstat { .. } | Effect::Remove { .. } | Effect::Lock { .. }
                    | Effect::Unlock { .. } | Effect::Watch { .. } | Effect::Journal { .. }
                    | Effect::Unwatch { .. } | Effect::Stamp { .. } | Effect::Entries { .. }
                    | Effect::Flush { .. } | Effect::Timer { .. } | Effect::Map { .. }
                    | Effect::MapWrite { .. } | Effect::Spawn { .. } | Effect::Kill { .. }
                    | Effect::Listen { .. } | Effect::Unlisten { .. } | Effect::Connect { .. }
                    | Effect::Recv { .. } | Effect::Send { .. } | Effect::Hangup { .. }
                    | Effect::Pressure { .. } | Effect::Bind { .. } | Effect::SendTo { .. }
                    | Effect::RecvFrom { .. } | Effect::Unbind { .. } | Effect::Resolve { .. }
                    | Effect::ReadStdin { .. } | Effect::WriteOut { .. } | Effect::Now { .. }
                    | Effect::Random { .. } | Effect::Roots { .. } | Effect::Ancestors { .. }
                    | Effect::Above { .. } | Effect::Allocate { .. } | Effect::Discard { .. }
                    | Effect::ReadAdvise { .. } | Effect::Swap { .. } | Effect::WriteMany { .. }
                    | Effect::TruncateExisting { .. } | Effect::SyncExisting { .. } => "",
                };
                if !error.0.contains(named) {
                    return Err(format!("{what}: its error {error:?} names nothing"));
                }
                false
            }
            Some(Done::MadeDir | Done::RemovedDir | Done::Written | Done::Removed) => true,
            other => return Err(format!("{what}: completed with {other:?}")),
        };
        if ok != expected {
            return Err(format!("{what}: {ok} where the model says {expected}"));
        }
        if ok {
            match effect {
                Effect::MakeDir { .. } => _ = made.insert(dir),
                Effect::RemoveDir { .. } => _ = made.remove(dir),
                Effect::Write { .. } => {
                    files.insert(file);
                    for (at, _) in file.match_indices('/') {
                        made.insert(&file[..at]);
                    }
                }
                Effect::ReadAll { .. } | Effect::Read { .. } | Effect::ReadInto { .. }
                | Effect::ReadMany { .. } | Effect::WriteFrom { .. } | Effect::ReadLink { .. }
                | Effect::Append { .. } | Effect::Sync { .. } | Effect::Barrier { .. }
                | Effect::WriteBack { .. } | Effect::SyncDir { .. } | Effect::Truncate { .. }
                | Effect::WriteUnsynced { .. } | Effect::List { .. } | Effect::WriteAt { .. }
                | Effect::Rename { .. } | Effect::RenameUnsynced { .. } | Effect::Mode { .. }
                | Effect::Seal { .. } | Effect::Private { .. } | Effect::Times { .. }
                | Effect::Clone { .. } | Effect::CopyData { .. } | Effect::Prewarm { .. }
                | Effect::Link { .. } | Effect::Stat { .. } | Effect::Lstat { .. }
                | Effect::Remove { .. } | Effect::Lock { .. } | Effect::Unlock { .. }
                | Effect::Watch { .. } | Effect::Journal { .. } | Effect::Unwatch { .. }
                | Effect::Stamp { .. } | Effect::Entries { .. } | Effect::Flush { .. }
                | Effect::Timer { .. } | Effect::Map { .. } | Effect::MapWrite { .. }
                | Effect::Spawn { .. } | Effect::Kill { .. } | Effect::Listen { .. }
                | Effect::Unlisten { .. } | Effect::Connect { .. } | Effect::Recv { .. }
                | Effect::Send { .. } | Effect::Hangup { .. } | Effect::Pressure { .. }
                | Effect::Bind { .. } | Effect::SendTo { .. } | Effect::RecvFrom { .. }
                | Effect::Unbind { .. } | Effect::Resolve { .. } | Effect::ReadStdin { .. }
                | Effect::WriteOut { .. } | Effect::Now { .. } | Effect::Random { .. }
                | Effect::Roots { .. } | Effect::Ancestors { .. } | Effect::Above { .. }
                | Effect::Allocate { .. } | Effect::Discard { .. } | Effect::ReadAdvise { .. }
                | Effect::Swap { .. } | Effect::WriteMany { .. } | Effect::TruncateExisting { .. }
                | Effect::SyncExisting { .. } => _ = files.remove(file),
            }
        }
        for file in FILES {
            if sim.files.contains_key(&name(file)) != files.contains(file) {
                return Err(format!("{what}: {file} there or not, not as the model says"));
            }
        }
        for dir in DIRS {
            if sim.is_dir(&name(dir)) != model_dir(dir, &made) {
                return Err(format!("{what}: {dir} a directory or not, not as the model says"));
            }
        }
    }
    Ok(())
}

#[test]
fn a_directory_is_made_and_removed_only_empty_and_no_file_goes_with_it() {
    for seed in 0..SEEDS {
        if let Err(why) = dirs(seed, None) {
            panic!("{why}");
        }
    }
}

#[test]
fn a_directory_made_is_listed_stated_and_removed_empty() {
    let mut sim = Sim::new(3, Faults::default());
    let mut answers = Vec::new();
    let mut effects = vec![Effect::MakeDir { dir: name("x"), tag: Tag(1) }];
    crate::ok(run_until_idle(&mut sim, &mut effects, |it, _| answers.push(it.done)));
    let mut effects = vec![
        Effect::List { dir: name("x").into(), tag: Tag(2) },
        Effect::Stat { file: name("x"), tag: Tag(3) },
        Effect::MakeDir { dir: name("x/y/z"), tag: Tag(4) },
        Effect::MakeDir { dir: name("x"), tag: Tag(5) },
    ];
    crate::ok(run_until_idle(&mut sim, &mut effects, |it, _| answers.push(it.done)));
    // x's name is its parent's, the root's: durable once the root is synced (dir_names.rs).
    let mut effects = vec![Effect::SyncDir { dir: crate::DirName::Root, tag: Tag(8) }];
    crate::ok(run_until_idle(&mut sim, &mut effects, |it, _| {
        assert!(matches!(it.done, Done::Synced), "the root's sync: {:?}", it.done)
    }));
    sim.crash();
    let mut effects = vec![Effect::RemoveDir { dir: name("x"), tag: Tag(6) }];
    crate::ok(run_until_idle(&mut sim, &mut effects, |it, _| answers.push(it.done)));
    let mut effects = vec![Effect::Stat { file: name("x"), tag: Tag(7) }];
    crate::ok(run_until_idle(&mut sim, &mut effects, |it, _| answers.push(it.done)));
    assert!(matches!(answers[0], Done::MadeDir), "{:?}", answers[0]);
    let mut middle: Vec<String> = answers[1..5].iter().map(|it| format!("{it:?}")).collect();
    middle.sort();
    assert!(middle.iter().any(|it| it == "Listed([])"), "{middle:?}");
    assert!(middle.iter().any(|it| it.starts_with("Stat(Some(") && it.contains("dir: true")));
    assert!(middle.iter().any(|it| it.contains("x/y/z") && it.contains("not there")));
    assert!(middle.iter().any(|it| it.contains("x: it is there already")), "{middle:?}");
    assert!(matches!(answers[5], Done::RemovedDir), "made survives a crash: {:?}", answers[5]);
    assert!(matches!(answers[6], Done::Stat(None)), "{:?}", answers[6]);
}

/// Each planted bug is caught by its scenario's oracle on some seed: the oracles see what
/// they claim to.
#[test]
fn each_planted_bug_is_caught() {
    let caught = |plant: Plant| {
        (0..SEEDS).any(|seed| match plant {
            Plant::SenderLies | Plant::ExtraCopies => {
                datagrams(seed, Some(plant), &mut Saw::default()).is_err()
            }
            Plant::FailedWriteLands | Plant::InputSkips => stdio(seed, Some(plant)).is_err(),
            Plant::WallLags | Plant::RandomRepeats => {
                clock_and_random(seed, Some(plant)).is_err()
            }
            Plant::RemovesFull => dirs(seed, Some(plant)).is_err(),
            Plant::BarriersNotKept
            | Plant::RenameFlushesOthers
            | Plant::PutBackWithBarriers
            | Plant::SyncCoversLess
            | Plant::FileSyncKeepsName => {
                unreachable!("{plant:?} is the disk's, caught by its own controls (sim/world.rs)")
            }
            Plant::DirNamesDurable => {
                unreachable!("{plant:?} is caught by its own controls (sim/host/dir_names/tests.rs)")
            }
            Plant::MadeParentsNotSynced => {
                unreachable!("{plant:?} is caught by scenario (5)'s control (sim/host/dir_names/tests.rs)")
            }
        })
    };
    for plant in [
        Plant::SenderLies,
        Plant::ExtraCopies,
        Plant::FailedWriteLands,
        Plant::InputSkips,
        Plant::WallLags,
        Plant::RandomRepeats,
        Plant::RemovesFull,
    ] {
        assert!(caught(plant), "no seed caught {plant:?}");
    }
}

/// A resolve answers from the test's table, in its order and with the port asked; an address
/// resolves to itself; a name not in the table fails naming it.
#[test]
fn a_name_resolves_from_the_test_s_table_and_one_not_there_is_named() {
    let mut sim = Sim::new(3, Faults::default());
    let (a, b): (core::net::IpAddr, core::net::IpAddr) =
        (crate::ok("10.0.0.2".parse()), crate::ok("::1".parse()));
    sim.name("cache.example", &[a, b]);
    let mut effects = vec![
        Effect::Resolve { name: "cache.example".to_owned(), port: 443, tag: Tag(1) },
        Effect::Resolve { name: "192.0.2.7".to_owned(), port: 80, tag: Tag(2) },
        Effect::Resolve { name: "missing.example".to_owned(), port: 443, tag: Tag(3) },
    ];
    let mut answers = Vec::new();
    crate::ok(run_until_idle(&mut sim, &mut effects, |done, _| answers.push(done)));
    answers.sort_by_key(|it| it.tag);
    let addresses = |done: &Done| match done {
        Done::Resolved(it) => it.clone(),
        done => panic!("resolved with {done:?}"),
    };
    assert_eq!(addresses(&answers[0].done), [SocketAddr::new(a, 443), SocketAddr::new(b, 443)]);
    assert_eq!(addresses(&answers[1].done), [crate::ok("192.0.2.7:80".parse::<SocketAddr>())]);
    match &answers[2].done {
        Done::Unresolved(it) => {
            assert_eq!((it.name.as_str(), it.port), ("missing.example", 443));
            assert!(it.to_string().contains("missing.example"), "{it}");
        }
        done => panic!("a name not in the table resolved with {done:?}"),
    }
}

/// A datagram to an address the test cut off never arrives, and one after the path heals
/// does; each keeps its codepoint where both ends asked for codepoints.
#[test]
fn a_black_hole_drops_every_datagram_and_codepoints_cross() {
    let mut sim = Sim::new(9, Faults::default());
    let loopback: SocketAddr = crate::ok("127.0.0.1:0".parse());
    let options = Options { ecn: true, ..Options::default() };
    let mut answers = Vec::new();
    let mut effects = vec![
        Effect::Bind { at: loopback, options, tag: Tag(1) },
        Effect::Bind { at: loopback, options, tag: Tag(2) },
    ];
    crate::ok(run_until_idle(&mut sim, &mut effects, |done, _| answers.push(done)));
    answers.sort_by_key(|it| it.tag);
    let bound: Vec<(Dgram, SocketAddr)> = answers
        .drain(..)
        .map(|it| match it.done {
            Done::Bound { sock, local, .. } => (sock, local),
            done => panic!("bound with {done:?}"),
        })
        .collect();
    let ((from, _), (to, at)) = (bound[0], bound[1]);
    sim.black_hole(at);
    let mut lost = Batch::new();
    lost.push(at, Ecn::Ect0, b"lost");
    let mut effects = vec![Effect::SendTo { sock: from, batch: lost, tag: Tag(3) }];
    crate::ok(run_until_idle(&mut sim, &mut effects, |done, _| answers.push(done)));
    sim.clear_black_hole(at);
    let mut kept = Batch::new();
    kept.push(at, Ecn::Ect1, b"kept");
    let mut effects = vec![
        Effect::RecvFrom { sock: to, into: Batch::new(), slots: Slots::ONE, tag: Tag(4) },
        Effect::SendTo { sock: from, batch: kept, tag: Tag(5) },
    ];
    let mut got = None;
    drive(&mut sim, &mut effects, |_, Completion { tag, done }, _| {
        if let (Tag(4), Done::Datagrams(batch)) = (tag, done) {
            let (head, bytes) = crate::some(batch.each().next());
            got = Some((bytes.to_vec(), head.ecn));
        }
    });
    assert_eq!(got, Some((b"kept".to_vec(), Ecn::Ect1)), "only the datagram after the heal");
}

#[test]
fn broadcast_and_multicast_fan_out_in_sim() {
    use crate::sockopt::{Ask, MulticastV4, UdpOptions};
    use core::net::Ipv4Addr;

    let mut sim = Sim::new(42, Faults::default());
    let group = Ipv4Addr::new(239, 255, 77, 77);
    let port = 41729u16;
    let mcast_opts = Options {
        tuning: UdpOptions {
            reuse_address: Ask::Must(true),
            reuse_port: Ask::Must(true),
            multicast_join: Ask::Must(MulticastV4 { group, interface: Ipv4Addr::UNSPECIFIED }),
            ..UdpOptions::DEFAULT
        },
        ..Options::default()
    };
    let sender_opts = Options {
        tuning: UdpOptions {
            broadcast: Ask::Must(true),
            multicast_ttl: Ask::Must(1),
            ..UdpOptions::DEFAULT
        },
        ..Options::default()
    };
    let mut effects = [
        Effect::Bind { at: SocketAddr::from(([10, 0, 0, 2], port)), options: mcast_opts, tag: Tag(1) },
        Effect::Bind { at: SocketAddr::from(([10, 0, 0, 3], port)), options: mcast_opts, tag: Tag(2) },
        Effect::Bind { at: SocketAddr::from(([10, 0, 0, 4], port)), options: Options::default(), tag: Tag(3) },
        Effect::Bind { at: SocketAddr::from(([10, 0, 0, 1], 0)), options: sender_opts, tag: Tag(4) },
    ]
    .into_iter()
    .collect();
    let mut socks = [None; 4];
    crate::ok(run_until_idle(&mut sim, &mut effects, |done, _| {
        let idx = crate::ok(usize::try_from(done.tag.0.saturating_sub(1)));
        match done.done {
            Done::Bound { sock, .. } => socks[idx] = Some(sock),
            other => panic!("bound {idx}: {other:?}"),
        }
    }));
    let [Some(peer1), Some(peer2), Some(non_member), Some(client)] = socks else {
        panic!("all four sockets bound");
    };

    // Multicast reaches peer1 and peer2 (joined), not non_member.
    let mut mcast_batch = Batch::new();
    mcast_batch.push(SocketAddr::from((group, port)), Ecn::NotEct, b"mcast-probe");
    effects.extend([
        Effect::RecvFrom { sock: peer1, into: Batch::new(), slots: Slots::ONE, tag: Tag(10) },
        Effect::RecvFrom { sock: peer2, into: Batch::new(), slots: Slots::ONE, tag: Tag(11) },
        Effect::SendTo { sock: client, batch: mcast_batch, tag: Tag(12) },
    ]);
    let mut mcast_hits = [false; 2];
    drive(&mut sim, &mut effects, |_, Completion { tag, done }, _| {
        if let Done::Datagrams(batch) = done {
            let (_, bytes) = crate::some(batch.each().next());
            assert_eq!(bytes, b"mcast-probe");
            if tag == Tag(10) {
                mcast_hits[0] = true;
            } else if tag == Tag(11) {
                mcast_hits[1] = true;
            }
        }
    });
    assert_eq!(mcast_hits, [true, true]);

    // Broadcast reaches all three sockets bound on `port`, including non_member.
    let mut bcast_batch = Batch::new();
    bcast_batch.push(SocketAddr::from((Ipv4Addr::BROADCAST, port)), Ecn::NotEct, b"bcast-probe");
    effects.extend([
        Effect::RecvFrom { sock: peer1, into: Batch::new(), slots: Slots::ONE, tag: Tag(20) },
        Effect::RecvFrom { sock: peer2, into: Batch::new(), slots: Slots::ONE, tag: Tag(21) },
        Effect::RecvFrom { sock: non_member, into: Batch::new(), slots: Slots::ONE, tag: Tag(22) },
        Effect::SendTo { sock: client, batch: bcast_batch, tag: Tag(23) },
    ]);
    let mut bcast_hits = [false; 3];
    drive(&mut sim, &mut effects, |_, Completion { tag, done }, _| {
        if let Done::Datagrams(batch) = done {
            let (_, bytes) = crate::some(batch.each().next());
            assert_eq!(bytes, b"bcast-probe");
            if tag == Tag(20) {
                bcast_hits[0] = true;
            } else if tag == Tag(21) {
                bcast_hits[1] = true;
            } else if tag == Tag(22) {
                bcast_hits[2] = true;
            }
        }
    });
    assert_eq!(bcast_hits, [true, true, true]);
}
