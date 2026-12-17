//! The simulation: push and pull machines against the in-memory bucket ([`crate::fake`]),
//! with crashes at every step, two pushers at once, slow and failing requests, and forgeries.
//!
//! The invariant: no byte is used unverified; after any crash the bucket is readable at its
//! last root and a later push completes it; what is pulled is what was pushed, byte for byte;
//! nothing of an organisation's namespace is under public; no client checks one object twice.
//! Each planted bug ([`Plant`]) is caught by the oracle that states it. Every choice of a case
//! (its records, every client's latencies and faults, whose turn it is) is drawn from one tape.
//!
//! Everything is in the test heap (`blaze_own::testing::heap`); each client counts its checks
//! in a [`Ledger`] of its own. `std` is named by path only, each use with its reason: the
//! store's segment writer and directory source answer in std's types, blaze-sim's `Broke`
//! holds std's text, and the command tests read and write a temporary directory.

use core::cell::Cell;

use blaze_cas::plain::{self, ENTRY, FOOTER, HEADER, LocalDir, Namespace, SEGMENT_MOST, Source};
use blaze_ids::ContentId;
use blaze_keyed::{
    kind::{ActionResult, Kind, Origin, Tag, ToolId},
    store::{Located, Refused, StoreError, Verifier, WireError},
};
use blaze_own::{Alloc, BTreeMap, BTreeSet, Box, CollectIn, EnvView, Erased, OsStr, String, Vec, format_in, vec_in};
use blaze_sim::{Broke, Broken, Config, Tape};

use crate::{
    PLANT, Plant,
    bucket::{Bucket, Failure, Machine, Misuse, Op, Replies, Step, drive::drive},
    bundle::{self, Bundle, BundleId},
    cmd::Connect,
    exec::{self, Batch, ExecRefused, Outcome, RecordRef, Sent, Status, Usage},
    expire,
    fake::{self, Fake, Faults, Shared},
    find::Cache,
    name::{self, ObjectName, Toolchain},
    privacy,
    pull::{Proven, Remote},
    push::{self, BundleOut, Plan, Push},
    segment::{self, SegmentId, SegmentLen, SegmentRef},
    settings::Settings,
    shard::{self, Entry, Root, Run, ShardRef},
    trust::{self, KeyEntry, KeyList, Ledger, PublicKey, Roles, Signer, Statement, Tier, Trusted, Why},
    wire::{Bounded, hex},
};

const TOOLCHAIN: &str = "nightly-2026-11-13";

/// The test heap's handle: every case's allocator.
fn alloc() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

/// A finding or a failure of a case, in the case's allocator.
type Text<'a> = String<Alloc<'a>>;

/// A finding in blaze-sim's words: its `Broke` holds std's text (a gap: blaze-sim on
/// blaze-own's `String`), so the message is copied there at this one edge.
fn broke(it: Text<'_>) -> Broke {
    Broke::Oracle(it.as_str().into())
}

/// A segment as the store's writer makes it: std's vector in our allocator (blaze-cas answers
/// std's `Vec`).
type Seg<'a> = std::vec::Vec<u8, Alloc<'a>>;

fn org() -> Namespace {
    Namespace::named("acme")
}

/// The keys of one world: an anchor, a builder listed for build and root in both namespaces.
struct World {
    anchor: Signer,
    builder: Signer,
    toolchain: Toolchain,
}

impl World {
    fn new(seed: u8) -> World {
        World { anchor: Signer::from_seed(&[seed; 32]), builder: Signer::from_seed(&[seed.wrapping_add(1); 32]), toolchain: Toolchain::new(TOOLCHAIN).expect("a toolchain name") }
    }

    fn key_list<'a>(&self, namespace: Namespace, alloc: Alloc<'a>) -> Vec<u8, Alloc<'a>> {
        let keys = Bounded::new(vec_in![alloc; KeyEntry { key: self.builder.public(), roles: Roles(Roles::BUILD.0 | Roles::ROOT.0), revoked: false, from: 0, until: u64::MAX }]).expect("one key");
        KeyList { namespace, serial: 1, issued: 0, keys }.encode(&self.anchor, alloc)
    }

    fn trusted<'a>(&self, alloc: Alloc<'a>) -> Trusted<'a> {
        let mut trusted = Trusted::new(self.toolchain.clone(), alloc);
        trusted.anchor(Namespace::PUBLIC, &[self.anchor.public()]);
        trusted.anchor(org(), &[self.anchor.public()]);
        trusted
    }
}

/// Records by key: each one's kind (its tag) and payload.
type Records<'a> = BTreeMap<[u8; 32], (Tag, Vec<u8, Alloc<'a>>), Alloc<'a>>;

fn records<'a>(tape: &Tape, n: usize, alloc: Alloc<'a>) -> Records<'a> {
    let mut out = BTreeMap::new_in(alloc);
    for _ in 0..n {
        let mut key = [0u8; 32];
        tape.fill(&mut key, "key");
        // A calm tape draws every key alike: count up past the keys taken, so there are `n`.
        // (A seeded one never repeats a key, so its records are its stream's.)
        while out.contains_key(&key) {
            let mut low = [0u8; 8];
            low.copy_from_slice(&key[..8]);
            key[..8].copy_from_slice(&u64::from_le_bytes(low).wrapping_add(1).to_le_bytes());
        }
        let mut payload = vec_in![alloc; 0u8; 1 + tape.index(200, "payload len")];
        tape.fill(&mut payload, "payload");
        out.insert(key, (Tag(u16::try_from(tape.index(64, "tag")).expect("tag below 64")), payload));
    }
    out
}

/// A copy of `recs` in `alloc`.
fn copied<'a>(recs: &Records<'_>, alloc: Alloc<'a>) -> Records<'a> {
    let mut out = BTreeMap::new_in(alloc);
    for (key, (tag, payload)) in recs.iter() {
        out.insert(*key, (*tag, Vec::from_slice_in(payload, alloc)));
    }
    out
}

/// One record of [`Records`], as its iterator hands it.
type Pair<'r, 'a> = (&'r [u8; 32], &'r (Tag, Vec<u8, Alloc<'a>>));

/// A segment of `namespace` holding `recs`, by the store's own writer.
fn segment_of<'a>(namespace: Namespace, recs: &[Pair<'_, '_>], alloc: Alloc<'a>) -> Seg<'a> {
    let all: Vec<(RecordRef, &[u8]), Alloc<'a>> = recs.iter().map(|(key, (tag, payload))| (RecordRef { tag: *tag, key: ContentId(**key) }, payload.as_slice())).collect_in(alloc);
    segment::make(namespace, &all, alloc).expect("the store's writer takes records of a test's size")
}

fn segments_of<'a>(namespace: Namespace, recs: &Records<'_>, per: usize, alloc: Alloc<'a>) -> Vec<Seg<'a>, Alloc<'a>> {
    let all: Vec<Pair<'_, '_>, Alloc<'a>> = recs.iter().collect_in(alloc);
    all.chunks(per).map(|chunk| segment_of(namespace, chunk, alloc)).collect_in(alloc)
}

/// The segments as the plan takes them: a slice of each.
fn slices<'s, 'a>(segs: &'s [Seg<'_>], alloc: Alloc<'a>) -> Vec<&'s [u8], Alloc<'a>> {
    segs.iter().map(|it| it.as_slice()).collect_in(alloc)
}

/// The plan of a push by the world's builder; what it borrows is the caller's.
fn plan<'p, 'a>(w: &'p World, namespace: Namespace, key_list: &'p [u8], segments: &'p [&'p [u8]], bundles: &'p [BundleOut<'p>], cas: bool, ledger: &'p Ledger<'a>, alloc: Alloc<'a>) -> Plan<'p, 'a> {
    Plan {
        namespace,
        root_name: "main",
        tier: Tier::Top,
        signer: &w.builder,
        key_list,
        trusted: w.trusted(alloc),
        segments,
        bundles,
        rebuilt: &[],
        sample_per_1024: 1024,
        cas,
        now_s: 1_000,
        ledger,
        alloc,
    }
}

/// One push by a fresh client (a ledger of its own); its checks are held to once each.
fn push_with<'a>(w: &World, store: &Shared<'a>, namespace: Namespace, segs: &[Seg<'_>], tape: &Tape, faults: Faults, cas: bool) -> Result<push::Report, Failure<'a>> {
    let alloc = store.borrow().alloc();
    let ledger = Ledger::new(alloc);
    let key_list = w.key_list(namespace, alloc);
    let segments = slices(segs, alloc);
    let mut machine = Push::new(plan(w, namespace, &key_list, &segments, &[], cas, &ledger, alloc))?;
    let mut bucket = Fake::new(store, tape, faults);
    let out = drive(&mut machine, &mut bucket, &mut |()| Ok(()), alloc);
    assert_eq!(ledger.checks().twice, 0, "a pusher checked one object twice: {:?}", ledger.checks());
    out
}

fn push_clean(w: &World, store: &Shared<'_>, namespace: Namespace, segs: &[Seg<'_>]) -> push::Report {
    // No faults: the client draws nothing.
    push_with(w, store, namespace, segs, &Tape::seeded(1), Faults::default(), true).unwrap_or_else(|it| panic!("a clean push failed: {it}"))
}

/// What a fresh client pulls of `keys` in `namespace`: every record of every segment handed to
/// it, read through the proof. A client that checks an object twice is an error.
fn pull_all<'a>(w: &World, store: &Shared<'a>, namespace: Namespace, keys: &[[u8; 32]]) -> Result<Records<'a>, Text<'a>> {
    let alloc = store.borrow().alloc();
    let ledger = Ledger::new(alloc);
    let mut bucket = Fake::new(store, &Tape::seeded(7), Faults::default());
    let mut remote = Remote::new(&mut bucket, "main", w.trusted(alloc), &ledger, alloc);
    let mut got = BTreeMap::new_in(alloc);
    let pulled = remote.pull(namespace, keys, &mut |proven: Proven<'a>| {
        if let Some(record) = proven.records().first() {
            let foreign = segment::Rec { at: u64::MAX, ..*record };
            assert!(proven.payload(&foreign).is_none());
        }
        for rec in proven.records() {
            got.insert(rec.key, (rec.tag, Vec::from_slice_in(proven.payload(rec).expect("verified record"), alloc)));
        }
        Ok(())
    });
    let checks = ledger.checks();
    if checks.twice != 0 {
        return Err(format_in!(alloc, "a client checked one object twice: {checks:?}"));
    }
    pulled.map_err(|it| format_in!(alloc, "unreadable: {it}"))?;
    Ok(got)
}

/// The oracle, after any run: nothing private under public; the bucket readable; every record
/// of `committed` pulled as pushed; every record pulled one that was pushed (`committed` or
/// `maybe`, a push that may or may not have landed) to this namespace.
fn oracle<'a>(w: &World, store: &Shared<'a>, namespace: Namespace, committed: &Records<'_>, maybe: &Records<'_>) -> Result<(), Text<'a>> {
    let alloc = store.borrow().alloc();
    for (name, object) in store.borrow().objects.iter() {
        if name.starts_with("public/") && name.contains("/segments/") && !name.ends_with(".statement") && object.bytes.get(8..16).map_or(true, |it| it != [0; 8]) {
            return Err(format_in!(alloc, "{name}: a segment of another namespace under public"));
        }
    }
    let keys: Vec<[u8; 32], Alloc<'a>> = committed.keys().chain(maybe.keys()).copied().collect_in(alloc);
    let got = pull_all(w, store, namespace, &keys)?;
    for (key, value) in committed.iter() {
        if got.get(key) != Some(value) {
            return Err(format_in!(alloc, "key {}: pushed and not pulled as pushed", hex(&ContentId(*key))));
        }
    }
    for (key, value) in got.iter() {
        if committed.get(key) != Some(value) && maybe.get(key) != Some(value) {
            return Err(format_in!(alloc, "key {}: pulled and never pushed to this namespace (bytes used unverified, or private)", hex(&ContentId(*key))));
        }
    }
    Ok(())
}

/// Runs `f` with `plant` planted, then plants nothing again.
fn planted<T>(plant: Plant, f: impl FnOnce() -> T) -> T {
    PLANT.set(plant);
    let out = f();
    PLANT.set(Plant::None);
    out
}

fn union<'a>(a: &Records<'_>, b: &Records<'_>, alloc: Alloc<'a>) -> Records<'a> {
    let mut out = copied(a, alloc);
    for (key, (tag, payload)) in b.iter() {
        out.insert(*key, (*tag, Vec::from_slice_in(payload, alloc)));
    }
    out
}

fn none<'a>(alloc: Alloc<'a>) -> Records<'a> {
    BTreeMap::new_in(alloc)
}

// ---- crashes, faults, concurrency ----

/// A push crashed after each number of requests that took effect, then pushed again.
fn crash_at_every_step<'a>(tape: &Tape, alloc: Alloc<'a>) -> Result<(), Text<'a>> {
    let w = World::new(1);
    let base_recs = records(tape, 40, alloc);
    let next_recs = records(tape, 60, alloc);
    let base = fake::shared(alloc);
    push_clean(&w, &base, Namespace::PUBLIC, &segments_of(Namespace::PUBLIC, &base_recs, 16, alloc));
    let next = segments_of(Namespace::PUBLIC, &next_recs, 16, alloc);
    let clean = fake::fork(&base);
    let before = clean.borrow().requests;
    push_clean(&w, &clean, Namespace::PUBLIC, &next);
    let steps = clean.borrow().requests - before;
    let all = union(&base_recs, &next_recs, alloc);
    for k in 0..=steps {
        let store = fake::fork(&base);
        // Answers out of order, so a crash can fall between any two of one batch of puts.
        let crashed = push_with(&w, &store, Namespace::PUBLIC, &next, tape, Faults { crash_after: Some(k), latency_ms: 30, ..Faults::default() }, true);
        let committed = if crashed.is_ok() { &all } else { &base_recs };
        oracle(&w, &store, Namespace::PUBLIC, committed, &next_recs).map_err(|it| format_in!(alloc, "crash after {k} of {steps}: {it}"))?;
        push_with(&w, &store, Namespace::PUBLIC, &next, tape, Faults::default(), true).map_err(|it| format_in!(alloc, "crash after {k}: the push after it failed: {it}"))?;
        oracle(&w, &store, Namespace::PUBLIC, &all, &none(alloc)).map_err(|it| format_in!(alloc, "crash after {k}, pushed again: {it}"))?;
    }
    Ok(())
}

/// The invariant: a crash at any request leaves the bucket readable at its last root, and the
/// next push completes it.
#[test]
fn a_crash_at_any_step_leaves_the_bucket_readable() {
    blaze_sim::check(Config::cases(4), |tape| crash_at_every_step(tape, alloc()).map_err(Broken::Oracle));
}

#[test]
fn the_oracle_catches_a_root_put_before_its_shards() {
    // Every error of `crash_at_every_step` names the crash it follows.
    blaze_sim::control(Config::cases(4), Plant::None, Plant::RootBeforeShards, "crash after", |tape, plant| {
        planted(plant, || crash_at_every_step(tape, alloc())).map_err(broke)
    });
}

/// The invariant: under slow, failing, ambiguous and timed-out requests, a push ends (never
/// retrying), the bucket stays readable, and a later clean push completes it.
#[test]
fn slow_and_failing_requests_never_break_the_bucket() {
    let w = World::new(1);
    let alloc = alloc();
    blaze_sim::check(Config::cases(48), |tape| {
        let base_recs = records(tape, 30, alloc);
        let next_recs = records(tape, 50, alloc);
        // Calm: with compare-and-swap.
        let cas = !tape.coin("without compare-and-swap");
        let store = fake::shared(alloc);
        push_clean(&w, &store, Namespace::PUBLIC, &segments_of(Namespace::PUBLIC, &base_recs, 8, alloc));
        let next = segments_of(Namespace::PUBLIC, &next_recs, 8, alloc);
        let faults = Faults { latency_ms: 20_000, fail_one_in: 9, ambiguous_one_in: 9, timeout_one_in: 13, crash_after: None };
        let out = push_with(&w, &store, Namespace::PUBLIC, &next, tape, faults, cas);
        let all = union(&base_recs, &next_recs, alloc);
        let committed = if out.is_ok() { &all } else { &base_recs };
        oracle(&w, &store, Namespace::PUBLIC, committed, &next_recs).unwrap_or_else(|it| panic!("after a faulty push ({out:?}): {it}"));
        push_with(&w, &store, Namespace::PUBLIC, &next, tape, Faults::default(), cas).unwrap_or_else(|it| panic!("the clean push after: {it}"));
        oracle(&w, &store, Namespace::PUBLIC, &all, &none(alloc)).unwrap_or_else(|it| panic!("pushed again: {it}"));
    });
}

/// A push machine stepped one round trip at a time, as `drive` steps it, counting its checks
/// in a ledger of its own: two runners on one thread are two clients, each held to checking an
/// object once.
struct Runner<'p, 'a> {
    alloc: Alloc<'a>,
    ledger: &'p Ledger<'a>,
    machine: Push<'p, 'a>,
    bucket: Fake<'a>,
    replies: Replies<'a>,
    done: Option<Result<push::Report, Failure<'a>>>,
}

/// What one runner's plan borrows, held by the caller for the runner's life.
struct Held<'a> {
    key_list: Vec<u8, Alloc<'a>>,
    segments: Vec<&'a [u8], Alloc<'a>>,
}

fn held<'a>(w: &World, segs: &'a [Seg<'_>], alloc: Alloc<'a>) -> Held<'a> {
    Held { key_list: w.key_list(Namespace::PUBLIC, alloc), segments: slices(segs, alloc) }
}

fn runner<'p, 'a>(w: &'p World, store: &Shared<'a>, held: &'p Held<'p>, ledger: &'p Ledger<'a>, tape: &Tape, cas: bool) -> Runner<'p, 'a> {
    let alloc = store.borrow().alloc();
    // `Push::new` checks the plan's segments: those checks are this client's, in its ledger.
    let machine = Push::new(plan(w, Namespace::PUBLIC, &held.key_list, &held.segments, &[], cas, ledger, alloc)).expect("a plan");
    Runner { alloc, ledger, machine, bucket: Fake::new(store, tape, Faults { latency_ms: 40, ..Faults::default() }), replies: Replies::new(alloc), done: None }
}

impl Runner<'_, '_> {
    /// One round trip.
    fn tick(&mut self) {
        if self.done.is_some() {
            return;
        }
        let now = self.bucket.now_ms();
        let replies = core::mem::replace(&mut self.replies, Replies::new(self.alloc));
        match self.machine.step(now, replies) {
            Step::Done(out) => {
                while self.bucket.in_flight() > 0 {
                    drop(self.bucket.wait());
                }
                self.done = Some(out);
            }
            Step::Ask(asked) => {
                self.bucket.send(asked);
                if self.bucket.in_flight() == 0 {
                    self.done = Some(Err(Failure::Misused(Misuse::WaitsWithNothingAsked)));
                } else {
                    self.replies = self.bucket.wait();
                }
            }
        }
    }
}

/// Two pushers at once on one bucket; the records each pushed that the bucket must hold.
fn two_pushers<'a>(tape: &Tape, cas: bool, alloc: Alloc<'a>) -> Result<(), Text<'a>> {
    let w = World::new(1);
    let base_recs = records(tape, 30, alloc);
    let (a_recs, b_recs) = (records(tape, 40, alloc), records(tape, 40, alloc));
    let store = fake::shared(alloc);
    push_clean(&w, &store, Namespace::PUBLIC, &segments_of(Namespace::PUBLIC, &base_recs, 8, alloc));
    let (a_segs, b_segs) = (segments_of(Namespace::PUBLIC, &a_recs, 8, alloc), segments_of(Namespace::PUBLIC, &b_recs, 8, alloc));
    let (a_held, b_held) = (held(&w, &a_segs, alloc), held(&w, &b_segs, alloc));
    let (a_ledger, b_ledger) = (Ledger::new(alloc), Ledger::new(alloc));
    let (mut a, mut b) = (runner(&w, &store, &a_held, &a_ledger, tape, cas), runner(&w, &store, &b_held, &b_ledger, tape, cas));
    for _ in 0..1_000_000 {
        // Whose turn is a choice only while both are running; calm runs the first to its end,
        // then the second.
        match (a.done.is_some(), b.done.is_some()) {
            (true, true) => break,
            (false, true) => a.tick(),
            (true, false) => b.tick(),
            (false, false) => {
                if tape.coin("the second pusher's turn") {
                    b.tick();
                } else {
                    a.tick();
                }
            }
        }
    }
    let (Some(a_out), Some(b_out)) = (a.done.take(), b.done.take()) else { return Err(String::from_str_in("two pushers did not end", alloc)) };
    for (who, it) in [("the first", &a), ("the second", &b)] {
        let checks = it.ledger.checks();
        if checks.twice != 0 {
            return Err(format_in!(alloc, "{who} pusher checked one object twice: {checks:?}"));
        }
        if checks.digests == 0 {
            return Err(format_in!(alloc, "{who} pusher's checks were not counted as its own: {checks:?}"));
        }
    }
    let mut committed = copied(&base_recs, alloc);
    let mut maybe = none(alloc);
    for (out, recs) in [(&a_out, &a_recs), (&b_out, &b_recs)] {
        let into = match out {
            // Without compare-and-swap a root read back as ours can still be overwritten by a
            // slower pusher after: only readability and nothing-unpushed are promised then.
            Ok(_) if cas => &mut committed,
            Ok(_) => &mut maybe,
            Err(Failure::LostRace { .. } | Failure::Contended { .. }) => &mut maybe,
            Err(other) => return Err(format_in!(alloc, "a pusher failed: {other}")),
        };
        for (key, (tag, payload)) in recs.iter() {
            into.insert(*key, (*tag, Vec::from_slice_in(payload, alloc)));
        }
    }
    oracle(&w, &store, Namespace::PUBLIC, &committed, &maybe)
}

/// The invariant: with compare-and-swap, two pushers at once both land; without it, a pusher
/// whose root lost says so (never success with its run unindexed).
#[test]
fn two_pushers_at_once_both_land_or_say_they_lost() {
    let alloc = alloc();
    blaze_sim::check(Config::cases(32), |tape| -> Result<(), Broken<Text<'_>>> {
        two_pushers(tape, true, alloc).map_err(|it| Broken::Oracle(format_in!(alloc, "with compare-and-swap: {it}")))?;
        two_pushers(tape, false, alloc).map_err(|it| Broken::Oracle(format_in!(alloc, "without: {it}")))
    });
}

#[test]
fn the_oracle_catches_a_root_put_without_its_compare_and_swap() {
    // The unconditional root put shows as a lost write or an unreadable bucket, by the oracle,
    // or as a pusher failing: any error of `two_pushers` is the plant seen, as before the port.
    blaze_sim::control(Config::cases(32), Plant::None, Plant::IgnoreCas, "", |tape, plant| {
        planted(plant, || two_pushers(tape, true, alloc())).map_err(broke)
    });
}

// ---- forgeries ----

fn pushed_world<'a>(seed: u64, alloc: Alloc<'a>) -> (World, Shared<'a>, Records<'a>) {
    let w = World::new(1);
    let recs = records(&Tape::seeded(seed), 50, alloc);
    let store = fake::shared(alloc);
    push_clean(&w, &store, Namespace::PUBLIC, &segments_of(Namespace::PUBLIC, &recs, 12, alloc));
    (w, store, recs)
}

/// No unverified byte is used: a pull is refused, or answers exactly what was pushed.
fn uses_only_verified<'a>(w: &World, store: &Shared<'a>, namespace: Namespace, pushed: &Records<'_>, asked: &[[u8; 32]]) -> Result<Option<Text<'a>>, Text<'a>> {
    let alloc = store.borrow().alloc();
    match pull_all(w, store, namespace, asked) {
        Err(why) => Ok(Some(why)),
        Ok(got) => {
            for (key, value) in got.iter() {
                if pushed.get(key) != Some(value) {
                    return Err(format_in!(alloc, "key {}: a forged record was used", hex(&ContentId(*key))));
                }
            }
            Ok(None)
        }
    }
}

fn keys_of<'a>(recs: &Records<'_>, alloc: Alloc<'a>) -> Vec<[u8; 32], Alloc<'a>> {
    recs.keys().copied().collect_in(alloc)
}

/// The invariant: a byte flipped anywhere in any object a pull reads is refused.
#[test]
fn a_flipped_byte_in_any_object_is_refused() {
    let alloc = alloc();
    let (w, store, recs) = pushed_world(3, alloc);
    let keys = keys_of(&recs, alloc);
    let names: Vec<Text<'_>, Alloc<'_>> = store.borrow().objects.keys().cloned().collect_in(alloc);
    let tape = Tape::seeded(11);
    for name in names.iter() {
        let forged = fake::fork(&store);
        {
            let mut it = forged.borrow_mut();
            let bytes = &mut it.objects.get_mut(name.as_str()).expect("listed").bytes;
            let at = tape.index(bytes.len(), "flipped byte");
            bytes[at] ^= 1 << tape.below(8, "flipped bit");
        }
        match uses_only_verified(&w, &forged, Namespace::PUBLIC, &recs, &keys) {
            Ok(Some(_)) => {}
            Ok(None) => panic!("{name}: a flipped byte was not refused"),
            Err(why) => panic!("{name}: {why}"),
        }
    }
}

#[test]
fn the_oracle_catches_a_segment_taken_without_its_digest() {
    let alloc = alloc();
    let (w, store, recs) = pushed_world(4, alloc);
    let keys = keys_of(&recs, alloc);
    let name = store.borrow().objects.keys().find(|it| it.contains("/segments/") && !it.ends_with(".statement")).cloned().expect("a segment");
    {
        let mut it = store.borrow_mut();
        let bytes = &mut it.objects.get_mut(name.as_str()).expect("found").bytes;
        // Change the payload and repair its CRC. Only the signed digest catches this.
        let index = usize::try_from(plain::check_segment(bytes).expect("original segment").index_at).expect("index inside input");
        let mut entry = plain::Entry::decode(&bytes[index..]).expect("first entry");
        bytes[HEADER] ^= 0x80;
        entry.crc = plain::record_crc(&entry.key, entry.tag, &bytes[HEADER..HEADER + crate::index(entry.len)]);
        bytes[index..index + ENTRY].copy_from_slice(&entry.encode_array());
    }
    assert!(uses_only_verified(&w, &store, Namespace::PUBLIC, &recs, &keys).expect("refused without the plant").is_some());
    assert!(planted(Plant::SkipSegmentDigest, || uses_only_verified(&w, &store, Namespace::PUBLIC, &recs, &keys)).is_err(), "the planted unchecked digest went unseen");
}

#[test]
fn a_valid_segment_digest_cannot_hide_an_invalid_record_crc() {
    let alloc = alloc();
    let mut bytes = segment::make(Namespace::PUBLIC, &[(rref(1, 2), b"payload")], alloc).expect("one record");
    bytes[HEADER] ^= 1;
    let end = bytes.len() - 32;
    let digest = ContentId::of(plain::SEGMENT_DIGEST, &bytes[..end]);
    bytes[end..].copy_from_slice(&digest.0);
    plain::check_segment(&bytes).expect("digest repaired");
    assert!(matches!(segment::read(&bytes, alloc, &Ledger::new(alloc)), Err(StoreError::Layout { what: "record CRC-32C mismatch", .. })));
}

/// Another world's push, its objects copied into `store` (its key list left out), each
/// signed object then claiming `claim` as its signer when given.
fn forge_from(other: &World, store: &Shared<'_>, recs: &Records<'_>, claim: Option<&PublicKey>) {
    let alloc = store.borrow().alloc();
    let theirs = fake::shared(alloc);
    push_clean(other, &theirs, Namespace::PUBLIC, &segments_of(Namespace::PUBLIC, recs, 12, alloc));
    let mut ours = store.borrow_mut();
    for (name, mut object) in theirs.borrow().objects.clone() {
        if name.contains("/keys/") {
            continue;
        }
        if let Some(claim) = claim {
            let len = object.bytes.len();
            if name.ends_with(".statement") {
                object.bytes[104..136].copy_from_slice(&claim.0);
            } else if name.contains("/roots/") {
                object.bytes[len - 96..len - 64].copy_from_slice(&claim.0);
            }
        }
        ours.objects.insert(name, object);
    }
}

fn changed<'a>(recs: &Records<'_>, alloc: Alloc<'a>) -> Records<'a> {
    let mut out = BTreeMap::new_in(alloc);
    for (key, (tag, payload)) in recs.iter() {
        out.insert(*key, (*tag, payload.iter().map(|b| b ^ 0x55).collect_in(alloc)));
    }
    out
}

/// The invariant: objects signed by a key no anchor listed are refused.
#[test]
fn an_unknown_signer_is_refused() {
    let alloc = alloc();
    let (w, store, recs) = pushed_world(5, alloc);
    forge_from(&World::new(9), &store, &changed(&recs, alloc), None);
    let keys = keys_of(&recs, alloc);
    let why = uses_only_verified(&w, &store, Namespace::PUBLIC, &recs, &keys).expect("not used").expect("refused");
    assert!(why.contains("not trusted") || why.contains("signer"), "refused for another reason: {why}");
}

/// The invariant: objects naming a trusted signer but not signed by it are refused; the
/// planted unchecked signature is caught.
#[test]
fn a_signature_not_by_its_named_signer_is_refused() {
    let alloc = alloc();
    let (w, store, recs) = pushed_world(6, alloc);
    forge_from(&World::new(9), &store, &changed(&recs, alloc), Some(&w.builder.public()));
    let keys = keys_of(&recs, alloc);
    let why = uses_only_verified(&w, &store, Namespace::PUBLIC, &recs, &keys).expect("not used").expect("refused");
    assert!(why.contains("signature"), "refused for another reason: {why}");
    assert!(planted(Plant::SkipSignature, || uses_only_verified(&w, &store, Namespace::PUBLIC, &recs, &keys)).is_err(), "the planted unchecked signature went unseen");
}

/// The invariant: an organisation's objects moved under public are refused, though one builder
/// signs for both; the planted unchecked namespace is caught.
#[test]
fn an_organisations_objects_moved_to_public_are_refused() {
    let alloc = alloc();
    let (w, store, public_recs) = pushed_world(7, alloc);
    let private = records(&Tape::seeded(77), 30, alloc);
    let theirs = fake::shared(alloc);
    push_clean(&w, &theirs, org(), &segments_of(org(), &private, 10, alloc));
    let prefix = name::space(org()).expect("an organisation's namespace");
    for (name, object) in theirs.borrow().objects.clone() {
        if name.contains("/keys/") {
            continue;
        }
        let moved = format_in!(alloc, "public{}", name.strip_prefix(prefix.as_str()).expect("under the organisation"));
        store.borrow_mut().objects.insert(moved, object);
    }
    let keys = keys_of(&private, alloc);
    let why = uses_only_verified(&w, &store, Namespace::PUBLIC, &public_recs, &keys).expect("not used").expect("refused");
    assert!(why.contains("namespace"), "refused for another reason: {why}");
    assert!(planted(Plant::SkipNamespace, || uses_only_verified(&w, &store, Namespace::PUBLIC, &public_recs, &keys)).is_err(), "the planted unchecked namespace went unseen");
}

/// The invariant: a segment of an organisation's namespace is never pushed to public; the
/// planted privacy hole is caught by the oracle's scan of the bucket.
#[test]
fn a_private_segment_is_never_pushed_to_public() {
    let alloc = alloc();
    let w = World::new(1);
    let private = records(&Tape::seeded(8), 20, alloc);
    let segs = segments_of(org(), &private, 10, alloc);
    let store = fake::shared(alloc);
    let ledger = Ledger::new(alloc);
    let key_list = w.key_list(Namespace::PUBLIC, alloc);
    let segments = slices(&segs, alloc);
    let refused = Push::new(plan(&w, Namespace::PUBLIC, &key_list, &segments, &[], true, &ledger, alloc)).err().expect("refused");
    assert!(matches!(refused, Failure::Refused(ref it) if matches!(it.why, Why::Private { .. })), "{refused}");
    assert_eq!(store.borrow().requests, 0);
    planted(Plant::SkipPrivacy, || push_with(&w, &store, Namespace::PUBLIC, &segs, &Tape::seeded(1), Faults::default(), true)).expect("pushed with the plant");
    assert!(oracle(&w, &store, Namespace::PUBLIC, &none(alloc), &none(alloc)).is_err(), "the planted privacy hole went unseen");
}

#[test]
fn the_fast_tier_never_goes_to_public() {
    let alloc = alloc();
    let w = World::new(1);
    let segs = segments_of(Namespace::PUBLIC, &records(&Tape::seeded(9), 4, alloc), 4, alloc);
    let ledger = Ledger::new(alloc);
    let key_list = w.key_list(Namespace::PUBLIC, alloc);
    let segments = slices(&segs, alloc);
    let mut it = plan(&w, Namespace::PUBLIC, &key_list, &segments, &[], true, &ledger, alloc);
    it.tier = Tier::Fast;
    let refused = Push::new(it).err().expect("refused");
    assert!(matches!(refused, Failure::Refused(ref it) if it.why == Why::Tier), "{refused}");
}

/// The invariant: a second builder's different value under a key already in the bucket is
/// refused before its root moves, naming the key.
#[test]
fn a_different_value_under_a_pushed_key_is_refused() {
    let alloc = alloc();
    let (w, store, recs) = pushed_world(10, alloc);
    let mut first = none(alloc);
    for (key, (tag, payload)) in recs.iter().take(5) {
        first.insert(*key, (*tag, Vec::from_slice_in(payload, alloc)));
    }
    let segs = segments_of(Namespace::PUBLIC, &changed(&first, alloc), 5, alloc);
    let out = push_with(&w, &store, Namespace::PUBLIC, &segs, &Tape::seeded(1), Faults::default(), true);
    assert!(matches!(out, Err(Failure::Refused(ref it)) if matches!(it.why, Why::NotDeterministic { .. }) && it.key.is_some()), "{out:?}");
    oracle(&w, &store, Namespace::PUBLIC, &recs, &none(alloc)).expect("the bucket as it was");
}

/// A segment of one record: header, a 16-byte payload, index, footer.
fn one_record_segment() -> SegmentRef {
    SegmentRef::new(SegmentId(ContentId([2; 32])), crate::wide(HEADER + 16 + ENTRY + FOOTER), crate::wide(HEADER + 16), 1).expect("a segment's shape")
}

/// The invariant: an index entry places its payload inside its segment's payloads. One that
/// does not cannot be made, and a shard naming one (written by hand) is refused.
#[test]
fn an_index_entry_outside_its_segment_is_refused() {
    let alloc = alloc();
    let ledger = Ledger::new(alloc);
    let segment = one_record_segment();
    assert_eq!(Entry::new([3; 32], ContentId([1; 32]), segment, crate::wide(HEADER), 32), Err(Why::OutsideSegment));
    assert_eq!(Entry::new([3; 32], ContentId([1; 32]), segment, crate::wide(HEADER) - 1, 1), Err(Why::OutsideSegment));
    let inside = Entry::new([3; 32], ContentId([1; 32]), segment, crate::wide(HEADER), 16).expect("inside");
    assert!(shard::encode(Namespace::PUBLIC, 1, &[], alloc).map(|(_, bytes)| blaze_own::DropWith::drop_with(bytes, alloc)).is_err());
    assert!(shard::encode(Namespace::PUBLIC, 1, &[inside, inside], alloc).map(|(_, bytes)| blaze_own::DropWith::drop_with(bytes, alloc)).is_err());
    let (digest, bytes) = shard::encode(Namespace::PUBLIC, 1, &[inside], alloc).expect("valid shard");
    let bytes = blaze_own::LinearGuard::new(bytes, |v| blaze_own::DropWith::drop_with(v, alloc));
    let shard_ref = ShardRef { first: inside.key, digest, count: 1 };
    let mut cache = Cache::new(alloc);
    let entries = shard::decode_whole("a shard", &bytes, &shard_ref, Namespace::PUBLIC, &mut cache, alloc, &ledger).expect("inside");
    let entries = blaze_own::LinearGuard::new(entries, |v| blaze_own::DropWith::drop_with(v, alloc));
    assert_eq!(entries.as_slice(), &[inside]);
    let changed = ShardRef { first: [4; 32], ..shard_ref };
    assert!(shard::decode_whole("a shard", &bytes, &changed, Namespace::PUBLIC, &mut cache, alloc, &ledger).map(|entries| blaze_own::DropWith::drop_with(entries, alloc)).is_err());
    assert!(shard::decode_whole("a shard", &bytes, &shard_ref, org(), &mut cache, alloc, &ledger).map(|entries| blaze_own::DropWith::drop_with(entries, alloc)).is_err());
    let empty = ShardRef { count: 0, ..shard_ref };
    assert!(shard::decode_whole("a shard", &bytes[..shard::shard_len(0)], &empty, Namespace::PUBLIC, &mut cache, alloc, &ledger).map(|entries| blaze_own::DropWith::drop_with(entries, alloc)).is_err());
    assert!(cache.head(&shard_ref, Namespace::PUBLIC, Some(2)).is_none());
    assert!(shard::decode_whole_for("a shard", &bytes, &shard_ref, Namespace::PUBLIC, Some(2), &mut cache, alloc, &ledger).map(|entries| blaze_own::DropWith::drop_with(entries, alloc)).is_err());
    let head = cache.head(&shard_ref, Namespace::PUBLIC, Some(1)).expect("cached head");
    assert!(shard::decode_block("a shard", head, usize::MAX, &[], alloc, &ledger).map(|entries| blaze_own::DropWith::drop_with(entries, alloc)).is_err());
}

/// The invariant: every limited field is limited by its type, so nothing past a limit can be
/// built, and so nothing built is refused by its own decoder (the failing bundle round trip of
/// round 1: a length of 4 GiB + 1 encoded, then refused). The segment's length and reference
/// are the shared ones (blaze-keyed's store), held to the same bounds.
#[test]
fn nothing_past_a_limit_can_be_built() {
    let alloc = alloc();
    assert_eq!(SegmentLen::MOST, SEGMENT_MOST);
    assert_eq!(SegmentLen::new(SEGMENT_MOST + 1), Err(WireError::SegmentLen { len: SEGMENT_MOST + 1 }));
    assert_eq!(SegmentLen::new(SEGMENT_MOST).map(SegmentLen::get), Ok(SEGMENT_MOST));
    assert!(SegmentLen::new(SegmentLen::LEAST - 1).is_err());
    let zero = SegmentId(ContentId([0; 32]));
    // The minimal case of round 1's property failure: every field zero, or the length one past the limit.
    assert!(SegmentRef::new(zero, 0, 0, 0).is_err());
    assert!(SegmentRef::new(zero, SEGMENT_MOST + 1, SEGMENT_MOST + 1 - crate::wide(ENTRY + FOOTER), 1).is_err());
    // An index not aligned, or inside the header, or not ending at the footer.
    let len = crate::wide(HEADER + 16 + ENTRY + FOOTER);
    assert!(matches!(SegmentRef::new(zero, len + 1, crate::wide(HEADER + 17), 1), Err(WireError::Index { .. })));
    assert!(SegmentRef::new(zero, len, crate::wide(HEADER + 16), 2).is_err());
    assert!(SegmentRef::new(zero, crate::wide(HEADER - 16 + ENTRY + FOOTER), crate::wide(HEADER - 16), 1).is_err());
    // A reference's row is refused on decode by the same constructor: one past the limit.
    let mut row = one_record_segment().encode();
    row[32..40].copy_from_slice(&(SEGMENT_MOST + 1).to_le_bytes());
    assert!(SegmentRef::decode(&row).is_err());
    assert_eq!(Bounded::<u8, 2, Alloc<'_>>::new(vec_in![alloc; 1, 2, 3]), Err(Why::TooMany { count: 3, most: 2 }));
    assert_eq!(Bounded::<u8, 2, Alloc<'_>>::new(vec_in![alloc; 1, 2]).map(|it| it.len()), Ok(2));
    assert!(Bounded::<SegmentRef, { bundle::SEGMENTS_MOST }, Alloc<'_>>::new(vec_in![alloc; one_record_segment(); bundle::SEGMENTS_MOST + 1]).is_err());
    let no_key = KeyEntry { key: PublicKey([0; 32]), roles: Roles(0), revoked: false, from: 0, until: 0 };
    assert!(Bounded::<KeyEntry, { trust::KEYS_MOST }, Alloc<'_>>::new(vec_in![alloc; no_key; trust::KEYS_MOST + 1]).is_err());
    let shard = |first: u8| ShardRef { first: [first; 32], digest: ContentId([1; 32]), count: 1 };
    assert!(Run::new(1, &[], alloc).is_err());
    assert!(Run::new(1, &[shard(2), shard(1)], alloc).is_err());
    assert!(Run::new(1, &[ShardRef { count: 0, ..shard(1) }], alloc).is_err());
    let too_many: Vec<ShardRef, Alloc<'_>> = (0..=shard::SHARDS_MOST)
        .map(|i| ShardRef {
            first: {
                let mut it = [0; 32];
                it[..8].copy_from_slice(&crate::wide(i).to_be_bytes());
                it
            },
            ..shard(0)
        })
        .collect_in(alloc);
    assert!(Run::new(1, &too_many, alloc).is_err());
    let run = Run::new(1, &[shard(1)], alloc).expect("a run");
    assert!(Bounded::<Run<'_>, { shard::RUNS_MOST }, Alloc<'_>>::new(vec_in![alloc; run; shard::RUNS_MOST + 1]).is_err());
    let too_many_inputs = Bounded::<RecordRef, { exec::INPUTS_MOST }, Alloc<'_>>::new(vec_in![alloc; rref(1, 0); exec::INPUTS_MOST + 1]);
    assert!(too_many_inputs.is_err());
    // A batch past its count. (Past its bytes takes 1.9 million inputs, 70 MB held: not run.)
    let empty = Sent { made: rref(2, 0), inputs: Bounded::empty(alloc) };
    assert_eq!(Batch::new(Namespace::PUBLIC, ContentId([0; 32]), core::iter::repeat(empty).take(exec::ACTIONS_MOST + 1), alloc), Err(ExecRefused::TooManyActions));
}

#[test]
fn an_oversized_object_is_refused_before_it_is_read() {
    let alloc = alloc();
    let (w, store, recs) = pushed_world(12, alloc);
    let root = name::root(Namespace::PUBLIC, &w.toolchain, "main").expect("a root name");
    store.borrow_mut().objects.get_mut(root.as_str()).expect("pushed").bytes = vec_in![alloc; 0; usize::try_from(shard::ROOT_MOST).expect("bounded root") + 1];
    let keys = keys_of(&recs, alloc);
    assert!(uses_only_verified(&w, &store, Namespace::PUBLIC, &recs, &keys).expect("not used").is_some());
}

#[test]
fn a_name_that_could_escape_its_directory_is_refused() {
    let long = [b'x'; 65];
    let long = core::str::from_utf8(&long).expect("ASCII");
    for bad in ["..", ".", "../x", "a/b", "a\\b", "", ".hidden", "A", "a b", "a%2f", long] {
        assert!(name::part("a name", bad).is_err(), "{bad:?} taken");
        assert!(Toolchain::new(bad).is_err(), "toolchain {bad:?} taken");
        assert!(BundleId::new(TOOLCHAIN, bad, "std").is_err(), "target {bad:?} taken");
    }
    assert!(name::namespace_named("local").is_err());
    for bad in ["/x", "../x", "x/../y", "x\\y", "C:/keys", "//host/x", "a\0b", ".Git/config", "a/.BGIT/x", "a.", "con.txt", "Lpt1", "COM¹", "LPT²", "LPT³.txt"] {
        assert!(!name::valid_relative(bad), "{bad:?}");
    }
    assert!(name::valid_relative("cache/keys.bin"));
    assert!(name::space(Namespace::LOCAL).is_err());
    assert!(name::is_under("public/t/x", Namespace::PUBLIC) && !name::is_under("publicx/t", Namespace::PUBLIC));
    for bad in ["public/../x", "public//x", "public/%2e%2e/x", "public/x\0", "public/a\\b"] {
        assert!(!name::is_under(bad, Namespace::PUBLIC));
    }
    for bad in ["https://x?y", "https://x#y", "https://x\r\ny", "https://x:0", "https://[invalid]", "https://x//"] {
        assert!(crate::settings::parse_origin(bad).is_none(), "{bad:?}");
    }
}

#[test]
fn only_current_unambiguous_authority_can_verify_a_segment() {
    let alloc = alloc();
    let ledger = Ledger::new(alloc);
    let w = World::new(1);
    let ns = Namespace::PUBLIC;
    let mut trusted = w.trusted(alloc);
    let bytes = w.key_list(ns, alloc);
    assert!(trusted.take_named_list("keys", ns, 2, &bytes, &ledger).is_err());
    assert!(trusted.list(ns).is_none());
    let key = KeyEntry { key: w.builder.public(), roles: Roles::BUILD, revoked: false, from: 0, until: u64::MAX };
    let keys = Bounded::new(vec_in![alloc; key, KeyEntry { revoked: true, ..key }]).expect("two entries");
    let duplicate = KeyList { namespace: ns, serial: 1, issued: 0, keys }.encode(&w.anchor, alloc);
    assert!(trusted.take_list("keys", ns, &duplicate, &ledger).is_err());
    trusted.take_list("keys", ns, &bytes, &ledger).expect("original authority");
    let segment = one_record_segment();
    let statement = signed_statement(&w, ns, &segment);
    let mut wrong = Statement { records: 0, ..statement };
    w.builder.sign_statement(&mut wrong);
    assert!(trusted.verifier(ns, &ledger).verify(&wrong, &segment).is_err());
    let mut fast = Statement { tier: Tier::Fast, ..statement };
    w.builder.sign_statement(&mut fast);
    assert!(trusted.verifier(ns, &ledger).verify(&fast, &segment).is_err());
    assert_eq!(trusted.verifier(ns, &ledger).verify(&statement, &segment), Ok(()));
    trusted.anchor(ns, &[]);
    assert!(trusted.verifier(ns, &ledger).verify(&statement, &segment).is_err());
    trusted.anchor(ns, &[w.anchor.public()]);
    trusted.take_list("keys", ns, &bytes, &ledger).expect("restored authority");
    trusted.saw(ns, 2).expect("remember serial");
    assert!(trusted.verifier(ns, &ledger).verify(&statement, &segment).is_err());
}

#[test]
fn a_push_must_match_the_published_key_list_before_writing_segments() {
    let alloc = alloc();
    let ns = Namespace::PUBLIC;
    let store = fake::shared(alloc);
    let mut w = World::new(1);
    push_clean(&w, &store, ns, &[]);
    push_clean(&w, &store, ns, &[]);
    assert_eq!(store.borrow().objects.len(), 1);

    // Same anchor and serial, different validly signed builder list.
    w.builder = Signer::from_seed(&[3; 32]);
    let tape = Tape::seeded(7);
    let segs = segments_of(ns, &records(&tape, 8, alloc), 8, alloc);
    let out = push_with(&w, &store, ns, &segs, &tape, Faults::default(), true);
    assert!(matches!(out, Err(Failure::Refused(ref it)) if matches!(it.why, Why::Malformed("conflicting key lists under one serial"))));
    assert_eq!(store.borrow().objects.len(), 1);
}

#[test]
fn a_stale_key_list_is_refused() {
    let alloc = alloc();
    let ledger = Ledger::new(alloc);
    let w = World::new(1);
    let mut trusted = w.trusted(alloc);
    trusted.saw(Namespace::PUBLIC, 2).expect("remember serial");
    let refused = trusted.take_list("keys", Namespace::PUBLIC, &w.key_list(Namespace::PUBLIC, alloc), &ledger).expect_err("stale");
    assert!(matches!(refused.why, Why::StaleKeyList { serial: 1, seen: 2 }));
}

// ---- bundles and the store's seam ----

/// The invariant: a bundle pulled ahead is every segment it names, each checked once, equal
/// to what was pushed; the store's seam serves those bytes and statements unchanged.
#[test]
fn rlnc_iblt_bundle_is_pulled_whole_and_checked_once() {
    let alloc = alloc();
    let w = World::new(1);
    let recs = records(&Tape::seeded(13), 60, alloc);
    let segs = segments_of(Namespace::PUBLIC, &recs, 15, alloc);
    let id = BundleId::new(TOOLCHAIN, "aarch64-apple-darwin", "std").expect("a bundle id");
    let store = fake::shared(alloc);

    let pusher = Ledger::new(alloc);
    let digests: Vec<SegmentId, Alloc<'_>> = segs.iter().map(|it| segment::read(it, alloc, &pusher).expect("a segment").segment.digest()).collect_in(alloc);
    let key_list = w.key_list(Namespace::PUBLIC, alloc);
    let segments = slices(&segs, alloc);
    // A copy pushed: `id` itself names the bundle in both pulls below.
    let bundles = [BundleOut { id: id.clone(), segments: &digests }];
    pusher.reset();
    let mut machine = Push::new(plan(&w, Namespace::PUBLIC, &key_list, &segments, &bundles, true, &pusher, alloc)).expect("a plan");
    drive(&mut machine, &mut Fake::new(&store, &Tape::seeded(1), Faults::default()), &mut |()| Ok(()), alloc).expect("pushed");

    let ledger = Ledger::new(alloc);
    let mut bucket = Fake::new(&store, &Tape::seeded(2), Faults::default());
    let mut remote = Remote::new(&mut bucket, "main", w.trusted(alloc), &ledger, alloc);
    let mut got = none(alloc);
    let bundle = remote
        .bundle(Namespace::PUBLIC, &id, &mut |proven| {
            for rec in proven.records() {
                got.insert(rec.key, (rec.tag, Vec::from_slice_in(proven.payload(rec).expect("verified record"), alloc)));
            }
            Ok(())
        })
        .expect("pulled");
    assert_eq!(bundle.segments.len(), segs.len());
    assert_eq!(got, recs);
    assert_eq!(ledger.checks().twice, 0, "{:?}", ledger.checks());
    let requests = remote.report.counts.requests;
    // A manifest, the key list, then a segment and a statement each.
    assert_eq!(requests, 2 + 2 * crate::wide(segs.len()), "{requests} requests");

    let ledger = Ledger::new(alloc);
    let mut bucket = Fake::new(&store, &Tape::seeded(3), Faults::default());
    let mut remote = Remote::new(&mut bucket, "main", w.trusted(alloc), &ledger, alloc);
    let ahead = remote.bundle_ahead(Namespace::PUBLIC, &id).expect("ahead");
    let wanted: &[SegmentRef] = &ahead.segments;
    let before = bucket_requests(&remote);
    let warm = remote.bundle_ahead(Namespace::PUBLIC, &id).expect("warm bundle");
    assert_eq!(&*warm.segments, wanted);
    let metrics = remote.reconciliation_metrics().expect("the warm pull reconciled the held segments");
    assert_eq!(metrics.symbols_exchanged, 1);
    assert_eq!(metrics.local_only_count, 0);
    assert_eq!(metrics.remote_only_count, 0);
    // The warm pull requests only the manifest and the first sketch frame.
    assert_eq!(bucket_requests(&remote) - before, 2);

    let manifest = id.object(Namespace::PUBLIC).expect("bundle name");
    let sketch = {
        let store = store.borrow();
        let signed = &store.objects.get(manifest.as_str()).expect("published manifest").bytes;
        let digest = bundle::sketch_id(signed);
        name::bundle_sketch(Namespace::PUBLIC, &id.toolchain, &digest).expect("sketch name")
    };
    let flip_sketch_byte = || {
        store.borrow_mut().objects.get_mut(sketch.as_str()).expect("published sketch").bytes[0] ^= 1;
    };
    flip_sketch_byte();
    let before = bucket_requests(&remote);
    let recovered = remote.bundle_ahead(Namespace::PUBLIC, &id).expect("repair an erased systematic packet");
    assert_eq!(&*recovered.segments, wanted);
    assert_eq!(bucket_requests(&remote) - before, 2);
    assert_eq!(remote.reconciliation_metrics().expect("reconciled after repair").symbols_exchanged, 1);

    let repair_checksum = crate::bundle_sketch::frame_len(1).expect("first coded frame") - 1;
    let flip_repair_byte = || {
        store.borrow_mut().objects.get_mut(sketch.as_str()).expect("published sketch").bytes[repair_checksum] ^= 1;
    };
    flip_repair_byte();
    let before = bucket_requests(&remote);
    assert!(matches!(remote.bundle_ahead(Namespace::PUBLIC, &id), Err(Failure::Refused(_))));
    assert_eq!(bucket_requests(&remote) - before, 2);
    assert!(remote.reconciliation_metrics().is_none());
    flip_repair_byte();
    flip_sketch_byte();

    let first = wanted[0];
    let mut consumed = vec_in![alloc; 0u8; usize::try_from(first.size()).expect("small test segment")];
    remote.fetch_into(&first, 0..first.size(), &mut consumed).expect("consume one held segment");
    assert_eq!(consumed.as_slice(), segs[0].as_slice());

    // A forged frame with a valid checksum claims equality with the remaining held segments.
    // The signed manifest still requires the segment we just consumed.
    let remaining: Vec<[u8; 32], Alloc<'_>> = wanted[1..]
        .iter()
        .map(|it| {
            let digest = it.digest().0;
            digest.0
        })
        .collect_in(alloc);
    let mut encoder = blaze_cas::iblt::Encoder::new(&remaining, alloc).expect("held segment encoder");
    let fabricated = encoder.next_symbol().expect("first symbol");
    let mut batch = Vec::new_in(alloc);
    blaze_cas::iblt::encode_batch(&[fabricated], &mut batch).expect("well-formed forged IBLT batch");
    let mut frame = blaze_own::LinearGuard::new(blaze_own::cap::Vec::<u8>::new(), |v| {
        with alloc = alloc { v.free() }
    });
    crate::bundle_sketch::encode_frame(&batch, |chunk| with alloc = alloc { frame.try_extend_from_slice(chunk) })
        .expect("well-formed forged RLNC frame");
    let original = {
        let mut store = store.borrow_mut();
        let bytes = &mut store.objects.get_mut(sketch.as_str()).expect("published sketch").bytes;
        let saved = Vec::from_slice_in(&bytes[..frame.len()], alloc);
        bytes[..frame.len()].copy_from_slice(&frame);
        saved
    };
    let before = bucket_requests(&remote);
    assert!(matches!(remote.bundle_ahead(Namespace::PUBLIC, &id), Err(Failure::Refused(_))));
    assert_eq!(bucket_requests(&remote) - before, 2);
    assert!(remote.reconciliation_metrics().is_none());
    store.borrow_mut().objects.get_mut(sketch.as_str()).expect("published sketch").bytes[..original.len()].copy_from_slice(&original);

    let before = bucket_requests(&remote);
    let warm = remote.bundle_ahead(Namespace::PUBLIC, &id).expect("warm bundle missing one segment");
    assert_eq!(&*warm.segments, wanted);
    let metrics = remote.reconciliation_metrics().expect("the warm pull reconciled the held segments");
    assert_eq!(metrics.symbols_exchanged, 1);
    assert_eq!(metrics.local_only_count, 0);
    assert_eq!(metrics.remote_only_count, 1);
    // The missing segment and its statement add two requests to the warm pull.
    assert_eq!(bucket_requests(&remote) - before, 4);

    let trusted = remote.trusted().clone();
    let verifier = trusted.verifier(Namespace::PUBLIC, &ledger);
    for (it, bytes) in wanted.iter().zip(segs.iter()) {
        let statement = remote.statement(it).expect("held");
        verifier.verify(&statement, it).expect("trusted");
        let mut out = vec_in![alloc; 0u8; usize::try_from(it.size()).expect("small test segment")];
        remote.fetch_into(it, 0..it.size(), &mut out).expect("held");
        assert_eq!(out.as_slice(), bytes.as_slice());
    }
    // Held bytes are let go once read whole: the same segment again is a ranged GET.
    let before = bucket_requests(&remote);
    let mut head = vec_in![alloc; 0u8; HEADER];
    remote.fetch_into(&first, 0..crate::wide(HEADER), &mut head).expect("a ranged read");
    assert_eq!(head.as_slice(), &segs[0][..HEADER]);
    assert_eq!(bucket_requests(&remote), before + 1);

    // A new pull command starts with no prefetched bytes and an inventory from its CAS.
    let mut have = BTreeMap::new_in(alloc);
    for it in &wanted[1..] {
        have.insert(it.digest(), *it);
    }
    let mut bucket = Fake::new(&store, &Tape::seeded(4), Faults::default());
    let mut remote = Remote::new(&mut bucket, "main", w.trusted(alloc), &ledger, alloc);
    let (_, missing) = remote.bundle_missing(Namespace::PUBLIC, &id, &have).expect("pull from CAS inventory");
    assert_eq!(missing.as_slice(), &[first]);
    assert_eq!(remote.reconciliation_metrics().expect("sketch decoded").symbols_exchanged, 1);
    // A manifest, key list, sketch frame, and the missing segment and its statement.
    assert_eq!(bucket_requests(&remote), 5);
}

fn bucket_requests(remote: &Remote<'_, '_>) -> u64 {
    remote.report.counts.requests
}

/// A temporary directory of this test process: std's (the test's own files, a driver's work).
fn temp_dir(label: &str) -> std::path::PathBuf {
    let mut name = blaze_own::FixedString::<64>::new();
    core::fmt::Write::write_fmt(&mut name, format_args!("blaze-remote-{label}-{}", std::process::id())).expect("a short name");
    std::env::temp_dir().canonicalize().expect("temporary directory").join(name.as_str())
}

/// The seam: a segment as this crate hands it on, with its statement as a push signs it, is one
/// the store's own directory source takes, under the id this crate's reference names.
#[test]
fn the_store_takes_the_segments_this_crate_hands_on() {
    let alloc = alloc();
    let ledger = Ledger::new(alloc);
    let w = World::new(1);
    let dir = temp_dir("test");
    let recs = records(&Tape::seeded(14), 20, alloc);
    let mut trusted = w.trusted(alloc);
    trusted.take_list("keys", Namespace::PUBLIC, &w.key_list(Namespace::PUBLIC, alloc), &ledger).expect("the world's list");
    for bytes in segments_of(Namespace::PUBLIC, &recs, 7, alloc).iter() {
        let read = segment::read(bytes, alloc, &ledger).expect("ours");
        let statement = signed_statement(&w, Namespace::PUBLIC, &read.segment);
        trusted.verifier(Namespace::PUBLIC, &ledger).verify(&statement, &read.segment).expect("as a push signs it");
        let id = LocalDir::new(&dir).put(bytes, &statement).expect("the store's check");
        assert_eq!(id, read.segment.digest());
        assert_eq!(read.segment.size(), crate::wide(bytes.len()));
    }
    std::fs::remove_dir_all(&dir).expect("the test's directory");
}

/// A statement about `segment` of `namespace`, signed by the world's builder, as a push makes it.
fn signed_statement(w: &World, namespace: Namespace, segment: &SegmentRef) -> Statement {
    let mut statement = Statement {
        namespace,
        segment: segment.digest(),
        len: segment.segment_len(),
        toolchain: w.toolchain.digest(),
        records: segment.count(),
        tier: Tier::Top,
        issued: 1_000,
        signer: [0; 32],
        signature: [0; 64],
    };
    w.builder.sign_statement(&mut statement);
    statement
}

/// The invariant: a verifier is bound to one namespace. A statement of namespace B, signed by a
/// builder both namespaces trust and naming the segment exactly, is refused by the verifier of
/// namespace A as of another namespace; the verifier of B takes it. The planted unchecked
/// namespace is caught.
#[test]
fn a_verifier_bound_to_one_namespace_refuses_another() {
    let alloc = alloc();
    let ledger = Ledger::new(alloc);
    let w = World::new(1);
    let mut trusted = w.trusted(alloc);
    trusted.take_list("keys", Namespace::PUBLIC, &w.key_list(Namespace::PUBLIC, alloc), &ledger).expect("the world's list");
    trusted.take_list("keys", org(), &w.key_list(org(), alloc), &ledger).expect("the world's list");
    let recs = records(&Tape::seeded(17), 5, alloc);
    let all: Vec<Pair<'_, '_>, Alloc<'_>> = recs.iter().collect_in(alloc);
    let bytes = segment_of(org(), &all, alloc);
    let segment = segment::read(&bytes, alloc, &ledger).expect("ours").segment;
    let statement = signed_statement(&w, org(), &segment);
    ledger.reset();
    assert_eq!(trusted.verifier(org(), &ledger).verify(&statement, &segment), Ok(()));
    ledger.reset();
    assert_eq!(trusted.verifier(Namespace::PUBLIC, &ledger).verify(&statement, &segment), Err(Refused::Namespace { found: org(), wanted: Namespace::PUBLIC }));
    // With the namespace check planted away the same statement passes: that check alone refuses.
    assert!(planted(Plant::SkipNamespace, || trusted.verifier(Namespace::PUBLIC, &ledger).verify(&statement, &segment)).is_ok(), "refused by something other than its namespace");
    // And each field it binds: another segment, length, toolchain, or a flipped signature.
    let other = one_record_segment();
    assert!(matches!(trusted.verifier(org(), &ledger).verify(&statement, &other), Err(Refused::Segment { .. })));
    let mut forged = statement;
    forged.signature[0] ^= 1;
    ledger.reset();
    assert_eq!(trusted.verifier(org(), &ledger).verify(&forged, &segment), Err(Refused::Signature { signer: w.builder.public().0 }));
    let mut stranger = statement;
    World::new(9).builder.sign_statement(&mut stranger);
    assert!(matches!(trusted.verifier(org(), &ledger).verify(&stranger, &segment), Err(Refused::Untrusted { .. })));
}

/// The invariant: a `Source::find` answer is only ever of the namespace asked. Records pushed to
/// an organisation's namespace are found there, and found nowhere (every slot `None`) when the
/// public namespace is asked, though one builder signs both and the keys are the same.
#[test]
fn a_find_never_answers_from_a_namespace_not_asked() {
    let alloc = alloc();
    let w = World::new(1);
    let private = records(&Tape::seeded(18), 30, alloc);
    let store = fake::shared(alloc);
    push_clean(&w, &store, org(), &segments_of(org(), &private, 10, alloc));
    let public = records(&Tape::seeded(19), 10, alloc);
    push_clean(&w, &store, Namespace::PUBLIC, &segments_of(Namespace::PUBLIC, &public, 10, alloc));
    let keys: Vec<RecordRef, Alloc<'_>> = private.iter().map(|(key, (tag, _))| RecordRef { tag: *tag, key: ContentId(*key) }).collect_in(alloc);

    let ledger = Ledger::new(alloc);
    let mut bucket = Fake::new(&store, &Tape::seeded(4), Faults::default());
    let mut remote = Remote::new(&mut bucket, "main", w.trusted(alloc), &ledger, alloc);
    let mut found: Vec<Option<Located>, Alloc<'_>> = vec_in![alloc; None; keys.len()];
    remote.find(Namespace::PUBLIC, &keys, &mut found).expect("the public index read");
    assert!(found.iter().all(Option::is_none), "a key of the organisation's namespace answered from public");
    remote.find(org(), &keys, &mut found).expect("the organisation's index read");
    assert!(found.iter().all(Option::is_some), "a key pushed to the organisation's namespace not found there");
    // Every segment found there vouches for itself as the organisation's, and the public
    // verifier refuses its statement: so the store never files it as public.
    let trusted = remote.trusted().clone();
    for it in found.iter().flatten() {
        let statement = remote.statement(&it.segment).expect("its statement");
        assert_eq!(statement.namespace, org());
        assert!(matches!(trusted.verifier(Namespace::PUBLIC, &ledger).verify(&statement, &it.segment), Err(Refused::Namespace { .. })));
    }
    // A slot list of the wrong length is refused, never answered in part.
    assert!(matches!(remote.find(org(), &keys, &mut found[1..]), Err(StoreError::Other { .. })));
}

// ---- local only ----

/// No variable set.
const NO_ENV: EnvView<'static> = EnvView { vars: &[] };

/// One variable of an environment handed in.
fn var<'e>(name: &'e str, value: &'e str) -> (&'e OsStr, &'e OsStr) {
    (OsStr::from_text(name), OsStr::from_text(value))
}

/// A connection that counts each bucket made, every one a client of `store`.
fn counting<'k, 'a>(made: &'k Cell<u32>, store: &'k Shared<'a>, tape: &'k Tape) -> impl FnMut(&Settings<'a>) -> Result<Box<dyn Bucket<'a> + 'k, Alloc<'a>>, Failure<'a>> + 'k {
    move |_| {
        made.set(made.get() + 1);
        let alloc = store.borrow().alloc();
        Ok(Box::new_in(Fake::new(store, tape, Faults::default()), alloc) as Box<dyn Bucket<'a> + 'k, Alloc<'a>>)
    }
}

/// The invariant: with no cache configured, or the cache disabled, no command makes a bucket
/// and nothing is asked of one.
#[test]
fn no_cache_or_a_disabled_one_contacts_nothing() {
    let alloc = alloc();
    let dir = temp_dir("off");
    std::fs::create_dir_all(&dir).expect("a directory");
    let store = fake::shared(alloc);
    let made = Cell::new(0);
    let tape = Tape::seeded(1);
    for disabled in [false, true] {
        if disabled {
            std::fs::write(dir.join(crate::settings::FILE), br#"{"enabled": false, "bucket": {"endpoint": "https://bucket.invalid", "name": "b", "public_url": "https://public.invalid"}}"#).expect("written");
        }
        let settings = Settings::read(&dir, NO_ENV, alloc).expect("read");
        assert!(settings.contacts().is_none());
        assert!(crate::cmd::status(&settings, alloc).contains("nothing leaves this machine"));
        // Both stop before the store opens: its allocator holds no byte, and an empty one
        // refuses any (a run that opened the store would fail here, loudly).
        let arena = blaze_own::Inline::<0>::new();
        let no_store = Erased::new(&arena);
        for words in [&["pull", TOOLCHAIN, "aarch64-apple-darwin", "std"][..], &["push", r#"{"toolchain": "nightly-2026-11-13"}"#]] {
            let mut connect = counting(&made, &store, &tape);
            let connect: Connect<'_, '_, '_> = &mut connect;
            let out = crate::cmd::run(&dir, NO_ENV, words, 0, connect, alloc, no_store.handle());
            assert!(out.is_err_and(|it| format_in!(alloc, "{it}").contains("nothing was contacted")), "{words:?}");
        }
    }
    assert_eq!(made.get(), 0);
    assert_eq!(store.borrow().requests, 0);
    std::fs::remove_dir_all(&dir).expect("the test's directory");
}

/// The hex of the SHA-256 of `label`: a value derived from a constant, never a real secret.
fn derived<'a>(label: &[u8], alloc: Alloc<'a>) -> Text<'a> {
    blaze_hex::encode_in(&blaze_sha256::digest(label), alloc)
}

/// The invariant: on a machine that is not a trusted writer (the store's default settings), a
/// push with every cache setting present sends nothing and makes no bucket: its store holds
/// nothing but namespace local, by construction, and the refusal says `trusted_writer` is off.
/// No real or example secret: each value is derived from a constant label.
#[test]
fn a_push_from_a_machine_that_is_not_a_trusted_writer_sends_nothing() {
    let alloc = alloc();
    let dir = temp_dir("untrusted");
    std::fs::create_dir_all(&dir).expect("a directory");
    let (secret, seed) = (derived(b"blaze-remote push test: not a credential", alloc), derived(b"blaze-remote push test: not a seed", alloc));
    let vars = [
        var("BLAZE_CACHE_ENDPOINT", "https://bucket.invalid"),
        var("BLAZE_CACHE_BUCKET", "b"),
        var("BLAZE_CACHE_ACCESS_KEY_ID", "test-id"),
        var("BLAZE_CACHE_SECRET_ACCESS_KEY", &secret),
        var("BLAZE_CACHE_SIGNING_SEED", &seed),
        var("BLAZE_CACHE_KEY_LIST", "keys"),
    ];
    let env = EnvView { vars: &vars };
    let store = fake::shared(alloc);
    let made = Cell::new(0);
    let tape = Tape::seeded(1);
    // The push opens the local store before it is refused (an empty arena aborted this test on
    // 2026-11-17: an allocation refused inside the open): an arena of the test's own, made here.
    let arena = blaze_own::Inline::<262144>::new();
    let store_alloc = Erased::new(&arena);
    let mut connect = counting(&made, &store, &tape);
    let connect: Connect<'_, '_, '_> = &mut connect;
    let out = crate::cmd::run(&dir, env, &["push", r#"{"toolchain": "nightly-2026-11-13"}"#], 0, connect, alloc, store_alloc.handle());
    let why = format_in!(alloc, "{}", out.expect_err("refused"));
    assert!(why.contains("`trusted_writer` is off") && why.contains("nothing pushed"), "{why}");
    assert!(!why.contains(secret.as_str()) && !why.contains(seed.as_str()), "a secret shown: {why}");
    assert_eq!((made.get(), store.borrow().requests), (0, 0));
    std::fs::remove_dir_all(&dir).expect("the test's directory");
}

#[test]
#[cfg(feature = "bucket")]
fn settings_never_show_a_secret() {
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let mut seed = [0u8; 32];
    Tape::seeded(15).fill(&mut seed, "seed");
    let (seed_hex, secret_hex) = (blaze_hex::encode_in(&seed, alloc), blaze_hex::encode_in(&seed[..16], alloc));
    let vars = [
        var("BLAZE_CACHE_ENDPOINT", "https://bucket.invalid"),
        var("BLAZE_CACHE_BUCKET", "b"),
        var("BLAZE_CACHE_ACCESS_KEY_ID", "id"),
        var("BLAZE_CACHE_SECRET_ACCESS_KEY", &secret_hex),
        var("BLAZE_CACHE_SIGNING_SEED", &seed_hex),
    ];
    let nowhere = std::path::Path::new("/nonexistent/blaze-remote");
    let settings = Settings::read(nowhere, EnvView { vars: &vars }, alloc).expect("read");
    assert_eq!(settings.leaves(), crate::settings::Leaves::Pushes);
    for shown in [format_in!(alloc, "{settings:?}"), crate::cmd::status(&settings, alloc)] {
        assert!(!shown.contains(secret_hex.as_str()) && !shown.contains(seed_hex.as_str()), "a secret shown: {shown}");
    }
    let text = |it: &str| Some(String::from_str_in(it, alloc));
    let access = crate::http::Access { endpoint: text("https://bucket.invalid"), bucket: text("b"), public_url: text("https://public.invalid"), credentials: settings.credentials.clone() };
    let put = Op::Put { name: ObjectName::cut("public/x"), bytes: crate::bucket::Payload::from_slice(&[1], alloc).expect("put body"), cond: crate::bucket::Cond::Absent };
    let signed = crate::http::request(&access, &put, 0, alloc, heap.shared()).expect("signed");
    assert!(signed.0.headers.iter().any(|(k, _)| k == "authorization") && signed.0.headers.iter().all(|(_, v)| !v.contains(secret_hex.as_str())));
    let public = crate::http::Access { endpoint: None, bucket: None, public_url: text("https://public.invalid"), credentials: None };
    let get = Op::Get { name: ObjectName::cut("public/t/x/roots/main"), range: None, most: 10 };
    let anonymous = crate::http::request(&public, &get, 0, alloc, heap.shared()).expect("anonymous");
    assert!(anonymous.0.headers.is_empty() && anonymous.0.url == "https://public.invalid/public/t/x/roots/main");
    for url in ["http://a", "https://a/b", "https://u:p@a"] {
        let bad = [var("BLAZE_CACHE_ENDPOINT", url)];
        assert!(Settings::read(nowhere, EnvView { vars: &bad }, alloc).is_err(), "{url} taken");
    }
}

#[test]
fn sigv4_dates_are_civil() {
    let alloc = alloc();
    assert_eq!(crate::s3::amz_date(0).as_str(), "19700101T000000Z");
    assert_eq!(crate::s3::amz_date(951_782_400).as_str(), "20000229T000000Z");
    assert_eq!(crate::s3::amz_date(1_794_571_199).as_str(), "20261113T115959Z");
    assert_eq!(crate::s3::encode("a b/c~", true, alloc).unwrap(), "a%20b/c~");
    assert_eq!(crate::s3::upload_id(b"<InitiateMultipartUploadResult><UploadId>abc-1</UploadId></InitiateMultipartUploadResult>"), Some("abc-1"));
    assert!(crate::s3::upload_id(b"<Error><UploadId>x</UploadId></Error>").is_none());
    assert!(crate::s3::is_error(b"<Error xmlns='s3'><Code>Failure</Code></Error>"));
    assert!(crate::s3::is_error(b"<CompleteMultipartUploadResult><ETag>x</ETag>"));
    assert!(!crate::s3::is_error(b" \n<CompleteMultipartUploadResult xmlns='s3'><ETag>x</ETag></CompleteMultipartUploadResult>"));
}

#[test]
fn multipart_success_requires_one_direct_field() {
    let alloc = alloc();
    for body in [
        "<!-- <UploadId>x</UploadId> -->",
        "<![CDATA[<UploadId>x</UploadId>]]>",
        "<Key><UploadId>x</UploadId></Key>",
        "<UploadId>x</UploadId><UploadId>y</UploadId>",
        "<UploadId>x</UploadId><!--",
    ] {
        let xml = format_in!(alloc, "<InitiateMultipartUploadResult>{body}</InitiateMultipartUploadResult>");
        assert!(crate::s3::upload_id(xml.as_bytes()).is_none(), "{body}");
    }
    for body in [
        "<!-- <ETag>x</ETag> -->",
        "<![CDATA[<ETag>x</ETag>]]>",
        "<Key><ETag>x</ETag></Key>",
        "<ETag>x</ETag><ETag/>",
        "<ETag>x</ETag><Error/>",
        "<ETag>x</ETag></CompleteMultipartUploadResult><CompleteMultipartUploadResult>",
    ] {
        let xml = format_in!(alloc, "<CompleteMultipartUploadResult>{body}</CompleteMultipartUploadResult>");
        assert!(crate::s3::is_error(xml.as_bytes()), "{body}");
    }
    let xml = b"<?xml version='1.0'?><!-- ok --><InitiateMultipartUploadResult xmlns='s3'>\
        <Bucket>b</Bucket><!-- <UploadId>fake</UploadId> --><UploadId>real</UploadId></InitiateMultipartUploadResult>";
    assert_eq!(crate::s3::upload_id(xml), Some("real"));
    assert!(!crate::s3::is_error(b"<CompleteMultipartUploadResult><![CDATA[<ETag>fake</ETag>]]>\
        <ETag>real</ETag><Key>k</Key></CompleteMultipartUploadResult>"));
}

/// HMAC-SHA256 (RFC 2104) on blaze-sha256: a chain independent of `ring`, which signs.
fn hmac(key: &[u8], message: &[u8]) -> [u8; 32] {
    let mut block = [0u8; 64];
    if key.len() > 64 {
        block[..32].copy_from_slice(&blaze_sha256::digest(key));
    } else {
        block[..key.len()].copy_from_slice(key);
    }
    let (mut inner, mut outer) = (blaze_sha256::Sha256::new(), blaze_sha256::Sha256::new());
    inner.update(&block.map(|b| b ^ 0x36)).update(message);
    outer.update(&block.map(|b| b ^ 0x5c)).update(&inner.finish());
    outer.finish()
}

/// The invariant: a SigV4 signature is the one the published algorithm gives, recomputed here
/// from its definition (canonical request, string to sign, the four-step key chain) on an
/// independent HMAC-SHA256, itself held to RFC 4231's first case. No real or example secret:
/// the secret is derived from a constant label. And every signed input moves the signature.
#[test]
fn sigv4_signs_as_the_algorithm_defines() {
    let alloc = alloc();
    let hex_of = |bytes: &[u8]| blaze_hex::encode_in(bytes, alloc);
    let rfc4231_case_1 = hmac(&[0x0b; 20], b"Hi There");
    assert_eq!(hex_of(&rfc4231_case_1), "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7");

    let secret = derived(b"blaze-remote sigv4 test: not a credential", alloc);
    let credentials = crate::settings::Credentials { access_key_id: String::from_str_in("test-id", alloc), secret: crate::settings::Secret::new(secret.clone()) };
    let sign = |method: &str, name: &str, body: &[u8], unix_s: u64, credentials: &crate::settings::Credentials<'_>| {
        crate::s3::sign(method, "https://bucket.invalid", "b", name, &[("uploadId", "u-1"), ("partNumber", "1")], &[("If-None-Match", "*")], body, credentials, unix_s, alloc)
            .expect("valid S3 request")
    };
    for key in ["../x", "a/../x", "/x", "a//x", "a\\x", "C:/x", ".Git/config", "a/.bgit/x", "a\0x"] {
        assert!(crate::s3::public("https://bucket.invalid", key, alloc).is_err());
        assert!(crate::s3::sign("GET", "https://bucket.invalid", "b", key, &[], &[], b"", &credentials, 0, alloc).is_err());
    }
    let body = b"hello";
    let signed = sign("PUT", "public/x y", body, 1_794_571_199, &credentials);
    let sha = |bytes: &[u8]| hex_of(&blaze_sha256::digest(bytes));
    let payload = sha(body);
    let canonical = format_in!(
        alloc,
        "PUT\n/b/public/x%20y\npartNumber=1&uploadId=u-1\nhost:bucket.invalid\nif-none-match:*\nx-amz-content-sha256:{payload}\nx-amz-date:20261113T115959Z\n\nhost;if-none-match;x-amz-content-sha256;x-amz-date\n{payload}"
    );
    let to_sign = format_in!(alloc, "AWS4-HMAC-SHA256\n20261113T115959Z\n20261113/auto/s3/aws4_request\n{}", sha(canonical.as_bytes()));
    let key = hmac(&hmac(&hmac(&hmac(format_in!(alloc, "AWS4{secret}").as_bytes(), b"20261113"), b"auto"), b"s3"), b"aws4_request");
    let signature = hex_of(&hmac(&key, to_sign.as_bytes()));
    // A fn, not a closure: the header answers in the signed request's allocator `'a`, which a
    // closure's `&Signed<'_>` would make a lifetime of each call.
    fn header<'a>(signed: &crate::s3::Signed<'a>, name: &str) -> String<Alloc<'a>> {
        signed.headers().iter().find(|(k, _)| k == name).map(|(_, v)| v.clone()).expect("the header")
    }
    assert_eq!(
        header(&signed, "authorization"),
        format_in!(alloc, "AWS4-HMAC-SHA256 Credential=test-id/20261113/auto/s3/aws4_request, SignedHeaders=host;if-none-match;x-amz-content-sha256;x-amz-date, Signature={signature}")
    );
    assert_eq!(signed.url(), "https://bucket.invalid/b/public/x%20y?partNumber=1&uploadId=u-1");
    assert!(signed.headers().iter().all(|(_, v)| !v.contains(secret.as_str())), "the secret in a header");

    let other = crate::settings::Credentials { secret: crate::settings::Secret::new(sha(b"another label")), ..credentials.clone() };
    let moved = [
        sign("GET", "public/x y", body, 1_794_571_199, &credentials),
        sign("PUT", "public/x z", body, 1_794_571_199, &credentials),
        sign("PUT", "public/x y", b"hellp", 1_794_571_199, &credentials),
        sign("PUT", "public/x y", body, 1_794_571_200, &credentials),
        sign("PUT", "public/x y", body, 1_794_571_199, &other),
    ];
    for it in &moved {
        assert_ne!(header(it, "authorization"), header(&signed, "authorization"), "a signed input left the signature as it was");
    }
}

/// The invariant: a segment past the multipart size goes up in parts and lands whole, pulled
/// back byte for byte; the part size lowered by the machine's test-only parameter.
#[test]
fn a_large_segment_goes_up_in_parts() {
    let alloc = alloc();
    let w = World::new(1);
    let recs = records(&Tape::seeded(16), 40, alloc);
    let segs = segments_of(Namespace::PUBLIC, &recs, 20, alloc);
    let largest = segs.iter().map(|it| it.len()).max().expect("segments");
    let store = fake::shared(alloc);
    let ledger = Ledger::new(alloc);
    let key_list = w.key_list(Namespace::PUBLIC, alloc);
    let segments = slices(&segs, alloc);
    let mut machine = Push::new(plan(&w, Namespace::PUBLIC, &key_list, &segments, &[], true, &ledger, alloc)).expect("a plan").with_parts(1024, 700);
    drive(&mut machine, &mut Fake::new(&store, &Tape::seeded(1), Faults { latency_ms: 30, ..Faults::default() }), &mut |()| Ok(()), alloc).expect("pushed");
    let (parts, multipart) = (store.borrow().parts, store.borrow().multipart);
    assert!(largest > 1024 && multipart == crate::wide(segs.iter().filter(|it| it.len() > 1024).count()), "{multipart} multipart uploads for segments of up to {largest} bytes");
    assert_eq!(parts, segs.iter().filter(|it| it.len() > 1024).map(|it| crate::wide(it.chunks(700).len())).sum::<u64>());
    for bytes in segs.iter() {
        let digest = segment::read(bytes, alloc, &ledger).expect("a segment").segment.digest();
        let object = name::segment(Namespace::PUBLIC, &w.toolchain, &digest.0).expect("a name");
        assert_eq!(store.borrow().objects[object.as_str()].bytes.as_slice(), bytes.as_slice(), "{object}: not the bytes pushed");
    }
    oracle(&w, &store, Namespace::PUBLIC, &recs, &none(alloc)).expect("pulled as pushed");
}

// ---- privacy and expiry ----

#[test]
fn only_wholly_public_inputs_make_a_public_record() {
    let registry = Origin::Registry { checksum: ContentId([4; 32]) };
    let public = privacy::Inputs { origin: registry, reads: &[Namespace::PUBLIC], outside: false };
    assert_eq!(privacy::namespace_for(&public, Some(org()), true), Namespace::PUBLIC);
    assert_eq!(privacy::namespace_for(&public, None, true), Namespace::PUBLIC);
    for inputs in [privacy::Inputs { outside: true, ..public }, privacy::Inputs { reads: &[org()], ..public }, privacy::Inputs { origin: Origin::Private, ..public }] {
        assert_eq!(privacy::namespace_for(&inputs, Some(org()), true), org());
        assert_eq!(privacy::namespace_for(&inputs, Some(Namespace::PUBLIC), true), Namespace::LOCAL);
        assert_eq!(privacy::namespace_for(&inputs, None, true), Namespace::LOCAL);
    }
}

/// The invariant: on a machine that is not a trusted writer every record is local, whatever its
/// inputs and whatever organisation is set: a fully local, private build names no shared
/// namespace.
#[test]
fn a_machine_that_is_not_a_trusted_writer_writes_only_local() {
    let alloc = alloc();
    let registry = Origin::Registry { checksum: ContentId([4; 32]) };
    for origin in [registry, Origin::Toolchain, Origin::Private] {
        for reads in [&[][..], &[Namespace::PUBLIC][..], &[org()][..]] {
            for outside in [false, true] {
                for named in [None, Some(org())] {
                    let inputs = privacy::Inputs { origin, reads, outside };
                    assert_eq!(privacy::namespace_for(&inputs, named, false), Namespace::LOCAL, "{inputs:?} under {named:?}");
                }
            }
        }
    }
    // The store's settings name the organisation in std's `String` (blaze-cas's type).
    let off = blaze_cas::plain::Settings { org: Some(std::string::String::from("acme")), ..Default::default() };
    // The lists' allocator, made here (a few namespaces: an arena inside the test's frame).
    let arena = blaze_own::Inline::<1024>::new();
    let lists = Erased::new(&arena);
    assert_eq!(off.writes(lists.handle())[..], [Namespace::LOCAL]);
    let said = crate::cmd::store_status(&blaze_cas::plain::Settings::default(), alloc);
    assert!(said.contains("nothing of it leaves this machine") && said.contains("trusted_writer is off"), "{said}");
    let on = blaze_cas::plain::Settings { trusted_writer: true, ..Default::default() };
    assert!(crate::cmd::store_status(&on, alloc).contains("trusted_writer is on"));
}

#[test]
fn expiry_never_takes_the_current_toolchain() {
    let alloc = alloc();
    let tc = |n: u32| Toolchain::new(&format_in!(alloc, "nightly-2026-10-{n:02}")).expect("a name");
    let seen: Vec<expire::Seen, Alloc<'_>> = (1..=20).map(|n| expire::Seen { toolchain: tc(n), last_push: u64::from(n) * 86_400 }).collect_in(alloc);
    let now = 60 * 86_400;
    let gone = expire::toolchains(Namespace::PUBLIC, &tc(1), &seen, now, expire::POLICY, alloc).expect("named");
    assert!(!gone.iter().any(|it| it.contains("nightly-2026-10-01")), "the current toolchain expired");
    assert_eq!(gone.len(), 20 - 1 - expire::POLICY.keep);
    let repeated = [expire::Seen { toolchain: tc(2), last_push: 0 }, expire::Seen { toolchain: tc(2), last_push: now }];
    let policy = expire::Policy { keep: 1, ..expire::POLICY };
    assert!(expire::toolchains(Namespace::PUBLIC, &tc(1), &repeated, now, policy, alloc).expect("named").is_empty());
    let run = Run::new(10, &[ShardRef { first: [0; 32], digest: ContentId([1; 32]), count: 1 }], alloc).expect("a run");
    let root = Root { namespace: Namespace::PUBLIC, generation: 100, keys_serial: 1, issued: 0, previous: ContentId([0; 32]), runs: Bounded::new(vec_in![alloc; run]).expect("one run") };
    assert_eq!(expire::generations(&root, &[5, 10, 36, 50, 99], expire::POLICY, alloc).expect("plan").as_slice(), &[5]);
}

// ---- remote execution ----

fn rref(tag: u16, n: u8) -> RecordRef {
    RecordRef { tag: Tag(tag), key: ContentId([n; 32]) }
}

/// The invariant: an action run remotely, from its batch as sent and only its inputs, makes the
/// same bytes as the same action run locally; a read of anything else is refused.
#[test]
fn a_remote_action_is_byte_identical_to_a_local_one() {
    let alloc = alloc();
    let mut records: exec::Records<'_> = BTreeMap::new_in(alloc);
    const DATA: [&[u8]; 8] = [&[0], &[1; 2], &[2; 3], &[3; 4], &[4; 5], &[5; 6], &[6; 7], &[7; 8]];
    for (n, payload) in (0..8u8).zip(DATA) {
        records.insert(rref(1, n), payload);
    }
    fn run_task<'a>(inputs: &exec::Inputs<'_, 'a>, out: &mut blaze_own::cap::Vec<u8>, alloc: Alloc<'a>) -> Result<(), exec::TaskError> {
        with alloc = alloc {
            for n in 0..3u8 {
                let bytes = inputs.read(rref(1, n)).map_err(exec::TaskError::Denied)?;
                out.try_extend_from_slice(bytes).map_err(exec::TaskError::Allocate)?;
            }
        }
        Ok(())
    }
    let task: exec::Task<'_, '_> = &run_task;
    let sent_of = |made: RecordRef, inputs: Vec<RecordRef, Alloc<'static>>| Sent { made, inputs: Bounded::new(inputs).expect("within") };
    let batch = Batch::new(
        Namespace::PUBLIC,
        Toolchain::new(TOOLCHAIN).expect("a name").digest(),
        [sent_of(rref(2, 100), vec_in![alloc; rref(1, 0), rref(1, 1), rref(1, 2)]), sent_of(rref(2, 101), vec_in![alloc; rref(1, 0), rref(1, 1)])],
        alloc,
    )
    .expect("a batch");
    let (local, local_outcomes) = exec::run(&batch, &records, task, alloc).expect("sealed");
    let sent = Batch::decode(&batch.encode(alloc).expect("encoded"), alloc).expect("a batch");
    assert_eq!(sent, batch);
    let mut worker: exec::Records<'_> = BTreeMap::new_in(alloc);
    worker.extend(sent.actions().iter().flat_map(|it| it.inputs.iter()).map(|it| (*it, records[it])));
    let (remote, remote_outcomes) = exec::run(&sent, &worker, task, alloc).expect("sealed");
    assert_eq!(remote.as_slice(), local.as_slice());
    assert_eq!(remote_outcomes.as_slice(), local_outcomes.as_slice());
    assert!(matches!(&remote_outcomes[1].status, Status::NotAnInput(it) if it.asked == rref(1, 2)));
    // Each record made is filed under its own kind and key: the action's `made`.
    let ledger = Ledger::new(alloc);
    let read = segment::read(&remote, alloc, &ledger).expect("a segment");
    assert_eq!(read.records().iter().map(segment::Rec::record).collect_in(alloc), [rref(2, 100)]);
    let tool = ToolId { tool: ContentId([7; 32]), target: ContentId([8; 32]), namespace: Namespace::PUBLIC };
    for (outcome, action) in remote_outcomes.iter().zip(sent.actions()) {
        let encoded = outcome.encode(alloc).expect("encoded");
        assert_eq!(&Outcome::decode(&encoded, action.made, alloc).expect("an outcome"), outcome);
        // The outcome itself is a record of the core's `ActionResult` kind.
        let (record, bytes) = outcome.record(tool, action, alloc).expect("record");
        assert_eq!((record.tag, bytes.as_slice()), (ActionResult::TAG, encoded.as_slice()));
    }
}

// ---- the encoders, by property ----

fn id(tape: &Tape) -> ContentId {
    let mut out = [0u8; 32];
    out[..8].copy_from_slice(&tape.int::<u64>("id").to_le_bytes());
    out[8] = tape.int::<u8>("id byte");
    ContentId(out)
}

/// A segment's length, drawn over its whole range, both ends included.
fn segment_len(tape: &Tape) -> SegmentLen {
    SegmentLen::new(tape.int_in(SegmentLen::LEAST..=SEGMENT_MOST, "segment len")).expect("drawn within")
}

/// A reference to a segment of any shape the store writes: up to a million records, its index
/// anywhere aligned past the header, its length up to [`SEGMENT_MOST`].
fn segment_ref(tape: &Tape) -> SegmentRef {
    let count = tape.int_in(0u32..=1 << 20, "record count");
    let tail = u64::from(count) * crate::wide(ENTRY) + crate::wide(FOOTER);
    let slots = (SEGMENT_MOST - tail - crate::wide(HEADER)) / 16;
    let index_at = crate::wide(HEADER) + 16 * tape.int_in(0u64..=slots, "index slot");
    SegmentRef::new(SegmentId(id(tape)), index_at + tail, index_at, count).expect("drawn in shape")
}

fn tag(tape: &Tape) -> Tag {
    Tag(tape.int::<u16>("tag"))
}

/// `len` drawn in `sizes`, then that many bytes, in `alloc`.
fn drawn_bytes<'a>(tape: &Tape, most: usize, label: &'static str, alloc: Alloc<'a>) -> Vec<u8, Alloc<'a>> {
    let mut out = vec_in![alloc; 0u8; tape.int_in(0usize..=most, label)];
    tape.fill(&mut out, label);
    out
}

/// The invariant: a statement signed as a push signs it decodes to itself by the one layout and
/// is taken by its namespace's verifier; a byte flipped anywhere in it is refused, by the layout
/// or by the verifier (every byte of it is bound).
#[test]
fn statements_round_trip() {
    let alloc = alloc();
    blaze_sim::check(Config::cases(200), |tape| {
        let ledger = Ledger::new(alloc);
        let w = World::new(tape.int::<u8>("world"));
        let ns = Namespace(tape.int::<u64>("namespace"));
        let ns = if ns == Namespace::LOCAL { Namespace::PUBLIC } else { ns };
        let segment = segment_ref(tape);
        let mut it = Statement {
            namespace: ns,
            segment: segment.digest(),
            len: segment.segment_len(),
            toolchain: w.toolchain.digest(),
            records: segment.count(),
            tier: if ns != Namespace::PUBLIC && tape.coin("fast tier") { Tier::Fast } else { Tier::Top },
            issued: tape.int::<u64>("issued"),
            signer: [0; 32],
            signature: [0; 64],
        };
        w.builder.sign_statement(&mut it);
        let bytes = it.encode();
        assert_eq!(Statement::decode(&bytes), Ok(it));
        let mut trusted = Trusted::new(w.toolchain.clone(), alloc);
        trusted.anchor(ns, &[w.anchor.public()]);
        trusted.take_list("keys", ns, &w.key_list(ns, alloc), &ledger).expect("the world's list");
        assert_eq!(trusted.verifier(ns, &ledger).verify(&it, &segment), Ok(()));
        // Signed over another length: refused as not the segment's, by the shared length type.
        let other = segment_len(tape);
        if other != segment.segment_len() {
            let mut wrong = Statement { len: other, ..it };
            w.builder.sign_statement(&mut wrong);
            assert_eq!(trusted.verifier(ns, &ledger).verify(&wrong, &segment), Err(Refused::Length { found: other, wanted: segment.segment_len() }));
        }
        let mut flipped = bytes;
        let at = tape.int_in(0usize..=Statement::LEN - 1, "flipped byte");
        flipped[at] ^= 1;
        let refused = match Statement::decode(&flipped) {
            Err(_) => true,
            Ok(back) => trusted.verifier(ns, &ledger).verify(&back, &segment).is_err(),
        };
        assert!(refused, "byte {at} flipped and taken");
    });
}

#[test]
fn signed_key_lists_reject_unknown_roles_inverted_windows_and_local_authority() {
    let alloc = alloc();
    let ledger = Ledger::new(alloc);
    let world = World::new(5);
    let key = KeyEntry { key: world.builder.public(), roles: Roles::BUILD, revoked: false, from: 4, until: 4 };
    let decode = |namespace, entry| {
        let keys = Bounded::new(vec_in![alloc; entry]).expect("one entry");
        let bytes = KeyList { namespace, serial: 1, issued: 4, keys }.encode(&world.anchor, alloc);
        KeyList::decode("keys", &bytes, namespace, &[world.anchor.public()], alloc, &ledger)
    };
    let ns = Namespace::PUBLIC;
    let list = decode(ns, key).expect("inclusive validity");
    assert!(list.allows("statement", &key.key, Roles::BUILD, 4).is_ok());
    assert!(list.allows("statement", &key.key, Roles::BUILD, 5).is_err());
    let unknown = KeyEntry { roles: Roles(Roles::BUILD.0 | 4), ..key };
    assert!(matches!(decode(ns, unknown).expect_err("role").why, Why::Malformed(_)));
    assert!(matches!(decode(ns, KeyEntry { from: 5, ..key }).expect_err("window").why, Why::Malformed(_)));
    assert!(matches!(decode(Namespace::LOCAL, key).expect_err("local").why, Why::Name(_)));
}

#[test]
fn key_lists_round_trip() {
    let alloc = alloc();
    blaze_sim::check(Config::cases(100), |tape| {
        let ledger = Ledger::new(alloc);
        let anchor = Signer::from_seed(&[tape.int::<u8>("anchor seed"); 32]);
        let n = tape.int_in(0usize..=20, "keys");
        let keys = (0..n)
            .map(|i| {
                let mut key = id(tape).0;
                key[0] = u8::try_from(i).expect("at most twenty keys");
                let a = tape.int::<u64>("from");
                let b = tape.int::<u64>("until");
                KeyEntry {
                    key: PublicKey(key),
                    roles: Roles(tape.int_in(0u32..=3, "roles")),
                    revoked: tape.coin("revoked"),
                    from: a.min(b),
                    until: a.max(b),
                }
            })
            .collect_in(alloc);
        let keys = Bounded::new(keys).expect("drawn within");
        let ns = Namespace(tape.int::<u64>("namespace"));
        let ns = if ns == Namespace::LOCAL { Namespace::PUBLIC } else { ns };
        let it = KeyList { namespace: ns, serial: tape.int::<u64>("serial"), issued: tape.int::<u64>("issued"), keys };
        let bytes = it.encode(&anchor, alloc);
        assert_eq!(KeyList::decode("k", &bytes, ns, &[anchor.public()], alloc, &ledger).expect("decodes"), it);
        assert!(KeyList::decode("k", &bytes, ns, &[], alloc, &ledger).is_err());
    });
}

#[test]
fn roots_round_trip() {
    let alloc = alloc();
    blaze_sim::check(Config::cases(100), |tape| {
        let ledger = Ledger::new(alloc);
        let signer = Signer::from_seed(&[tape.int::<u8>("signer seed"); 32]);
        let runs_n = tape.int_in(0usize..=4, "runs");
        let mut runs = Vec::new_in(alloc);
        for g in 0..runs_n {
            let n = 1 + tape.int_in(0usize..=5, "shards");
            let mut firsts = BTreeSet::new_in(alloc);
            for _ in 0..n {
                firsts.insert(id(tape).0);
            }
            let shards: Vec<ShardRef, Alloc<'_>> = firsts
                .into_iter()
                .map(|first| ShardRef { first, digest: id(tape), count: 1 + tape.int_in(0u32..=u32::try_from(shard::SHARD_MOST).expect("bounded shard") - 1, "shard count") })
                .collect_in(alloc);
            runs.push(Run::new(crate::wide(g), &shards, alloc).expect("drawn sorted, each within"));
        }
        let runs = Bounded::new(runs).expect("drawn within");
        let ns = Namespace(tape.int::<u64>("namespace"));
        let it = Root {
            namespace: ns,
            generation: tape.int::<u64>("generation"),
            keys_serial: tape.int::<u64>("keys serial"),
            issued: tape.int::<u64>("issued"),
            previous: id(tape),
            runs,
        };
        let bytes = blaze_own::LinearGuard::new(it.encode(&signer, alloc).expect("encode root"), |v| blaze_own::DropWith::drop_with(v, alloc));
        let (back, by) = Root::decode("r", &bytes, ns, alloc, &ledger).expect("decodes");
        assert_eq!((back, by), (it, signer.public()));
    });
}

#[test]
fn duplicate_bundle_segments_are_refused_on_both_paths() {
    let alloc = alloc();
    let ledger = Ledger::new(alloc);
    let world = World::new(3);
    let ns = Namespace::PUBLIC;
    let id = BundleId::new(TOOLCHAIN, "target", "std").expect("valid coordinates");
    let bytes = segment::make(ns, &[(rref(1, 2), b"payload")], alloc).expect("one segment");
    let segment = segment::read(&bytes, alloc, &ledger).expect("sealed").segment;
    let segments = Bounded::new(vec_in![alloc; segment, segment]).expect("within count limit");
    let bundle = Bundle { namespace: ns, id: id.clone(), issued: 1000, keys_serial: 1, segments };
    let signed = blaze_own::LinearGuard::new(bundle.encode(&world.builder, alloc).expect("encode bundle"), |v| blaze_own::DropWith::drop_with(v, alloc));
    let error = Bundle::decode("manifest", &signed, ns, &id, alloc, &ledger).expect_err("duplicate");
    assert_eq!(error.why, Why::Malformed("a bundle names one segment twice"));
    let digests = [segment.digest(), segment.digest()];
    let bundles = [BundleOut { id, segments: &digests }];
    let keys = world.key_list(ns, alloc);
    let refs = [bytes.as_slice()];
    let result = Push::new(plan(&world, ns, &keys, &refs, &bundles, true, &ledger, alloc));
    assert!(matches!(result, Err(Failure::Refused(ref it)) if it.why == error.why));
}

#[test]
fn bundles_round_trip() {
    let alloc = alloc();
    blaze_sim::check(Config::cases(100), |tape| {
        let ledger = Ledger::new(alloc);
        let signer = Signer::from_seed(&[tape.int::<u8>("signer seed"); 32]);
        let id_ = BundleId::new(TOOLCHAIN, "x86_64-unknown-linux-gnu", if tape.coin("blaze-std") { "blaze-std.release" } else { "std" }).expect("an id");
        let n = tape.int_in(0usize..=30, "segments");
        // Drawn through `SegmentRef::new`, so a reference past a limit is never drawn (round 1's
        // failure was one drawn as raw fields: a length of 4 GiB + 1 encoded, then refused).
        let mut unique = BTreeSet::new_in(alloc);
        let segments = Bounded::new((0..n).map(|_| segment_ref(tape)).filter(|segment| unique.insert(segment.digest())).collect_in(alloc)).expect("drawn within");
        let ns = Namespace(tape.int::<u64>("namespace"));
        let ns = if ns == Namespace::LOCAL { Namespace::PUBLIC } else { ns };
        let it = Bundle { namespace: ns, id: id_, issued: tape.int::<u64>("issued"), keys_serial: tape.int::<u64>("keys serial"), segments };
        let bytes = blaze_own::LinearGuard::new(it.encode(&signer, alloc).expect("encode bundle"), |v| blaze_own::DropWith::drop_with(v, alloc));
        let (back, by) = Bundle::decode("b", &bytes, ns, &it.id, alloc, &ledger).expect("decodes");
        assert_eq!((back, by), (it, signer.public()));
        // A manifest is only ever the one its name asks for.
        let other = BundleId::new(TOOLCHAIN, "x86_64-unknown-linux-gnu", "other").expect("an id");
        assert!(Bundle::decode("b", &bytes, ns, &other, alloc, &ledger).is_err());
    });
}

#[test]
fn segments_round_trip() {
    let alloc = alloc();
    blaze_sim::check(Config::cases(100), |tape| {
        let ledger = Ledger::new(alloc);
        let n = tape.int_in(0usize..=20, "records");
        let mut recs = none(alloc);
        for _ in 0..n {
            recs.insert(id(tape).0, (tag(tape), drawn_bytes(tape, 100, "payload", alloc)));
        }
        let ns = Namespace(tape.int::<u64>("namespace"));
        let all: Vec<Pair<'_, '_>, Alloc<'_>> = recs.iter().collect_in(alloc);
        let bytes = segment_of(ns, &all, alloc);
        let read = segment::read(&bytes, alloc, &ledger).expect("reads");
        assert_eq!(read.namespace, ns);
        assert_eq!((read.segment.size(), crate::index(read.segment.count())), (crate::wide(bytes.len()), recs.len()));
        assert_eq!(SegmentRef::decode(&read.segment.encode()), Ok(read.segment));
        assert_eq!(read.records().len(), recs.len());
        for (rec, (key, (tag, payload))) in read.records().iter().zip(recs.iter()) {
            assert_eq!((rec.key, rec.tag), (*key, *tag));
            let at = usize::try_from(rec.at).expect("offset inside segment");
            assert_eq!(&bytes[at..at + crate::index(rec.len)], payload.as_slice());
            assert_eq!(rec.value, segment::value_digest(*tag, payload));
        }
    });
}

#[test]
fn shards_round_trip() {
    let alloc = alloc();
    blaze_sim::check(Config::cases(100), |tape| {
        let ledger = Ledger::new(alloc);
        let n = 1 + tape.int_in(0usize..=600, "entries");
        let mut keys = BTreeSet::new_in(alloc);
        for _ in 0..n {
            keys.insert(id(tape).0);
        }
        let entries: Vec<Entry, Alloc<'_>> = keys
            .into_iter()
            .map(|key| {
                let segment = segment_ref(tape);
                let room = segment.index_at() - crate::wide(HEADER);
                let at = crate::wide(HEADER) + tape.int_in(0u64..=room, "entry at");
                let len = u32::try_from(tape.int_in(0u64..=(segment.index_at() - at).min(u64::from(u32::MAX)), "entry len")).expect("bounded entry length");
                Entry::new(key, id(tape), segment, at, len).expect("drawn inside")
            })
            .collect_in(alloc);
        let ns = Namespace(tape.int::<u64>("namespace"));
        let (digest, bytes) = shard::encode(ns, 3, &entries, alloc).expect("sorted shard");
        let bytes = blaze_own::LinearGuard::new(bytes, |v| blaze_own::DropWith::drop_with(v, alloc));
        let shard_ref = ShardRef { first: entries[0].key, digest, count: u32::try_from(entries.len()).expect("bounded shard") };
        let decoded = shard::decode_whole("s", &bytes, &shard_ref, ns, &mut Cache::new(alloc), alloc, &ledger).expect("decodes");
        let decoded = blaze_own::LinearGuard::new(decoded, |v| blaze_own::DropWith::drop_with(v, alloc));
        assert_eq!(decoded.as_slice(), entries.as_slice());
        assert_eq!(ledger.checks().twice, 0);
    });
}

#[test]
fn batches_and_outcomes_round_trip() {
    let alloc = alloc();
    blaze_sim::check(Config::cases(100), |tape| {
        let n = tape.int_in(0usize..=10, "actions");
        let actions = (0..n).map(|_| {
            let inputs = (0..tape.int_in(0usize..=5, "inputs")).map(|_| RecordRef { tag: Tag(tape.int::<u16>("input tag")), key: id(tape) }).collect_in(alloc);
            Sent { made: RecordRef { tag: Tag(tape.int::<u16>("made tag")), key: id(tape) }, inputs: Bounded::new(inputs).expect("drawn within") }
        });
        let batch = Batch::new(Namespace(tape.int::<u64>("namespace")), id(tape), actions, alloc).expect("drawn within");
        assert_eq!(Batch::decode(&batch.encode(alloc).expect("encoded"), alloc).expect("decodes"), batch);
        let made = RecordRef { tag: Tag(1), key: id(tape) };
        let status = match tape.int_in(0u8..=2, "status") {
            0 => Status::Made(Bounded::new((0..tape.int_in(0usize..=4, "segments")).map(|_| segment_ref(tape)).collect_in(alloc)).expect("drawn within")),
            1 => Status::NotAnInput(blaze_keyed::exec::NotAnInput { asked: RecordRef { tag: Tag(tape.int::<u16>("asked tag")), key: id(tape) }, action: made }),
            _ => Status::Failed,
        };
        let logs = Bounded::new(drawn_bytes(tape, 64, "logs", alloc)).expect("drawn within");
        let outcome = Outcome { action: made.key, status, logs, usage: Usage { cpu_ns: tape.int::<u64>("cpu ns"), peak_bytes: tape.int::<u64>("peak bytes") } };
        assert_eq!(Outcome::decode(&outcome.encode(alloc).expect("encoded"), made, alloc).expect("decodes"), outcome);
    });
}

#[test]
fn find_cache_trim_evicts_lru_and_preserves_hot_blocks() {
    use crate::find::BLOCKS_CACHED;
    let alloc = alloc();
    let mut cache = Cache::new(alloc);
    let shard = ContentId([7u8; 32]);
    // Insert BLOCKS_CACHED + 4 blocks (0..BLOCKS_CACHED+4).
    for i in 0..(BLOCKS_CACHED + 4) {
        cache.keep_block(shard, i, blaze_own::cap::Vec::new()).expect("cache block");
    }
    // Re-touch block 0 so it becomes the most recently used and survives LRU eviction.
    cache.keep_block(shard, 0, blaze_own::cap::Vec::new()).expect("cache block");
    cache.trim_blocks();
    assert!(cache.block(&shard, 0).is_some(), "re-touched hot block 0 must stay cached");
    assert!(cache.block(&shard, 1).is_none(), "oldest cold block 1 must be evicted");
    assert!(cache.block(&shard, 4).is_none(), "cold block 4 must be evicted");
    assert!(cache.block(&shard, BLOCKS_CACHED + 3).is_some(), "newest block must stay cached");
}
