//! The read path against a simulated origin (rule 43, remote-read.md "Proof"): random stores,
//! batches and origin misbehaviour (slow, absent, short, flipped, reordered, never answering, a
//! head naming a segment that is not there, a forged head), a crash at any write-through; and
//! the hostile inputs of each trust step, one test each. Every planted bug of the read path
//! ([`Plant`]) is caught by the oracle that states it.
//!
//! Everything is in the test heap (`blaze_own::testing::heap`). `std` is named by path only
//! where a callee forces it: blaze-sim's `Broke` holds std's `String` (`std::format!`),
//! blaze-cas's `seal_segment` and `Entry::encode_into` write into std's `Vec` (over the test
//! heap's handle), and the counts remote-read.md quotes are printed (`std::println!`).

use blaze_cas::plain::{Namespace, seal_segment};
use blaze_ids::ContentId;
use blaze_keyed::{exec::RecordRef, kind::Tag};
use blaze_own::{Alloc, DropWith, LinearGuard, cap, BTreeMap, CollectIn, Erased, String, Vec, vec_in};
use blaze_sim::{Broke, Config, Flight, Nanos, Tape};

use super::form::{self, HEAD_LEN, Head, Object, Refused, Row, SignatureWhy, Summary};
use super::machine::{Answer, Ask, Limits, OriginError, Poll, Reader};
use super::{Ed25519Keys, fetch, publish};
use crate::trust::{Ledger, PublicKey, Signer};
use crate::{PLANT, Plant};

const NS: Namespace = Namespace::PUBLIC;
const TAG: Tag = Tag(3);

/// An origin's bytes by object name.
type Objects<'a> = BTreeMap<String<Alloc<'a>>, Vec<u8, Alloc<'a>>, Alloc<'a>>;
/// Records' bytes by key.
type Truth<'a> = BTreeMap<ContentId, Vec<u8, Alloc<'a>>, Alloc<'a>>;

/// The bytes of an origin by object name, and its records' truth.
struct World<'a> {
    objects: Objects<'a>,
    truth: Truth<'a>,
    /// Segments whose objects were taken away after the head named them.
    gone: usize,
}

fn key(tape: &Tape) -> ContentId {
    let mut bytes = [0u8; 32];
    tape.fill(&mut bytes, "key");
    ContentId(bytes)
}

/// The objects `publish` sealed, by name, their bytes moved (not copied).
fn objects_of<'a>(sealed: Vec<super::Sealed<'a>, Alloc<'a>>, alloc: Alloc<'a>) -> Objects<'a> {
    let mut objects = BTreeMap::new_in(alloc);
    for o in sealed {
        objects.insert(String::from_str_in(o.object.name().as_str(), alloc), o.bytes);
    }
    objects
}

/// Records spread over one to four segments (a record may sit in two, equal bytes), sealed into
/// an origin by `signer` with pages of 1 to 8 entries.
fn world<'a>(tape: &Tape, signer: &Signer, alloc: Alloc<'a>) -> World<'a> {
    let n = tape.index(40, "records");
    let mut truth = BTreeMap::new_in(alloc);
    for i in 0..n {
        let mut k = key(tape);
        k.0[31] = u8::try_from(i).expect("below 40 records"); // distinct even on a calm tape
        k.0[30] = 0x5a;
        let len = if tape.below(8, "long") == 0 { tape.index(600, "len") } else { tape.index(80, "len") };
        let mut payload = vec_in![alloc; 0u8; len];
        tape.fill(&mut payload, "payload");
        truth.insert(k, payload);
    }
    let segments = 1 + tape.index(4, "segments");
    let mut parts: Vec<Vec<(RecordRef, &[u8]), Alloc<'_>>, Alloc<'_>> = (0..segments).map(|_| Vec::new_in(alloc)).collect_in(alloc);
    for (k, v) in &truth {
        let s = tape.index(segments, "segment of");
        parts[s].push((RecordRef { tag: TAG, key: *k }, v.as_slice()));
        if tape.below(6, "twice") == 0 {
            let t = tape.index(segments, "second segment");
            parts[t].push((RecordRef { tag: TAG, key: *k }, v.as_slice()));
        }
    }
    // std's `Vec` by path: blaze-cas's `seal_segment` writes into one (over the test heap).
    let mut sealed: Vec<std::vec::Vec<u8, Alloc<'_>>, Alloc<'_>> = Vec::new_in(alloc);
    for records in &parts {
        let mut out = std::vec::Vec::new_in(alloc);
        seal_segment(NS, records, &mut out).expect("seal");
        sealed.push(out);
    }
    let refs: Vec<&[u8], Alloc<'_>> = sealed.iter().map(|s| s.as_slice()).collect_in(alloc);
    let page_entries = 1 + u32::try_from(tape.below(8, "page entries")).expect("draw below 8");
    let objects = objects_of(publish(NS, 1, signer, &refs, page_entries, alloc).expect("publish"), alloc);
    World { objects, truth, gone: 0 }
}

/// Takes away one segment's objects (its summary, index or payloads), as an origin missing what
/// its head names.
fn take_away(tape: &Tape, world: &mut World<'_>) {
    let named = |n: &&String<Alloc<'_>>| n.starts_with("sum-") || n.starts_with("idx-") || n.starts_with("seg-");
    let count = world.objects.keys().filter(named).count();
    if count == 0 {
        return;
    }
    let at = tape.index(count, "taken away");
    let name = world.objects.keys().filter(named).nth(at).cloned().expect("one of those counted");
    world.objects.remove(name.as_str());
    world.gone += 1;
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Mood {
    Calm,
    /// Each reply about objects of `target` (0: any, 1: head, 2: manifest, 3: summary, 4: index,
    /// 5: segment) may be slow, absent, short, flipped or lost, one in three; any is reordered.
    Hostile(u8),
}

/// How a run went, for the oracle.
struct Ran<'a> {
    answers: Vec<(ContentId, Answer, Option<Vec<u8, Alloc<'a>>>), Alloc<'a>>,
    steps: u32,
    ended_ns: u64,
}

/// One batch against the simulated origin: every ask is answered by the tape's choice of
/// behaviour after a delay, in an order the tape picks; the clock jumps to the next due reply or
/// deadline. The oracle's per-ask rule is checked as each ask is made.
fn run<'a>(tape: &Tape, reader: &mut Reader<'_>, world: &World<'_>, keys: &[ContentId], mood: Mood, start_ns: u64, alloc: Alloc<'a>) -> Result<Ran<'a>, Broke> {
    let limits = *reader.limits();
    let most_ask = u64::from(limits.range_most.max(limits.record_most)).max(form::MANIFEST_MOST).max(form::SUMMARY_MOST);
    let mut now = start_ns;
    reader.begin(keys, now).map_err(|e| Broke::Harness(std::format!("begin: {e}")))?;
    let mut flight: Flight<(u32, Result<Vec<u8, Alloc<'a>>, OriginError>)> = Flight::new();
    let mut asks = LinearGuard::new(cap::Vec::<Ask>::new(), |v| v.drop_with(alloc));
    let mut steps = 0u32;
    loop {
        steps += 1;
        if steps > 100_000 {
            return Err(Broke::Oracle("a hang: the batch did not end in 100,000 steps".into()));
        }
        asks.clear();
        let until = match reader.poll(now, |ask| with alloc = alloc { asks.try_push(ask).map_err(|error| error.why) }) {
            Poll::Done => break,
            Poll::Waiting { until } => until,
        };
        for ask in asks.iter() {
            let bound = match ask.object {
                Object::Segment(_) => u64::from(limits.range_most.max(limits.record_most)),
                Object::Head | Object::Prefix | Object::Manifest(_) | Object::SegmentWire(_)
                | Object::Summary(_) | Object::Index(_) | Object::PackIndex(_) => most_ask,
            };
            if u64::from(ask.len) > bound {
                return Err(Broke::Oracle(std::format!("an ask past its limit: {} bytes of {} (bound {bound})", ask.len, ask.object)));
            }
            let mut reply = match world.objects.get(ask.object.name().as_str()) {
                None => Err(OriginError::Missing),
                Some(bytes) => {
                    let from = usize::try_from(ask.at).unwrap_or(bytes.len()).min(bytes.len());
                    let to = from.saturating_add(crate::index(ask.len)).min(bytes.len());
                    Ok(Vec::from_slice_in(&bytes[from..to], alloc))
                }
            };
            let mut delay = tape.below(1_000_000, "delay");
            let kind = match ask.object {
                Object::Head | Object::Prefix => 1,
                Object::Manifest(_) => 2,
                Object::Summary(_) => 3,
                Object::Index(_) | Object::PackIndex(_) => 4,
                Object::Segment(_) | Object::SegmentWire(_) => 5,
            };
            if matches!(mood, Mood::Hostile(target) if target == 0 || target == kind) {
                match tape.below(18, "misbehave") {
                    0 => delay = limits.ask_ns + 1 + tape.below(limits.ask_ns, "slow"),
                    1 => reply = Err(OriginError::Missing),
                    2 => reply = Err(OriginError::Unreadable),
                    3 => {
                        if let Ok(bytes) = &mut reply {
                            if !bytes.is_empty() {
                                let keep = tape.index(bytes.len(), "short");
                                bytes.truncate(keep);
                            }
                        }
                    }
                    4 | 6 | 7 => {
                        if let Ok(bytes) = &mut reply {
                            if !bytes.is_empty() {
                                let at = tape.index(bytes.len(), "flip at");
                                bytes[at] ^= 1 << tape.below(8, "flip bit");
                            }
                        }
                    }
                    5 => continue, // never answered
                    _ => {}
                }
            }
            flight.ask_at(Nanos(now + delay), (ask.id, reply));
        }
        match flight.deliver(tape, Nanos(now)) {
            Some((id, reply)) => {
                let result = match reply {
                    Ok(bytes) => match reader.buffer(id) {
                        Some(into) => {
                            let n = bytes.len().min(into.len());
                            into[..n].copy_from_slice(&bytes[..n]);
                            Ok(n)
                        }
                        None => Ok(0),
                    },
                    Err(e) => Err(e),
                };
                reader.replied(id, result, now);
            }
            None => {
                let next = flight.earliest().map_or(until, |due| due.0.min(until));
                now = next.max(now + 1);
            }
        }
    }
    let answers = keys.iter().enumerate().map(|(i, k)| (*k, reader.answer(i), reader.found(i).map(|b| Vec::from_slice_in(b, alloc)))).collect_in(alloc);
    Ok(Ran { answers, steps, ended_ns: now })
}

/// The oracle over one batch: found bytes are the truth's; absent only when the truth lacks the
/// key; when calm and whole, every key held is found; the batch ends by its deadline.
fn judge(ran: &Ran<'_>, world: &World<'_>, calm_and_whole: bool, start_ns: u64, limits: &Limits) -> Result<(), Broke> {
    for (k, answer, bytes) in ran.answers.iter() {
        let held = world.truth.get(k);
        match answer {
            Answer::Found { .. } => {
                if bytes.as_ref().map(|b| b.as_slice()) != held.map(|v| v.as_slice()) {
                    return Err(Broke::Oracle(std::format!("wrong bytes for key {:02x?}: found {:?}, the truth is {:?}", &k.0[..4], bytes.as_ref().map(|b| b.len()), held.map(|b| b.len()))));
                }
            }
            Answer::Absent => {
                if held.is_some() {
                    return Err(Broke::Oracle(std::format!("absent but held: key {:02x?}", &k.0[..4])));
                }
            }
            Answer::Unfetched(why) => {
                if calm_and_whole && held.is_some_and(|v| v.len() <= crate::index(limits.record_most)) {
                    return Err(Broke::Oracle(std::format!("a key the origin holds was not found: {why}")));
                }
                if calm_and_whole && held.is_none() {
                    return Err(Broke::Oracle(std::format!("a key the origin lacks was not answered absent: {why}")));
                }
            }
            Answer::Pending => return Err(Broke::Oracle("a key left pending after the batch ended".into())),
        }
    }
    if ran.ended_ns > start_ns + limits.batch_ns + limits.ask_ns + 2_000_000 {
        return Err(Broke::Oracle(std::format!("the batch outlived its deadline: ended at {} ns", ran.ended_ns - start_ns)));
    }
    Ok(())
}

/// A batch: some keys the truth holds, some it does not.
fn batch<'a>(tape: &Tape, world: &World<'_>, alloc: Alloc<'a>) -> Vec<ContentId, Alloc<'a>> {
    let held: Vec<ContentId, Alloc<'_>> = world.truth.keys().copied().collect_in(alloc);
    let mut keys = Vec::new_in(alloc);
    for _ in 0..tape.below(30, "batch") {
        if !held.is_empty() && tape.below(3, "held?") != 0 {
            keys.push(held[tape.index(held.len(), "which")]);
        } else {
            keys.push(key(tape));
        }
    }
    keys
}

fn signer(tape: &Tape) -> Signer {
    let mut seed = [0u8; 32];
    tape.fill(&mut seed, "seed");
    seed[0] |= 1;
    Signer::from_seed(&seed)
}

/// One case: an origin (maybe missing what its head names, maybe forged by an untrusted key),
/// batches against it calm or hostile, and with small limits sometimes.
fn case(tape: &Tape, plant: Plant) -> Result<(), Broke> {
    PLANT.set(plant);
    let result = case_inner(tape);
    PLANT.set(Plant::None);
    result
}

fn case_inner(tape: &Tape) -> Result<(), Broke> {
    let alloc = blaze_own::testing::heap().alloc();
    let ledger = Ledger::new(alloc);
    let trusted = signer(tape);
    let keys = [trusted.public()];
    let check = Ed25519Keys { namespace: NS, keys: &keys, ledger: &ledger };
    let mut world = world(tape, &trusted, alloc);
    // A forged origin: the same keys under other bytes, signed by a key not given.
    let forged = tape.below(6, "forged") == 0;
    if forged {
        let mut other = [0u8; 32];
        tape.fill(&mut other, "forger");
        other[0] |= 2;
        let forger = Signer::from_seed(&other);
        world.objects = world_from(&lies_records(&world.truth, alloc), &forger, alloc).objects;
    }
    if tape.below(5, "take away") == 0 {
        take_away(tape, &mut world);
    }
    let mood = if tape.below(2, "mood") == 0 { Mood::Calm } else { Mood::Hostile(u8::try_from(tape.below(6, "target")).expect("draw below 6")) };
    let mut limits = Limits::DEFAULT;
    if tape.below(4, "small limits") == 0 {
        limits.record_most = 100;
        limits.range_most = 64;
        limits.gap_most = u32::try_from(tape.below(64, "gap")).expect("draw below 64");
        limits.in_flight_most = 1 + u32::try_from(tape.below(4, "in flight")).expect("draw below 4");
    }
    let mut reader = Reader::new_in(NS, &check, limits, alloc);
    let mut now = 0;
    for _ in 0..1 + tape.below(3, "batches") {
        let keys = batch(tape, &world, alloc);
        let ran = run(tape, &mut reader, &world, &keys, mood, now, alloc)?;
        let whole = world.gone == 0 && !forged;
        if forged && ran.answers.iter().any(|(_, a, _)| !matches!(a, Answer::Unfetched(_))) {
            // Every answer from a forged head must be "not fetched": its found bytes are lies.
            judge(&ran, &world, false, now, &limits)?;
            return Err(Broke::Oracle("a forged head was believed".into()));
        }
        judge(&ran, &world, mood == Mood::Calm && whole, now, &limits)?;
        let _ = ran.steps;
        now = ran.ended_ns + 1;
    }
    Ok(())
}

fn lies_records<'a>(truth: &Truth<'_>, alloc: Alloc<'a>) -> Truth<'a> {
    let mut out = BTreeMap::new_in(alloc);
    for (k, v) in truth.iter() {
        out.insert(*k, v.iter().map(|b| b ^ 0x55).chain([7]).collect_in(alloc));
    }
    out
}

fn world_from<'a>(records: &Truth<'a>, signer: &Signer, alloc: Alloc<'a>) -> World<'a> {
    let refs: Vec<(RecordRef, &[u8]), Alloc<'_>> = records.iter().map(|(k, v)| (RecordRef { tag: TAG, key: *k }, v.as_slice())).collect_in(alloc);
    // std's `Vec` by path: blaze-cas's `seal_segment` writes into one (over the test heap).
    let mut out = std::vec::Vec::new_in(alloc);
    seal_segment(NS, &refs, &mut out).expect("seal");
    let objects = objects_of(publish(NS, 1, signer, &[out.as_slice()], 4, alloc).expect("publish"), alloc);
    World { objects, truth: records.clone(), gone: 0 }
}

/// The invariant: the remote read path verifies head signatures, wire sizes, byte ranges, and payload digests, returning only true bytes or typed misses and never hanging.
#[test]
fn the_read_path_answers_true_bytes_or_a_typed_miss_never_wrong_never_a_hang() {
    blaze_sim::check(Config::cases(300), |tape| case(tape, Plant::None));
}

#[test]
fn the_oracle_catches_a_payload_used_before_its_digest() {
    blaze_sim::control(Config::cases(300), Plant::None, Plant::PayloadBeforeDigest, "wrong bytes", case);
}

#[test]
fn the_oracle_catches_a_head_taken_unsigned() {
    blaze_sim::control(Config::cases(300), Plant::None, Plant::HeadUnsigned, "forged head was believed", case);
}

#[test]
fn the_oracle_catches_a_size_from_the_wire_asked_unchecked() {
    blaze_sim::control(Config::cases(300), Plant::None, Plant::SizeFromWire, "an ask past its limit", case);
}

#[test]
fn the_oracle_catches_a_range_off_by_one() {
    blaze_sim::control(Config::cases(300), Plant::None, Plant::RangeOffByOne, "was not found", case);
}

/// The layered store's write-through, crashed at any put: what the local store holds is only
/// ever the truth's bytes, and a restart finds the rest.
#[test]
fn a_crash_at_any_write_through_leaves_the_local_store_true() {
    blaze_sim::check(Config::cases(200), |tape| -> Result<(), Broke> {
        let alloc = blaze_own::testing::heap().alloc();
        let ledger = Ledger::new(alloc);
        let trusted = signer(tape);
        let keys = [trusted.public()];
        let check = Ed25519Keys { namespace: NS, keys: &keys, ledger: &ledger };
        let world = world(tape, &trusted, alloc);
        let wanted = batch(tape, &world, alloc);
        let crash_at = tape.index(wanted.len() + 1, "crash at");
        let mut local: Truth<'_> = BTreeMap::new_in(alloc);
        let mut puts = 0;
        // Boot one: a get per key, as the binary's store asks, until the crash.
        let mut reader = Reader::new_in(NS, &check, Limits::DEFAULT, alloc);
        let mut now = 0;
        'boot: for k in wanted.iter() {
            if local.contains_key(k) {
                continue;
            }
            let ran = run(tape, &mut reader, &world, core::slice::from_ref(k), Mood::Hostile(u8::try_from(tape.below(6, "target")).expect("draw below 6")), now, alloc)?;
            now = ran.ended_ns + 1;
            if let Some(bytes) = &ran.answers[0].2 {
                if puts == crash_at {
                    break 'boot;
                }
                // One put is one whole record or none (the store publishes a file whole).
                local.insert(*k, bytes.clone());
                puts += 1;
            }
        }
        for (k, v) in local.iter() {
            if world.truth.get(k) != Some(v) {
                return Err(Broke::Oracle("the local store holds bytes the origin's truth does not".into()));
            }
        }
        // Boot two, calm: every held key is found, locally or from the origin.
        let mut reader = Reader::new_in(NS, &check, Limits::DEFAULT, alloc);
        for k in wanted.iter() {
            if local.contains_key(k) {
                continue;
            }
            let start = now;
            let ran = run(tape, &mut reader, &world, core::slice::from_ref(k), Mood::Calm, start, alloc)?;
            now = ran.ended_ns + 1;
            judge(&ran, &world, true, start, &Limits::DEFAULT)?;
        }
        Ok(())
    });
}

fn trusted_world(seed: u8, records: usize) -> (Signer, Objects<'static>, Truth<'static>) {
    let alloc = blaze_own::testing::heap().alloc();
    let signer = Signer::from_seed(&[seed; 32]);
    let mut truth = BTreeMap::new_in(alloc);
    for i in 0..records {
        truth.insert(ContentId::of("test key", &crate::wide(i).to_le_bytes()), vec_in![alloc; i.to_le_bytes()[0]; 1 + i % 50]);
    }
    let w = world_from(&truth, &signer, alloc);
    (signer, w.objects, truth)
}

fn head_bytes<'a>(objects: &Objects<'a>) -> Vec<u8, Alloc<'a>> {
    objects["head"].clone()
}

#[test]
fn a_manifest_needs_a_full_header_and_the_signed_generation() {
    let alloc = blaze_own::testing::heap().alloc();
    let mut bytes = LinearGuard::new(cap::Vec::<u8>::new(), |v| v.drop_with(alloc));
    assert!(form::encode_manifest(NS, 1, &[], |chunk| with alloc = alloc { bytes.try_extend_from_slice(chunk) }).is_ok());
    for len in [0, form::MANIFEST_HEADER - 1, form::MANIFEST_HEADER] {
        let manifest = ContentId::of(form::MANIFEST_DOMAIN, &bytes[..len]);
        let head = Head { namespace: NS, generation: 2, manifest, manifest_len: crate::wide(len), signer: PublicKey([0; 32]) };
        assert!(matches!(form::decode_manifest(&bytes[..len], &head, |_| Ok(())), Err(Refused::Malformed { .. })));
    }
}

#[test]
fn a_batch_cannot_be_replaced_or_dispatch_after_its_deadline() {
    let alloc = blaze_own::testing::heap().alloc();
    let ledger = Ledger::new(alloc);
    let check = Ed25519Keys { namespace: NS, keys: &[], ledger: &ledger };
    let mut reader = Reader::new_in(NS, &check, Limits::DEFAULT, alloc);
    let mut asks = LinearGuard::new(cap::Vec::<Ask>::new(), |v| v.drop_with(alloc));
    reader.begin(&[ContentId([1; 32])], 0).expect("first batch");
    assert_eq!(reader.begin(&[], 0), Err(super::BatchError::Busy));
    assert_eq!(reader.poll(Limits::DEFAULT.batch_ns, |ask| with alloc = alloc { asks.try_push(ask).map_err(|error| error.why) }), Poll::Done);
    assert!(asks.is_empty());
    assert!(matches!(reader.answer(0), Answer::Unfetched(super::Unfetched::Late { .. })));
    reader.begin(&[ContentId([2; 32])], Limits::DEFAULT.batch_ns).expect("next batch");
    assert!(matches!(reader.poll(Limits::DEFAULT.batch_ns, |ask| with alloc = alloc { asks.try_push(ask).map_err(|error| error.why) }), Poll::Waiting { .. }));
    let ask = asks.as_slice()[0];
    asks.clear();
    assert_eq!(reader.poll(ask.deadline_ns - 1, |ask| with alloc = alloc { asks.try_push(ask).map_err(|error| error.why) }), Poll::Waiting { until: ask.deadline_ns });
    assert!(asks.is_empty());
    reader.with_pending_buffers(&[ask.id.wrapping_add(1), ask.id, ask.id], alloc, |batch| {
        assert_eq!(batch.len(), 1);
        assert_eq!(batch[0].id, ask.id);
    }).expect("rank live slots");
    reader.replied(ask.id, Ok(0), ask.deadline_ns);
    assert_eq!(reader.poll(ask.deadline_ns, |ask| with alloc = alloc { asks.try_push(ask).map_err(|error| error.why) }), Poll::Done);
    assert!(matches!(reader.answer(0), Answer::Unfetched(super::Unfetched::Late { .. })));
    let mut reader = Reader::new_in(NS, &check, Limits { asks_most: 0, ..Limits::DEFAULT }, alloc);
    reader.begin(&[ContentId([2; 32])], 0).expect("no requests");
    assert_eq!(reader.poll(0, |ask| with alloc = alloc { asks.try_push(ask).map_err(|error| error.why) }), Poll::Done);
    assert!(matches!(reader.answer(0), Answer::Unfetched(super::Unfetched::Limit { .. })));
}

#[test]
fn a_head_signed_by_a_key_not_given_is_refused() {
    let (_, objects, _) = trusted_world(1, 10);
    let ledger = Ledger::new(blaze_own::testing::heap().alloc());
    let other = Signer::from_seed(&[2; 32]).public();
    let check = Ed25519Keys { namespace: NS, keys: &[other], ledger: &ledger };
    assert!(matches!(Head::decode(&head_bytes(&objects), NS, &check), Err(Refused::Signature { why: SignatureWhy::UnknownSigner, .. })));
}

#[test]
fn a_head_with_any_byte_flipped_is_refused() {
    let (signer, objects, _) = trusted_world(1, 10);
    let ledger = Ledger::new(blaze_own::testing::heap().alloc());
    let keys = [signer.public()];
    let check = Ed25519Keys { namespace: NS, keys: &keys, ledger: &ledger };
    let head = head_bytes(&objects);
    assert!(Head::decode(&head, NS, &check).is_ok());
    for at in 0..HEAD_LEN {
        let mut bad = head.clone();
        bad[at] ^= 0x10;
        assert!(Head::decode(&bad, NS, &check).is_err(), "a head with byte {at} flipped was taken");
    }
}

#[test]
fn a_head_of_another_namespace_is_refused() {
    let (signer, objects, _) = trusted_world(1, 3);
    let ledger = Ledger::new(blaze_own::testing::heap().alloc());
    let keys = [signer.public()];
    let check = Ed25519Keys { namespace: Namespace(77), keys: &keys, ledger: &ledger };
    assert!(matches!(Head::decode(&head_bytes(&objects), Namespace(77), &check), Err(Refused::Namespace { .. })));
}

/// A head signed by a trusted key that names a manifest past the bound is refused before any
/// buffer is sized from it.
#[test]
fn a_signed_head_naming_a_huge_manifest_is_refused_before_allocating() {
    let alloc = blaze_own::testing::heap().alloc();
    let ledger = Ledger::new(alloc);
    let signer = Signer::from_seed(&[3; 32]);
    let keys = [signer.public()];
    let check = Ed25519Keys { namespace: NS, keys: &keys, ledger: &ledger };
    let head = Head { namespace: NS, generation: 1, manifest: ContentId([9; 32]), manifest_len: u64::MAX, signer: signer.public() };
    let bytes = head.encode(|domain, body| signer.sign(domain, body, alloc));
    assert!(matches!(Head::decode(&bytes, NS, &check), Err(Refused::TooLarge { what: "the manifest's length", .. })));
}

/// A manifest whose digest matches but says it holds four billion rows: refused by its bound,
/// never sized from.
#[test]
fn a_manifest_claiming_too_many_rows_is_refused() {
    let alloc = blaze_own::testing::heap().alloc();
    let mut bytes: Vec<u8, Alloc<'_>> = Vec::new_in(alloc);
    bytes.extend_from_slice(b"BLRM");
    bytes.extend_from_slice(&form::FORMAT.to_le_bytes());
    bytes.extend_from_slice(&NS.0.to_le_bytes());
    bytes.extend_from_slice(&u32::MAX.to_le_bytes());
    bytes.extend_from_slice(&[0; 12]);
    let head = Head { namespace: NS, generation: 1, manifest: ContentId::of(form::MANIFEST_DOMAIN, &bytes), manifest_len: crate::wide(bytes.len()), signer: PublicKey([0; 32]) };
    assert!(matches!(form::decode_manifest(&bytes, &head, |_| Ok(())), Err(Refused::TooLarge { what: "its rows", .. })));
    // And one byte changed under the same head is refused by its digest first.
    bytes[20] = 1;
    assert!(matches!(form::decode_manifest(&bytes, &head, |_| Ok(())), Err(Refused::Digest { .. })));
}

#[test]
fn summaries_fetched_separately_still_share_one_prefix_budget() {
    let alloc = blaze_own::testing::heap().alloc();
    let rows = [1u8, 2].map(|id| Row {
        segment: ContentId([id; 32]), len: 176, index_at: 128, count: 0, pages: 0,
        page_entries: 8, summary: ContentId([0; 32]), summary_len: form::SUMMARY_MOST,
        wire_len: crate::wire_segment::WIRE_MIN_LEN,
    });
    let mut bytes = LinearGuard::new(cap::Vec::<u8>::new(), |v| v.drop_with(alloc));
    assert!(form::encode_manifest(NS, 1, &rows, |chunk| with alloc = alloc { bytes.try_extend_from_slice(chunk) }).is_ok());
    let head = Head {
        namespace: NS, generation: 1, manifest: ContentId::of(form::MANIFEST_DOMAIN, &bytes),
        manifest_len: crate::wide(bytes.len()), signer: PublicKey([0; 32]),
    };
    assert!(matches!(form::decode_manifest(&bytes, &head, |_| Ok(())),
        Err(Refused::TooLarge { most: form::PREFIX_MOST, .. })));
}

/// A summary whose filter length runs past its bytes is refused, not read past.
#[test]
fn a_summary_whose_lengths_disagree_is_refused() {
    let alloc = blaze_own::testing::heap().alloc();
    let mut keys: Vec<ContentId, Alloc<'_>> = (0..20u64).map(|i| ContentId::of("k", &i.to_le_bytes())).collect_in(alloc);
    keys.sort_unstable();
    let digests = [ContentId([1; 32]), ContentId([2; 32]), ContentId([3; 32])];
    assert!(form::encode_summary(ContentId([5; 32]), &keys, 0, &digests, alloc).is_err());
    assert!(form::encode_summary(ContentId([5; 32]), &keys, 8, &digests[..2], alloc).is_err());
    let bytes = form::encode_summary(ContentId([5; 32]), &keys, 8, &digests, alloc).expect("valid summary").bytes;
    let mut bad = Vec::from_slice_in(bytes.as_slice(), alloc);
    bad[52..56].copy_from_slice(&u32::MAX.to_le_bytes());
    let row = Row { segment: ContentId([5; 32]), len: 0, index_at: 0, count: 20, pages: 3, page_entries: 8, summary: ContentId::of(form::SUMMARY_DOMAIN, &bad), summary_len: crate::wide(bad.len()), wire_len: 0 };
    assert!(matches!(Summary::decode(&bad, &row, alloc), Err(Refused::Malformed { .. })));
    let row = Row { summary: ContentId::of(form::SUMMARY_DOMAIN, &bytes), summary_len: crate::wide(bytes.len()), ..row };
    let summary = Summary::decode(&bytes, &row, alloc).expect("the honest summary");
    assert_eq!(summary.page_digest(u32::MAX), None);
    assert_eq!(summary.page_digest(2), Some(digests[2]));
    for (i, k) in keys.iter().enumerate() {
        assert!(summary.may_hold(k));
        assert_eq!(summary.page_of(k), Some(u32::try_from(i / 8).expect("small page number")));
    }
}

/// An index entry (digest-checked: a trusted builder's bug or a stolen key) that places its
/// payload past the segment's payloads is refused, never read from.
#[test]
fn an_entry_placing_its_payload_outside_the_payloads_is_refused() {
    let alloc = blaze_own::testing::heap().alloc();
    let k = ContentId([4; 32]);
    let entry = blaze_cas::plain::Entry { key: k, tag: TAG, at: 1 << 30, len: 16, crc: 0 };
    // std's `Vec` by path: blaze-cas's `Entry::encode_into` writes into one (over the test heap).
    let mut page = std::vec::Vec::new_in(alloc);
    entry.encode_into(&mut page);
    page.extend_from_slice(&[0; 32]);
    let row = Row { segment: ContentId([6; 32]), len: 0, index_at: 4096, count: 1, pages: 1, page_entries: 1, summary: ContentId([0; 32]), summary_len: 0, wire_len: 0 };
    assert!(matches!(form::lookup(&page, &row, 0, &k), Err(Refused::Malformed { what: "an entry places its payload outside the segment's payloads", .. })));
}

/// Format 1 objects (heads, manifests, summaries) are refused with `Refused::Format` (rule 26).
#[test]
fn previous_format_is_refused() {
    let heap = blaze_own::testing::heap().alloc();
    let ledger = Ledger::new(heap);
    let signer = Signer::from_seed(&[3; 32]);
    let keys = [signer.public()];
    let check = Ed25519Keys { namespace: NS, keys: &keys, ledger: &ledger };
    let head = Head { namespace: NS, generation: 1, manifest: ContentId([9; 32]), manifest_len: crate::wide(form::MANIFEST_HEADER), signer: signer.public() };
    let mut head_v1 = head.encode(|domain, body| signer.sign(domain, body, heap));
    head_v1[4..8].copy_from_slice(&1u32.to_le_bytes());
    assert!(matches!(Head::decode(&head_v1, NS, &check), Err(Refused::Format { found: 1, wanted: form::FORMAT, .. })));

    let arena = blaze_own::Inline::<65536>::new();
    let erased = Erased::new(&arena);
    let alloc = erased.handle();
    let mut manifest_v1 = LinearGuard::new(cap::Vec::<u8>::new(), |v| v.drop_with(alloc));
    assert!(form::encode_manifest(NS, 1, &[], |chunk| with alloc = alloc { manifest_v1.try_extend_from_slice(chunk) }).is_ok());
    manifest_v1.as_mut_slice()[4..8].copy_from_slice(&1u32.to_le_bytes());
    let mhead = Head { namespace: NS, generation: 1, manifest: ContentId::of(form::MANIFEST_DOMAIN, manifest_v1.as_slice()), manifest_len: crate::wide(manifest_v1.len()), signer: signer.public() };
    assert!(matches!(form::decode_manifest(manifest_v1.as_slice(), &mhead, |_| Ok(())), Err(Refused::Format { found: 1, wanted: form::FORMAT, .. })));

    let mut summary_v1 = form::encode_summary(ContentId([5; 32]), &[], 8, &[], alloc).expect("empty summary").bytes;
    summary_v1.as_mut_slice()[4..8].copy_from_slice(&1u32.to_le_bytes());
    let row = Row {
        segment: ContentId([5; 32]),
        len: 176,
        index_at: 128,
        count: 0,
        pages: 0,
        page_entries: 8,
        summary: ContentId::of(form::SUMMARY_DOMAIN, summary_v1.as_slice()),
        summary_len: crate::wide(summary_v1.len()),
        wire_len: crate::wire_segment::WIRE_MIN_LEN,
    };
    assert!(matches!(Summary::decode(summary_v1.as_slice(), &row, alloc), Err(Refused::Format { found: 1, wanted: form::FORMAT, .. })));
}

/// No name built for any digest holds anything but `[a-z0-9-]`: nothing fetched can steer a
/// path out of the origin.
#[test]
fn every_object_name_stays_inside_its_namespace() {
    blaze_sim::check(Config::cases(200), |tape| {
        let id = key(tape);
        for object in [Object::Head, Object::Manifest(id), Object::Segment(id), Object::SegmentWire(id), Object::Summary(id), Object::Index(id)] {
            let name = object.name();
            assert!(name.as_str().bytes().all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-'), "{}", name.as_str());
            assert!(!name.as_str().is_empty() && name.as_str().len() <= 73);
        }
    });
}

/// Keys the origin lacks cost no index or payload request: the filters and fences answer them.
/// The counts quoted in remote-read.md come from this test's output.
#[test]
fn absent_keys_cost_no_page_request_and_held_ones_one_page_and_one_range() {
    let (signer, objects, truth) = trusted_world(5, 2000);
    let world = World { objects, truth, gone: 0 };
    let alloc = blaze_own::testing::heap().alloc();
    let ledger = Ledger::new(alloc);
    let keys = [signer.public()];
    let check = Ed25519Keys { namespace: NS, keys: &keys, ledger: &ledger };
    let mut reader = Reader::new_in(NS, &check, Limits::DEFAULT, alloc);
    let absent: Vec<ContentId, Alloc<'_>> = (0..1000u64).map(|i| ContentId::of("absent", &i.to_le_bytes())).collect_in(alloc);
    let mut origin = MapOrigin { objects: &world.objects };
    let mut clock = 0u64;
    let mut tick = || {
        clock += 1;
        clock
    };
    fetch(&mut reader, &mut origin, &mut tick, &absent, alloc).expect("fetch");
    let r = reader.report();
    std::println!("1000 absent keys: {} asks (head {}, manifest {}, summary {}, page {}, payload {}), {} bytes", r.asks, r.head_asks, r.manifest_asks, r.summary_asks, r.page_asks, r.payload_asks, r.bytes_fetched);
    assert_eq!(r.absent, 1000);
    assert!(r.page_asks <= 12, "absent keys asked {} pages: the filter lets about 1 in 256 through", r.page_asks);
    let held: Vec<ContentId, Alloc<'_>> = world.truth.keys().copied().take(1).collect_in(alloc);
    let before = reader.report();
    fetch(&mut reader, &mut origin, &mut tick, &held, alloc).expect("fetch");
    let r = reader.report();
    std::println!("1 held key after: {} more asks ({} page, {} payload)", r.asks - before.asks, r.page_asks - before.page_asks, r.payload_asks - before.payload_asks);
    assert_eq!((r.found, r.asks - before.asks), (1, 2), "a held key: one index page and one payload range");
    let summary_bytes: usize = world.objects.iter().filter(|(n, _)| n.starts_with("sum-")).map(|(_, b)| b.len()).sum();
    std::println!("summary of 2000 records: {summary_bytes} bytes ({:.1} bits a key)", f64::from(u32::try_from(summary_bytes).expect("small test summary")) * 8.0 / 2000.0);
}

struct MapOrigin<'o, 'a> {
    objects: &'o Objects<'a>,
}

impl super::Origin for MapOrigin<'_, '_> {
    fn read(&mut self, object: &Object, at: u64, into: &mut [u8], _deadline_ns: u64) -> Result<usize, OriginError> {
        let bytes = self.objects.get(object.name().as_str()).ok_or(OriginError::Missing)?;
        let from = usize::try_from(at).unwrap_or(bytes.len()).min(bytes.len());
        let to = from.saturating_add(into.len()).min(bytes.len());
        into[..to - from].copy_from_slice(&bytes[from..to]);
        Ok(to - from)
    }
}

/// A batch of every held key coalesces adjacent payloads: fewer ranges than keys.
#[test]
fn a_batch_of_adjacent_payloads_is_few_ranges() {
    let (signer, objects, truth) = trusted_world(6, 300);
    let alloc = blaze_own::testing::heap().alloc();
    let ledger = Ledger::new(alloc);
    let keys = [signer.public()];
    let check = Ed25519Keys { namespace: NS, keys: &keys, ledger: &ledger };
    let mut reader = Reader::new_in(NS, &check, Limits::DEFAULT, alloc);
    let all: Vec<ContentId, Alloc<'_>> = truth.keys().copied().collect_in(alloc);
    let mut origin = MapOrigin { objects: &objects };
    let mut clock = 0u64;
    fetch(&mut reader, &mut origin, &mut || {
        clock += 1;
        clock
    }, &all, alloc)
    .expect("fetch");
    let r = reader.report();
    std::println!("300 held keys in one batch: {} asks ({} payload ranges), {} bytes fetched for {} used", r.asks, r.payload_asks, r.bytes_fetched, r.bytes_used);
    assert_eq!(r.found, 300);
    assert_eq!(r.payload_asks, 1, "300 small adjacent payloads are one range");
    for (i, k) in all.iter().enumerate() {
        assert_eq!(reader.found(i), Some(truth[k].as_slice()));
    }
}

struct ParallelBatchOrigin<'o, 'a> {
    inner: MapOrigin<'o, 'a>,
    batch_calls: usize,
    max_batch: usize,
}

impl super::Origin for ParallelBatchOrigin<'_, '_> {
    fn read(&mut self, object: &Object, at: u64, into: &mut [u8], deadline_ns: u64) -> Result<usize, OriginError> {
        self.inner.read(object, at, into, deadline_ns)
    }

    fn read_batch(
        &mut self,
        reads: &mut [super::BatchRead<'_>],
        clock: &mut dyn FnMut() -> u64,
        outcomes: &mut [super::BatchOutcome],
    ) {
        self.batch_calls += 1;
        self.max_batch = self.max_batch.max(reads.len());
        for (req, out) in reads.iter_mut().zip(outcomes.iter_mut()) {
            let result = self.read(&req.object, req.at, req.into, req.deadline_ns);
            *out = super::BatchOutcome { result, at_ns: clock() };
        }
    }
}

/// Multi-ask waves (index pages, payload ranges) are dispatched together via `Origin::read_batch`
/// and produce byte-identical answers to serial `Origin::read`.
#[test]
fn fetch_dispatches_multi_ask_waves_through_read_batch() {
    let (signer, objects, truth) = trusted_world(9, 200);
    let alloc = blaze_own::testing::heap().alloc();
    let ledger = Ledger::new(alloc);
    let keys = [signer.public()];
    let check = Ed25519Keys { namespace: NS, keys: &keys, ledger: &ledger };
    let mut all = Vec::with_capacity_in(truth.len(), alloc);
    for &k in truth.keys() {
        all.push(k);
    }

    // Use tight gap/range limits so payload fetches split into multiple ranged asks in one wave.
    let limits = Limits { gap_most: 0, range_most: 256, ..Limits::DEFAULT };

    let mut serial_reader = Reader::new_in(NS, &check, limits, alloc);
    let mut serial_origin = MapOrigin { objects: &objects };
    let mut c1 = 0u64;
    fetch(&mut serial_reader, &mut serial_origin, &mut || { c1 += 1; c1 }, &all, alloc).expect("serial fetch");

    let mut par_reader = Reader::new_in(NS, &check, limits, alloc);
    let mut par_origin = ParallelBatchOrigin { inner: MapOrigin { objects: &objects }, batch_calls: 0, max_batch: 0 };
    let mut c2 = 0u64;
    fetch(&mut par_reader, &mut par_origin, &mut || { c2 += 1; c2 }, &all, alloc).expect("parallel fetch");

    assert!(par_origin.batch_calls >= 1, "expected multi-ask wave to dispatch through read_batch");
    assert!(par_origin.max_batch >= 2, "expected batch size >= 2, got {}", par_origin.max_batch);
    assert_eq!(par_reader.report().found, u32::try_from(all.len()).expect("small test batch"));
    for (i, k) in all.iter().enumerate() {
        assert_eq!(par_reader.found(i), serial_reader.found(i), "key {i} differs between serial and batch");
        assert_eq!(par_reader.found(i), Some(truth[k].as_slice()));
    }
}
