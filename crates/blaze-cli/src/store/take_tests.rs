//! The take of a published set (store/take.rs), on bstd's simulated world: home A publishes its
//! toolchain's records to the folder origin `o` in many small segments; developer homes take it.
//!
//! 1. A fresh home takes the set whole, once: N records taken, none already there, every one a
//!    LOCAL record under its own tag, the root naming all N; its next command asks the origin
//!    nothing (within the window); past the window one head read, nothing taken.
//! 2. A flipped payload byte is refused by name, nothing rooted; the planted take that checks
//!    no digest takes it, and the oracle says so (a control).
//! 3. A take stopped at any record, its home's syncs failing or not, then a crash: the root is
//!    absent or names the set whole (never half a root), and the next command finishes the take
//!    (a DST; the planted take that names the root after each segment is caught).
//! 4. With no key named, a set signed by a key blaze does not carry is refused: nothing taken.

use blaze_cas::Key as CasKey;
use blaze_cas::plain::Namespace;
use blaze_ids::ContentId;
use blaze_remote::PublicKey;
use blaze_remote::read::{Refused, SignatureWhy, Unfetched};
use blaze_remote::trust::Signer;
use blaze_sim::{Broke, Config, Tape};
use bstd::cx::Cx;
use bstd::fs::{Content, Dir, FsKind, ReadWrite};
use bstd::io::{Io, Limits, SimWorld};
use bstd::mem::TASK_FRAME;
use bstd::test::BUDGET;
use core::time::Duration;

use blaze_keyed::kind::ReservedTag;
use super::super::published::folder::{self, Order};
use super::super::published;
use super::super::published_e2e_tests::{N, Planted, SEED, TOOLCHAIN, contains, developer_home, path, plant, planted, set_name, set_path};
use super::super::roots::RootName;
use super::super::{CommandLent, FolderOrigin};
use super::{FRESH_NS, How, SegmentWhy, TakeError, TakePlant, Taken, take_from};

/// Why these tests drop an error on purpose ([`bstd::error::ignored`]).
#[derive(Clone, Copy)]
enum TestIgnore {
    /// A take a planted stop or failed sync may end either way, before the crash.
    CrashNext,
    /// The error is the words of the oracle's finding: blaze-sim's `Broke::Oracle` holds text by
    /// design (its shrunk case prints it), so the error is formatted into it and ended.
    InOracleText,
}

impl bstd::error::Why for TestIgnore {
    fn id(self) -> &'static str {
        match self {
            TestIgnore::CrashNext => "crash-next: the take is stopped by the plant or a failed sync and the world crashes next; the oracle reads the store's root, not the take's answer",
            TestIgnore::InOracleText => "in-oracle-text: the error is formatted into blaze-sim's Broke::Oracle, which holds text by design, and the case fails with it",
        }
    }
}

/// Payload bytes a segment of the test's set holds at most: the records' 80 to 600 bytes make
/// about ten segments of the 24.
pub(super) const SMALL_SEGMENTS: u64 = 1024;

pub(super) fn set_id() -> ContentId {
    let hex = TOOLCHAIN.hex();
    set_name(&hex).id()
}

/// A's set, published to the folder origin `origin` in segments of `segment_bytes`: the
/// objects written, by name.
pub(super) fn publish_sized(io: &Io, cx: &Cx, lent: &CommandLent, origin: &str, segment_bytes: u64) -> std::vec::Vec<(std::string::String, std::vec::Vec<u8>)> {
    let fs = io.need_fs().expect("files");
    let root = match fs.root().make_dir_synced(cx, &path(origin)) {
        Ok(dir) => dir,
        Err(error) if error.kind == FsKind::Exists => fs.root().subdir(&path(origin)),
        Err(error) => panic!("the origin's folder: {error}"),
    };
    let mut walked = std::vec::Vec::new_in(*lent.alloc());
    published::walk_toolchain(lent, TOOLCHAIN, &mut walked).expect("A's walk");
    let hex = TOOLCHAIN.hex();
    let set = set_name(&hex);
    let dir = folder::set_dir(cx, &root, &set).expect("the set's folder");
    let erased = blaze_own::Erased::new(cx.frame());
    let plan = folder::plan_sized(cx, &dir, &set, &walked, &Signer::from_seed(&SEED), segment_bytes, erased.handle()).expect("A's plan");
    folder::write(cx, &dir, &plan, Order::HeadLast, usize::MAX).expect("A's write");
    plan.objects.iter().map(|sealed| (sealed.object.name().as_str().to_owned(), sealed.bytes.to_vec())).collect()
}

/// The fixture: A's N public and M private records, published to `o` in small segments.
pub(super) struct World {
    pub io: Io,
    pub records: Planted,
    pub objects: std::vec::Vec<(std::string::String, std::vec::Vec<u8>)>,
}

pub(super) fn world(seed: u64) -> World {
    let io = Io::simulated(SimWorld::new(seed, Limits::USUAL));
    let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
    let records = planted(0..N, 8);
    let objects = {
        let (_a, lent) = plant(&io, &cx, "/a", &records, false);
        publish_sized(&io, &cx, &lent, "o", SMALL_SEGMENTS)
    };
    World { io, records, objects }
}

impl World {
    fn cx(&self) -> Cx {
        self.io.cx(BUDGET, TASK_FRAME).expect("a root context")
    }

    fn dir(&self, cx: &Cx) -> Dir<ReadWrite> {
        self.io.need_fs().expect("files").open_dir(cx, &path(&set_path("o"))).expect("the set's folder")
    }

    /// The set taken from the folder into `lent`, A's key named.
    fn take(&self, cx: &Cx, lent: &CommandLent, plant: TakePlant) -> Result<Taken, TakeError> {
        self.take_trusting(cx, lent, &[Signer::from_seed(&SEED).public()], plant)
    }

    fn take_trusting(&self, cx: &Cx, lent: &CommandLent, keys: &[PublicKey], plant: TakePlant) -> Result<Taken, TakeError> {
        let clock = self.io.need_clock().expect("a clock");
        let dir = self.dir(cx);
        take_from(&mut FolderOrigin { cx, folder: &dir }, keys, set_id(), lent, TOOLCHAIN, &clock, plant)
    }

    fn total_bytes(&self) -> u64 {
        self.records.public.iter().map(|(_, bytes)| bstd::int::Cast::<usize, u64>::widen(bytes.len())).sum()
    }
}

/// Whether the toolchain's root is named in `lent`.
pub(super) fn rooted(lent: &CommandLent) -> bool {
    lent.root_named(RootName::toolchain(TOOLCHAIN).as_str()).is_some()
}

/// The set as `lent` holds it: `Ok(None)` with no root; `Ok(Some(n))` with a root naming `n`
/// records, each held; an oracle's word when a record is held with other bytes or the root
/// names one the store does not hold.
pub(super) fn named_by_root(lent: &CommandLent, records: &Planted) -> Result<Option<usize>, Broke> {
    if !rooted(lent) {
        return Ok(None);
    }
    let mut walked = std::vec::Vec::new_in(*lent.alloc());
    published::walk_toolchain(lent, TOOLCHAIN, &mut walked).map_err(|why| {
        let finding = format!("the toolchain's root names what the store cannot give: {why}");
        bstd::error::ignored(why, TestIgnore::InOracleText);
        Broke::Oracle(finding)
    })?;
    for record in walked.iter() {
        let Some((_, want)) = records.public.iter().find(|(key, _)| *key == record.key) else {
            return Err(Broke::Oracle("the toolchain's root names a record the set does not hold".into()));
        };
        if record.bytes != want.as_slice() {
            return Err(Broke::Oracle("a record taken with other bytes than the set's".into()));
        }
        if record.namespace != Namespace::LOCAL || !ReservedTag::Drive.is(record.tag) {
            return Err(Broke::Oracle("a record taken in another namespace or under another tag".into()));
        }
    }
    Ok(Some(walked.len()))
}

#[test]
fn a_fresh_home_takes_the_set_whole_once_and_its_next_command_asks_nothing() {
    let world = world(61);
    let cx = world.cx();
    let segments = world.objects.iter().filter(|(name, _)| name.starts_with("seg-")).count();
    let wire_segments = world.objects.iter().filter(|(name, _)| name.starts_with("segz-")).count();
    assert!(segments >= 4, "the set is cut into {segments} segments: the take's segment loop is not exercised");
    assert_eq!(wire_segments, segments, "each segment has a BZS1 wire object");
    let raw_seg_bytes: usize = world.objects.iter().filter(|(name, _)| name.starts_with("seg-")).map(|(_, b)| b.len()).sum();
    let wire_seg_bytes: usize = world.objects.iter().filter(|(name, _)| name.starts_with("segz-")).map(|(_, b)| b.len()).sum();
    assert!(wire_seg_bytes < raw_seg_bytes, "BZS1 wire segments ({wire_seg_bytes} B) should be smaller than raw segments ({raw_seg_bytes} B)");
    let total = world.total_bytes();
    // 1. The first command: everything taken, nothing already there.
    {
        let (_b, lent) = developer_home(&world.io, &cx, "/b", 6);
        assert!(!rooted(&lent), "a fresh home holds the toolchain's root");
        let taken = world.take(&cx, &lent, TakePlant::NONE).expect("B takes the set");
        std::eprintln!("blaze: {taken}");
        assert_eq!((taken.how, taken.records, taken.already, taken.bytes, taken.generation, taken.head_reads), (How::Took, N, 0, total, 1, 0));
        // Fresh home fetches the prefix directly in 1 RTT (its leading HEAD_LEN bytes hold the
        // head), then each segment whole in one read (each under 8 MiB).
        assert_eq!(bstd::int::idx(taken.reads), 1 + segments, "reads of the origin");
        let line = taken.to_string();
        assert!(line.starts_with("published: set "), "{line}");
        assert!(line.contains(&format!(" generation 1: {N} records, {total} bytes taken in ")), "{line}");
        assert!(line.contains(" ms (verify ") && line.ends_with(" ms); 0 already here; peer: off (not tried: a folder origin, a simulated command or no network)"), "{line}");
        assert_eq!(taken.peer, super::PeerUse::NotTried, "a folder origin asks no peer");
        assert_eq!(named_by_root(&lent, &world.records), Ok(Some(bstd::int::idx(N))), "the root names the set whole");
        for (key, _) in &world.records.private {
            assert!(lent.get(&CasKey(*key)).expect("a get").is_none(), "a private record reached B");
        }
        assert_eq!(published::seen(&lent, &set_id()).expect("seen").generation, 1, "B's floor");
    }
    // 2. The next command, a new open of the same home within the window: nothing asked.
    {
        let (_b, lent) = developer_home(&world.io, &cx, "/b", 7);
        let taken = world.take(&cx, &lent, TakePlant::NONE).expect("the next command");
        assert!(matches!(taken.how, How::Fresh { .. }), "{taken:?}");
        assert_eq!((taken.reads, taken.head_reads, taken.records, taken.already), (0, 0, 0, 0), "the next command read the origin");
        assert_eq!(named_by_root(&lent, &world.records), Ok(Some(bstd::int::idx(N))));
    }
    // 3. Past the window: the head asked once, nothing else; then the window starts again.
    let clock = world.io.need_clock().expect("a clock");
    clock.sleep(&cx, Duration::from_nanos(FRESH_NS + 1)).expect("the window passes");
    {
        let (_b, lent) = developer_home(&world.io, &cx, "/b", 8);
        let taken = world.take(&cx, &lent, TakePlant::NONE).expect("a command past the window");
        assert_eq!((taken.how, taken.head_reads, taken.reads, taken.records), (How::Current, 1, 1, 0), "past the window");
        let again = world.take(&cx, &lent, TakePlant::NONE).expect("the command after it");
        assert!(matches!(again.how, How::Fresh { .. }) && again.reads == 0, "the window did not start again: {again:?}");
    }
}

#[test]
fn a_set_signed_by_a_key_blaze_does_not_carry_is_refused_with_no_key_named() {
    let world = world(67);
    let cx = world.cx();
    let (_b, lent) = developer_home(&world.io, &cx, "/b", 6);
    match world.take_trusting(&cx, &lent, &[], TakePlant::NONE) {
        Err(TakeError::Read(Unfetched::Refused(Refused::Signature { why: SignatureWhy::UnknownSigner, .. }))) => {}
        refused => panic!("a set of an unknown signer: {refused:?}"),
    }
    assert!(!rooted(&lent), "a refused set was rooted");
    assert!(world.records.public.iter().all(|(key, _)| lent.get(&CasKey(*key)).expect("a get").is_none()), "a refused set's record was put");
}

fn harness<E: core::fmt::Display>(what: &str, #[blaze::consumes] error: E) -> Broke {
    Broke::Harness(said(what, error))
}

/// `what: error` as text, the error taken by value and ended with it: the words a harness
/// failure is told in, where it is kept before it can be returned (an `Origin`'s `fault_err`).
fn said<E: core::fmt::Display>(what: &str, #[blaze::consumes] error: E) -> std::string::String {
    format!("{what}: {error}")
}

/// Forge a `BZS1` wire object for `raw_segment` with one payload byte flipped while preserving
/// the original `BLPS` digest in the `BZS1` header AND exact wire length (when possible) or
/// testing raw wire corruption.
///
/// Even a syntactically valid `BZS1` carrying a forged payload and claiming the original digest
/// is caught by `check_segment` (`unverified == false`) and accepted by `unverified == true`,
/// proving the oracle catches a take that skips `check_segment`.
fn forge_wire_with_flipped_payload(raw_segment: &[u8], value: &[u8], byte_idx: usize) -> Result<blaze_own::Vec<u8, super::StoreAlloc>, Broke> {
    let alloc = blaze_own::testing::heap().alloc();
    let orig = blaze_cas::plain::check_segment(raw_segment).map_err(|e| harness("check original segment", e))?;
    let count = bstd::int::idx(orig.count);
    let index_at = usize::try_from(orig.index_at).expect("fixture offset");
    use blaze_run::guarded::GuardedVec;
    let mut records = GuardedVec::with_capacity_in(count, alloc);
    let mut flipped_one = false;
    for i in 0..count {
        let off = index_at + i * blaze_cas::plain::ENTRY;
        let entry = blaze_cas::plain::Entry::decode(&raw_segment[off..off + blaze_cas::plain::ENTRY]).map_err(|e| Broke::Harness(e.into()))?;
        let start = usize::try_from(entry.at).expect("record offset");
        let mut payload = GuardedVec::from_slice_in(&raw_segment[start..start + bstd::int::idx(entry.len)], alloc);
        if !flipped_one && payload.as_slice() == value {
            payload.as_mut_slice()[byte_idx] ^= 0x40;
            flipped_one = true;
        }
        records.push((blaze_keyed::exec::RecordRef { key: entry.key, tag: entry.tag }, payload));
    }
    if !flipped_one {
        return Err(Broke::Harness("target record not found in segment".into()));
    }
    let mut refs = GuardedVec::with_capacity_in(records.len(), alloc);
    for (r, b) in records.as_slice() {
        refs.push((*r, b.as_slice()));
    }
    let mut forged_raw = [0u8; 0].to_vec();
    blaze_cas::plain::seal_segment(orig.namespace, refs.as_slice(), &mut forged_raw).map_err(|e| harness("reseal forged segment", e))?;
    let mut forged_wire = blaze_own::Vec::new_in(alloc);
    blaze_remote::wire_segment::encode_wire_segment(&forged_raw, &mut forged_wire, alloc).map_err(|e| harness("encode forged wire", e))?;
    // Claim the original segment's digest in the BZS1 header so `describe()` sees a matching footer.
    forged_wire.as_mut_slice()[32..64].copy_from_slice(&orig.digest.0);
    Ok(forged_wire)
}

/// One payload byte of a drawn record flipped in its `segz-` wire object, then a fresh home's
/// take: refused by name with nothing rooted, or every record taken equal to the set's.
fn flipped(tape: &Tape, unverified: bool) -> Result<(), Broke> {
    let world = world(tape.below(1 << 32, "sim seed"));
    let cx = world.cx();
    let i = usize::try_from(tape.below(u64::from(N), "the record flipped")).expect("bounded draw");
    let (_, value) = &world.records.public[i];
    let (seg_name, segment) = world.objects.iter().find(|(name, bytes)| name.starts_with("seg-") && contains(bytes, value)).ok_or(Broke::Harness("the record in no segment".into()))?;
    let wire_name = format!("segz-{}", seg_name.strip_prefix("seg-").expect("seg- prefix"));
    let orig_wire_len = world.objects.iter().find(|(n, _)| *n == wire_name).ok_or(Broke::Harness("no wire object for segment".into()))?.1.len();
    let byte_idx = usize::try_from(tape.below(bstd::int::Cast::<usize, u64>::widen(value.len()), "the byte flipped")).expect("bounded draw");
    let mut forged_wire = forge_wire_with_flipped_payload(segment, value, byte_idx)?;
    // If re-encoding changed compressed length slightly, only use forged_wire when it matches the
    // manifest's declared `wire_len` (else flip a byte directly in the original `segz-` file so
    // `read_exact` gets the exact length; both must be refused when `unverified == false`).
    let exact_forged = forged_wire.len() == orig_wire_len;
    if !exact_forged {
        // Flipping a byte in a Zstd/Raw wire object directly: keep exact length.
        forged_wire.clear();
        forged_wire.extend_from_slice(&world.objects.iter().find(|(n, _)| *n == wire_name).expect("wire object").1);
        let pos = forged_wire.len() - 1;
        forged_wire.as_mut_slice()[pos] ^= 0x40;
    }
    world.dir(&cx).publish_synced(&cx, &path(&wire_name), Content::bytes(forged_wire.as_slice())).map_err(|e| harness("the origin's file replaced", e))?;
    let (_b, lent) = developer_home(&world.io, &cx, "/b", 6);
    match world.take(&cx, &lent, TakePlant { unverified, ..TakePlant::NONE }) {
        Err(TakeError::Segment { why: SegmentWhy::Check(_) | SegmentWhy::Wire(_), .. }) => match rooted(&lent) {
            true => Err(Broke::Oracle("a refused take left the toolchain's root".into())),
            false => Ok(()),
        },
        Err(other) => Err(harness("the take", other)),
        Ok(_) => match named_by_root(&lent, &world.records)? {
            Some(_) => Ok(()),
            None => Err(Broke::Oracle("a take that succeeded left no root".into())),
        },
    }
}

#[test]
fn a_flipped_byte_is_refused_by_name_and_nothing_is_rooted() {
    blaze_sim::check(Config::cases(24), |tape| flipped(tape, false));
}

#[test]
fn the_oracle_catches_a_take_that_checks_no_digest() {
    blaze_sim::control(Config::cases(48), false, true, "a record taken with other bytes than the set's", flipped);
}

/// A take stopped after a drawn number of records, its home's syncs failing or not, optionally
/// interleaved with a concurrent writer that flips the generation, compacts/retires an unrooted
/// segment, advances past `GRACE_NS`, and unlinks the retired file during `Object::Prefix`; then
/// a crash; then the next command.
///
/// The oracle:
/// 1. When no mid-take stop or sync failure is injected, the take MUST succeed even across the
///    interleaved concurrent generation flip, compaction, grace expiry, and segment unlink
///    (catches `map_after_prefix == true` failing with `LATE_MAP`).
/// 2. Before the crash (same boot) and after the crash (new boot), the toolchain root is either
///    absent or names the set whole — never half a root (catches `root_each_segment == true`).
/// 3. After the crash, the next command finishes the take cleanly (`N` records verified, exact
///    `records + already == N` count when `How::Took`), and the live unrelated local record
///    survives intact.
fn interrupted(tape: &Tape, root_each_segment: bool, map_after_prefix: bool) -> Result<(), Broke> {
    use blaze_cas::plain::GRACE_NS;
    use blaze_drive::Key;
    use blaze_remote::read::{Object, Origin, OriginError};
    use super::super::plain_place::PlainPlace;

    struct InterleavedOrigin<'a> {
        inner: FolderOrigin<'a>,
        io: &'a Io,
        cx: &'a Cx,
        interleave_compact: bool,
        interleaved: bool,
        fail_sync_dir: Option<blaze_core::FileName>,
        fault_err: Option<std::string::String>,
    }

    impl Origin for InterleavedOrigin<'_> {
        fn read(&mut self, object: &Object, at: u64, into: &mut [u8], deadline_ns: u64) -> Result<usize, OriginError> {
            let is_prefix = matches!(object, Object::Prefix);
            let got = self.inner.read(object, at, into, deadline_ns)?;
            if is_prefix && !self.interleaved {
                self.interleaved = true;
                if self.interleave_compact {
                    // Concurrent Process 2 opens `/b`, flips the generation, compacts/retires the
                    // unrooted victim segment, advances past `GRACE_NS`, and unlinks the retired
                    // segment file while Process 1's take is still in flight.
                    let (_h2, lent2) = developer_home(self.io, self.cx, "/b", 20);
                    lent2.set_commit_durability(blaze_cas::plain::CommitDurability::Full);
                    let mut p2 = PlainPlace::new(&lent2, false);
                    let conc_key = Key(ContentId([0xC2; 32]));
                    if let Err(e) = p2.put(conc_key, false, b"concurrent writer record") {
                        self.fault_err = Some(said("concurrent put", e));
                    } else if let Err(e) = p2.pin("test.concurrent.live", &[conc_key]) {
                        self.fault_err = Some(said("concurrent pin", e));
                    } else {
                        lent2.release_lease();
                        if let Err(e) = p2.commit() {
                            self.fault_err = Some(said("concurrent commit", e));
                        } else if let Err(e) = lent2.compact_foreground(8) {
                            self.fault_err = Some(said("concurrent compact 1", e));
                        } else {
                            if self.io.with_sim(|sim| sim.advance(Duration::from_nanos(GRACE_NS + 5_000_000_000))).is_none() {
                                self.fault_err = Some(format!("the world is not simulated: the grace window cannot be advanced"));
                            } else if let Err(e) = lent2.compact_foreground(8) {
                                self.fault_err = Some(said("concurrent compact 2", e));
                            }
                        }
                    }
                    drop(p2);
                    drop(lent2);
                }
                if let Some(name) = self.fail_sync_dir.take() {
                    if self.io.with_sim(|sim| sim.fail_syncs(name)).is_none() {
                        self.fault_err = Some(format!("the world is not simulated: syncs cannot be failed"));
                    }
                }
            }
            Ok(got)
        }
    }

    let world = world(tape.below(1 << 32, "sim seed"));
    let interleave_compact = tape.one_in(2, "interleave concurrent generation flip and compaction");
    let stop = if tape.one_in(3, "no mid-take stop") {
        None
    } else {
        Some(u32::try_from(tape.below(u64::from(N) + 1, "records put before the crash")).expect("bounded draw"))
    };
    let fail_syncs = tape.one_in(3, "the home's syncs fail");

    let keep_key = ContentId([0xA5; 32]);
    let victim_key = ContentId([0xD1; 32]);
    // Seed `/b` durably with two committed segments: an unrooted victim segment (eligible for
    // concurrent compaction + unlink) and a live unrelated pinned record that must survive crash +
    // recovery. Durable settings ensure the pre-existing seeded segments are already synced on
    // disk before the unsynced take and simulated power cut begin.
    {
        let cx = world.cx();
        let fs = world.io.need_fs().map_err(|e| harness("files", e))?;
        let home = super::super::Home::of(&cx, &fs, Some(super::super::HomeRoot::UserHome("/b"))).map_err(|e| harness("the home", e))?;
        let boot = super::super::boot_fact(&world.io.boot().map_err(|e| harness("the simulation's boot", e))?);
        let durable = blaze_cas::plain::Settings { durable: true, ..blaze_cas::plain::Settings::default() };

        let lent0 = home
            .open_store(&durable, super::super::Facts { boot: Some(boot), nonce: 4 }, blaze_own::testing::heap().alloc())
            .map_err(|e| harness("seed store 0", e))?;
        lent0.set_commit_durability(blaze_cas::plain::CommitDurability::Full);
        let mut p0 = PlainPlace::new(&lent0, false);
        p0.put(Key(victim_key), false, b"victim record to retire and unlink")
            .map_err(|e| harness("seed victim put", e))?;
        lent0.release_lease();
        p0.commit().map_err(|e| harness("seed victim commit", e))?;
        drop(p0);
        drop(lent0);

        let lent1 = home
            .open_store(&durable, super::super::Facts { boot: Some(boot), nonce: 5 }, blaze_own::testing::heap().alloc())
            .map_err(|e| harness("seed store 1", e))?;
        lent1.set_commit_durability(blaze_cas::plain::CommitDurability::Full);
        let mut p1 = PlainPlace::new(&lent1, false);
        p1.put(Key(keep_key), false, b"live unrelated local record")
            .map_err(|e| harness("seed keep put", e))?;
        p1.pin("test.existing.keep", &[Key(keep_key)])
            .map_err(|e| harness("seed keep pin", e))?;
        lent1.release_lease();
        p1.commit().map_err(|e| harness("seed keep commit", e))?;
    }

    {
        let cx = world.cx();
        let (home, lent) = developer_home(&world.io, &cx, "/b", 6);
        let fail_sync_dir = if fail_syncs {
            // clone: the directory's name, a refcount.
            Some(home.dir().name().name().ok_or_else(|| Broke::Harness("the home is named".into()))?.clone())
        } else {
            None
        };
        let clock = world.io.need_clock().map_err(|e| harness("a clock", e))?;
        let dir = world.dir(&cx);
        let pub_key = Signer::from_seed(&SEED).public();
        let mut origin = InterleavedOrigin {
            inner: FolderOrigin { cx: &cx, folder: &dir },
            io: &world.io,
            cx: &cx,
            interleave_compact,
            interleaved: false,
            fail_sync_dir,
            fault_err: None,
        };
        // A failed sync or drawn stop halts the take where it is, as a crash does.
        let outcome = take_from(
            &mut origin,
            &[pub_key],
            set_id(),
            &lent,
            TOOLCHAIN,
            &clock,
            TakePlant { root_each_segment, stop_after: stop, map_after_prefix, ..TakePlant::NONE },
        );
        if let Some(fault) = origin.fault_err {
            // The harness broke; the take's own error, when it has one, is told with it.
            return Err(match outcome {
                Ok(_) => Broke::Harness(fault),
                Err(why) => harness(&fault, why),
            });
        }
        match outcome {
            Ok(_) => {}
            Err(why) if !fail_syncs && stop.is_none() => {
                let finding = format!("interleaved take failed without crash or sync fault: {why}");
                bstd::error::ignored(why, TestIgnore::InOracleText);
                return Err(Broke::Oracle(finding));
            }
            // A failed sync or drawn stop halts the take where it is, as the crash does: either
            // outcome is this case's, and the oracle below reads the store, not the answer.
            Err(stopped) => bstd::error::ignored(stopped, TestIgnore::CrashNext),
        }
        // Before the crash, as a reader of this boot sees the store: what the next boot's open
        // drops (blaze-cas D200: a root reaching a record the power cut took) cannot hide a half
        // root here, where nothing was lost.
        match named_by_root(&lent, &world.records)? {
            Some(n) if n != bstd::int::idx(N) => return Err(Broke::Oracle(format!("half a root: before the crash the toolchain's root names {n} of the set's {N} records"))),
            Some(_) | None => {}
        }
    }
    if !world.io.crash() {
        return Err(Broke::Harness("the world is not simulated: no crash".into()));
    }
    let cx = world.cx();
    let (_b, lent) = developer_home(&world.io, &cx, "/b", 7);
    match named_by_root(&lent, &world.records)? {
        Some(n) if n != bstd::int::idx(N) => return Err(Broke::Oracle(format!("half a root: the toolchain's root names {n} of the set's {N} records"))),
        Some(_) | None => {}
    }
    let taken = world.take(&cx, &lent, TakePlant::NONE).map_err(|why| {
        let finding = format!("the next command did not finish the take: {why}");
        bstd::error::ignored(why, TestIgnore::InOracleText);
        Broke::Oracle(finding)
    })?;
    if named_by_root(&lent, &world.records)? != Some(bstd::int::idx(N)) {
        return Err(Broke::Oracle("after the next command the set is not whole".into()));
    }
    if taken.how == How::Took && taken.records + taken.already != N {
        return Err(Broke::Oracle(format!("the next command counted {} taken and {} already of {N}", taken.records, taken.already)));
    }
    match lent.get(&CasKey(keep_key)).map_err(|e| harness("get keep after crash", e))? {
        Some(got) if got.bytes == b"live unrelated local record" => {}
        other => return Err(Broke::Oracle(format!("unrelated live record lost or corrupted across interleaved take + crash: {:?}", other.map(|g| g.bytes.len())))),
    }
    Ok(())
}

/// The invariant: taking a published set verifies every record digest, maps existing segments
/// before fetching the prefix (surviving interleaved concurrent generation flips, compaction,
/// grace-window expiry, and unlinks), never names the root before the set is whole, and leaves
/// either no root or the whole set after any interruption or sync failure.
#[test]
fn a_take_stopped_anywhere_leaves_no_root_or_the_whole_set_and_the_next_command_finishes_it() {
    blaze_sim::check(Config::cases(48), |tape| interrupted(tape, false, false));
}

#[test]
fn the_oracle_catches_a_take_that_names_the_root_before_the_set_is_whole() {
    blaze_sim::control(Config::cases(96), false, true, "half a root", |tape, root_each| interrupted(tape, root_each, false));
}

#[test]
fn the_oracle_catches_a_take_that_maps_after_prefix() {
    blaze_sim::control(
        Config::cases(64),
        false,
        true,
        "more than the grace period after the open",
        |tape, map_after| interrupted(tape, false, map_after),
    );
}

fn fetch_lock<'a>(io: &Io, home: &'a super::Home, nonce: u64, config: super::SingleflightConfig) -> super::FetchLock<'a> {
    let boot = super::super::boot_fact(&io.boot().expect("simulation boot"));
    super::FetchLock { home, facts: super::super::plain_place::Facts { boot: Some(boot), nonce }, pid: 0, config }
}

#[test]
fn singleflight_contended_lock_times_out_and_post_commit_reload_skips_origin() {
    use blaze_cas::plain::ExclusiveLock;
    use blaze_core::FileName;
    use super::super::plain_place::STORE_ROOT;
    use super::super::singleflight::{SingleflightConfig, lock_file_name};
    use super::take_from_with_singleflight;

    let world = world(81);
    let cx = world.cx();
    let clock = world.io.need_clock().expect("clock");
    let set = set_id();
    let pub_key = Signer::from_seed(&SEED).public();
    let dir = world.dir(&cx);

    // Open two worktrees against the SAME shared developer home `/b` BEFORE any take commits.
    let (home_b, mut lent_wt1) = developer_home(&world.io, &cx, "/b", 101);
    let (home_b2, mut lent_wt2) = developer_home(&world.io, &cx, "/b", 102);

    // 1. Hold `fetch.<set_hex16>.lock` externally to simulate an active peer; waiter must time out
    //    cleanly under bounded wait (Rule 18) with 0 origin reads!
    let store_root = bstd::path::Path::new(STORE_ROOT).expect("store root path");
    let lock_driver = home_b.dir().lend(&store_root);
    let leaf_bytes = lock_file_name(&set);
    let leaf = core::str::from_utf8(&leaf_bytes).expect("ascii lock leaf");
    let frame = cx.frame();
    let lock_path = blaze_own::text::format(frame, core::format_args!("{}/{leaf}", lock_driver.dir().as_str()));
    let lock_file = FileName::new(lock_path.as_str()).expect("valid lock file name");
    let held_peer_lock = ExclusiveLock::try_acquire(lock_driver, lock_file)
        .expect("acquire peer lock")
        .expect("peer lock uncontended");

    let fast_cfg = SingleflightConfig {
        initial_poll_ns: 1_000_000,
        max_poll_ns: 2_000_000,
        max_wait_ns: 5_000_000,
        max_polls: 4,
    };
    let timed = take_from_with_singleflight(
        &cx,
        &mut FolderOrigin { cx: &cx, folder: &dir },
        &[pub_key],
        set,
        &mut lent_wt2,
        TOOLCHAIN,
        &clock,
        fetch_lock(&world.io, &home_b2, 103, fast_cfg),
        TakePlant::NONE,
    );
    match bstd::test::expect_err(timed) {
        TakeError::SingleflightTimedOut { scope, .. } => {
            assert_eq!(scope, set, "contended peer lock must name set scope");
        }
        other => panic!("contended peer lock must return typed SingleflightTimedOut, got {other:?}"),
    }

    // 2. Peer lock releases; worktree 1 takes the set whole and commits.
    drop(held_peer_lock);
    let t1 = take_from_with_singleflight(
        &cx,
        &mut FolderOrigin { cx: &cx, folder: &dir },
        &[pub_key],
        set,
        &mut lent_wt1,
        TOOLCHAIN,
        &clock,
        fetch_lock(&world.io, &home_b, 104, fast_cfg),
        TakePlant::NONE,
    )
    .expect("worktree 1 take");
    assert_eq!(t1.how, How::Took);
    assert_eq!(t1.records, N);

    // 3. Worktree 2 (whose `lent_wt2` still had stale pre-commit gen 0 in memory!) runs singleflight:
    //    acquires lock, runs `ReloadLocal -> CheckLocal`, sees worktree 1's commit -> How::Fresh, 0 origin reads!
    assert!(!rooted(&lent_wt2));
    lent_wt2.set_cap(1 << 30);
    let t2 = take_from_with_singleflight(
        &cx,
        &mut FolderOrigin { cx: &cx, folder: &dir },
        &[pub_key],
        set,
        &mut lent_wt2,
        TOOLCHAIN,
        &clock,
        fetch_lock(&world.io, &home_b2, 105, fast_cfg),
        TakePlant::NONE,
    )
    .expect("worktree 2 take");
    assert!(matches!(t2.how, How::Fresh { .. }), "stale worktree 2 must reload peer commit as Fresh, got {:?}", t2.how);
    assert_eq!(t2.reads, 0, "worktree 2 must make 0 origin reads after ReloadLocal hit");
    assert_eq!(t2.head_reads, 0);
    assert_eq!(lent_wt2.cap_bytes(), 1 << 30);
    assert_eq!(named_by_root(&lent_wt2, &world.records), Ok(Some(world.records.public.len())));
}

#[test]
fn bzpk_pack_emission_and_take_packs_from_dedup_dense_and_sparse() {
    use blaze_remote::pack::PackFetchLimits;
    use super::super::singleflight::SingleflightConfig;
    use super::take_packs_from;

    let io = Io::simulated(SimWorld::new(82, Limits::USUAL));
    let cx = io.cx(BUDGET, TASK_FRAME).expect("cx");
    let clock = io.need_clock().expect("clock");
    let fs = io.need_fs().expect("fs");
    let heap = blaze_own::testing::heap();

    // 1. Seed publisher home A and emit two overlapping BZPK v1 pack indexes over the same segments.
    let records = planted(0..N, 4);
    let (_a, lent_a) = plant(&io, &cx, "/a", &records, false);
    let root = fs.root().make_dir_synced(&cx, &path("o")).expect("origin root");
    let mut walked = std::vec::Vec::new_in(*lent_a.alloc());
    published::walk_toolchain(&lent_a, TOOLCHAIN, &mut walked).expect("walk_toolchain");
    let hex = TOOLCHAIN.hex();
    let set = set_name(&hex);
    let dir = folder::set_dir(&cx, &root, &set).expect("set dir");

    let closure1 = ContentId::of("pack test closure", b"c1");
    let (plan, pack1) = folder::plan_with_pack(
        &cx, &dir, &set, &walked, &Signer::from_seed(&SEED), SMALL_SEGMENTS, closure1, heap.alloc(),
    )
    .expect("plan_with_pack");
    // Emit a second overlapping pack index over the exact same sealed segments under a distinct closure id.
    let closure2 = ContentId::of("pack test closure", b"c2");
    let pack2_obj = folder::seal_pack_index(closure2, &plan, heap.alloc()).expect("seal pack 2");
    let blaze_remote::read::Object::PackIndex(pack2) = pack2_obj.object else {
        panic!("expected PackIndex");
    };
    folder::write(&cx, &dir, &plan, Order::HeadLast, usize::MAX).expect("write plan with pack1");
    let pack2_name = pack2_obj.object.name();
    dir.publish_synced(&cx, &path(pack2_name.as_str()), Content::bytes(&pack2_obj.bytes)).expect("write pack2");

    let unique_segs = u32::try_from(plan
        .objects
        .iter()
        .filter(|o| matches!(o.object, blaze_remote::read::Object::Segment(_)))
        .count()).expect("fixture segment count");
    assert!(unique_segs >= 2, "expected multiple segments for pack test, got {unique_segs}");

    // 2. Dense fetch of BOTH overlapping packs into fresh developer home `/dev1`:
    //    overlapping segments deduplicated once; whole BZS1 wire segments selected!
    let (home1, mut lent1) = developer_home(&io, &cx, "/dev1", 201);
    let (waiter_home, mut waiter) = developer_home(&io, &cx, "/dev1", 203);
    let dense = take_packs_from(
        Some(&cx),
        &mut FolderOrigin { cx: &cx, folder: &dir },
        &[pack1, pack2],
        None,
        PackFetchLimits::DEFAULT,
        &mut lent1,
        &clock,
        None,
        Some(fetch_lock(&io, &home1, 204, SingleflightConfig::USUAL)),
    )
    .expect("dense pack fetch");
    assert_eq!(dense.plan.unique_segments, unique_segs, "overlapping packs must dedup to exact unique segment count");
    assert_eq!(dense.stats.origin_wire_fetches, unique_segs, "dense fetch selects whole BZS1 wire segments");
    assert_eq!(dense.stats.origin_range_fetches, 0, "dense fetch uses 0 sparse ranges");
    assert_eq!(dense.records, N, "all N public records taken and committed");
    for (key, expected) in &records.public {
        let got = lent1.get(&CasKey(*key)).expect("get").expect("record present");
        assert_eq!(got.bytes, expected.as_slice());
    }

    // A waiter opened before the dense commit must retain the reloaded bytes after returning.
    let (key, expected) = &records.public[0];
    let hit = take_packs_from(
        Some(&cx),
        &mut FolderOrigin { cx: &cx, folder: &dir },
        &[pack1, pack2],
        Some(&[*key]),
        PackFetchLimits::DEFAULT,
        &mut waiter,
        &clock,
        None,
        Some(fetch_lock(&io, &waiter_home, 205, SingleflightConfig::USUAL)),
    )
    .expect("waiter observes dense pack commit");
    assert_eq!(hit.singleflight, Some(super::super::singleflight::SingleflightOutcome::LocalHit));
    assert_eq!(hit.already, 1);
    let got = waiter.get(&CasKey(*key)).expect("get").expect("waiter retained record");
    assert_eq!(got.bytes, expected.as_slice());

    // 3. Sparse fetch of 1 single key into fresh developer home `/dev2` with high whole-segment density threshold:
    //    selects coalesced BLPS range read instead of whole BZS1 wire segment!
    let (_home2, mut lent2) = developer_home(&io, &cx, "/dev2", 202);
    let (partial_home, mut partial) = developer_home(&io, &cx, "/dev2", 206);
    let one_key = records.public[0].0;
    let mut sparse_limits = PackFetchLimits::DEFAULT;
    sparse_limits.whole_density_num = 10;
    sparse_limits.whole_density_den = 1;
    let sparse = take_packs_from(
        Some(&cx),
        &mut FolderOrigin { cx: &cx, folder: &dir },
        &[pack1],
        Some(&[one_key]),
        sparse_limits,
        &mut lent2,
        &clock,
        None,
        None,
    )
    .expect("sparse pack fetch");
    assert_eq!(sparse.records, 1, "only the 1 requested record stored");
    assert_eq!(sparse.stats.origin_range_fetches, 1, "sparse single-key fetch selects coalesced BLPS range");
    assert_eq!(sparse.stats.origin_wire_fetches, 0, "sparse fetch avoids whole wire download");
    let got = lent2.get(&CasKey(one_key)).expect("get").expect("present");
    assert_eq!(got.bytes, records.public[0].1.as_slice());

    let both = [one_key, records.public[1].0];
    let no_context = take_packs_from(
        None, &mut FolderOrigin { cx: &cx, folder: &dir }, &[pack1], Some(&both),
        sparse_limits, &mut partial, &clock, None,
        Some(fetch_lock(&io, &partial_home, 207, SingleflightConfig::USUAL)),
    );
    let error = bstd::test::expect_err(no_context);
    assert!(matches!(&error, TakeError::SingleflightMissingContext), "expected SingleflightMissingContext, got {error:?}");
    bstd::error::ignored(error, crate::Ignore::AssertedFailure);
    let mixed = take_packs_from(
        Some(&cx), &mut FolderOrigin { cx: &cx, folder: &dir }, &[pack1], Some(&both),
        sparse_limits, &mut partial, &clock, None,
        Some(fetch_lock(&io, &partial_home, 208, SingleflightConfig::USUAL)),
    ).expect("refresh the first key and fetch the second");
    assert_eq!((mixed.already, mixed.records), (1, 1));
    for (index, key) in both.iter().enumerate() {
        let got = partial.get(&CasKey(*key)).expect("get").expect("retained after partial hit");
        assert_eq!(got.bytes, records.public[index].1.as_slice());
    }
}

#[test]
fn take_packs_from_refuses_tampered_pack_and_tampered_wire_segment() {
    use blaze_remote::pack::PackFetchLimits;
    use super::take_packs_from;

    let io = Io::simulated(SimWorld::new(83, Limits::USUAL));
    let cx = io.cx(BUDGET, TASK_FRAME).expect("cx");
    let clock = io.need_clock().expect("clock");
    let fs = io.need_fs().expect("fs");
    let heap = blaze_own::testing::heap();

    let records = planted(0..N, 4);
    let (_a, lent_a) = plant(&io, &cx, "/a", &records, false);
    let root = fs.root().make_dir_synced(&cx, &path("o")).expect("origin root");
    let mut walked = std::vec::Vec::new_in(*lent_a.alloc());
    published::walk_toolchain(&lent_a, TOOLCHAIN, &mut walked).expect("walk_toolchain");
    let hex = TOOLCHAIN.hex();
    let set = set_name(&hex);
    let dir = folder::set_dir(&cx, &root, &set).expect("set dir");

    let (plan, pack_id) = folder::plan_with_pack(
        &cx, &dir, &set, &walked, &Signer::from_seed(&SEED), SMALL_SEGMENTS, ContentId::of("tamper", b"c"), heap.alloc(),
    )
    .expect("plan_with_pack");
    folder::write(&cx, &dir, &plan, Order::HeadLast, usize::MAX).expect("write");

    let pack_sealed = plan.objects.iter().find(|o| o.object == blaze_remote::read::Object::PackIndex(pack_id)).expect("pack obj");
    let pack_name = pack_sealed.object.name();

    // 1. Corrupt 1 byte of the pack index file -> refused before any segment fetch!
    let mut bad_pack = pack_sealed.bytes.to_vec();
    let last = bad_pack.len() - 1;
    bad_pack[last] ^= 0x80;
    dir.publish_synced(&cx, &path(pack_name.as_str()), Content::bytes(&bad_pack)).expect("corrupt pack");
    let (_h1, mut lent1) = developer_home(&io, &cx, "/dev1", 301);
    let res1 = take_packs_from(
        Some(&cx),
        &mut FolderOrigin { cx: &cx, folder: &dir },
        &[pack_id],
        None,
        PackFetchLimits::DEFAULT,
        &mut lent1,
        &clock,
        None,
        None,
    );
    match bstd::test::expect_err(res1) {
        TakeError::Read(Unfetched::Refused(Refused::Digest { .. })) => {}
        other => panic!("tampered pack index must be refused with Refused::Digest, got {other:?}"),
    }

    // 2. Restore pack index, corrupt 1 byte of a wire segment `segz-<hex64>` -> refused!
    dir.publish_synced(&cx, &path(pack_name.as_str()), Content::bytes(&pack_sealed.bytes)).expect("restore pack");
    let wire_sealed = plan.objects.iter().find(|o| matches!(o.object, blaze_remote::read::Object::SegmentWire(_))).expect("wire obj");
    let mut bad_wire = wire_sealed.bytes.to_vec();
    let wlast = bad_wire.len() - 1;
    bad_wire[wlast] ^= 0x40;
    let wire_name = wire_sealed.object.name();
    dir.publish_synced(&cx, &path(wire_name.as_str()), Content::bytes(&bad_wire)).expect("corrupt wire");
    let (_h2, mut lent2) = developer_home(&io, &cx, "/dev2", 302);
    let res2 = take_packs_from(
        Some(&cx),
        &mut FolderOrigin { cx: &cx, folder: &dir },
        &[pack_id],
        None,
        PackFetchLimits::DEFAULT,
        &mut lent2,
        &clock,
        None,
        None,
    );
    match bstd::test::expect_err(res2) {
        TakeError::Pack(_) => {}
        other => panic!("tampered wire segment must be refused, got {other:?}"),
    }
}

#[test]
fn args_mention_origin_fast_path_matches_origin_flags_and_stops_at_passthrough() {
    use super::args_mention_origin;
    let args_of = |words: &[&str]| {
        let mut world = SimWorld::new(91, Limits::USUAL);
        world.args = words.iter().map(|s| String::from(*s)).collect();
        Io::simulated(world).args().expect("args")
    };
    assert!(!args_mention_origin(&args_of(&["blaze"])));
    assert!(!args_mention_origin(&args_of(&["blaze", "check", "-p", "blaze-own", "--offline", "--stats"])));
    assert!(!args_mention_origin(&args_of(&["blaze", "run", "--", "--origin", "https://example.invalid"])));
    assert!(!args_mention_origin(&args_of(&["blaze", "run", "--", "--origin-key=deadbeef"])));
    assert!(!args_mention_origin(&args_of(&["blaze", "check", "--origin-other"])));
    assert!(args_mention_origin(&args_of(&["blaze", "check", "--origin", "https://example.invalid"])));
    assert!(args_mention_origin(&args_of(&["blaze", "check", "--origin=https://example.invalid"])));
    assert!(args_mention_origin(&args_of(&["blaze", "check", "--origin-key", "00"])));
    assert!(args_mention_origin(&args_of(&["blaze", "check", "--origin-key=00"])));
}
