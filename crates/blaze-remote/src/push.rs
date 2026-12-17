//! Pushing: a sans-IO machine over get, head, put and compare-and-swap.
//!
//! In order:
//! 1. Checked before anything is sent: every segment is whole and of the namespace pushed to
//!    (a segment of another namespace is [`Why::Private`]). The fast tier never goes to the
//!    public namespace. The key list verifies under the namespace's anchors and lists the
//!    signer for builds and roots. A second build's (key, value digest) pairs (`rebuilt`)
//!    equal the pushed ones, else [`Why::NotDeterministic`] naming the key.
//! 2. The determinism check against the bucket: a sample of the pushed keys is found there, and
//!    a different value digest is [`Why::NotDeterministic`] naming the key. Merges compare every
//!    key that two runs share.
//! 3. The key list, then every segment the bucket lacks (by a HEAD of its digest's name; one
//!    put, or a multipart upload past [`MULTIPART_OVER`]), each followed by its statement. A
//!    segment already there is not sent again (idempotent by digest; resumable at segment
//!    grain).
//! 4. The index shards of this push's run, and the bundles.
//! 5. Merges, while [`shard::merge_next`] says so: shard by shard of the older run, holding at
//!    most a shard and the newer shards over its range.
//! 6. The root, by compare-and-swap. A root moved by another pusher is read again, re-verified,
//!    and steps 5-6 are redone on it, at most [`ROOT_TRIES`] times, then
//!    [`Failure::Contended`].
//!
//! Each object is put only after everything it names. So a crash at any point leaves the
//! bucket readable at its last root, and the next push sees what is already there by HEAD and
//! completes it.
//!
//! Everything owned is in the allocator `'a` the plan names; every check is counted in the
//! plan's [`Ledger`]. The push holds its key lists, cache and current find for its whole life.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use core::{fmt::Write as _, mem};

use blaze_cas::plain::Namespace;
use blaze_ids::ContentId;
use blaze_own::{Alloc, BTreeMap, CollectIn, FixedString, String, Vec, VecDeque};

use crate::{
    bucket::{Asks, Cond, Failure, Machine, Misuse, Op, Pending, Replies, Reply, Step, failed},
    bundle::{self, Bundle, BundleId},
    bundle_sketch,
    find::{Answer, Cache, Find, RootSeen},
    name::{self, BadName, ObjectName, Toolchain},
    segment::{self, SegmentId, SegmentRef},
    shard::{self, Entry, Root, Run, SHARD_MOST, ShardRef},
    trust::{About, KeyList, Ledger, Refusal, Roles, Signer, Statement, Tier, Trusted, Why},
    wire::Bounded,
};

/// Attempts at the root before [`Failure::Contended`].
pub const ROOT_TRIES: u32 = 8;
/// A segment past this goes up in parts.
pub const MULTIPART_OVER: u64 = 64 << 20;
/// A part's size (S3's least is 5 MiB).
pub const PART: usize = 16 << 20;
/// Requests in flight at once.
pub const IN_FLIGHT: usize = 16;

/// A bundle to write: its coordinates and the digests of its segments, all in this push.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct BundleOut<'a> {
    pub id: BundleId,
    pub segments: Vec<SegmentId, Alloc<'a>>,
}

/// Everything a push needs: what it borrows at `'p`, what it owns in the allocator `'a` (kept
/// apart because a [`Ledger`] and the bucket's types are invariant in `'a`).
pub struct Plan<'p, 'a> {
    pub namespace: Namespace,
    pub root_name: &'p str,
    pub tier: Tier,
    pub signer: &'p Signer,
    /// The key list to publish, signed by an anchor: it must list `signer`.
    pub key_list: &'p [u8],
    /// The namespace's anchors and the toolchain pushed for.
    pub trusted: Trusted<'a>,
    pub segments: &'p [&'p [u8]],
    pub bundles: Vec<BundleOut<'a>, Alloc<'a>>,
    /// (key, value digest) of a second, independent build: compared before anything is sent.
    pub rebuilt: &'p [([u8; 32], ContentId)],
    /// Pushed keys checked against the bucket, per 1024.
    pub sample_per_1024: u32,
    /// Whether the bucket has compare-and-swap on puts.
    pub cas: bool,
    pub now_s: u64,
    /// Where every check of the push is counted.
    pub ledger: &'p Ledger<'a>,
    /// Where everything the push holds is kept.
    pub alloc: Alloc<'a>,
}

/// What a push did.
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct Report {
    pub records: u64,
    pub segments_put: u64,
    pub segments_present: u64,
    pub bytes_put: u64,
    pub shards_put: u64,
    pub merges: u64,
    pub generation: u64,
    /// Attempts at the root.
    pub tries: u32,
    pub sampled: u64,
}

struct Seg<'a> {
    bytes: &'a [u8],
    at: SegmentRef,
    records: u32,
}

#[derive(Debug)]
enum Doing {
    KeyList,
    ReadKeyList,
    HeadSeg(usize),
    PutSeg(usize),
    Begin(usize, u32),
    Part(usize, u32),
    Finish(usize),
    PutStatement(usize),
    PutShard,
    PutSketch(usize, ObjectName),
    PutBundle(usize),
    Load(ShardRef, bool),
    PutRoot,
    ReadBack,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Phase {
    Finding,
    Upload,
    Shards,
    Merge,
    Root,
    ReadBack,
    Over,
}

struct Merging<'a> {
    newer: Run<'a>,
    older: Run<'a>,
    i: usize,
    /// Shards loaded, by digest: their entries.
    loaded: BTreeMap<(bool, ContentId), Vec<Entry, Alloc<'a>>, Alloc<'a>>,
    carry: Vec<Entry, Alloc<'a>>,
    out: Vec<ShardRef, Alloc<'a>>,
}

/// A multipart upload under way: its id, each part's etag and remaining replies.
type Upload<'a> = (String<Alloc<'a>>, Vec<Option<String<Alloc<'a>>>, Alloc<'a>>, u32);

/// The push machine.
pub struct Push<'p, 'a> {
    alloc: Alloc<'a>,
    ledger: &'p Ledger<'a>,
    namespace: Namespace,
    toolchain: Toolchain,
    root_name: ObjectName,
    root_object: ObjectName,
    signer: &'p Signer,
    tier: Tier,
    key_list: &'p [u8],
    key_serial: u64,
    segs: Vec<Seg<'p>, Alloc<'a>>,
    entries: Vec<Entry, Alloc<'a>>,
    bundles: Vec<(Bundle<'a>, Vec<u8, Alloc<'a>>), Alloc<'a>>,
    cas: bool,
    now_s: u64,
    trusted: Trusted<'a>,
    cache: Cache<'a>,
    /// The find of this phase: the sample's first, then a root's re-read after it moved.
    find: Find<'a>,
    rereading: bool,
    phase: Phase,
    pending: Pending<'a, Doing>,
    queue: VecDeque<Doing, Alloc<'a>>,
    uploads: BTreeMap<usize, Upload<'a>, Alloc<'a>>,
    /// A segment past this goes up in parts of `part` bytes: [`MULTIPART_OVER`] and [`PART`],
    /// lowered only by a test ([`Push::with_parts`]) so the simulation's bucket exercises parts.
    multipart_over: u64,
    part: usize,
    seen: Option<RootSeen<'a>>,
    generation: u64,
    new_run: Option<Run<'a>>,
    runs: Vec<Run<'a>, Alloc<'a>>,
    merging: Option<Merging<'a>>,
    root_digest: Option<ContentId>,
    report: Report,
}

fn refused<'a>(object: &str, key: Option<About>, why: Why) -> Failure<'a> {
    Failure::Refused(Refusal::new(object, key, why))
}

impl<'p, 'a> Push<'p, 'a> {
    /// The push of `plan`, after the checks of step 1.
    pub fn new(plan: Plan<'p, 'a>) -> Result<Push<'p, 'a>, Failure<'a>> {
        let Plan { namespace, root_name, tier, signer, key_list, mut trusted, segments, bundles, rebuilt, sample_per_1024, cas, now_s, ledger, alloc } = plan;
        let toolchain = trusted.toolchain.clone();
        let root_object = name::root(namespace, &toolchain, root_name)?;
        if tier == Tier::Fast && namespace == Namespace::PUBLIC {
            return Err(refused(&root_object, None, Why::Tier));
        }
        let list: KeyList<'a> = trusted.take_list("the key list to push", namespace, key_list, ledger)?.clone();
        let keys_object = name::keys(namespace, list.serial)?;
        list.allows(&keys_object, &signer.public(), Roles::BUILD, now_s)?;
        list.allows(&keys_object, &signer.public(), Roles::ROOT, now_s)?;

        let mut segs = Vec::with_capacity_in(segments.len().min(bundle::SEGMENTS_MOST), alloc);
        let mut entries = Vec::new_in(alloc);
        for (i, bytes) in segments.iter().copied().enumerate() {
            let mut object = FixedString::<48>::new();
            write!(object, "segment {i} of this push")
                .map_err(|_| refused("this push", None, Why::Malformed("segment number too long")))?;
            let object = object.as_str();
            let read = segment::read(bytes, alloc, ledger).map_err(|why| refused(object, None, Why::Segment(why)))?;
            if read.namespace != namespace && !crate::planted(crate::Plant::SkipPrivacy) {
                let object = name::segment(namespace, &toolchain, &read.segment.digest().0)?;
                return Err(refused(&object, None, Why::Private { segment: read.namespace.0, wanted: namespace.0 }));
            }
            let at = read.segment;
            for rec in &read.records {
                entries.push(Entry::new(rec.key, rec.value, at, rec.at, rec.len).map_err(|why| refused(object, Some(About::Record(rec.key)), why))?);
            }
            segs.push(Seg { bytes, at, records: at.count() });
        }
        // A total order (key, segment, value), so an unstable sort is exact.
        entries.sort_unstable_by(|a, b| a.key.cmp(&b.key).then(a.segment().digest().cmp(&b.segment().digest())).then(a.value.cmp(&b.value)));
        for (last, entry) in entries.iter().zip(entries.iter().skip(1)) {
            if last.key == entry.key && last.value != entry.value {
                return Err(refused("this push", Some(About::Record(entry.key)), Why::NotDeterministic { ours: last.value, theirs: entry.value }));
            }
        }
        entries.dedup_by(|a, b| a.key == b.key);
        for (key, value) in rebuilt {
            if let Ok(at) = entries.binary_search_by(|it| it.key.cmp(key)) {
                let ours = entries.get(at).ok_or_else(|| refused("this push", None, Why::Malformed("missing rebuilt entry")))?.value;
                if ours != *value {
                    return Err(refused("this push against its rebuild", Some(About::Record(*key)), Why::NotDeterministic { ours, theirs: *value }));
                }
            }
        }
        let sample: Vec<[u8; 32], Alloc<'a>> = entries.iter().map(|it| it.key).filter(|&[lo, hi, ..]| {
            u32::from(u16::from_le_bytes([lo, hi])) % 1024 < sample_per_1024
        }).collect_in(alloc);

        let mut by_digest = BTreeMap::new_in(alloc);
        for seg in &segs {
            by_digest.insert(seg.at.digest(), seg.at);
        }
        let mut outs = Vec::new_in(alloc);
        for out in bundles {
            let object = out.id.object(namespace)?;
            if out.id.toolchain != toolchain {
                return Err(refused(&object, None, Why::Toolchain));
            }
            if out.segments.len() > bundle::SEGMENTS_MOST {
                return Err(refused(&object, None, Why::TooMany { count: out.segments.len() as u64, most: bundle::SEGMENTS_MOST as u64 }));
            }
            let mut refs = Vec::with_capacity_in(out.segments.len(), alloc);
            for digest in &out.segments {
                let Some(&at) = by_digest.get(digest) else {
                    return Err(refused(&object, Some(About::Segment(digest.0)), Why::Malformed("a bundle names a segment this push does not hold")));
                };
                refs.push(at);
            }
            let segments = bundle::checked_segments(refs, alloc).map_err(|why| refused(&object, None, why))?;
            let bundle = Bundle { namespace, id: out.id, issued: now_s, keys_serial: list.serial, segments };
            let manifest = bundle.encode_with_sketch(signer, alloc);
            outs.push((bundle, manifest));
        }

        let report = Report { records: entries.len() as u64, sampled: sample.len() as u64, ..Report::default() };
        // Step 2's find, of the sample: the push's first phase.
        let find = Find::new(namespace, root_name, sample, toolchain.clone(), alloc)?;
        Ok(Push {
            alloc,
            ledger,
            namespace,
            toolchain,
            root_name: ObjectName::cut(root_name),
            root_object,
            signer,
            tier,
            key_list,
            key_serial: list.serial,
            segs,
            entries,
            bundles: outs,
            cas,
            now_s,
            trusted,
            cache: Cache::new(alloc),
            find,
            rereading: false,
            phase: Phase::Finding,
            pending: Pending::new(alloc),
            queue: VecDeque::new_in(alloc),
            uploads: BTreeMap::new_in(alloc),
            multipart_over: MULTIPART_OVER,
            part: PART,
            seen: None,
            generation: 0,
            new_run: None,
            runs: Vec::new_in(alloc),
            merging: None,
            root_digest: None,
            report,
        })
    }

    pub fn report(&self) -> Report {
        self.report
    }

    /// The machine with segments past `over` bytes sent in parts of `part`: a test's, so a
    /// multipart upload runs against the simulation's bucket without 64 MiB segments.
    #[cfg(test)]
    pub(crate) fn with_parts(mut self, over: u64, part: usize) -> Push<'p, 'a> {
        assert!(part > 0, "a part of no bytes");
        self.multipart_over = over;
        self.part = part;
        self
    }

    fn segment(&self, i: usize) -> Result<&Seg<'p>, Failure<'a>> {
        self.segs.get(i).ok_or_else(|| refused(&self.root_object, None, Why::Malformed("missing upload segment")))
    }

    fn seg_object(&self, i: usize) -> Result<ObjectName, Failure<'a>> {
        Ok(name::segment(self.namespace, &self.toolchain, &self.segment(i)?.at.digest().0)?)
    }

    fn statement_object(&self, i: usize) -> Result<ObjectName, Failure<'a>> {
        Ok(name::statement(self.namespace, &self.toolchain, &self.segment(i)?.at.digest().0)?)
    }

    fn shard_object(&self, generation: u64, digest: &ContentId) -> Result<ObjectName, BadName> {
        name::shard(self.namespace, &self.toolchain, generation, digest)
    }

    fn keys_object(&self) -> Result<ObjectName, BadName> {
        name::keys(self.namespace, self.key_serial)
    }

    /// The runs of a root put now: this push's run, then the runs of the root seen.
    fn runs_over_seen(&self) -> Vec<Run<'a>, Alloc<'a>> {
        let mut runs = Vec::new_in(self.alloc);
        runs.extend(self.new_run.iter().cloned());
        runs.extend(self.seen.iter().flat_map(|it| it.root.runs.iter().cloned()));
        runs
    }

    /// The op for a queued `doing`, its bytes copied only now.
    fn op_for(&self, doing: &Doing) -> Result<Op<'a>, Failure<'a>> {
        let alloc = self.alloc;
        Ok(match *doing {
            Doing::KeyList => Op::Put { name: self.keys_object()?, bytes: Vec::from_slice_in(self.key_list, alloc), cond: Cond::Absent },
            Doing::ReadKeyList => Op::Get { name: self.keys_object()?, range: None, most: crate::trust::KEY_LIST_MOST },
            Doing::HeadSeg(i) => Op::Head { name: self.seg_object(i)? },
            Doing::PutSeg(i) => Op::Put { name: self.seg_object(i)?, bytes: Vec::from_slice_in(self.segment(i)?.bytes, alloc), cond: Cond::Absent },
            Doing::Begin(i, _) => Op::Begin { name: self.seg_object(i)? },
            Doing::Part(i, n) => {
                let bytes = self.segment(i)?.bytes;
                let name = self.seg_object(i)?;
                let part = usize::try_from(n).ok().and_then(|n| n.checked_sub(1))
                    .and_then(|index| index.checked_mul(self.part))
                    .and_then(|at| bytes.get(at..at.saturating_add(self.part).min(bytes.len())))
                    .ok_or_else(|| refused(&name, None, Why::Malformed("invalid multipart range")))?;
                let upload = self.uploads.get(&i).ok_or_else(|| refused(&name, None, Why::Malformed("missing multipart upload")))?.0.clone();
                Op::Part { name, upload, number: n, bytes: Vec::from_slice_in(part, alloc) }
            }
            Doing::Finish(i) => {
                let name = self.seg_object(i)?;
                let (upload, etags, _) = self.uploads.get(&i).ok_or_else(|| refused(&name, None, Why::Malformed("missing multipart upload")))?;
                let mut parts = Vec::with_capacity_in(etags.len(), alloc);
                for (n, etag) in (1..=u32::MAX).zip(etags.iter()) {
                    parts.push((n, etag.clone().ok_or_else(|| refused(&name, None, Why::Malformed("missing multipart etag")))?));
                }
                Op::Finish { name, upload: upload.clone(), parts, cond: Cond::Absent }
            }
            Doing::PutStatement(i) => {
                let seg = self.segment(i)?;
                let mut statement = Statement {
                    namespace: self.namespace,
                    segment: seg.at.digest(),
                    len: seg.at.segment_len(),
                    toolchain: self.toolchain.digest(),
                    records: seg.records,
                    tier: self.tier,
                    issued: self.now_s,
                    signer: [0; 32],
                    signature: [0; 64],
                };
                self.signer.sign_statement(&mut statement);
                Op::Put { name: self.statement_object(i)?, bytes: Vec::from_slice_in(&statement.encode(), alloc), cond: Cond::Absent }
            }
            Doing::PutBundle(i) => {
                let (bundle, manifest) = self.bundles.get(i)
                    .ok_or_else(|| refused(&self.root_object, None, Why::Malformed("missing upload bundle")))?;
                let name = bundle.id.object(self.namespace)?;
                Op::Put { name, bytes: manifest.clone(), cond: Cond::Any }
            }
            Doing::PutShard | Doing::PutSketch(..) | Doing::Load(..) | Doing::PutRoot | Doing::ReadBack => {
                return Err(refused(&self.root_object, None, Why::Malformed("direct request in upload queue")));
            }
        })
    }

    fn flush(&mut self, now: u64, out: &mut Asks<'a>) -> Result<(), Failure<'a>> {
        while self.pending.len() < IN_FLIGHT {
            let Some(doing) = self.queue.pop_front() else { break };
            let op = self.op_for(&doing)?;
            self.ask(now, out, op, doing);
        }
        Ok(())
    }

    fn ask(&mut self, now: u64, out: &mut Asks<'a>, op: Op<'a>, doing: Doing) {
        self.report.bytes_put = self.report.bytes_put.saturating_add(op.sends());
        self.pending.ask(out, now, op, doing);
    }

    fn queue_segments(&mut self) {
        for i in 0..self.segs.len() {
            self.queue.push_back(Doing::HeadSeg(i));
        }
    }

    fn on(&mut self, doing: Doing, reply: Reply<'a>) -> Result<(), Failure<'a>> {
        match doing {
            Doing::KeyList => match reply {
                Reply::Done { .. } => {
                    self.queue_segments();
                    Ok(())
                }
                Reply::Precondition => {
                    self.queue.push_back(Doing::ReadKeyList);
                    Ok(())
                }
                other => Err(failed(self.keys_object()?, other)),
            },
            // A serial does not identify the bytes. Compare with the signed
            // list verified in new before any other put.
            Doing::ReadKeyList => match reply {
                Reply::Got { bytes, .. } => {
                    if bytes.as_slice() != self.key_list {
                        return Err(refused(&self.keys_object()?, None, Why::Malformed("conflicting key lists under one serial")));
                    }
                    self.queue_segments();
                    Ok(())
                }
                other => Err(failed(self.keys_object()?, other)),
            },
            Doing::HeadSeg(i) => match reply {
                Reply::Missing => {
                    let segment = self.segment(i)?;
                    let next = if segment.at.size() > self.multipart_over {
                        let count = segment.bytes.chunks(self.part).len();
                        let name = self.seg_object(i)?;
                        let parts = u32::try_from(count).map_err(|_| {
                            refused(&name, None, Why::TooMany { count: count as u64, most: u64::from(u32::MAX) })
                        })?;
                        Doing::Begin(i, parts)
                    } else {
                        Doing::PutSeg(i)
                    };
                    self.queue.push_back(next);
                    Ok(())
                }
                Reply::Exists { len } => {
                    let wanted = self.segment(i)?.at.size();
                    if len != wanted {
                        return Err(refused(&self.seg_object(i)?, None, Why::Length { len, wanted }));
                    }
                    self.report.segments_present += 1;
                    self.queue.push_back(Doing::PutStatement(i));
                    Ok(())
                }
                other => Err(failed(self.seg_object(i)?, other)),
            },
            Doing::PutSeg(i) | Doing::Finish(i) => match reply {
                // Another pusher put the same digest: the same bytes.
                Reply::Done { .. } | Reply::Precondition => {
                    self.report.segments_put += 1;
                    self.queue.push_back(Doing::PutStatement(i));
                    Ok(())
                }
                other => Err(failed(self.seg_object(i)?, other)),
            },
            Doing::Begin(i, parts) => match reply {
                Reply::Begun { upload } => {
                    let count = usize::try_from(parts)
                        .map_err(|_| refused(&self.root_object, None, Why::Malformed("multipart count too large")))?;
                    self.uploads.insert(i, (upload, Vec::from_elem_in(None, count, self.alloc), parts));
                    for n in 1..=parts {
                        self.queue.push_back(Doing::Part(i, n));
                    }
                    Ok(())
                }
                other => Err(failed(self.seg_object(i)?, other)),
            },
            Doing::Part(i, n) => match reply {
                Reply::Done { etag } => {
                    let name = self.seg_object(i)?;
                    let (_, etags, remaining) = self.uploads.get_mut(&i)
                        .ok_or_else(|| refused(&name, None, Why::Malformed("missing multipart upload")))?;
                    let slot = usize::try_from(n).ok().and_then(|n| n.checked_sub(1)).and_then(|index| etags.as_mut_slice().get_mut(index))
                        .ok_or_else(|| refused(&name, None, Why::Malformed("invalid multipart number")))?;
                    *remaining = remaining.checked_sub(1)
                        .ok_or_else(|| refused(&name, None, Why::Malformed("excess multipart reply")))?;
                    *slot = Some(etag);
                    if *remaining == 0 {
                        self.queue.push_back(Doing::Finish(i));
                    }
                    Ok(())
                }
                other => Err(failed(self.seg_object(i)?, other)),
            },
            Doing::PutStatement(i) => match reply {
                // A statement already there is another valid one for the same bytes.
                Reply::Done { .. } | Reply::Precondition => Ok(()),
                other => Err(failed(self.statement_object(i)?, other)),
            },
            Doing::PutShard => match reply {
                Reply::Done { .. } | Reply::Precondition => {
                    self.report.shards_put += 1;
                    Ok(())
                }
                other => Err(failed(ObjectName::cut("an index shard"), other)),
            },
            Doing::PutSketch(i, name) => match reply {
                Reply::Done { .. } | Reply::Precondition => {
                    self.queue.push_back(Doing::PutBundle(i));
                    Ok(())
                }
                other => Err(failed(name, other)),
            },
            Doing::PutBundle(_) => match reply {
                Reply::Done { .. } => Ok(()),
                other => Err(failed(ObjectName::cut("a bundle manifest"), other)),
            },
            Doing::Load(shard, older) => {
                let merging = self.merging.as_mut().ok_or(Failure::Misused(Misuse::ShardWithoutMerge))?;
                let generation = if older { merging.older.generation } else { merging.newer.generation };
                let object = name::shard(self.namespace, &self.toolchain, generation, &shard.digest)?;
                match reply {
                    Reply::Got { bytes, .. } => {
                        let entries = shard::decode_whole_for(&object, &bytes, &shard, self.namespace, Some(generation), &mut self.cache, self.alloc, self.ledger)?;
                        merging.loaded.insert((older, shard.digest), entries);
                        Ok(())
                    }
                    other => Err(failed(object, other)),
                }
            }
            Doing::PutRoot => match reply {
                Reply::Done { .. } => {
                    self.phase = if self.cas { Phase::Over } else { Phase::ReadBack };
                    Ok(())
                }
                Reply::Precondition => {
                    if self.report.tries >= ROOT_TRIES {
                        return Err(Failure::Contended { root: self.root_object, tries: self.report.tries });
                    }
                    self.reread_root()
                }
                other => Err(failed(self.root_object, other)),
            },
            Doing::ReadBack => match reply {
                Reply::Got { bytes, .. } if Some(shard::root_digest(&bytes)) == self.root_digest => {
                    self.phase = Phase::Over;
                    Ok(())
                }
                Reply::Got { .. } | Reply::Missing => Err(Failure::LostRace { root: self.root_object }),
                other => Err(failed(self.root_object, other)),
            },
        }
    }

    /// The root moved under this push: a find of no keys reads it again, in place of the last.
    fn reread_root(&mut self) -> Result<(), Failure<'a>> {
        self.find = Find::new(self.namespace, &self.root_name, Vec::new_in(self.alloc), self.toolchain.clone(), self.alloc)?;
        self.rereading = true;
        self.phase = Phase::Finding;
        Ok(())
    }

    fn after_find(&mut self, answer: Answer<'a>) -> Result<(), Failure<'a>> {
        if let Some(seen) = &answer.root {
            if seen.root.keys_serial > self.key_serial {
                return Err(refused(&self.keys_object()?, None, Why::StaleKeyList { serial: self.key_serial, seen: seen.root.keys_serial }));
            }
        }
        if !self.rereading {
            for theirs in &answer.found {
                if let Ok(at) = self.entries.binary_search_by(|it| it.key.cmp(&theirs.key)) {
                    let ours = self.entries.get(at)
                        .ok_or_else(|| refused(&self.root_object, None, Why::Malformed("missing sampled entry")))?.value;
                    if ours != theirs.value {
                        return Err(refused(&self.root_object, Some(About::Record(theirs.key)), Why::NotDeterministic { ours, theirs: theirs.value }));
                    }
                }
            }
        }
        self.seen = answer.root;
        self.generation = self.seen.as_ref().map_or(0, |it| it.root.generation)
            .checked_add(1)
            .ok_or_else(|| refused(&self.root_object, None, Why::Malformed("root generation exhausted")))?;
        if self.rereading {
            self.runs = self.runs_over_seen();
            self.merging = None;
            self.phase = Phase::Merge;
        } else {
            self.phase = Phase::Upload;
            self.queue.push_back(Doing::KeyList);
        }
        Ok(())
    }

    fn put_shard(&mut self, now: u64, out: &mut Asks<'a>, generation: u64, entries: &[Entry]) -> Result<ShardRef, Failure<'a>> {
        let (digest, bytes) = shard::encode(self.namespace, generation, entries, self.alloc)
            .map_err(|why| refused(&self.root_object, None, why))?;
        let name = self.shard_object(generation, &digest)?;
        let first = entries.first().ok_or_else(|| refused(&name, None, Why::Malformed("empty shard")))?.key;
        let count = u32::try_from(entries.len())
            .map_err(|_| refused(&name, None, Why::TooMany { count: entries.len() as u64, most: SHARD_MOST as u64 }))?;
        self.ask(now, out, Op::Put { name, bytes, cond: Cond::Absent }, Doing::PutShard);
        Ok(ShardRef { first, digest, count })
    }

    /// Puts the root over `self.runs`, or refuses when they are more than a root holds
    /// ([`shard::RUNS_MOST`]): the merge keeps them under it, so this names a broken merge.
    fn put_root(&mut self, now: u64, out: &mut Asks<'a>) -> Result<(), Failure<'a>> {
        let runs = Bounded::new(self.runs.clone()).map_err(|why| refused(&self.root_object, None, why))?;
        self.report.tries += 1;
        self.report.generation = self.generation;
        let root = Root {
            namespace: self.namespace,
            generation: self.generation,
            keys_serial: self.key_serial,
            issued: self.now_s,
            previous: self.seen.as_ref().map_or(ContentId([0; 32]), |it| it.digest),
            runs,
        };
        let bytes = root.encode(self.signer, self.alloc);
        self.root_digest = Some(shard::root_digest(&bytes));
        let cond = match (&self.seen, self.cas && !crate::planted(crate::Plant::IgnoreCas)) {
            (Some(_) | None, false) => Cond::Any,
            (Some(seen), true) => Cond::Matches(seen.etag.clone()),
            (None, true) => Cond::Absent,
        };
        self.ask(now, out, Op::Put { name: self.root_object, bytes, cond }, Doing::PutRoot);
        self.phase = Phase::Root;
        Ok(())
    }

    /// One merge step with nothing pending: the loads the next chunk needs, or the chunk
    /// merged; the run finished when the older run is done.
    fn merge_step(&mut self, now: u64, out: &mut Asks<'a>) -> Result<(), Failure<'a>> {
        let (generation, alloc) = (self.generation, self.alloc);
        let m = self.merging.as_mut().ok_or(Failure::Misused(Misuse::ShardWithoutMerge))?;
        if m.i == m.older.shards().len() {
            let carry = mem::replace(&mut m.carry, Vec::new_in(alloc));
            let mut shards = mem::replace(&mut m.out, Vec::new_in(alloc));
            if !carry.is_empty() {
                shards.push(self.put_shard(now, out, generation, &carry)?);
            }
            let merged = Run::new(generation, shards).map_err(|why| refused(&self.root_object, None, why))?;
            // The two runs merged (newest first) become the one.
            let [_, older, ..] = self.runs.as_mut_slice() else {
                return Err(refused(&self.root_object, None, Why::Malformed("missing merge runs")));
            };
            *older = merged;
            self.runs.remove_shift(0);
            self.merging = None;
            self.report.merges += 1;
            return Ok(());
        }
        let older = *m.older.shards().get(m.i)
            .ok_or_else(|| refused(&self.root_object, None, Why::Malformed("invalid older shard index")))?;
        let (lo, hi) = ((m.i != 0).then_some(older.first), m.older.covers(m.i).1);
        let mut wanted: Vec<(ShardRef, bool), Alloc<'a>> = Vec::new_in(alloc);
        // A shard this client already checked (a merge before its root lost) is taken from the
        // cache, its check carried, never fetched and checked again (decision 18).
        let cache = &self.cache;
        let (older_gen, newer_gen) = (m.older.generation, m.newer.generation);
        let mut want = |shard: ShardRef, is_older: bool, loaded: &mut BTreeMap<(bool, ContentId), Vec<Entry, Alloc<'a>>, Alloc<'a>>| {
            if loaded.contains_key(&(is_older, shard.digest)) {
                return;
            }
            match cache.whole(&shard, self.namespace, if is_older { older_gen } else { newer_gen }) {
                Some(entries) => {
                    loaded.insert((is_older, shard.digest), entries);
                }
                None => wanted.push((shard, is_older)),
            }
        };
        want(older, true, &mut m.loaded);
        let first = lo.and_then(|key| m.newer.shard_of(&key)).unwrap_or(0);
        let end = hi.map_or(m.newer.shards().len(), |key| m.newer.shards().partition_point(|s| s.first < key));
        let newer = m.newer.shards().get(first..end)
            .ok_or_else(|| refused(&self.root_object, None, Why::Malformed("invalid newer shard range")))?;
        for &shard in newer {
            want(shard, false, &mut m.loaded);
        }
        if !wanted.is_empty() {
            for (shard, is_older) in wanted {
                let name = self.shard_object(if is_older { older_gen } else { newer_gen }, &shard.digest)?;
                self.ask(now, out, Op::Get { name, range: None, most: shard::shard_len(shard.count) as u64 }, Doing::Load(shard, is_older));
            }
            return Ok(());
        }
        let older_entries = m.loaded.remove(&(true, older.digest))
            .ok_or_else(|| refused(&self.root_object, None, Why::Malformed("missing older merge shard")))?;
        if let Some(limit) = hi {
            if older_entries.last().is_some_and(|it| it.key >= limit) {
                return Err(refused(&self.root_object, None, Why::Malformed("overlapping older shards")));
            }
        }
        let mut newer_entries: Vec<Entry, Alloc<'a>> = Vec::new_in(alloc);
        for (j, shard) in (first..end).zip(newer) {
            let key = (false, shard.digest);
            let entries = m.loaded.get(&key)
                .ok_or_else(|| refused(&self.root_object, None, Why::Malformed("missing newer merge shard")))?;
            let next = m.newer.covers(j).1;
            if let Some(limit) = next {
                if entries.last().is_some_and(|it| it.key >= limit) {
                    return Err(refused(&self.root_object, None, Why::Malformed("overlapping newer shards")));
                }
            }
            let start = lo.map_or(0, |k| entries.partition_point(|it| it.key < k));
            let stop = hi.map_or(entries.len(), |k| entries.partition_point(|it| it.key < k));
            newer_entries.extend_from_slice(entries.as_slice().get(start..stop)
                .ok_or_else(|| refused(&self.root_object, None, Why::Malformed("invalid merge entry range")))?);
            if hi.map_or(true, |upper| next.is_some_and(|k| k <= upper)) {
                m.loaded.remove(&key);
            }
        }
        let (mut a, mut b) = (0, 0);
        loop {
            let entry = match (older_entries.get(a), newer_entries.get(b)) {
                (Some(o), Some(n)) if o.key == n.key => {
                    if o.value != n.value {
                        return Err(refused(&self.root_object, Some(About::Record(o.key)), Why::NotDeterministic { ours: n.value, theirs: o.value }));
                    }
                    a += 1;
                    b += 1;
                    n
                }
                (Some(o), Some(n)) if n.key < o.key => {
                    b += 1;
                    n
                }
                (None, Some(n)) => {
                    b += 1;
                    n
                }
                (Some(o), Some(_) | None) => {
                    a += 1;
                    o
                }
                (None, None) => break,
            };
            m.carry.push(*entry);
        }
        m.i += 1;
        // A single older range may intersect many full newer shards. Leave only
        // the short tail for the next range, including on the final step.
        if m.carry.len() >= SHARD_MOST {
            let full_len = m.carry.len() / SHARD_MOST * SHARD_MOST;
            let full: Vec<Entry, Alloc<'a>> = m.carry.drain(..full_len).collect_in(alloc);
            for part in shard::cut(&full) {
                let shard = self.put_shard(now, out, generation, part)?;
                self.merging.as_mut().ok_or(Failure::Misused(Misuse::ShardWithoutMerge))?.out.push(shard);
            }
        }
        Ok(())
    }

    /// Moves on once nothing is pending or queued.
    fn advance(&mut self, now: u64, out: &mut Asks<'a>) -> Result<bool, Failure<'a>> {
        loop {
            self.flush(now, out)?;
            if !self.pending.is_empty() {
                return Ok(false);
            }
            match self.phase {
                Phase::Finding => return Ok(false),
                Phase::Upload => {
                    self.phase = Phase::Shards;
                    if !self.entries.is_empty() {
                        let entries = mem::replace(&mut self.entries, Vec::new_in(self.alloc));
                        let mut shards = Vec::new_in(self.alloc);
                        for part in shard::cut(&entries) {
                            shards.push(self.put_shard(now, out, self.generation, part)?);
                        }
                        self.entries = entries;
                        self.new_run = Some(Run::new(self.generation, shards).map_err(|why| refused(&self.root_object, None, why))?);
                    }
                    for i in 0..self.bundles.len() {
                        let (bundle, manifest) = self.bundles.get(i)
                            .ok_or_else(|| refused(&self.root_object, None, Why::Malformed("missing sketch bundle")))?;
                        let name = name::bundle_sketch(self.namespace, &self.toolchain, &bundle::sketch_id(manifest))?;
                        let mut keys: Vec<[u8; 32], Alloc<'a>> = bundle.segments.iter().map(|it| it.digest().0.0).collect_in(self.alloc);
                        keys.sort_unstable();
                        keys.dedup();
                        let bytes = bundle_sketch::encode(&keys, bundle.segments.len(), self.alloc)
                            .map_err(|_| refused(&name, None, Why::Malformed("cannot encode bundle reconciliation sketch")))?;
                        self.ask(now, out, Op::Put { name, bytes, cond: Cond::Absent }, Doing::PutSketch(i, name));
                    }
                    if crate::planted(crate::Plant::RootBeforeShards) {
                        self.phase = Phase::Merge;
                        self.runs = self.runs_over_seen();
                        self.put_root(now, out)?;
                        return Ok(false);
                    }
                }
                Phase::Shards => {
                    if self.new_run.is_none() {
                        // Nothing to index: the bundles are written, the root stays.
                        return Ok(true);
                    }
                    self.runs = self.runs_over_seen();
                    self.phase = Phase::Merge;
                }
                Phase::Merge => {
                    if self.merging.is_some() {
                        self.merge_step(now, out)?;
                        continue;
                    }
                    if shard::merge_next(&self.runs) {
                        let alloc = self.alloc;
                        let [newer, older, ..] = self.runs.as_slice() else {
                            return Err(refused(&self.root_object, None, Why::Malformed("missing merge runs")));
                        };
                        self.merging = Some(Merging {
                            newer: newer.clone(),
                            older: older.clone(),
                            i: 0,
                            loaded: BTreeMap::new_in(alloc),
                            carry: Vec::new_in(alloc),
                            out: Vec::new_in(alloc),
                        });
                        continue;
                    }
                    self.put_root(now, out)?;
                }
                Phase::Root => return Err(Failure::Misused(Misuse::RootAnswerStalled)),
                Phase::ReadBack => {
                    self.ask(now, out, Op::Get { name: self.root_object, range: None, most: shard::ROOT_MOST }, Doing::ReadBack);
                    self.phase = Phase::Root;
                }
                Phase::Over => return Ok(true),
            }
        }
    }

    /// One step of the find this phase holds, over the push's key lists, cache and ledger.
    fn step_find(&mut self, now_ms: u64, replies: Replies<'a>) -> Step<'a, Answer<'a>> {
        self.find.step_with(now_ms, replies, &mut self.trusted, &mut self.cache, self.ledger)
    }
}

impl<'a> Machine<'a> for Push<'_, 'a> {
    type Out = Report;
    type Item = ();

    fn step(&mut self, now_ms: u64, replies: Replies<'a>) -> Step<'a, Report> {
        let alloc = self.alloc;
        let mut out = Vec::new_in(alloc);
        let mut replies = replies;
        loop {
            if self.phase == Phase::Finding {
                match self.step_find(now_ms, mem::replace(&mut replies, Vec::new_in(alloc))) {
                    Step::Ask(asked) => {
                        out.extend(asked);
                        return Step::Ask(out);
                    }
                    Step::Done(Err(failure)) => return Step::Done(Err(failure)),
                    Step::Done(Ok(answer)) => {
                        if let Err(failure) = self.after_find(answer) {
                            return Step::Done(Err(failure));
                        }
                    }
                }
            } else {
                for (ticket, reply) in mem::replace(&mut replies, Vec::new_in(alloc)) {
                    let doing = match self.pending.take(ticket) {
                        Ok(it) => it,
                        Err(failure) => return Step::Done(Err(failure)),
                    };
                    if let Err(failure) = self.on(doing, reply) {
                        return Step::Done(Err(failure));
                    }
                }
            }
            if self.phase == Phase::Finding {
                // A find started by a root's answer: its first asks.
                continue;
            }
            match self.advance(now_ms, &mut out) {
                Err(failure) => return Step::Done(Err(failure)),
                Ok(true) => return Step::Done(Ok(self.report)),
                Ok(false) if self.phase == Phase::Finding => match self.step_find(now_ms, Vec::new_in(alloc)) {
                    // A find with nothing asked yet (the first): its first asks join these.
                    Step::Ask(asked) => {
                        out.extend(asked);
                        return Step::Ask(out);
                    }
                    Step::Done(Err(failure)) => return Step::Done(Err(failure)),
                    Step::Done(Ok(_)) => return Step::Done(Err(Failure::Misused(Misuse::FindEndedBeforeAsking))),
                },
                Ok(false) => return Step::Ask(out),
            }
        }
    }
}
