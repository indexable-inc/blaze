//! Pulling: segments are fetched whole, each with its statement. Each segment is checked exactly
//! once (decision 18, verify once by construction), at one of two places, never both:
//!
//! - For the plain store, the store checks: [`Remote`] is its [`Source`] and hands it the
//!   unchecked bytes. [`Remote::verifier`] of the namespace pulled is its
//!   [`Verifier`](blaze_keyed::store::Verifier) (the statement). The store checks the digest and
//!   layout, adopts the segment, and records it in its manifest, so no later process checks it
//!   again.
//! - For any other taker (a test's model of the store, a remote worker), [`Trusted::prove`]
//!   consumes a [`Fetched`] and returns a [`Proven`], which only it can make.
//!
//! A [`Fetched`] gives no access to its bytes except through one of those two. A check checks
//! that the statement is signed by a builder the namespace's key list trusts, and names this
//! namespace, toolchain, digest and length. It also checks that the bytes hash to that digest
//! and are a well-formed plain segment of this namespace.
//!
//! The rule is whole segments, never ranged records. A segment's trust is its digest over every
//! byte, and the plain store adopts and maps segments whole. A ranged record could be checked
//! against its value digest in the index, but the store has no form for a lone record from
//! elsewhere. The cost is the segment's other records, bounded by the pusher's segment size.
//!
//! Call [`Remote::prepare`] before the store's `fetch_missing` or `pull`, so the verifier holds
//! the namespace's key list.
//!
//! Everything owned is in the allocator `'a` its caller names; every check is counted in the
//! caller's [`Ledger`].

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use core::ops::Range;

use blaze_cas::{
    iblt::{Batch, Metrics, Reconciler},
    plain::{Namespace, Source},
};
use blaze_keyed::{
    exec::RecordRef,
    store::{Located, StoreError},
};
use blaze_own::{Alloc, BTreeMap, BTreeSet, DropWith, LinearGuard, cap, replace_linear};

use crate::{
    bucket::{Asks, Bucket, Counts, Failure, Machine, Misuse, Op, Payload, Pending, Replies, Reply, Step, drive::drive, failed},
    bundle::{self, Bundle, BundleId},
    bundle_sketch::{decode_frame, frame_len, frame_symbols, symbol_limit},
    find::{Answer, Cache, Find, Finding},
    name::{self, ObjectName},
    segment::{self, SegmentId, SegmentRef},
    shard::Entry,
    trust::{Bound, Ledger, Refusal, Roles, Statement, Trusted, Why},
};

/// Segments fetched at once (each with its statement: twice as many requests).
pub const IN_FLIGHT: usize = 8;

/// A segment and its statement as fetched: not checked, and so not readable.
#[derive(Debug)]
pub struct Fetched<'a> {
    namespace: Namespace,
    segment: SegmentRef,
    bytes: Payload<'a, u8>,
    statement: Payload<'a, u8>,
}

impl Fetched<'_> {
    pub fn segment(&self) -> &SegmentRef {
        &self.segment
    }
}

/// A segment checked by [`Trusted::prove`]: the only way to make one.
#[derive(Debug)]
pub struct Proven<'a> {
    namespace: Namespace,
    segment: SegmentRef,
    statement: Statement,
    bytes: Payload<'a, u8>,
    /// Its records, as the one check read them: a taker reads these, never the bytes again.
    read: segment::Read<'a>,
}

impl Proven<'_> {
    /// Its records (key, place, tag, value digest), read by the check.
    pub fn records(&self) -> &[segment::Rec] {
        self.read.records()
    }

    /// The payload of `rec`, or None if it is not one of [`Proven::records`].
    pub fn payload(&self, rec: &segment::Rec) -> Option<&[u8]> {
        // Rec has public fields. Slice only with offsets from the checked, key-sorted index.
        let Ok(i) = self.records().binary_search_by_key(&rec.key, |entry| entry.key) else { return None };
        let entry = self.records().get(i)?;
        if entry != rec {
            return None;
        }
        let start = usize::try_from(entry.at).ok()?;
        let len = usize::try_from(entry.len).ok()?;
        self.bytes.as_slice().get(start..start.checked_add(len)?)
    }

    pub fn namespace(&self) -> Namespace {
        self.namespace
    }

    pub fn segment(&self) -> &SegmentRef {
        &self.segment
    }

    pub fn statement(&self) -> &Statement {
        &self.statement
    }

    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }
}

impl Trusted<'_> {
    /// The one check of a fetched segment: its statement (by the namespace's verifier), then
    /// its bytes, by the store's own segment check. Its records are read into `alloc`; both
    /// checks are counted in `ledger`.
    pub fn prove<'p>(&self, fetched: Fetched<'p>, alloc: Alloc<'p>, ledger: &Ledger<'_>) -> Result<Proven<'p>, Refusal> {
        let Fetched { namespace, segment: want, bytes, statement } = fetched;
        let object = name::segment(namespace, &self.toolchain, &want.digest().0).map_err(|it| Refusal::new("a segment", None, Why::Name(it)))?;
        let st_object = name::statement(namespace, &self.toolchain, &want.digest().0).map_err(|it| Refusal::new("a segment's statement", None, Why::Name(it)))?;
        let statement = self.statement(&st_object, namespace, &want, &statement, ledger)?;
        if crate::wide(bytes.len()) != want.size() {
            return Err(Refusal::new(&object, None, Why::Length { len: crate::wide(bytes.len()), wanted: want.size() }));
        }
        let read = segment::read(&bytes, alloc, ledger).map_err(|why| Refusal::new(&object, None, Why::Segment(why)))?;
        if read.segment.digest() != want.digest() && !crate::planted(crate::Plant::SkipSegmentDigest) {
            return Err(Refusal::new(&object, None, Why::Digest));
        }
        if read.namespace != namespace && !crate::planted(crate::Plant::SkipNamespace) {
            return Err(Refusal::new(&object, None, Why::Namespace { found: read.namespace.0, wanted: namespace.0 }));
        }
        if read.segment.index_at() != want.index_at() || read.segment.count() != want.count() {
            return Err(Refusal::new(&object, None, Why::Malformed("a segment whose index is not where its reference says")));
        }
        Ok(Proven { namespace, segment: want, statement, bytes, read })
    }
}

#[derive(Debug)]
enum Part {
    Bytes(SegmentId),
    Statement(SegmentId),
}

#[derive(Default, Debug)]
struct Arriving<'a> {
    bytes: Option<Payload<'a, u8>>,
    statement: Option<Payload<'a, u8>>,
}

/// Fetches named segments with their statements, at most [`IN_FLIGHT`] at once, and hands each
/// on as [`Fetched`], unchecked.
pub struct Fetch<'a> {
    namespace: Namespace,
    toolchain: name::Toolchain,
    alloc: Alloc<'a>,
    wanted: cap::VecDeque<SegmentRef>,
    arriving: BTreeMap<SegmentId, (SegmentRef, Arriving<'a>), Alloc<'a>>,
    pending: Pending<'a, Part>,
    ready: cap::VecDeque<Fetched<'a>>,
    handed: usize,
}

impl Drop for Fetch<'_> {
    fn drop(&mut self) {
        replace_linear(&mut self.wanted, cap::VecDeque::new()).drop_with(self.alloc);
        replace_linear(&mut self.ready, cap::VecDeque::new()).drop_with(self.alloc);
    }
}

impl<'a> Fetch<'a> {
    /// A fetch of `wanted` (each segment once, in the order first named), in `alloc`.
    pub fn new(namespace: Namespace, toolchain: name::Toolchain, wanted: &[SegmentRef], alloc: Alloc<'a>) -> Result<Fetch<'a>, blaze_own::AllocFailure> {
        Self::from_segments(namespace, toolchain, wanted.iter().copied(), alloc)
    }

    fn from_segments(namespace: Namespace, toolchain: name::Toolchain, wanted: impl Iterator<Item = SegmentRef>, alloc: Alloc<'a>) -> Result<Fetch<'a>, blaze_own::AllocFailure> {
        let mut seen = BTreeSet::new_in(alloc);
        let mut queue = LinearGuard::new(cap::VecDeque::new(), |v| v.drop_with(alloc));
        for it in wanted {
            if seen.try_insert(it.digest()).map_err(|err| err.why)? {
                with alloc = alloc { queue.try_push_back(it).map_err(|err| err.why)?; }
            }
        }
        Ok(Fetch { namespace, toolchain, alloc, wanted: LinearGuard::dismiss(queue), arriving: BTreeMap::new_in(alloc), pending: Pending::new(alloc), ready: cap::VecDeque::new(), handed: 0 })
    }

    fn names(&self, digest: &SegmentId) -> Result<(ObjectName, ObjectName), name::BadName> {
        Ok((name::segment(self.namespace, &self.toolchain, &digest.0)?, name::statement(self.namespace, &self.toolchain, &digest.0)?))
    }

    fn on(&mut self, part: Part, reply: Reply<'a>) -> Result<(), Failure<'a>> {
        let (digest, is_bytes) = match part {
            Part::Bytes(d) => (d, true),
            Part::Statement(d) => (d, false),
        };
        let (object, st_object) = self.names(&digest)?;
        let got = match reply {
            Reply::Got { bytes, .. } => bytes,
            other => return Err(failed(if is_bytes { object } else { st_object }, other)),
        };
        let (want, arriving) = self.arriving.get_mut(&digest).ok_or(Failure::Misused(Misuse::SegmentNotAsked { object }))?;
        let wanted = if is_bytes { want.size() } else { crate::wide(Statement::LEN) };
        if crate::wide(got.len()) != wanted {
            let name = if is_bytes { object } else { st_object };
            return Err(Refusal::new(&name, None, Why::Length { len: crate::wide(got.len()), wanted }).into());
        }
        if is_bytes {
            arriving.bytes = Some(got);
        } else {
            arriving.statement = Some(got);
        }
        if arriving.bytes.is_some() && arriving.statement.is_some() {
            let (want, arriving) = self.arriving.remove(&digest).ok_or(Failure::Misused(Misuse::SegmentNotAsked { object }))?;
            let (bytes, statement) = arriving.bytes.zip(arriving.statement).ok_or(Failure::Misused(Misuse::SegmentNotAsked { object }))?;
            with alloc = self.alloc {
                self.ready.try_push_back(Fetched { namespace: self.namespace, segment: want, bytes, statement }).map_err(|err| err.why)?;
            }
        }
        Ok(())
    }

    /// Bound both the number and combined size of outstanding segment reads.
    /// Each reference fits the budget on its own by construction.
    fn refill(&mut self, now: u64, out: &mut Asks<'a>) -> Result<(), Failure<'a>> {
        let mut bytes = self.arriving.values().map(|(want, _)| want.size()).sum::<u64>();
        while self.arriving.len() < IN_FLIGHT {
            let Some(want) = self.wanted.pop_front() else { break };
            bytes += want.size();
            if bytes > segment::SegmentLen::MOST {
                with alloc = self.alloc { self.wanted.try_push_front(want).map_err(|err| err.why)?; }
                break;
            }
            let (object, st_object) = self.names(&want.digest())?;
            self.arriving.try_insert(want.digest(), (want, Arriving::default())).map_err(|err| err.why)?;
            self.pending.ask(out, now, Op::Get { name: st_object, range: None, most: crate::wide(Statement::LEN) }, Part::Statement(want.digest()))?;
            self.pending.ask(out, now, Op::Get { name: object, range: None, most: want.size() }, Part::Bytes(want.digest()))?;
        }
        Ok(())
    }
}

impl<'a> Machine<'a> for Fetch<'a> {
    type Out = usize;
    type Item = Fetched<'a>;

    fn step(&mut self, now_ms: u64, replies: Replies<'a>) -> Step<'a, usize> {
        if let Some(cause) = replies.failure() {
            return Step::Done(Err(Failure::Allocation(cause)));
        }
        if self.handed == 0 && self.pending.is_empty() {
            if let Err(why) = name::space(self.namespace) {
                return Step::Done(Err(Refusal::new("segment fetch", None, Why::Name(why)).into()));
            }
        }
        for (ticket, reply) in replies {
            let part = match self.pending.take(ticket) {
                Ok(it) => it,
                Err(failure) => return Step::Done(Err(failure)),
            };
            if let Err(failure) = self.on(part, reply) {
                return Step::Done(Err(failure));
            }
        }
        let mut out = Asks::new(self.alloc);
        if let Err(failure) = self.refill(now_ms, &mut out) {
            return Step::Done(Err(failure));
        }
        // What is ready is taken by the driver before it looks at the step, a last step too.
        if self.pending.is_empty() && self.wanted.is_empty() {
            return Step::Done(Ok(self.handed + self.ready.len()));
        }
        Step::ask(out)
    }

    fn take(&mut self) -> Option<Fetched<'a>> {
        let it = self.ready.pop_front()?;
        self.handed += 1;
        Some(it)
    }
}

/// Where a [`GetOne`] is: its one ask not yet sent, or sent (its answer ends the machine).
enum One<'a> {
    ToAsk(Op<'a>),
    Asked,
}

/// Fetches one object, for the store's [`Source`] calls and a manifest.
struct GetOne<'a> {
    alloc: Alloc<'a>,
    state: One<'a>,
    object: ObjectName,
    pending: Pending<'a, ()>,
}

impl<'a> Machine<'a> for GetOne<'a> {
    type Out = Payload<'a, u8>;
    type Item = ();

    fn step(&mut self, now_ms: u64, replies: Replies<'a>) -> Step<'a, Payload<'a, u8>> {
        if let Some(cause) = replies.failure() {
            return Step::Done(Err(Failure::Allocation(cause)));
        }
        // One ask, so every reply after the first has an unknown or reused ticket.
        let mut replies = replies.into_iter();
        if let Some((ticket, reply)) = replies.next() {
            if let Err(failure) = self.pending.take(ticket) {
                return Step::Done(Err(failure));
            }
            if let Some((extra, _)) = replies.next() {
                return Step::Done(Err(Failure::Misused(Misuse::UnknownTicket(extra))));
            }
            return match reply {
                Reply::Got { bytes, .. } => Step::Done(Ok(bytes)),
                other => Step::Done(Err(failed(self.object, other))),
            };
        }
        let mut out = Asks::new(self.alloc);
        if let One::ToAsk(op) = core::mem::replace(&mut self.state, One::Asked) {
            if let Err(error) = self.pending.ask(&mut out, now_ms, op, ()) {
                return Step::Done(Err(error));
            }
        }
        Step::ask(out)
    }
}

/// What a pull did, by its counts.
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct Report {
    pub found: usize,
    pub segments: usize,
    pub counts: Counts,
}

/// The bucket as the plain store's [`Source`]. It holds what it trusts, what it has checked and
/// where it counts its checks for its whole life: nothing is taken out and put back.
pub struct Remote<'b, 'a> {
    bucket: &'b mut dyn Bucket<'a>,
    alloc: Alloc<'a>,
    ledger: &'b Ledger<'a>,
    root_name: ObjectName,
    trusted: Trusted<'a>,
    cache: Cache<'a>,
    /// The namespace each segment found was found in: [`Source::fetch_into`] names none.
    located: BTreeMap<SegmentId, Namespace, Alloc<'a>>,
    /// Segments fetched ahead (a bundle), unchecked, until the store asks for them.
    held: BTreeMap<SegmentId, Fetched<'a>, Alloc<'a>>,
    reconciliation: Option<Metrics>,
    pub report: Report,
}

impl<'b, 'a> Remote<'b, 'a> {
    /// The source over `bucket` reading the root `root_name`, trusting what `trusted` holds,
    /// counting its checks in `ledger`, keeping what it reads in `alloc`.
    pub fn new(bucket: &'b mut dyn Bucket<'a>, root_name: &str, trusted: Trusted<'a>, ledger: &'b Ledger<'a>, alloc: Alloc<'a>) -> Remote<'b, 'a> {
        Remote {
            bucket,
            alloc,
            ledger,
            root_name: ObjectName::cut(root_name),
            trusted,
            cache: Cache::new(alloc),
            located: BTreeMap::new_in(alloc),
            held: BTreeMap::new_in(alloc),
            reconciliation: None,
            report: Report::default(),
        }
    }

    /// What is trusted now.
    pub fn trusted(&self) -> &Trusted<'a> {
        &self.trusted
    }

    /// Where this source counts its checks.
    pub fn ledger(&self) -> &'b Ledger<'a> {
        self.ledger
    }

    /// Symbol and difference counts for the most recent successful sketch reconciliation.
    pub fn reconciliation_metrics(&self) -> Option<Metrics> {
        self.reconciliation
    }

    /// The verifier of `namespace`'s statements, counting in this source's ledger: what to hand
    /// the store with this source.
    pub fn verifier(&self, namespace: Namespace) -> Bound<'_, 'a> {
        self.trusted.verifier(namespace, self.ledger)
    }

    /// Finds `keys` in `namespace`: the entries found, the root read.
    pub fn find_entries(&mut self, namespace: Namespace, keys: &[[u8; 32]]) -> Result<Answer<'a>, Failure<'a>> {
        let find = Find::new(namespace, &self.root_name, keys, self.trusted.toolchain.clone(), self.alloc)?;
        let mut finding = Finding { find, trusted: &mut self.trusted, cache: &mut self.cache, ledger: self.ledger };
        let answer = drive(&mut finding, &mut *self.bucket, &mut |()| Ok(()), self.alloc);
        self.report.counts = self.bucket.counts();
        let answer = answer?;
        for entry in answer.found() {
            self.check_location(namespace, entry.segment())?;
        }
        for entry in answer.found() {
            self.located.insert(entry.segment().digest(), namespace);
        }
        self.report.found = self.report.found.saturating_add(answer.found().len());
        Ok(answer)
    }

    /// Reads `namespace`'s root and key list, so [`Remote::verifier`] can verify its statements.
    pub fn prepare(&mut self, namespace: Namespace) -> Result<Answer<'a>, Failure<'a>> {
        self.find_entries(namespace, &[])
    }

    /// Fetches the segments holding `keys` in `namespace` and hands each to `sink` proven. A
    /// refusal by the proof ends the pull with it, typed.
    pub fn pull(&mut self, namespace: Namespace, keys: &[[u8; 32]], sink: &mut dyn FnMut(Proven<'a>) -> Result<(), Failure<'a>>) -> Result<usize, Failure<'a>> {
        let answer = self.find_entries(namespace, keys)?;
        let wanted = answer.found().iter().map(|it| *it.segment());
        let mut fetch = Fetch::from_segments(namespace, self.trusted.toolchain.clone(), wanted, self.alloc)?;
        let (trusted, ledger, alloc) = (&self.trusted, self.ledger, self.alloc);
        let done = drive(&mut fetch, &mut *self.bucket, &mut |fetched| sink(trusted.prove(fetched, alloc, ledger)?), alloc);
        self.report.counts = self.bucket.counts();
        let done = done?;
        self.report.segments = self.report.segments.saturating_add(done);
        Ok(done)
    }

    /// Reads the bundle `id` of `namespace`: its manifest, checked (signed by a builder the key
    /// list it names trusts), and every segment it names fetched ahead in parallel and held
    /// unchecked for the store, which checks each as it pulls it. The full list stays in the manifest.
    pub fn bundle_ahead(&mut self, namespace: Namespace, id: &BundleId) -> Result<Bundle<'a>, Failure<'a>> {
        self.fetch_bundle(namespace, id, None).map(|(bundle, _)| bundle)
    }

    /// Fetches the bundle segments absent from the caller's mapped store inventory.
    pub(crate) fn bundle_missing(&mut self, namespace: Namespace, id: &BundleId, known: &BTreeMap<SegmentId, SegmentRef, Alloc<'_>>) -> Result<(Bundle<'a>, LinearGuard<cap::Vec<SegmentRef>, impl FnOnce(cap::Vec<SegmentRef>) + use<'a>>), Failure<'a>> {
        self.fetch_bundle(namespace, id, Some(known))
    }

    fn fetch_bundle(&mut self, namespace: Namespace, id: &BundleId, known: Option<&BTreeMap<SegmentId, SegmentRef, Alloc<'_>>>) -> Result<(Bundle<'a>, LinearGuard<cap::Vec<SegmentRef>, impl FnOnce(cap::Vec<SegmentRef>) + use<'a>>), Failure<'a>> {
        self.reconciliation = None;
        let alloc = self.alloc;
        let object = id.object(namespace).map_err(|it| Refusal::new(id.toolchain.as_str(), None, Why::Name(it)))?;
        if self.trusted.toolchain != id.toolchain {
            return Err(Refusal::new(&object, None, Why::Toolchain).into());
        }
        let bytes = self.get(Op::Get { name: object, range: None, most: crate::bundle::MANIFEST_MOST }, object)?;
        let (bundle, signer) = Bundle::decode(&object, &bytes, namespace, id, alloc, self.ledger)?;
        let serial = bundle.keys_serial.max(self.trusted.seen(namespace));
        if self.trusted.list(namespace).map_or(true, |list| list.serial < serial) {
            let keys_object = name::keys(namespace, serial).map_err(|it| Refusal::new("the bundle's required key list", None, Why::Name(it)))?;
            let keys = self.get(Op::Get { name: keys_object, range: None, most: crate::trust::KEY_LIST_MOST }, keys_object)?;
            self.trusted.take_named_list(&keys_object, namespace, serial, &keys, self.ledger)?;
        }
        self.trusted.list(namespace).ok_or(Failure::Misused(Misuse::NoKeyList))?.allows(&object, &signer, Roles::BUILD, bundle.issued)?;
        for segment in &bundle.segments {
            self.check_location(namespace, segment)?;
        }
        let has_sketch = bundle::has_sketch(&bytes).ok_or_else(|| Refusal::new(&object, None, Why::Malformed("truncated bundle manifest")))?;
        let mut missing = LinearGuard::new(cap::Vec::new(), move |v| v.drop_with(alloc));
        let metrics = if has_sketch && (known.is_some() || self.held.values().any(|it| it.namespace == namespace)) {
            Some(self.reconcile_bundle(&bundle, &bytes, known, &mut missing)?)
        } else {
            if known.is_some() {
                with alloc = alloc { missing.try_extend_from_slice(&bundle.segments)?; }
            }
            None
        };
        let wanted: &[SegmentRef] = if metrics.is_none() && known.is_none() { &bundle.segments } else { missing.as_slice() };
        // Fetch keeps all prefetched bytes until the store takes them. Bound the
        // combined working set across calls, before requesting any segment.
        let mut total = 0u64;
        for segment in self.held.values().map(|held| &held.segment).chain(wanted.iter()) {
            total = total.saturating_add(segment.size());
            if total > segment::SegmentLen::MOST {
                return Err(Refusal::new(&object, None, Why::TooLarge { len: total, most: segment::SegmentLen::MOST }).into());
            }
        }
        let mut fetch = Fetch::new(namespace, self.trusted.toolchain.clone(), wanted, alloc)?;
        let mut held = LinearGuard::new(cap::VecDeque::new(), |v| v.drop_with(alloc));
        let done = drive(
            &mut fetch,
            &mut *self.bucket,
            &mut |fetched| {
                with alloc = alloc { held.try_push_back(fetched).map_err(|err| err.why)?; }
                Ok(())
            },
            alloc,
        );
        self.report.counts = self.bucket.counts();
        let done = done?;
        while let Some(fetched) = held.pop_front() {
            self.held.insert(fetched.segment.digest(), fetched);
        }
        for it in &bundle.segments {
            self.located.insert(it.digest(), namespace);
        }
        self.report.segments = self.report.segments.saturating_add(done);
        self.reconciliation = metrics;
        Ok((bundle, missing))
    }

    fn reconcile_bundle(&mut self, bundle: &Bundle<'_>, manifest: &[u8], known: Option<&BTreeMap<SegmentId, SegmentRef, Alloc<'_>>>, wanted: &mut cap::Vec<SegmentRef>) -> Result<Metrics, Failure<'a>> {
        let alloc = self.alloc;
        let object = name::bundle_sketch(bundle.namespace, &bundle.id.toolchain, &bundle::sketch_id(manifest))
            .map_err(|why| Refusal::new("a bundle's sketch", None, Why::Name(why)))?;
        let invalid = |error| Refusal::new(&object, None, sketch_error(error));
        let mismatch = || Refusal::new(&object, None, Why::Malformed("bundle reconciliation disagrees with the signed manifest"));
        let mut remote = BTreeSet::new_in(alloc);
        let mut local = BTreeSet::new_in(alloc);
        for it in &bundle.segments {
            let id = it.digest();
            remote.insert(id.0.0);
            let here = match known {
                Some(known) => known.get(&id),
                None => self.held.get(&id).filter(|held| held.namespace == bundle.namespace).map(|held| &held.segment),
            };
            if let Some(here) = here {
                if here != it {
                    return Err(mismatch().into());
                }
                local.insert(id.0.0);
            }
        }
        // Keep the receiver's working set bounded by the signed bundle's size. Include
        // matching segments before taking unrelated ones from the same namespace.
        match known {
            Some(known) => {
                for id in known.keys() {
                    if local.len() >= bundle.segments.len() {
                        break;
                    }
                    local.insert(id.0.0);
                }
            }
            None => {
                for (id, held) in &self.held {
                    if local.len() >= bundle.segments.len() {
                        break;
                    }
                    if held.namespace == bundle.namespace {
                        local.insert(id.0.0);
                    }
                }
            }
        }
        let mut keys = LinearGuard::new(cap::Vec::new(), |v| v.drop_with(alloc));
        with alloc = alloc { keys.try_extend_from_iter(local.iter().copied())?; }
        let mut receiver = Reconciler::new(&keys, alloc).map_err(invalid)?;
        let (mut offset, mut at) = (0, 0);
        while at < symbol_limit(bundle.segments.len()) && !receiver.is_complete() {
            let count = frame_symbols(at);
            let len = crate::wide(frame_len(count).map_err(invalid)?);
            let bytes = self.get(Op::Get { name: object, range: Some((offset, len)), most: len }, object)?;
            if crate::wide(bytes.len()) != len {
                return Err(mismatch().into());
            }
            let decoded = decode_frame(&bytes, count, alloc).map_err(invalid)?;
            let batch = Batch::decode(decoded.as_slice(), count).map_err(invalid)?;
            for symbol in batch.symbols() {
                receiver.push(symbol).map_err(invalid)?;
            }
            offset += len;
            at += count;
        }
        let diff = receiver.finish().map_err(invalid)?;
        // A checksum detects transport damage. The authenticated manifest also rules out a
        // forged but decodable sketch before it can steer which segment requests we make.
        for key in &diff.local_only {
            if !local.remove(key) {
                return Err(mismatch().into());
            }
        }
        let mut remote_only = BTreeSet::new_in(alloc);
        for key in &diff.remote_only {
            if !local.insert(*key) || !remote_only.insert(*key) {
                return Err(mismatch().into());
            }
        }
        if local != remote {
            return Err(mismatch().into());
        }
        with alloc = alloc {
            wanted.try_extend_from_iter(bundle.segments.iter().filter(|it| remote_only.contains(&it.digest().0.0)).copied())?;
        }
        Ok(diff.metrics)
    }

    /// [`Remote::bundle_ahead`], each segment proven here and handed to `sink` (a taker that is
    /// not the plain store).
    pub fn bundle(&mut self, namespace: Namespace, id: &BundleId, sink: &mut dyn FnMut(Proven<'a>) -> Result<(), Failure<'a>>) -> Result<Bundle<'a>, Failure<'a>> {
        let bundle = self.bundle_ahead(namespace, id)?;
        for it in &bundle.segments {
            let fetched = self.held.remove(&it.digest()).ok_or(Failure::Misused(Misuse::BundleSegmentNotHeld))?;
            let proven = self.trusted.prove(fetched, self.alloc, self.ledger)?;
            sink(proven)?;
        }
        Ok(bundle)
    }

    fn get(&mut self, op: Op<'a>, object: ObjectName) -> Result<Payload<'a, u8>, Failure<'a>> {
        let mut one = GetOne { alloc: self.alloc, state: One::ToAsk(op), object, pending: Pending::new(self.alloc) };
        let got = drive(&mut one, &mut *self.bucket, &mut |()| Ok(()), self.alloc);
        self.report.counts = self.bucket.counts();
        got
    }

    // Source addresses reads by digest alone. A later lookup must never redirect a
    // pending read or cause a held segment to be served under another namespace.
    fn check_location(&self, namespace: Namespace, segment: &SegmentRef) -> Result<(), Refusal> {
        if let Some(found) = self.located.get(&segment.digest()) {
            if *found != namespace {
                return Err(Refusal::new("segment location", None, Why::Namespace { found: found.0, wanted: namespace.0 }));
            }
        }
        Ok(())
    }

    fn located(&self, segment: &SegmentId) -> Result<Namespace, StoreError> {
        self.located.get(segment).copied().ok_or(StoreError::Other {
            what: "a segment asked of the remote source before a find or a bundle named it: its namespace is not known, so it is not fetched",
        })
    }
}

pub(crate) fn sketch_error(error: blaze_cas::iblt::Error) -> Why {
    use blaze_cas::iblt::Error;
    match error {
        Error::Frame => Why::Malformed("invalid bundle reconciliation frame"),
        Error::Corrupt => Why::Malformed("inconsistent bundle reconciliation symbols"),
        Error::Incomplete => Why::Malformed("incomplete bundle reconciliation stream"),
        Error::Capacity => Why::Malformed("bundle reconciliation capacity exceeded"),
        Error::Allocation(cause) => Why::Allocation(cause),
        Error::Narrow(_) => Why::Malformed("bundle reconciliation count or index out of range"),
    }
}

/// A name built from parts already validated: one that fails is a bug here, said as one.
fn named(name: Result<ObjectName, name::BadName>) -> Result<ObjectName, StoreError> {
    name.map_err(|bad| StoreError::Other { what: match bad.why {
        name::NameWhy::Empty => "empty bucket name part",
        name::NameWhy::TooLong => "bucket name too long",
        name::NameWhy::Dot => "bucket name part starts or ends with a dot",
        name::NameWhy::Reserved => "reserved bucket name part",
        name::NameWhy::Byte { .. } => "invalid byte in bucket name",
        name::NameWhy::Local => "local namespace has no bucket name",
    } })
}

/// A failure of the bucket as the store's error, at the [`Source`] boundary. The object a
/// failure names is not carried: `StoreError::Remote` holds a fixed phrase and a status (0: the
/// bucket gave none; 404: an object a signed object names is missing), and nothing else here
/// fits (the report lists the variant this wants).
pub fn store_error(failure: &Failure<'_>) -> StoreError {
    let remote = |what| StoreError::Remote { what, status: 0 };
    match failure {
        Failure::Refused(refusal) => match &refusal.why {
            Why::Segment(why) => why.clone(),
            Why::Wire(why) => StoreError::Wire { what: "an object of the bucket", why: *why },
            why => remote(refused(why)),
        },
        Failure::Allocation(why) => StoreError::Other { what: why.what() },
        Failure::Unreachable { .. } => remote("the bucket did not answer (not asked again)"),
        Failure::TimedOut { .. } => remote("the bucket gave no answer by its deadline (not asked again)"),
        Failure::Missing { .. } => StoreError::Remote { what: "an object a signed object names is not in the bucket", status: 404 },
        Failure::Contended { .. } => remote("another pusher moved the root under each attempt"),
        Failure::LostRace { .. } => remote("the root read back is another pusher's"),
        Failure::NotConfigured { .. } => StoreError::Other { what: "the shared cache is not configured" },
        Failure::Sink(_) => StoreError::Other { what: "what the remote source fetched was not taken" },
        Failure::Misused(_) => StoreError::Other { what: "the remote source was used against its contract" },
    }
}

/// Why an object of the bucket (a root, a key list, a shard, a bundle) was refused, as a fixed
/// phrase.
fn refused(why: &Why) -> &'static str {
    match why {
        Why::Allocation(_) => "memory allocation refused for a bucket object",
        Why::Signature(_) => "an object of the bucket refused: its signature does not verify",
        Why::UnknownSigner => "an object of the bucket refused: its signer is not trusted for its namespace",
        Why::Revoked => "an object of the bucket refused: its signer is revoked",
        Why::NotValid { .. } => "an object of the bucket refused: its signer was not valid when it was issued",
        Why::Role { .. } => "an object of the bucket refused: its signer may not sign it",
        Why::Namespace { .. } => "an object of the bucket refused: it is of another namespace",
        Why::Toolchain => "an object of the bucket refused: it is of another toolchain",
        Why::Digest => "an object of the bucket refused: its bytes are not the ones its digest names",
        Why::TooLarge { .. } => "an object of the bucket refused: it is larger than its kind may be",
        Why::TooMany { .. } => "an object of the bucket refused: it holds more items than its kind may",
        Why::Segment(_) => "an object of the bucket refused: the plain store refuses it as a segment",
        Why::Statement(_) => "an object of the bucket refused: its statement is refused",
        Why::Wire(_) => "an object of the bucket refused: it is not of its form",
        Why::Length { .. } => "an object of the bucket refused: its length is not the one named for it",
        Why::Malformed(_) => "an object of the bucket refused: it is not well formed",
        Why::OutsideSegment => "an object of the bucket refused: an index entry places a record outside its segment",
        Why::StaleKeyList { .. } => "an object of the bucket refused: a key list older than one already seen",
        Why::NotDeterministic { .. } => "an object of the bucket refused: two builders made different values under one key",
        Why::Private { .. } => "an object of the bucket refused: a segment of one namespace was to go to another",
        Why::Tier => "an object of the bucket refused: only the top tier is shared in a public namespace",
        Why::Name(_) => "an object of the bucket refused: a name part is refused",
    }
}

impl Source for Remote<'_, '_> {
    /// Asks `namespace`'s index alone (its root, key list and shards, each checked to be of
    /// `namespace`), and answers each key from that answer only: nothing found in another
    /// namespace is ever put in `found`. The shard entry carries no tag, so a key is matched by
    /// its content id (which hashes its kind in), not by `tag`.
    fn find(&mut self, namespace: Namespace, keys: &[RecordRef], found: &mut [Option<Located>]) -> Result<(), StoreError> {
        if found.len() != keys.len() {
            return Err(StoreError::Other { what: "a find whose answer is not one slot per key" });
        }
        found.fill(None);
        let alloc = self.alloc;
        let mut requested = LinearGuard::new(cap::Vec::new(), |v| v.drop_with(alloc));
        with alloc = alloc {
            requested.try_extend_from_iter(keys.iter().map(|it| it.key.0)).map_err(|why| store_error(&Failure::Allocation(why)))?;
        }
        let answer = self.find_entries(namespace, &requested).map_err(|it| store_error(&it))?;
        let mut by_key: BTreeMap<[u8; 32], &Entry, Alloc<'_>> = BTreeMap::new_in(alloc);
        by_key.extend(answer.found().iter().map(|it| (it.key, it)));
        for (slot, key) in found.iter_mut().zip(keys) {
            *slot = by_key.get(&key.key.0).map(|it| Located { segment: *it.segment(), at: it.at(), len: it.payload_len() });
        }
        Ok(())
    }

    /// A segment fetched ahead (a bundle) is copied out of what is held, and let go once read
    /// whole; any other range is one ranged GET of exactly its length.
    fn fetch_into(&mut self, segment: &SegmentRef, range: Range<u64>, out: &mut [u8]) -> Result<(), StoreError> {
        let id = segment.digest();
        let len = match range.end.checked_sub(range.start) {
            Some(len) if range.end <= segment.size() && len == crate::wide(out.len()) => len,
            Some(_) | None => return Err(StoreError::Other { what: "a fetch whose range is not inside its segment, or not its buffer's length" }),
        };
        let namespace = self.located(&id)?;
        if len == 0 {
            return Ok(());
        }
        if let Some(held) = self.held.get(&id) {
            if crate::wide(held.bytes.len()) != segment.size() {
                return Err(StoreError::Fetched { segment: id, len: crate::wide(held.bytes.len()), wanted: segment.size() });
            }
            let invalid = || StoreError::Other { what: "requested range outside the held segment" };
            let (Ok(start), Ok(end)) = (usize::try_from(range.start), usize::try_from(range.end)) else {
                return Err(StoreError::Other { what: "held segment offset exceeds address space" });
            };
            out.copy_from_slice(held.bytes.as_slice().get(start..end).ok_or_else(invalid)?);
            if range.start == 0 && range.end == segment.size() {
                self.held.remove(&id);
            }
            return Ok(());
        }
        let object = named(name::segment(namespace, &self.trusted.toolchain, &id.0))?;
        let bytes = self.get(Op::Get { name: object, range: Some((range.start, len)), most: len }, object).map_err(|it| store_error(&it))?;
        if crate::wide(bytes.len()) != len {
            return Err(StoreError::Fetched { segment: id, len: crate::wide(bytes.len()), wanted: len });
        }
        out.copy_from_slice(&bytes);
        Ok(())
    }

    fn statement(&mut self, segment: &SegmentRef) -> Result<Statement, StoreError> {
        let id = segment.digest();
        let namespace = self.located(&id)?;
        let decoded = match self.held.get(&id) {
            Some(held) => Statement::decode(&held.statement),
            None => {
                let object = named(name::statement(namespace, &self.trusted.toolchain, &id.0))?;
                let bytes = self.get(Op::Get { name: object, range: None, most: crate::wide(Statement::LEN) }, object).map_err(|it| store_error(&it))?;
                Statement::decode(&bytes)
            }
        };
        decoded.map_err(|why| StoreError::Wire { what: "a segment's statement", why })
    }
}
