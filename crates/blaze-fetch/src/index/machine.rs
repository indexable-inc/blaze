//! The index machine (sans-IO, rule 14): a batch of asks in, effects out, completions in, each
//! ask's index files and how each ended out. It owns no socket, file or clock: the time comes
//! with each call and each request carries its deadline (rules 15, 18, 44 are the driver's).
//!
//! A batch goes:
//!
//! 1. Each ask names the files it needs: its crate's, or for [`QueryKind::AlternativeNames`]
//!    every spelling of it with `-` and `_` swapped (cargo's `UncanonicalizedIter`, at most
//!    [`MOST_SPELLINGS`]). Files are told apart by their index path (lower case), so two asks
//!    of one crate in a batch, in any case, are one file and one request.
//! 2. [`IndexEffect::Read`] for every file: the driver reads its cache record (where:
//!    [`super::request::cache_path_in`]) and answers [`Index::read`] with its bytes or none.
//!    A record is opened in place ([`IndexView::open`]) for its validator; a record of an old
//!    form is counted ([`Index::rebuilt`]) and asked for whole; a damaged one fails its file.
//!    Under [`Update::CacheFirst`] a file whose record opened ends here, asking nothing.
//! 3. Once every read is in, ONE batch of [`IndexEffect::Http`], at most
//!    [`Limits::in_flight_most`] at once: each with the validator as its condition
//!    (`If-None-Match` or `If-Modified-Since`), a byte limit and a deadline.
//! 4. A 200 is parsed ([`super::line::parse_in`]) into a new record, which the driver keeps
//!    by [`IndexEffect::Write`] and answers [`Index::written`]; a 304 keeps the record read,
//!    never parsed again; a 404, 410 or 451 is "no such crate", an answer. Any other answer or
//!    failure (no connection, a reset, a timeout, 429, 5xx included) fails its file with a
//!    typed [`IndexWhy`] at once: one try, as the fetch machine tries (D172, rule 3); the
//!    caller's next command asks again.
//! 5. [`Index::is_done`]: each ask's files ([`Index::files_of`]) and how each ended
//!    ([`Index::end`]): the record read ([`FileEnd::Cached`]), the record written
//!    ([`FileEnd::Fetched`]), no such crate ([`FileEnd::Absent`]) or why not
//!    ([`FileEnd::Failed`]).
//!
//! The answer is plain rows, read in place from the records ([`IndexView`]). No resolver reads
//! them today: blaze-resolve, which did, was deleted with the cargo layer (2544cddab3).

#![blaze::sans_io]

use blaze_own::{Alloc, AllocFailure, BTreeMap, BTreeSet, Box, DropWith, FixedString, Int as _, LinearGuard, String};
use blaze_own::cap::{Vec as CapVec, VecDeque};
use blaze_text::{Put, PutDisplay as _, Show, Writes as _};

use super::line::{self, IndexLimits, IndexRefused};
use super::record::{IndexView, MAX_RECORD_BYTES, Validator, ViewRefused};
use super::request::{self, AnswerKind, INDEX_HEADERS, NameRefused, RegistryKey};
use crate::auth::{AuthToken, ResolveOutcome, ResolvedCredential, UnauthorizedInfo, fixed_truncate};
use crate::fetch::{Limits, NetFailure, StoreFailure};

/// The most spellings of one name an [`QueryKind::AlternativeNames`] ask reads (cargo's bound
/// on `UncanonicalizedIter`).
pub const MOST_SPELLINGS: u32 = 1024;
const MAX_BATCH_FILES: u32 = 65_536;

/// How an ask matches: cargo's `QueryKind`, variant for variant.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum QueryKind {
    Exact,
    RejectedVersions,
    /// Every spelling with `-` and `_` swapped: one file each.
    AlternativeNames,
    Normalized,
}

/// One query of the registry: a crate's name and how it matches (a resolver's ask, its
/// dependency named by `package_name()`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct IndexAsk<'n> {
    pub name: &'n str,
    pub kind: QueryKind,
}

/// Whether a file held in the cache is asked about again.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Update {
    /// Every file is asked for once, conditionally: cargo when it updates the index.
    Check,
    /// A file whose record is held stands, asking nothing: cargo when every package it is asked
    /// about is locked, and offline.
    CacheFirst,
}

/// Which request of a file an answer is to: a later request of the same file has another
/// `seq`, so an answer after its deadline is told apart and ignored.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FileAsk {
    pub file: u32,
    pub seq: u32,
}

/// Authentication configuration for a sparse index batch (issue #315).
///
/// [`blaze_text::DebugForm`] is guaranteed secret-free because [`AuthToken`] redacts itself.
pub struct IndexAuth {
    /// Human-readable registry name (e.g. `"my-private"`, `"crates-io"`), used in 401 errors.
    pub registry: FixedString<128>,
    /// Whether `config.json` declared `"auth-required": true`.
    pub auth_required: bool,
    /// Resolved credential, attached when [`request::should_authenticate`] holds.
    pub credential: Option<ResolvedCredential>,
    /// Description of credential sources checked when `credential` is `None`.
    pub checked_sources: FixedString<256>,
}

impl IndexAuth {
    /// Unauthenticated index access (default for anonymous public registries).
    pub fn none(index_url: &str, _alloc: Alloc<'_>) -> IndexAuth {
        IndexAuth {
            registry: fixed_truncate(index_url),
            auth_required: false,
            credential: None,
            checked_sources: fixed_truncate("none configured"),
        }
    }

    /// Builds an [`IndexAuth`] from a [`ResolveOutcome`] and `config.json`'s `auth_required`.
    pub fn from_outcome(outcome: ResolveOutcome, auth_required: bool, _alloc: Alloc<'_>) -> IndexAuth {
        match outcome {
            ResolveOutcome::Found(cred) => IndexAuth {
                registry: cred.registry,
                auth_required,
                credential: Some(cred),
                checked_sources: FixedString::new(),
            },
            ResolveOutcome::Missing { registry, checked_sources } => IndexAuth {
                registry,
                auth_required,
                credential: None,
                checked_sources,
            },
        }
    }
}

/// What the machine asks its driver to do.
pub enum IndexEffect<'a, F: FnOnce(CapVec<u8>)> {
    /// Read the cache record of `file` ([`Index::path`] under the registry's folder): answer
    /// with [`Index::read`].
    Read { file: u32 },
    /// A GET of `url` with `headers`, optional `condition`, and optional redacted `authorization`
    /// (`Authorization` header value): answer with [`Index::answered`], giving the answer's `ETag`
    /// and `Last-Modified`. A body past `most` bytes is not read ([`NetFailure::TooBig`]);
    /// `deadline_ns` is on the machine's clock.
    Http {
        ask: FileAsk,
        url: String<Alloc<'a>>,
        headers: &'static [(&'static str, &'static str)],
        condition: Option<(&'static str, String<Alloc<'a>>)>,
        authorization: Option<Box<AuthToken, Alloc<'a>>>,
        most: u64,
        deadline_ns: u64,
    },
    /// Keep `record` as `file`'s cache record, whole or not at all (the directory grant's
    /// `publish`), and keep its bytes for the answer: answer with [`Index::written`].
    Write { file: u32, record: LinearGuard<CapVec<u8>, F> },
}

/// An answer to [`IndexEffect::Http`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum IndexReply<'b> {
    /// The final answer, its whole body and the two headers the protocol reads.
    Body { status: u16, etag: Option<&'b str>, last_modified: Option<&'b str>, bytes: &'b [u8] },
    Failed(NetFailure),
}

/// Why a file has no record.
#[derive(Clone, PartialEq, Eq)]
pub enum IndexWhy {
    /// The registry answered `status` to the one try (D172).
    Status { status: u16 },
    /// The one try had no answer (D172).
    Net { failure: NetFailure },
    /// A 401: the registry requires authentication or rejected the credentials sent. Names the
    /// registry and credential source checked without ever leaking token bytes.
    Unauthorized(UnauthorizedInfo),
    /// A body longer than its limit came anyway.
    TooBig { most: u64, got: u64 },
    /// A 304 to a request that asked with no validator: the registry's mistake.
    NotModifiedUnasked,
    /// The file's lines are not an index's.
    Refused(IndexRefused),
    /// The cache record is damaged.
    Cache(ViewRefused),
    /// The cache did not keep the new record.
    Store(StoreFailure),
}

impl Show for IndexWhy {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            IndexWhy::Status { status } => out.str("the registry answered ").int(*status),
            IndexWhy::Net { failure } => out.str(failure.name()),
            IndexWhy::Unauthorized(info) => out.show(info),
            IndexWhy::TooBig { most, got } => out.str("an index file of ").byte_count(*got).str(", past its limit of ").byte_count(*most),
            IndexWhy::NotModifiedUnasked => out.str("the registry answered 304 to a request with no validator"),
            IndexWhy::Refused(why) => out.str("its index file: ").show(why),
            IndexWhy::Cache(why) => out.str("its cache record: ").show(why),
            IndexWhy::Store(StoreFailure::Io) => out.str("its cache record was not kept: a write failed"),
            IndexWhy::Store(StoreFailure::Full) => out.str("its cache record was not kept: the disk is full"),
        };
    }
}

/// How a file ended, or that it has not.
#[derive(Clone, PartialEq, Eq)]
pub enum FileEnd {
    Pending,
    /// The record the driver read stands (a 304, or [`Update::CacheFirst`]).
    Cached,
    /// The record of the last [`IndexEffect::Write`] for the file.
    Fetched,
    /// The registry has no such crate: no versions.
    Absent,
    Failed(IndexWhy),
}

/// A batch the machine refuses to start: the driver's mistake, named (rule 19).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Refused {
    Alloc(AllocFailure),
    /// The index URL is malformed or a request exceeds the URL limit.
    Url,
    /// Ask `ask`'s name has no index file.
    Name { ask: u32, why: NameRefused },
    /// Too many asks or expanded spellings for one batch.
    TooManyFiles,
}

impl Show for Refused {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Refused::Alloc(why) => out.put_display(why),
            Refused::Url => out.str("expected `sparse+https://…/` with request URLs up to ").int(request::MAX_URL_BYTES).str(" bytes"),
            Refused::Name { ask, why } => out.str("ask ").int(*ask).str(": ").show(why),
            Refused::TooManyFiles => out.str("more index files than a batch counts"),
        };
    }
}

/// A bug planted by a test, to show its oracle catches it: only ever in this crate's tests.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum IndexPlant {
    None,
    /// A request carries no condition though the cache holds the file's validator.
    NoValidator,
    /// A request omits the `Authorization` header even though credentials are required/configured.
    DropAuth,
}

#[cfg(test)]
thread_local! {
    pub(crate) static INDEX_PLANT: core::cell::Cell<IndexPlant> = const { core::cell::Cell::new(IndexPlant::None) };
}

/// Whether `plant` is planted: only ever in this crate's tests.
#[cfg(test)]
fn index_planted(plant: IndexPlant) -> bool {
    INDEX_PLANT.get() == plant
}

/// Whether `plant` is planted: never, outside tests.
#[cfg(not(test))]
#[inline(always)]
fn index_planted(_plant: IndexPlant) -> bool {
    false
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Phase {
    ReadQueued,
    /// Its cache record asked for.
    Reading,
    Ready,
    Asked { seq: u32, deadline: u64, conditional: bool },
    WriteQueued,
    /// Its new record handed to the driver to keep.
    Writing,
    Done,
}

/// A validator kept from a cache record, in the machine's allocator.
enum Held<'a> {
    None,
    Etag(String<Alloc<'a>>),
    LastModified(String<Alloc<'a>>),
}

struct File<'a> {
    /// The name in lower case, as its file is named.
    spelling: String<Alloc<'a>>,
    /// Its index path (`se/rd/serde`).
    path: String<Alloc<'a>>,
    held: Held<'a>,
    /// Whether the active HTTP request carried an `Authorization` header.
    token_sent: bool,
    phase: Phase,
    seq: u32,
    end: FileEnd,
}

impl File<'_> {
    fn validator(&self) -> Validator<'_> {
        match &self.held {
            Held::None => Validator::None,
            Held::Etag(tag) => Validator::Etag(tag.as_str()),
            Held::LastModified(time) => Validator::LastModified(time.as_str()),
        }
    }
}

/// The machine: see the module.
pub struct Index<'a> {
    /// The full sparse index URL (`sparse+https://.../`), used for auth scoping.
    index_url: String<Alloc<'a>>,
    /// The index's URL less `sparse+`, ending in `/`.
    base: String<Alloc<'a>>,
    registry: RegistryKey,
    auth: Box<IndexAuth, Alloc<'a>>,
    update: Update,
    limits: Limits,
    file_limits: IndexLimits,
    files: CapVec<File<'a>>,
    /// Each ask's run in `ask_files`: its first and how many.
    asks: CapVec<(u32, u32)>,
    ask_files: CapVec<u32>,
    reads: VecDeque<u32>,
    ready: VecDeque<u32>,
    writes: VecDeque<(u32, CapVec<u8>)>,
    /// Deadline first, with file ID breaking ties between simultaneous requests.
    asked: BTreeSet<(u64, u32), Alloc<'a>>,
    reads_left: usize,
    left: usize,
    stale: u64,
    fetched_bytes: u64,
    parsed: u32,
    rebuilt: u32,
    alloc: Alloc<'a>,
}

impl Drop for Index<'_> {
    fn drop(&mut self) {
        with alloc = self.alloc {
            self.files.clear_and_free();
            self.asks.clear_and_free();
            self.ask_files.clear_and_free();
            blaze_own::replace_linear(&mut self.reads, VecDeque::new()).free();
            blaze_own::replace_linear(&mut self.ready, VecDeque::new()).free();
            while let Some((_, record)) = self.writes.pop_front() {
                record.free();
            }
            blaze_own::replace_linear(&mut self.writes, VecDeque::new()).free();
        }
    }
}

impl<'a> Index<'a> {
    /// A machine over `asks` of the registry whose index is `index_url`
    /// (`sparse+https://index.crates.io/`, [`request::CRATES_IO_INDEX`]), without credentials.
    pub fn new(
        index_url: &str,
        asks: &[IndexAsk<'_>],
        update: Update,
        limits: Limits,
        file_limits: IndexLimits,
        alloc: Alloc<'a>,
    ) -> Result<Index<'a>, Refused> {
        let auth = IndexAuth::none(index_url, alloc);
        Index::with_auth(index_url, asks, update, limits, file_limits, auth, alloc)
    }

    /// A machine over `asks` of the registry whose index is `index_url`, carrying explicit
    /// authentication configuration (`auth`).
    pub fn with_auth(
        index_url: &str,
        asks: &[IndexAsk<'_>],
        update: Update,
        limits: Limits,
        file_limits: IndexLimits,
        auth: IndexAuth,
        alloc: Alloc<'a>,
    ) -> Result<Index<'a>, Refused> {
        let Some(base) = index_url.strip_prefix("sparse+").filter(|it| it.starts_with("https://") && it.ends_with('/')) else {
            return Err(Refused::Url);
        };
        if base.len() > request::MAX_URL_BYTES {
            return Err(Refused::Url);
        }
        if asks.len() > MAX_BATCH_FILES.widen_to::<usize>() {
            return Err(Refused::TooManyFiles);
        }
        let mut index = Index {
            index_url: String::try_from_str_in(index_url, alloc).map_err(Refused::Alloc)?,
            base: String::try_from_str_in(base, alloc).map_err(Refused::Alloc)?,
            registry: RegistryKey::of(index_url),
            auth: Box::try_new_in(auth, alloc).map_err(|error| Refused::Alloc(error.why))?,
            update,
            limits,
            file_limits,
            files: CapVec::new(),
            asks: CapVec::new(),
            ask_files: CapVec::new(),
            reads: VecDeque::new(),
            ready: VecDeque::new(),
            writes: VecDeque::new(),
            asked: BTreeSet::new_in(alloc),
            reads_left: 0,
            left: 0,
            stale: 0,
            fetched_bytes: 0,
            parsed: 0,
            rebuilt: 0,
            alloc,
        };
        with alloc = alloc {
            index.asks.try_reserve_exact(asks.len()).map_err(Refused::Alloc)?;
            index.ask_files.try_reserve_exact(asks.len()).map_err(Refused::Alloc)?;
        }
        // The lower-case spelling is the final path component and determines the prefix.
        let mut by_spelling: BTreeMap<String<Alloc<'a>>, u32, Alloc<'a>> = BTreeMap::new_in(alloc);
        let mut spelling = String::new_in(alloc);
        // Each narrowing failure means a file or ask index exceeded the u32 batch limit.
        let batch_index = |n: usize| u32::try_from(n).map_err(|_overflow| Refused::TooManyFiles);
        for (at, ask) in asks.iter().enumerate() {
            let ask_id = batch_index(at)?;
            let refused = |why| Refused::Name { ask: ask_id, why };
            request::check_name(ask.name).map_err(refused)?;
            let first = batch_index(index.ask_files.len())?;
            // The separators' places: each spelling swaps some of them.
            let swaps = ask.name.bytes().filter(|it| matches!(it, b'-' | b'_')).count();
            let spellings = match ask.kind {
                QueryKind::AlternativeNames if swaps >= 10 => MOST_SPELLINGS,
                QueryKind::AlternativeNames => 1 << swaps,
                QueryKind::Exact | QueryKind::RejectedVersions | QueryKind::Normalized => 1,
            };
            // Each new file consumes one slot in this run, so its ID fits as well.
            if spellings > MAX_BATCH_FILES - first {
                return Err(Refused::TooManyFiles);
            }
            spelling.clear();
            spelling.try_reserve(ask.name.len()).map_err(Refused::Alloc)?;
            for combo in 0..spellings {
                spelling.clear();
                let mut remaining = combo;
                for ch in ask.name.chars() {
                    match ch {
                        '-' | '_' if ask.kind == QueryKind::AlternativeNames => {
                            spelling.push(if remaining & 1 == 1 { '-' } else { '_' });
                            remaining >>= 1;
                        }
                        ch => spelling.push(ch.to_ascii_lowercase()),
                    }
                }
                let file = match by_spelling.get(spelling.as_str()) {
                    Some(file) => *file,
                    None => {
                        let next = batch_index(index.files.len())?;
                        let name = String::try_from_str_in(spelling.as_str(), alloc).map_err(Refused::Alloc)?;
                        let _prior = by_spelling.try_insert(name, next).map_err(|error| Refused::Alloc(error.why))?;
                        index.add_file(next, spelling.as_str(), ask_id)?;
                        next
                    }
                };
                // Different combos differ at a separator, so a single ask never repeats a file.
                with alloc = alloc { index.ask_files.try_push(file) }.map_err(|error| Refused::Alloc(error.why))?;
            }
            with alloc = alloc { index.asks.push((first, spellings)); }
        }
        Ok(index)
    }

    /// Queue the first read in discovery order.
    fn add_file(&mut self, at: u32, spelling: &str, ask: u32) -> Result<(), Refused> {
        // The longest validated prefix is "ab/cd/".
        let mut path = String::try_with_capacity_in(spelling.len() + 6, self.alloc).map_err(Refused::Alloc)?;
        request::index_path_in(spelling, &mut path).map_err(|why| Refused::Name { ask, why })?;
        if path.len() > request::MAX_URL_BYTES - self.base.len() {
            return Err(Refused::Url);
        }
        with alloc = self.alloc {
            self.files.try_push(File {
                spelling: String::try_from_str_in(spelling, self.alloc).map_err(Refused::Alloc)?,
                path,
                held: Held::None,
                token_sent: false,
                phase: Phase::ReadQueued,
                seq: 0,
                end: FileEnd::Pending,
            }).map_err(|error| Refused::Alloc(error.why))?;
            self.reads.try_push_back(at).map_err(|error| Refused::Alloc(error.why))?;
        }
        self.reads_left += 1;
        self.left += 1;
        Ok(())
    }

    /// The next effect to do at `now`, or `None` until a completion comes or
    /// [`Index::next_deadline`] passes.
    pub fn poll(&mut self, now: u64) -> Option<IndexEffect<'a, impl FnOnce(CapVec<u8>) + use<'a>>> {
        self.expire(now);
        if let Some(file) = self.reads.pop_front() {
            self.files.get_mut(file.widen_to::<usize>())?.phase = Phase::Reading;
            return Some(IndexEffect::Read { file });
        }
        let write = with alloc = self.alloc { self.writes.pop_front() };
        if let Some((file, record)) = write {
            let alloc = self.alloc;
            let record = LinearGuard::new(record, move |bytes| bytes.drop_with(alloc));
            self.files.get_mut(file.widen_to::<usize>())?.phase = Phase::Writing;
            return Some(IndexEffect::Write { file, record });
        }
        // The requests go as one batch, once every cache record is read.
        if self.reads_left != 0 || self.asked.len() >= self.limits.in_flight_most.widen_to::<usize>() {
            return None;
        }
        // A refused request has no response to wake the driver. Keep polling the queue.
        while let Some(file) = self.ready.pop_front() {
            match self.ask(file, now) {
                Ok(effect) => return effect,
                Err(why) => self.fail_alloc(file, why),
            }
        }
        None
    }

    /// The cache record of `file` as the driver read it: its bytes, or `None` when it has none.
    pub fn read(&mut self, file: u32, record: Option<&[u8]>) {
        let Some(state) = self.files.get_mut(file.widen_to::<usize>()) else { return };
        if state.phase != Phase::Reading {
            self.stale = self.stale.saturating_add(1);
            return;
        }
        // Read: from here the file waits on its request, or has ended.
        self.reads_left -= 1;
        state.phase = Phase::Ready;
        if let Some(bytes) = record {
            if bytes.len().widen_to::<u64>() > MAX_RECORD_BYTES {
                return self.fail(file, IndexWhy::TooBig { most: MAX_RECORD_BYTES, got: bytes.len().widen_to::<u64>() });
            }
            match IndexView::open(bytes) {
                Ok(view) if view.name() != state.spelling.as_str() => {
                    self.fail(file, IndexWhy::Cache(ViewRefused::OtherFile));
                    return;
                }
                Ok(_) if self.update == Update::CacheFirst => {
                    self.finish(file, FileEnd::Cached);
                    return;
                }
                Ok(view) => {
                    let alloc = self.alloc;
                    let held = match view.validator() {
                        Validator::None => Ok(Held::None),
                        Validator::Etag(tag) => String::try_from_str_in(tag, alloc).map(Held::Etag),
                        Validator::LastModified(time) => String::try_from_str_in(time, alloc).map(Held::LastModified),
                    };
                    state.held = match held {
                        Ok(held) => held,
                        Err(why) => return self.fail_alloc(file, why),
                    };
                }
                // An old home's record: reported (`rebuilt`) and asked for whole.
                Err(ViewRefused::Old { .. }) => self.rebuilt += 1,
                Err(why) => {
                    self.fail(file, IndexWhy::Cache(why));
                    return;
                }
            }
        }
        // No later poll can open a slot when the network budget is zero.
        if self.limits.in_flight_most == 0 {
            self.fail(file, IndexWhy::Net { failure: NetFailure::Refused });
            return;
        }
        let queued = with alloc = self.alloc { self.ready.try_push_back(file) };
        if let Err(error) = queued {
            self.fail_alloc(file, error.why);
        }
    }

    fn ask<F: FnOnce(CapVec<u8>)>(&mut self, file: u32, now: u64) -> Result<Option<IndexEffect<'a, F>>, AllocFailure> {
        let alloc = self.alloc;
        let Some(state) = self.files.get_mut(file.widen_to::<usize>()) else { return Ok(None) };
        let mut url = String::try_with_capacity_in(self.base.len() + state.path.len(), alloc)?;
        url.str(self.base.as_str()).str(state.path.as_str());
        let condition = match index_planted(IndexPlant::NoValidator) {
            true => None,
            false => request::condition(state.validator())
                .map(|(name, value)| String::try_from_str_in(value, alloc).map(|value| (name, value)))
                .transpose()?,
        };
        let authenticate = request::should_authenticate(
            self.index_url.as_str(),
            self.auth.auth_required,
            self.auth.credential.is_some(),
        );
        let authorization = if !index_planted(IndexPlant::DropAuth) && authenticate {
            match self.auth.credential.as_ref() {
                Some(cred) => Some(Box::try_new_in(cred.token.clone_in(alloc), alloc).map_err(|error| error.why)?),
                None => None,
            }
        } else {
            None
        };
        let token_sent = authorization.is_some();
        let deadline = now.saturating_add(self.limits.ask_ns);
        self.asked.try_insert((deadline, file)).map_err(|error| error.why)?;
        state.seq += 1;
        state.token_sent = token_sent;
        state.phase = Phase::Asked { seq: state.seq, deadline, conditional: condition.is_some() };
        let ask = FileAsk { file, seq: state.seq };
        Ok(Some(IndexEffect::Http {
            ask,
            url,
            headers: &INDEX_HEADERS,
            condition,
            authorization,
            most: self.file_limits.most_bytes.min(IndexLimits::REAL.most_bytes),
            deadline_ns: deadline,
        }))
    }

    /// The answer to `ask`. No time is taken: nothing waits on an answer (no backoff, D172), and
    /// a deadline is checked at the next [`Index::poll`].
    pub fn answered(&mut self, ask: FileAsk, reply: IndexReply<'_>) {
        let Some(state) = self.files.get_mut(ask.file.widen_to::<usize>()) else { return };
        let Phase::Asked { seq, deadline, conditional } = state.phase else {
            self.stale = self.stale.saturating_add(1);
            return;
        };
        if seq != ask.seq {
            self.stale = self.stale.saturating_add(1);
            return;
        }
        let file = ask.file;
        self.asked.remove(&(deadline, file));
        let (status, etag, last_modified, bytes) = match reply {
            // One try (D172): the network's failure is the file's end now.
            IndexReply::Failed(failure) => return self.fail(file, IndexWhy::Net { failure }),
            IndexReply::Body { status, etag, last_modified, bytes } => (status, etag, last_modified, bytes),
        };
        match request::answer_kind(status) {
            AnswerKind::New => {
                let most = self.file_limits.most_bytes.min(IndexLimits::REAL.most_bytes);
                if bytes.len().widen_to::<u64>() > most {
                    return self.fail(file, IndexWhy::TooBig { most, got: bytes.len().widen_to::<u64>() });
                }
                self.fetched_bytes = self.fetched_bytes.saturating_add(bytes.len().widen_to::<u64>());
                self.parsed += 1;
                let validator = request::validator_of(etag, last_modified);
                let spelling = state.spelling.as_str();
                match line::parse_in(spelling, bytes, validator, self.file_limits, self.alloc) {
                    Ok(record) => {
                        let entry = (file, LinearGuard::dismiss(record));
                        let queued = with alloc = self.alloc { self.writes.try_push_back(entry) };
                        match queued {
                            Ok(()) => state.phase = Phase::WriteQueued,
                            Err(error) => {
                                error.value.1.drop_with(self.alloc);
                                self.fail_alloc(file, error.why);
                            }
                        }
                    }
                    Err(why) => self.fail(file, IndexWhy::Refused(why)),
                }
            }
            AnswerKind::NotModified if conditional => self.finish(file, FileEnd::Cached),
            AnswerKind::NotModified => self.fail(file, IndexWhy::NotModifiedUnasked),
            AnswerKind::NoSuchCrate => self.finish(file, FileEnd::Absent),
            AnswerKind::Unauthorized => {
                let token_sent = state.token_sent;
                let info = self.unauthorized_info(token_sent);
                self.fail(file, IndexWhy::Unauthorized(info));
            }
            // A 429 or 5xx is the registry's word now, as any other status (one try, D172).
            AnswerKind::Transient | AnswerKind::Other => self.fail(file, IndexWhy::Status { status }),
        }
    }

    /// The cache kept `file`'s new record, or did not.
    pub fn written(&mut self, file: u32, kept: Result<(), StoreFailure>) {
        let Some(state) = self.files.get(file.widen_to::<usize>()) else { return };
        if state.phase != Phase::Writing {
            self.stale = self.stale.saturating_add(1);
            return;
        }
        match kept {
            Ok(()) => self.finish(file, FileEnd::Fetched),
            Err(failure) => self.fail(file, IndexWhy::Store(failure)),
        }
    }

    /// The earliest time something is due without a completion: a request's deadline (there is
    /// no backoff: one try, D172).
    pub fn next_deadline(&self) -> Option<u64> {
        self.asked.first().map(|&(deadline, _)| deadline)
    }

    /// Every file of every ask has ended.
    pub fn is_done(&self) -> bool {
        self.left == 0
    }

    /// The registry, as its cache folder is named.
    pub fn registry(&self) -> RegistryKey {
        self.registry
    }

    /// How many files the batch reads.
    pub fn files(&self) -> u32 {
        // Each file occupies a slot in a batch capped at MAX_BATCH_FILES.
        u32::try_from(self.files.len()).unwrap_or(MAX_BATCH_FILES)
    }

    /// Ask `ask`'s files, in its spellings' order, or an empty slice for an unknown ask.
    pub fn files_of(&self, ask: u32) -> &[u32] {
        let Some(&(first, count)) = self.asks.get(ask.widen_to::<usize>()) else { return &[] };
        let Some(end) = first.checked_add(count) else { return &[] };
        self.ask_files.as_slice().get(first.widen_to::<usize>()..end.widen_to::<usize>()).unwrap_or(&[])
    }

    /// `file`'s index path (`se/rd/serde`): the URL's tail, and its cache record's under the
    /// registry's folder ([`request::cache_path_in`]). Empty for an unknown file.
    pub fn path(&self, file: u32) -> &str {
        self.files.get(file.widen_to::<usize>()).map(|state| state.path.as_str()).unwrap_or("")
    }

    /// `file`'s name, in lower case, or empty for an unknown file.
    pub fn spelling(&self, file: u32) -> &str {
        self.files.get(file.widen_to::<usize>()).map(|state| state.spelling.as_str()).unwrap_or("")
    }

    /// Unknown files have no terminal outcome and report `Pending`.
    pub fn end(&self, file: u32) -> &FileEnd {
        self.files.get(file.widen_to::<usize>()).map(|state| &state.end).unwrap_or(&FileEnd::Pending)
    }

    /// The first of ask `ask`'s files that failed, and why.
    pub fn failure(&self, ask: u32) -> Option<(u32, &IndexWhy)> {
        self.files_of(ask).iter().find_map(|file| match self.end(*file) {
            FileEnd::Failed(why) => Some((*file, why)),
            FileEnd::Pending | FileEnd::Cached | FileEnd::Fetched | FileEnd::Absent => None,
        })
    }

    /// Bytes of index files downloaded (200 answers' bodies).
    pub fn fetched_bytes(&self) -> u64 {
        self.fetched_bytes
    }

    /// Index files parsed: a 304 or a record that stands parses nothing.
    pub fn parsed(&self) -> u32 {
        self.parsed
    }

    /// Cache records of an old form, asked for whole: the driver reports them.
    pub fn rebuilt(&self) -> u32 {
        self.rebuilt
    }

    /// Answers and completions that came for nothing in flight.
    pub fn stale(&self) -> u64 {
        self.stale
    }

    /// Requests past their deadline failed as timeouts, at once (one try, D172).
    fn expire(&mut self, now: u64) {
        while let Some(&(deadline, file)) = self.asked.first() {
            if deadline > now {
                break;
            }
            self.asked.remove(&(deadline, file));
            self.fail(file, IndexWhy::Net { failure: NetFailure::Timeout });
        }
    }

    fn unauthorized_info(&self, token_sent: bool) -> UnauthorizedInfo {
        let registry = if self.auth.registry.is_empty() {
            self.index_url.as_str()
        } else {
            self.auth.registry.as_str()
        };
        // The longest source has a 256-byte program plus the provider label.
        let mut source = FixedString::<320>::new();
        if token_sent {
            if let Some(cred) = self.auth.credential.as_ref() {
                cred.source.show(&mut source);
            } else {
                source.str("configured credentials");
            }
        } else if !self.auth.checked_sources.is_empty() {
            source.str(self.auth.checked_sources.as_str());
        } else {
            source.str("none configured");
        }
        UnauthorizedInfo::new(registry, source.as_str(), token_sent)
    }

    fn fail_alloc(&mut self, file: u32, why: AllocFailure) {
        self.fail(file, IndexWhy::Refused(IndexRefused {
            line: 0, field: line::Field::File, bad: line::Bad::Alloc(why),
        }));
    }

    fn fail(&mut self, file: u32, why: IndexWhy) {
        self.finish(file, FileEnd::Failed(why));
    }

    fn finish(&mut self, file: u32, end: FileEnd) {
        let Some(state) = self.files.get_mut(file.widen_to::<usize>()) else { return };
        state.phase = Phase::Done;
        state.end = end;
        self.left -= 1;
    }
}

#[cfg(test)]
mod test_debug {
    use core::fmt;

    use super::*;

    impl<F: FnOnce(CapVec<u8>)> fmt::Debug for IndexEffect<'_, F> {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            match self {
                IndexEffect::Read { file } => f.debug_struct("Read").field("file", file).finish(),
                IndexEffect::Http { ask, url, headers, condition, authorization, most, deadline_ns } => f
                    .debug_struct("Http")
                    .field("ask", ask)
                    .field("url", &url.as_str())
                    .field("headers", headers)
                    .field("condition", condition)
                    .field("authorization", &authorization.as_deref())
                    .field("most", most)
                    .field("deadline_ns", deadline_ns)
                    .finish(),
                IndexEffect::Write { file, record } => {
                    f.debug_struct("Write").field("file", file).field("record_len", &record.len()).finish()
                }
            }
        }
    }

    impl fmt::Debug for IndexWhy {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            match self {
                IndexWhy::Status { status } => f.debug_struct("Status").field("status", status).finish(),
                IndexWhy::Net { failure } => f.debug_struct("Net").field("failure", failure).finish(),
                IndexWhy::Unauthorized(info) => f.debug_tuple("Unauthorized").field(info).finish(),
                IndexWhy::TooBig { most, got } => f.debug_struct("TooBig").field("most", most).field("got", got).finish(),
                IndexWhy::NotModifiedUnasked => f.write_str("NotModifiedUnasked"),
                IndexWhy::Refused(why) => f.debug_tuple("Refused").field(why).finish(),
                IndexWhy::Cache(why) => f.debug_tuple("Cache").field(why).finish(),
                IndexWhy::Store(why) => f.debug_tuple("Store").field(why).finish(),
            }
        }
    }

    impl fmt::Debug for FileEnd {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            match self {
                FileEnd::Pending => f.write_str("Pending"),
                FileEnd::Cached => f.write_str("Cached"),
                FileEnd::Fetched => f.write_str("Fetched"),
                FileEnd::Absent => f.write_str("Absent"),
                FileEnd::Failed(why) => f.debug_tuple("Failed").field(why).finish(),
            }
        }
    }
}
