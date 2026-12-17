//! The `UnitGraph` task (docs/plan/design/units.md, "The record"): which crates a request
//! compiles, and with which features and cfgs, as one record (blaze-unit-graph).
//!
//! Inputs, all known before the work: the lock's bytes, resolver, members, path packages and outside patches with the
//! digest of the `Units` record's out (what the workspace layout read, the toolchain's id with
//! it), the target and host descriptions and the ask. Their digest
//! ([`blaze_unit_graph::record::Source`]) is the task's source; the record is valid by its key.
//! Each dependency's manifests are read from its fetched sources' record through the
//! [`Records`] the driver passes (the records of the `Fetch` jobs it was handed, mapped); a
//! package whose record it was not handed is asked of `Fetch` ([`Entry::Need`]), so only what
//! the roots reach is ever fetched. One whose `Fetch` failed this command leaves no graph
//! ([`Entry::NotFetched`]); one whose sources are refused for good, when the graph reaches it,
//! leaves no graph either: [`UnitGraphTaskError::Missing`] names it with its finding.
//!
//! The record's bytes are a function of the graph alone: an edit to a member's manifest that
//! changes no resolution gives byte-equal bytes, so every task keyed by the record's digest is
//! cut off early.

use core::fmt;

use blaze_id::ContentId;
use blaze_manifest::lock::{Lock, LockId, LockSource};
use blaze_own::{Alloc, DropWith, cap::Vec};
use blaze_unit_graph::record::{self, NotItsCfg, Source};
use blaze_unit_graph::{
    Ask, ExternalRecords, LeftOut, Open, OutsidePatch, Package, Pass, Records, Resolution, Resolver, Scratch, SourceError, StoreSources, TargetDesc, Text, UnitError,
};

/// The most passes of the resolution: each pass asks for the packages one level deeper, so the
/// count is the graph's depth (tempo: 9). Past it, [`UnitGraphTaskError::Passes`] (rule 18).
pub const MOST_PASSES: u32 = 256;

/// What the task is handed.
pub struct UnitGraphInputs<'i, 'a> {
    pub lock: &'i [u8],
    /// The digest of what the workspace's layout read (its manifests and listings, in order).
    pub workspace_read: ContentId,
    /// Each member's lock id and facts.
    pub members: &'i [(LockId, Package<'a>)],
    /// Each non-member checkout path package's lock id and facts (from `[patch.*]` or path
    /// dependencies outside `workspace.members`).
    pub path_packages: &'i [(LockId, Package<'a>)],
    /// Root `[patch.*]` entries whose `path` left the layout's anchor: refused with
    /// `UnitError::PathOutsideAnchor` if reached while unanswered.
    pub outside_patches: &'i [OutsidePatch<'a>],
    pub resolver: Resolver,
    pub target: &'i TargetDesc<'a>,
    pub host: &'i TargetDesc<'a>,
    pub ask: &'i Ask<'a>,
}

/// The task's source: the digest of its inputs, computed before any work (rule 65).
pub fn source(inputs: &UnitGraphInputs<'_, '_>) -> ContentId {
    let UnitGraphInputs { lock, workspace_read, members, path_packages, outside_patches, resolver, target, host, ask } = inputs;
    let mut s = Source::new();
    s.lock(lock);
    s.workspace(&workspace_read.0);
    // Layout reads alone do not specify which facts the caller bound to each lock id.
    s.resolution(*resolver, members, path_packages, outside_patches);
    // The toolchain's id is not added here: the `Units` record's out already carries it, and
    // `workspace_read` is that (one home per input, rule 30).
    s.platform("target", target).platform("host", host);
    s.ask(ask);
    ContentId(s.finish().0)
}

/// Why the task failed: each names the thing.
#[derive(Debug)]
pub enum UnitGraphTaskError<'a> {
    InvalidLockId { id: LockId },
    SessionClosed,
    /// The lock's plan (blaze-fetch's) refused it.
    Source(SourceError<'a>),
    Resolve(UnitError<'a>),
    Cfg(NotItsCfg),
    Passes,
    TooManyNotFetched,
    /// The graph reached packages whose sources are refused for good (a checksum that is not
    /// the lock's, an archive that does not unpack, no manifest): no graph is made from the
    /// rest (blaze-unit-graph's `Pass::Partial`; states.md 35). Each `name version`, sorted
    /// by lock id, with the findings that say why, in the order asked.
    Missing { packages: Scratch<'a, Text<'a>>, findings: Scratch<'a, SourceError<'a>> },
}

impl fmt::Display for UnitGraphTaskError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            UnitGraphTaskError::InvalidLockId { id } => write!(f, "package {} is absent, mismatched or bound twice in the supplied lock", id.0),
            UnitGraphTaskError::SessionClosed => write!(f, "only a unit graph session waiting for sources can be resumed"),
            UnitGraphTaskError::Source(e) => write!(f, "{e}"),
            UnitGraphTaskError::Resolve(e) => write!(f, "{e}"),
            UnitGraphTaskError::Cfg(e) => write!(f, "{e}"),
            UnitGraphTaskError::Passes => write!(f, "the unit graph did not settle in {MOST_PASSES} passes"),
            UnitGraphTaskError::TooManyNotFetched => write!(f, "the count of unfetched packages exceeded u32::MAX"),
            UnitGraphTaskError::Missing { packages, findings } => {
                write!(f, "the unit graph reached {} package(s) whose sources could not be read, so no graph is made (rule 3):", packages.len())?;
                for (i, package) in packages.iter().enumerate() {
                    write!(f, "{} {package}", if i == 0 { "" } else { "," })?;
                }
                for finding in findings.iter() {
                    write!(f, "; {finding}")?;
                }
                Ok(())
            }
        }
    }
}

/// What the task made: the graph's record bytes (blaze-unit-graph's `record` form), and one
/// finding a dependency whose sources could not be read (not fetched, refused, no manifest),
/// in the order asked: a package the graph never reached (a graph that reaches one is
/// [`UnitGraphTaskError::Missing`]); the task maps each finding to a finding record naming it.
pub struct UnitGraphMade<'a> {
    pub record: Scratch<'a, u8>,
    pub findings: Scratch<'a, SourceError<'a>>,
    /// The roots' targets left out by `required-features` (also in the record): the task
    /// says each as a note, never quietly (rule 3).
    pub left_out: Scratch<'a, LeftOut<'a>>,
}

/// As [`UnitGraphMade`], with the encoded graph record allocated in a separate allocator `'r`
/// (e.g. the global heap so it can be handed without copying) while transient findings and
/// left-out entries live in the session's scratch allocator `'a`.
pub struct UnitGraphMadeIn<'a, 'r> {
    pub record: Scratch<'r, u8>,
    pub findings: Scratch<'a, SourceError<'a>>,
    pub left_out: Scratch<'a, LeftOut<'a>>,
}

/// What one entry of the task answered (drive.md). The task holds
/// nothing between entries: each replays the resolution from the roots over the records it was
/// handed, so the reach is fetched level by level (tempo: 9 deep).
pub enum Entry<'a> {
    /// The graph, whole: every package it reached was read from its record.
    Made(UnitGraphMade<'a>),
    /// The `Fetch` subjects (record keys) of the packages this level reached whose records it
    /// was not handed, sorted, each once: the task is entered again once they settle.
    Need(Scratch<'a, ContentId>),
    /// `count` packages it reached had a `Fetch` that failed this command (`Task::failed`).
    /// No record is kept: an incomplete graph must never stand by its key, so the next command
    /// asks again.
    NotFetched { count: u32 },
}

/// As [`Entry`], with [`UnitGraphMadeIn`] holding the encoded record in `'r`.
pub enum SessionEntry<'a, 'r> {
    Made(UnitGraphMadeIn<'a, 'r>),
    Need(Scratch<'a, ContentId>),
    NotFetched { count: u32 },
}

/// The `Fetch` jobs a task was handed that hold no sources, by subject, each sorted.
#[derive(Clone, Copy)]
pub struct Unheld<'s> {
    /// Failed this command, with no record (the network's or the store's fault): no graph.
    pub failed: &'s [ContentId],
    /// Refused for good, a record saying so (a checksum that is not the lock's, an archive
    /// that does not unpack): a graph that reaches it is refused naming it.
    pub refused: &'s [ContentId],
}

/// Stateful multi-wave runner for the `UnitGraph` task.
///
/// Keeps the lock's fetch plan, opened source pack views, laid-out git workspaces, and parsed
/// dependency manifests across `Entry::Need` waves so each crate manifest and git commit
/// workspace is parsed once rather than once per dependency level.
pub struct UnitGraphSession<'l, 'b, 'a> {
    lock: &'l Lock<'a>,
    target: &'l TargetDesc<'a>,
    host: &'l TargetDesc<'a>,
    sources: StoreSources<'l, 'b, 'a, ExternalRecords>,
    res: Resolution<'l, 'a>,
    /// Empty on the first step, then packages requested via `SessionEntry::Need`.
    /// Taking the wave closes the session until a new wave is ready, including on unwind.
    /// Preserving them across cold fetch handoffs lets re-entry load newly fetched packages
    /// without burning an extra resolution pass.
    /// The guard releases IDs in the session allocator even if the caller abandons a wave.
    pending: Option<Scratch<'a, LockId>>,
    findings: Scratch<'a, SourceError<'a>>,
    not_fetched: u32,
    passes: u32,
    alloc: Alloc<'a>,
}

impl<'l, 'b, 'a> UnitGraphSession<'l, 'b, 'a> {
    /// Initializes a discovery session over `lock` and `inputs` once.
    pub fn new(
        inputs: &UnitGraphInputs<'l, 'a>,
        lock: &'l Lock<'a>,
        open: Open<'b>,
        alloc: Alloc<'a>,
    ) -> Result<UnitGraphSession<'l, 'b, 'a>, UnitGraphTaskError<'a>> {
        for &id in inputs.ask.roots.iter() {
            if id.index() >= lock.packages.len() {
                return Err(UnitGraphTaskError::InvalidLockId { id });
            }
        }
        // Resolution replaces an existing answer. A second binding could overwrite a
        // member's facts while retaining its member flag, or bypass a pinned fetch.
        let bindings = inputs.members.iter().chain(inputs.path_packages.iter());
        for (id, package) in bindings.clone() {
            let locked = lock.packages.get(id.index()).ok_or(UnitGraphTaskError::InvalidLockId { id: *id })?;
            if !matches!(locked.source, LockSource::Path) || package.name.as_str() != locked.name.as_str() {
                return Err(UnitGraphTaskError::InvalidLockId { id: *id });
            }
        }
        // The two slices give an exact size hint. Reserve once before copying the IDs.
        let mut ids = Vec::new();
        let copied = with alloc = alloc { ids.try_extend_from_iter(bindings.map(|(id, _)| *id)) };
        if let Err(error) = copied {
            ids.drop_with(alloc);
            return Err(UnitGraphTaskError::Resolve(UnitError::Allocation(error)));
        }
        ids.sort_unstable();
        let duplicate = ids.iter().zip(ids.iter().skip(1)).find_map(|(left, right)| (left == right).then_some(*left));
        ids.drop_with(alloc);
        if let Some(id) = duplicate {
            return Err(UnitGraphTaskError::InvalidLockId { id });
        }
        let sources = StoreSources::new(lock, ExternalRecords, open, alloc).map_err(UnitGraphTaskError::Source)?;
        let mut res = Resolution::new(lock, inputs.target, inputs.host, inputs.ask, inputs.resolver, alloc);
        for (is_member, (id, package)) in inputs
            .members
            .iter()
            .map(|entry| (true, entry))
            .chain(inputs.path_packages.iter().map(|entry| (false, entry)))
        {
            let package = package.clone();
            match is_member {
                true => res.member(*id, package),
                false => res.package(*id, Some(package)),
            }
            .map_err(UnitGraphTaskError::Resolve)?;
        }
        for patch in inputs.outside_patches.iter() {
            res.outside_patch(patch.clone());
        }
        Ok(UnitGraphSession {
            lock,
            target: inputs.target,
            host: inputs.host,
            sources,
            res,
            pending: Some(with alloc = alloc { Scratch::from_iter([]) }),
            findings: with alloc = alloc { Scratch::from_iter([]) },
            not_fetched: 0,
            passes: 0,
            alloc,
        })
    }

    /// Advances the session with the records available so far (including any newly fetched in the
    /// last wave) and `unheld`. Returns [`Entry::Need`] when another wave of fetches is required,
    /// [`Entry::Made`] once the graph is complete, or [`Entry::NotFetched`] if a reachable fetch
    /// failed this command.
    pub fn step<R: Records<'b>>(
        &mut self,
        records: &mut R,
        unheld: Unheld<'_>,
    ) -> Result<Entry<'a>, UnitGraphTaskError<'a>> {
        match self.step_encoded(records, unheld, self.alloc)? {
            SessionEntry::Made(made) => Ok(Entry::Made(UnitGraphMade { record: made.record, findings: made.findings, left_out: made.left_out })),
            SessionEntry::Need(needs) => Ok(Entry::Need(needs)),
            SessionEntry::NotFetched { count } => Ok(Entry::NotFetched { count }),
        }
    }

    fn finish_missing(&mut self, missing: &[LockId]) -> UnitGraphTaskError<'a> {
        let alloc = self.alloc;
        let mut packages = with alloc = alloc { Scratch::from_iter([]) };
        for &id in missing {
            let Some(locked) = self.lock.packages.get(id.index()) else {
                return UnitGraphTaskError::InvalidLockId { id };
            };
            packages.push(blaze_own::text::format(alloc, format_args!("{} {}", locked.name, locked.version)));
        }
        let findings = core::mem::replace(&mut self.findings, with alloc = alloc { Scratch::from_iter([]) });
        UnitGraphTaskError::Missing { packages, findings }
    }

    /// Loads `needs` from `records` into the resolution.
    /// Packages still unheld are retained in `self.pending` and their fetch keys returned in `asks`
    /// so cold fetch handoffs do not consume an extra resolution pass on re-entry.
    fn feed_needs<R: Records<'b>>(
        &mut self,
        needs: &[LockId],
        records: &mut R,
        unheld: Unheld<'_>,
    ) -> Result<Scratch<'a, ContentId>, UnitGraphTaskError<'a>> {
        let alloc = self.alloc;
        let mut asks = with alloc = alloc { Scratch::from_iter([]) };
        let mut still_pending = with alloc = alloc { Scratch::from_iter([]) };
        for &id in needs {
            if id.index() >= self.lock.packages.len() {
                return Err(UnitGraphTaskError::InvalidLockId { id });
            }
            let package = match self.sources.package_with(id, records) {
                Ok(package) => Some(package),
                Err(SourceError::NotFetched { key, .. }) if unheld.failed.binary_search(&ContentId(key)).is_ok() => {
                    self.not_fetched = self.not_fetched.checked_add(1).ok_or(UnitGraphTaskError::TooManyNotFetched)?;
                    None
                }
                Err(SourceError::NotFetched { key, .. }) if unheld.refused.binary_search(&ContentId(key)).is_err() => {
                    asks.push(ContentId(key));
                    still_pending.push(id);
                    continue;
                }
                Err(finding) => {
                    self.findings.push(finding);
                    None
                }
            };
            self.res.package(id, package).map_err(UnitGraphTaskError::Resolve)?;
        }
        asks.as_mut_slice().sort_unstable();
        asks.dedup();
        if !still_pending.is_empty() {
            // step_encoded takes the previous wave before feeding any needs.
            self.pending = Some(still_pending);
        }
        Ok(asks)
    }

    /// As [`Self::step`], encoding the finished graph record directly into `record_alloc` (e.g.
    /// the global heap so it can be handed without copying) while all transient resolution and
    /// manifest-layout state stays in the session's scratch allocator.
    pub fn step_encoded<'r, R: Records<'b>>(
        &mut self,
        records: &mut R,
        unheld: Unheld<'_>,
        record_alloc: Alloc<'r>,
    ) -> Result<SessionEntry<'a, 'r>, UnitGraphTaskError<'a>> {
        let alloc = self.alloc;
        let pending = self.pending.take().ok_or(UnitGraphTaskError::SessionClosed)?;
        if !pending.is_empty() {
            let asks = self.feed_needs(pending.as_slice(), records, unheld)?;
            if !asks.is_empty() {
                return Ok(SessionEntry::Need(asks));
            }
        }
        loop {
            if self.passes >= MOST_PASSES {
                return Err(UnitGraphTaskError::Passes);
            }
            self.passes = self.passes.checked_add(1).ok_or(UnitGraphTaskError::Passes)?;
            match self.res.pass().map_err(UnitGraphTaskError::Resolve)? {
                Pass::Done(graph) => {
                    if self.not_fetched > 0 {
                        return Ok(SessionEntry::NotFetched { count: self.not_fetched });
                    }
                    let record = record::encode(&graph, self.target, self.host, record_alloc).map_err(UnitGraphTaskError::Cfg)?;
                    let findings = core::mem::replace(&mut self.findings, with alloc = alloc { Scratch::from_iter([]) });
                    return Ok(SessionEntry::Made(UnitGraphMadeIn { record, findings, left_out: graph.left_out }));
                }
                Pass::Partial(partial) => {
                    // A package not fetched this command is asked again by the next one.
                    if self.not_fetched > 0 {
                        return Ok(SessionEntry::NotFetched { count: self.not_fetched });
                    }
                    // Refused for good: no graph is made without them (states.md 35), each named.
                    return Err(self.finish_missing(partial.missing()));
                }
                Pass::Need(needs) => {
                    let asks = self.feed_needs(needs.as_slice(), records, unheld)?;
                    if !asks.is_empty() {
                        return Ok(SessionEntry::Need(asks));
                    }
                }
            }
        }
    }

    /// Non-empty package subdirectories discovered inside git commit packs during this session,
    /// so downstream world construction can skip re-running git workspace layout.
    pub fn located_git_dirs(&self) -> impl Iterator<Item = (LockId, &str)> {
        self.sources.located_git_dirs()
    }
}

/// Runs one entry of the task over `lock` (the lock `inputs.lock` is the text of). `records`
/// holds the records of the `Fetch` jobs the task was handed; a package whose record it lacks
/// is asked for unless its subject is in `unheld`.
pub fn run<'b, 'a, R: Records<'b>>(
    inputs: &UnitGraphInputs<'_, 'a>,
    lock: &Lock<'a>,
    mut records: R,
    open: Open<'b>,
    unheld: Unheld<'_>,
    alloc: Alloc<'a>,
) -> Result<Entry<'a>, UnitGraphTaskError<'a>> {
    let mut session = UnitGraphSession::new(inputs, lock, open, alloc)?;
    session.step(&mut records, unheld)
}

#[cfg(test)]
mod session_tests {
    use super::{
        Alloc, ContentId, Entry, ExternalRecords, LockId, OutsidePatch,
        Records, Scratch, Text, Unheld, UnitGraphInputs, UnitGraphSession, UnitGraphTaskError,
        run, source,
    };
    use blaze_fetch::SourceId;
    use blaze_fetch::pack::{Builder, FOOTER, Fixed, HEADER, Kind as PackKind, Limits, Mode, PackView, ROW};
    use blaze_manifest::layout::{Entry as LayoutEntry, Layout, Need as LayoutNeed, Pass as LayoutPass};
    use blaze_manifest::lock::Lock;
    use blaze_own::FixedVec;
    use blaze_unit_graph::{Ask, CfgAtom, Package, Resolver, TargetDesc};

    fn make_pack<'a>(bytes: &'a mut [u8], sha256: [u8; 32], files: &[(&str, &[u8])]) -> &'a [u8] using alloc: Alloc<'_> {
        let total: usize = files.iter().map(|(_, b)| b.len()).sum();
        let limits = Limits { most_files: 64, most_bytes: 1 << 20, most_path: 256 };
        let sink = Fixed::new(bytes);
        let total = crate::ok(u64::try_from(total));
        let mut b = crate::ok(Builder::with_sink(PackKind::Crate, sha256, limits, total, sink, alloc));
        for &(path, bytes) in files {
            crate::ok(b.file(path, Mode::File, bytes));
        }
        let written = crate::ok(b.finish()).written();
        bytes.split_at(crate::ok(usize::try_from(written))).0
    }

    fn member_from_toml<'a>(toml_text: &str, alloc: Alloc<'a>) -> Package<'a> {
        let mut layout = crate::ok(Layout::new("", alloc));
        loop {
            match crate::ok(layout.pass()) {
                LayoutPass::Done(units) => return Package::from_member(&units.members[0], alloc),
                LayoutPass::Need(needs) => {
                    for need in needs.iter() {
                        match need {
                            LayoutNeed::Manifest(path) if path == "Cargo.toml" => crate::ok(layout.manifest(path, Some(toml_text))),
                            LayoutNeed::Manifest(path) => crate::ok(layout.manifest(path, None)),
                            LayoutNeed::Listing(dir) if dir == "src" => {
                                let entries = [LayoutEntry { name: "lib.rs", is_dir: false }];
                                layout.listing(dir, Some(&entries));
                            }
                            LayoutNeed::Listing(dir) if dir.is_empty() => {
                                let entries = [
                                    LayoutEntry { name: "Cargo.toml", is_dir: false },
                                    LayoutEntry { name: "src", is_dir: true },
                                ];
                                layout.listing(dir, Some(&entries));
                            }
                            LayoutNeed::Listing(dir) => layout.listing(dir, None),
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn rule_21_keys_the_facts_handed_to_resolution() {
        let alloc = blaze_own::testing::heap().alloc();
        let text = |s: &str| Text::from_str_in(s, alloc);
        let lock_bytes = b"version = 4\n[[package]]\nname = \"app\"\nversion = \"1.0.0\"\n";
        let lock = crate::ok(Lock::read(lock_bytes, alloc));
        let Some(id) = lock.named("app").next() else { panic!("missing app in fixture lock") };
        let app = member_from_toml("[package]\nname = \"app\"\nversion = \"1.0.0\"\n[features]\nfast = []\n", alloc);
        let members = [(id, app)];
        let atom = CfgAtom::pair("target_os", "macos", alloc);
        let target = TargetDesc::new("aarch64-apple-darwin", [atom.clone()], alloc);
        let ask = Ask {
            roots: with alloc = alloc { Scratch::from_iter([id]) },
            features: with alloc = alloc { Scratch::from_iter([]) },
            all_features: false,
            no_default_features: false,
            tests: false,
        };
        let inputs = UnitGraphInputs {
            lock: lock_bytes,
            workspace_read: ContentId([1; 32]),
            members: &members,
            path_packages: &[],
            outside_patches: &[],
            resolver: Resolver::V2,
            target: &target,
            host: &target,
            ask: &ask,
        };
        let encode = |i: &UnitGraphInputs<'_, 'static>| {
            match crate::ok(run(i, &lock, ExternalRecords, PackView::open_source_put, Unheld { failed: &[], refused: &[] }, alloc)) {
                Entry::Made(made) => made.record,
                Entry::Need(_) | Entry::NotFetched { .. } => panic!("checkout-only fixture must settle"),
            }
        };
        let first = encode(&inputs);
        let [(_, mut wrong)] = members.clone();
        wrong.name = text("wrong");
        let mismatched = [(id, wrong)];
        for bad in [
            UnitGraphInputs { path_packages: &members, ..inputs },
            UnitGraphInputs { members: &mismatched, ..inputs },
        ] {
            assert!(matches!(
                UnitGraphSession::new(&bad, &lock, PackView::open_source_put, alloc),
                Err(UnitGraphTaskError::InvalidLockId { id: rejected }) if rejected == id
            ));
        }
        let invalid = [(LockId(1), members[0].1.clone())];
        assert!(matches!(
            UnitGraphSession::new(&UnitGraphInputs { members: &invalid, ..inputs }, &lock, PackView::open_source_put, alloc),
            Err(UnitGraphTaskError::InvalidLockId { id: LockId(1) })
        ));
        let mut expanded = members.clone();
        for name in ["one", "two", "three", "four", "five"] {
            expanded[0].1.bins.push(blaze_unit_graph::Bin { name: text(name), root: text("src/main.rs"), required_features: with alloc = alloc { Scratch::from_iter([]) } });
        }
        let larger = UnitGraphInputs { members: &expanded, ..inputs };
        assert!(encode(&larger).len() > first.len());
        assert_ne!(first.as_slice(), encode(&UnitGraphInputs { resolver: Resolver::V3, ..inputs }).as_slice());
        let duplicate_cfg = TargetDesc::new(&target.triple, [atom.clone(), atom], alloc);
        let replay = UnitGraphInputs { target: &duplicate_cfg, host: &duplicate_cfg, ..inputs };
        assert_eq!(source(&inputs), source(&replay));
        assert_eq!(first.as_slice(), encode(&replay).as_slice());

        // Baseline and variants, four patches, five platforms in both roles, six requests.
        let mut seen = FixedVec::<ContentId, { 11 + 4 + 5 * 2 + 6 }>::new();
        let mut distinct = |i: &UnitGraphInputs<'_, '_>, field: &'static str| {
            let key = source(i);
            assert!(!seen.as_slice().contains(&key), "source collision changing {field}");
            assert!(seen.try_push(key).is_ok(), "missing fixture capacity for {field}");
        };
        distinct(&inputs, "baseline");
        distinct(&larger, "member targets");
        distinct(&UnitGraphInputs { lock: b"other lock", ..inputs }, "lock");
        distinct(&UnitGraphInputs { workspace_read: ContentId([2; 32]), ..inputs }, "layout");
        distinct(&UnitGraphInputs { resolver: Resolver::V1, ..inputs }, "resolver 1");
        distinct(&UnitGraphInputs { resolver: Resolver::V3, ..inputs }, "resolver 3");
        distinct(&UnitGraphInputs { members: &[], ..inputs }, "members");
        distinct(&UnitGraphInputs { members: &[(LockId(1), members[0].1.clone())], ..inputs }, "member id");
        distinct(&UnitGraphInputs { members: &[], path_packages: &members, ..inputs }, "path binding");
        distinct(&UnitGraphInputs { members: &[], path_packages: &expanded, ..inputs }, "path targets");
        distinct(&UnitGraphInputs { members: &[], path_packages: &[(LockId(1), members[0].1.clone())], ..inputs }, "path id");
        for (src, package, path) in [("s", "a", "p"), ("t", "a", "p"), ("s", "b", "p"), ("s", "a", "q")] {
            let patch = OutsidePatch { source: text(src), package: text(package), path: text(path) };
            distinct(&UnitGraphInputs { outside_patches: &[patch], ..inputs }, "outside patch");
        }
        for platform in [
            TargetDesc { triple: text("other"), ..target.clone() },
            TargetDesc::new(&target.triple, [], alloc),
            TargetDesc::new(&target.triple, [CfgAtom::flag("target_os", alloc)], alloc),
            TargetDesc::new(&target.triple, [CfgAtom::pair("target_os", "linux", alloc)], alloc),
            TargetDesc::new(&target.triple, [CfgAtom::pair("other", "macos", alloc)], alloc),
        ] {
            distinct(&UnitGraphInputs { target: &platform, ..inputs }, "target");
            distinct(&UnitGraphInputs { host: &platform, ..inputs }, "host");
        }
        for request in [
            Ask { roots: with alloc = alloc { Scratch::from_iter([LockId(1)]) }, ..ask.clone() },
            Ask { features: with alloc = alloc { Scratch::from_iter([text("fast")]) }, ..ask.clone() },
            Ask { features: with alloc = alloc { Scratch::from_iter([text("slow")]) }, ..ask.clone() },
            Ask { all_features: true, ..ask.clone() },
            Ask { no_default_features: true, ..ask.clone() },
            Ask { tests: true, ..ask.clone() },
        ] {
            distinct(&UnitGraphInputs { ask: &request, ..inputs }, "ask");
        }
    }

    /// A 3-level chain (`app -> mid -> leaf`) where `UnitGraphSession` fetches one wave at a
    /// time, verifies each pack record is requested from `Records` at most once across waves,
    /// and produces byte-identical graph bytes to stateless `run`.
    #[test]
    fn stateful_session_parses_each_level_once_and_matches_stateless_run() {
        let alloc = blaze_own::testing::heap().alloc();
        const LOCK_TEXT: &str = "version = 4\n\n\
             [[package]]\nname = \"app\"\nversion = \"0.1.0\"\ndependencies = [\"mid\"]\n\n\
             [[package]]\nname = \"mid\"\nversion = \"1.0.0\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\nchecksum = \"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\"\ndependencies = [\"leaf\"]\n\n\
             [[package]]\nname = \"leaf\"\nversion = \"1.0.0\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\nchecksum = \"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\"\n";
        let lock = crate::ok(Lock::read(LOCK_TEXT.as_bytes(), alloc));
        let Some(app_id) = lock.named("app").next() else { panic!("missing app in fixture lock") };
        let app_pkg = member_from_toml("[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n[dependencies]\nmid = \"1\"\n", alloc);

        let mid_toml = "[package]\nname = \"mid\"\nversion = \"1.0.0\"\nedition = \"2021\"\n[dependencies]\nleaf = \"1\"\n";
        let leaf_toml = b"[package]\nname = \"leaf\"\nversion = \"1.0.0\"\nedition = \"2021\"\n";
        let mid_sha = [0xAA; 32];
        let leaf_sha = [0xBB; 32];
        let mid_src = SourceId::Crate { name: "mid", version: "1.0.0", sha256: mid_sha };
        let leaf_src = SourceId::Crate { name: "leaf", version: "1.0.0", sha256: leaf_sha };
        // Each fixture contains two files with fewer than 256 bytes of paths and contents.
        const PACK_BYTES: usize = HEADER + 2 * ROW + 256 + FOOTER;
        let mut mid_bytes = [0; PACK_BYTES];
        let mut leaf_bytes = [0; PACK_BYTES];
        let mid_pack = with alloc = alloc {
            make_pack(&mut mid_bytes, mid_sha, &[("Cargo.toml", mid_toml.as_bytes()), ("src/lib.rs", b"pub fn m() {}\n")])
        };
        let leaf_pack = with alloc = alloc {
            make_pack(&mut leaf_bytes, leaf_sha, &[("Cargo.toml", leaf_toml), ("src/lib.rs", b"pub fn l() {}\n")])
        };

        let target = TargetDesc::new("aarch64-apple-darwin", [CfgAtom::flag("unix", alloc)], alloc);
        let roots = with alloc = alloc { Scratch::from_iter([app_id]) };
        let ask = Ask { roots, features: with alloc = alloc { Scratch::from_iter([]) }, all_features: false, no_default_features: false, tests: false };
        let members = [(app_id, app_pkg)];
        let inputs = UnitGraphInputs {
            lock: LOCK_TEXT.as_bytes(),
            workspace_read: ContentId([1; 32]),
            members: &members,
            path_packages: &[],
            outside_patches: &[],
            resolver: Resolver::V2,
            target: &target,
            host: &target,
            ask: &ask,
        };

        let Some(mid_id) = lock.named("mid").next() else { panic!("missing mid in fixture lock") };
        let injected = [(mid_id, member_from_toml(mid_toml, alloc))];
        assert!(matches!(
            UnitGraphSession::new(&UnitGraphInputs { path_packages: &injected, ..inputs }, &lock, PackView::open_source_put, alloc),
            Err(UnitGraphTaskError::InvalidLockId { id }) if id == mid_id
        ));

        struct Counting<'p> {
            handed: [Option<(ContentId, &'p [u8])>; 2],
            reads: [usize; 2],
        }
        impl<'p> Records<'p> for Counting<'p> {
            fn record(&mut self, source: &SourceId<'_>) -> Option<&'p [u8]> {
                let key = source.key();
                for (slot, reads) in self.handed.iter().zip(self.reads.iter_mut()) {
                    if let Some((id, bytes)) = slot {
                        if *id == key {
                            *reads += 1;
                            return Some(*bytes);
                        }
                    }
                }
                None
            }
        }

        let unheld = Unheld { failed: &[], refused: &[] };
        let mut session = crate::ok(UnitGraphSession::new(&inputs, &lock, PackView::open_source_put, alloc));
        let mut recs = Counting { handed: [None; 2], reads: [0; 2] };
        // Wave 1: needs `mid`.
        match crate::ok(session.step(&mut recs, unheld)) {
            Entry::Need(needs) => assert_eq!(needs.as_slice(), &[mid_src.key()]),
            Entry::Made(_) | Entry::NotFetched { .. } => panic!("expected wave 1 Need(mid)"),
        }
        // Wave 2: hand `mid`, needs `leaf`.
        recs.handed[0] = Some((mid_src.key(), mid_pack));
        match crate::ok(session.step(&mut recs, unheld)) {
            Entry::Need(needs) => assert_eq!(needs.as_slice(), &[leaf_src.key()]),
            Entry::Made(_) | Entry::NotFetched { .. } => panic!("expected wave 2 Need(leaf)"),
        }
        // Wave 3: hand `leaf`, finishes.
        recs.handed[1] = Some((leaf_src.key(), leaf_pack));
        let session_bytes = match crate::ok(session.step(&mut recs, unheld)) {
            Entry::Made(made) => made.record,
            Entry::Need(_) | Entry::NotFetched { .. } => panic!("expected wave 3 Made"),
        };
        assert!(matches!(session.step(&mut recs, unheld), Err(UnitGraphTaskError::SessionClosed)));
        // Each record was opened/parsed exactly once across all 3 waves.
        assert_eq!(recs.reads, [1, 1], "each pack read once across 3 waves");

        // Byte-identical to stateless `run` handed all records up front.
        recs.reads = [0; 2];
        let stateless_bytes = match crate::ok(run(&inputs, &lock, recs, PackView::open_source_put, unheld, alloc)) {
            Entry::Made(made) => made.record,
            Entry::Need(_) | Entry::NotFetched { .. } => panic!("expected stateless Made"),
        };
        assert_eq!(session_bytes.as_slice(), stateless_bytes.as_slice());
    }
}
