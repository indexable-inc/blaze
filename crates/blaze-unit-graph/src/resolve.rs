//! The machine: the feature fixpoint over (package, side) nodes, then the units walked from the
//! roots. Both are explicit worklists (no recursion); every set grows only, so the fixpoint is
//! reached whatever order the work is taken in (the property tests take it in drawn orders).

use blaze_manifest::layout::{DepKind, ExtraKind};
use blaze_manifest::lock::{GitReference, Lock, LockId, LockSource, git_url, normalize_git_rev};
use blaze_own::cap::{BTreeMap, CompactVec, Vec as CapVec};
use blaze_own::{Alloc, BTreeSet, String, replace_linear, swap_linear};

use crate::input::{Ask, Bin, CfgAtom, DepSource, FeatureValue, HostFeatureSide, HostUnitAsk, HostUnitKind, Lib, OutsidePatch, Package, Resolver, TargetDesc};
use crate::extra::{Extra, has_test_cfg};
use crate::{LeftOut, LeftOutKind, Pass, PartialGraph, Plant, Scoped, Scratch, Text, Unit, UnitDep, UnitError, UnitGraph, UnitId, UnitKind, scratch, scratch_capacity};

/// An answer to a [`Pass::Need`].
pub(crate) enum Answer<'a> {
    Pending,
    /// No manifest on disk for it: never guessed; a walk that reaches it ends
    /// [`Pass::Partial`], naming it.
    Unavailable,
    Read(Package<'a>),
}

/// Which feature namespace (and platform) a node is: `Target`, or `Host` (build scripts,
/// proc macros and everything they depend on, under resolver 2 and 3).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
#[repr(u8)]
pub(crate) enum Side {
    Target = 0,
    Host = 1,
}

impl Side {
    const fn discriminant(self) -> usize {
        match self {
            Self::Target => 0,
            Self::Host => 1,
        }
    }
}

/// A feature value, borrowed from the facts.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum V<'s> {
    Feature(&'s str),
    Dep(&'s str),
    DepFeature(&'s str, &'s str, bool),
}

impl<'s> V<'s> {
    fn of(value: &'s FeatureValue<'_>) -> V<'s> {
        match value {
            FeatureValue::Feature(f) => V::Feature(f),
            FeatureValue::Dep(d) => V::Dep(d),
            FeatureValue::DepFeature { dep, feature, weak } => V::DepFeature(dep, feature, *weak),
        }
    }
}

#[derive(Clone, Copy)]
enum Work<'s> {
    /// Walk the node's always-on dependencies.
    Visit(Node),
    /// Apply a value on the node; `by` is the package that asked (for errors).
    Value(Node, V<'s>, &'s str),
    /// Turn on the dependency entry `dep` of the node: its default and listed features, and
    /// walk it.
    Edge(Node, usize),
    /// Feature `feature` of the package the node's entry `dep` names.
    DepFeat(Node, usize, &'s str),
}

// One cleanup grant for the entire column. Each package/node keeps just a compact row.
struct Rows<'a, T>(CapVec<CompactVec<T>>, Alloc<'a>);

impl<T> Drop for Rows<'_, T> {
    fn drop(&mut self) {
        replace_linear(&mut self.0, CapVec::new()).drop_with_alloc_elems(self.1);
    }
}

fn rows<'a, T>(len: usize) -> Rows<'a, T> using alloc: Alloc<'a> {
    let mut rows = Rows(CapVec::with_capacity(len.min(crate::MAX_INITIAL_CAPACITY)), alloc);
    for _ in 0..len {
        rows.0.push(CompactVec::new());
    }
    rows
}

impl<'a, T> Scratch<'a, T> {
    // Resolver columns contain ordinary Drop values. On refusal the error owns
    // the uninserted value until its allocation cause is extracted.
    fn try_push(&mut self, value: T) -> Result<(), UnitError<'a>> {
        with alloc = self.alloc() {
            self.values_mut().try_push(value).map_err(|refused| UnitError::Allocation(refused.why))
        }
    }
}

/// The fixpoint's state.
struct State<'s, 'a> {
    /// Per node (`id * 2 + side`): its features, a bit per index into its package's features.
    feats: Rows<'a, u64>,
    visited: Scratch<'a, bool>,
    /// Per node: its optional dependency entries turned on, a bit per entry.
    active: Rows<'a, u64>,
    /// Expand each alias request once per node, even when many features share it.
    /// Weak and strong requests must remain distinct regardless of arrival order.
    expanded: BTreeSet<(usize, V<'s>), Alloc<'a>>,
    /// One-based list head per (node, dependency entry), zero for no waiting weak features.
    waiting: Rows<'a, usize>,
    deferred: Scratch<'a, (&'s str, usize)>,
    needs: Scratch<'a, LockId>,
    patches: Scratch<'a, (LockId, &'s str, &'s str, LockId)>,
    work: Scratch<'a, Work<'s>>,
}

fn set<'a>(bits: &mut CompactVec<u64>, at: usize, root: LockId) -> Result<bool, UnitError<'a>> using alloc: Alloc<'_> {
    let (word, bit) = (at / 64, 1u64 << (at % 64));
    if bits.len() <= word {
        bits.try_resize(word + 1, 0).map_err(UnitError::Allocation)?;
    }
    let slot = bits.get_mut_at(word).ok_or(UnitError::RootUnanswered { root })?;
    let new = *slot & bit == 0;
    *slot |= bit;
    Ok(new)
}

fn get(bits: &[u64], at: usize) -> bool {
    bits.get(at / 64).is_some_and(|w| w & (1u64 << (at % 64)) != 0)
}

#[derive(Clone, Copy)]
struct Node {
    id: LockId,
    side: Side,
}

impl Node {
    // Seeds and lock edges have been bounds checked, and fixpoint checks twice the lock length.
    fn index(self) -> usize {
        self.id.index() * 2 + self.side.discriminant()
    }
}

fn node(id: LockId, side: Side) -> Node {
    Node { id, side }
}

fn own<'a>(s: &str, alloc: Alloc<'a>) -> Text<'a> {
    String::from_str_in(s, alloc)
}

enum Mode<'l, 'a> {
    Workspace(&'l Ask<'a>),
    HostUnits(Scratch<'a, HostUnitAsk<'a>>),
}

#[derive(Clone, Copy)]
enum CachedLock {
    Found(LockId),
    Missing,
    InvalidRequirement,
    Ambiguous,
    /// Several path replacements. The manifests answering them can change between passes.
    PatchedGit,
}

// Stage all four replacement rows together. After the swaps this owns the
// previous answer's rows instead, including when a package is answered twice.
struct PackageRows<'a> {
    alloc: Alloc<'a>,
    holds: CompactVec<(bool, bool)>,
    cached: CompactVec<CachedLock>,
    sorted: CapVec<LockId>,
    paths: CompactVec<LockId>,
    aliases: CompactVec<usize>,
}

impl Drop for PackageRows<'_> {
    fn drop(&mut self) {
        let _holds = Scoped::new(replace_linear(&mut self.holds, CompactVec::new()), self.alloc);
        let _cached = Scoped::new(replace_linear(&mut self.cached, CompactVec::new()), self.alloc);
        let _sorted = Scoped::new(replace_linear(&mut self.sorted, CapVec::new()), self.alloc);
        let _paths = Scoped::new(replace_linear(&mut self.paths, CompactVec::new()), self.alloc);
        let _aliases = Scoped::new(replace_linear(&mut self.aliases, CompactVec::new()), self.alloc);
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum SourceKind {
    Path,
    Registry,
    Git,
}

fn repository(url: &str) -> &str {
    let base = url.trim_end_matches('/');
    base.strip_suffix(".git").unwrap_or(base)
}

// Callers can supply package facts directly without going through the manifest
// reader. Reject malformed repositories before singleton or patch selection, and
// canonicalize local `file:` spellings and full rev OIDs. The selector value
// here is already decoded.
fn prepare_git<'a>(url: &mut Text<'a>, alloc: Alloc<'a>) -> Result<bool, blaze_own::AllocFailure> {
    let Some((base, query)) = url.as_str().split_once('?') else {
        let Some(canonical) = git_url(url.as_str(), alloc) else { return Ok(false) };
        *url = canonical;
        return Ok(true);
    };
    let Some((kind, value)) = query.split_once('=') else { return Ok(false) };
    if !matches!(kind, "branch" | "tag" | "rev") || value.is_empty() || value.contains(char::is_control) {
        return Ok(false);
    }
    let Some(canonical_base) = git_url(base, alloc) else { return Ok(false) };
    let fold_oid = kind == "rev" && is_git_oid(value);
    if canonical_base.as_str() == base {
        if fold_oid {
            let Some(start) = url.len().checked_sub(value.len()) else { return Ok(false) };
            let Some(oid) = url.as_mut_str().get_mut(start..) else { return Ok(false) };
            oid.make_ascii_lowercase();
        }
        return Ok(true);
    }
    let Some(len) = canonical_base.len().checked_add(1).and_then(|n| n.checked_add(query.len())) else { return Ok(false) };
    let mut rebuilt = String::try_with_capacity_in(len.min(crate::MAX_INITIAL_CAPACITY), alloc)?;
    rebuilt.try_push_str(canonical_base.as_str())?;
    rebuilt.try_push('?')?;
    rebuilt.try_push_str(query)?;
    if fold_oid {
        let Some(start) = rebuilt.len().checked_sub(value.len()) else { return Ok(false) };
        let Some(oid) = rebuilt.as_mut_str().get_mut(start..) else { return Ok(false) };
        oid.make_ascii_lowercase();
    }
    *url = rebuilt;
    Ok(true)
}

fn git_key(url: &str) -> (SourceKind, &str, &str, &str) {
    let (base, query) = url.split_once('?').unwrap_or((url, ""));
    let (kind, value) = query.split_once('=').unwrap_or(("", ""));
    (SourceKind::Git, repository(base), kind, value)
}

fn source_key<'s>(source: &'s LockSource<'_>) -> (SourceKind, &'s str, &'s str, &'s str) {
    match source {
        LockSource::Path => (SourceKind::Path, "", "", ""),
        LockSource::Registry { .. } => (SourceKind::Registry, "", "", ""),
        LockSource::Git { url, reference, .. } => {
            let (kind, value) = match reference {
                GitReference::DefaultBranch => ("", ""),
                GitReference::Branch(s) => ("branch", s.as_str()),
                GitReference::Tag(s) => ("tag", s.as_str()),
                GitReference::Rev(s) => ("rev", s.as_str()),
            };
            (SourceKind::Git, repository(url), kind, value)
        }
    }
}

// A path inside a Git checkout belongs to that exact tree, even if another
// dependency uses the same branch of the same repository at another commit.
fn checkout<'s>(source: &'s LockSource<'_>) -> &'s str {
    match source {
        LockSource::Git { commit, .. } => commit.as_str(),
        LockSource::Registry { .. } | LockSource::Path => "",
    }
}

/// Equal prefix of a sorted index. Neither boundary walks a run of duplicate keys.
fn matching<T>(row: &[T], compare: impl Fn(&T) -> core::cmp::Ordering) -> Option<&[T]> {
    let tail = row.get(row.partition_point(|item| compare(item).is_lt())..)?;
    tail.get(..tail.partition_point(|item| compare(item).is_eq()))
}

fn unique(ids: &[LockId]) -> CachedLock {
    match ids {
        [] => CachedLock::Missing,
        [id] => CachedLock::Found(*id),
        [_, _, ..] => CachedLock::Ambiguous,
    }
}

/// In release order, and separately within one prerelease core, each comparator
/// accepts an interval. Seek past all lower bounds, then check at most two hits
/// with the semver library (including upper bounds and build metadata rules).
fn required<'a>(lock: &Lock<'a>, ids: &[LockId], req: &blaze_semver::VersionReq<Alloc<'a>>) -> CachedLock {
    use blaze_semver::Op;

    let version = |id: &LockId| &lock.package(*id).version;
    let core = |id: &LockId| {
        let v = version(id);
        (v.major, v.minor, v.patch)
    };
    let interval = |row: &[LockId]| {
        let start = row.partition_point(|id| {
            let v = version(id);
            req.comparators.iter().any(|c| match c.op {
                Op::Less | Op::LessEq => false,
                Op::Greater | Op::GreaterEq => !c.matches_ignoring_pre_rule(v),
                Op::Exact | Op::Wildcard | Op::Tilde | Op::Caret => {
                    let bound = (c.major, c.minor.unwrap_or(0), c.patch.unwrap_or(0));
                    core(id) < bound || (core(id) == bound && c.patch.is_some() && v.pre < c.pre)
                }
            })
        });
        let mut hits = row.iter().skip(start).copied().take_while(|id| req.matches(version(id)));
        (hits.next(), hits.next())
    };
    let split = ids.partition_point(|id| version(id).pre.is_empty());
    let (Some(releases), Some(prereleases)) = (ids.get(..split), ids.get(split..)) else { return CachedLock::Missing };
    let (mut found, second) = interval(releases);
    if second.is_some() {
        return CachedLock::Ambiguous;
    }
    // Only a comparator naming a prerelease can admit that numeric core.
    for c in req.comparators.iter() {
        if !c.pre.is_empty() {
            let (Some(minor), Some(patch)) = (c.minor, c.patch) else { return CachedLock::InvalidRequirement };
            let bound = (c.major, minor, patch);
            let Some(group) = matching(prereleases, |id| core(id).cmp(&bound)) else { return CachedLock::Missing };
            let (first, second) = interval(group);
            if let Some(id) = first {
                // Several comparators can admit the same prerelease core.
                if second.is_some() || found.is_some_and(|other| other != id) {
                    return CachedLock::Ambiguous;
                }
                found = Some(id);
            }
        }
    }
    found.map_or(CachedLock::Missing, CachedLock::Found)
}

fn select_child<'a>(lock: &Lock<'a>, parent: LockId, ids: &[LockId], source: &DepSource<'a>, alloc: Alloc<'a>) -> CachedLock {
    if ids.is_empty() {
        return CachedLock::Missing;
    }
    let req = match source {
        DepSource::Registry { req: Some(text) } => match blaze_semver::VersionReq::parse_in(text, blaze_semver::Limits::CARGO, alloc) {
            Ok(req) => Some(req),
            Err(_) => return CachedLock::InvalidRequirement,
        },
        DepSource::Registry { req: None } => Some(blaze_semver::VersionReq::star_in(alloc)),
        DepSource::Git { .. } | DepSource::Path | DepSource::OutsideAnchor { .. } => None,
    };
    let key = |id: &LockId| source_key(&lock.package(*id).source);
    let tree = |id: &LockId| (key(id), checkout(&lock.package(*id).source));
    if matches!(source, DepSource::Path | DepSource::OutsideAnchor { .. }) && key(&parent).0 == SourceKind::Git {
        let wanted = tree(&parent);
        return matching(ids, |id| tree(id).cmp(&wanted)).map_or(CachedLock::Missing, unique);
    }
    // A singleton can be a replacement from another source. On the same repository
    // the lock still has to identify the requested reference.
    if let [child] = ids {
        if let DepSource::Git { url } = source {
            let locked = source_key(&lock.package(*child).source);
            let wanted = git_key(url);
            if locked.0 == SourceKind::Git && locked.1 == wanted.1 && locked != wanted {
                return CachedLock::Missing;
            }
        }
        return match req {
            Some(req) if !req.matches(&lock.package(*child).version) => CachedLock::Missing,
            Some(_) | None => CachedLock::Found(*child),
        };
    }
    let choose = |row: &[LockId]| match &req {
        Some(req) => required(lock, row, req),
        None => unique(row),
    };
    let kind = |want| matching(ids, |id| key(id).0.cmp(&want));
    let direct = match source {
        DepSource::Path | DepSource::OutsideAnchor { .. } => {
            let parent_key = key(&parent);
            return matching(ids, |id| key(id).cmp(&parent_key)).map_or(CachedLock::Missing, unique);
        }
        DepSource::Registry { .. } => {
            let Some(registry) = kind(SourceKind::Registry) else { return CachedLock::Missing };
            choose(registry)
        }
        DepSource::Git { url } => {
            let wanted = git_key(url);
            let Some(git) = matching(ids, |id| key(id).cmp(&wanted)) else { return CachedLock::Missing };
            unique(git)
        }
    };
    if !matches!(direct, CachedLock::Missing) {
        return direct;
    }
    let patched = kind(SourceKind::Path).map_or(CachedLock::Missing, choose);
    if matches!(patched, CachedLock::Ambiguous) && matches!(source, DepSource::Git { .. }) {
        return CachedLock::PatchedGit;
    }
    patched
}

/// The sans-IO request: the lock, the platforms and the ask; packages answered as asked.
pub struct Resolution<'l, 'a> {
    alloc: Alloc<'a>,
    lock: &'l Lock<'a>,
    target: &'l TargetDesc<'a>,
    host: &'l TargetDesc<'a>,
    mode: Mode<'l, 'a>,
    resolver: Resolver,
    members: Scratch<'a, bool>,
    /// Selected root packages (`Ask::roots`): ONLY roots may activate `[dev-dependencies]`.
    roots: Scratch<'a, bool>,
    /// First occurrence order, shared by feature seeding and target enumeration.
    selected: Scratch<'a, LockId>,
    answers: Scratch<'a, Answer<'a>>,
    /// Per package, per dependency entry: whether its platform holds on (target, host).
    holds: Rows<'a, (bool, bool)>,
    /// Defer errors until a dependency entry is actually reached.
    cached_locked: Rows<'a, CachedLock>,
    /// Manifest entries in (alias, original position) order.
    aliases: Rows<'a, usize>,
    /// Path candidates for git replacements needing the current manifest answers.
    patch_paths: Rows<'a, LockId>,
    /// Root `[patch.*]` entries whose `path` left the layout's anchor: named via
    /// [`UnitError::PathOutsideAnchor`] if a `LockSource::Path` entry of that package is reached
    /// while still unanswered.
    first_outside: blaze_own::BTreeMap<Text<'a>, usize, Alloc<'a>>,
    outside_patches: Scratch<'a, OutsidePatch<'a>>,
    plant: Plant,
}

impl<'l, 'a> Resolution<'l, 'a> {
    pub fn new(lock: &'l Lock<'a>, target: &'l TargetDesc<'a>, host: &'l TargetDesc<'a>, ask: &'l Ask<'a>, resolver: Resolver, alloc: Alloc<'a>) -> Resolution<'l, 'a> {
        with alloc = alloc { Self::with_mode(lock, target, host, Mode::Workspace(ask), resolver) }
    }

    /// Resolves one or more host-executed units (`BuildScript` and/or `ProcMacro`) and their
    /// transitive dependencies for a specific execution `platform` (such as the native host target),
    /// evaluating every `[target.'cfg(...)'.dependencies]` predicate strictly against `platform`.
    pub fn for_host_units(
        lock: &'l Lock<'a>,
        platform: &'l TargetDesc<'a>,
        roots: Scratch<'a, HostUnitAsk<'a>>,
        resolver: Resolver,
        alloc: Alloc<'a>,
    ) -> Resolution<'l, 'a> {
        with alloc = alloc { Self::with_mode(lock, platform, platform, Mode::HostUnits(roots), resolver) }
    }

    fn with_mode(
        lock: &'l Lock<'a>,
        target: &'l TargetDesc<'a>,
        host: &'l TargetDesc<'a>,
        mode: Mode<'l, 'a>,
        resolver: Resolver,
    ) -> Resolution<'l, 'a> using alloc: Alloc<'a> {
        let n = lock.packages.len();
        let mut members = scratch_capacity(n, alloc);
        members.resize(n, false);
        let mut roots = scratch_capacity(n, alloc);
        roots.resize(n, false);
        let mut selected = scratch(alloc);
        if let Mode::Workspace(ask) = &mode {
            for &root in ask.roots.iter() {
                if let Some(slot) = roots.as_mut_slice().get_mut(root.index()) {
                    if *slot {
                        continue;
                    }
                    *slot = true;
                }
                // Retain invalid IDs so seed reports RootUnanswered.
                selected.push(root);
            }
        }
        let mut answers = scratch_capacity(n, alloc);
        for _ in 0..n {
            answers.push(Answer::Pending);
        }
        Resolution {
            alloc,
            lock,
            target,
            host,
            mode,
            resolver,
            members,
            roots,
            selected,
            answers,
            holds: rows(n),
            cached_locked: rows(n),
            aliases: rows(n),
            patch_paths: rows(n),
            first_outside: blaze_own::BTreeMap::new_in(alloc),
            outside_patches: scratch(alloc),
            plant: Plant::None,
        }
    }

    /// Records a root `[patch.*]` entry whose `path` left the layout's anchor so reaching its
    /// unanswered lock entry produces [`UnitError::PathOutsideAnchor`] instead of asking the store.
    pub fn outside_patch(&mut self, patch: OutsidePatch<'a>) {
        if !self.first_outside.contains_key(patch.package.as_str()) {
            self.first_outside.insert(patch.package.clone(), self.outside_patches.len());
        }
        self.outside_patches.push(patch);
    }

    /// Moves all already-answered packages out of `self` into `dst`, avoiding re-parsing
    /// manifests or cloning `Package` trees when following a workspace resolution with a
    /// `for_host_units` pass over the same lock.
    pub fn move_packages_into(&mut self, dst: &mut Resolution<'_, 'a>) -> Result<(), UnitError<'a>> {
        // IDs are table offsets. A matching name alone can still select another
        // version or source. Verify the table before consuming even one answer.
        if !core::ptr::eq(self.lock, dst.lock) {
            // LockPackage::line is diagnostic provenance and can shift with comments.
            let from = self.lock.packages.as_slice();
            let to = dst.lock.packages.as_slice();
            if from.len() != to.len() || from.iter().zip(to).any(|(a, b)| {
                a.name != b.name || a.version != b.version || a.source != b.source
                    || a.source_text != b.source_text || a.checksum != b.checksum || a.deps != b.deps
            }) {
                return Err(UnitError::IncompatibleLocks);
            }
        }
        for (idx, slot) in self.answers.iter_mut().enumerate() {
            let id = u32::try_from(idx).map_err(UnitError::IndexOverflow)?;
            match blaze_own::replace_linear(slot, Answer::Pending) {
                Answer::Pending => {}
                Answer::Unavailable => dst.package(LockId(id), None)?,
                Answer::Read(package) => dst.package(LockId(id), Some(package))?,
            }
        }
        for patch in self.outside_patches.iter() {
            dst.outside_patch(patch.clone());
        }
        Ok(())
    }

    #[cfg(test)]
    pub(crate) fn plant(&mut self, plant: Plant) {
        self.plant = plant;
    }

    /// A workspace member's facts (its dev-dependencies count; it may be a root).
    pub fn member(&mut self, id: LockId, package: Package<'a>) -> Result<(), UnitError<'a>> {
        self.package(id, Some(package))?;
        *self.members.as_mut_slice().get_mut(id.index()).ok_or(UnitError::RootUnanswered { root: id })? = true;
        Ok(())
    }

    /// The answer to [`crate::Need`] `id`: its facts, or `None` when its manifest is not
    /// available.
    pub fn package(&mut self, id: LockId, package: Option<Package<'a>>) -> Result<(), UnitError<'a>> {
        let Some(package) = package else {
            return self.set_answer(id, Answer::Unavailable);
        };
        with alloc = self.alloc { self.record_package(id, package) }
    }

    fn set_answer(&mut self, id: LockId, #[blaze::consumes] mut answer: Answer<'a>) -> Result<(), UnitError<'a>> {
        let slot = self.answers.values.get_mut_at(id.index()).ok_or(UnitError::RootUnanswered { root: id })?;
        // The displaced package leaves in the owned local. Its Scratch columns
        // each carry their own teardown grant, including after a pass transfer.
        swap_linear(slot, &mut answer);
        Ok(())
    }

    fn record_package(&mut self, id: LockId, mut package: Package<'a>) -> Result<(), UnitError<'a>> using alloc: Alloc<'_> {
        // Per-package caches and node bitsets use compact, u32-sized rows.
        let me = self.lock.get_package(id).ok_or(UnitError::RootUnanswered { root: id })?;
        if package.name != me.name {
            return Err(UnitError::PackageMismatch { id, locked: me.name.clone(), supplied: package.name });
        }
        if u32::try_from(package.deps.len()).is_err() || u32::try_from(package.features.len()).is_err()
            || u32::try_from(me.deps.len()).is_err() {
            return Err(UnitError::RootUnanswered { root: id });
        }
        for &child in me.deps.iter() {
            if child.index() >= self.answers.len() {
                return Err(UnitError::RootUnanswered { root: child });
            }
        }
        // Public Package values can also come directly from a driver. Binary
        // search and feature bit positions must agree before caching an answer.
        package.features.sort_unstable_by(|a, b| a.name.cmp(&b.name));
        for (left, right) in package.features.iter().zip(package.features.iter().skip(1)) {
            if left.name == right.name {
                return Err(UnitError::DuplicateFeature { package: package.name.clone(), feature: left.name.clone() });
            }
        }
        // Unit keys use target indices. Give explicit [[bin]] tables and
        // directly supplied targets the same order as discovered targets.
        package.bins.sort_unstable_by(|a, b| a.name.cmp(&b.name));
        package.extras.sort_unstable_by(|a, b| (a.kind, &a.name).cmp(&(b.kind, &b.name)));
        let capacity = package.deps.len().min(crate::MAX_INITIAL_CAPACITY);
        let mut staged = PackageRows {
            alloc,
            holds: CompactVec::try_with_capacity(capacity).map_err(UnitError::Allocation)?,
            cached: CompactVec::new(),
            sorted: CapVec::new(),
            paths: CompactVec::new(),
            aliases: CompactVec::new(),
        };
        let PackageRows { holds, cached, sorted, paths, aliases, .. } = &mut staged;
        for dep in package.deps.iter_mut() {
            if let DepSource::Git { url } = &mut dep.source {
                if !prepare_git(url, self.alloc).map_err(UnitError::Allocation)? {
                    return Err(UnitError::NotLocked { package: package.name.clone(), dep: dep.key.clone() });
                }
            }
            let pair = match &dep.platform {
                None => (true, true),
                Some(platform) => {
                    let on = |desc: &TargetDesc<'_>| {
                        desc.holds(platform).map_err(|error| UnitError::Platform {
                            package: package.name.clone(),
                            platform: match platform {
                                crate::input::Platform::Triple(t) | crate::input::Platform::Cfg(t) => t.clone(),
                            },
                            error,
                        })
                    };
                    (on(self.target)?, on(self.host)?)
                }
            };
            holds.try_push(pair).map_err(|refused| UnitError::Allocation(refused.why))?;
        }
        cached.try_reserve_exact(capacity).map_err(UnitError::Allocation)?;
        // A single parent-local order supports name, source kind, normalized git
        // URL and semver interval queries. Keep the original lock row untouched.
        let lock = self.lock;
        let key = |id: &LockId| {
            let p = lock.package(*id);
            (p.name.as_str(), source_key(&p.source), checkout(&p.source), !p.version.pre.is_empty(), &p.version, *id)
        };
        let row = if me.deps.windows(2).all(|pair| matches!(pair, [a, b] if key(a) <= key(b))) {
            me.deps.as_slice()
        } else {
            sorted.try_extend_from_slice(me.deps.as_slice()).map_err(UnitError::Allocation)?;
            sorted.as_mut_slice().sort_unstable_by_key(key);
            sorted.as_slice()
        };
        let mut needs_patches = false;
        for dep in package.deps.iter() {
            let ids = matching(row, |d| lock.package(*d).name.as_str().cmp(dep.package.as_str()))
                .ok_or(UnitError::RootUnanswered { root: id })?;
            let entry = select_child(lock, id, ids, &dep.source, self.alloc);
            needs_patches |= matches!(entry, CachedLock::PatchedGit);
            cached.try_push(entry).map_err(|refused| UnitError::Allocation(refused.why))?;
        }
        if needs_patches {
            for &child in row {
                if matches!(lock.package(child).source, LockSource::Path) {
                    paths.try_push(child).map_err(|refused| UnitError::Allocation(refused.why))?;
                }
            }
        }
        aliases.try_extend_from_iter(0..package.deps.len()).map_err(UnitError::Allocation)?;
        aliases.as_mut_slice().sort_unstable_by_key(|&e| (package.deps.get(e).map(|dep| dep.key.as_str()), e));
        swap_linear(self.aliases.0.get_mut_at(id.index()).ok_or(UnitError::RootUnanswered { root: id })?, aliases);
        swap_linear(self.patch_paths.0.get_mut_at(id.index()).ok_or(UnitError::RootUnanswered { root: id })?, paths);
        swap_linear(self.cached_locked.0.get_mut_at(id.index()).ok_or(UnitError::RootUnanswered { root: id })?, cached);
        swap_linear(self.holds.0.get_mut_at(id.index()).ok_or(UnitError::RootUnanswered { root: id })?, holds);
        self.set_answer(id, Answer::Read(package))
    }

    fn entries(&self, id: LockId, package: &Package<'a>, alias: &str) -> Result<&[usize], UnitError<'a>> {
        let row = self.aliases.0.get(id.index()).ok_or(UnitError::RootUnanswered { root: id })?;
        matching(row.as_slice(), |&e| package.deps.get(e).map(|dep| dep.key.as_str()).cmp(&Some(alias)))
            .ok_or(UnitError::RootUnanswered { root: id })
    }

    /// The graph, or the packages whose facts it lacks.
    pub fn pass(&self) -> Result<Pass<'a>, UnitError<'a>> {
        self.run(&mut |n| n.saturating_sub(1))
    }

    /// [`Resolution::pass`] taking the work in the order `pick` chooses (it is handed the
    /// worklist's length and returns an index).
    pub(crate) fn run(&self, pick: &mut dyn FnMut(usize) -> usize) -> Result<Pass<'a>, UnitError<'a>> {
        with alloc = self.alloc {
            let state = self.fixpoint(pick)?;
            if !state.needs.is_empty() {
                return Ok(Self::need(state.needs));
            }
            self.units(&state)
        }
    }

    fn need(mut needs: Scratch<'a, LockId>) -> Pass<'a> {
        needs.as_mut_slice().sort_unstable();
        needs.dedup();
        Pass::Need(needs)
    }

    fn decouple(&self) -> bool {
        self.resolver.decouples_host()
    }

    /// The side a node of `side` keeps its features under: one namespace under resolver 1.
    /// In `Mode::HostUnits`, `Side::Target` is reserved for `BuildScript`-only root seeds and
    /// `Side::Host` for `ProcMacro` roots and transitive dependencies, so sides stay distinct.
    fn fside(&self, side: Side) -> Side {
        if matches!(self.mode, Mode::HostUnits(_)) {
            return side;
        }
        match self.decouple() {
            true => side,
            false => Side::Target,
        }
    }

    /// The facts of `id`; `None` (and a need when not asked yet) when there are none.
    fn facts<'s>(&'s self, id: LockId, needs: &mut Scratch<'a, LockId>) -> Result<Option<&'s Package<'a>>, UnitError<'a>> {
        Ok(match self.answers.get(id.index()).ok_or(UnitError::RootUnanswered { root: id })? {
            Answer::Read(package) => Some(package),
            Answer::Unavailable => None,
            Answer::Pending => {
                needs.try_push(id)?;
                None
            }
        })
    }

    /// Whether `id` is a selected root package in `Ask::roots` (the only packages whose
    /// `[dev-dependencies]` may ever enter feature resolution or unit graphs).
    fn is_root(&self, id: LockId) -> bool {
        self.roots.get(id.index()).copied().unwrap_or(false)
    }

    /// Whether dependency entry `e` of `id` takes part from a node of `side`.
    fn passes(&self, id: LockId, package: &Package<'_>, side: Side, e: usize) -> Result<bool, UnitError<'a>> {
        let dep = package.deps.get(e).ok_or(UnitError::RootUnanswered { root: id })?;
        let ask = match &self.mode {
            Mode::Workspace(ask) => ask,
            Mode::HostUnits(_) => {
                let kind_ok = match side {
                    Side::Target => dep.kind == DepKind::Build,
                    Side::Host => dep.kind == DepKind::Normal || (dep.kind == DepKind::Build && package.build.is_some()),
                };
                if !kind_ok {
                    return Ok(false);
                }
                if !self.decouple() {
                    // Resolver 1: a target-specific dependency's features count on every target
                    // during feature unification, while `units()` still emits only WASI-active edges.
                    return Ok(true);
                }
                return self.holds.0.get(id.index()).and_then(|h| h.get(e)).map(|&(_, on_host)| on_host)
                    .ok_or(UnitError::RootUnanswered { root: id });
            }
        };
        if dep.kind == DepKind::Dev {
            // Only a proc-macro root has a host-side test harness.
            if side == Side::Host && !package.is_proc_macro() {
                return Ok(false);
            }
            // Dev-dependencies belong ONLY to selected root workspace members (never transitive
            // dependencies, even when those dependencies are also workspace members: Cargo never
            // compiles or activates `[dev-dependencies]` of a dependency crate). Under resolver 2/3
            // they take part only when tests are built; resolver 1 always unifies roots' dev-deps.
            let wanted = (ask.tests || self.resolver == Resolver::V1 || self.plant == Plant::DevLeaks) && self.plant != Plant::DevIgnored;
            if !*self.members.get(id.index()).ok_or(UnitError::RootUnanswered { root: id })? || !self.is_root(id) || !wanted {
                return Ok(false);
            }
        }
        if !self.decouple() {
            // Resolver 1: a target-specific dependency's features count on every target.
            return Ok(true);
        }
        // Layout may retain [build-dependencies] with build = false or no build.rs.
        // No script unit consumes them, so they cannot contribute host features.
        if dep.kind == DepKind::Build && package.build.is_none() {
            return Ok(false);
        }
        let (on_target, on_host) = *self.holds.0.get(id.index()).and_then(|row| row.get(e)).ok_or(UnitError::RootUnanswered { root: id })?;
        Ok(match dep.kind == DepKind::Build || side == Side::Host {
            true => on_host,
            false => on_target,
        })
    }

    /// The locked package dependency entry `e` of `id` names.
    ///
    /// - A published manifest may retain a sibling path alongside a version. A non-local
    ///   lock entry is fetched by its locked source without following that path.
    /// - An outside path can reach a local lock entry only from a local package and only
    ///   when the layout has already answered that entry.
    /// - An unanswered `LockSource::Path` entry named by a root `[patch.*]` outside the anchor
    ///   refuses with [`UnitError::PathOutsideAnchor`] instead of falling through to the store.
    fn locked(&self, st: &State<'_, 'a>, id: LockId, package: &Package<'a>, e: usize) -> Result<LockId, UnitError<'a>> {
        let child = self.locked_entry(st, id, package, e)?;
        let child_pending = matches!(self.answers.get(child.index()), Some(Answer::Pending));
        let locked_child = self.lock.get_package(child).ok_or(UnitError::RootUnanswered { root: child })?;
        let dep = package.deps.get(e).ok_or(UnitError::RootUnanswered { root: id })?;
        if let DepSource::OutsideAnchor { path } = &dep.source {
            let parent = self.lock.get_package(id).ok_or(UnitError::RootUnanswered { root: id })?;
            let parent_is_local = matches!(parent.source, LockSource::Path);
            let child_is_local = matches!(locked_child.source, LockSource::Path);
            if child_is_local && (child_pending || !parent_is_local) {
                return Err(UnitError::PathOutsideAnchor {
                    package: own(package.name.as_str(), self.alloc),
                    dep: own(dep.key.as_str(), self.alloc),
                    path: own(path.as_str(), self.alloc),
                });
            }
        }
        if child_pending && matches!(locked_child.source, LockSource::Path) {
            let Some(&at) = self.first_outside.get(locked_child.name.as_str()) else {
                return Ok(child);
            };
            let patch = self.outside_patches.get(at).ok_or(UnitError::RootUnanswered { root: child })?;
            let mut patch_table = String::from_str_in("[patch.", self.alloc);
            patch_table.push_str(patch.source.as_str());
            patch_table.push(']');
            return Err(UnitError::PathOutsideAnchor {
                package: patch_table,
                dep: own(patch.package.as_str(), self.alloc),
                path: own(patch.path.as_str(), self.alloc),
            });
        }
        Ok(child)
    }

    /// The lock entry dependency entry `e` of `id` names, by name, then by source and requirement.
    fn locked_entry(&self, st: &State<'_, 'a>, id: LockId, package: &Package<'a>, e: usize) -> Result<LockId, UnitError<'a>> {
        let dep = package.deps.get(e).ok_or(UnitError::RootUnanswered { root: id })?;
        match *self.cached_locked.0.get(id.index()).and_then(|row| row.get(e)).ok_or(UnitError::RootUnanswered { root: id })? {
            CachedLock::Found(child) => return Ok(child),
            CachedLock::Missing => return Err(UnitError::NotLocked { package: package.name.clone(), dep: dep.key.clone() }),
            CachedLock::InvalidRequirement => {
                let DepSource::Registry { req: Some(req) } = &dep.source else {
                    return Err(UnitError::NotLocked { package: package.name.clone(), dep: dep.key.clone() });
                };
                return Err(UnitError::Requirement { package: package.name.clone(), dep: dep.key.clone(), req: req.clone() });
            }
            CachedLock::Ambiguous => {}
            CachedLock::PatchedGit => {
                let DepSource::Git { url } = &dep.source else {
                    return Err(UnitError::NotLocked { package: package.name.clone(), dep: dep.key.clone() });
                };
                let key = (id, dep.package.as_str(), git_key(url).1);
                let hits = matching(st.patches.as_slice(), |&(parent, name, source, _)| (parent, name, source).cmp(&key))
                    .ok_or(UnitError::RootUnanswered { root: id })?;
                if let [(_, _, _, child)] = hits {
                    return Ok(*child);
                }
            }
        }
        Err(UnitError::AmbiguousLock { package: package.name.clone(), dep: dep.key.clone() })
    }

    /// The side the package an entry names is on, from a node of `side`.
    fn child_side(&self, side: Side, kind: DepKind, child: &Package<'_>) -> Side {
        if matches!(self.mode, Mode::HostUnits(_)) {
            return Side::Host;
        }
        match self.decouple() && (kind == DepKind::Build || child.is_proc_macro()) {
            true => Side::Host,
            false => side,
        }
    }

    fn no_feature(&self, package: &Package<'a>, feature: &str, by: &str) -> UnitError<'a> {
        UnitError::NoSuchFeature { package: package.name.clone(), feature: own(feature, self.alloc), asked_by: own(by, self.alloc) }
    }

    fn fixpoint<'s>(&'s self, pick: &mut dyn FnMut(usize) -> usize) -> Result<State<'s, 'a>, UnitError<'a>> using alloc: Alloc<'a> {
        let nodes = self.lock.packages.len().checked_mul(2).ok_or(UnitError::RootUnanswered { root: LockId(u32::MAX) })?;
        // Patch provenance lives in answers, which can arrive after the parent.
        // Snapshot it once per pass, deduplicating equivalent URLs per child.
        let mut patches: Scratch<'a, (LockId, &'s str, &'s str, LockId)> = scratch(alloc);
        for (index, paths) in self.patch_paths.0.iter().enumerate() {
            let parent = LockId(u32::try_from(index).map_err(UnitError::IndexOverflow)?);
            for &child in paths.as_slice() {
                if let Answer::Read(answer) = self.answers.get(child.index()).ok_or(UnitError::RootUnanswered { root: child })? {
                    let locked = self.lock.get_package(child).ok_or(UnitError::RootUnanswered { root: child })?;
                    let name = locked.name.as_str();
                    for url in answer.patched_from.iter() {
                        patches.try_push((parent, name, repository(url), child))?;
                    }
                }
            }
        }
        patches.as_mut_slice().sort_unstable();
        patches.dedup();
        let mut st = State {
            patches,
            feats: rows(nodes),
            visited: crate::try_scratch_capacity(nodes, alloc).map_err(UnitError::Allocation)?,
            active: rows(nodes),
            expanded: BTreeSet::new_in(alloc),
            waiting: rows(nodes),
            deferred: scratch(alloc),
            needs: scratch(alloc),
            work: scratch(alloc),
        };
        st.visited.values_mut().try_resize(nodes, false).map_err(UnitError::Allocation)?;
        self.seed(&mut st)?;
        while !st.work.is_empty() {
            let at = pick(st.work.len()).min(st.work.len().saturating_sub(1));
            let work = st.work.remove_swap(at);
            self.step(&mut st, work)?;
        }
        Ok(st)
    }

    /// The roots' features, from the command line's flags (or explicit host-unit feature sets).
    fn seed<'s>(&'s self, st: &mut State<'s, 'a>) -> Result<(), UnitError<'a>> using alloc: Alloc<'a> {
        let ask = match &self.mode {
            Mode::Workspace(ask) => ask,
            Mode::HostUnits(host_roots) => {
                for root in host_roots.iter() {
                    if root.package.index() >= self.answers.len() {
                        return Err(UnitError::RootUnanswered { root: root.package });
                    }
                    if self.facts(root.package, &mut st.needs)?.is_none() {
                        continue;
                    }
                    let side = match root.side {
                        HostFeatureSide::Target => Side::Target,
                        HostFeatureSide::Host => Side::Host,
                    };
                    let n = node(root.package, side);
                    for feature in root.features.iter() {
                        st.work.try_push(Work::Value(n, V::Feature(feature.as_str()), "host unit features"))?;
                    }
                    st.work.try_push(Work::Visit(n))?;
                }
                return Ok(());
            }
        };
        let mut roots = crate::try_scratch_capacity(self.selected.len(), alloc).map_err(UnitError::Allocation)?;
        for &root in self.selected.iter() {
            match self.answers.get(root.index()) {
                Some(Answer::Read(package)) => roots.try_push((root, package))?,
                Some(Answer::Pending | Answer::Unavailable) | None => return Err(UnitError::RootUnanswered { root }),
            }
        }
        // A proc-macro root is built for the host, and its other targets for the target: its
        // features are turned on in both namespaces (cargo's `FeatureResolver::do_resolve`).
        let sides = |package: &Package<'_>| match self.decouple() && package.is_proc_macro() {
            true => [Some(Side::Target), Some(Side::Host)],
            false => [Some(Side::Target), None],
        };
        for &(root, package) in roots.iter() {
            for side in sides(package).into_iter().flatten() {
                let n = node(root, self.fside(side));
                if !ask.no_default_features && package.feature("default").is_some() {
                    st.work.try_push(Work::Value(n, V::Feature("default"), "the command line"))?;
                }
                if ask.all_features {
                    for feature in package.features.iter() {
                        st.work.try_push(Work::Value(n, V::Feature(&feature.name), "--all-features"))?;
                    }
                }
                st.work.try_push(Work::Visit(n))?;
            }
        }
        // A batch of CLI requests should not scan the workspace for each name.
        // Keep plain features separate from slash prefixes. The root position
        // breaks ties in request order, including when an alias names the root.
        if ask.features.is_empty() {
            return Ok(());
        }
        let batch = ask.features.len() > 1 && roots.len() > 1;
        let mut candidates = scratch(alloc);
        for (at, &(_, package)) in roots.iter().enumerate() {
            let name = package.name.as_str();
            candidates.try_push((true, name.strip_suffix('?').unwrap_or(name), at))?;
            if batch {
                for dep in package.deps.iter() {
                    candidates.try_push((true, dep.key.as_str(), at))?;
                }
                for feature in package.features.iter() {
                    candidates.try_push((false, feature.name.as_str(), at))?;
                }
            }
        }
        if batch {
            candidates.as_mut_slice().sort_unstable();
            candidates.dedup();
        }
        let mut requested: BTreeSet<&str, Alloc<'_>> = BTreeSet::new_in(alloc);
        for text in ask.features.iter() {
            if !requested.try_insert(text.as_str()).map_err(|refused| UnitError::Allocation(refused.why))? {
                continue;
            }
            let missing = || match String::try_from_str_in(text.as_str(), self.alloc) {
                Ok(feature) => UnitError::NoRootHasFeature { feature },
                Err(why) => UnitError::Allocation(why),
            };
            let mut any = false;
            let parts = text.split_once('/');
            let hits = if batch {
                let key = match parts {
                    Some((p, _)) => (true, p.strip_suffix('?').unwrap_or(p)),
                    None => (false, text.as_str()),
                };
                matching(candidates.as_slice(), |&(slash, name, _)| (slash, name).cmp(&key))
                    .ok_or_else(missing)?
            } else {
                candidates.as_slice()
            };
            for &(_, _, at) in hits {
                let &(root, package) = roots.get(at).ok_or_else(missing)?;
                let value = match parts {
                    Some((p, f)) if p == package.name.as_str() => Some(V::Feature(f)),
                    Some((p, f)) => {
                        let dep = p.strip_suffix('?').unwrap_or(p);
                        (!self.entries(root, package, dep)?.is_empty()).then_some(V::DepFeature(dep, f, dep != p))
                    }
                    None => package.feature(text).map(|_| V::Feature(text)),
                };
                if let Some(value) = value {
                    any = true;
                    for side in sides(package).into_iter().flatten() {
                        st.work.try_push(Work::Value(node(root, self.fside(side)), value, "--features"))?;
                    }
                }
            }
            if !any {
                return Err(missing());
            }
        }
        Ok(())
    }

    fn step<'s>(&'s self, st: &mut State<'s, 'a>, work: Work<'s>) -> Result<(), UnitError<'a>> using alloc: Alloc<'_> {
        match work {
            Work::Visit(n) => {
                let index = n.index();
                let visited = st.visited.as_mut_slice().get_mut(index).ok_or(UnitError::RootUnanswered { root: n.id })?;
                if *visited {
                    return Ok(());
                }
                let id = n.id;
                let Some(package) = self.facts(id, &mut st.needs)? else { return Ok(()) };
                *visited = true;
                // Resolver 1 has one feature set. A script seed alone must not walk
                // normal dependencies. Replay its features once the host library is reached.
                if !self.decouple() && n.side == Side::Host {
                    let script = st.feats.0.get(node(id, Side::Target).index()).ok_or(UnitError::RootUnanswered { root: id })?;
                    if !script.is_empty() {
                        for (f, def) in package.features.iter().enumerate() {
                            if get(script.as_slice(), f) {
                                st.work.try_push(Work::Value(n, V::Feature(&def.name), "host unit features"))?;
                            }
                        }
                    }
                }
                for (e, dep) in package.deps.iter().enumerate() {
                    if !dep.optional && self.passes(id, package, n.side, e)? {
                        st.work.try_push(Work::Edge(n, e))?;
                    }
                }
            }
            Work::Edge(n, e) => {
                let id = n.id;
                let Some(package) = self.facts(id, &mut st.needs)? else { return Ok(()) };
                let dep = package.deps.get(e).ok_or(UnitError::RootUnanswered { root: id })?;
                if dep.artifact.is_some() {
                    return Ok(());
                }
                let child_id = self.locked(st, id, package, e)?;
                let Some(child) = self.facts(child_id, &mut st.needs)? else { return Ok(()) };
                let cn = node(child_id, self.fside(self.child_side(n.side, dep.kind, child)));
                if dep.default_features && child.feature("default").is_some() {
                    st.work.try_push(Work::Value(cn, V::Feature("default"), &package.name))?;
                }
                for feature in dep.features.iter() {
                    // A dependency's features list names only features of that child.
                    st.work.try_push(Work::Value(cn, V::Feature(feature), &package.name))?;
                }
                st.work.try_push(Work::Visit(cn))?;
            }
            Work::DepFeat(n, e, feature) => {
                let id = n.id;
                let Some(package) = self.facts(id, &mut st.needs)? else { return Ok(()) };
                let dep = package.deps.get(e).ok_or(UnitError::RootUnanswered { root: id })?;
                if dep.artifact.is_some() {
                    return Ok(());
                }
                let child_id = self.locked(st, id, package, e)?;
                let Some(child) = self.facts(child_id, &mut st.needs)? else { return Ok(()) };
                let cn = node(child_id, self.fside(self.child_side(n.side, dep.kind, child)));
                // Like required_off, x/f names one child feature. Re-parsing f as
                // another request fans malformed x/y/... out at every dependency.
                st.work.try_push(Work::Value(cn, V::Feature(feature), &package.name))?;
            }
            Work::Value(n, value, by) => self.value(st, n, value, by)?,
        }
        Ok(())
    }

    fn value<'s>(&'s self, st: &mut State<'s, 'a>, n: Node, value: V<'s>, by: &'s str) -> Result<(), UnitError<'a>> using alloc: Alloc<'_> {
        let id = n.id;
        let Some(package) = self.facts(id, &mut st.needs)? else { return Ok(()) };
        let side = n.side;
        let index = n.index();
        let no_dep = |name: &str| UnitError::NoSuchDependency { package: package.name.clone(), dep: own(name, self.alloc) };
        if matches!(value, V::Dep(_) | V::DepFeature(_, _, _)) && !st.expanded.try_insert((index, value)).map_err(|refused| UnitError::Allocation(refused.why))? {
            return Ok(());
        }
        match value {
            V::Feature(name) => {
                let Some(f) = package.feature(name) else {
                    // The planted bug: `dep:x` hid the implicit feature `x`, and it is made anyway.
                    if self.plant == Plant::DepMakesImplicit && self.entries(id, package, name)?.iter().any(|&e| package.deps.get(e).is_some_and(|dep| dep.optional)) {
                        st.work.try_push(Work::Value(n, V::Dep(name), by))?;
                        return Ok(());
                    }
                    return Err(self.no_feature(package, name, by));
                };
                let bits = st.feats.0.get_mut_at(index).ok_or(UnitError::RootUnanswered { root: id })?;
                if set(bits, f, id)? {
                    // The worklist may visit the host before this script feature arrives.
                    if !self.decouple() && side == Side::Target && st.visited.get(node(id, Side::Host).index()) == Some(&true) {
                        st.work.try_push(Work::Value(node(id, Side::Host), V::Feature(name), by))?;
                    }
                    let feature = package.features.get(f).ok_or_else(|| self.no_feature(package, name, by))?;
                    for value in feature.values.iter() {
                        st.work.try_push(Work::Value(n, V::of(value), &package.name))?;
                    }
                }
            }
            V::Dep(name) => {
                let entries = self.entries(id, package, name)?;
                if entries.is_empty() {
                    return Err(no_dep(name));
                }
                for &e in entries {
                    let dep = package.deps.get(e).ok_or(UnitError::RootUnanswered { root: id })?;
                    if !self.passes(id, package, side, e)? {
                        continue;
                    }
                    // Visit owns unconditional edges. Only the first activation drains a list.
                    let active = st.active.0.get_mut_at(index).ok_or(UnitError::RootUnanswered { root: id })?;
                    if !dep.optional || !set(active, e, id)? {
                        continue;
                    }
                    let waiting = st.waiting.0.get(index).ok_or(UnitError::RootUnanswered { root: id })?;
                    let mut head = waiting.get(e).copied().unwrap_or(0);
                    st.work.try_push(Work::Edge(n, e))?;
                    while let Some(at) = head.checked_sub(1) {
                        let &(feature, previous) = st.deferred.get(at).ok_or(UnitError::RootUnanswered { root: id })?;
                        st.work.try_push(Work::DepFeat(n, e, feature))?;
                        head = previous;
                    }
                }
            }
            V::DepFeature(name, feature, weak) => {
                let entries = self.entries(id, package, name)?;
                if entries.is_empty() {
                    return Err(no_dep(name));
                }
                let mut activate = false;
                for &e in entries {
                    let dep = package.deps.get(e).ok_or(UnitError::RootUnanswered { root: id })?;
                    if !self.passes(id, package, side, e)? {
                        continue;
                    }
                    if dep.optional {
                        let on = get(st.active.0.get(index).ok_or(UnitError::RootUnanswered { root: id })?.as_slice(), e);
                        if weak && !on && self.plant != Plant::WeakEnables {
                            let heads = st.waiting.0.get_mut_at(index).ok_or(UnitError::RootUnanswered { root: id })?;
                            if heads.len() <= e {
                                heads.try_resize(e + 1, 0).map_err(UnitError::Allocation)?;
                            }
                            let head = heads.get_mut_at(e).ok_or(UnitError::RootUnanswered { root: id })?;
                            st.deferred.try_push((feature, *head))?;
                            *head = st.deferred.len();
                            continue;
                        }
                        activate = true;
                    }
                    st.work.try_push(Work::DepFeat(n, e, feature))?;
                }
                if activate {
                    st.work.try_push(Work::Value(n, V::Dep(name), by))?;
                    // `x/f` also turns on the feature named `x` when there is one (an
                    // implicit feature, or one written so); `x?/f` never does.
                    if !weak && package.feature(name).is_some() {
                        st.work.try_push(Work::Value(n, V::Feature(name), by))?;
                    }
                }
            }
        }
        Ok(())
    }

    /// The `required-features` entries of the root `id`'s target `kind` `name` that are off,
    /// sorted as `required` is, by the fixpoint's features of the root's target node (the
    /// Cargo Book, "Cargo Targets", "The `required-features` field": a feature of the package,
    /// or `dep/feature`, which holds when the dependency is on with that feature); empty when
    /// all are on. A name the package lacks is the package's error, never a skip. A dependency
    /// whose facts are not answered keeps the target (empty): the walk reports that package as
    /// needed or unavailable. An integration test, example or bench builds with the
    /// dev-dependencies (rule 8), so its `dep/feature` may name one; a binary's may not.
    fn required_off<'s>(&'s self, st: &State<'s, 'a>, id: LockId, package: &Package<'a>, kind: LeftOutKind, name: &str, required: &[Text<'a>]) -> Result<Scratch<'a, Text<'a>>, UnitError<'a>> using alloc: Alloc<'a> {
        let n = node(id, Side::Target).index();
        let mut off: Scratch<'a, Text<'a>> = scratch(alloc);
        let asked_by = || {
            let mut by = String::new_in(self.alloc);
            by.push_str("the required-features of ");
            by.push_str(kind.table());
            by.push(' ');
            by.push_str(name);
            by
        };
        let with_dev = kind != LeftOutKind::Bin;
        for text in required.iter() {
            let Some((dep_key, feature)) = text.as_str().split_once('/') else {
                match package.feature(text.as_str()) {
                    Some(f) if get(st.feats.0.get(n).ok_or(UnitError::RootUnanswered { root: id })?.as_slice(), f) => {}
                    Some(_) => off.try_push(text.clone())?,
                    None => return Err(UnitError::NoSuchFeature { package: package.name.clone(), feature: text.clone(), asked_by: asked_by() }),
                }
                continue;
            };
            let mut named = false;
            let mut on = false;
            for &e in self.entries(id, package, dep_key)? {
                let dep = package.deps.get(e).ok_or(UnitError::RootUnanswered { root: id })?;
                let kind_counts = dep.kind == DepKind::Normal || (with_dev && dep.kind == DepKind::Dev);
                if !kind_counts {
                    continue;
                }
                named = true;
                let (on_target, _) = *self.holds.0.get(id.index()).and_then(|row| row.get(e)).ok_or(UnitError::RootUnanswered { root: id })?;
                if !on_target || (dep.optional && !get(st.active.0.get(n).ok_or(UnitError::RootUnanswered { root: id })?.as_slice(), e)) {
                    continue;
                }
                if let Some(artifact) = &dep.artifact {
                    return Err(UnitError::ArtifactDependency {
                        package: package.name.clone_in(self.alloc),
                        dep: dep.key.clone_in(self.alloc),
                        kind: dep.kind,
                        artifact: artifact.clone_in(self.alloc),
                    });
                }
                let child_id = self.locked(st, id, package, e)?;
                let Answer::Read(child) = self.answers.get(child_id.index()).ok_or(UnitError::RootUnanswered { root: child_id })? else { return Ok(scratch(alloc)) };
                let Some(f) = child.feature(feature) else {
                    return Err(UnitError::NoSuchFeature { package: child.name.clone(), feature: own(feature, self.alloc), asked_by: asked_by() });
                };
                let cn = node(child_id, self.fside(self.child_side(Side::Target, dep.kind, child))).index();
                on |= get(st.feats.0.get(cn).ok_or(UnitError::RootUnanswered { root: child_id })?.as_slice(), f);
            }
            if !named {
                return Err(UnitError::NoSuchDependency { package: package.name.clone(), dep: own(dep_key, self.alloc) });
            }
            if !on {
                off.try_push(text.clone())?;
            }
        }
        Ok(off)
    }

    /// The units, walked from the roots.
    fn units<'s>(&'s self, st: &State<'s, 'a>) -> Result<Pass<'a>, UnitError<'a>> using alloc: Alloc<'a> {
        let mut needs: Scratch<'a, LockId> = scratch(alloc);
        let mut unavailable: Scratch<'a, LockId> = scratch(alloc);
        let mut keys: Scratch<'a, Key> = scratch(alloc);
        let mut numbering = UnitNumbering {
            alloc,
            index: BTreeMap::new(),
            order: CapVec::new(),
            new_id: CapVec::new(),
            ids: CapVec::new(),
        };
        let index = &mut numbering.index;
        let mut tmp: Scratch<'a, Tmp<'s, 'a>> = scratch(alloc);
        let mut left_out: Scratch<'a, LeftOut<'a>> = scratch(alloc);
        // Each unit is added as the target it compiles (finding 9): its key's kind is the
        // target's, and its crate name and root are made from it, never an empty text for a
        // kind its package lacks.
        let mut add = |id: LockId, target: Target<'s, 'a>, platform: Side, fside: Side, keys: &mut Scratch<'a, Key>, tmp: &mut Scratch<'a, Tmp<'s, 'a>>| -> Result<usize, UnitError<'a>> {
            // A seeded script and the script of its host library are the same
            // resolver-1 unit. The reached host row includes both sets of features.
            let fside = if !self.decouple() && target.kind() == Kind::BuildScript && st.visited.get(node(id, Side::Host).index()) == Some(&true) {
                Side::Host
            } else {
                fside
            };
            let key = Key::new(id, target.kind(), target.idx(), platform, fside);
            if let Some(&at) = index.get(&key) {
                return Ok(at);
            }
            let at = keys.len();
            keys.try_push(key)?;
            with alloc = alloc {
                let _previous = index.try_insert(key, at).map_err(|refused| UnitError::Allocation(refused.why))?;
            }
            tmp.try_push(Tmp { target, deps: scratch(alloc), build_script: None })?;
            Ok(at)
        };
        match &self.mode {
            Mode::HostUnits(host_roots) => {
                for root in host_roots.iter() {
                    let package = match self.answers.get(root.package.index()) {
                        Some(Answer::Read(package)) => package,
                        Some(Answer::Unavailable) | None => {
                            unavailable.try_push(root.package)?;
                            continue;
                        }
                        Some(Answer::Pending) => {
                            needs.try_push(root.package)?;
                            continue;
                        }
                    };
                    let fside = match root.side {
                        HostFeatureSide::Target => Side::Target,
                        HostFeatureSide::Host => Side::Host,
                    };
                    match root.kind {
                        HostUnitKind::BuildScript => {
                            if let Some(script) = &package.build {
                                add(root.package, Target::BuildScript(script), Side::Host, fside, &mut keys, &mut tmp)?;
                            }
                        }
                        HostUnitKind::ProcMacro => {
                            if let Some(lib) = &package.lib {
                                add(root.package, Target::ProcMacro(lib), Side::Host, fside, &mut keys, &mut tmp)?;
                            }
                        }
                    }
                }
            }
            Mode::Workspace(ask) => {
                for &root in self.selected.iter() {
                    let Some(Answer::Read(package)) = self.answers.get(root.index()) else { return Err(UnitError::RootUnanswered { root }) };
                    if let Some(lib) = &package.lib {
                        match lib.proc_macro {
                            true => add(root, Target::ProcMacro(lib), Side::Host, self.fside(Side::Host), &mut keys, &mut tmp)?,
                            false => add(root, Target::Lib(lib), Side::Target, Side::Target, &mut keys, &mut tmp)?,
                        };
                        if ask.tests {
                            // A proc-macro library's test harness is that library's target compiled as a
                            // test, so it is built for the host and resolves its dependencies' features
                            // on the host's side, as the proc macro does (cargo: a target that is for the
                            // host, a proc macro's, is compiled for the host whatever `--target` says, and
                            // its features are the host dependency's). On the target side it took the
                            // target's unified features: tempo's `tempo-precompiles-macros` harness then
                            // reached `alloy-primitives` with the node's `asm-keccak`, and the macro side
                            // was asked to run sha3-asm's native build script (check-g044908).
                            match lib.proc_macro {
                                true => add(root, Target::TestLib(lib), Side::Host, self.fside(Side::Host), &mut keys, &mut tmp)?,
                                false => add(root, Target::TestLib(lib), Side::Target, Side::Target, &mut keys, &mut tmp)?,
                            };
                        }
                    }
                    // A target whose `required-features` are not all on is skipped (the Cargo Book,
                    // "Cargo Targets", "The `required-features` field": "If any of the required
                    // features are not enabled, the target will be skipped."), and said: a
                    // [`LeftOut`] naming it and what is off (rule 3). Checked anyway, tempo's
                    // `tempo-localnet` (`required-features = ["localnet"]`, `localnet = ["dep:nix"]`)
                    // was three false "cannot find `nix`"; turso's bench `logical_log_serialization`
                    // (`bench`) and example `sync_example` (`sync`) were checked without their
                    // features (c1814).
                    let mut skipped = |kind: LeftOutKind, name: &Text<'a>, off: Scratch<'a, Text<'a>>| {
                        left_out.try_push(LeftOut { package: root, package_name: package.name.clone(), kind, name: name.clone(), off })
                    };
                    for (i, bin) in package.bins.iter().enumerate() {
                        // Its test unit goes with it.
                        let off = self.required_off(st, root, package, LeftOutKind::Bin, bin.name.as_str(), bin.required_features.as_slice())?;
                        if !off.is_empty() {
                            skipped(LeftOutKind::Bin, &bin.name, off)?;
                            continue;
                        }
                        add(root, Target::Bin(i, bin), Side::Target, Side::Target, &mut keys, &mut tmp)?;
                        if ask.tests {
                            add(root, Target::TestBin(i, bin), Side::Target, Side::Target, &mut keys, &mut tmp)?;
                        }
                    }
                    // Integration tests, examples and benches: by the same switch as the library's
                    // test unit (test.md, "The other targets").
                    // Roots only: a dependency's layout lists none of these (the layout reads them only
                    // with `with_test_targets`, for the workspace the user builds).
                    if ask.tests {
                        for (i, extra) in package.extras.iter().enumerate() {
                            let kind = match extra.kind {
                                ExtraKind::Test => LeftOutKind::Test,
                                ExtraKind::Example => LeftOutKind::Example,
                                ExtraKind::Bench => LeftOutKind::Bench,
                            };
                            let off = self.required_off(st, root, package, kind, extra.name.as_str(), extra.required_features.as_slice())?;
                            if !off.is_empty() {
                                skipped(kind, &extra.name, off)?;
                                continue;
                            }
                            add(root, Target::Extra(i, extra), Side::Target, Side::Target, &mut keys, &mut tmp)?;
                        }
                    }
                }
            }
        }
        // By (package, kind, name), each once (a root asked twice is one): the record's order.
        left_out.as_mut_slice().sort_unstable_by(|a: &LeftOut<'a>, b: &LeftOut<'a>| (a.package, a.kind, a.name.as_str()).cmp(&(b.package, b.kind, b.name.as_str())));
        left_out.dedup_by(|a, b| a.package == b.package && a.kind == b.kind && a.name == b.name);
        let mut next = 0usize;
        while let Some(&key) = keys.get(next) {
            let at = next;
            next += 1;
            let id = LockId(key.id);
            let Some(Answer::Read(package)) = self.answers.get(id.index()) else { return Err(UnitError::RootUnanswered { root: id }) };
            let n = node(id, key.fside).index();
            let mut deps: Scratch<'a, (Text<'a>, usize)> = scratch(alloc);
            for (e, dep) in package.deps.iter().enumerate() {
                let wanted = match key.kind {
                    Kind::BuildScript => dep.kind == DepKind::Build,
                    Kind::TestLib | Kind::TestBin | Kind::Extra => {
                        dep.kind == DepKind::Normal || (dep.kind == DepKind::Dev && *self.members.get(id.index()).ok_or(UnitError::RootUnanswered { root: id })? && self.is_root(id))
                    }
                    Kind::Lib | Kind::ProcMacro | Kind::Bin => dep.kind == DepKind::Normal,
                };
                if !wanted {
                    continue;
                }
                let (on_target, on_host) = *self.holds.0.get(id.index()).and_then(|row| row.get(e)).ok_or(UnitError::RootUnanswered { root: id })?;
                let on = match key.kind == Kind::BuildScript || key.platform == Side::Host {
                    true => on_host,
                    false => on_target,
                };
                if !on || (dep.optional && !get(st.active.0.get(n).ok_or(UnitError::RootUnanswered { root: id })?.as_slice(), e)) {
                    continue;
                }
                if let Some(artifact) = &dep.artifact {
                    return Err(UnitError::ArtifactDependency {
                        package: package.name.clone_in(alloc),
                        dep: dep.key.clone_in(alloc),
                        kind: dep.kind,
                        artifact: artifact.clone_in(alloc),
                    });
                }
                let child_id = self.locked(st, id, package, e)?;
                let child = match self.answers.get(child_id.index()).ok_or(UnitError::RootUnanswered { root: child_id })? {
                    Answer::Read(child) => child,
                    Answer::Unavailable => {
                        unavailable.try_push(child_id)?;
                        continue;
                    }
                    Answer::Pending => {
                        needs.try_push(child_id)?;
                        continue;
                    }
                };
                let Some(lib) = &child.lib else { continue };
                let platform = match key.kind == Kind::BuildScript || lib.proc_macro {
                    true => Side::Host,
                    false => key.platform,
                };
                let name = match dep.renamed() {
                    true => underscored(&dep.key, alloc)?,
                    false => lib.crate_name.clone(),
                };
                let cu = match lib.proc_macro {
                    true => add(child_id, Target::ProcMacro(lib), Side::Host, self.fside(Side::Host), &mut keys, &mut tmp)?,
                    false => add(child_id, Target::Lib(lib), platform, self.fside(platform), &mut keys, &mut tmp)?,
                };
                deps.try_push((name, cu))?;
            }
            // A binary, and an integration test, example or bench, uses its package's plain
            // library unit (never the library's test unit).
            if let (Kind::Bin | Kind::TestBin | Kind::Extra, Some(lib)) = (key.kind, &package.lib) {
                let cu = match lib.proc_macro {
                    true => add(id, Target::ProcMacro(lib), Side::Host, self.fside(Side::Host), &mut keys, &mut tmp)?,
                    false => add(id, Target::Lib(lib), Side::Target, Side::Target, &mut keys, &mut tmp)?,
                };
                deps.try_push((lib.crate_name.clone(), cu))?;
            }
            let build_script = match (key.kind != Kind::BuildScript, &package.build) {
                (true, Some(script)) => Some(add(id, Target::BuildScript(script), Side::Host, key.fside, &mut keys, &mut tmp)?),
                (false, Some(_) | None) | (true, None) => None,
            };
            let unit = tmp.values.get_mut_at(at).ok_or(UnitError::RootUnanswered { root: id })?;
            swap_linear(&mut unit.deps, &mut deps);
            unit.build_script = build_script;
        }
        if !needs.is_empty() {
            return Ok(Self::need(needs));
        }
        // A package reached without its manifest: no graph, the missing named (states.md 35).
        if let Some(partial) = PartialGraph::of(unavailable) {
            return Ok(Pass::Partial(partial));
        }
        // The order: by package (name, version, source), then kind, then configuration; ids
        // are positions in it, so the bytes do not depend on the lock's order or the walk's.
        let count = u32::try_from(keys.len()).map_err(UnitError::IndexOverflow)?;
        let order = &mut numbering.order;
        order.try_extend_from_iter(0..keys.len()).map_err(UnitError::Allocation)?;
        let sort_key = |k: &Key| {
            let p = self.lock.package(LockId(k.id));
            (p.name.as_str(), &p.version, p.source_text.as_str(), k.kind, k.idx, k.platform, k.fside, k.id)
        };
        order.as_mut_slice().sort_unstable_by_key(|&i| keys.get(i).map(&sort_key));
        let new_id = &mut numbering.new_id;
        new_id.try_reserve_exact(keys.len()).map_err(UnitError::Allocation)?;
        new_id.try_resize(keys.len(), 0).map_err(UnitError::Allocation)?;
        for (pos, &old) in (0..count).zip(order.iter()) {
            *new_id.as_mut_slice().get_mut(old).ok_or(UnitError::RootUnanswered { root: LockId(u32::MAX) })? = pos;
        }
        let mut units = crate::try_scratch_capacity(keys.len(), alloc).map_err(UnitError::Allocation)?;
        for &old in order.iter() {
            let &key = keys.get(old).ok_or(UnitError::RootUnanswered { root: LockId(u32::MAX) })?;
            let id = LockId(key.id);
            let Some(Answer::Read(package)) = self.answers.get(id.index()) else { return Err(UnitError::RootUnanswered { root: id }) };
            let t = tmp.get(old).ok_or(UnitError::RootUnanswered { root: id })?;
            units.push(self.unit(st, key, package, t, new_id.as_slice())?);
        }
        if let Some(id) = crate::cycle(units.as_slice(), alloc).map_err(UnitError::Allocation)? {
            let unit = units.get(id.index()).ok_or(UnitError::RootUnanswered { root: LockId(id.0) })?;
            return Err(UnitError::Cycle { package: unit.name.clone() });
        }
        // Each package of a unit with its metadata, once, by id (`UnitGraph::meta`).
        let ids = &mut numbering.ids;
        ids.try_extend_from_iter(units.iter().map(|unit| unit.package)).map_err(UnitError::Allocation)?;
        ids.as_mut_slice().sort_unstable();
        ids.dedup();
        let mut meta = crate::try_scratch_capacity(ids.len(), alloc).map_err(UnitError::Allocation)?;
        for id in ids.iter().copied() {
            if let Answer::Read(package) = self.answers.get(id.index()).ok_or(UnitError::RootUnanswered { root: id })? {
                meta.push((id, package.meta.clone()));
            }
        }
        Ok(Pass::Done(UnitGraph { units, resolver: self.resolver, meta, left_out }))
    }

    fn unit(&self, st: &State<'_, 'a>, key: Key, package: &Package<'a>, t: &Tmp<'_, 'a>, new_id: &[u32]) -> Result<Unit<'a>, UnitError<'a>> {
        let alloc = self.alloc;
        let id = LockId(key.id);
        let n = node(id, key.fside).index();
        let mut features = scratch(alloc);
        let enabled = st.feats.0.get(n).ok_or(UnitError::RootUnanswered { root: id })?;
        for (f, def) in package.features.iter().enumerate() {
            if get(enabled.as_slice(), f) {
                features.try_push(def.name.clone())?;
            }
        }
        let desc = match key.platform {
            Side::Target => self.target,
            Side::Host => self.host,
        };
        // The unit's target, added with it (its key's kind is the target's).
        let (kind, crate_name, root) = match t.target {
            Target::Lib(lib) => (UnitKind::Lib, lib.crate_name.clone(), lib.root.clone()),
            Target::ProcMacro(lib) => (UnitKind::ProcMacro, lib.crate_name.clone(), lib.root.clone()),
            Target::TestLib(lib) => (UnitKind::Test { bin: None }, lib.crate_name.clone(), lib.root.clone()),
            Target::Bin(_, bin) => (UnitKind::Bin(bin.name.clone()), underscored(&bin.name, alloc)?, bin.root.clone()),
            Target::TestBin(_, bin) => (UnitKind::Test { bin: Some(bin.name.clone()) }, underscored(&bin.name, alloc)?, bin.root.clone()),
            Target::BuildScript(script) => (UnitKind::BuildScript, own("build_script_build", alloc), script.clone()),
            Target::Extra(_, extra) => (extra.unit_kind(), underscored(&extra.name, alloc)?, extra.root.clone()),
        };
        // `test` by the kind: the library's and a binary's test units, and a harnessed
        // integration test or bench (the one rule, also the record's).
        let cfg = unit_cfg(desc, features.as_slice(), has_test_cfg(&kind), ignores_profile_panic(&kind), key.kind == Kind::ProcMacro, alloc)
            .map_err(UnitError::Allocation)?;
        let remap = |at: usize| new_id.get(at).copied().map(UnitId).ok_or(UnitError::RootUnanswered { root: id });
        let mut deps = crate::try_scratch_capacity(t.deps.len(), alloc).map_err(UnitError::Allocation)?;
        for (name, cu) in t.deps.iter() {
            deps.try_push(UnitDep { name: name.clone(), unit: remap(*cu)? })?;
        }
        // Equal extern names must tie-break on final IDs. Temporary IDs reflect discovery order.
        deps.as_mut_slice().sort_unstable_by(|a, b| (a.name.as_str(), a.unit).cmp(&(b.name.as_str(), b.unit)));
        deps.dedup();
        let locked = self.lock.get_package(id).ok_or(UnitError::RootUnanswered { root: id })?;
        Ok(Unit {
            package: id,
            name: package.name.clone(),
            version: crate::sources::version_text(locked, alloc),
            kind,
            for_host: key.platform == Side::Host,
            feature_side: match key.fside {
                Side::Target => HostFeatureSide::Target,
                Side::Host if !self.decouple() && key.kind == Kind::BuildScript => HostFeatureSide::Target,
                Side::Host => HostFeatureSide::Host,
            },
            edition: package.edition,
            crate_name,
            root,
            features,
            cfg,
            deps,
            build_script: t.build_script.map(remap).transpose()?,
            links: package.links.clone(),
        })
    }
}

/// `name` with `-` as `_`: a crate name.
fn underscored<'a>(name: &str, alloc: Alloc<'a>) -> Result<Text<'a>, UnitError<'a>> {
    let mut out = String::try_with_capacity_in(name.len().min(crate::MAX_INITIAL_CAPACITY), alloc).map_err(UnitError::Allocation)?;
    for ch in name.chars() {
        out.try_push(if ch == '-' { '_' } else { ch }).map_err(UnitError::Allocation)?;
    }
    Ok(out)
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
#[repr(u8)]
enum Kind {
    Lib,
    ProcMacro,
    Bin,
    BuildScript,
    TestLib,
    TestBin,
    /// An integration test, example or bench: `idx` is its place in [`Package::extras`].
    Extra,
}

/// A unit's cfg set (rule 13): its platform's atoms, `feature = "f"` for each feature on,
/// `debug_assertions` (`check` builds the dev profile, whose `debug-assertions` is on, build
/// overrides included), `test` on a test harness and `proc_macro` on a proc macro; sorted.
/// The one place it is made: the record ([`crate::record`]) holds none and remakes it here.
///
/// `unwinds` ([`ignores_profile_panic`]): the unit is a test or bench, which Cargo builds with
/// `unwind` whatever the profile says (the Cargo Book, Profiles, `panic`: "Tests, benchmarks,
/// build scripts, and proc macros ignore the `panic` setting. The `rustc` test harness currently
/// requires `unwind` behavior"): its `panic` atom is `unwind` in place of the desc's (the
/// profile's). Seen 2026-11-21: a `[profile.dev] panic = "abort"` workspace's lib-test unit cut
/// its `#[cfg(panic = "unwind")]` tests and `blaze test` ran 0 (blaze-cli test_command_runs.rs
/// `runs_both_workspace_packages`).
pub(crate) fn unit_cfg<'a>(desc: &TargetDesc<'a>, features: &[Text<'a>], test: bool, unwinds: bool, proc_macro: bool, alloc: Alloc<'a>) -> Result<Scratch<'a, CfgAtom<'a>>, blaze_own::AllocFailure> {
    let capacity = desc.cfg.len().checked_add(features.len()).and_then(|n| n.checked_add(4))
        .ok_or(blaze_own::AllocFailure::CapacityOverflow { what: "unit cfg", len: desc.cfg.len(), additional: features.len().saturating_add(4) })?;
    let mut cfg = crate::try_scratch_capacity(capacity, alloc)?;
    let text = |s: &str| String::try_from_str_in(s, alloc);
    for atom in desc.cfg.iter() {
        if unwinds && atom.name.as_str() == PANIC_KEY {
            continue;
        }
        cfg.push(CfgAtom {
            name: text(atom.name.as_str())?,
            value: atom.value.as_deref().map(text).transpose()?,
        });
    }
    if unwinds {
        cfg.push(CfgAtom { name: text(PANIC_KEY)?, value: Some(text("unwind")?) });
    }
    for feature in features.iter() {
        cfg.push(CfgAtom { name: text("feature")?, value: Some(text(feature.as_str())?) });
    }
    cfg.push(CfgAtom { name: text("debug_assertions")?, value: None });
    if test {
        cfg.push(CfgAtom { name: text("test")?, value: None });
    }
    if proc_macro {
        cfg.push(CfgAtom { name: text("proc_macro")?, value: None });
    }
    cfg.as_mut_slice().sort_unstable();
    cfg.dedup();
    Ok(cfg)
}

/// The cfg key of the panic strategy (the Reference, conditional compilation, `panic`;
/// blaze-world panic.rs reads the same name).
pub(crate) const PANIC_KEY: &str = "panic";

/// Whether a unit of `kind` ignores the profile's `panic` and unwinds: a test harness (the
/// library's or a binary's), an integration test or a bench, harnessed or not (Cargo's rule,
/// quoted at [`unit_cfg`]). The one rule; blaze-world panic.rs `unit_panic` asks it.
pub fn ignores_profile_panic(kind: &UnitKind<'_>) -> bool {
    matches!(kind, UnitKind::Test { .. } | UnitKind::IntegrationTest(_) | UnitKind::Bench(_))
}

/// A unit's identity: the package, the target, the platform it is built for and the feature
/// namespace its features are from.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct Key {
    id: u32,
    kind: Kind,
    idx: usize,
    platform: Side,
    fside: Side,
}

impl Key {
    fn new(id: LockId, kind: Kind, idx: usize, platform: Side, fside: Side) -> Key {
        Key { id: id.0, kind, idx, platform, fside }
    }
}

/// The target of the package a unit compiles, borrowed from its facts, with its place among
/// the package's binaries or extras: what a unit is added as, so its key's kind and its crate
/// name and root are always the target's (finding 9).
#[derive(Clone, Copy)]
enum Target<'s, 'a> {
    Lib(&'s Lib<'a>),
    ProcMacro(&'s Lib<'a>),
    /// The library's test harness.
    TestLib(&'s Lib<'a>),
    Bin(usize, &'s Bin<'a>),
    /// A binary's test harness.
    TestBin(usize, &'s Bin<'a>),
    /// The build script's root.
    BuildScript(&'s Text<'a>),
    /// An integration test, example or bench.
    Extra(usize, &'s Extra<'a>),
}

impl Target<'_, '_> {
    fn kind(self) -> Kind {
        match self {
            Target::Lib(_) => Kind::Lib,
            Target::ProcMacro(_) => Kind::ProcMacro,
            Target::TestLib(_) => Kind::TestLib,
            Target::Bin(..) => Kind::Bin,
            Target::TestBin(..) => Kind::TestBin,
            Target::BuildScript(_) => Kind::BuildScript,
            Target::Extra(..) => Kind::Extra,
        }
    }

    /// Its place among the package's binaries or extras; 0 for the one library and script.
    fn idx(self) -> usize {
        match self {
            Target::Bin(i, _) | Target::TestBin(i, _) | Target::Extra(i, _) => i,
            Target::Lib(_) | Target::ProcMacro(_) | Target::TestLib(_) | Target::BuildScript(_) => 0,
        }
    }
}

// Traversal indices are remapped to sorted unit IDs, then package IDs are
// deduplicated for the metadata column. A refusal at any phase releases all.
struct UnitNumbering<'a> {
    alloc: Alloc<'a>,
    index: BTreeMap<Key, usize>,
    order: CapVec<usize>,
    new_id: CapVec<u32>,
    ids: CapVec<LockId>,
}

impl Drop for UnitNumbering<'_> {
    fn drop(&mut self) {
        let _index = Scoped::new(replace_linear(&mut self.index, BTreeMap::new()), self.alloc);
        let _order = Scoped::new(replace_linear(&mut self.order, CapVec::new()), self.alloc);
        let _new_id = Scoped::new(replace_linear(&mut self.new_id, CapVec::new()), self.alloc);
        let _ids = Scoped::new(replace_linear(&mut self.ids, CapVec::new()), self.alloc);
    }
}

struct Tmp<'s, 'a> {
    target: Target<'s, 'a>,
    deps: Scratch<'a, (Text<'a>, usize)>,
    build_script: Option<usize>,
}

#[test]
fn refused_feature_word_leaves_the_bitset_unchanged() {
    let failing = blaze_own::testing::FailAt::at(blaze_own::testing::heap().alloc(), 0);
    let erased = blaze_own::Erased::new(failing);
    with alloc = erased.handle() {
        let mut bits = crate::Scoped::new(CompactVec::new(), alloc);
        assert!(matches!(set(&mut bits, 64, LockId(0)), Err(UnitError::Allocation(blaze_own::AllocFailure::Refused { .. }))));
        assert!(bits.is_empty());
        assert!(matches!(set(&mut bits, 64, LockId(0)), Ok(true)));
        assert!(matches!(set(&mut bits, 64, LockId(0)), Ok(false)));
    }
}

#[test]
fn git_path_sibling_must_share_its_parents_checkout() {
    let alloc = blaze_own::testing::heap().alloc();
    // The first candidate's entire SHA-1 is a prefix of the parent's SHA-256.
    let lock = crate::must_ok(Lock::read(br#"
[[package]]
name = "app"
version = "1.0.0"
source = "git+https://host/repo#bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"
[[package]]
name = "foo"
version = "1.0.0"
source = "git+https://host/repo#bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"
[[package]]
name = "foo"
version = "1.0.0"
source = "git+https://host/repo#bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"
"#, alloc), "lock");
    let ids = [LockId(1), LockId(2)];
    assert!(matches!(select_child(&lock, LockId(0), &ids, &DepSource::Path, alloc), CachedLock::Found(LockId(2))));
    assert!(matches!(select_child(&lock, LockId(0), &ids[..1], &DepSource::Path, alloc), CachedLock::Missing));
}

#[test]
fn omitted_registry_requirement_excludes_prereleases_like_star() {
    let alloc = blaze_own::testing::heap().alloc();
    let lock = crate::must_ok(Lock::read(br#"
[[package]]
name = "foo"
version = "1.0.0"
source = "registry+https://host/index"
[[package]]
name = "foo"
version = "2.0.0-rc.1"
source = "registry+https://host/index"
"#, alloc), "lock");
    let source = DepSource::Registry { req: None };
    let ids = [LockId(0), LockId(1)];
    assert!(matches!(select_child(&lock, ids[0], &ids, &source, alloc), CachedLock::Found(LockId(0))));
    assert!(matches!(select_child(&lock, ids[0], &ids[1..], &source, alloc), CachedLock::Missing));
}

#[test]
fn renamed_git_dependencies_select_their_own_reference() {
    use blaze_manifest::layout::{Entry, Layout, Pass as LayoutPass};
    let alloc = blaze_own::testing::heap().alloc();
    let mut layout = crate::must_ok(Layout::new("", alloc), "layout");
    crate::must_ok(layout.manifest("Cargo.toml", Some(r#"
[package]
name = "app"
[dependencies]
alias = { package = "foo", git = "https://host/foo.git/", branch = "release/v1" }
"#)), "manifest");
    layout.listing("", Some(&[Entry { name: "Cargo.toml", is_dir: false }, Entry { name: "src", is_dir: true }]));
    layout.listing("src", Some(&[Entry { name: "lib.rs", is_dir: false }]));
    layout.listing("src/bin", None);
    let LayoutPass::Done(units) = crate::must_ok(layout.pass(), "layout") else { panic!("incomplete layout") };
    let app = Package::from_member(&units.members[0], alloc);
    let lock = crate::must_ok(Lock::read(br#"
version = 4
[[package]]
name = "app"
version = "0.0.0"
dependencies = ["foo 1.0.0 (git+https://host/foo?tag=release%2Fv1)", "foo 1.0.0 (git+https://host/foo?branch=release%2Fv1)"]
[[package]]
name = "foo"
version = "1.0.0"
source = "git+https://host/foo?tag=release%2Fv1#aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
[[package]]
name = "foo"
version = "1.0.0"
source = "git+https://host/foo?branch=release%2Fv1#bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"
"#, alloc), "lock");
    let target = TargetDesc::new("aarch64-apple-darwin", [CfgAtom::flag("unix", alloc)], alloc);
    let mut roots = scratch(alloc);
    roots.push(LockId(0));
    let ask = Ask { roots, features: scratch(alloc), all_features: false, no_default_features: false, tests: false };
    let mut res = Resolution::new(&lock, &target, &target, &ask, Resolver::V2, alloc);
    assert!(matches!(select_child(&lock, LockId(0), &[LockId(1)], &app.deps[0].source, alloc), CachedLock::Missing));
    crate::must_ok(res.member(LockId(0), app), "app");
    assert!(matches!(res.pass(), Ok(Pass::Need(ids)) if ids.as_slice() == &[LockId(2)]));
}

#[test]
fn published_sibling_path_uses_the_locked_registry_source() {
    use blaze_manifest::layout::{Entry, Layout, Pass as LayoutPass};

    let alloc = blaze_own::testing::heap().alloc();
    let package = |manifest: &str| {
        let mut layout = crate::must_ok(Layout::new("", alloc), "package layout");
        crate::must_ok(layout.manifest("Cargo.toml", Some(manifest)), "manifest");
        layout.listing("", Some(&[Entry { name: "Cargo.toml", is_dir: false }, Entry { name: "src", is_dir: true }]));
        layout.listing("src", Some(&[Entry { name: "lib.rs", is_dir: false }]));
        layout.listing("src/bin", None);
        let LayoutPass::Done(units) = crate::must_ok(layout.pass(), "layout") else {
            panic!("incomplete single-library fixture");
        };
        Package::from_member(&units.members[0], alloc)
    };
    let serial = r#"[package]
name = "serial"
version = "0.4.0"
[dependencies]
serial-unix = { version = "=0.4.0", path = "../serial-unix" }
"#;
    let target = TargetDesc::new("aarch64-apple-darwin", [CfgAtom::flag("unix", alloc)], alloc);
    for local in [false, true] {
        let source = if local {
            ""
        } else {
            r#"source = "registry+https://github.com/rust-lang/crates.io-index"
checksum = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa""#
        };
        let text = crate::format_cap(alloc, format_args!(r#"version = 4
[[package]]
name = "serial"
version = "0.4.0"
{source}
dependencies = ["serial-unix"]
[[package]]
name = "serial-unix"
version = "0.4.0"
{source}
"#));
        let lock = crate::must_ok(Lock::read(text.as_bytes(), alloc), "lock");
        let parent = crate::must_some(lock.named("serial").next(), "serial");
        let child = crate::must_some(lock.named("serial-unix").next(), "serial-unix");
        let mut roots = scratch(alloc);
        roots.push(parent);
        let ask = Ask { roots, features: scratch(alloc), all_features: false, no_default_features: false, tests: false };
        let mut res = Resolution::new(&lock, &target, &target, &ask, Resolver::V2, alloc);
        if local {
            crate::must_ok(res.member(parent, package(serial)), "local serial");
            assert!(matches!(res.pass(), Err(UnitError::PathOutsideAnchor { path, .. }) if path.as_str() == "../serial-unix"));
        } else {
            crate::must_ok(res.package(parent, Some(package(serial))), "published serial");
            assert!(matches!(res.pass(), Ok(Pass::Need(ids)) if ids.as_slice() == &[child]));
            let unix = package("[package]\nname = \"serial-unix\"\nversion = \"0.4.0\"\n");
            crate::must_ok(res.package(child, Some(unix)), "published serial-unix");
            assert!(matches!(res.pass(), Ok(Pass::Done(graph)) if graph.units.len() == 2));
        }
    }
}
