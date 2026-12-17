//! From a lock to what to fetch (sans-IO): each registry crate with the SHA-256 the lock
//! states, each git commit once, and every package that cannot be fetched and verified named
//! with why.
//!
//! What becomes part of a URL is checked here, whatever the lock's reader allowed: a crate's
//! name is `[A-Za-z0-9_-]{1,64}`, a version `[0-9A-Za-z.+-]{1,64}`, a git repository an
//! `https://` URL of `[A-Za-z0-9._~/:-]` with no `..`, no credentials and no query. A commit is
//! 40 lowercase hex digits.

#![blaze::sans_io]

use blaze_ids::{ContentId, Hasher, git_oid::Oid};
use blaze_manifest::lock::{Checksum, Lock, LockId, LockPackage, LockSource};
use blaze_own::{
    Alloc, AllocFailure, BTreeMap, BTreeSet, Brand, BrandedAlloc, DropWith, FixedString, LinearGuard,
    String, Vec, cap,
};
use blaze_text::{Put, PutDisplay as _, Show, Writes as _};

/// The record key's domain of a registry crate's files. A change to the record's form
/// ([`crate::pack`]) or to what is stripped is a new domain.
pub const CRATE_DOMAIN: &str = "blaze-fetch: a registry crate's files, pack v4";
/// The record key's domain of a git commit's files.
pub const GIT_DOMAIN: &str = "blaze-fetch: a git commit's files, pack v4";

/// One thing to fetch.
#[derive(Clone, Debug)]
pub enum Unit<'l, 'a> {
    /// A crate of crates.io: `name-version.crate`, whose SHA-256 the lock states.
    Crate { package: LockId, name: &'l str, version: String<Alloc<'a>>, sha256: [u8; 32] },
    /// One commit of a repository, the packages of the lock it holds counted.
    Git { repo: &'l str, commit: Oid, packages: u32 },
}

impl Unit<'_, '_> {
    /// The record's key: the archive's identity and the form it is unpacked into, from the
    /// lock's text alone, before any work (rule 65).
    pub fn key(&self) -> ContentId {
        self.source().key()
    }

    /// What the unit's record holds the sources of.
    pub fn source(&self) -> SourceId<'_> {
        match self {
            Unit::Crate { name, version, sha256, .. } => SourceId::Crate { name, version: version.as_str(), sha256: *sha256 },
            Unit::Git { commit, .. } => SourceId::Git { commit: *commit },
        }
    }
}

/// A package's sources as the lock pins them: what a stored record is found by
/// ([`SourceId::key`]) and checked against when it is opened
/// ([`crate::PackView::open_source`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SourceId<'k> {
    /// A crates.io crate: its name, version and the `.crate`'s SHA-256 the lock states.
    Crate { name: &'k str, version: &'k str, sha256: [u8; 32] },
    /// A git commit (every package of the lock in it shares one record).
    Git { commit: Oid },
}

impl SourceId<'_> {
    /// The key of the record holding these sources, from the lock's text alone.
    pub fn key(&self) -> ContentId {
        match self {
            SourceId::Crate { name, version, sha256 } => {
                Hasher::new(CRATE_DOMAIN).part(name.as_bytes()).part(version.as_bytes()).part(sha256).finish()
            }
            SourceId::Git { commit } => Hasher::new(GIT_DOMAIN).part(&commit.0).finish(),
        }
    }
}

impl Show for Unit<'_, '_> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Unit::Crate { name, version, .. } => {
                out.str("crate ").str(name).str(" ").str(version);
            }
            Unit::Git { repo, commit, .. } => {
                out.str("git ").str(repo).str(" at ").put_display(commit);
            }
        }
    }
}

/// A package that is not fetched, and why: each is named, none trusted silently.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Skip<'l> {
    /// A registry package the lock gives no checksum for.
    NoChecksum { name: &'l str },
    /// A package of another registry than crates.io: its index is not read (no credentials
    /// exist here, and none are looked for).
    OtherRegistry { name: &'l str, index: &'l str },
    /// A git source whose URL is not `https://` (an `ssh://`, `http://` or `file://` one).
    GitNotHttps { name: &'l str, repo: &'l str },
}

impl Show for Skip<'_> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Skip::NoChecksum { name } => out.str(name).str(": the lock states no checksum, so nothing could verify it"),
            Skip::OtherRegistry { name, index } => out.str(name).str(": of another registry (").str(index).str("), not read"),
            Skip::GitNotHttps { name, repo } => out.str(name).str(": git source ").str(repo).str(" is not https"),
        };
    }
}

/// A lock whose text cannot be made into a URL or a key.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PlanRefused<'l> {
    Alloc(AllocFailure),
    PackageIndex { line: u32, name: &'l str, cause: core::num::TryFromIntError },
    Name { line: u32, name: &'l str },
    Version { line: u32, name: &'l str },
    Checksum { line: u32, name: &'l str },
    Repo { line: u32, name: &'l str },
    Commit { line: u32, name: &'l str },
}

impl Show for PlanRefused<'_> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        let (line, name, what) = match *self {
            PlanRefused::Alloc(cause) => {
                out.put_display(&cause);
                return;
            }
            PlanRefused::PackageIndex { line, name, .. } => (line, name, "a package index beyond 32 bits"),
            PlanRefused::Name { line, name } => (line, name, "a crate name that is not [A-Za-z0-9_-]{1,64}"),
            PlanRefused::Version { line, name } => (line, name, "a version that is not [0-9A-Za-z.+-]{1,64}"),
            PlanRefused::Checksum { line, name } => (line, name, "a checksum that is not 64 lowercase hex digits"),
            PlanRefused::Repo { line, name } => (line, name, "a git repository URL with an invalid host, port, path or character"),
            PlanRefused::Commit { line, name } => (line, name, "a git commit that is not 40 lowercase hex digits"),
        };
        out.str("Cargo.lock line ").int(line).str(", package ").str(name).str(": ").str(what);
    }
}

/// What to fetch for a lock.
pub struct Plan<'l, 'a> {
    pub units: Vec<Unit<'l, 'a>, Alloc<'a>>,
    pub skipped: Vec<Skip<'l>, Alloc<'a>>,
    /// Packages of the lock, and of them workspace members and path dependencies.
    pub packages: u32,
    pub paths: u32,
}

/// A [`Plan`] paired with the sparse registry index URL for each planned unit (`None` for
/// default `crates.io` or git units, `Some(index_url)` for a configured private/alternate sparse
/// registry).
pub struct PlannedWithRegistries<'l, 'a, 'id> {
    pub plan: Plan<'l, 'a>,
    /// Parallel to `plan.units`: `Some(index_url)` for crates belonging to a configured sparse
    /// registry in `allowed_sparse_registries`.
    pub unit_registries: cap::Vec<Option<&'l str>>,
    _registry_brand: Brand<'id>,
}

impl<'id, 'mem> DropWith<&BrandedAlloc<'id, Alloc<'mem>>> for PlannedWithRegistries<'_, '_, 'id> {
    fn drop_with(self, alloc: &BrandedAlloc<'id, Alloc<'mem>>) {
        self.unit_registries.drop_with(*alloc.alloc());
    }
}

/// The plan of `lock`, allowing packages from `crates.io` and git `https://` sources.
pub fn plan<'l, 'a>(lock: &'l Lock<'_>, alloc: Alloc<'a>) -> Result<Plan<'l, 'a>, PlanRefused<'l>> {
    BrandedAlloc::scope(alloc, |reg_alloc| {
        let PlannedWithRegistries { plan, unit_registries, .. } = plan_with_registries(lock, &[], alloc, reg_alloc)?;
        unit_registries.drop_with(alloc);
        Ok(plan)
    })
}

/// The plan of `lock`, additionally planning packages from configured sparse registries whose
/// index URL appears in `allowed_sparse_registries` (normalized without `sparse+` or trailing `/`).
///
/// Store keys (`Unit::key()`) depend strictly on `(name, version, sha256)` — never on credentials.
pub fn plan_with_registries<'l, 'a, 'id>(
    lock: &'l Lock<'_>,
    allowed_sparse_registries: &[&str],
    alloc: Alloc<'a>,
    reg_alloc: &BrandedAlloc<'id, Alloc<'_>>,
) -> Result<PlannedWithRegistries<'l, 'a, 'id>, PlanRefused<'l>> {
    // Every id, path count and per-commit multiplicity is bounded by this count.
    let packages = match lock.packages.last() {
        None => 0,
        Some(last) => u32::try_from(lock.packages.len()).map_err(|cause| PlanRefused::PackageIndex {
            line: last.line, name: last.name.as_str(), cause,
        })?,
    };
    let mut units = Vec::new_in(alloc);
    let mut skipped = Vec::new_in(alloc);
    let mut paths = 0u32;
    // Index inputs once. Unit order and the repository chosen for a shared commit
    // still follow the first occurrence in the lock, independent of index order.
    let mut git_units: BTreeMap<Oid, usize, Alloc<'a>> = BTreeMap::new_in(alloc);
    let mut registries: BTreeSet<&str, Alloc<'a>> = BTreeSet::new_in(alloc);
    for allowed in allowed_sparse_registries {
        registries.try_insert(normalize(allowed)).map_err(|e| PlanRefused::Alloc(e.why))?;
    }
    // Version strings belong to the plan even when the registry storage is separate.
    let plan_alloc = alloc;
    with alloc = *reg_alloc.alloc() {
        let mut unit_registries = LinearGuard::new(cap::Vec::new(), |v| v.drop_with(*reg_alloc.alloc()));
        for (at, package) in lock.packages.iter().enumerate() {
            let entry = VerifiedLockEntry::read(at, package, &registries, plan_alloc)?;
            let (unit, registry) = match entry {
                VerifiedLockEntry::Path => {
                    paths += 1;
                    continue;
                }
                VerifiedLockEntry::Skip(reason) => {
                    skipped.try_push(reason).map_err(|e| PlanRefused::Alloc(e.why))?;
                    continue;
                }
                VerifiedLockEntry::Crate { package, name, version, sha256, registry } => {
                    (Unit::Crate { package, name, version, sha256 }, registry)
                }
                VerifiedLockEntry::Git { repo, commit } => {
                    let index = *git_units.try_get_or_insert_with(&commit, |key| (*key, units.len()))
                        .map_err(|e| PlanRefused::Alloc(e.why))?;
                    if index != units.len() {
                        let Some(Unit::Git { packages, .. }) = units.get_mut(index) else {
                            return Err(PlanRefused::Commit { line: package.line, name: package.name.as_str() });
                        };
                        *packages += 1;
                        continue;
                    }
                    (Unit::Git { repo, commit, packages: 1 }, None)
                }
            };
            units.try_push(unit).map_err(|e| PlanRefused::Alloc(e.why))?;
            unit_registries.try_push(registry).map_err(|e| PlanRefused::Alloc(e.why))?;
        }
        Ok(PlannedWithRegistries {
            plan: Plan { units, skipped, packages, paths },
            unit_registries: LinearGuard::dismiss(unit_registries),
            _registry_brand: reg_alloc.brand(),
        })
    }
}

fn normalize(url: &str) -> &str {
    url.strip_prefix("sparse+").unwrap_or(url).trim_end_matches('/')
}

/// Only the fetchable cases carry URL components and decoded identities. Keep the
/// registry decision attached to the crate until both output columns are emitted.
enum VerifiedLockEntry<'l, 'a> {
    Path,
    Skip(Skip<'l>),
    Crate {
        package: LockId,
        name: &'l str,
        version: String<Alloc<'a>>,
        sha256: [u8; 32],
        registry: Option<&'l str>,
    },
    Git { repo: &'l str, commit: Oid },
}

impl<'l, 'a> VerifiedLockEntry<'l, 'a> {
    fn read(
        at: usize,
        package: &'l LockPackage<'_>,
        registries: &BTreeSet<&str, Alloc<'_>>,
        alloc: Alloc<'a>,
    ) -> Result<Self, PlanRefused<'l>> {
        let name = package.name.as_str();
        let line = package.line;
        match &package.source {
            LockSource::Path => Ok(Self::Path),
            LockSource::Registry { url, sparse } => {
                let registry = if package.source.is_crates_io() {
                    None
                } else if *sparse && registries.contains(normalize(url.as_str())) {
                    Some(url.as_str())
                } else {
                    return Ok(Self::Skip(Skip::OtherRegistry { name, index: url.as_str() }));
                };
                let hex = match &package.checksum {
                    Checksum::Sha256(hex) => hex.as_str(),
                    Checksum::Absent => return Ok(Self::Skip(Skip::NoChecksum { name })),
                };
                if !crate_name(name) {
                    return Err(PlanRefused::Name { line, name });
                }
                let mut buf = FixedString::<64>::new();
                buf.put_display(&package.version);
                let text = buf.text().map_err(|_| PlanRefused::Version { line, name })?;
                if !version_text(text) {
                    return Err(PlanRefused::Version { line, name });
                }
                let sha256 = hex32(hex.as_bytes()).ok_or(PlanRefused::Checksum { line, name })?;
                let index = u32::try_from(at).map_err(|cause| PlanRefused::PackageIndex { line, name, cause })?;
                let version = String::try_from_str_in(text, alloc).map_err(PlanRefused::Alloc)?;
                Ok(Self::Crate { package: LockId(index), name, version, sha256, registry })
            }
            LockSource::Git { url, commit, .. } => {
                let repo = url.as_str();
                if !repo.starts_with("https://") {
                    return Ok(Self::Skip(Skip::GitNotHttps { name, repo }));
                }
                if !repo_url(repo) {
                    return Err(PlanRefused::Repo { line, name });
                }
                let bytes = blaze_hex::decode_lower_array::<20>(commit.as_str().as_bytes())
                    .map_err(|_| PlanRefused::Commit { line, name })?;
                Ok(Self::Git { repo, commit: Oid(bytes) })
            }
        }
    }
}

fn crate_name(name: &str) -> bool {
    (1..=64).contains(&name.len()) && name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
}

fn version_text(version: &str) -> bool {
    (1..=64).contains(&version.len())
        && version.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'.' || b == b'+' || b == b'-')
}

/// An `https://` URL made only of unreserved characters, `/` and `:`, with no `..`, no
/// credentials (`@`), no query and no fragment: one that names a repository and nothing else.
pub fn repo_url(url: &str) -> bool {
    let Some(rest) = url.strip_prefix("https://") else { return false };
    if !(1..=512).contains(&rest.len())
        || rest.contains("..")
        || rest.contains("//")
        || !rest.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'~' | b'/' | b':' | b'-'))
    {
        return false;
    }
    // A colon is legal in a path, but in the authority it must introduce a port.
    let authority = rest.split_once('/').map_or(rest, |(host, _)| host);
    let host = match authority.split_once(':') {
        None => authority,
        Some((host, port)) => {
            if !port.bytes().all(|b| b.is_ascii_digit()) || !matches!(port.parse::<u16>(), Ok(1..=u16::MAX)) {
                return false;
            }
            host
        }
    };
    !host.is_empty() && !host.starts_with('.')
}

/// 64 lowercase hex digits as 32 bytes.
pub fn hex32(hex: &[u8]) -> Option<[u8; 32]> {
    match blaze_hex::decode_lower_array::<32>(hex) {
        Ok(bytes) => Some(bytes),
        Err(_) => None,
    }
}
