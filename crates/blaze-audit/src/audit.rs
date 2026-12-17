//! The whole audit of one workspace: its sources' pins, its locked packages against the
//! advisory database and the registry's yanked versions, under its settings, into one
//! [`Report`]. Pure: the driver reads the files, hashes the trees through [`Trees`] and the
//! index through [`Index`], and reads the clock once, for `today`.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use alloc::{borrow::ToOwned, format, string::String, string::ToString};
use alloc::alloc::Global;
use blaze_own::{Alloc, DropWith, LinearGuard, cap::{Vec as CapVec, VecDeque}};

use blaze_fetch::Digest;
use blaze_manifest::lock::{Checksum, Lock, LockPackage as Package, LockSource as Source};

use crate::advisory::{Database, Informational};
use crate::date::Date;
use crate::pins::SourcePins;
use crate::policy::{Settings, Severity, judged};
use crate::report::{DatabaseFacts, Finding, PinnedFacts, Report};
use crate::source::{OutsidePath, PinRefused, Pinned, Trees, check_packages, ordered_packages, package_order};
use crate::version::{affected, fix};
use crate::yanked::{Yanked, inspect};
use crate::{NOTICE, STALE_ACCEPTANCE, UNMAINTAINED, UNSOUND, VULNERABLE, WEAK_SOURCE_PIN, YANKED};

/// The registries RustSec's advisories are of: crates.io, by either of its index urls.
pub const CRATES_IO: [&str; 2] = ["registry+https://github.com/rust-lang/crates.io-index", "sparse+https://index.crates.io/"];

/// The index files blaze has.
pub trait Index {
    /// Write the index file into the cleared buffer. Return false when it is absent.
    fn file(&mut self, registry: &str, package: &str, into: &mut CapVec<u8>) -> bool using alloc: Alloc<'_>;
}

/// The advisory database, as the driver found it.
pub enum DatabaseInput<'a> {
    /// No database is set: why, and how to set one.
    Unset(String),
    /// The database's tree is not what `blaze.lock` pins, or is not pinned: it is not read.
    Refused(PinRefusedDatabase),
    /// Parsed from the same immutable bytes used to compute `tree`. The driver
    /// must retain those bytes across verification instead of reopening paths.
    Read { path: String, tree: Digest, database: &'a Database },
}

/// Why the database was not read.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct PinRefusedDatabase {
    pub path: String,
    pub said: String,
}

/// Whether the advisory database at `path`, whose tree is `found`, is the one `blaze.lock`
/// pins; the driver checks this before it parses one advisory.
pub fn verify_database(pins: &SourcePins, path: &str, found: &Digest) -> Result<(), PinRefusedDatabase> {
    let refused = |said: String| PinRefusedDatabase { path: path.to_owned(), said };
    match &pins.advisories {
        None => Err(refused(format!(
            "the advisory database at `{path}` is not pinned in `blaze.lock` (rule `{WEAK_SOURCE_PIN}`): its tree is \
             {found}; run `blaze audit pin` to record it, and review the diff"
        ))),
        Some(pin) if !crate::ct_eq_digest(&pin.tree, found) => Err(refused(format!(
            "the advisory database at `{path}` has the tree {found}, not the {} `blaze.lock` pins (rule \
             `{WEAK_SOURCE_PIN}`): it changed since it was pinned; pin it again with `blaze audit pin` once the \
             change is known",
            pin.tree
        ))),
        Some(_) => Ok(()),
    }
}

/// What the audit reads.
pub struct Input<'a> {
    /// Read by the one lock reader (`blaze_manifest::lock`, rule 30).
    pub lock: &'a Lock<'a>,
    /// The workspace's members, by package name: where chains start. Empty: every package
    /// with no source.
    pub members: &'a [String],
    pub outside: &'a [OutsidePath],
    pub pins: &'a SourcePins,
    pub settings: &'a Settings,
    pub database: DatabaseInput<'a>,
    pub trees: &'a mut dyn Trees,
    /// `None` when blaze has no registry index here.
    pub index: Option<&'a mut dyn Index>,
    pub today: Date,
}

/// `name version`, as a chain names a package.
fn named(package: &Package) -> String {
    format!("{} {}", package.name, package.version)
}

/// The shortest chain from a member to each package: for each, its parent on that chain.
/// Breadth first from the members in name order over dependencies in (name, version,
/// source) order, so the chain does not depend on the order of the lock's packages.
fn parents<'a>(
    lock: &Lock<'a>,
    packages: &[(usize, &Package<'a>)],
    members: &[String],
    not_checked: &mut CapVec<String>,
) -> CapVec<Option<usize>> using alloc: Alloc<'_> {
    let mut parent = crate::scratch(alloc);
    parent.resize(lock.packages.len(), None);
    let mut seen = crate::scratch(alloc);
    seen.resize(lock.packages.len(), false);
    let mut queue = LinearGuard::new(VecDeque::new(), |q: VecDeque<_>| q.drop_with(alloc));
    for &(at, it) in packages {
        if it.source == Source::Path && (members.is_empty() || members.iter().any(|m| m.as_str() == it.name.as_str())) {
            if let Some(marked) = seen.get_mut(at) {
                *marked = true;
                queue.push_back((at, it));
            }
        }
    }
    let mut children = crate::scratch(alloc);
    // Bounded: each package enters the queue once.
    while let Some((at, package)) = queue.pop_front() {
        for dep in package.deps.iter() {
            let dep = dep.index();
            let (Some(child), Some(marked), Some(slot)) =
                (lock.packages.get(dep), seen.get_mut(dep), parent.get_mut(dep))
            else {
                not_checked.push(format!("dependency chain: {} refers to absent lock package {dep}", named(package)));
                continue;
            };
            if !*marked {
                *marked = true;
                *slot = Some(at);
                children.push((dep, child));
            }
        }
        children.sort_by(|(_, a), (_, b)| package_order(a, b));
        queue.extend(children.iter().copied());
        children.clear();
    }
    LinearGuard::dismiss(parent)
}

fn chain(lock: &Lock<'_>, parent: &[Option<usize>], at: usize, out: &mut CapVec<String>) using alloc: Alloc<'_> {
    let mut here = Some(at);
    // Bounded: a parent is set once, from a package already seen, so the chain has no cycle
    // and at most one step a package.
    while let Some(it) = here {
        if out.len() >= lock.packages.len() {
            break;
        }
        let Some(package) = lock.packages.get(it) else { break };
        out.push(named(package));
        here = parent.get(it).copied().flatten();
    }
    out.reverse();
}

/// The audit.
pub fn audit(input: Input<'_>) -> Report using alloc: Alloc<'_> {
    let Input { lock, members, outside, pins, settings, database, trees, index, today } = input;
    let mut findings = LinearGuard::new(CapVec::new(), |v: CapVec<Finding>| v.drop_with_alloc_elems(alloc));
    let mut not_checked = crate::scratch(alloc);
    let packages = LinearGuard::new(ordered_packages(lock), |v: CapVec<_>| v.drop_with(alloc));
    let parent = LinearGuard::new(
        parents(lock, &packages, members, &mut not_checked),
        |v: CapVec<_>| v.drop_with(alloc),
    );
    let mut pinned_facts = crate::scratch(alloc);
    // The locked package a refusal is about: the least version of that name from that source,
    // so it does not depend on the order of the lock's packages.
    let find = |why: &PinRefused| {
        let from = |it: &Package<'_>| match why {
            PinRefused::Missing { url, commit, .. }
            | PinRefused::Mismatch { url, commit, .. }
            | PinRefused::Tree { url, commit, .. }
            | PinRefused::NoCommit { url, commit, .. } => match &it.source {
                Source::Git { url: u, commit: c, .. } => u.as_str() == url.as_str() && c.as_str() == commit.as_str(),
                Source::Registry { .. } | Source::Path => false,
            },
            PinRefused::NoChecksum { version, registry, .. } => match &it.source {
                Source::Registry { .. } => {
                    it.source_text.as_str() == registry.as_str() && &it.version.to_string() == version
                }
                Source::Git { .. } | Source::Path => false,
            },
            PinRefused::OutsidePath { .. } => false,
        };
        let start = packages.partition_point(|(_, it)| it.name.as_str() < why.package());
        packages.get(start..)?.iter().copied()
            .take_while(|(_, it)| it.name.as_str() == why.package())
            .find(|(_, it)| from(it))
    };

    // Sources.
    let (refused, pinned) = check_packages(&packages, outside, pins, settings, trees);
    let refused = LinearGuard::new(refused, |v: CapVec<_>| v.drop_with(alloc));
    let mut pinned = LinearGuard::new(pinned, |v: CapVec<_>| v.drop_with(alloc));
    for why in refused.iter() {
        let at = find(why);
        let version = at.map(|(_, it)| it.version.to_string()).unwrap_or_default();
        let mut finding = Finding::new(Severity::Error, why.rule(), why.package(), &version, why.to_string());
        finding.title = match why {
            PinRefused::Missing { .. } => "a git source pinned by its commit alone".to_owned(),
            PinRefused::Mismatch { .. } => "a git tree that is not its pin".to_owned(),
            PinRefused::Tree { .. } => "a git tree that has no digest".to_owned(),
            PinRefused::NoCommit { .. } => "a git source without a whole commit".to_owned(),
            PinRefused::NoChecksum { .. } => "a registry package without a checksum".to_owned(),
            PinRefused::OutsidePath { .. } => "a path dependency outside the workspace".to_owned(),
        };
        if let Some((at, _)) = at {
            chain(lock, &parent, at, &mut finding.chain);
        }
        findings.reserve(1);
        findings.push(LinearGuard::dismiss(finding));
    }
    pinned.reverse();
    while let Some(pin) = pinned.pop() {
        pinned_facts.push(match pin {
            Pinned::Git { package, url, commit, tree, verified } => {
                PinnedFacts { package, source: format!("git {url}#{commit}"), pin: tree.to_string(), verified }
            }
            Pinned::AllowedPath { package, path } => {
                PinnedFacts { package, source: path, pin: "allow-unpinned-paths".to_owned(), verified: false }
            }
        });
    }
    let unverified = pinned_facts.iter().filter(|it| it.source.starts_with("git ") && !it.verified).count();
    if unverified > 0 {
        not_checked.push(format!(
            "the trees of {unverified} pinned git sources, which are not on disk yet: the build verifies each when it fetches it"
        ));
    }

    // Advisories.
    let mut used = crate::scratch::<&str>(alloc);
    // A public input can be paired with pins from another snapshot.
    let database = match database {
        DatabaseInput::Read { path, tree, database } => match verify_database(pins, &path, &tree) {
            Ok(()) => DatabaseInput::Read { path, tree, database },
            Err(why) => DatabaseInput::Refused(why),
        },
        other @ (DatabaseInput::Unset(_) | DatabaseInput::Refused(_)) => other,
    };
    let facts = match database {
        DatabaseInput::Unset(why) => {
            not_checked.push(format!("advisories: {why}"));
            None
        }
        DatabaseInput::Refused(why) => {
            let mut finding = Finding::new(Severity::Error, WEAK_SOURCE_PIN, "advisory database", "", why.said);
            finding.title = "an advisory database that is not its pin".to_owned();
            findings.reserve(1);
            findings.push(LinearGuard::dismiss(finding));
            not_checked.push(format!("advisories: the database at `{}` was not read, as it is not its pin", why.path));
            None
        }
        DatabaseInput::Read { path, tree, database } => {
            let mut elsewhere = 0usize;
            for &(at, package) in packages.iter() {
                if !package.source.is_crates_io() {
                    elsewhere += usize::from(!database.of(&package.name).is_empty() && package.source != Source::Path);
                    continue;
                }
                // The advisories' ranges are in `Global`: the lock's version, copied there.
                let locked = package.version.clone_in(Global);
                for advisory in database.of(&package.name) {
                    if !affected(&advisory.patched_reqs, &advisory.unaffected_reqs, &locked) {
                        continue;
                    }
                    let (rule, base) = match advisory.informational {
                        None => (VULNERABLE, Severity::Error),
                        Some(Informational::Unsound) => (UNSOUND, Severity::Error),
                        Some(Informational::Unmaintained) => (UNMAINTAINED, Severity::Warning),
                        Some(Informational::Notice) => (NOTICE, Severity::Warning),
                    };
                    let accept = settings.accepted(&advisory.id);
                    if accept.is_some() {
                        used.push(&advisory.id);
                    }
                    let (severity, expired) = judged(base, accept, today);
                    let version = package.version.to_string();
                    let mut said = match advisory.informational {
                        None => format!("`{} {version}` is vulnerable: {}", package.name, advisory.title),
                        Some(Informational::Unsound) => format!("`{} {version}` is unsound: {}", package.name, advisory.title),
                        Some(Informational::Unmaintained) => format!("`{}` is unmaintained: {}", package.name, advisory.title),
                        Some(Informational::Notice) => format!("`{}` has a notice: {}", package.name, advisory.title),
                    };
                    if !advisory.arch.is_empty() || !advisory.os.is_empty() {
                        said.push_str(&format!(
                            " (only on arch {} / os {}; the build's targets were not checked)",
                            if advisory.arch.is_empty() { "any".to_owned() } else { advisory.arch.join(", ") },
                            if advisory.os.is_empty() { "any".to_owned() } else { advisory.os.join(", ") },
                        ));
                    }
                    let mut finding = Finding::new(severity, rule, &package.name, &version, said);
                    finding.advisory = Some(advisory.id.clone());
                    finding.title = advisory.title.clone();
                    chain(lock, &parent, at, &mut finding.chain);
                    if let Some((fixed, compatible)) = fix(&advisory.patched_reqs, &locked) {
                        finding.compatible = compatible;
                        if compatible {
                            finding.change = Some(if let [member, _] = finding.chain.as_slice() {
                                format!(
                                    "in the manifest of `{member}`, `{} = \"{fixed}\"`",
                                    package.name
                                )
                            } else {
                                format!(
                                    "only `Cargo.lock` moves: `{}` {version} → {fixed}, a compatible release; lock again",
                                    package.name
                                )
                            });
                        }
                        finding.fix = Some(fixed.to_string());
                    }
                    finding.functions.extend_from_iter(advisory.functions.iter().map(|(path, _)| path.clone()));
                    finding.url = advisory.url.clone();
                    finding.aliases.extend_from_iter(advisory.aliases.iter().cloned());
                    finding.cvss = advisory.cvss.clone();
                    finding.date = Some(advisory.date.to_string());
                    finding.accepted = accept.cloned();
                    finding.expired = expired.map(|it| it.to_string());
                    findings.reserve(1);
                    findings.push(LinearGuard::dismiss(finding));
                }
            }
            if elsewhere > 0 {
                not_checked.push(format!(
                    "advisories of {elsewhere} packages from git or another registry that share a name with an advised crates.io crate: RustSec's advisories are of crates.io's"
                ));
            }
            let newest = database.newest;
            Some(DatabaseFacts {
                path,
                tree: tree.to_string(),
                advisories: database.advisories.len(),
                withdrawn: database.withdrawn.len(),
                newest: newest.map(|it| it.to_string()),
                age_days: newest.map(|it| today.ordinal() - it.ordinal()),
            })
        }
    };
    used.sort();
    used.dedup();
    for accept in settings.accept.iter() {
        if used.binary_search(&accept.id.as_str()).is_err() && facts.is_some() {
            let mut finding = Finding::new(
                Severity::Warning,
                STALE_ACCEPTANCE,
                "",
                "",
                format!(
                    "`accept` has `{}` (until {}), which matches no locked package: remove it from `[workspace.metadata.blaze.audit]`",
                    accept.id, accept.until
                ),
            );
            finding.advisory = Some(accept.id.clone());
            finding.accepted = Some(accept.clone());
            findings.reserve(1);
            findings.push(LinearGuard::dismiss(finding));
        }
    }

    // Yanked versions.
    match index {
        None => not_checked.push("yanked versions: no index".to_owned()),
        Some(index) => {
            let mut missing = 0usize;
            let mut bytes = crate::scratch(alloc);
            let mut first_why = None;
            for &(at, package) in packages.iter() {
                let Source::Registry { .. } = &package.source else {
                    continue;
                };
                // The registry as `Cargo.lock` names it: its `source`, prefix and all.
                let url = package.source_text.as_str();
                if let Err(why) = blaze_fetch::index::request::check_name(package.name.as_str()) {
                    missing += 1;
                    first_why.get_or_insert_with(|| format!("invalid registry index name: {why:?}"));
                    continue;
                }
                let mut mismatch = false;
                bytes.clear();
                let said = if index.file(url, &package.name, &mut bytes) {
                    inspect(&package.name, &package.version.clone_in(Global), &bytes, |sum| {
                        if let Checksum::Sha256(locked) = &package.checksum {
                            mismatch |= !sum.is_some_and(|text| locked.as_str().eq_ignore_ascii_case(text));
                        }
                    })
                } else {
                    Yanked::NotChecked("blaze has no index file of it".to_owned())
                };
                if mismatch {
                    let version = package.version.to_string();
                    let mut finding = Finding::new(
                        Severity::Error, WEAK_SOURCE_PIN, &package.name, &version,
                        format!("SHA-256 for `{} {version}` in Cargo.lock disagrees with the index of `{url}`", package.name),
                    );
                    finding.title = "registry checksum mismatch".to_owned();
                    chain(lock, &parent, at, &mut finding.chain);
                    findings.reserve(1);
                    findings.push(LinearGuard::dismiss(finding));
                }
                match said {
                    Yanked::No => {}
                    Yanked::Yes => {
                        let version = package.version.to_string();
                        let mut finding = Finding::new(
                            Severity::Error,
                            YANKED,
                            &package.name,
                            &version,
                            format!(
                                "`{} {version}` is yanked from `{url}`: lock again to move off it",
                                package.name
                            ),
                        );
                        finding.title = "a yanked version".to_owned();
                        chain(lock, &parent, at, &mut finding.chain);
                        findings.reserve(1);
                        findings.push(LinearGuard::dismiss(finding));
                    }
                    Yanked::NotChecked(why) => {
                        missing += 1;
                        first_why.get_or_insert_with(|| format!("`{} {}`: {why}", package.name, package.version));
                    }
                }
            }
            if let Some(first) = first_why {
                not_checked.push(format!("yanked versions of {missing} registry packages, the first {first}"));
            }
        }
    }
    not_checked.push("reachability: whether the build reaches an advisory's affected functions".to_owned());
    Report::new(
        today.to_string(), lock.packages.len(), facts,
        LinearGuard::dismiss(not_checked),
        LinearGuard::dismiss(pinned_facts),
        LinearGuard::dismiss(findings),
    )
}
