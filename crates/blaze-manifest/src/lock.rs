//! `Cargo.lock`, read sans-IO: the one reader of it (moved here from blaze-audit's
//! `cargo_lock.rs`, rule 30). Each package's name, version, source, checksum and the packages it
//! depends on, by index; the file's format version.
//!
//! `Cargo.lock` is a file blaze did not write, so its size is bounded before it is decoded, its
//! package count before the packages are read, and every dependency entry must name exactly one
//! package of the file. Package refusals name the package or selector and the offending line
//! (rule 19). Every owner is in the allocator the caller passes.
//!
//! What the formats say (cargo's `src/cargo/core/resolver/encode.rs`, the lock's documented
//! shape): `version = 3` or `4` at the top (none: format 1 or 2); a `[[package]]` per package
//! with `name`, `version`, `source` (none for a workspace member or a path dependency),
//! `checksum` (a registry package's sha256, hex; formats 1 and 2 accept them in `[metadata]` as
//! `"checksum NAME VERSION (SOURCE)" = "HEX"`), and `dependencies`, each `NAME`, or
//! `NAME VERSION` where the name alone is ambiguous, or `NAME VERSION (SOURCE)` where that is
//! too. Format 4 escapes a git reference's query. Decode it for manifest matching but keep
//! the original source text for exact lock selectors.
//!
//! `[patch]` and `[replace]` need no reading of their own: the lock already holds the package a
//! patch chose, under the source it came from, and the dependency entries name it.

use core::fmt;

use blaze_own::cap::Vec as CapVec;
use blaze_own::{Alloc, AllocFailure, DropWith, String, Vec, replace_linear};
use blaze_semver::Version;
use blaze_toml::{Document, Limits};

/// Text in the caller's allocator.
pub type Text<'a> = String<Alloc<'a>>;

/// The largest `Cargo.lock` read: 64 MiB. The largest real ones (thousands of packages) are a
/// few MiB; past this is a file no workspace has, refused before TOML decodes it.
pub const MOST_LOCK_BYTES: usize = 64 << 20;

/// The most packages a lock may hold: 2^17, an order past any real workspace's graph.
pub const MOST_PACKAGES: usize = 1 << 17;

/// A package of the lock: its index in [`Lock::packages`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct LockId(pub u32);

impl LockId {
    pub fn index(self) -> usize {
        usize::try_from(self.0).unwrap_or(usize::MAX)
    }
}

/// The lock's format: the top-level `version`, or `None` when none is written (1 or 2).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LockFormat(pub Option<u32>);

/// A registry package's checksum, or its absence named: a registry package with none is never
/// trusted silently; the caller decides (a fetch refuses it).
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Checksum<'a> {
    /// The sha256 of the `.crate` file, as written (64 lowercase hex digits).
    Sha256(Text<'a>),
    /// None written.
    Absent,
}

/// A git source's reference, as the query of its URL says.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum GitReference<'a> {
    DefaultBranch,
    Branch(Text<'a>),
    Tag(Text<'a>),
    Rev(Text<'a>),
}

/// Where a locked package comes from.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum LockSource<'a> {
    /// No `source`: a workspace member or a path dependency.
    Path,
    /// `registry+URL` (a git index) or `sparse+URL`: `url` without the prefix. crates.io is
    /// [`LockSource::is_crates_io`]; any other URL is an alternate registry, named by it.
    Registry { url: Text<'a>, sparse: bool },
    /// `git+URL?QUERY#COMMIT`: `url` without its query and fragment, the reference the query
    /// names, and the exact commit.
    Git { url: Text<'a>, reference: GitReference<'a>, commit: Text<'a> },
}

/// crates.io's index, as a git index and as a sparse one.
pub const CRATES_IO_GIT: &str = "https://github.com/rust-lang/crates.io-index";
pub const CRATES_IO_SPARSE: &str = "https://index.crates.io/";

impl LockSource<'_> {
    pub fn is_crates_io(&self) -> bool {
        match self {
            LockSource::Registry { url, .. } => {
                let index = url.as_str().trim_end_matches('/');
                index == CRATES_IO_GIT || index == CRATES_IO_SPARSE.trim_end_matches('/')
            }
            LockSource::Path | LockSource::Git { .. } => false,
        }
    }
}

/// One `[[package]]`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct LockPackage<'a> {
    pub name: Text<'a>,
    pub version: Version<Alloc<'a>>,
    pub source: LockSource<'a>,
    /// The source as written (`registry+https://..`), empty for [`LockSource::Path`]: what a
    /// dependency entry's `(SOURCE)` is compared with.
    pub source_text: Text<'a>,
    /// [`Checksum::Absent`] for a path or git package, where none is written.
    pub checksum: Checksum<'a>,
    /// What it depends on, sorted by index, each once.
    pub deps: Vec<LockId, Alloc<'a>>,
    /// The 1-based line of its `[[package]]`.
    pub line: u32,
}

/// A whole `Cargo.lock`.
pub struct Lock<'a> {
    pub format: LockFormat,
    /// In the file's order (cargo writes them sorted by name, version and source).
    pub packages: Vec<LockPackage<'a>, Alloc<'a>>,
    index: LockIndex<'a>,
}

// Own both columns from the first reservation through all validation exits.
// The public packages vector can be moved or replaced independently.
struct LockIndex<'a> {
    alloc: Alloc<'a>,
    /// Every package's id sorted by name, for [`Lock::named`].
    by_name: CapVec<LockId>,
    /// Sorted by name, exact version spelling, source without git commit, then full source.
    /// Each legal selector is a prefix of this key, including git selectors without a commit.
    by_entry: CapVec<EntryKey<'a>>,
}

impl Drop for LockIndex<'_> {
    fn drop(&mut self) {
        replace_linear(&mut self.by_name, CapVec::new()).drop_with(self.alloc);
        replace_linear(&mut self.by_entry, CapVec::new()).drop_with(self.alloc);
    }
}

struct EntryKey<'a> {
    id: LockId,
    spelling: Text<'a>,
    /// Find the git fragment once. Short selectors must never rescan a long locked URL.
    source_base_len: usize,
}

impl EntryKey<'_> {
    fn source<'s>(&self, packages: &'s [LockPackage<'_>]) -> Option<(&'s str, &'s str)> {
        let full = packages.get(self.id.index())?.source_text.as_str();
        Some((full.get(..self.source_base_len)?, full))
    }
}

enum EntryMatch {
    None,
    One(LockId),
    Ambiguous,
}

/// Why a `Cargo.lock` was not read: each names the package and its line, or the place.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum LockRefused<'a> {
    TooBig { bytes: usize },
    TooMany { packages: usize },
    NotUtf8 { at: usize },
    NotToml(blaze_toml::Error),
    /// A package or metadata entry at `line` (named `package`, empty when it has no name) is malformed: `why`
    /// says how, `value` the text that was refused (empty when none).
    Bad { line: u32, package: Text<'a>, why: &'static str, value: Text<'a> },
    /// The package at `line` depends on `dep`, which names no package of the lock, or more
    /// than one.
    Dangling { line: u32, package: Text<'a>, dep: Text<'a> },
}

impl fmt::Display for LockRefused<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LockRefused::TooBig { bytes } => {
                write!(f, "Cargo.lock is {bytes} bytes, more than the {MOST_LOCK_BYTES} a lock may be")
            }
            LockRefused::TooMany { packages } => {
                write!(f, "Cargo.lock has {packages} packages, more than the {MOST_PACKAGES} a lock may")
            }
            LockRefused::NotUtf8 { at } => write!(f, "Cargo.lock is not UTF-8 at byte {at}"),
            LockRefused::NotToml(error) => write!(f, "Cargo.lock is not TOML: {error}"),
            LockRefused::Bad { line, package, why, value } => {
                write!(f, "Cargo.lock line {line}: package `{package}` {why}")?;
                match value.is_empty() {
                    true => Ok(()),
                    false => write!(f, ": `{value}`"),
                }
            }
            LockRefused::Dangling { line, package, dep } => write!(
                f,
                "Cargo.lock line {line}: package `{package}` depends on `{dep}`, which names no one package of the lock"
            ),
        }
    }
}

impl core::error::Error for LockRefused<'_> {}

impl<'a> Lock<'a> {
    /// `bytes` read as a `Cargo.lock`, every owner in `alloc`.
    pub fn read(bytes: &[u8], alloc: Alloc<'a>) -> Result<Lock<'a>, LockRefused<'a>> {
        if bytes.len() > MOST_LOCK_BYTES {
            return Err(LockRefused::TooBig { bytes: bytes.len() });
        }
        let text = match core::str::from_utf8(bytes) {
            Ok(text) => text,
            Err(error) => return Err(LockRefused::NotUtf8 { at: error.valid_up_to() }),
        };
        Document::with_parsed(text, Limits::CARGO, alloc, |doc| {
            let root = doc.root();
            let format = match root.get("version") {
                None => LockFormat(None),
                Some(item) => match item.as_integer().map(u32::try_from) {
                    Some(Ok(v @ 1..=4)) => LockFormat(Some(v)),
                    Some(Ok(_)) | Some(Err(_)) | None => return Err(bad(item.line_col().0, "", "expected lock version 1 through 4", "", alloc)),
                },
            };
            let listed = root.get("package");
            let count = listed.map_or(0, |it| it.len());
            if count > MOST_PACKAGES {
                return Err(LockRefused::TooMany { packages: count });
            }
            let text_in = |s: &str| String::from_str_in(s, alloc);
            // Consumers use a checksum in place of hashing path files or pinning a git commit.
            let checksum_for = |source: &LockSource<'_>, sum: &str, line: usize, name: &str| {
                if !matches!(source, LockSource::Registry { .. }) {
                    return Err(bad(line, name, "has a checksum on a non-registry package", sum, alloc));
                }
                if sum.len() != 64 || !sum.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
                    return Err(bad(line, name, "has an invalid SHA-256 checksum", sum, alloc));
                }
                Ok(Checksum::Sha256(text_in(sum)))
            };
            let mut packages: Vec<LockPackage<'a>, Alloc<'a>> = Vec::new_in(alloc);
            let mut index = LockIndex { alloc, by_name: CapVec::new(), by_entry: CapVec::new() };
            let allocation = |error| {
                let why = match error {
                    AllocFailure::CapacityOverflow { .. } => "package table capacity overflow",
                    AllocFailure::Refused { .. } => "package table allocation refused",
                };
                bad(1, "", why, "", alloc)
            };
            packages.try_reserve_exact(count).map_err(allocation)?;
            let by_name = &mut index.by_name;
            let by_entry = &mut index.by_entry;
            with alloc = alloc {
                by_entry.try_reserve_exact(count).map_err(allocation)?;
                by_name.try_reserve_exact(count).map_err(allocation)?;
            }
            // Count forward through packages and then metadata. A line_col per table was quadratic.
            let mut lines = Lines { at: 0, line: 1 };
            if let Some(listed) = listed {
                if !listed.is_array() {
                    let (line, _) = listed.line_col();
                    return Err(bad(line, "", "`package` is not an array of tables", "", alloc));
                }
                for table in listed.children() {
                    let line = lines.at(text, table.span().start);
                    if !table.is_table() {
                        return Err(bad(line, "", "is not a table", "", alloc));
                    }
                    let field = |key: &str| table.get(key).and_then(|it| it.as_str());
                    let Some(name) = field("name") else { return Err(bad(line, "", "has no `name`", "", alloc)) };
                    // A lock selector splits on spaces. Invalid names could alias its
                    // version field or make an otherwise unreferenced package invisible.
                    if crate::names::package_name(name).is_err() {
                        return Err(bad(line, name, "has an invalid package name", "", alloc));
                    }
                    let Some(spelling) = field("version") else { return Err(bad(line, name, "has no `version`", "", alloc)) };
                    let version = match Version::parse_in(spelling, blaze_semver::Limits::CARGO, alloc) {
                        Ok(version) => version,
                        Err(_) => return Err(bad(line, name, "has a version that is not semver", spelling, alloc)),
                    };
                    let source_text = match table.get("source") {
                        None => "",
                        Some(item) => item.as_str().filter(|s| !s.is_empty())
                            .ok_or_else(|| bad(line, name, "expected a nonempty source string", "", alloc))?,
                    };
                    let source = source_of(source_text, format, alloc).ok_or_else(|| bad(line, name, "has a source that is no registry, sparse or git source", source_text, alloc))?;
                    let checksum = match table.get("checksum") {
                        Some(item) => {
                            let sum = item.as_str().ok_or_else(|| bad(line, name, "expected a checksum string", "", alloc))?;
                            checksum_for(&source, sum, line, name)?
                        }
                        None => Checksum::Absent,
                    };
                    // Validate in file order, before duplicate and metadata checks.
                    if let Some(list) = table.get("dependencies") {
                        if !list.is_array() {
                            return Err(bad(line, name, "has `dependencies` that is not an array", "", alloc));
                        }
                        for dep in list.children() {
                            if dep.as_str().is_none() {
                                return Err(bad(line, name, "has a dependency that is not a string", "", alloc));
                            }
                        }
                    }
                    // Strict parsing guarantees the spelling equals Version's display, including build metadata.
                    let entry = EntryKey {
                        id: LockId(narrow(packages.len())),
                        spelling: text_in(spelling),
                        source_base_len: source_key(source_text).0.len(),
                    };
                    with alloc = alloc {
                        by_name.push(entry.id);
                        by_entry.push(entry);
                    }
                    packages.push(LockPackage {
                        name: text_in(name),
                        version,
                        source,
                        source_text: text_in(source_text),
                        checksum,
                        deps: Vec::new_in(alloc),
                        line: narrow(line),
                    });
                }
            }
            // Detect duplicate identities even when no dependency names them. Restore file
            // order within each name before exposing the index through named().
            let identity = |id: LockId| {
                packages.get(id.index()).map(|p| (p.name.as_str(), &p.version, p.source_text.as_str()))
            };
            let by_name = by_name.as_mut_slice();
            by_name.sort_unstable_by(|a, b| identity(*a).cmp(&identity(*b)).then(a.cmp(b)));
            for (&left, &right) in by_name.iter().zip(by_name.iter().skip(1)) {
                if identity(left) == identity(right) {
                    let p = packages.get(right.index()).ok_or_else(|| bad(1, "", "invalid package index", "", alloc))?;
                    let line = usize::try_from(p.line).unwrap_or(usize::MAX);
                    return Err(bad(line, p.name.as_str(), "repeats a package with the same version and source", p.source_text.as_str(), alloc));
                }
            }
            let name = |id: LockId| packages.get(id.index()).map(|p| p.name.as_str());
            by_name.sort_unstable_by(|a, b| name(*a).cmp(&name(*b)).then(a.cmp(b)));
            by_entry.as_mut_slice().sort_unstable_by(|a, b| {
                name(a.id).cmp(&name(b.id))
                    .then_with(|| a.spelling.as_str().cmp(b.spelling.as_str()))
                    .then_with(|| a.source(packages.as_slice()).cmp(&b.source(packages.as_slice())))
            });
            let mut lock = Lock { format, packages, index };
            // Legacy checksums may fill a missing value only for a unique package.
            if let Some(metadata) = root.get("metadata") {
                if !metadata.is_table() {
                    return Err(bad(metadata.line_col().0, "", "expected a metadata table", "", alloc));
                }
                for entry in metadata.children() {
                    let Some(rest) = entry.key().strip_prefix("checksum ") else { continue };
                    let line = lines.at(text, entry.span().start);
                    match format.0 {
                        Some(v) if v >= 3 => return Err(bad(line, rest, "has a `[metadata]` checksum entry in a v3+ lock", rest, alloc)),
                        Some(_) | None => {}
                    }
                    let Some(sum) = entry.as_str() else { return Err(bad(line, rest, "expected a checksum string", "", alloc)) };
                    if sum == "<none>" {
                        continue;
                    }
                    match lock.select_entry(rest) {
                        EntryMatch::None => {}
                        EntryMatch::Ambiguous => {
                            return Err(bad(line, rest, "matches more than one package in `[metadata]` checksum", rest, alloc));
                        }
                        EntryMatch::One(id) => {
                            let package = lock.packages.get_mut(id.index()).ok_or_else(|| bad(line, rest, "invalid checksum package index", rest, alloc))?;
                            match package.checksum {
                                Checksum::Sha256(_) => {
                                    let why = "has a `[metadata]` checksum that overrides an existing checksum";
                                    return Err(bad(line, package.name.as_str(), why, rest, alloc));
                                }
                                Checksum::Absent => package.checksum = checksum_for(&package.source, sum, line, package.name.as_str())?,
                            }
                        }
                    }
                }
            }
            // The parsed document still owns every selector. Walk its tables in package
            // order again now that the indexes are complete, without copying the lists.
            for (at, table) in listed.into_iter().flat_map(|list| list.children()).enumerate() {
                let Some(entries) = table.get("dependencies") else { continue };
                let mut found = Vec::with_capacity_in(entries.len().min(crate::MAX_INITIAL_CAPACITY), alloc);
                for dep in entries.children() {
                    let Some(entry) = dep.as_str() else {
                        let package = lock.packages.get(at).ok_or_else(|| bad(1, "", "invalid dependency owner", "", alloc))?;
                        return Err(bad(table.line_col().0, package.name.as_str(), "has a dependency that is not a string", "", alloc));
                    };
                    match lock.entry(entry) {
                        Some(id) => found.push(id),
                        None => {
                            let package = lock.packages.get(at).ok_or_else(|| bad(1, "", "invalid dependency owner", entry, alloc))?;
                            return Err(LockRefused::Dangling { line: package.line, package: package.name.clone_in(alloc), dep: text_in(entry) });
                        }
                    }
                }
                found.sort_unstable();
                found.dedup();
                lock.packages.get_mut(at).ok_or_else(|| bad(1, "", "invalid dependency owner", "", alloc))?.deps = found;
            }
            Ok(lock)
        })
        .map_err(LockRefused::NotToml)?
    }

    /// Every package named `name`, in the file's order.
    pub fn named<'s>(&'s self, name: &'s str) -> impl Iterator<Item = LockId> + 's {
        let start = self.index.by_name.partition_point(|id| self.get_package(*id).is_some_and(|p| p.name.as_str() < name));
        self.index.by_name.iter().skip(start).copied().take_while(move |id| self.get_package(*id).is_some_and(|p| p.name.as_str() == name))
    }

    /// Look up an id supplied by a caller or decoded from a record.
    /// An in-range id still needs to belong to this lock's package order.
    pub fn get_package(&self, id: LockId) -> Option<&LockPackage<'a>> {
        self.packages.get(id.index())
    }

    /// Requires an id from this lock with package order and length unchanged.
    /// Use [`Self::get_package`] for external ids.
    ///
    /// # Panics
    ///
    /// An out-of-range id violates this accessor's precondition.
    pub fn package(&self, id: LockId) -> &LockPackage<'a> {
        match self.get_package(id) {
            Some(package) => package,
            None => panic!("invalid LockId {} for a lock with {} packages", id.0, self.packages.len()),
        }
    }

    /// The one package a dependency entry names (`NAME`, `NAME VERSION` or
    /// `NAME VERSION (SOURCE)`); `None` for none or more than one.
    pub fn entry(&self, entry: &str) -> Option<LockId> {
        match self.select_entry(entry) {
            EntryMatch::One(id) => Some(id),
            EntryMatch::None | EntryMatch::Ambiguous => None,
        }
    }

    fn select_entry(&self, entry: &str) -> EntryMatch {
        let Some((name, version, source)) = split_entry(entry) else { return EntryMatch::None };
        let wanted = source.map(source_key);
        let compare = |row: &EntryKey<'a>| {
            let Some(package) = self.get_package(row.id) else { return core::cmp::Ordering::Less };
            let order = package.name.as_str().cmp(name);
            let Some(version) = version else { return order };
            let order = order.then_with(|| row.spelling.as_str().cmp(version));
            let Some((base, full)) = wanted else { return order };
            order.then_with(|| {
                let Some((candidate, written)) = row.source(self.packages.as_slice()) else { return core::cmp::Ordering::Less };
                let order = candidate.cmp(base);
                if base == full { order } else { order.then_with(|| written.cmp(full)) }
            })
        };
        // Equal prefixes are adjacent. Two hits suffice to establish ambiguity.
        let start = self.index.by_entry.partition_point(|row| compare(row).is_lt());
        let mut hits = self.index.by_entry.iter().skip(start);
        match hits.next() {
            Some(first) if compare(first).is_eq() => {
                if hits.next().is_some_and(|next| compare(next).is_eq()) {
                    EntryMatch::Ambiguous
                } else {
                    EntryMatch::One(first.id)
                }
            }
            Some(_) | None => EntryMatch::None,
        }
    }
}

/// The line of a byte offset, counted on from the last one asked.
struct Lines {
    at: usize,
    line: usize,
}

impl Lines {
    fn at(&mut self, text: &str, offset: usize) -> usize {
        let offset = offset.min(text.len());
        if offset < self.at {
            // Asked behind the cursor: count again from the start.
            self.at = 0;
            self.line = 1;
        }
        // The cursor never exceeds offset, and a lock has at most MOST_LOCK_BYTES newlines.
        self.line += text.as_bytes().iter().skip(self.at).take(offset.saturating_sub(self.at)).filter(|&&b| b == b'\n').count();
        self.at = offset;
        self.line
    }
}

fn bad<'a>(line: usize, package: &str, why: &'static str, value: &str, alloc: Alloc<'a>) -> LockRefused<'a> {
    LockRefused::Bad { line: narrow(line), package: String::from_str_in(package, alloc), why, value: String::from_str_in(value, alloc) }
}

fn narrow(n: usize) -> u32 {
    u32::try_from(n).unwrap_or(u32::MAX)
}

/// `NAME [VERSION [(SOURCE)]]` taken apart.
fn split_entry(entry: &str) -> Option<(&str, Option<&str>, Option<&str>)> {
    let mut parts = entry.splitn(3, ' ');
    let name = parts.next().unwrap_or("");
    let version = parts.next();
    let source = match parts.next() {
        None => None,
        Some(it) => {
            let value = it.strip_prefix('(')?.strip_suffix(')')?;
            if value.is_empty() {
                return None;
            }
            Some(value)
        }
    };
    Some((name, version, source))
}

/// Only git selectors may omit the fragment. Registry fragments remain part of the exact key.
fn source_key(source: &str) -> (&str, &str) {
    if source.starts_with("git+") {
        if let Some((base, _)) = source.split_once('#') {
            return (base, source);
        }
    }
    (source, source)
}

/// A full SHA-1 or SHA-256 object name in either ASCII case, as accepted by `rev`.
pub fn is_git_oid(text: &str) -> bool {
    matches!(text.len(), 40 | 64) && text.bytes().all(|b| b.is_ascii_hexdigit())
}

/// A canonical SHA-1 or SHA-256 object name in a lock fragment or a tree pin.
pub fn is_git_commit(commit: &str) -> bool {
    is_git_oid(commit) && !commit.bytes().any(|b| b.is_ascii_uppercase())
}

/// Fold a full Git object name occupying the suffix at `start`. Preserve the
/// spelling of short hashes, symbolic names and any prefix before the selector.
pub fn normalize_git_rev(text: &mut Text<'_>, start: usize) {
    let Some(rev) = text.as_str().get(start..) else { return };
    if !is_git_oid(rev) || !rev.bytes().any(|b| b.is_ascii_uppercase()) {
        return;
    }
    // Both object formats fit here. Reuse the text's capacity without a new allocation.
    let mut bytes = [0u8; 64];
    let len = rev.len();
    bytes[..len].copy_from_slice(rev.as_bytes());
    text.truncate(start);
    for &byte in &bytes[..len] {
        text.push(char::from(byte.to_ascii_lowercase()));
    }
}

/// A requested revision can also be a short hash or a case-sensitive symbolic name.
pub(crate) fn git_rev<'a>(mut rev: Text<'a>) -> Text<'a> {
    normalize_git_rev(&mut rev, 0);
    rev
}

/// A repository URL before Cargo adds its selector and locked commit. Transport
/// policy (for example, fetching only HTTPS repositories) belongs to the fetcher.
pub fn is_git_url(url: &str) -> bool {
    let Some((scheme, rest)) = url.split_once(":/") else { return false };
    if !scheme.starts_with(|c: char| c.is_ascii_alphabetic())
        || !scheme.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'+' | b'-' | b'.'))
        || rest.contains(|c: char| c.is_whitespace() || c.is_control() || matches!(c, '?' | '#' | '\\' | '<' | '>' | '"' | '{' | '}' | '|' | '^' | '`'))
    {
        return false;
    }
    for escape in rest.split('%').skip(1) {
        if !escape.as_bytes().get(..2).is_some_and(|digits| digits.iter().all(u8::is_ascii_hexdigit)) {
            return false;
        }
    }
    let file = scheme.eq_ignore_ascii_case("file");
    let Some(rest) = rest.strip_prefix('/') else {
        return file && !rest.is_empty();
    };
    let (authority, path) = rest.split_once('/').unwrap_or((rest, ""));
    if file {
        if path.trim_start_matches('/').is_empty() {
            return false;
        }
        if authority.is_empty() {
            return true;
        }
    }
    let server = match authority.split_once('@') {
        Some((user, host)) if !user.is_empty() && !host.contains('@') && !user.contains(['[', ']']) => host,
        Some(_) => return false,
        None => authority,
    };
    let tail = if server.starts_with('[') {
        let Some((_, tail)) = server.split_once(']') else { return false };
        let bracketed = &server[..server.len() - tail.len()];
        if blaze_url::host::refused_host(bracketed).is_some() {
            return false;
        }
        tail
    } else {
        let host = server.split(':').next().unwrap_or("");
        if host.is_empty() || host.starts_with('.') || host.contains("..") || host.contains(['[', ']', '%']) {
            return false;
        }
        let Some(tail) = server.strip_prefix(host) else { return false };
        tail
    };
    match tail.strip_prefix(':') {
        None => tail.is_empty(),
        Some(port) => port.bytes().all(|b| b.is_ascii_digit()) && matches!(port.parse::<u16>(), Ok(1..=u16::MAX)),
    }
}

/// Use the same repository spelling for a dependency and its lock entry.
pub fn git_url<'a>(url: &str, alloc: Alloc<'a>) -> Option<Text<'a>> {
    if !is_git_url(url) {
        return None;
    }
    let (scheme, path) = url.split_once(":/")?;
    if !scheme.eq_ignore_ascii_case("file") || (path.starts_with('/') && !path.starts_with("//")) {
        return Some(String::from_str_in(url, alloc));
    }
    // Only local file URLs may omit the empty authority.
    let path = path.strip_prefix("//").unwrap_or(path);
    let capacity = "file:///".len().checked_add(path.len())?;
    if core::alloc::Layout::array::<u8>(capacity).is_err() {
        return None;
    }
    let mut canonical = String::with_capacity_in(capacity.min(crate::MAX_INITIAL_CAPACITY), alloc);
    canonical.push_str("file:///");
    canonical.push_str(path);
    Some(canonical)
}

/// `source` as written read, `Path` for none; `None` when it is no source cargo writes.
fn source_of<'a>(source: &str, format: LockFormat, alloc: Alloc<'a>) -> Option<LockSource<'a>> {
    if source.is_empty() {
        return Some(LockSource::Path);
    }
    if let Some(url) = source.strip_prefix("registry+").or_else(|| source.strip_prefix("sparse+")) {
        // Validate the repository part like a git index. Keep any query and
        // fragment in the identity, including when matching a selector.
        let base = url.split(['?', '#']).next()?;
        if !is_git_url(base) || url.contains(|ch: char| ch.is_control() || ch.is_whitespace()) {
            return None;
        }
        return Some(LockSource::Registry { url: String::from_str_in(url, alloc), sparse: source.starts_with("sparse+") });
    }
    let rest = source.strip_prefix("git+")?;
    let (rest, commit) = rest.split_once('#')?;
    let (url, query) = match rest.split_once('?') {
        Some((url, query)) => (url, Some(query)),
        None => (rest, None),
    };
    if !is_git_commit(commit) {
        return None;
    }
    let url = git_url(url, alloc)?;
    let reference = if let Some(pair) = query {
        let (key, value) = pair.split_once('=')?;
        if value.is_empty() || value.contains(['&', '?']) || value.contains(char::is_whitespace) {
            return None;
        }
        let value = if format.0 == Some(4) {
            // Split query pairs before decoding so an escaped '&' stays in the reference.
            let mut decoded = Vec::with_capacity_in(value.len().min(crate::MAX_INITIAL_CAPACITY), alloc);
            let mut bytes = value.bytes();
            while let Some(byte) = bytes.next() {
                decoded.push(match byte {
                    b'+' => b' ',
                    b'%' => {
                        let high = char::from(bytes.next()?).to_digit(16)?;
                        let low = char::from(bytes.next()?).to_digit(16)?;
                        let Ok(octet) = u8::try_from(high * 16 + low) else { return None };
                        octet
                    }
                    literal => literal,
                });
            }
            match String::from_utf8(decoded) {
                Ok(text) => text,
                Err(_) => return None,
            }
        } else {
            String::from_str_in(value, alloc)
        };
        if value.as_str().contains(char::is_control) {
            return None;
        }
        match key {
            "branch" => GitReference::Branch(value),
            "tag" => GitReference::Tag(value),
            "rev" => GitReference::Rev(git_rev(value)),
            _ => return None,
        }
    } else {
        GitReference::DefaultBranch
    };
    Some(LockSource::Git { url, reference, commit: String::from_str_in(commit, alloc) })
}

#[cfg(test)]
mod tests {
    use alloc::borrow::ToOwned;
    use alloc::string::String;
    use alloc::{format, vec};

    use super::{Checksum, GitReference, Lock, LockFormat, LockRefused, LockSource, MOST_LOCK_BYTES};

    const OID: &str = "0123456789abcdef0123456789abcdef01234567";

    fn read_git(source: &str) -> Result<Lock<'static>, LockRefused<'static>> {
        let alloc = blaze_own::testing::heap().alloc();
        let text = format!("version = 4\n[[package]]\nname = 'lib'\nversion = '1.0.0'\nsource = 'git+{source}'");
        Lock::read(text.as_bytes(), alloc)
    }

    #[test]
    fn git_fragments_are_whole_canonical_ids_but_revisions_are_selectors() -> Result<(), LockRefused<'static>> {
        for n in [40, 64] {
            let oid = "af".repeat(n / 2);
            let upper = oid.to_ascii_uppercase();
            let lock = read_git(&format!("https://host/repo?rev={upper}#{oid}"))?;
            assert!(matches!(&lock.packages[0].source, LockSource::Git { reference: GitReference::Rev(rev), commit, .. }
                if rev.as_str() == oid.as_str() && commit.as_str() == oid.as_str()));
            for bad in [upper, format!("{}g", &oid[1..]), format!("{}é", &oid[2..])] {
                assert!(read_git(&format!("https://host/repo#{bad}")).is_err());
            }
        }
        for n in [0, 7, 39, 41, 63, 65] {
            assert!(read_git(&format!("https://host/repo#{}", "a".repeat(n))).is_err());
        }
        assert!(read_git("https://host/repo").is_err());
        Ok(())
    }

    #[test]
    fn git_urls_check_hosts_and_preserve_the_original_lock_source() -> Result<(), LockRefused<'static>> {
        for bad in [
            "", "repo", "://host", "https://", "https:///repo", "https://host:bad/repo", "https://ho st/repo",
            "https://host/%x", "https://host/repo#extra", "https://host/repo?", "https://host/repo?rev=",
            "https://host/repo?branch=main&", "https://host/repo?tag=x&rev=y", "https://host/repo?tag=%00",
            "file:", "file:/", "file://", "file:///", "file:////", "file://host", "file://host/", "file://host//",
            "file:/tmp/ repo", "file:/tmp/%x", "https:/repo", "https://ho%2Fst/repo", "ssh://git@ho%00st/repo",
            "file://ho%20st/repo", "https://ho%73t/repo",
            "https://%2F/repo", "https://%00/repo", "https://%20/repo", "https://[u]@host/repo",
            "https://[host]/repo", "https://[127.0.0.1]/repo", "https://[::1::2]/repo",
            "https://[fe80::1%25zone]/repo", "https://[v1.a]/repo", "https://[::ffff:192.0.2.01]/repo",
        ] {
            assert!(read_git(&format!("{bad}#{OID}")).is_err(), "{bad}");
        }
        for url in ["file:///repo", "file://host/repo", "ssh://git@host:22/repo", "https://[::1]/repo", "ssh://a%40b@host/a%20b"] {
            assert!(read_git(&format!("{url}#{OID}")).is_ok());
        }
        for spelling in ["file:/tmp/repo", "file:///tmp/repo", "FILE:/tmp/repo", "File:///tmp/repo"] {
            let source = format!("{spelling}?branch=main#{OID}");
            let lock = read_git(&source)?;
            let package = &lock.packages[0];
            assert_eq!(package.source_text.as_str(), format!("git+{source}"));
            assert!(matches!(&package.source, LockSource::Git { url, .. } if url.as_str() == "file:///tmp/repo"));
        }
        Ok(())
    }

    #[test]
    fn crates_io_index_identity_ignores_trailing_slashes_only() {
        let alloc = blaze_own::testing::heap().alloc();
        for (source, expected) in [
            ("registry+https://github.com/rust-lang/crates.io-index/", true),
            ("sparse+https://index.crates.io", true),
            ("registry+https://index.crates.io/", true),
            ("sparse+https://index.crates.io/other/", false),
            ("sparse+https://index.crates.io.example/", false),
        ] {
            assert_eq!(super::source_of(source, LockFormat(Some(4)), alloc).map(|s| s.is_crates_io()), Some(expected));
        }
    }

    #[test]
    fn git_query_decoding_depends_on_format_and_preserves_selectors() -> Result<(), LockRefused<'static>> {
        let alloc = blaze_own::testing::heap().alloc();
        let raw = "topic%2Fone%2Btwo%26three+%C3%A9";
        for (format, expected) in [(3, raw), (4, "topic/one+two&three é")] {
            let base = format!("git+https://host/repo?branch={raw}");
            let text = format!("version = {format}\n[[package]]\nname = 'lib'\nversion = '1.0.0'\nsource = '{base}#{OID}'");
            let lock = Lock::read(text.as_bytes(), alloc)?;
            assert_eq!(lock.entry(&format!("lib 1.0.0 ({base})")), Some(super::LockId(0)));
            assert!(matches!(&lock.package(super::LockId(0)).source, LockSource::Git { reference: GitReference::Branch(branch), .. }
                if branch.as_str() == expected));
        }
        for invalid in ["%", "%fg", "%ff"] {
            let source = format!("git+https://host/repo?tag={invalid}#{OID}");
            assert!(super::source_of(&source, LockFormat(Some(4)), alloc).is_none());
        }
        Ok(())
    }

    const LOCK: &str = r#"
version = 4

[[package]]
name = "app"
version = "0.1.0"
dependencies = [
 "rand 0.7.3",
 "rand 0.8.5",
 "serde",
 "tool",
]

[[package]]
name = "rand"
version = "0.7.3"
source = "registry+https://github.com/rust-lang/crates.io-index"
checksum = "6a6b1679d49b24bbfe0c803429aa1874472f50d9b363131f0e89fc356b544d03"

[[package]]
name = "rand"
version = "0.8.5"
source = "registry+https://github.com/rust-lang/crates.io-index"
checksum = "34af8d1a0e25924bc5b7c43c079c942339d8f0a8b57c39049bef581b46327404"

[[package]]
name = "serde"
version = "1.0.200"
source = "sparse+https://my.registry.example/index/"

[[package]]
name = "tool"
version = "0.3.0"
source = "git+https://github.com/o/tool?rev=abc123#abc123def456abc123def456abc123def456abcd"
"#;

    #[test]
    fn lock_indexes_release_on_success_and_early_refusal() {
        let counting = blaze_own::testing::Counting::new(blaze_own::testing::heap().alloc());
        let erased = blaze_own::Erased::new(&counting);
        assert!(Lock::read(LOCK.as_bytes(), erased.handle()).is_ok());
        counting.assert_empty();
        let malformed = b"[[package]]\nname='one'\nversion='1.0.0'\n[[package]]\nname='two'";
        assert!(matches!(Lock::read(malformed, erased.handle()), Err(LockRefused::Bad { .. })));
        counting.assert_empty();
    }

    #[test]
    fn a_lock_reads_with_its_sources_checksums_and_entries() -> Result<(), LockRefused<'static>> {
        let lock = Lock::read(LOCK.as_bytes(), blaze_own::testing::heap().alloc())?;
        assert_eq!(lock.format, LockFormat(Some(4)));
        assert_eq!(lock.packages.len(), 5);
        let app = &lock.packages[0];
        assert_eq!(app.source, LockSource::Path);
        let names = app.deps.iter().map(|id| lock.get_package(*id).map(|p| format!("{} {}", p.name, p.version)));
        assert!(names.eq(["rand 0.7.3", "rand 0.8.5", "serde 1.0.200", "tool 0.3.0"].map(|name| Some(name.to_owned()))));
        assert!(lock.packages[1].source.is_crates_io());
        assert!(matches!(&lock.packages[1].checksum, Checksum::Sha256(sum) if sum.len() == 64));
        assert!(matches!(&lock.packages[3].source, LockSource::Registry { sparse: true, .. }));
        assert!(!lock.packages[3].source.is_crates_io());
        assert_eq!(lock.packages[3].checksum, Checksum::Absent);
        assert!(matches!(&lock.packages[4].source,
            LockSource::Git { url, reference: GitReference::Rev(rev), commit }
                if (url.as_str(), rev.as_str(), commit.as_str()) ==
                    ("https://github.com/o/tool", "abc123", "abc123def456abc123def456abc123def456abcd")
        ));
        assert_eq!(lock.named("rand").count(), 2);
        assert_eq!(lock.entry("rand"), None, "two packages named rand: an entry by name alone is ambiguous");
        Ok(())
    }

    #[test]
    fn indexed_selectors_preserve_file_order_and_exact_identity() -> Result<(), Box<dyn core::error::Error>> {
        use core::fmt::Write;

        const N: usize = 1024;
        let mut text = String::from("version = 4\n[[package]]\nname = 'app'\nversion = '1.0.0'\ndependencies = [\n");
        for i in 0..N {
            writeln!(text, "'lib 1.0.{i}', 'lib 2.0.0 (git+https://git/{i})',")?;
        }
        text.push_str("]\n");
        for i in (0..N).rev() {
            writeln!(text, "[[package]]\nname = 'lib'\nversion = '1.0.{i}'")?;
            writeln!(text, "[[package]]\nname = 'lib'\nversion = '2.0.0'\nsource = 'git+https://git/{i}#{OID}'")?;
        }
        let lock = Lock::read(text.as_bytes(), blaze_own::testing::heap().alloc())?;
        assert!(lock.named("lib").map(|id| id.index()).eq(1..=2 * N));
        assert!(lock.packages[0].deps.iter().map(|id| id.index()).eq(1..=2 * N));
        assert_eq!(lock.entry("lib"), None);
        assert_eq!(lock.entry("lib 2.0.0"), None);
        assert_eq!(lock.entry("lib 1.0.01"), None);
        assert_eq!(lock.entry("lib 2.0.0 (git+https://git/0#ff)"), None);
        for i in 0..N {
            let at = 2 * (N - i);
            assert_eq!(lock.entry(&format!("lib 1.0.{i}")).map(|id| id.index()), Some(at - 1));
            assert_eq!(lock.entry(&format!("lib 2.0.0 (git+https://git/{i}#{OID})")).map(|id| id.index()), Some(at));
        }
        Ok(())
    }

    #[test]
    fn only_git_commits_can_be_omitted_and_ambiguous_commits_never_win() -> Result<(), Box<dyn core::error::Error>> {
        use core::fmt::Write;

        let mut text = String::new();
        for source in ["git+https://host/repo#bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb", "registry+https://host/index#c", "git+https://host/repo#aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"] {
            writeln!(text, "[[package]]\nname = 'lib'\nversion = '1.0.0-rc+01'\nsource = '{source}'")?;
        }
        let lock = Lock::read(text.as_bytes(), blaze_own::testing::heap().alloc())?;
        assert!(matches!(lock.select_entry("lib 1.0.0-rc+01 (git+https://host/repo)"), super::EntryMatch::Ambiguous));
        assert_eq!(lock.entry("lib 1.0.0-rc+01 (git+https://host/repo#aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa)"), Some(super::LockId(2)));
        assert_eq!(lock.entry("lib 1.0.0-rc+01 (registry+https://host/index#c)"), Some(super::LockId(1)));
        assert_eq!(lock.entry("lib 1.0.0-rc+01 (registry+https://host/index)"), None);
        assert_eq!(lock.entry("lib 1.0.0-rc (git+https://host/repo#aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa)"), None);
        Ok(())
    }

    const LEGACY: [&str; 3] = ["", "version = 1", "version = 2"];
    const SUM: &str = "6a6b1679d49b24bbfe0c803429aa1874472f50d9b363131f0e89fc356b544d03";
    const RAND_073: &str = "[[package]]\nname = 'rand'\nversion = '0.7.3'\nsource = 'registry+https://example.org'";
    const RAND_085: &str = "[[package]]\nname = 'rand'\nversion = '0.8.5'";

    #[test]
    fn malformed_toml_never_yields_a_partial_lock() {
        let alloc = blaze_own::testing::heap().alloc();
        for tail in [
            "[[package]",
            "[[package]]\nname = 'unterminated",
            "[[package]]\nname = \"bad\\q\"",
            "[[package]]\nname = 'a'\nname = 'b'\nversion = '1.0.0'",
            "dependencies = ['rand'",
            "other = 9223372036854775808",
        ] {
            let text = format!("{RAND_073}\n{tail}");
            assert!(matches!(Lock::read(text.as_bytes(), alloc), Err(LockRefused::NotToml(_))), "{tail}");
        }
        let deep = format!("{RAND_073}\nother = {}0{}", "[".repeat(4096), "]".repeat(4096));
        assert!(matches!(Lock::read(deep.as_bytes(), alloc), Err(LockRefused::NotToml(_))));
    }

    #[test]
    fn invalid_fields_and_duplicate_identities_are_refused_even_without_edges() {
        let alloc = blaze_own::testing::heap().alloc();
        for text in [
            "version = 4294967296",
            "metadata = []",
            "package = [1]",
            "[[package]]\nversion = '1.0.0'",
            "[[package]]\nname = 'app'",
            "[[package]]\nname = ''\nversion = '1.0.0'",
            "[[package]]\nname = 'lib 1.0.0'\nversion = '1.0.0'",
            "[[package]]\nname = \"lib\\u0000\"\nversion = '1.0.0'",
            "[[package]]\nname = '../lib'\nversion = '1.0.0'",
            "[[package]]\nname = 'lib'\nversion = '1.0'",
            "[[package]]\nname = 'lib'\nversion = '1.0.0-01'",
            "[[package]]\nname = 'lib'\nversion = '18446744073709551616.0.0'",
            "[[package]]\nname = 'lib'\nversion = '1.0.0'\ndependencies = [1]",
        ] {
            assert!(matches!(Lock::read(text.as_bytes(), alloc), Err(LockRefused::Bad { .. })), "{text}");
        }
        let duplicate = format!("{RAND_073}\n{RAND_073}");
        assert!(matches!(Lock::read(duplicate.as_bytes(), alloc), Err(LockRefused::Bad { line: 5, .. })));
    }

    #[test]
    fn registry_sources_need_a_url_and_preserve_selector_suffixes() -> Result<(), LockRefused<'static>> {
        let alloc = blaze_own::testing::heap().alloc();
        for prefix in ["registry+", "sparse+"] {
            for url in ["", "relative", "https://", "https://host:70000", "https://host/i?x=bad value", "https://host/#\\u0000"] {
                let text = format!("{RAND_085}\nsource = \"{prefix}{url}\"");
                assert!(matches!(Lock::read(text.as_bytes(), alloc), Err(LockRefused::Bad { .. })), "{text}");
            }
            let source = format!("{prefix}https://host/index?x=1#ref");
            let text = format!("{RAND_085}\nsource = '{source}'");
            let lock = Lock::read(text.as_bytes(), alloc)?;
            assert_eq!(lock.entry(&format!("rand 0.8.5 ({source})")), Some(super::LockId(0)));
        }
        Ok(())
    }

    #[test]
    fn legacy_metadata_fills_only_the_selected_package() -> Result<(), LockRefused<'static>> {
        for header in LEGACY {
            let text = format!(r#"{header}
{RAND_073}
{RAND_085}
[metadata]
"checksum stale" = "unused"
"checksum rand" = "<none>"
"checksum rand 0.7.3 (registry+https://example.org)" = "{SUM}"
"#);
            let lock = Lock::read(text.as_bytes(), blaze_own::testing::heap().alloc())?;
            assert!(matches!(&lock.packages[0].checksum, Checksum::Sha256(sum) if sum.as_str() == SUM));
            assert_eq!(lock.packages[1].checksum, Checksum::Absent);
        }
        Ok(())
    }

    #[test]
    fn legacy_metadata_refuses_an_ambiguous_entry() -> Result<(), LockRefused<'static>> {
        let alloc = blaze_own::testing::heap().alloc();
        for header in LEGACY {
            let packages = format!("{header}\n{RAND_073}\n{RAND_085}");
            let lock = Lock::read(packages.as_bytes(), alloc)?;
            assert_eq!(lock.entry("rand"), None);
            let text = format!("{packages}\n[metadata]\n\"checksum rand\" = 'abc'");
            let why = "matches more than one package in `[metadata]` checksum";
            assert_eq!(Lock::read(text.as_bytes(), alloc).err(), Some(super::bad(10, "rand", why, "rand", alloc)));
        }
        Ok(())
    }

    #[test]
    fn legacy_metadata_cannot_replace_an_inline_checksum() {
        let alloc = blaze_own::testing::heap().alloc();
        for header in LEGACY {
            let text = format!("{header}\n{RAND_073}\nchecksum = '{SUM}'\n[metadata]\n\"checksum rand 0.7.3\" = 'def'");
            let why = "has a `[metadata]` checksum that overrides an existing checksum";
            assert_eq!(Lock::read(text.as_bytes(), alloc).err(), Some(super::bad(8, "rand", why, "rand 0.7.3", alloc)));
        }
    }

    #[test]
    fn modern_locks_refuse_metadata_checksums_on_the_entry_line() {
        let alloc = blaze_own::testing::heap().alloc();
        for version in [3, 4] {
            let valid = format!("checksum = '{SUM}'");
            for inline in ["", valid.as_str()] {
                for sum in ["def", "<none>"] {
                    let text = format!("version = {version}\n{RAND_073}\n{inline}\n[metadata]\nother = 'ok'\n\"checksum rand\" = '{sum}'");
                    let why = "has a `[metadata]` checksum entry in a v3+ lock";
                    assert_eq!(Lock::read(text.as_bytes(), alloc).err(), Some(super::bad(9, "rand", why, "rand", alloc)));
                }
            }
        }
    }

    #[test]
    fn a_dangling_entry_is_refused_with_its_line() {
        let text = "version = 3\n\n[[package]]\nname = \"a\"\nversion = \"1.0.0\"\ndependencies = [\"nope\"]\n";
        match Lock::read(text.as_bytes(), blaze_own::testing::heap().alloc()) {
            Err(LockRefused::Dangling { line, package, dep }) => {
                assert_eq!((line, package.as_str(), dep.as_str()), (3, "a", "nope"));
            }
            Err(other) => panic!("{other}"),
            Ok(_) => panic!("read"),
        }
    }

    #[test]
    fn a_lock_past_the_bound_is_refused_before_decoding() {
        let text = vec![b' '; MOST_LOCK_BYTES + 1];
        assert!(matches!(Lock::read(&text, blaze_own::testing::heap().alloc()), Err(LockRefused::TooBig { .. })));
    }
}
