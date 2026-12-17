//! The units task (drive.md, "Units"): the workspace's layout, read once per request by
//! blaze-manifest's sans-IO `Layout` ([`lay`]) when what it read last moved (or on a cold run, or
//! when a units record must be made), each manifest it asks for and each directory it lists a
//! row of the leaf table (sweep.rs). The root's units list each member's manifest as a part at
//! `Locate::Source`, the digest of that member's share (its parts and findings), so an edit of
//! one member's manifest re-makes that member's units and no other's; a member's units list its
//! crate roots (`Locate::File` in the package's edition, each with its path) and the units of
//! each workspace member it depends on (normal and build dependencies, at the root's
//! `Locate::Source` for that member: `run`'s closure follows them, blaze-drive run_scope.rs),
//! and each dependency not built yet is a finding on its key. A manifest the layout refuses is a finding
//! on the line it names, never a refusal of the whole workspace.

use blaze_drive::{Locate, Name, Part, Task, WireError, WireWhy};
use blaze_ids::ContentId;
use blaze_manifest::layout::{self, Entry, Layout, LayoutError, Need, Pass, Source, Span};
use blaze_own::Alloc;
use blaze_surface::Edition;
use blaze_unit_graph::{StdIs, UnitKind, implicit};
use bstd::cx::Cx;
use bstd::fs::{Dir, ReadWrite};
use bstd::mem::{Bytes, Frame};

use crate::CliError;
use blaze_build_script::guarded::GuardedVec;
use crate::guarded::Scratch;
use crate::sweep::{self, Rows, Stamps};
use crate::work::{Did, Made, parts_out};

/// The finding number of what the layout refuses in a manifest, on the line it names. Its one
/// argument is the refusal.
pub const UNREAD: u16 = 3;
/// The finding number of a blaze-edition manifest's dependency line naming the toolchain's
/// bstd (`bstd`, or the package `blaze-std`): blaze gives it with no line (toolchain.md,
/// section 4). Its range is the whole line with its newline, which its fix deletes; its one
/// argument is the name.
pub const TOOLCHAIN_NAMED: u16 = 9;
/// The finding number of a member's integration test, example or bench the layout refused
/// (blaze-manifest `Member::refused_targets`): on its table's line, the target left out and the
/// rest of the workspace checked. Its arguments: the kind's table name (`test`, `example`,
/// `bench`), the target's name, the package's name and the rule that refused it.
pub const TARGET_REFUSED: u16 = 15;
/// The finding number of an internal workspace member whose `std` is Rust's `std` while
/// `[workspace.metadata.blaze] std = "bstd"` requires bstd. Its arguments: the member's package
/// name and its current Rust edition (`2015`, `2018`, `2021`, `2024`).
pub const STD_NOT_BSTD: u16 = 49;
/// A build script in a Blaze-edition package. Its arguments are the package and script path.
pub const BLAZE_EDITION_BUILD_SCRIPT: u16 = 52;
/// A proc-macro target in a Blaze-edition package. Its argument is the package name.
pub const BLAZE_EDITION_PROC_MACRO: u16 = 53;
/// An external (non-workspace) normal dependency in a Blaze-edition package (`blaze::external_crate_dep`),
/// warning by default (`Kind::Warning`). Its arguments are the package name and the external crate name.
pub const BLAZE_EDITION_EXTERNAL_DEP_WARN: u16 = 54;
/// Escalated form of [`BLAZE_EDITION_EXTERNAL_DEP_WARN`] when `[workspace.metadata.blaze]
/// warnings-as-errors = true` (`Kind::Error`). Its arguments are the package name and external crate name.
pub const BLAZE_EDITION_EXTERNAL_DEP_ERROR: u16 = 55;
/// The workspace's manifest and lock, at its root.
const MANIFEST: &str = "Cargo.toml";
const LOCK: &str = "Cargo.lock";

type ScopeStr = blaze_own::String<blaze_own::SharedAlloc<'static>>;
type ScopeList = GuardedVec<'static, ScopeStr>;

struct ActiveCliScope {
    manifest_path: Option<ScopeStr>,
    packages: Option<ScopeList>,
    include_tests: bool,
}

impl ActiveCliScope {
    const fn new() -> Self {
        Self { manifest_path: None, packages: None, include_tests: true }
    }
}

std::thread_local! {
    static ACTIVE_CLI_SCOPE: core::cell::RefCell<ActiveCliScope> = const { core::cell::RefCell::new(ActiveCliScope::new()) };
}

/// RAII guard binding `--manifest-path` for the duration of a single CLI command on the current
/// thread, restoring the previous value on drop (including early return or panic).
pub(crate) struct ActiveManifestGuard {
    prev: Option<ScopeStr>,
}

impl ActiveManifestGuard {
    pub(crate) fn enter(manifest_path: Option<&str>, shared: blaze_own::SharedAlloc<'static>) -> Self {
        let next = manifest_path.map(|s| blaze_own::String::from_str_in(s, shared));
        let prev = ACTIVE_CLI_SCOPE.with(|cell| core::mem::replace(&mut cell.borrow_mut().manifest_path, next));
        Self { prev }
    }
}

impl Drop for ActiveManifestGuard {
    fn drop(&mut self) {
        let prev = self.prev.take();
        ACTIVE_CLI_SCOPE.with(|cell| cell.borrow_mut().manifest_path = prev);
    }
}

/// Returns the active command's `--manifest-path` copied into `frame`, if set.
pub(crate) fn active_manifest_path<'f>(frame: &'f Frame) -> Option<&'f str> {
    ACTIVE_CLI_SCOPE.with(|cell| cell.borrow().manifest_path.as_deref().map(|s| &*frame.alloc_str(s)))
}

/// Active root manifest path relative to the checkout anchor: `active_manifest_path(frame)` when
/// anchored above a nested/widened workspace (e.g. `"verify-worker/Cargo.toml"`), else `"Cargo.toml"`.
pub(crate) fn active_root_manifest<'f>(frame: &'f Frame) -> &'f str {
    active_manifest_path(frame).unwrap_or(MANIFEST)
}

/// Active `Cargo.lock` path relative to the checkout anchor, matching [`active_root_manifest`].
pub(crate) fn active_lock_path<'f>(frame: &'f Frame) -> &'f str {
    match active_manifest_path(frame) {
        Some(mp) => match mp.strip_suffix(MANIFEST) {
            Some("") | None => LOCK,
            Some(prefix) => frame.alloc_str(blaze_own::text::format(frame, core::format_args!("{prefix}{LOCK}")).as_str()),
        },
        None => LOCK,
    }
}

/// RAII guard binding explicit `-p` / `--package` selections (and whether dev-dependencies /
/// test targets are active) for the duration of a single CLI command or scoped check on the
/// current thread, restoring the previous selection on drop.
pub(crate) struct ActivePackagesGuard {
    prev: Option<ScopeList>,
    prev_include_tests: bool,
}

impl ActivePackagesGuard {
    pub(crate) fn enter(packages: &[&str], shared: blaze_own::SharedAlloc<'static>) -> Self {
        Self::enter_with_tests(packages, true, shared)
    }

    pub(crate) fn enter_with_tests(packages: &[&str], include_tests: bool, shared: blaze_own::SharedAlloc<'static>) -> Self {
        let next = if packages.is_empty() {
            None
        } else {
            let mut list = GuardedVec::with_capacity_in(packages.len(), shared.local());
            for s in packages {
                list.push(blaze_own::String::from_str_in(s, shared));
            }
            Some(list)
        };
        let (prev, prev_include_tests) = ACTIVE_CLI_SCOPE.with(|cell| {
            let mut borrowed = cell.borrow_mut();
            let prev = core::mem::replace(&mut borrowed.packages, next);
            let prev_include_tests = core::mem::replace(&mut borrowed.include_tests, include_tests);
            (prev, prev_include_tests)
        });
        Self { prev, prev_include_tests }
    }
}

impl Drop for ActivePackagesGuard {
    fn drop(&mut self) {
        let prev = self.prev.take();
        let prev_include_tests = self.prev_include_tests;
        ACTIVE_CLI_SCOPE.with(|cell| {
            let mut borrowed = cell.borrow_mut();
            borrowed.packages = prev;
            borrowed.include_tests = prev_include_tests;
        });
    }
}

/// Whether the active command includes test targets and selected roots' `[dev-dependencies]`
/// (`true` for `blaze check` / `blaze test`, `false` for `blaze build` / `blaze run`).
pub(crate) fn active_include_tests() -> bool {
    ACTIVE_CLI_SCOPE.with(|cell| cell.borrow().include_tests)
}

/// Returns the active command's `-p` / `--package` selections copied into `frame`, empty when
/// the whole workspace is selected.
pub(crate) fn active_packages<'f>(frame: &'f Frame) -> GuardedVec<'f, &'f str> {
    ACTIVE_CLI_SCOPE.with(|cell| {
        let borrowed = cell.borrow();
        let Some(pkgs) = borrowed.packages.as_ref() else {
            return GuardedVec::new_in(frame.arena().alloc());
        };
        let mut out = GuardedVec::with_capacity_in(pkgs.len(), frame.arena().alloc());
        for pkg in pkgs.iter() {
            out.push(&*frame.alloc_str(pkg.as_str()));
        }
        out
    })
}

/// Whether all `-p` selectors are plain package names or simple `*`/`?` globs (no Cargo PkgID
/// `@`/`/`/`:` specifiers or `[...]` character classes). Complex selectors safely fall back to
/// unscoped workspace resolution.
pub(crate) fn all_selectors_simple(selectors: &[&str]) -> bool {
    selectors.iter().all(|s| !s.is_empty() && !s.bytes().any(|b| matches!(b, b'@' | b':' | b'/' | b'[')))
}

/// Matches a `-p` package selector (exact name or simple `*`/`?` glob) against a package name.
pub(crate) fn package_selector_matches(spec: &str, name: &str) -> bool {
    if !spec.bytes().any(|b| matches!(b, b'*' | b'?')) {
        return spec == name;
    }
    glob_match(spec.as_bytes(), name.as_bytes())
}

fn glob_match(pat: &[u8], text: &[u8]) -> bool {
    let (mut p, mut t) = (0usize, 0usize);
    let (mut star_p, mut star_t) = (None, 0usize);
    while let Some(&tb) = text.get(t) {
        match pat.get(p).copied() {
            Some(pb) if pb == b'?' || pb == tb => {
                p += 1;
                t += 1;
            }
            Some(b'*') => {
                star_p = Some(p);
                p += 1;
                star_t = t;
            }
            Some(_) | None => {
                if let Some(sp) = star_p {
                    p = sp + 1;
                    star_t += 1;
                    t = star_t;
                } else {
                    return false;
                }
            }
        }
    }
    while pat.get(p) == Some(&b'*') {
        p += 1;
    }
    p == pat.len()
}

/// Normalizes a `--manifest-path` CLI argument to its anchor-relative start directory
/// (e.g. `"Cargo.toml"` / `"./Cargo.toml"` -> `""`, `"apps/Cargo.toml"` / `"./apps/Cargo.toml"` -> `"apps"`).
/// Refuses empty, rooted (`/..`), parent-escaping (`..`), or non-`Cargo.toml` paths by name (Rule 3).
pub(crate) fn manifest_start_dir<'f>(manifest_path: &str, frame: &'f Frame) -> Result<&'f str, CliError> {
    if manifest_path.is_empty() {
        return Err(CliError::Usage("--manifest-path requires a path to a `Cargo.toml` file"));
    }
    if manifest_path.starts_with('/') {
        return Err(CliError::Usage("--manifest-path must be relative to the checkout root (no leading `/`)"));
    }
    let alloc = frame.arena().alloc();
    let mut parts: Scratch<'_, &str> = with alloc = alloc { Scratch::new() };
    for part in manifest_path.split('/') {
        if part.is_empty() || part == "." {
            continue;
        }
        if part == ".." {
            return Err(CliError::Usage("--manifest-path cannot contain `..` (must stay beneath the checkout root)"));
        }
        with alloc = alloc { parts.push(part); }
    }
    if parts.last().copied() != Some("Cargo.toml") {
        return Err(CliError::Usage("--manifest-path must name a `Cargo.toml` file"));
    }
    parts.pop();
    if parts.is_empty() {
        return Ok("");
    }
    let total = parts.iter().map(|p| p.len()).sum::<usize>() + parts.len().saturating_sub(1);
    let mut joined = blaze_own::String::with_capacity_in(total, frame);
    for (idx, part) in parts.iter().enumerate() {
        if idx > 0 {
            joined.push('/');
        }
        joined.push_str(part);
    }
    Ok(joined.into_bump_str())
}

/// The anchor-relative lockfile path for a workspace rooted at `root_dir` (`""` -> `"Cargo.lock"`,
/// `"apps"` -> `"apps/Cargo.lock"`).
pub(crate) fn lock_path_for<'f>(root_dir: &str, frame: &'f Frame) -> &'f str {
    if root_dir.is_empty() {
        return LOCK;
    }
    let mut joined = blaze_own::String::with_capacity_in(root_dir.len() + 1 + LOCK.len(), frame);
    joined.push_str(root_dir);
    joined.push('/');
    joined.push_str(LOCK);
    joined.into_bump_str()
}

/// Parent directory of a manifest path returned by `Layout` (`"Cargo.toml"` -> `""`,
/// `"apps/Cargo.toml"` -> `"apps"`).
fn manifest_parent(path: &str) -> &str {
    match path.strip_suffix("Cargo.toml") {
        Some("") => "",
        Some(dir) => dir.strip_suffix('/').unwrap_or(dir),
        None => "",
    }
}

/// 9: hashes whether `[workspace.metadata.blaze] warnings-as-errors` escalated a Blaze-edition
/// external dependency finding on this member so toggling escalation moves affected members'
/// units output (rule 21) without invalidating clean or Rust-edition members;
/// 8: a member named in `std-vendored-upstream` meets the gate as [`StdMet::VendoredUpstream`];
/// 7: any Rust-edition library is decided by its root marks ([`StdMet::CoreOnly`] beside
/// [`StdMet::BelowBstd`]), and a shipped `blaze::std_use` hatch in the root refuses it;
/// 6: the member's [`StdGate`] (why it meets `[workspace.metadata.blaze] std = "bstd"`, or that
/// it does not) in place of the bare policy flag, a crate below bstd its own answer (rule 21);
/// 5: includes the workspace `std` policy flag for the member; 4: a member's units list the
/// units of each workspace member it depends on (`member_units`).
const UNITS_OUT_DOMAIN: &str = "blaze-cli units out 9";
/// The package name of bstd: a workspace member of this name is the crate whose own dependency
/// closure is "below bstd" ([`below_bstd`]). The spelling graph.rs `toolchain_line` knows bstd's
/// package by.
const BSTD_PACKAGE: &str = "blaze-std";
const MEMBER_SOURCE_DOMAIN: &str = "blaze-cli member source 1";
/// Passes the layout may ask for: the depth of its search (root, globs, path dependencies,
/// target directories), far under this on any workspace (rule 18).
const MOST_PASSES: usize = 64;

/// A row in the packed workspace's member directory, in manifest-name order.
#[derive(Clone, Copy)]
pub(crate) struct MemberIdx(usize);

/// The workspace root's Units payload. The directory holds each member's subject, exact
/// early-cutoff digest, and cumulative byte end in the adjoining slab of listed records.
#[derive(Clone, Copy)]
pub(crate) struct WorkspaceUnits<'a> {
    directory: &'a [u8],
    slab: &'a [u8],
}

impl<'a> WorkspaceUnits<'a> {
    const MAGIC: [u8; 4] = *b"BWU1";
    const ROW: usize = 68;

    fn pack<'b>(members: &[(Name, Made<'_>)], source: ContentId) -> Result<Scratch<'b, u8>, CliError> using alloc: Alloc<'b> {
        let overflow = || CliError::Text { what: "the packed workspace units exceed the record's size limit" };
        let count = u32::try_from(members.len()).map_err(|_| overflow())?;
        let directory_end = Self::directory_end(members.len()).ok_or_else(overflow)?;
        let mut order = Scratch::with_capacity(members.len());
        order.extend_from_iter(members.iter());
        order.sort_unstable_by_key(|(name, _)| *name);
        if order.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err(CliError::Text { what: "the packed workspace units list a member manifest twice" });
        }
        let mut bytes = Scratch::with_capacity(directory_end);
        bytes.extend_from_slice(&Self::MAGIC);
        bytes.extend_from_slice(&count.to_le_bytes());
        bytes.resize(directory_end, 0);
        let mut findings = Scratch::new();
        for (i, (name, made)) in order.iter().copied().enumerate() {
            findings.clear();
            for &(rule, start, end, at, to) in made.findings.iter() {
                let message = made.messages.get(at..to).ok_or(CliError::Text { what: "invalid member finding span" })?;
                findings.push(blaze_drive::Finding { rule, start, end, message });
            }
            let listed = blaze_drive::record::Listed { parts: &made.parts, paths: &[], findings: &findings };
            let record = blaze_drive::record::write_listed(*name, source, made.out, &made.reads, &listed, made.payload_bytes()?, alloc);
            bytes.extend_from_slice(&record);
            let end = u32::try_from(bytes.len() - directory_end).map_err(|_| overflow())?;
            let row = bytes.get_mut(8 + i * Self::ROW..8 + (i + 1) * Self::ROW).ok_or_else(overflow)?;
            row[..32].copy_from_slice(&name.subject.0);
            row[32..64].copy_from_slice(&made.out.0);
            row[64..].copy_from_slice(&end.to_le_bytes());
        }
        Ok(bytes)
    }

    fn directory_end(count: usize) -> Option<usize> {
        count.checked_mul(Self::ROW)?.checked_add(8)
    }

    fn error(at: usize, why: WireWhy) -> WireError {
        WireError { what: "workspace units", at: u32::try_from(at).unwrap_or(u32::MAX), why }
    }

    pub(crate) fn open(bytes: &'a [u8]) -> Result<Self, WireError> {
        if bytes.get(..4) != Some(&Self::MAGIC) {
            return Err(Self::error(0, WireWhy::Magic));
        }
        let count = bytes.get(4..8).ok_or_else(|| Self::error(4, WireWhy::Short))?;
        let count = u32::from_le_bytes(count.try_into().map_err(|_| Self::error(4, WireWhy::Short))?);
        let end = Self::directory_end(bstd::int::idx(count)).filter(|&end| end <= bytes.len())
            .ok_or_else(|| Self::error(4, WireWhy::Count(count)))?;
        let packed = Self { directory: &bytes[8..end], slab: &bytes[end..] };
        let mut prev_subject = None;
        let mut prev_end = 0;
        for (i, row) in packed.directory.chunks_exact(Self::ROW).enumerate() {
            let subject = &row[..32];
            if prev_subject.map_or(false, |prev| prev >= subject) {
                return Err(Self::error(8 + i * Self::ROW, WireWhy::Unsorted));
            }
            let to = Self::end(row)?;
            if to <= prev_end || to > packed.slab.len() {
                return Err(Self::error(8 + i * Self::ROW + 64, WireWhy::Short));
            }
            prev_subject = Some(subject);
            prev_end = to;
        }
        if prev_end != packed.slab.len() {
            return Err(Self::error(end + prev_end, WireWhy::Trailing));
        }
        Ok(packed)
    }

    fn len(self) -> usize {
        self.directory.len() / Self::ROW
    }

    fn row(self, idx: MemberIdx) -> Option<&'a [u8]> {
        let start = idx.0.checked_mul(Self::ROW)?;
        self.directory.get(start..start.checked_add(Self::ROW)?)
    }

    fn end(row: &[u8]) -> Result<usize, WireError> {
        let bytes = row.get(64..).and_then(|end| end.try_into().ok()).ok_or_else(|| Self::error(64, WireWhy::Short))?;
        Ok(bstd::int::idx(u32::from_le_bytes(bytes)))
    }

    pub(crate) fn index(self, name: Name) -> Option<MemberIdx> {
        if name.kind != blaze_drive::Kind::Units {
            return None;
        }
        let mut lo = 0;
        let mut hi = self.len();
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            match self.row(MemberIdx(mid))?.get(..32)?.cmp(&name.subject.0) {
                core::cmp::Ordering::Less => lo = mid + 1,
                core::cmp::Ordering::Greater => hi = mid,
                core::cmp::Ordering::Equal => return Some(MemberIdx(mid)),
            }
        }
        None
    }

    pub(crate) fn out(self, idx: MemberIdx) -> Result<ContentId, WireError> {
        let digest = self.row(idx).and_then(|row| row.get(32..64)).ok_or_else(|| Self::error(32, WireWhy::Short))?;
        Ok(ContentId(digest.try_into().map_err(|_| Self::error(32, WireWhy::Short))?))
    }

    pub(crate) fn member(self, idx: MemberIdx) -> Result<blaze_drive::record::WholeView<'a>, WireError> {
        let row = self.row(idx).ok_or_else(|| Self::error(8, WireWhy::Short))?;
        let start = match idx.0.checked_sub(1) {
            Some(prev) => Self::end(self.row(MemberIdx(prev)).ok_or_else(|| Self::error(8, WireWhy::Short))?)?,
            None => 0,
        };
        let bytes = self.slab.get(start..Self::end(row)?).ok_or_else(|| Self::error(start, WireWhy::Short))?;
        let member = blaze_drive::record::open(bytes)?;
        match member {
            blaze_drive::record::Stored::Whole(member)
                if member.name.kind == blaze_drive::Kind::Units && member.name.subject.0 == row[..32] && member.out == self.out(idx)? => Ok(member),
            blaze_drive::record::Stored::Whole(_) | blaze_drive::record::Stored::Shape(_) => Err(Self::error(start, WireWhy::Magic)),
        }
    }
}

/// The layout's answer, as the units records it makes: the root's, and each member's by its
/// manifest's units name.
pub struct Laid<'f> {
    pub root: Made<'f>,
    pub members: GuardedVec<'f, (Name, Made<'f>)>,
    /// Each non-member checkout path package's crate root path (checkout-relative) and source
    /// edition byte, from `[patch.*]` and excluded/transitive path dependencies: used to outline
    /// reached non-member checkout crates as sweep leaves without checking them as members.
    pub path_roots: GuardedVec<'f, (&'f str, u8)>,
    /// The workspace's `Cargo.lock` planned (fetch.rs): `None` when there is none, or when it
    /// is refused (then a [`crate::fetch::LOCK_UNREAD`] finding on the root's units).
    pub lock: Option<crate::fetch::Lockfile<'f>>,
    /// The members matched to the lock (graph.rs): `None` with no lock, or when the match is
    /// refused (then a [`crate::fetch::LOCK_UNREAD`] finding on the root's units).
    pub parts: Option<crate::graph::Parts>,
    /// The `UnitGraph` job, made from `parts` once the units' source is known (main.rs).
    pub graph: Option<crate::graph::Graph<'f>>,
    /// The `rustflags` of the checkout's cargo config (graph.rs `rustflags_config`), each file a
    /// row the layout read: what `graph::target_of` gives the units' cfg.
    pub rustflags: blaze_manifest::rustflags::RustflagsConfig<'static>,
    /// Candidate declared dependencies of each workspace member, for unused-dependency detection
    /// (unused_deps.rs).
    pub(crate) member_deps: GuardedVec<'f, crate::unused_deps::MemberDeps<'f>>,
    /// Sorted manifest [`Name`]s of workspace members reachable from the active `-p` / `--package`
    /// selection (`None` when the whole workspace is in scope): guarantees scoped file-walk
    /// pruning even when `UnitGraph` construction is unavailable (e.g. `LOCK_UNREAD`).
    pub(crate) selected_members: Option<GuardedVec<'f, Name>>,
}

impl Laid<'_> {
    /// Whether the command has a unit graph: the lock matched (`parts`), whether or not `main`
    /// made the graph's job from it yet. A layout read late (a task's, when nothing the layout
    /// read moved) has its `parts` and no `graph`: the graph's record is then found by the last
    /// answer's row, and its absence is no fact of the workspace (rule 26: the edited home and
    /// a fresh one give one answer).
    pub fn has_graph(&self) -> bool {
        self.graph.is_some() || self.parts.is_some()
    }

    /// The layout half of the standing graph proof. It includes every units record's output and
    /// name in layout order, so a removed member or a changed manifest cannot reuse an old plan
    /// directory under the same graph source.
    pub(crate) fn plan_source(&self) -> ContentId {
        let mut hash = blaze_ids::Hasher::new("blaze-cli standing plan layout 1");
        hash.update(&self.root.name.subject.0).update(&self.root.out.0);
        for (name, member) in self.members.iter() {
            hash.update(&name.subject.0).update(&member.out.0);
        }
        hash.finish()
    }
}

/// Read the workspace's layout from the checkout's root: every manifest and listing it asks for
/// is pushed onto `rows`.
pub fn lay<'f, 'l>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    stamps: &impl Stamps,
    rows: &mut Rows<'_>,
    // The toolchain the command opens, given by `main`: in the units' output (rule 75).
    toolchain: blaze_toolchain::ToolchainId,
    // The process's heap, handed from `main`: the lock and its plan are kept on it.
    heap: &'static blaze_own::Heap,
    frame: &'f Frame,
    alloc: Alloc<'l>,
) -> Result<Laid<'f>, CliError> {
    let manifest_path = active_manifest_path(frame);
    lay_with_manifest(cx, root, stamps, rows, toolchain, heap, frame, alloc, manifest_path)
}

/// Read the workspace's layout from the checkout's root, starting at `manifest_path` when given
/// (e.g. `Some("apps/Cargo.toml")` anchors `Layout` at `.` with `start = "apps"` and reads
/// `"apps/Cargo.lock"` so `../crates/*` path dependencies resolve inside the anchor).
#[expect(clippy::too_many_arguments, reason = "layout sweep handles, toolchain, heap, frame, alloc and optional manifest_path")]
pub fn lay_with_manifest<'f, 'l>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    stamps: &impl Stamps,
    rows: &mut Rows<'_>,
    // The toolchain the command opens, given by `main`: in the units' output (rule 75).
    toolchain: blaze_toolchain::ToolchainId,
    // The process's heap, handed from `main`: the lock and its plan are kept on it.
    heap: &'static blaze_own::Heap,
    frame: &'f Frame,
    alloc: Alloc<'l>,
    manifest_path: Option<&str>,
) -> Result<Laid<'f>, CliError> {
    let cx = cx.span("units: the workspace's layout");
    let start = match manifest_path {
        Some(path) => manifest_start_dir(path, frame)?,
        None => "",
    };
    // Each manifest answered, in the order answered (a `ManifestId` is its index): its path,
    // its text ("" when none is there) and whether one is.
    let arena = frame.arena();
    let mut paths = sweep::CapTexts::new();
    let mut texts = sweep::CapTexts::new();
    let mut present: Scratch<'_, bool> = with alloc = alloc { Scratch::new() };
    let laid = (|| -> Result<Result<layout::Units<'l>, LayoutError<'l>>, CliError> {
        // The workspace's own members read their test, example and bench targets, and the
        // workspace's root `[patch.*]` and excluded/transitive path packages are discovered too;
        // a fetched dependency's layout never reads either.
        let mut layout = match Layout::new(start, alloc) {
            Ok(layout) => layout.with_test_targets().with_path_packages(),
            Err(error) => return Ok(Err(error)),
        };
        for _ in 0..MOST_PASSES {
            let needs = match layout.pass() {
                Err(error) => return Ok(Err(error)),
                Ok(Pass::Done(units)) => return Ok(Ok(units)),
                Ok(Pass::Need(needs)) => needs,
            };
            for need in needs.iter() {
                match need {
                    Need::Manifest(path) => {
                        let path = path.as_str();
                        let mut text = Bytes::new_in(frame, "a manifest");
                        let found = sweep::read_manifest(&cx, root, stamps, path, rows, &mut text)?;
                        let text = match found {
                            true => Some(core::str::from_utf8(text.as_slice()).map_err(|_| CliError::Text { what: "a manifest is not UTF-8" })?),
                            false => None,
                        };
                        // A path asked again is answered once (the layout keeps the first).
                        if !paths.iter().any(|known| known == path) {
                            paths.try_push(&arena, path).map_err(|_| CliError::Text { what: "cannot store workspace manifest paths in the 32-bit text slab" })?;
                            texts.try_push(&arena, text.unwrap_or("")).map_err(|_| CliError::Text { what: "cannot store workspace manifests in the 32-bit text slab" })?;
                            with alloc = alloc { present.push(found); }
                        }
                        if let Err(error) = layout.manifest(path, text) {
                            return Ok(Err(error));
                        }
                    }
                    Need::Listing(dir) => {
                        let dir = dir.as_str();
                        let listing = sweep::read_listing(&cx, root, stamps, dir, rows, frame)?;
                        let entries: Option<Scratch<'_, Entry<'_>>> = listing.as_ref().map(|listing| {
                            let mut entries = with alloc = alloc { Scratch::with_capacity(listing.len()) };
                            with alloc = alloc { entries.extend_from_iter(listing.entries().map(|(name, is_dir)| Entry { name, is_dir })); }
                            entries
                        });
                        layout.listing(dir, entries.as_ref().map(|items| items.as_slice()));
                    }
                }
            }
        }
        Err(CliError::Text { what: "the workspace's layout asked for more than 64 passes" })
    })()?;
    let mut members = GuardedVec::new_in(arena.alloc());
    let mut path_roots: GuardedVec<'f, (&'f str, u8)> = GuardedVec::new_in(arena.alloc());
    let mut member_deps: GuardedVec<'f, crate::unused_deps::MemberDeps<'f>> = GuardedVec::new_in(frame.arena().alloc());
    let mut root_made = Made::new_in(Name::units(), frame);
    let mut facts = None;
    let mut laid_units: Option<layout::Units<'l>> = None;
    let mut manifest_reach: Option<SelectedReach<'f>> = None;
    let mut selected_members: Option<GuardedVec<'f, Name>> = None;
    match laid {
        Ok(units) => {
            let invalid_manifest = || CliError::Text { what: "invalid manifest index in the workspace layout" };
            let root_text = texts.get(bstd::int::idx(units.root.0)).ok_or_else(invalid_manifest)?;
            member_deps = crate::unused_deps::extract_from_layout(&units, &paths, &texts, root_text, frame)?;
            let workspace_policy = parse_root_workspace_policy(root_text, &mut root_made, frame);
            manifest_reach = reachable_for_selected_packages(&units, None, None, frame);
            if let Some(reach) = manifest_reach.as_ref() {
                let mut picked = GuardedVec::new_in(frame.arena().alloc());
                for (idx, member) in units.members.iter().enumerate() {
                    if reach.members.get(idx).copied().unwrap_or(false) {
                        picked.push(Name::manifest(paths.get(bstd::int::idx(member.manifest.0)).ok_or_else(invalid_manifest)?.as_bytes()));
                    }
                }
                picked.sort_unstable();
                picked.dedup();
                selected_members = Some(picked);
            }
            // With no dependency outside the workspace and the toolchain (within the active `-p`
            // cone when scoped) there is no external lock dependency: the lock is not read
            // (nothing in it can change the answer), so a stale one costs nothing and a lock edit
            // moves no key. Then the members' own lock stands in (graph.rs `members_lock`): the
            // graph and the names world are the toolchain's crates and the local packages alone.
            let own = match crate::graph::reaches_outside(&units, manifest_reach.as_ref().map(SelectedReach::as_graph_scope)) {
                true => None,
                false => Some(crate::graph::members_lock(&units, frame)),
            };
            facts = Some((crate::graph::Members::of(&units, heap), own));
            // Outside dependencies are read by the unit-graph job (unit_graph_task), which
            // fetches what the roots reach: nothing is said of them here. A member's units list
            // the units of each member it depends on, at the source the root lists them by, so
            // they are made dependencies first ([`deps_first`]).
            let mut listed: Scratch<'_, Option<(Name, ContentId)>> = with alloc = alloc { Scratch::with_capacity(units.members.len()) };
            with alloc = alloc { listed.extend_from_iter(units.members.iter().map(|_| None)); }
            let mut made_of: Scratch<'_, Option<Made<'f>>> = with alloc = alloc { Scratch::with_capacity(units.members.len()) };
            with alloc = alloc { made_of.extend_from_iter(units.members.iter().map(|_| None)); }
            let below = below_bstd(&units.members, alloc)?;
            for k in deps_first(&units.members, alloc)?.iter().copied() {
                let invalid = || CliError::Text { what: "invalid member index in the layout's dependency order" };
                let member = units.members.get(k).ok_or_else(invalid)?;
                let id = bstd::int::idx(member.manifest.0);
                let gate = match std_look(&workspace_policy, member, *below.get(k).ok_or_else(invalid)?) {
                    StdLook::Decided(gate) => gate,
                    // A Rust-edition library off the list: its root's inner attributes decide.
                    // The root is one of the layout's reads (a row), so an edit to it moves the
                    // units' source and this record is made again (rule 21): the cost is a
                    // re-lay on an edit to such a root. Only these roots are read here, every
                    // other file is the walk's.
                    StdLook::Root { root: lib_root, below } => {
                        let mut text = Bytes::new_in(frame, "the library root of a crate that meets the std gate by its root marks");
                        match sweep::read_root_marks(&cx, root, stamps, lib_root, rows, &mut text)? {
                            false => StdGate::RootUnread(RootUnread::Absent),
                            true => match core::str::from_utf8(text.as_slice()) {
                                Ok(text) => root_marks_gate(text, below),
                                Err(_) => StdGate::RootUnread(RootUnread::NotUtf8),
                            },
                        }
                    }
                };
                let member_policy = MemberPolicy { gate, warnings_as_errors: workspace_policy.warnings_as_errors };
                let name = Name::manifest(paths.get(id).ok_or_else(invalid_manifest)?.as_bytes());
                let text = texts.get(id).ok_or_else(invalid_manifest)?;
                let made = member_units(name, member, text, toolchain, member_policy, (&units.members[..], &listed[..]), frame)?;
                *listed.get_mut(k).ok_or_else(invalid)? = Some((made.name, member_source(&made)?));
                *made_of.get_mut(k).ok_or_else(invalid)? = Some(made);
            }
            for made in made_of.iter_mut() {
                let Some(made) = made.take() else { return Err(CliError::Text { what: "a member's units were not made in the layout's dependency order (units.rs `deps_first`)" }) };
                root_made.parts.push(Part { name: made.name, locate: Locate::Source(member_source(&made)?), place: 0 });
                members.push((made.name, made));
            }
            // Non-member path packages: keep each target root's edition for the file walk.
            for pkg in units.path_packages.iter() {
                let edition = crate::work::FileEdition::of_package(pkg.edition).byte();
                for target in pkg.lib.iter().chain(pkg.bins.iter()).chain(pkg.build.iter()) {
                    path_roots.push((frame.alloc_str(target.root.as_str()), edition));
                }
            }
            laid_units = Some(units);
        }
        // A refusal is a finding on the line it names: the root's, or a member's whose own
        // units then hold it.
        Err(error) => {
            let (manifest, span) = place_of(&error);
            let at = span.map_or((0, 0), |span| (span.start, span.end));
            let emit = |made: &mut Made<'f>| match &error {
                LayoutError::BlazeEditionBuildScript { package, root, .. } => {
                    made.find(BLAZE_EDITION_BUILD_SCRIPT, at, &[package.as_str(), "\x1f", root.as_str()]);
                }
                LayoutError::BlazeEditionProcMacro { package, .. } => {
                    made.find(BLAZE_EDITION_PROC_MACRO, at, &[package.as_str()]);
                }
                LayoutError::Expected { .. } | LayoutError::NoPackageName { .. } | LayoutError::NotARoot { .. }
                | LayoutError::Edition { .. } | LayoutError::NotInherited { .. } | LayoutError::OutsideAnchor { .. }
                | LayoutError::Pattern { .. } | LayoutError::RecursiveGlob { .. } | LayoutError::NoTargetFile { .. }
                | LayoutError::AmbiguousTarget { .. } | LayoutError::GitReferences { .. } | LayoutError::GitAndPath { .. }
                | LayoutError::Underscored { .. } | LayoutError::Target { .. } | LayoutError::DuplicateName { .. }
                | LayoutError::Toml { .. } | LayoutError::NoManifest { .. } | LayoutError::NotAPackage { .. }
                | LayoutError::NotAMember { .. } => made.find(UNREAD, at, &[refusal(&error, frame).as_str()]),
            };
            match manifest.filter(|id| *id != 0 && present.get(bstd::int::idx(*id)).copied() == Some(true)) {
                None => emit(&mut root_made),
                Some(id) => {
                    let path = paths.get(bstd::int::idx(id)).ok_or(CliError::Text { what: "invalid manifest index in a layout refusal" })?;
                    let name = Name::manifest(path.as_bytes());
                    let mut made = Made::new_in(name, frame);
                    emit(&mut made);
                    made.out = parts_out(&made.parts);
                    root_made.parts.push(Part { name, locate: Locate::Source(member_source(&made)?), place: 0 });
                    members.push((name, made));
                }
            }
        }
    }
    // The lock, when a member reaches outside: one of the layout's reads, so an edit to it
    // moves the units' source. When `--manifest-path` starts at a nested workspace (e.g.
    // `apps/Cargo.toml`), the lock lives beside that workspace root (`apps/Cargo.lock`).
    let lock_dir = laid_units
        .as_ref()
        .and_then(|units| units.manifests.get(bstd::int::idx(units.root.0)))
        .map(|manifest| manifest_parent(manifest.as_str()))
        .unwrap_or(start);
    let lock_path = lock_path_for(lock_dir, frame);
    let has_external_path_pkgs = match manifest_reach.as_ref() {
        Some(reach) => reach.paths.iter().any(|&reached| reached),
        None => laid_units.as_ref().map_or(false, |u| !u.path_packages.is_empty()),
    };
    let mut text = Bytes::new_in(frame, "Cargo.lock");
    let lock_text: Option<&[u8]> = match &facts {
        None => None,
        Some((_, Some(own))) if !has_external_path_pkgs => {
            // The members' own lock names the workspace the save keeps its base by
            // (engine_answer.rs `BASES_ROOT`).
            rows.members_read(own, frame);
            Some(own)
        }
        Some((_, Some(own))) => match sweep::read_manifest(&cx, root, stamps, lock_path, rows, &mut text)? {
            true => Some(frame.alloc_slice_copy(text.as_slice())),
            false => {
                rows.members_read(own, frame);
                Some(own)
            }
        },
        Some((_, None)) => match sweep::read_manifest(&cx, root, stamps, lock_path, rows, &mut text)? {
            false => None,
            true => Some(frame.alloc_slice_copy(text.as_slice())),
        },
    };
    let lock = match lock_text {
        None => None,
        Some(lock_text) => match crate::fetch::Lockfile::read(lock_text, heap, frame) {
            Ok(lock) => Some(lock),
            Err(words) => {
                root_made.find(crate::fetch::LOCK_UNREAD, (0, 0), &[words.as_str()]);
                None
            }
        },
    };
    let parts = match (facts, &lock) {
        (Some((facts, _)), Some(lockfile)) => match facts.locked(lockfile.lock, manifest_reach.as_ref().map(|r| r.members.as_slice())) {
            Ok(parts) => Some(parts),
            Err(unlocked) => {
                let words = blaze_own::text::format(frame, core::format_args!("{unlocked}"));
                root_made.find(crate::fetch::LOCK_UNREAD, (0, 0), &[words.as_str()]);
                None
            }
        },
        (None, _) | (Some(_), None) => None,
    };
    if let Some(units) = &laid_units {
        emit_macro_files(&cx, root, stamps, units, lock.as_ref(), parts.as_ref(), rows, frame)?;
    }
    // The cargo config's rustflags: its files are the layout's reads, so an edit to one moves the
    // units' source and lays the graph again (rule 21).
    let rustflags = crate::graph::rustflags_config(&cx, root, lock_dir, stamps, rows, heap, frame)?;
    root_made.parts.sort_unstable_by_key(|part| part.name);
    root_made.parts.dedup_by_key(|part| part.name);
    root_made.out = parts_out(&root_made.parts);
    Ok(Laid { root: root_made, members, path_roots, lock, parts, graph: None, rustflags, member_deps, selected_members })
}

struct SelectedReach<'f> {
    members: GuardedVec<'f, bool>,
    paths: GuardedVec<'f, bool>,
    roots: GuardedVec<'f, bool>,
    include_root_dev: bool,
}

impl SelectedReach<'_> {
    fn as_graph_scope(&self) -> crate::graph::ScopeReach<'_> {
        crate::graph::ScopeReach {
            members: self.members.as_slice(),
            path_packages: self.paths.as_slice(),
            root_members: self.roots.as_slice(),
            include_root_dev: self.include_root_dev,
        }
    }
}

/// Computes the set of workspace members and checkout path packages reachable from the active
/// `-p` / `--package` selection (or `None` when the whole workspace is in scope with tests on).
/// Selected root members walk `Normal | Build` edges — plus `Dev` edges ONLY when
/// [`active_include_tests`] is `true` (`blaze test` / `blaze check`); transitive packages ALWAYS
/// walk `Normal | Build` edges only (never `[dev-dependencies]`), hopping across non-path
/// `Registry | Git` dependencies through `Cargo.lock` so `[patch.*]` checkout crates reached
/// through registry deps stay included (Rule 21).
fn reachable_for_selected_packages<'a, 'f>(
    units: &'a layout::Units<'_>,
    lock: Option<&'a crate::fetch::Lockfile<'_>>,
    parts: Option<&'a crate::graph::Parts>,
    frame: &'f Frame,
) -> Option<SelectedReach<'f>> {
    let selected = active_packages(frame);
    let include_root_dev = active_include_tests()
        || matches!(
            blaze_unit_graph::Resolver::of(units.resolver.as_ref().map(|(text, _)| text.as_str()), units.root_edition),
            Ok(blaze_unit_graph::Resolver::V1)
        );
    if selected.is_empty() || !all_selectors_simple(&selected) {
        return None;
    }
    let all_matched = selected
        .iter()
        .all(|sel| units.members.iter().any(|m| package_selector_matches(sel, m.name.as_str())));
    if !all_matched {
        return None;
    }
    let mut reach_members = GuardedVec::with_capacity_in(units.members.len(), frame.arena().alloc());
    reach_members.resize(units.members.len(), false);
    let mut reach_paths = GuardedVec::with_capacity_in(units.path_packages.len(), frame.arena().alloc());
    reach_paths.resize(units.path_packages.len(), false);
    let mut root_members = GuardedVec::with_capacity_in(units.members.len(), frame.arena().alloc());
    root_members.resize(units.members.len(), false);

    // `(is_path, idx, is_root)`
    let alloc = frame.arena().alloc();
    let mut stack: Scratch<'_, (bool, usize, bool)> = with alloc = alloc { Scratch::new() };
    let mut root_count = 0usize;
    for (idx, m) in units.members.iter().enumerate() {
        if selected.iter().any(|sel| package_selector_matches(sel, m.name.as_str())) {
            let slot = reach_members.get_mut(idx)?;
            *slot = true;
            if let Some(rslot) = root_members.get_mut(idx) {
                *rslot = true;
            }
            with alloc = alloc { stack.push((false, idx, true)); }
            root_count += 1;
        }
    }
    if root_count == 0 || (include_root_dev && root_count == units.members.len()) {
        return None;
    }

    let mut dir_of_lock: Scratch<'_, Option<&'a str>> = with alloc = alloc { Scratch::new() };
    let mut seen_lock: Scratch<'_, bool> = with alloc = alloc { Scratch::new() };
    let mut lock_stack: Scratch<'_, blaze_manifest::lock::LockId> = with alloc = alloc { Scratch::new() };
    if let (Some(lockfile), Some(parts)) = (lock, parts) {
        let pkg_count = lockfile.lock.packages.len();
        with alloc = alloc { dir_of_lock.resize(pkg_count, None); }
        for entry in parts.member_dirs().iter() {
            if let Some(slot) = dir_of_lock.get_mut(entry.id.index()) {
                *slot = Some(entry.dir.as_str());
            }
        }
        with alloc = alloc { seen_lock.resize(pkg_count, false); }
    }

    let push_checkout = |is_path: bool, idx: usize, reach_m: &mut [bool], reach_p: &mut [bool], stk: &mut Scratch<'_, (bool, usize, bool)>| {
        let slot = if is_path { reach_p.get_mut(idx) } else { reach_m.get_mut(idx) };
        if let Some(slot) = slot.filter(|slot| !**slot) {
            *slot = true;
            with alloc = alloc { stk.push((is_path, idx, false)); }
        }
    };

    loop {
        while let Some((is_path, idx, is_root)) = stack.pop() {
            let Some(pkg) = (if is_path { units.path_packages.get(idx) } else { units.members.get(idx) }) else {
                continue;
            };
            let lock_pkg = lock.zip(parts).and_then(|(lf, p)| {
                let entry = p.member_dirs().iter().find(|e| e.dir.as_str() == pkg.dir.as_str())?;
                lf.lock.packages.get(entry.id.index())
            });
            for dep in pkg.dependencies.iter() {
                if dep.kind == blaze_manifest::layout::DepKind::Dev && (!is_root || !include_root_dev) {
                    continue;
                }
                match &dep.source {
                    blaze_manifest::layout::Source::Member(m_idx) => {
                        push_checkout(false, *m_idx, &mut reach_members, &mut reach_paths, &mut stack);
                    }
                    blaze_manifest::layout::Source::Path(dir) => {
                        if let Some(p_idx) = units.path_packages.iter().position(|p| p.dir.as_str() == dir.as_str()) {
                            push_checkout(true, p_idx, &mut reach_members, &mut reach_paths, &mut stack);
                        } else if let Some(m_idx) = units.members.iter().position(|m| m.dir.as_str() == dir.as_str()) {
                            push_checkout(false, m_idx, &mut reach_members, &mut reach_paths, &mut stack);
                        }
                    }
                    Source::Registry { .. } | Source::Git { .. } | Source::Outside(_) => {
                        if let (Some(lockfile), Some(lpkg)) = (lock, lock_pkg) {
                            for &child in lpkg.deps.iter() {
                                if lockfile.lock.packages.get(child.index()).map_or(false, |p| p.name.as_str() == dep.package.as_str()) {
                                    let slot = seen_lock.get_mut(child.index())?;
                                    if *slot {
                                        continue;
                                    }
                                    *slot = true;
                                    with alloc = alloc { lock_stack.push(child); }
                                }
                            }
                        }
                    }
                }
            }
        }
        if lock_stack.is_empty() {
            break;
        }
        while let Some(id) = lock_stack.pop() {
            if let Some(Some(dir)) = dir_of_lock.get(id.index()) {
                if let Some(p_idx) = units.path_packages.iter().position(|p| p.dir.as_str() == *dir) {
                    push_checkout(true, p_idx, &mut reach_members, &mut reach_paths, &mut stack);
                } else if let Some(m_idx) = units.members.iter().position(|m| m.dir.as_str() == *dir) {
                    push_checkout(false, m_idx, &mut reach_members, &mut reach_paths, &mut stack);
                }
                continue;
            }
            if let Some(pkg) = lock.and_then(|lockfile| lockfile.lock.packages.get(id.index())) {
                for &dep in pkg.deps.iter() {
                    if let Some(slot) = seen_lock.get_mut(dep.index()).filter(|slot| !**slot) {
                        *slot = true;
                        with alloc = alloc { lock_stack.push(dep); }
                    }
                }
            }
        }
    }
    Some(SelectedReach { members: reach_members, paths: reach_paths, roots: root_members, include_root_dev })
}

/// Emit `LeafKind::MacroFiles` (whole-package files digest) and `LeafKind::MacroFile`
/// (build-script file) sweep rows for workspace members and checkout path packages whose files
/// enter a proc-macro or build-script module key (rule 21), without eagerly sweeping unrelated
/// regular workspace members (rule 60). When `-p` / `--package` selects a subset of workspace
/// members, only proc-macro crates and build scripts reachable from that selection are scanned.
#[expect(clippy::too_many_arguments, reason = "layout sweep handles, resolved layout, lock and parts")]
fn emit_macro_files<'a>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    stamps: &impl Stamps,
    units: &'a layout::Units<'_>,
    lock: Option<&'a crate::fetch::Lockfile<'_>>,
    parts: Option<&'a crate::graph::Parts>,
    rows: &mut Rows<'_>,
    frame: &Frame,
) -> Result<(), CliError> {
    let scoped_reach = reachable_for_selected_packages(units, lock, parts, frame);
    let member_in_scope = |idx: usize| scoped_reach.as_ref().map_or(true, |r| r.members.get(idx).copied().unwrap_or(false));
    let path_in_scope = |idx: usize| scoped_reach.as_ref().map_or(true, |r| r.paths.get(idx).copied().unwrap_or(false));

    // The layout has resolved explicit and implicit build scripts and path
    // proc macros. Their sandboxes and module digests need real checkout paths.
    if let Some(tree) = crate::source_tree::active_source_tree() {
        let mut selected = units.members.iter().enumerate()
            .filter(|(idx, _)| member_in_scope(*idx))
            .chain(units.path_packages.iter().enumerate().filter(|(idx, _)| path_in_scope(*idx)));
        if selected.any(|(_, pkg)| pkg.build.is_some() || pkg.lib.iter().any(|lib| lib.proc_macro)) {
            tree.prepare_native_inputs(cx, root, frame)?;
        }
    }

    let mut whole_dirs: blaze_own::BTreeSet<&'a str, &Frame> = blaze_own::BTreeSet::new_in(frame);
    let alloc = frame.arena().alloc();
    let mut dep_stack: Scratch<'_, (bool, usize)> = with alloc = alloc { Scratch::new() };
    let mut seen_pkgs: blaze_own::BTreeSet<(bool, usize), &Frame> = blaze_own::BTreeSet::new_in(frame);
    let push_pkg = |is_path: bool, idx: usize, seen: &mut blaze_own::BTreeSet<(bool, usize), &Frame>, stack: &mut Scratch<'_, (bool, usize)>| {
        if seen.insert((is_path, idx)) {
            with alloc = alloc { stack.push((is_path, idx)); }
        }
    };
    let push_dep_target = |dep: &blaze_manifest::layout::Dependency<'_>, units: &layout::Units<'_>, seen: &mut blaze_own::BTreeSet<(bool, usize), &Frame>, stack: &mut Scratch<'_, (bool, usize)>| {
        match &dep.source {
            blaze_manifest::layout::Source::Member(idx) => push_pkg(false, *idx, seen, stack),
            blaze_manifest::layout::Source::Path(dir) => {
                if let Some(idx) = units.path_packages.iter().position(|p| p.dir.as_str() == dir.as_str()) {
                    push_pkg(true, idx, seen, stack);
                } else if let Some(idx) = units.members.iter().position(|m| m.dir.as_str() == dir.as_str()) {
                    push_pkg(false, idx, seen, stack);
                }
            }
            Source::Registry { .. } | Source::Git { .. } | Source::Outside(_) => {}
        }
    };
    for (idx, m) in units.members.iter().enumerate() {
        if !member_in_scope(idx) {
            continue;
        }
        if m.lib.iter().any(|lib| lib.proc_macro) {
            push_pkg(false, idx, &mut seen_pkgs, &mut dep_stack);
        }
        if m.build.is_some() {
            for dep in m.dependencies.iter() {
                if dep.kind == blaze_manifest::layout::DepKind::Build {
                    push_dep_target(dep, units, &mut seen_pkgs, &mut dep_stack);
                }
            }
        }
    }
    for (idx, p) in units.path_packages.iter().enumerate() {
        if !path_in_scope(idx) {
            continue;
        }
        if p.lib.iter().any(|lib| lib.proc_macro) {
            push_pkg(true, idx, &mut seen_pkgs, &mut dep_stack);
        }
        if p.build.is_some() {
            for dep in p.dependencies.iter() {
                if dep.kind == blaze_manifest::layout::DepKind::Build {
                    push_dep_target(dep, units, &mut seen_pkgs, &mut dep_stack);
                }
            }
        }
    }
    while let Some((is_path, idx)) = dep_stack.pop() {
        let Some(pkg) = (if is_path { units.path_packages.get(idx) } else { units.members.get(idx) }) else {
            continue;
        };
        whole_dirs.insert(pkg.dir.as_str());
        for dep in pkg.dependencies.iter() {
            if matches!(dep.kind, blaze_manifest::layout::DepKind::Normal | blaze_manifest::layout::DepKind::Build) {
                push_dep_target(dep, units, &mut seen_pkgs, &mut dep_stack);
            }
        }
    }
    // Augment `whole_dirs` from the resolved `Cargo.lock` dependency graph:
    // `LockedPackages::closure_with` walks the full `Cargo.lock` `dependencies` closure
    // (including dev-deps and registry-to-path `[patch.*]` hops) of every reachable proc-macro crate
    // and asks `Place::member_files(LockId)` for every reached `LockSource::Path` package.
    if let (Some(lockfile), Some(parts)) = (lock, parts) {
        let lock = lockfile.lock;
        let checkout_dirs = parts.member_dirs();
        let pkg_count = lock.packages.len();
        let mut dir_of_lock: Scratch<'_, Option<&'a str>> = with alloc = alloc { Scratch::with_capacity(pkg_count) };
        with alloc = alloc { dir_of_lock.resize(pkg_count, None); }
        for entry in checkout_dirs.iter() {
            if let Some(slot) = dir_of_lock.get_mut(entry.id.index()) {
                *slot = Some(entry.dir.as_str());
            }
        }
        let mut seen_lock: Scratch<'_, bool> = with alloc = alloc { Scratch::with_capacity(pkg_count) };
        with alloc = alloc { seen_lock.resize(pkg_count, false); }
        let mut lock_stack: Scratch<'_, blaze_manifest::lock::LockId> = with alloc = alloc { Scratch::new() };
        let push_lock = |id: blaze_manifest::lock::LockId, seen: &mut [bool], stack: &mut Scratch<'_, blaze_manifest::lock::LockId>| {
            if let Some(slot) = seen.get_mut(id.index()).filter(|slot| !**slot) {
                *slot = true;
                with alloc = alloc { stack.push(id); }
            }
        };
        // Seed every in-scope checkout proc-macro crate (member or external path package) so its
        // full `Cargo.lock` transitive closure (including dev-deps and registry hops) is pinned.
        // Registry/git proc-macro roots are NOT known until `UnitGraph` resolves and are handled
        // surgically by [`emit_proc_macro_lock_files`] so used runtime `[patch.*]` dependencies
        // never pollute `units_source` (rule 60).
        let mut proc_macro_dirs: blaze_own::BTreeSet<&'a str, &Frame> = blaze_own::BTreeSet::new_in(frame);
        for (idx, pkg) in units.members.iter().enumerate() {
            if member_in_scope(idx) && pkg.lib.iter().any(|lib| lib.proc_macro) {
                proc_macro_dirs.insert(pkg.dir.as_str());
            }
        }
        for (idx, pkg) in units.path_packages.iter().enumerate() {
            if path_in_scope(idx) && pkg.lib.iter().any(|lib| lib.proc_macro) {
                proc_macro_dirs.insert(pkg.dir.as_str());
            }
        }
        for entry in checkout_dirs.iter() {
            if proc_macro_dirs.contains(entry.dir.as_str()) {
                push_lock(entry.id, &mut seen_lock, &mut lock_stack);
            }
        }
        while let Some(id) = lock_stack.pop() {
            if let Some(Some(dir)) = dir_of_lock.get(id.index()) {
                whole_dirs.insert(dir);
            }
            if let Some(pkg) = lock.packages.get(id.index()) {
                for &dep in pkg.deps.iter() {
                    push_lock(dep, &mut seen_lock, &mut lock_stack);
                }
            }
        }
        // Also follow non-path (`Registry`/`Git`) `[build-dependencies]` of in-scope checkout
        // packages with `build.rs` through `Cargo.lock` so `[patch.*]` checkout path crates
        // reached by a build script are swept into `units_source` too (rule 21). Stop the lock
        // walk at checkout path packages and continue only via manifest `Normal | Build` edges
        // (`dep_stack`) so member `[dev-dependencies]` in `Cargo.lock` never enter `units_source`
        // (rule 60).
        let mut build_seen: Scratch<'_, bool> = with alloc = alloc { Scratch::with_capacity(pkg_count) };
        with alloc = alloc { build_seen.resize(pkg_count, false); }
        let mut build_lock_stack: Scratch<'_, blaze_manifest::lock::LockId> = with alloc = alloc { Scratch::new() };
        let scoped_pkgs = units
            .members
            .iter()
            .enumerate()
            .filter(|(idx, _)| member_in_scope(*idx))
            .map(|(_, pkg)| pkg)
            .chain(
                units
                    .path_packages
                    .iter()
                    .enumerate()
                    .filter(|(idx, _)| path_in_scope(*idx))
                    .map(|(_, pkg)| pkg),
            );
        for pkg in scoped_pkgs {
            if pkg.build.is_none() {
                continue;
            }
            let Some(entry) = checkout_dirs.iter().find(|entry| entry.dir.as_str() == pkg.dir.as_str()) else {
                continue;
            };
            let Some(lock_pkg) = lock.packages.get(entry.id.index()) else {
                continue;
            };
            for dep in pkg.dependencies.iter() {
                if dep.kind != blaze_manifest::layout::DepKind::Build
                    || matches!(dep.source, blaze_manifest::layout::Source::Member(_) | blaze_manifest::layout::Source::Path(_))
                {
                    continue;
                }
                for &child in lock_pkg.deps.iter() {
                    if lock.packages.get(child.index()).map_or(false, |p| p.name.as_str() == dep.package.as_str()) {
                        push_lock(child, &mut build_seen, &mut build_lock_stack);
                    }
                }
            }
        }
        while let Some(id) = build_lock_stack.pop() {
            if let Some(Some(dir)) = dir_of_lock.get(id.index()) {
                if let Some(idx) = units.path_packages.iter().position(|p| p.dir.as_str() == *dir) {
                    push_pkg(true, idx, &mut seen_pkgs, &mut dep_stack);
                } else if let Some(idx) = units.members.iter().position(|m| m.dir.as_str() == *dir) {
                    push_pkg(false, idx, &mut seen_pkgs, &mut dep_stack);
                } else {
                    whole_dirs.insert(dir);
                }
                continue;
            }
            if let Some(pkg) = lock.packages.get(id.index()) {
                for &dep in pkg.deps.iter() {
                    push_lock(dep, &mut build_seen, &mut build_lock_stack);
                }
            }
        }
        while let Some((is_path, idx)) = dep_stack.pop() {
            let Some(pkg) = (if is_path { units.path_packages.get(idx) } else { units.members.get(idx) }) else {
                continue;
            };
            whole_dirs.insert(pkg.dir.as_str());
            for dep in pkg.dependencies.iter() {
                if matches!(dep.kind, blaze_manifest::layout::DepKind::Normal | blaze_manifest::layout::DepKind::Build) {
                    push_dep_target(dep, units, &mut seen_pkgs, &mut dep_stack);
                }
            }
        }
    }
    let mut emitted_dirs: blaze_own::BTreeSet<&'a str, &Frame> = blaze_own::BTreeSet::new_in(frame);
    for (idx, pkg) in units.members.iter().enumerate() {
        let dir = pkg.dir.as_str();
        if !emitted_dirs.insert(dir) {
            continue;
        }
        if whole_dirs.contains(dir) {
            crate::macro_files::read_row(cx, root, stamps, dir, rows, frame)?;
        } else if let Some(build) = pkg.build.as_ref().filter(|_| member_in_scope(idx)) {
            let rel = if dir.is_empty() {
                build.root.as_str()
            } else {
                build.root.as_str().strip_prefix(dir).and_then(|s| s.strip_prefix('/')).unwrap_or(build.root.as_str())
            };
            crate::macro_files::read_script_files(cx, root, stamps, dir, rel, rows, frame)?;
        }
    }
    for (idx, pkg) in units.path_packages.iter().enumerate() {
        let dir = pkg.dir.as_str();
        if !emitted_dirs.insert(dir) {
            continue;
        }
        if whole_dirs.contains(dir) {
            crate::macro_files::read_row(cx, root, stamps, dir, rows, frame)?;
        } else if let Some(build) = pkg.build.as_ref().filter(|_| path_in_scope(idx)) {
            let rel = if dir.is_empty() {
                build.root.as_str()
            } else {
                build.root.as_str().strip_prefix(dir).and_then(|s| s.strip_prefix('/')).unwrap_or(build.root.as_str())
            };
            crate::macro_files::read_script_files(cx, root, stamps, dir, rel, rows, frame)?;
        }
    }
    Ok(())
}

/// Emit `LeafKind::MacroFiles` (plus `MacroFile` and `MacroFolder`) sweep rows for any checkout
/// path package (`PathKind::Member` or `PathKind::External`) reachable in `lock` from the actual
/// proc-macro crates in `proc_macros` (each `(package_name, version)`) that was not already
/// emitted during [`lay`] (e.g. `[patch.*]` path dependencies reached by registry or git
/// proc-macro crates such as `sqlx-macros` / `rasn-derive`).
///
/// Newly emitted rows are tagged with [`crate::sweep::POST_GRAPH_MACRO`] so they stay out of
/// `units_source` and do not set `layout_moved` (preserving `Stood` graph read-back when a
/// patched path dep under a registry/git proc-macro is edited, rule 60). Unrelated used runtime
/// `[patch.*]` dependencies are never reached from any proc-macro root and stay out of both
/// `rows` and `units_source`. Under a standing read-back (`standing_followed = Some`), each
/// unchanged directory's rows are copied straight from `standing_followed` with zero filesystem
/// I/O while any edited directory is re-read fresh (rules 74 & 77).
///
/// Returns `(subject, closure_digest)` sorted by proc-macro `subject` so each `Kind::MacroModule`
/// task key covers ONLY its own proc-macro closure's path dependencies (rules 21 & 60).
#[expect(clippy::too_many_arguments, reason = "post-graph sweep handles, resolved proc-macros, lock, checkout dirs and standing rows")]
pub(crate) fn emit_proc_macro_lock_files<'a, 'f>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    stamps: &impl Stamps,
    proc_macros: impl Iterator<Item = (&'a str, &'a str)>,
    lock: &blaze_manifest::lock::Lock<'_>,
    checkout_dirs: &[crate::graph::CheckoutDir],
    standing_followed: Option<&crate::sweep::Followed<'_>>,
    rows: &mut Rows<'_>,
    frame: &'f Frame,
) -> Result<GuardedVec<'f, (ContentId, ContentId)>, CliError> {
    let roots = proc_macros.map(|(package, version)| ClosureRoot { subject: crate::macros::subject_of(package, version), package, version, own: OwnDir::In });
    let walked = closure_digests(cx, root, stamps, roots, lock, checkout_dirs, standing_followed, rows, frame)?;
    let mut digests = GuardedVec::with_capacity_in(walked.len(), frame.arena().alloc());
    digests.extend_from_iter(walked.iter().map(|one| (one.subject, one.digest)));
    Ok(digests)
}

/// The lock-closure files digest of each build-script module (`modules`: subject, the script's
/// package and version), as [`emit_proc_macro_lock_files`] digests a proc macro's: every checkout
/// path package the script's package reaches in `Cargo.lock`, ITS OWN DIRECTORY LEFT OUT (its
/// build script's files are in the units source, units.rs `lay`, and its library's files are no
/// input of its build script; blaze-proc-macro script_unit.rs `script_deps_digest` leaves the
/// root out too), read as post-graph rows. The content a module lookup compiles from that the
/// graph's key does not cover: folded into the lookup's source (names.rs
/// `script_module_source`), never into the crate list (rule 21). A package with no lock entry is
/// the typed refusal [`crate::names::ScriptClosure::NoLockEntry`] (rule 3: no empty closure in
/// its place). Sorted by subject, in `heap` (the names' own).
#[expect(clippy::too_many_arguments, reason = "post-graph sweep handles, the modules, lock, checkout dirs, standing rows and the names' heap")]
pub(crate) fn script_closure_digests<'f>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    stamps: &impl Stamps,
    modules: impl Iterator<Item = (ContentId, &'static str, &'static str)>,
    lock: &blaze_manifest::lock::Lock<'_>,
    checkout_dirs: &[crate::graph::CheckoutDir],
    standing_followed: Option<&crate::sweep::Followed<'_>>,
    rows: &mut Rows<'_>,
    frame: &'f Frame,
    heap: Alloc<'static>,
) -> Result<Result<blaze_run::guarded::GuardedVec<'static, (ContentId, ContentId)>, crate::names::ScriptClosure>, CliError> {
    let roots = modules.map(|(subject, package, version)| ClosureRoot { subject, package, version, own: OwnDir::Out });
    let walked = closure_digests(cx, root, stamps, roots, lock, checkout_dirs, standing_followed, rows, frame)?;
    let mut digests = blaze_run::guarded::GuardedVec::with_capacity_in(walked.len(), heap);
    for one in walked.iter() {
        if !one.locked {
            return Ok(Err(crate::names::ScriptClosure::NoLockEntry { package: one.package, version: one.version }));
        }
        digests.push((one.subject, one.digest));
    }
    Ok(Ok(digests))
}

/// One root of a lock walk ([`closure_digests`]): the module's subject and its package.
#[derive(Clone, Copy)]
struct ClosureRoot<'a> {
    subject: ContentId,
    package: &'a str,
    version: &'a str,
    own: OwnDir,
}

/// Whether a walk's root package's own directory is in its closure: a proc macro's is (its
/// crate's files are what the module compiles), a build script's is not (its script's files are
/// in the units source and its library is no input of it).
#[derive(Clone, Copy, PartialEq, Eq)]
enum OwnDir {
    In,
    Out,
}

/// What one walk found: its root, whether the lock holds its package (`false`: no closure was
/// walked, and `digest` is of no directory), and the digest of its closure's rows.
struct Walked<'a> {
    subject: ContentId,
    package: &'a str,
    version: &'a str,
    locked: bool,
    digest: ContentId,
}

/// Read through the same checkout view as layout, including on a standing graph read-back.
/// A missing or malformed manifest must not change which lock edges key the script.
fn with_script_manifest<R>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    path: &str,
    frame: &Frame,
    read: impl FnOnce(&blaze_toml::Document<'_, '_>) -> R,
) -> Result<R, CliError> {
    let mut bytes = Bytes::new_in(frame, "build-dependencies manifest scan");
    sweep::read_checkout_file(cx, root, path, &mut bytes)?;
    let refused = |err: &dyn core::fmt::Display| {
        CliError::Program(crate::ManifestRefused::of(&format_args!("{path}: {err}"), frame))
    };
    let text = core::str::from_utf8(bytes.as_slice()).map_err(|err| refused(&err))?;
    blaze_toml::Document::with_parsed(text, blaze_toml::Limits::CARGO, frame, read).map_err(|err| refused(&err))
}

fn script_manifest_path<'f>(dir: &str, frame: &'f Frame) -> &'f str {
    if dir.is_empty() {
        MANIFEST
    } else {
        &*frame.alloc_str(blaze_own::text::format(frame, core::format_args!("{dir}/{MANIFEST}")).as_str())
    }
}

/// Like layout's root search, stop at the nearest enclosing workspace that
/// hasn't excluded the package. The checkout anchor bounds the search.
fn enclosing_script_workspace<'f>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    dir: &str,
    frame: &'f Frame,
) -> Result<&'f str, CliError> {
    let mut ancestor = dir;
    while !ancestor.is_empty() {
        ancestor = ancestor.rsplit_once('/').map_or("", |(parent, _)| parent);
        let path = script_manifest_path(ancestor, frame);
        let relative = dir[ancestor.len()..].trim_start_matches('/');
        if sweep::stat_checkout_entry(cx, root, path)?.is_some()
            && with_script_manifest(cx, root, path, frame, |doc| {
                doc.root().get("workspace").map_or(false, |ws| !crate::run_package::left_out(&ws, relative))
            })?
        {
            return Ok(path);
        }
    }
    Err(CliError::Program(crate::ManifestRefused::of(
        &format_args!("{}: no workspace for inherited build dependencies", script_manifest_path(dir, frame)), frame,
    )))
}

/// Reconstruct the layout's `DepKind::Build` names for a checkout script. The persisted
/// graph's lock edges do not distinguish build, runtime and dev dependencies.
fn build_dep_package_names<'f>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    dir: &str,
    kind: blaze_world::PathKind,
    frame: &'f Frame,
) -> Result<blaze_own::BTreeSet<&'f str, &'f Frame>, CliError> {
    let manifest = script_manifest_path(dir, frame);
    let mut names: blaze_own::BTreeSet<&'f str, &'f Frame> = blaze_own::BTreeSet::new_in(frame);
    let alloc = frame.arena().alloc();
    let mut workspace_keys: Scratch<'_, &'f str> = with alloc = alloc { Scratch::new() };
    let (own_workspace, explicit) = with_script_manifest(cx, root, manifest, frame, |doc| {
        let mut collect = |table: blaze_toml::Item<'_, '_, '_>| {
            // Match blaze-manifest layout/raw.rs dep_tables, including pre-2024 spelling.
            for spelling in ["build-dependencies", "build_dependencies"] {
                let Some(deps) = table.get(spelling) else { continue };
                for dep in deps.children() {
                    if dep.get("workspace").and_then(|w| w.as_bool()) == Some(true) {
                        with alloc = alloc { workspace_keys.push(&*frame.alloc_str(dep.key())); }
                    } else {
                        let package = dep.get("package").and_then(|p| p.as_str()).unwrap_or(dep.key());
                        names.insert(&*frame.alloc_str(package));
                    }
                }
            }
        };
        collect(doc.root());
        if let Some(targets) = doc.root().get("target") {
            for target in targets.children() {
                collect(target);
            }
        }
        let explicit = doc.root().get("package").and_then(|p| p.get("workspace"))
            .and_then(|w| w.as_str()).map(|path| &*frame.alloc_str(path));
        (doc.root().get("workspace").is_some(), explicit)
    })?;
    if !workspace_keys.is_empty() {
        let path = match kind {
            blaze_world::PathKind::Member => active_root_manifest(frame),
            blaze_world::PathKind::External if own_workspace => manifest,
            blaze_world::PathKind::External => match explicit {
                Some(rel) => {
                    let base = crate::run_package::join_within_ceiling(dir, rel, frame).ok_or_else(|| {
                        CliError::Program(crate::ManifestRefused::of(
                            &format_args!("{manifest}: package.workspace '{rel}' leaves the checkout"), frame,
                        ))
                    })?;
                    script_manifest_path(base, frame)
                }
                None => enclosing_script_workspace(cx, root, dir, frame)?,
            },
        };
        with_script_manifest(cx, root, path, frame, |doc| {
            let deps = doc.root().get("workspace").and_then(|w| w.get("dependencies"));
            for &key in workspace_keys.iter() {
                let Some(dep) = deps.and_then(|table| table.get(key)) else {
                    return Err(CliError::Program(crate::ManifestRefused::of(
                        &format_args!("{path}: missing workspace.dependencies.{key} required by {manifest}"), frame,
                    )));
                };
                let package = dep.get("package").and_then(|p| p.as_str()).unwrap_or(key);
                names.insert(&*frame.alloc_str(package));
            }
            Ok(())
        })??;
    }
    Ok(names)
}

/// The one lock walk of [`emit_proc_macro_lock_files`] and [`script_closure_digests`] (rule 30):
/// for each root (first of a subject), the checkout path packages it reaches in `lock`; each such
/// directory's rows read once (copied from `standing_followed` when it stood), tagged
/// [`sweep::POST_GRAPH_MACRO`]; each root's digest of its directories' `MacroFiles` rows.
/// Sorted by subject.
#[expect(clippy::too_many_arguments, reason = "post-graph sweep handles, the roots, lock, checkout dirs and standing rows")]
fn closure_digests<'a, 'f>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    stamps: &impl Stamps,
    roots: impl Iterator<Item = ClosureRoot<'a>>,
    lock: &blaze_manifest::lock::Lock<'_>,
    checkout_dirs: &[crate::graph::CheckoutDir],
    standing_followed: Option<&crate::sweep::Followed<'_>>,
    rows: &mut Rows<'_>,
    frame: &'f Frame,
) -> Result<GuardedVec<'f, Walked<'a>>, CliError> {
    let pkg_count = lock.packages.len();
    let alloc = frame.arena().alloc();
    let mut dir_of_lock: Scratch<'_, Option<&crate::graph::CheckoutDir>> = with alloc = alloc { Scratch::with_capacity(pkg_count) };
    with alloc = alloc { dir_of_lock.resize(pkg_count, None); }
    for entry in checkout_dirs.iter() {
        if let Some(slot) = dir_of_lock.get_mut(entry.id.index()) {
            *slot = Some(entry);
        }
    }
    let mut seen_gen: Scratch<'_, u32> = with alloc = alloc { Scratch::with_capacity(pkg_count) };
    with alloc = alloc { seen_gen.resize(pkg_count, 0); }
    let mut epoch = 0u32;
    // The generation stamp admits each package at most once per root. Reuse
    // the workspace and retain only each root's actual directory slice.
    let mut lock_stack = with alloc = alloc { Scratch::with_capacity(pkg_count) };
    let mut closure_dirs: Scratch<'_, &str> = with alloc = alloc { Scratch::with_capacity(checkout_dirs.len()) };
    let mut ver_buf = blaze_own::String::new_in(frame);
    let mut seen_subjects: blaze_own::BTreeSet<ContentId, &Frame> = blaze_own::BTreeSet::new_in(frame);
    let mut needed_dirs: blaze_own::BTreeSet<&str, &Frame> = blaze_own::BTreeSet::new_in(frame);
    let mut per_macro: Scratch<'_, (ClosureRoot<'a>, bool, &[&str])> =
        with alloc = alloc { Scratch::with_capacity(roots.size_hint().0.min(pkg_count)) };
    for one in roots {
        let ClosureRoot { subject, package: pkg_name, version: pkg_version, own } = one;
        if !seen_subjects.insert(subject) {
            continue;
        }
        // Match `LockedPackages::closure_with`: first lock entry of `(pkg_name, pkg_version)`.
        let found = lock.named(pkg_name).find(|&id| {
            let Some(pkg) = lock.packages.get(id.index()) else { return false };
            ver_buf.clear();
            let _ = core::fmt::Write::write_fmt(&mut ver_buf, format_args!("{}", pkg.version));
            ver_buf.as_str() == pkg_version
        });
        closure_dirs.clear();
        if let Some(root_id) = found {
            epoch = epoch.wrapping_add(1);
            if epoch == 0 {
                seen_gen.fill(0);
                epoch = 1;
            }
            lock_stack.clear();
            // For a checkout build script (`OwnDir::Out`), `Cargo.lock`'s `pkg.deps` mixes normal
            // `[dependencies]` and `[dev-dependencies]` with `[build-dependencies]`. Restrict the
            // root hop to declared `[build-dependencies]` from its `Cargo.toml` so normal runtime
            // workspace deps (e.g. `blaze-cli`'s 141 workspace deps) are never swept or hashed as
            // build-script inputs (Rules 21 & 60).
            let build_dep_filter = match (own, dir_of_lock.get(root_id.index())) {
                (OwnDir::Out, Some(Some(root_dir))) => {
                    Some(build_dep_package_names(cx, root, root_dir.dir.as_str(), root_dir.kind, frame)?)
                }
                (OwnDir::In, _) | (OwnDir::Out, None | Some(None)) => None,
            };
            if let Some(slot) = seen_gen.get_mut(root_id.index()) {
                *slot = epoch;
            }
            if let Some(filter) = build_dep_filter {
                if let Some(pkg) = lock.packages.get(root_id.index()) {
                    for &dep in pkg.deps.iter() {
                        let Some(dep_pkg) = lock.packages.get(dep.index()) else { continue };
                        let slot = seen_gen.get_mut(dep.index()).ok_or(CliError::Text { what: "invalid build dependency index" })?;
                        if *slot != epoch && filter.contains(dep_pkg.name.as_str()) {
                            *slot = epoch;
                            with alloc = alloc { lock_stack.push(dep); }
                        }
                    }
                }
            } else {
                with alloc = alloc { lock_stack.push(root_id); }
            }
            while let Some(id) = lock_stack.pop() {
                let kept = own == OwnDir::In || id != root_id;
                let dir = dir_of_lock.get(id.index()).copied().ok_or(CliError::Text { what: "invalid lock package index" })?;
                if let Some(entry) = dir.filter(|_| kept) {
                    let dir = entry.dir.as_str();
                    with alloc = alloc { closure_dirs.push(dir); }
                    needed_dirs.insert(dir);
                }
                if let Some(pkg) = lock.packages.get(id.index()) {
                    for &dep in pkg.deps.iter() {
                        let Some(slot) = seen_gen.get_mut(dep.index()) else { continue };
                        if *slot != epoch {
                            *slot = epoch;
                            with alloc = alloc { lock_stack.push(dep); }
                        }
                    }
                }
            }
            closure_dirs.sort_unstable();
            crate::guarded::dedup_sorted(&mut closure_dirs);
        }
        with alloc = alloc { per_macro.push((one, found.is_some(), frame.alloc_slice_copy(closure_dirs.as_slice()))); }
    }
    for leaf in rows.of(sweep::LeafKind::MacroFiles) {
        if !leaf.absent() {
            needed_dirs.remove(rows.path(leaf));
        }
    }
    for &dir in needed_dirs.iter() {
        let copied = standing_followed.map_or(false, |followed| crate::macro_files::copy_standing_rows(followed, dir, rows, frame));
        if !copied {
            crate::macro_files::read_row_with_flags(cx, root, stamps, dir, sweep::POST_GRAPH_MACRO, rows, frame)?;
        }
    }
    let present = crate::macro_files::present_macro_files(rows, frame);
    let mut digests = GuardedVec::with_capacity_in(per_macro.len(), alloc);
    for (one, locked, closure_dirs) in per_macro.iter() {
        digests.push(Walked { subject: one.subject, package: one.package, version: one.version, locked: *locked, digest: crate::macro_files::closure_digest(&present, closure_dirs) });
    }
    digests.sort_unstable_by_key(|one| one.subject);
    Ok(digests)
}

/// Where a refusal is: the manifest's id and the span, when it names one.
fn place_of(error: &LayoutError<'_>) -> (Option<u32>, Option<Span>) {
    let span = match error {
        LayoutError::Expected { at, .. }
        | LayoutError::NoPackageName { at }
        | LayoutError::NotARoot { at }
        | LayoutError::Edition { at, .. }
        | LayoutError::BlazeEditionBuildScript { at, .. }
        | LayoutError::BlazeEditionProcMacro { at, .. }
        | LayoutError::NotInherited { at, .. }
        | LayoutError::OutsideAnchor { at }
        | LayoutError::Pattern { at, .. }
        | LayoutError::RecursiveGlob { at }
        | LayoutError::NoTargetFile { at }
        | LayoutError::AmbiguousTarget { at, .. }
        | LayoutError::GitReferences { at }
        | LayoutError::GitAndPath { at }
        | LayoutError::Underscored { at }
        | LayoutError::Target { at, .. } => Some(*at),
        LayoutError::DuplicateName { second, .. } => Some(*second),
        LayoutError::Toml { .. } | LayoutError::NoManifest { .. } | LayoutError::NotAPackage { .. } | LayoutError::NotAMember { .. } => None,
    };
    (span.map(|span| span.manifest.0), span)
}

/// A refusal's words, without the reader's own `manifest N bytes a..b: ` place (the finding is
/// placed by its range).
fn refusal<'f>(error: &LayoutError<'_>, frame: &'f Frame) -> bstd::mem::String<&'f Frame> {
    let whole = blaze_own::text::format(frame, core::format_args!("{error}"));
    let words = match whole.strip_prefix("manifest ").and_then(|rest| rest.split_once(": ")) {
        Some((_, words)) => words,
        None => whole.as_str(),
    };
    bstd::mem::String::from_str_in(words, frame)
}

/// The digest a member's part is found by in the root's record: its share of the layout.
fn member_source(made: &Made<'_>) -> Result<ContentId, CliError> {
    let mut h = blaze_ids::Hasher::new(MEMBER_SOURCE_DOMAIN);
    h.update(&made.out.0);
    for (rule, start, end, at, to) in made.findings.iter() {
        let message = made.messages.get(*at..*to).ok_or(CliError::Text { what: "invalid member finding span" })?;
        h.update(&rule.to_le_bytes()).update(&start.to_le_bytes()).update(&end.to_le_bytes()).part(message);
    }
    for (name, at, to, module) in made.paths.iter() {
        let path = made.path_bytes.get(bstd::int::idx(*at)..bstd::int::idx(*to)).ok_or(CliError::Text { what: "invalid member path span" })?;
        h.update(&name.subject.0).part(path).update(&[u8::from(*module)]);
    }
    Ok(h.finish())
}

/// The workspace members a member depends on as its code is built: its normal and build
/// dependencies that are members ([`Source::Member`]), each by its index in the layout's
/// members, in manifest order. Never a dev-dependency: a program does not reach its packages'
/// tests' dependencies. Every one written is followed, an optional one and one under a
/// `[target.'cfg(..)']` table too: which of them the features and the target turn on is the
/// unit graph's to resolve, later, and a listing that holds one more member only checks more
/// (`run`'s closure is a superset of what the program reaches, never a subset: run_scope.rs).
fn member_deps<'m, 'a>(member: &'m layout::Member<'a>) -> impl Iterator<Item = (usize, &'m layout::Dependency<'a>)> + 'm {
    member.dependencies.iter().filter(|dep| dep.kind != layout::DepKind::Dev).filter_map(|dep| match dep.source {
        Source::Member(to) => Some((to, dep)),
        Source::Path(_) | Source::Registry { .. } | Source::Git { .. } | Source::Outside(_) => None,
    })
}

/// The members' indices, each after every member it depends on ([`member_deps`]): a
/// depth-first walk in the layout's order, each member placed when its dependencies are, so the
/// order is the layout's alone (rule 25). A dependency back onto a member still being walked (a
/// cycle, which Rust's packages cannot have outside dev-dependencies) is not followed; that
/// member's units say so by a finding ([`member_units`]). COST: each member once, and each of
/// its dependencies found again by its place (`nth`), so the sum of each member's dependency
/// count squared: a few hundred steps on tempo's 60 members.
fn deps_first<'f>(members: &[layout::Member<'_>], alloc: Alloc<'f>) -> Result<Scratch<'f, usize>, CliError> {
    let invalid = || CliError::Text { what: "invalid member index during dependency traversal" };
    let mut order: Scratch<'_, usize> = with alloc = alloc { Scratch::with_capacity(members.len()) };
    // 0: not met, 1: being walked, 2: placed.
    let mut state: Scratch<'_, u8> = with alloc = alloc { Scratch::with_capacity(members.len()) };
    with alloc = alloc { state.extend_from_iter(members.iter().map(|_| 0u8)); }
    // Each member being walked, with how many of its dependencies were looked at.
    let mut stack: Scratch<'_, (usize, usize)> = with alloc = alloc { Scratch::new() };
    for start in 0..members.len() {
        let slot = state.get_mut(start).ok_or_else(invalid)?;
        if *slot != 0 {
            continue;
        }
        *slot = 1;
        with alloc = alloc { stack.push((start, 0)); }
        while let Some((at, next)) = stack.last().copied() {
            match member_deps(members.get(at).ok_or_else(invalid)?).nth(next) {
                Some((to, _)) => {
                    if let Some(top) = stack.last_mut() {
                        top.1 += 1;
                    }
                    if let Some(slot) = state.get_mut(to).filter(|slot| **slot == 0) {
                        *slot = 1;
                        with alloc = alloc { stack.push((to, 0)); }
                    }
                }
                None => {
                    stack.pop();
                    *state.get_mut(at).ok_or_else(invalid)? = 2;
                    with alloc = alloc { order.push(at); }
                }
            }
        }
    }
    Ok(order)
}

/// Workspace-level policy read from `[workspace.metadata.blaze]` in the root `Cargo.toml`:
/// - `std = "bstd"` requires every internal workspace member to have bstd as its `std`, or a
///   reason it need not ([`StdMet`]: a pure proc-macro crate, a library whose root marks say it
///   is core-only (below bstd or not), a member named in `std-vendored-upstream`, or one named in
///   `std-allow-rust`).
/// - `std = "rust"` (or absent) preserves ordinary Rust workspaces.
/// - `warnings-as-errors = true` opts into escalating `blaze::external_crate_dep` warnings on
///   Blaze-edition packages to errors in units layout (`false` by default keeps them as warnings).
struct WorkspacePolicy<'f> {
    require_bstd: bool,
    allow_rust: GuardedVec<'f, &'f str>,
    vendored_upstream: GuardedVec<'f, &'f str>,
    warnings_as_errors: bool,
}

impl<'f> WorkspacePolicy<'f> {
    fn default_rust(frame: &'f Frame) -> WorkspacePolicy<'f> {
        WorkspacePolicy {
            require_bstd: false,
            allow_rust: GuardedVec::new_in(frame.arena().alloc()),
            vendored_upstream: GuardedVec::new_in(frame.arena().alloc()),
            warnings_as_errors: false,
        }
    }

    fn allows_rust(&self, member_name: &str) -> bool {
        self.allow_rust.iter().any(|allowed| *allowed == member_name)
    }

    fn vendored_upstream(&self, member_name: &str) -> bool {
        self.vendored_upstream.iter().any(|vendored| *vendored == member_name)
    }
}

/// Per-member policy inputs passed into [`member_units`] and hashed into its output digest (rule 21).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct MemberPolicy {
    gate: StdGate,
    warnings_as_errors: bool,
}

/// Why a member meets `[workspace.metadata.blaze] std = "bstd"`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum StdMet {
    /// `std = "rust"`, or no `std`: nothing is asked of any member.
    NotAsked,
    /// Named in `std-allow-rust` (a list that only shrinks).
    Allowed,
    /// Named in `std-vendored-upstream`: a member whose source is upstream's, copied verbatim
    /// (rustc_abi and rustc_lexer, which harness/toolchain_bump.py re-copies from rust-lang/rust's
    /// `compiler/` at every toolchain bump). Its std use is upstream's, so a rewrite to core would
    /// be undone by the next copy: it is not a debt of blaze's and is kept apart from the
    /// shrinking `std-allow-rust`. A member leaves this list when blaze owns its source (a port,
    /// which then meets the gate like any other) or upstream's own root is `#![no_std]`.
    VendoredUpstream,
    /// A pure proc-macro crate: its targets are host-side units by `blaze-unit-graph::implicit`.
    ProcMacro,
    /// A blaze edition: its `std` is bstd.
    BlazeEdition,
    /// Below bstd: a library in bstd's own dependency closure ([`below_bstd`]) whose root meets
    /// [`root_marks_gate`]. A blaze edition would make its `std` name bstd, which depends on it
    /// (a cycle), so the root marks are its one route off the list.
    BelowBstd,
    /// Core-only, anywhere else: a library (not a proc macro, no binary) outside bstd's closure
    /// whose root meets [`root_marks_gate`]. Its shipped code names no Rust std; its tests may
    /// still (`#[cfg(test)] extern crate std;`, test files, `tests/`, examples, benches), until
    /// tests of the blaze edition exist (std.md row S5b), when it moves to the edition.
    CoreOnly,
}

/// Why a below-bstd member's library root could not be read ([`StdGate::RootUnread`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum RootUnread {
    /// No file is at the path the layout gave.
    Absent,
    /// Its bytes are not UTF-8.
    NotUtf8,
}

/// What `[workspace.metadata.blaze] std = "bstd"` says of one member: met and why, not met (the
/// finding [`STD_NOT_BSTD`]), or not decidable because the one fact it needs could not be read
/// (the finding [`UNREAD`] naming it, rule 3). One byte of the member's units output
/// ([`StdGate::key`], rule 21).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum StdGate {
    Met(StdMet),
    NotMet,
    RootUnread(RootUnread),
}

impl StdGate {
    /// The gate as one byte, for the units record's output: two gates with one byte are equal.
    const fn key(self) -> u8 {
        match self {
            StdGate::Met(StdMet::NotAsked) => 0,
            StdGate::Met(StdMet::Allowed) => 1,
            StdGate::Met(StdMet::ProcMacro) => 2,
            StdGate::Met(StdMet::BlazeEdition) => 3,
            StdGate::Met(StdMet::BelowBstd) => 4,
            StdGate::NotMet => 5,
            StdGate::RootUnread(RootUnread::Absent) => 6,
            StdGate::RootUnread(RootUnread::NotUtf8) => 7,
            StdGate::Met(StdMet::CoreOnly) => 8,
            StdGate::Met(StdMet::VendoredUpstream) => 9,
        }
    }
}

/// The gate's look from the manifests alone: decided, or a library whose root's text decides
/// ([`root_marks_gate`]), at the root's checkout-relative path, `below` whether it is in bstd's
/// closure (which only names the met kind).
enum StdLook<'m> {
    Decided(StdGate),
    Root { root: &'m str, below: bool },
}

/// What the policy says of `member` from its manifest, `below` whether bstd's own dependency
/// closure reaches it ([`below_bstd`]). A library on a Rust edition, wherever it sits (bstd
/// itself too: [`below_bstd`] does not mark it), is decided by its root's marks; it must be a
/// library and nothing else shipped (no binary: a binary of a Rust edition has Rust's `std`);
/// its integration tests, examples and benches are its test side, as the lint's test code is.
fn std_look<'m>(policy: &WorkspacePolicy<'_>, member: &'m layout::Member<'_>, below: bool) -> StdLook<'m> {
    if !policy.require_bstd {
        return StdLook::Decided(StdGate::Met(StdMet::NotAsked));
    }
    if policy.vendored_upstream(member.name.as_str()) {
        return StdLook::Decided(StdGate::Met(StdMet::VendoredUpstream));
    }
    if policy.allows_rust(member.name.as_str()) {
        return StdLook::Decided(StdGate::Met(StdMet::Allowed));
    }
    let pure_proc_macro = member.lib.as_ref().map_or(false, |lib| lib.proc_macro) && member.bins.is_empty() && member.extras.is_empty();
    if pure_proc_macro {
        return StdLook::Decided(StdGate::Met(StdMet::ProcMacro));
    }
    if implicit(member.edition, &UnitKind::Lib).std != StdIs::Rust {
        return StdLook::Decided(StdGate::Met(StdMet::BlazeEdition));
    }
    match &member.lib {
        Some(lib) if !lib.proc_macro && member.bins.is_empty() => StdLook::Root { root: lib.root.as_str(), below },
        Some(_) | None => StdLook::Decided(StdGate::NotMet),
    }
}

/// The gate of a library from its root's text, `below` whether it is in bstd's closure (the met
/// kind: [`StdMet::BelowBstd`] or [`StdMet::CoreOnly`]). Met when the root's inner attributes
/// say `#![no_std]` (not `#![cfg_attr(not(test), no_std)]`) and deny or forbid
/// `blaze::std_use` (blaze-lint's [`blaze_lint::RootMarks`], the reader the lint stage takes a
/// file's marks from, lints.rs `marks_of`), and the root opens no named hatch for shipped std
/// ([`shipped_std_use_allow`]).
///
/// What the deny enforces, and where. Two guards, one of the language and one of the lint:
/// (1) `#![no_std]` at the root leaves `std` and `alloc` out of the crate's extern prelude, so a
/// `std::`/`alloc::` path in ANY file of the crate does not resolve (a compile error) unless
/// some shipped item writes `extern crate std;` or `extern crate alloc;`; (2) the deny makes
/// `Rule::Ambient` (engine.rs `ambient_head`) run at Error, test code exempt (`Rule::exempt`:
/// `TestBits::ANY`), and it finds such an `extern crate` too. The lint's levels are Rust's,
/// crate-wide: blaze-lint's `CrateMarks` carries a root's levels to every file of its module
/// tree (lints.rs `FileIn`, `marks_in`). BUT the lint stage does not hand them on yet: work.rs
/// `outline_file`, engine_lints.rs and print.rs give each file `FileIn::CrateRoot` (its own
/// top), because no outline job carries what its declaring file gives it. Until that lands,
/// guard (2) covers the root file only, and an `extern crate alloc;` in another shipped file
/// is caught by neither guard here; a text scan of every member this gate admits found none on
/// 2026-11-27 (140 crates, 1391 module-tree files, 0 shipped `std::`/`alloc::`/`extern crate`).
fn root_marks_gate(root: &str, below: bool) -> StdGate {
    let marks = blaze_lint::RootMarks::read(root);
    match marks.no_std && marks.denies(blaze_lint::Rule::Ambient) && !shipped_std_use_allow(root) {
        true => StdGate::Met(if below { StdMet::BelowBstd } else { StdMet::CoreOnly }),
        false => StdGate::NotMet,
    }
}

const ROOT_MARKS_GATE_DOMAIN: &str = "blaze-cli root marks gate 1";

/// Content digest of the sole fact [`lay`] reads from a Rust-edition library root (`src/lib.rs`):
/// whether the file is UTF-8 and meets [`root_marks_gate`] (independent of `below`, which is a
/// manifest-graph fact). Used by `sweep.rs` so normal function-body edits inside `src/lib.rs`
/// leave this digest unchanged (preserving `Stood` / `Ready`), while any change that flips
/// `#![no_std]`, `#![deny(blaze::std_use)]`, or a shipped `blaze::std_use` hatch changes the
/// digest and triggers a sound Rule-21 re-lay.
pub(crate) fn root_marks_gate_id(bytes: &[u8]) -> ContentId {
    let tag: u8 = match core::str::from_utf8(bytes) {
        Err(_) => 0,
        Ok(text) => match root_marks_gate(text, false) {
            StdGate::Met(_) => 2,
            StdGate::NotMet | StdGate::RootUnread(_) => 1,
        },
    };
    ContentId::of(ROOT_MARKS_GATE_DOMAIN, &[tag])
}

/// Whether the root holds an `allow` or `expect` of `blaze::std_use` that is not test-only: a
/// named hatch for a shipped std bridge (blaze-own's and blaze-data's `std` feature). A line
/// behind an opt-in feature is shipped when the workspace turns the feature on, so such a crate
/// is not std-free and stays on `std-allow-rust`. Test-only means one of the attributes stacked
/// on the same item, above the hatch, is `#[cfg(test)]` or `#[cfg(all(test, ..))]`. Read by
/// lines: a hatch is one attribute line, as rustfmt writes it.
fn shipped_std_use_allow(root: &str) -> bool {
    // Whether the attributes stacked so far on the coming item say it is test-only.
    let mut stack_is_test = false;
    for line in root.lines().map(str::trim_start) {
        if !line.starts_with("#[") && !line.starts_with("#![") {
            stack_is_test = false;
            continue;
        }
        let hatch = ["#[allow(", "#[expect(", "#![allow(", "#![expect("].iter().any(|open| line.starts_with(open));
        if hatch && line.contains("blaze::std_use") && !stack_is_test {
            return true;
        }
        stack_is_test |= line.starts_with("#[cfg(test)]") || line.starts_with("#[cfg(all(test");
    }
    false
}

/// Each member, by its index in the layout: whether the dependency closure of bstd's own package
/// ([`BSTD_PACKAGE`], a workspace member only in a workspace that builds bstd) reaches it, by
/// [`member_deps`] (normal and build dependencies, an optional one and one under a
/// `[target.'cfg(..)']` table too: a crate any feature of bstd can reach would close a cycle
/// under a blaze edition). bstd itself is not below itself. All `false` when no member is bstd.
fn below_bstd<'f>(members: &[layout::Member<'_>], alloc: Alloc<'f>) -> Result<Scratch<'f, bool>, CliError> {
    let mut below: Scratch<'_, bool> = with alloc = alloc { Scratch::with_capacity(members.len()) };
    with alloc = alloc { below.extend_from_iter(members.iter().map(|_| false)); }
    let mut stack: Scratch<'_, usize> = with alloc = alloc { Scratch::new() };
    with alloc = alloc { stack.extend_from_iter(members.iter().enumerate().filter(|(_, member)| member.name.as_str() == BSTD_PACKAGE).map(|(at, _)| at)); }
    // Bounded: a member is pushed only when it is marked, and marked once.
    while let Some(at) = stack.pop() {
        let member = members.get(at).ok_or(CliError::Text { what: "invalid member index below bstd" })?;
        for (to, _) in member_deps(member) {
            if let Some(slot) = below.get_mut(to).filter(|slot| !**slot) {
                *slot = true;
                with alloc = alloc { stack.push(to); }
            }
        }
    }
    Ok(below)
}

/// A TOML item's byte range narrowed to `(u32, u32)` for a finding's span.
fn span_u32(span: core::ops::Range<usize>) -> (u32, u32) {
    (u32::try_from(span.start).unwrap_or(u32::MAX), u32::try_from(span.end).unwrap_or(u32::MAX))
}

/// Parse `[workspace.metadata.blaze]` `std`, `std-allow-rust`, `std-vendored-upstream`, and
/// `warnings-as-errors` from the root `Cargo.toml` text in one pass. Any malformed value emits a
/// hard [`UNREAD`] finding on `root_made` at the TOML item's byte span (rules 3 and 19).
fn parse_root_workspace_policy<'f>(
    manifest: &str,
    root_made: &mut Made<'f>,
    frame: &'f Frame,
) -> WorkspacePolicy<'f> {
    match blaze_toml::Document::with_parsed(manifest, blaze_toml::Limits::CARGO, frame, |doc| {
        let Some(blaze) = doc.root().get("workspace").and_then(|it| it.get("metadata")).and_then(|it| it.get("blaze")) else {
            return WorkspacePolicy::default_rust(frame);
        };
        if !blaze.is_table() {
            root_made.find(UNREAD, span_u32(blaze.span()), &["`[workspace.metadata.blaze]` is not a table"]);
            return WorkspacePolicy::default_rust(frame);
        }
        let mut require_bstd = false;
        if let Some(item) = blaze.get("std") {
            let at = span_u32(item.span());
            match item.as_str() {
                Some("bstd") => require_bstd = true,
                Some("rust") => require_bstd = false,
                Some(other) => {
                    let words = blaze_own::text::format(frame, core::format_args!("`[workspace.metadata.blaze] std` is `{other}`, which is not valid: name `\"bstd\"` or `\"rust\"`"));
                    root_made.find(UNREAD, at, &[words.as_str()]);
                }
                None => {
                    root_made.find(UNREAD, at, &["`[workspace.metadata.blaze] std` is not a string: name `\"bstd\"` or `\"rust\"`"]);
                }
            }
        }
        let allow_rust = member_names(&blaze, "std-allow-rust", root_made, frame);
        let vendored_upstream = member_names(&blaze, "std-vendored-upstream", root_made, frame);
        let warnings_as_errors = match layout::warnings_as_errors_from_table(&blaze) {
            Ok(on) => on,
            Err(err) => {
                root_made.find(
                    UNREAD,
                    span_u32(err.start..err.end),
                    &["`[workspace.metadata.blaze] warnings-as-errors` is not a boolean: write `true` or `false`"],
                );
                false
            }
        };
        WorkspacePolicy { require_bstd, allow_rust, vendored_upstream, warnings_as_errors }
    }) {
        Ok(result) => result,
        Err(error) => {
            let words = blaze_own::text::format(frame, core::format_args!("the root `Cargo.toml` could not be read for `[workspace.metadata.blaze]`: {error}"));
            let at = u32::try_from(error.at).unwrap_or(u32::MAX);
            root_made.find(UNREAD, (at, at), &[words.as_str()]);
            WorkspacePolicy::default_rust(frame)
        }
    }
}

/// The member package names of the array `key` in `[workspace.metadata.blaze]` (`std-allow-rust`,
/// `std-vendored-upstream`), empty when absent. A value that is not an array, or an entry that is
/// not a string, emits a hard [`UNREAD`] finding at its span (rule 3).
fn member_names<'f>(
    blaze: &blaze_toml::Item<'_, '_, '_>,
    key: &str,
    root_made: &mut Made<'f>,
    frame: &'f Frame,
) -> GuardedVec<'f, &'f str> {
    let mut names = GuardedVec::new_in(frame.arena().alloc());
    let Some(list) = blaze.get(key) else {
        return names;
    };
    if !list.is_array() {
        let words = blaze_own::text::format(
            frame,
            core::format_args!(
                "`[workspace.metadata.blaze] {key}` is not an array: write member package names, `{key} = [\"crate-a\"]`"
            ),
        );
        root_made.find(UNREAD, span_u32(list.span()), &[words.as_str()]);
        return names;
    }
    for entry in list.children() {
        match entry.as_str() {
            Some(name) => names.push(&*frame.alloc_str(name)),
            None => {
                let words = blaze_own::text::format(
                    frame,
                    core::format_args!(
                        "an entry of `[workspace.metadata.blaze] {key}` is not a string: write a workspace member package name"
                    ),
                );
                root_made.find(UNREAD, span_u32(entry.span()), &[words.as_str()]);
            }
        }
    }
    names
}

/// The manifest spelling of a Rust edition (`2015`, `2018`, `2021`, `2024`).
fn rust_edition_name(edition: edition::Edition) -> &'static str {
    match edition {
        edition::Edition::Edition2015 => "2015",
        edition::Edition::Edition2018 => "2018",
        edition::Edition::Edition2021 => "2021",
        edition::Edition::Edition2024 => "2024",
    }
}

/// A member's units: its crate roots, the units of each member it depends on, and a finding on
/// a blaze-edition line naming the toolchain's crate.
///
/// `(members, listed)`: the layout's members and, by the same index, each member's units name
/// and source once made ([`deps_first`] makes a member's dependencies first). A dependency's
/// part is at the source the root's units list it by (`member_source`), so both records name
/// one part one way; one not made yet is a member this one is being walked from, a cycle.
fn member_units<'f>(
    name: Name,
    member: &layout::Member<'_>,
    text: &str,
    toolchain: blaze_toolchain::ToolchainId,
    // What `[workspace.metadata.blaze]` (`std`, `warnings-as-errors`) says of the member.
    policy: MemberPolicy,
    (members, listed): (&[layout::Member<'_>], &[Option<(Name, ContentId)>]),
    frame: &'f Frame,
) -> Result<Made<'f>, CliError> {
    let mut made = Made::new_in(name, frame);
    let edition = crate::work::FileEdition::of_package(member.edition).byte();
    // Every crate root the graph makes a unit of is a part: the library, the binaries, and the
    // integration tests, examples and benches the layout read (`extras`: a unit whose root no
    // units record lists is `DriveError::NoPart` at its first want).
    let roots = member.lib.iter().chain(member.bins.iter()).map(|target| &target.root).chain(member.extras.iter().map(|extra| &extra.root));
    for root in roots {
        let file = Name::file(root.as_bytes());
        if made.parts.iter().any(|part| part.name == file) {
            continue;
        }
        made.parts.push(Part { name: file, locate: Locate::File { edition }, place: 0 });
        made.path(file, root.as_bytes(), false).map_err(|what| CliError::Text { what })?;
    }
    // Each workspace member it depends on, once (a dependency written in two tables is one
    // part): `run`'s closure follows these from the program's package (blaze-drive run_scope.rs).
    for (to, dep) in member_deps(member) {
        match listed.get(to).copied().flatten() {
            Some((units, source)) => {
                if !made.parts.iter().any(|part| part.name == units) {
                    made.parts.push(Part { name: units, locate: Locate::Source(source), place: 0 });
                }
            }
            None => {
                let back = members.get(to).map_or("", |to| to.name.as_str());
                let words = blaze_own::text::format(frame, core::format_args!("the package `{}` depends on `{back}`, a workspace member that depends back on it: a cycle of dependencies (dev-dependencies aside)", member.name.as_str()));
                made.find(UNREAD, (dep.span.start, dep.span.end), &[words.as_str()]);
            }
        }
    }
    made.parts.sort_unstable_by_key(|part| part.name);
    // cargo's rule (blaze-manifest manifest.rs `InvalidManifest::NoTargets`): only a package with
    // no target of any kind is an error, a build script not counted. A package of benches only
    // or tests only is a package (turso's `perf/query-batch`, `postgres/tests`); a target the
    // layout refused is a target written, its own finding below. The layout is read with test
    // targets (`lay`), so `extras` holds every test, example and bench the manifest has.
    if member.lib.is_none() && member.bins.is_empty() && member.extras.is_empty() && member.refused_targets.is_empty() {
        made.find(UNREAD, (member.span.start, member.span.end), &["the package has no target: no library, binary, test, example or bench"]);
    }
    // Each test, example or bench target the layout refused is a finding on its table's line
    // (rule 3: left out, never quietly): it is in no unit, and the member's other targets and
    // every other member are read as before. The layout keeps them in manifest-byte order.
    for refused in member.refused_targets.iter() {
        let why = blaze_own::text::format(frame, core::format_args!("{}", refused.why));
        made.find(
            TARGET_REFUSED,
            (refused.at.start, refused.at.end),
            &[refused.kind.table(), "\x1f", refused.target.as_str(), "\x1f", member.name.as_str(), "\x1f", why.as_str()],
        );
    }
    let external_dep_rule = match policy.warnings_as_errors {
        true => BLAZE_EDITION_EXTERNAL_DEP_ERROR,
        false => BLAZE_EDITION_EXTERNAL_DEP_WARN,
    };
    let mut has_blaze_external_dep = false;
    for dep in member.dependencies.iter() {
        if !dep.source.is_external() {
            continue;
        }
        if crate::graph::toolchain_line(member.edition.is_blaze(), dep.name.as_str(), dep.package.as_str()) {
            made.find(TOOLCHAIN_NAMED, whole_line(text, dep.span)?, &[dep.name.as_str()]);
            continue;
        }
        if member.edition.is_blaze() && dep.is_external_normal() {
            has_blaze_external_dep = true;
            made.find(external_dep_rule, (dep.span.start, dep.span.end), &[member.name.as_str(), "\x1f", dep.package.as_str()]);
        }
    }
    // Workspace-level `[workspace.metadata.blaze] std = "bstd"` gate ([`StdGate`]): a member
    // whose `std` is Rust's with no reason of [`StdMet`] is refused on its `[package]` line.
    match policy.gate {
        StdGate::Met(_) => {}
        StdGate::NotMet => made.find(
            STD_NOT_BSTD,
            (member.span.start, member.span.end),
            &[member.name.as_str(), "\x1f", rust_edition_name(member.edition.syntax)],
        ),
        StdGate::RootUnread(why) => {
            let why = match why {
                RootUnread::Absent => "no file is there",
                RootUnread::NotUtf8 => "its bytes are not UTF-8",
            };
            let lib_root = member.lib.as_ref().map_or("", |lib| lib.root.as_str());
            let words = blaze_own::text::format(
                frame,
                core::format_args!(
                    "the package `{}` is a Rust-edition library off `std-allow-rust`, so its library root `{lib_root}` decides whether it meets `[workspace.metadata.blaze] std = \"bstd\"` by its marks (`#![no_std]`, `#![deny(blaze::std_use)]`), and it could not be read: {why}",
                    member.name.as_str()
                ),
            );
            made.find(UNREAD, (member.span.start, member.span.end), &[words.as_str()]);
        }
    }
    // What reads the units sees what each crate is given with nothing in the manifest, by the
    // one rule (blaze-unit-graph `implicit`), and from which toolchain: the toolchain's id is in
    // this record's output and in no other key (toolchain.md, section 1). The member's `std`
    // gate and whether `warnings-as-errors` escalated an external-dep warning on this member are
    // hashed too, so toggling escalation moves affected members' outputs without invalidating
    // clean or Rust-edition members (rule 21).
    let escalated_external_dep = has_blaze_external_dep && policy.warnings_as_errors;
    let mut out = blaze_ids::Hasher::new(UNITS_OUT_DOMAIN);
    out.update(&parts_out(&made.parts).0)
        .update(&toolchain.0)
        .update(&[policy.gate.key(), u8::from(escalated_external_dep)]);
    // A binary, an integration test, an example and a bench are given what a library is.
    let like_lib = member.bins.len() + member.extras.len();
    let kinds = member.lib.iter().map(|lib| if lib.proc_macro { UnitKind::ProcMacro } else { UnitKind::Lib }).chain((0..like_lib).map(|_| UnitKind::Lib));
    for kind in kinds {
        let given = implicit(member.edition, &kind);
        let std = match given.std {
            StdIs::Rust => 0,
            StdIs::Bstd(edition::BlazeEdition::Blaze2026_11) => 1,
            StdIs::Bstd(edition::BlazeEdition::Blaze2027) => 2,
        };
        out.update(&[std, u8::from(given.proc_macro)]).update(given.prelude.module().as_bytes());
    }
    made.out = out.finish();
    Ok(made)
}

/// The lines `span` is on, from the first's start through the last's newline (or the text's
/// end): what deleting the dependency removes.
fn whole_line(text: &str, span: Span) -> Result<(u32, u32), CliError> {
    let bytes = text.as_bytes();
    let start = bstd::int::idx(span.start).min(bytes.len());
    let end = bstd::int::idx(span.end).clamp(start, bytes.len());
    let first = bytes[..start].iter().rposition(|b| *b == b'\n').map_or(0, |at| at + 1);
    let last = bytes[end..].iter().position(|b| *b == b'\n').map_or(bytes.len(), |at| end + at + 1);
    let overflow = |_| CliError::Text { what: "manifest line exceeds the u32 finding span limit" };
    Ok((u32::try_from(first).map_err(overflow)?, u32::try_from(last).map_err(overflow)?))
}

/// The outline's edition of a Rust edition (also what `blaze why` outlines a member's file
/// under, engine_units.rs `stored_editions`).
pub(crate) fn syntax_of(edition: edition::Edition) -> Edition {
    match edition {
        edition::Edition::Edition2015 => Edition::E2015,
        edition::Edition::Edition2018 => Edition::E2018,
        edition::Edition::Edition2021 => Edition::E2021,
        edition::Edition::Edition2024 => Edition::E2024,
    }
}

/// The units task `task`: the root's or a member's, from the request's layout, copied into
/// `frame` (the batch's); a frame that refuses the copy fails the task as a hole.
pub fn run<'f>(laid: &Laid<'_>, task: &Task<'_>, frame: &'f Frame) -> Result<Did<'f>, CliError> {
    let made = if task.name == laid.root.name {
        &laid.root
    } else {
        let Some((_, made)) = laid.members.iter().find(|(name, _)| *name == task.name) else {
            return Err(CliError::Text { what: "a units task of a manifest the workspace's layout does not list" });
        };
        made
    };
    copy_units(laid, made, task.source, frame)
}

pub(crate) fn copy_units<'f>(laid: &Laid<'_>, made: &Made<'_>, source: ContentId, frame: &'f Frame) -> Result<Did<'f>, CliError> {
    Ok(match made.clone_in(frame) {
        Ok(mut held) => {
            if made.name == laid.root.name {
                let erased = blaze_own::Erased::new(frame);
                let bytes = with alloc = erased.handle() { WorkspaceUnits::pack(&laid.members, source) }?;
                held.payload.extend_from_slice(&bytes);
            }
            Did::Done(held)
        }
        Err(_) => crate::work::held_refused(made.name),
    })
}

impl<A: core::alloc::Allocator + Copy> crate::work::Record<A> {
    /// A finding of `rule` at `at`, its message the pieces in order.
    pub(crate) fn find(&mut self, rule: u16, at: (u32, u32), pieces: &[&str]) {
        let start = self.messages.len();
        for piece in pieces {
            self.messages.extend_from_slice(piece.as_bytes());
        }
        self.findings.push((rule, at.0, at.1, start, self.messages.len()));
    }
}

#[cfg(test)]
mod tests {
    use bstd::fs::{Content, Durable};
    use bstd::io::{Io, Limits, SimWorld};
    use bstd::mem::TASK_FRAME;
    use bstd::path::Path;
    use bstd::test::BUDGET;

    use super::{
        ActiveManifestGuard, ActivePackagesGuard, Alloc, BLAZE_EDITION_BUILD_SCRIPT,
        BLAZE_EDITION_EXTERNAL_DEP_ERROR, BLAZE_EDITION_EXTERNAL_DEP_WARN, BLAZE_EDITION_PROC_MACRO,
        CliError, ContentId, GuardedVec, Laid, Locate, Made, Name, Part, Rows, STD_NOT_BSTD,
        Scratch, StdGate, StdMet, TOOLCHAIN_NAMED, UNREAD, UnitKind, WorkspaceUnits,
        active_manifest_path, build_dep_package_names, emit_proc_macro_lock_files, lay,
        lay_with_manifest, lock_path_for, manifest_start_dir, parts_out, root_marks_gate,
        root_marks_gate_id, script_closure_digests, sweep,
    };
    use crate::sweep::FromMeta;

    #[test]
    fn workspace_units_round_trip_preserves_member_cutoffs() {
        let io = Io::simulated(SimWorld::new(1, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
        let frame = cx.frame();
        let erased = blaze_own::Erased::new(frame);
        let alloc = erased.handle();
        let source = ContentId::of("workspace units test", b"layout");
        let mut members = blaze_run::guarded::GuardedVec::new_in(frame.arena().alloc());
        for path in [b"b/Cargo.toml".as_slice(), b"a/Cargo.toml"] {
            let name = Name::manifest(path);
            let mut member = Made::new_in(name, frame);
            member.parts.push(Part { name: Name::file(path), locate: Locate::File { edition: 0 }, place: 10 });
            member.find(UNREAD, (4, 8), &["one manifest finding"]);
            member.out = parts_out(&member.parts);
            members.push((name, member));
        }
        let bytes = with alloc = alloc { WorkspaceUnits::pack(&members, source) }.expect("packed units");
        let packed = WorkspaceUnits::open(&bytes).expect("whole workspace units");
        assert_eq!(packed.len(), members.len());
        for (name, made) in members.iter() {
            let idx = packed.index(*name).expect("member index");
            assert_eq!(packed.out(idx).expect("member digest"), made.out);
            let record = packed.member(idx).expect("whole member units");
            assert_eq!(record.name, *name);
            assert_eq!(record.source, source);
            assert_eq!(record.out, made.out);
            assert_eq!(record.parts().next(), made.parts.first().copied());
            assert_eq!(record.findings().next().expect("finding").message, b"one manifest finding");
        }
        members[0].1.parts[0].locate = Locate::File { edition: 4 };
        members[0].1.out = parts_out(&members[0].1.parts);
        let edited = with alloc = alloc { WorkspaceUnits::pack(&members, source) }.expect("packed edit");
        let edited = WorkspaceUnits::open(&edited).expect("whole edited units");
        let unchanged = packed.index(members[1].0).expect("unchanged member");
        let changed = packed.index(members[0].0).expect("changed member");
        assert_eq!(packed.out(unchanged).expect("original digest"), edited.out(unchanged).expect("edited digest"));
        assert_ne!(packed.out(changed).expect("original digest"), edited.out(changed).expect("edited digest"));
    }

    /// Why these tests drop an error on purpose ([`bstd::error::ignored`]).
    #[derive(Clone, Copy)]
    enum TestIgnore {
        /// The layout's refusal is asserted by its words (`refused.contains("gone.toml")`): it is
        /// formatted into the test's answer and ended.
        AssertedByWords,
    }

    impl bstd::error::Why for TestIgnore {
        fn id(self) -> &'static str {
            match self {
                TestIgnore::AssertedByWords => "asserted-by-words: the test formats the layout's refusal into its answer and asserts the words",
            }
        }
    }

    /// The owner's /Volumes/Projects/tmp/hello-world/Cargo.toml, as written.
    const HELLO: &str = "[package]\nname = \"hello-world\"\nversion = \"0.1.0\"\nedition = \"blaze-2026.11\"\n\n[dependencies]\nbstd = { package = \"blaze-std\", path = \"/Volumes/Projects/blaze-macbuild-1112/crates/blaze-std\" }\n";

    /// A package in the blaze edition whose dependency is by absolute path: its crate root is a
    /// part in the 2024 syntax with its path, and the dependency a finding on its key.
    #[test]
    fn a_blaze_edition_package_with_an_outside_dependency_is_read_and_the_dependency_named_on_its_key() {
        let io = Io::simulated(SimWorld::new(1, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
        let frame = cx.frame();
        let root = io.need_fs().expect("files").open_dir(&cx, &Path::new("data").expect("a path")).expect("open");
        root.publish(&cx, &Path::new("Cargo.toml").expect("a path"), Content::bytes(HELLO.as_bytes()), Durable::No).expect("write");
        root.publish(&cx, &Path::new("src/main.rs").expect("a path"), Content::bytes(b"fn main() {}"), Durable::No).expect("write");
        // A stale lock, as the owner's hello-world has: with nothing outside to reach, unread.
        root.publish(&cx, &Path::new("Cargo.lock").expect("a path"), Content::bytes(b"version = 4\n"), Durable::No).expect("write");
        let erased = blaze_own::Erased::new(frame);
        let mut rows = Rows::new_in(frame);
        let laid = lay(&cx, &root, &FromMeta { swept_at_ns: 0 }, &mut rows, blaze_toolchain::ToolchainId([0; 32]), blaze_own::testing::heap(), frame, erased.handle()).expect("laid");
        assert_eq!(laid.root.findings.len(), 0, "{:?}", core::str::from_utf8(&laid.root.messages));
        // The members' own lock stands in for it (graph.rs `members_lock`): the graph and the
        // names world are made from the toolchain and the member alone.
        let lock = laid.lock.as_ref().expect("the members' own lock");
        assert_ne!(lock.text, b"version = 4\n", "the stale file is never the lock");
        assert!(laid.parts.is_some(), "the member is matched to its own lock");
        let [(name, member)] = laid.members.as_slice() else { panic!("one member: {}", laid.members.len()) };
        assert_eq!(*name, Name::manifest(b"Cargo.toml"));
        let edition = crate::work::FileEdition::of_package(edition::PackageEdition::of_manifest("blaze-2026.11").unwrap()).byte();
        assert_eq!(member.parts.as_slice(), [Part { name: Name::file(b"src/main.rs"), locate: Locate::File { edition }, place: 0 }]);
        let [(rule, start, end, at, to)] = member.findings.as_slice() else { panic!("one finding") };
        // Under the blaze edition the line naming bstd is the toolchain's crate named again: the
        // finding is the whole line with its newline, which its fix deletes.
        let line = "bstd = { package = \"blaze-std\", path = \"/Volumes/Projects/blaze-macbuild-1112/crates/blaze-std\" }\n";
        assert_eq!((*rule, &HELLO[bstd::int::idx(*start)..bstd::int::idx(*end)], &member.messages[*at..*to]), (TOOLCHAIN_NAMED, line, &b"bstd"[..]));
        let mut fixed = std::string::String::from(&HELLO[..bstd::int::idx(*start)]);
        fixed.push_str(&HELLO[bstd::int::idx(*end)..]);
        assert_eq!(fixed, "[package]\nname = \"hello-world\"\nversion = \"0.1.0\"\nedition = \"blaze-2026.11\"\n\n[dependencies]\n");
        // What it read: the manifest, and the listing of `src`.
        let read: std::vec::Vec<&str> = rows.rows.iter().map(|leaf| rows.path(leaf)).collect();
        assert!(read.contains(&"Cargo.toml") && read.contains(&"src"), "{read:?}");
        assert!(!read.contains(&"Cargo.lock"), "{read:?}");
    }

    /// Control: the same line in a Rust-edition package is an ordinary dependency, not the
    /// toolchain's crate named again.
    #[test]
    fn a_rust_edition_package_naming_bstd_keeps_its_line() {
        let io = Io::simulated(SimWorld::new(1, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
        let frame = cx.frame();
        let root = io.need_fs().expect("files").open_dir(&cx, &Path::new("data").expect("a path")).expect("open");
        let manifest = HELLO.replace("blaze-2026.11", "2024");
        root.publish(&cx, &Path::new("Cargo.toml").expect("a path"), Content::bytes(manifest.as_bytes()), Durable::No).expect("write");
        root.publish(&cx, &Path::new("src/main.rs").expect("a path"), Content::bytes(b"fn main() {}"), Durable::No).expect("write");
        root.publish(&cx, &Path::new("Cargo.lock").expect("a path"), Content::bytes(b"version = 4\n"), Durable::No).expect("write");
        let erased = blaze_own::Erased::new(frame);
        let mut rows = Rows::new_in(frame);
        let laid = lay(&cx, &root, &FromMeta { swept_at_ns: 0 }, &mut rows, blaze_toolchain::ToolchainId([0; 32]), blaze_own::testing::heap(), frame, erased.handle()).expect("laid");
        let [(_, member)] = laid.members.as_slice() else { panic!("one member") };
        assert!(member.findings.is_empty());
        // An outside dependency is the unit-graph job's to read: nothing is said of it here, but
        // the lock is read (the control of the stale lock left unread above).
        assert!(laid.root.findings.iter().all(|finding| finding.0 == crate::fetch::LOCK_UNREAD), "{:?}", core::str::from_utf8(&laid.root.messages));
        let read: std::vec::Vec<&str> = rows.rows.iter().map(|leaf| rows.path(leaf)).collect();
        assert!(read.contains(&"Cargo.lock"), "{read:?}");
    }

    /// A workspace whose members name outside dependencies lays with no finding: reading them
    /// is the unit-graph job's (finding 10, `dependencies-not-read`, is retired).
    #[test]
    fn outside_dependencies_are_no_finding_of_the_layout() {
        let io = Io::simulated(SimWorld::new(1, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
        let frame = cx.frame();
        let root = io.need_fs().expect("files").open_dir(&cx, &Path::new("data").expect("a path")).expect("open");
        let put = |path: &str, text: &str| {
            root.publish(&cx, &Path::new(path).expect("a path"), Content::bytes(text.as_bytes()), Durable::No).expect("write");
        };
        put("Cargo.toml", "[workspace]\nmembers = [\"a\", \"b\"]\n\n[workspace.dependencies]\nserde = \"1\"\n");
        put("a/Cargo.toml", "[package]\nname = \"a\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dependencies]\nserde = \"1\"\ntokio = \"1\"\nzstd = \"1\"\n");
        put("b/Cargo.toml", "[package]\nname = \"b\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dependencies]\na = { path = \"../a\" }\nserde = \"1\"\nanyhow = \"1\"\nbytes = \"1\"\n");
        put("a/src/lib.rs", "");
        put("b/src/lib.rs", "");
        let erased = blaze_own::Erased::new(frame);
        let mut rows = Rows::new_in(frame);
        let laid = lay(&cx, &root, &FromMeta { swept_at_ns: 0 }, &mut rows, blaze_toolchain::ToolchainId([0; 32]), blaze_own::testing::heap(), frame, erased.handle()).expect("laid");
        assert!(laid.members.iter().all(|(_, member)| member.findings.is_empty()));
        assert!(laid.root.findings.is_empty(), "{:?}", core::str::from_utf8(&laid.root.messages));
    }

    /// The workspace laid from `files` (path, text), in a simulated tree.
    fn laid_of(files: &[(&str, &str)], check: impl FnOnce(&Laid<'_>)) {
        let io = Io::simulated(SimWorld::new(1, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
        let frame = cx.frame();
        let root = io.need_fs().expect("files").open_dir(&cx, &Path::new("data").expect("a path")).expect("open");
        for (path, text) in files {
            root.publish(&cx, &Path::new(path).expect("a path"), Content::bytes(text.as_bytes()), Durable::No).expect("write");
        }
        let erased = blaze_own::Erased::new(frame);
        let mut rows = Rows::new_in(frame);
        let laid = lay(&cx, &root, &FromMeta { swept_at_ns: 0 }, &mut rows, blaze_toolchain::ToolchainId([0; 32]), blaze_own::testing::heap(), frame, erased.handle()).expect("laid");
        check(&laid);
    }

    #[test]
    fn blaze_target_refusals_are_structured_findings_on_their_manifests() {
        let cases = [
            ("", Some("build.rs"), Some(BLAZE_EDITION_BUILD_SCRIPT), "[package]"),
            ("build = \"gen.rs\"\n", Some("gen.rs"), Some(BLAZE_EDITION_BUILD_SCRIPT), "build = \"gen.rs\""),
            ("\n[lib]\nproc-macro = true\n", None, Some(BLAZE_EDITION_PROC_MACRO), "[lib]"),
            ("build = false\n", Some("build.rs"), None, ""),
        ];
        for (tail, script, rule, line) in cases {
            for edition in ["blaze-2026.11", "2024"] {
                let manifest = format!("[package]\nname = \"pkg\"\nversion = \"0.1.0\"\nedition = \"{edition}\"\n{tail}");
                let expected_rule = rule.filter(|_| edition == "blaze-2026.11");
                let check = |made: &Made<'_>, script: Option<&str>| {
                    if let Some(expected_rule) = expected_rule {
                        let [(rule, start, end, at, to)] = made.findings.as_slice() else {
                            panic!("expected one finding, got {:?}", made.findings);
                        };
                        let message = script.map_or_else(|| "pkg".to_owned(), |path| format!("pkg\x1f{path}"));
                        assert_eq!(*rule, expected_rule);
                        assert_eq!(&manifest[bstd::int::idx(*start)..bstd::int::idx(*end)], line);
                        assert_eq!(&made.messages[*at..*to], message.as_bytes());
                    } else {
                        assert!(made.findings.is_empty(), "{:?}", core::str::from_utf8(&made.messages));
                    }
                };
                let mut files = std::vec![("Cargo.toml", manifest.as_str()), ("src/lib.rs", "")];
                if let Some(script_path) = script {
                    files.push((script_path, "fn main() {}"));
                }
                laid_of(&files, |laid| {
                    if expected_rule.is_some() {
                        check(&laid.root, script);
                        assert!(laid.members.is_empty());
                    } else {
                        assert!(laid.root.findings.is_empty());
                        let [(_, member)] = laid.members.as_slice() else { panic!("expected one member") };
                        check(member, script);
                    }
                    assert_eq!(laid.has_graph(), expected_rule.is_none());
                });
                let mut files = std::vec![
                    ("Cargo.toml", "[workspace]\nmembers = [\"pkg\"]\n"),
                    ("pkg/Cargo.toml", manifest.as_str()),
                    ("pkg/src/lib.rs", ""),
                ];
                let nested_script = script.map(|path| format!("pkg/{path}"));
                if let Some(script_path) = nested_script.as_deref() {
                    files.push((script_path, "fn main() {}"));
                }
                laid_of(&files, |laid| {
                    assert!(laid.root.findings.is_empty());
                    let [(name, member)] = laid.members.as_slice() else { panic!("expected one member") };
                    assert_eq!(*name, Name::manifest(b"pkg/Cargo.toml"));
                    check(member, nested_script.as_deref());
                    assert_eq!(laid.has_graph(), expected_rule.is_none());
                });
            }
        }
    }

    #[test]
    fn blaze_build_script_fix_pins_a_native_input_in_the_manifest_schema() {
        let callout = blaze_report::frame::lint_fix_box("blaze-edition-build-script").expect("build-script fix");
        let code = callout
            .options
            .iter()
            .find(|option| option.code_lines.first().is_some_and(|line| line.starts_with("[workspace.metadata.blaze.native.")))
            .expect("native input option");
        let text = code.code_lines.join("\n");
        let alloc = blaze_own::testing::heap().alloc();
        let inputs = blaze_toml::Document::with_parsed(&text, blaze_toml::Limits::CARGO, alloc, |doc| {
            blaze_manifest::native::NativeInputs::read(doc, alloc)
        })
        .expect("the fix is valid TOML")
        .expect("the fix is valid native-input metadata");
        assert_eq!(inputs.inputs.len(), 1);
        assert!(!inputs.inputs[0].grants.is_empty());
    }

    /// Keep paths alive after the simulated checkout and its frame have been dropped.
    fn macro_file_dirs<'a>(
        rows: &Rows<'_>,
        alloc: Alloc<'a>,
    ) -> Scratch<'a, crate::guarded::Guarded<'a, blaze_own::cap::String>> {
        with alloc = alloc {
            let mut dirs = Scratch::new();
            for leaf in rows.of(sweep::LeafKind::MacroFiles).filter(|leaf| !leaf.absent()) {
                dirs.push(crate::guarded::guard(blaze_own::cap::String::from_str(rows.path(leaf)), alloc));
            }
            dirs
        }
    }

    /// The `Units` parts of the member whose manifest is at `path`.
    fn member_parts(laid: &Laid<'_>, path: &str) -> std::vec::Vec<Name> {
        let (_, member) = laid.members.iter().find(|(name, _)| *name == Name::manifest(path.as_bytes())).expect("a member at the path");
        member.parts.iter().filter(|part| part.name.kind == blaze_drive::Kind::Units).map(|part| part.name).collect()
    }

    fn package(name: &str, tail: &str) -> std::string::String {
        format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n{tail}")
    }

    /// `run`'s closure (blaze-drive run_scope.rs) follows these parts: `app` depends on `lib_a`
    /// (a normal dependency), `lib_a` on `lib_b` (a build dependency), and `lib_c` is only
    /// `app`'s dev-dependency, which a program does not reach. Each listed member is at the
    /// source the root's units list it by, so the two records name one part one way.
    #[test]
    fn a_members_units_list_the_members_it_depends_on_and_no_dev_dependency() {
        let app = package("app", "\n[dependencies]\nlib_a = { path = \"../lib_a\" }\n\n[dev-dependencies]\nlib_c = { path = \"../lib_c\" }\n");
        let lib_a = package("lib_a", "\n[build-dependencies]\nlib_b = { path = \"../lib_b\" }\n");
        let (lib_b, lib_c) = (package("lib_b", ""), package("lib_c", ""));
        let files = [
            ("Cargo.toml", "[workspace]\nmembers = [\"app\", \"lib_a\", \"lib_b\", \"lib_c\"]\n"),
            ("app/Cargo.toml", app.as_str()),
            ("app/src/main.rs", "fn main() {}"),
            ("lib_a/Cargo.toml", lib_a.as_str()),
            ("lib_a/src/lib.rs", ""),
            ("lib_b/Cargo.toml", lib_b.as_str()),
            ("lib_b/src/lib.rs", ""),
            ("lib_c/Cargo.toml", lib_c.as_str()),
            ("lib_c/src/lib.rs", ""),
        ];
        laid_of(&files, |laid| {
            assert_eq!(member_parts(laid, "app/Cargo.toml"), [Name::manifest(b"lib_a/Cargo.toml")]);
            assert_eq!(member_parts(laid, "lib_a/Cargo.toml"), [Name::manifest(b"lib_b/Cargo.toml")]);
            assert_eq!(member_parts(laid, "lib_b/Cargo.toml"), std::vec::Vec::<Name>::new());
            assert_eq!(member_parts(laid, "lib_c/Cargo.toml"), std::vec::Vec::<Name>::new());
            for (_, member) in laid.members.iter() {
                assert!(member.findings.is_empty(), "{:?}", core::str::from_utf8(&member.messages));
                for part in member.parts.iter().filter(|part| part.name.kind == blaze_drive::Kind::Units) {
                    let listed = laid.root.parts.iter().find(|root| root.name == part.name).expect("the root lists every member");
                    assert_eq!(listed.locate, part.locate, "one part, one source");
                }
            }
        });
    }

    /// Control of the order: the same workspace with `lib_b` listed first and `app` last lays to
    /// the same member records (each member made after what it depends on, whatever the order).
    #[test]
    fn the_members_listing_does_not_depend_on_the_members_order() {
        let app = package("app", "\n[dependencies]\nlib_a = { path = \"../lib_a\" }\n");
        let lib_a = package("lib_a", "\n[dependencies]\nlib_b = { path = \"../lib_b\" }\n");
        let lib_b = package("lib_b", "");
        let tree = |members: &'static str| {
            let mut sources = std::vec::Vec::new();
            let files = [
                ("Cargo.toml", members),
                ("app/Cargo.toml", app.as_str()),
                ("app/src/main.rs", "fn main() {}"),
                ("lib_a/Cargo.toml", lib_a.as_str()),
                ("lib_a/src/lib.rs", ""),
                ("lib_b/Cargo.toml", lib_b.as_str()),
                ("lib_b/src/lib.rs", ""),
            ];
            laid_of(&files, |laid| {
                sources = laid.root.parts.iter().cloned().collect::<std::vec::Vec<Part>>();
            });
            sources
        };
        let forward = tree("[workspace]\nmembers = [\"app\", \"lib_a\", \"lib_b\"]\n");
        let backward = tree("[workspace]\nmembers = [\"lib_b\", \"lib_a\", \"app\"]\n");
        assert_eq!(forward, backward);
    }

    /// Two members that depend on each other (not a Rust workspace cargo builds) are a finding on
    /// the dependency line that closes the cycle, never a hang or a part left out in silence.
    #[test]
    fn a_cycle_of_members_is_a_finding_on_its_line() {
        let a = package("a", "\n[dependencies]\nb = { path = \"../b\" }\n");
        let b = package("b", "\n[dependencies]\na = { path = \"../a\" }\n");
        let files = [("Cargo.toml", "[workspace]\nmembers = [\"a\", \"b\"]\n"), ("a/Cargo.toml", a.as_str()), ("a/src/lib.rs", ""), ("b/Cargo.toml", b.as_str()), ("b/src/lib.rs", "")];
        laid_of(&files, |laid| {
            let findings: std::vec::Vec<&str> = laid
                .members
                .iter()
                .flat_map(|(_, member)| member.findings.iter().map(|(_, _, _, at, to)| core::str::from_utf8(&member.messages[*at..*to]).expect("words")))
                .collect();
            assert_eq!(findings.len(), 1, "{findings:?}");
            assert!(findings[0].contains("depends back on it"), "{findings:?}");
        });
    }

    /// What the layout of `files` gives a build script's unit from the cargo config's rustflags
    /// (no `--target`: the twin of a `--target` build is blaze-manifest rustflags_tests.rs), the
    /// units' source, and the config rows the layout read with whether each was there.
    #[expect(clippy::type_complexity, reason = "the fixture returns flags, the source digest and config reads")]
    fn rustflags_laid(files: &[(&str, &str)]) -> Result<(std::vec::Vec<std::string::String>, ContentId, std::vec::Vec<(std::string::String, bool)>), std::string::String> {
        let io = Io::simulated(SimWorld::new(1, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
        let frame = cx.frame();
        let root = io.need_fs().expect("files").open_dir(&cx, &Path::new("data").expect("a path")).expect("open");
        for (path, text) in files {
            root.publish(&cx, &Path::new(path).expect("a path"), Content::bytes(text.as_bytes()), Durable::No).expect("write");
        }
        let erased = blaze_own::Erased::new(frame);
        let mut rows = Rows::new_in(frame);
        let laid = lay(&cx, &root, &FromMeta { swept_at_ns: 0 }, &mut rows, blaze_toolchain::ToolchainId([0; 32]), blaze_own::testing::heap(), frame, erased.handle()).map_err(|error| {
            let words = format!("{error:?}");
            bstd::error::ignored(error, TestIgnore::AssertedByWords);
            words
        })?;
        let unit = blaze_manifest::rustflags::Unit { target_given: false, host_unit: true };
        let atoms = [("unix", None), ("target_vendor", Some("apple"))];
        let chosen = blaze_manifest::rustflags::choose(&laid.rustflags, blaze_manifest::rustflags::RustflagsEnv::default(), "aarch64-apple-darwin", &atoms, unit, blaze_own::testing::heap().alloc()).map_err(|error| error.to_string())?;
        let cfg = chosen.cfg.iter().map(|(name, _)| name.as_str().to_owned()).collect();
        let source = sweep::units_source(rows.rows.iter().map(|leaf| (rows.path(leaf), leaf)), frame);
        let config = rows.rows.iter().filter(|leaf| rows.path(leaf).starts_with(".cargo/")).map(|leaf| (rows.path(leaf).to_owned(), !leaf.absent())).collect();
        Ok((cfg, source, config))
    }

    const MEMBER: [(&str, &str); 2] = [("Cargo.toml", "[package]\nname = \"a\"\nversion = \"0.1.0\"\nedition = \"2024\"\n"), ("src/lib.rs", "")];

    /// turso's `.cargo/config.toml` `--cfg=tokio_unstable` reaches the units' cfg (ORACLE); with
    /// no config nothing does (TWIN), and both config names are read absent, so making one lays
    /// the graph again; `--cfg=other` gives `other` (CONTROL, rule 23) and moves the units' source
    /// (the graph's key, rule 21).
    #[test]
    fn a_cargo_config_rustflags_cfg_is_a_read_of_the_layout_and_reaches_the_units_cfg() {
        let with = |flag: &str| {
            let config = format!("[build]\nrustflags = [\"--cfg={flag}\"]\n");
            let mut files = MEMBER.to_vec();
            files.push((".cargo/config.toml", config.leak()));
            rustflags_laid(&files).expect("laid")
        };
        let (cfg, tokio, rows) = with("tokio_unstable");
        assert_eq!(cfg, ["tokio_unstable"]);
        assert_eq!(rows, [(".cargo/config".to_owned(), false), (".cargo/config.toml".to_owned(), true)]);
        let (cfg, other, _) = with("other");
        assert_eq!(cfg, ["other"]);
        assert_ne!(tokio, other, "an edited rustflags moves the units' source");
        let (cfg, none, rows) = rustflags_laid(&MEMBER).expect("laid");
        assert!(cfg.is_empty(), "{cfg:?}");
        assert_eq!(rows, [(".cargo/config".to_owned(), false), (".cargo/config.toml".to_owned(), false)]);
        assert_ne!(none, tokio);
    }

    /// tempo's `.cargo/config.toml` includes an optional `orb.toml`: absent, it is a row read
    /// absent and nothing else; present, its flags merge under the including file's. A missing
    /// include that is not optional is refused by name.
    #[test]
    fn a_cargo_config_include_is_read_under_the_including_file() {
        let tempo = "include = [{ path = \"orb.toml\", optional = true }]\n\n[alias]\nx = \"run --bin x\"\n";
        let mut files = MEMBER.to_vec();
        files.push((".cargo/config.toml", tempo));
        let (cfg, _, rows) = rustflags_laid(&files).expect("tempo's config");
        assert!(cfg.is_empty(), "{cfg:?}");
        assert!(rows.contains(&(".cargo/orb.toml".to_owned(), false)), "{rows:?}");
        files.push((".cargo/orb.toml", "[build]\nrustflags = [\"--cfg=orb\"]\n"));
        let (cfg, _, _) = rustflags_laid(&files).expect("with orb.toml");
        assert_eq!(cfg, ["orb"]);
        let mut files = MEMBER.to_vec();
        files.push((".cargo/config.toml", "include = [\"gone.toml\"]\n"));
        let refused = rustflags_laid(&files).expect_err("a missing include");
        assert!(refused.contains("gone.toml"), "{refused}");
    }

    /// BWU1 describes local members. Compare the actual world keys downstream of resolution,
    /// where a lock index becomes a package identity and the archive checksum joins the key.
    #[test]
    fn rule_21_registry_and_std_keys_are_independent_of_the_checkout() {
        use blaze_drive::unit_graph_task::{self, Entry as GraphEntry, Unheld};
        use blaze_fetch::pack::{Builder, Kind, Limits as PackLimits, Mode, PackView};
        use blaze_unit_graph::{Records, StoreSources, TargetDesc};
        use blaze_world::{CheckoutPath, Fetched, fixture};

        #[derive(Clone, Copy)]
        struct Archives<'a>(&'a [(ContentId, &'a [u8])]);
        impl<'a> Records<'a> for Archives<'a> {
            fn record(&mut self, source: &blaze_fetch::SourceId<'_>) -> Option<&'a [u8]> {
                self.0.iter().find(|(key, _)| *key == source.key()).map(|(_, bytes)| *bytes)
            }
        }

        struct Checkout;
        impl blaze_world::Tree for Checkout {
            fn file(&self, path: &str) -> Option<&[u8]> {
                panic!("constructing crate identities read checkout source {path}")
            }
        }

        struct Keys {
            member_out: ContentId,
            std: ContentId,
            dep: ContentId,
            app: ContentId,
        }

        const TRIPLE: &str = "aarch64-apple-darwin";
        const DEP: &str = "[package]\nname = \"dep\"\nversion = \"1.0.0\"\nedition = \"2021\"\n[features]\nfast = []\nsmall = []\n[dependencies]\nleaf = \"1\"\n";
        let resolve = |checkout: &str, dir: &str, checksum: u8, features: &str, leaf: &str, patch: bool| {
            let io = Io::simulated(SimWorld::new(1, Limits::USUAL));
            let cx = io.cx(BUDGET, TASK_FRAME).expect("context");
            let frame = cx.frame();
            let erased = blaze_own::Erased::new(frame);
            let alloc = erased.handle();
            let heap = blaze_own::testing::heap();
            let fs = io.need_fs().expect("files");
            let root = fs.open_dir(&cx, &Path::new(checkout).expect("checkout path")).expect("checkout");
            let put = |path: &str, text: &str| {
                let path = Path::new(&format!("{dir}/{path}")).expect("path");
                root.publish(&cx, &path, Content::bytes(text.as_bytes()), Durable::No).expect("write");
            };
            let (id, files) = fixture::shelf(TRIPLE, fixture::STD, &[("panic", Some("unwind"))], alloc);
            for (file, bytes) in files {
                let path = Path::new(&format!("h/{}/{file}", crate::toolchain::SHELF)).expect("shelf path");
                fs.root().publish(&cx, &path, Content::bytes(&bytes), Durable::No).expect("install fixture");
            }
            let mut shelf = crate::toolchain::HomeShelf::open(&cx, &fs, "/h", frame).expect("shelf");
            let mut records: GuardedVec<'_, (ContentId, &[u8])> = GuardedVec::new_in(frame.arena().alloc());
            let mut registry = |name: &str, version: &str, byte: u8, manifest: &str| {
                // A prefix-only checksum key must fail the archive substitution control.
                let mut sha256 = [0; 32];
                sha256[31] = byte;
                let limits = PackLimits { most_files: 8, most_bytes: 1 << 16, most_path: 128 };
                let size = u64::try_from(manifest.len()).expect("fixture size");
                let mut pack = Builder::new(Kind::Crate, sha256, limits, size, alloc).expect("pack");
                pack.file("Cargo.toml", Mode::File, manifest.as_bytes()).expect("manifest");
                pack.file("src/lib.rs", Mode::File, b"").expect("library");
                let key = blaze_fetch::SourceId::Crate { name, version, sha256 }.key();
                records.push((key, frame.alloc_slice_copy(&pack.finish().expect("archive"))));
                let hex = crate::fetch::key_hex(&ContentId(sha256));
                format!("source = \"registry+https://github.com/rust-lang/crates.io-index\"\nchecksum = \"{}\"\n", core::str::from_utf8(&hex).expect("hex"))
            };
            let mut extra_lock = "";
            let dep_source = if patch {
                put("Cargo.toml", "[workspace]\nmembers = [\"app\", \"dep\"]\nresolver = \"2\"\n[patch.crates-io]\ndep = { path = \"dep\" }\n");
                put("dep/Cargo.toml", DEP);
                put("dep/src/lib.rs", "");
                std::string::String::new()
            } else {
                if checkout == "second" {
                    put("Cargo.toml", "[workspace]\nmembers = [\"another\", \"app\"]\nresolver = \"2\"\n");
                    put("another/Cargo.toml", "[package]\nname = \"another\"\nversion = \"0.1.0\"\nedition = \"2021\"\n");
                    put("another/src/lib.rs", "");
                    extra_lock = "[[package]]\nname = \"another\"\nversion = \"0.1.0\"\n";
                } else {
                    put("Cargo.toml", "[workspace]\nmembers = [\"app\"]\nresolver = \"2\"\n");
                }
                registry("dep", "1.0.0", checksum, DEP)
            };
            let leaf_source = registry("leaf", leaf, 3, &format!("[package]\nname = \"leaf\"\nversion = \"{leaf}\"\nedition = \"2021\"\n"));
            put("app/Cargo.toml", &format!("[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n[dependencies]\ndep = {{ version = \"1\", features = [{features}] }}\n"));
            put("app/src/lib.rs", "");
            put("Cargo.lock", &format!("version = 4\n{extra_lock}\
                [[package]]\nname = \"app\"\nversion = \"0.1.0\"\ndependencies = [\"dep\"]\n\
                [[package]]\nname = \"dep\"\nversion = \"1.0.0\"\n{dep_source}dependencies = [\"leaf\"]\n\
                [[package]]\nname = \"leaf\"\nversion = \"{leaf}\"\n{leaf_source}"));
            let mut rows = Rows::new_in(frame);
            let manifest = format!("{dir}/Cargo.toml");
            let mut laid = lay_with_manifest(&cx, &root, &FromMeta { swept_at_ns: 0 }, &mut rows, id, heap, frame, alloc, Some(&manifest)).expect("layout");
            let source = sweep::units_source(rows.rows.iter().map(|leaf| (rows.path(leaf), leaf)), frame);
            let packed = with alloc = alloc { WorkspaceUnits::pack(&laid.members, source) }.expect("pack members");
            let members = WorkspaceUnits::open(&packed).expect("BWU1");
            let member_out = members.out(members.index(Name::manifest(format!("{dir}/app/Cargo.toml").as_bytes())).expect("app")).expect("app digest");
            let lock = laid.lock.as_ref().expect("lock");
            let target = || TargetDesc::new(TRIPLE, [], heap.alloc());
            let graph = crate::graph::Graph::new(laid.parts.take().expect("graph parts"), lock, source, target(), target(), false, heap, frame);
            let archives = Archives(&records);
            let unheld = Unheld { failed: &[], refused: &[] };
            let result = unit_graph_task::run(graph.inputs(), lock.lock, archives, PackView::open_source, unheld, heap.alloc()).expect("resolve");
            let GraphEntry::Made(made) = result else { panic!("all archives supplied") };
            assert!(made.findings.is_empty() && made.left_out.is_empty(), "fixture must resolve every package cleanly");
            let decoded = blaze_unit_graph::record::decode(made.record.as_slice(), alloc).expect("unit graph");
            let mut paths = blaze_run::guarded::GuardedVec::new_in(frame.arena().alloc());
            paths.extend(graph.member_dirs().iter().map(|d| CheckoutPath { id: d.id, dir: d.dir.as_str(), kind: d.kind }));
            let mut store = StoreSources::new(lock.lock, archives, PackView::open_source, alloc).expect("store");
            let mut packages = Fetched { store: &mut store, paths: &paths, lock: lock.lock, alloc: erased.bump() };
            let listed = blaze_world::open_list(&mut shelf, id, TRIPLE, &decoded.graph, lock.lock, &mut packages, erased.bump()).unwrap_or_else(|e| panic!("{e}"));
            let listed = blaze_own::Box::into_bump_ref(blaze_own::Box::new_in(listed, frame));
            let world = blaze_world::world(&decoded.graph, lock.lock, listed, &mut packages, &Checkout, erased.bump()).unwrap_or_else(|e| panic!("{e}"));
            assert!(world.refused.is_empty(), "fixture must admit every crate");
            let key = |name: &str| {
                let krate = world.crates.iter().find(|c| c.input.name == name).unwrap_or_else(|| panic!("missing {name}"));
                if name == "dep" {
                    assert_eq!(krate.member, patch);
                }
                krate.input.key.0
            };
            Keys { member_out, std: key("std"), dep: key("dep"), app: key("app") }
        };

        let both = "\"fast\", \"small\"";
        let base = resolve("first", "ws", 1, both, "1.0.0", false);
        let moved = resolve("second", "nested/project", 1, "\"small\", \"fast\"", "1.0.0", false);
        assert_ne!(base.member_out, moved.member_out);
        assert_ne!(base.app, moved.app);
        assert_eq!(base.std, moved.std);
        assert_eq!(base.dep, moved.dep);
        for (input, changed) in [
            ("archive checksum", resolve("first", "ws", 2, both, "1.0.0", false)),
            ("selected features", resolve("first", "ws", 1, "\"fast\"", "1.0.0", false)),
            ("dependency version", resolve("first", "ws", 1, both, "1.1.0", false)),
            ("member patch", resolve("first", "ws", 1, both, "1.0.0", true)),
        ] {
            assert_eq!(base.std, changed.std, "{input} moved std");
            assert_ne!(base.dep, changed.dep, "{input} left dep unchanged");
            assert_ne!(base.app, changed.app, "{input} did not propagate to app");
        }
    }

    /// `[patch.crates-io]` and transitive path dependencies outside `[workspace.members]` are
    /// tracked as layout leaves (so editing them moves `units_source`), skipped cleanly when
    /// absent from `Cargo.lock`, classified as `PathKind::External`, and resolve `UnitGraph`
    /// without hitting `PathNotLaidOut`.
    #[test]
    fn patch_and_transitive_path_packages_track_leaves_and_resolve_unit_graph() {
        const ROOT_TOML: &str = "\
[workspace]
members = [\"crates/app\"]
exclude = [\"vendor/patched\", \"vendor/helper\", \"vendor/unused\"]

[patch.crates-io]
patched = { path = \"vendor/patched\" }
unused = { path = \"vendor/unused\" }
";
        const APP_TOML: &str = "\
[package]
name = \"app\"
version = \"0.1.0\"
edition = \"2024\"

[dependencies]
patched = \"1.0\"
";
        const HELPER_TOML: &str = "[package]\nname = \"helper\"\nversion = \"0.1.0\"\nedition = \"2021\"\n";
        const UNUSED_TOML: &str = "[package]\nname = \"unused\"\nversion = \"0.1.0\"\nedition = \"2021\"\n";
        const LOCK_TOML: &str = "\
version = 4

[[package]]
name = \"app\"
version = \"0.1.0\"
dependencies = [\"patched\"]

[[package]]
name = \"patched\"
version = \"1.0.0\"
dependencies = [\"helper\"]

[[package]]
name = \"helper\"
version = \"0.1.0\"
";
        let run_once = |patched_toml: &str| {
            let io = Io::simulated(SimWorld::new(1, Limits::USUAL));
            let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
            let frame = cx.frame();
            let root = io.need_fs().expect("files").open_dir(&cx, &Path::new("data").expect("a path")).expect("open");
            let put = |path: &str, text: &str| {
                root.publish(&cx, &Path::new(path).expect("a path"), Content::bytes(text.as_bytes()), Durable::No).expect("write");
            };
            put("Cargo.toml", ROOT_TOML);
            put("Cargo.lock", LOCK_TOML);
            put("crates/app/Cargo.toml", APP_TOML);
            put("crates/app/src/lib.rs", "pub fn f() {}");
            put("vendor/patched/Cargo.toml", patched_toml);
            put("vendor/patched/src/lib.rs", "pub fn p() {}");
            put("vendor/helper/Cargo.toml", HELPER_TOML);
            put("vendor/helper/src/lib.rs", "pub fn h() {}");
            put("vendor/unused/Cargo.toml", UNUSED_TOML);
            put("vendor/unused/src/lib.rs", "");
            let erased = blaze_own::Erased::new(frame);
            let mut rows = Rows::new_in(frame);
            let mut laid = lay(&cx, &root, &FromMeta { swept_at_ns: 0 }, &mut rows, blaze_toolchain::ToolchainId([0; 32]), blaze_own::testing::heap(), frame, erased.handle()).expect("laid");
            let source = sweep::units_source(rows.rows.iter().map(|leaf| (rows.path(leaf), leaf)), frame);
            let heap = blaze_own::testing::heap();
            let mut tracked = blaze_run::guarded::GuardedVec::new_in(heap.alloc());
            tracked.extend(rows.rows.iter().filter(|l| !l.absent()).map(|l| blaze_own::String::from_str_in(rows.path(l), heap.alloc())));
            let mut path_roots = blaze_run::guarded::GuardedVec::new_in(heap.alloc());
            path_roots.extend(laid.path_roots.iter().map(|(p, _)| blaze_own::String::from_str_in(p, heap.alloc())));
            let parts = laid.parts.take().expect("graph parts");
            let lock = laid.lock.as_ref().expect("lock");
            let desc = || blaze_unit_graph::TargetDesc {
                triple: blaze_unit_graph::Text::from_str_in("aarch64-apple-darwin", heap.alloc()),
                cfg: blaze_unit_graph::scratch(heap.alloc()),
            };
            let graph = crate::graph::Graph::new(parts, lock, source, desc(), desc(), false, heap, frame);
            let mut dirs = blaze_run::guarded::GuardedVec::new_in(heap.alloc());
            dirs.extend(graph.member_dirs().iter().map(|d| (blaze_own::String::from_str_in(d.dir.as_str(), heap.alloc()), d.kind)));
            struct NoRecords;
            impl<'a> blaze_unit_graph::Records<'a> for NoRecords {
                fn record(&mut self, _: &blaze_fetch::SourceId<'_>) -> Option<&'a [u8]> {
                    None
                }
            }
            let unheld = blaze_drive::unit_graph_task::Unheld { failed: &[], refused: &[] };
            let resolved = match blaze_drive::unit_graph_task::run(graph.inputs(), lock.lock, NoRecords, blaze_fetch::pack::PackView::open_source_put, unheld, heap.alloc()) {
                Ok(blaze_drive::unit_graph_task::Entry::Made(made)) => {
                    let decoded = blaze_unit_graph::record::decode(made.record.as_slice(), heap.alloc()).expect("decode graph");
                    let mut names = blaze_run::guarded::GuardedVec::new_in(heap.alloc());
                    names.extend(decoded.graph.units.iter().map(|u| blaze_own::String::from_str_in(u.name.as_str(), heap.alloc())));
                    Ok(names)
                }
                Ok(blaze_drive::unit_graph_task::Entry::Need(need)) => Err(format!("unexpected need: {}", need.len())),
                Ok(blaze_drive::unit_graph_task::Entry::NotFetched { count }) => Err(format!("not fetched: {count}")),
                Err(why) => Err(format!("graph failed: {why}")),
            };
            (source, tracked, path_roots, dirs, resolved)
        };
        let patched_a = "[package]\nname = \"patched\"\nversion = \"1.0.0\"\nedition = \"2021\"\n\n[dependencies]\nhelper = { path = \"../helper\" }\n";
        let patched_b = "[package]\nname = \"patched\"\nversion = \"1.0.0\"\nedition = \"2021\"\ndescription = \"edited\"\n\n[dependencies]\nhelper = { path = \"../helper\" }\n";
        let (src_a, tracked, path_roots, dirs, resolved) = run_once(patched_a);
        assert!(tracked.iter().any(|p| p.as_str() == "vendor/patched/Cargo.toml"), "patched manifest tracked: {tracked:?}");
        assert!(tracked.iter().any(|p| p.as_str() == "vendor/helper/Cargo.toml"), "helper manifest tracked: {tracked:?}");
        assert!(path_roots.iter().any(|p| p.as_str() == "vendor/patched/src/lib.rs"), "patched root recorded: {path_roots:?}");
        assert!(path_roots.iter().any(|p| p.as_str() == "vendor/helper/src/lib.rs"), "helper root recorded: {path_roots:?}");
        assert!(dirs.iter().any(|(d, k)| d.as_str() == "crates/app" && *k == blaze_world::PathKind::Member), "dirs: {dirs:?}");
        assert!(dirs.iter().any(|(d, k)| d.as_str() == "vendor/patched" && *k == blaze_world::PathKind::External), "dirs: {dirs:?}");
        assert!(dirs.iter().any(|(d, k)| d.as_str() == "vendor/helper" && *k == blaze_world::PathKind::External), "dirs: {dirs:?}");
        assert!(!dirs.iter().any(|(d, _)| d.as_str() == "vendor/unused"), "unused patch must not be in locked dirs: {dirs:?}");
        let units = resolved.expect("unit graph must resolve cleanly");
        assert!(units.iter().any(|u| u.as_str() == "app"), "units: {units:?}");
        assert!(units.iter().any(|u| u.as_str() == "patched"), "units: {units:?}");
        assert!(units.iter().any(|u| u.as_str() == "helper"), "units: {units:?}");
        let (src_b, _, _, _, _) = run_once(patched_b);
        assert_ne!(src_a, src_b, "editing patched Cargo.toml must invalidate units_source");
    }

    #[test]
    fn std_bstd_refuses_rust_edition_workspace_member() {
        const ROOT_BSTD: &str = "[workspace]\nmembers = [\"app\"]\n\n[workspace.metadata.blaze]\nstd = \"bstd\"\n";
        const ROOT_RUST: &str = "[workspace]\nmembers = [\"app\"]\n\n[workspace.metadata.blaze]\nstd = \"rust\"\n";
        const ROOT_ABSENT: &str = "[workspace]\nmembers = [\"app\"]\n";
        const APP: &str = "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";

        let mut bstd_out = ContentId([0; 32]);
        let mut bstd_locate = Locate::Source(ContentId([0; 32]));
        laid_of(&[("Cargo.toml", ROOT_BSTD), ("app/Cargo.toml", APP), ("app/src/lib.rs", "")], |laid| {
            assert!(laid.root.findings.is_empty(), "{:?}", core::str::from_utf8(&laid.root.messages));
            let [(name, member)] = laid.members.as_slice() else { panic!("one member: {}", laid.members.len()) };
            assert_eq!(*name, Name::manifest(b"app/Cargo.toml"));
            let [(rule, start, end, at, to)] = member.findings.as_slice() else {
                panic!("expected one STD_NOT_BSTD finding, got {:?}", member.findings);
            };
            let start = usize::try_from(*start).expect("start fits usize");
            let end = usize::try_from(*end).expect("end fits usize");
            assert_eq!(*rule, STD_NOT_BSTD);
            assert_eq!(&APP[start..end], "[package]");
            assert_eq!(&member.messages[*at..*to], b"app\x1f2024");
            bstd_out = member.out;
            bstd_locate = laid.root.parts[0].locate;
        });

        laid_of(&[("Cargo.toml", ROOT_RUST), ("app/Cargo.toml", APP), ("app/src/lib.rs", "")], |laid| {
            assert!(laid.root.findings.is_empty(), "{:?}", core::str::from_utf8(&laid.root.messages));
            let [(_, member)] = laid.members.as_slice() else { panic!("one member") };
            assert!(member.findings.is_empty(), "{:?}", core::str::from_utf8(&member.messages));
            assert_ne!(member.out, bstd_out, "std policy flag must move member units out (rule 21)");
            assert_ne!(laid.root.parts[0].locate, bstd_locate, "member_source must move with policy and findings");
        });

        laid_of(&[("Cargo.toml", ROOT_ABSENT), ("app/Cargo.toml", APP), ("app/src/lib.rs", "")], |laid| {
            assert!(laid.root.findings.is_empty(), "{:?}", core::str::from_utf8(&laid.root.messages));
            let [(_, member)] = laid.members.as_slice() else { panic!("one member") };
            assert!(member.findings.is_empty(), "{:?}", core::str::from_utf8(&member.messages));
        });
    }

    #[test]
    fn std_bstd_accepts_blaze_edition_workspace_member() {
        const ROOT_BSTD: &str = "[workspace]\nmembers = [\"app\"]\n\n[workspace.metadata.blaze]\nstd = \"bstd\"\n";
        const ROOT_RUST: &str = "[workspace]\nmembers = [\"app\"]\n\n[workspace.metadata.blaze]\nstd = \"rust\"\n";
        const APP: &str = "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"blaze-2026.11\"\n";

        let mut bstd_out = ContentId([0; 32]);
        laid_of(&[("Cargo.toml", ROOT_BSTD), ("app/Cargo.toml", APP), ("app/src/lib.rs", "")], |laid| {
            assert!(laid.root.findings.is_empty(), "{:?}", core::str::from_utf8(&laid.root.messages));
            let [(_, member)] = laid.members.as_slice() else { panic!("one member") };
            assert!(member.findings.is_empty(), "{:?}", core::str::from_utf8(&member.messages));
            bstd_out = member.out;
        });

        laid_of(&[("Cargo.toml", ROOT_RUST), ("app/Cargo.toml", APP), ("app/src/lib.rs", "")], |laid| {
            let [(_, member)] = laid.members.as_slice() else { panic!("one member") };
            assert!(member.findings.is_empty(), "{:?}", core::str::from_utf8(&member.messages));
            assert_ne!(member.out, bstd_out, "member units out must depend on std policy even with 0 findings (rule 21)");
        });
    }

    #[test]
    fn std_bstd_skips_pure_proc_macro_workspace_member() {
        const ROOT: &str = "[workspace]\nmembers = [\"macros\", \"mixed\"]\n\n[workspace.metadata.blaze]\nstd = \"bstd\"\n";
        const MACROS: &str = "[package]\nname = \"macros\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[lib]\nproc-macro = true\n";
        const MIXED: &str = "[package]\nname = \"mixed\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[lib]\nproc-macro = true\n";

        laid_of(
            &[
                ("Cargo.toml", ROOT),
                ("macros/Cargo.toml", MACROS),
                ("macros/src/lib.rs", ""),
                ("mixed/Cargo.toml", MIXED),
                ("mixed/src/lib.rs", ""),
                ("mixed/src/main.rs", "fn main() {}"),
            ],
            |laid| {
                assert!(laid.root.findings.is_empty(), "{:?}", core::str::from_utf8(&laid.root.messages));
                let (_, macros) = laid.members.iter().find(|(name, _)| *name == Name::manifest(b"macros/Cargo.toml")).expect("macros member");
                assert!(macros.findings.is_empty(), "pure proc-macro must be skipped: {:?}", core::str::from_utf8(&macros.messages));
                let (_, mixed) = laid.members.iter().find(|(name, _)| *name == Name::manifest(b"mixed/Cargo.toml")).expect("mixed member");
                let [(rule, _, _, at, to)] = mixed.findings.as_slice() else {
                    panic!("proc-macro with a bin target must be refused, got {:?}", mixed.findings);
                };
                assert_eq!(*rule, STD_NOT_BSTD);
                assert_eq!(&mixed.messages[*at..*to], b"mixed\x1f2024");
            },
        );
    }

    #[test]
    fn std_bstd_allow_rust_permits_listed_member_and_refuses_others() {
        const ROOT: &str = "[workspace]\nmembers = [\"legacy\", \"other\"]\n\n[workspace.metadata.blaze]\nstd = \"bstd\"\nstd-allow-rust = [\"legacy\"]\n";
        const LEGACY: &str = "[package]\nname = \"legacy\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";
        const OTHER: &str = "[package]\nname = \"other\"\nversion = \"0.1.0\"\nedition = \"2021\"\n";

        laid_of(
            &[
                ("Cargo.toml", ROOT),
                ("legacy/Cargo.toml", LEGACY),
                ("legacy/src/lib.rs", ""),
                ("other/Cargo.toml", OTHER),
                ("other/src/lib.rs", ""),
            ],
            |laid| {
                assert!(laid.root.findings.is_empty(), "{:?}", core::str::from_utf8(&laid.root.messages));
                let (_, legacy) = laid.members.iter().find(|(name, _)| *name == Name::manifest(b"legacy/Cargo.toml")).expect("legacy member");
                assert!(legacy.findings.is_empty(), "{:?}", core::str::from_utf8(&legacy.messages));
                let (_, other) = laid.members.iter().find(|(name, _)| *name == Name::manifest(b"other/Cargo.toml")).expect("other member");
                let [(rule, _, _, at, to)] = other.findings.as_slice() else {
                    panic!("expected one STD_NOT_BSTD finding on other, got {:?}", other.findings);
                };
                assert_eq!(*rule, STD_NOT_BSTD);
                assert_eq!(&other.messages[*at..*to], b"other\x1f2021");
            },
        );
    }

    /// A member named in `std-vendored-upstream` meets the gate whatever its root says, and with a
    /// gate byte of its own: the same member, root and manifest named in `std-allow-rust` instead
    /// has another units output. The control, named in neither, is refused.
    #[test]
    fn std_bstd_vendored_upstream_meets_the_gate_apart_from_allow_rust() {
        const UPSTREAM: &str = "[package]\nname = \"upstream\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";
        const ROOT_TEXT: &str = "use std::fmt;\npub fn f(_: &dyn fmt::Debug) {}\n";
        let under = |list: &str| {
            let root = format!("[workspace]\nmembers = [\"upstream\"]\n\n[workspace.metadata.blaze]\nstd = \"bstd\"\n{list}");
            let mut got = None;
            laid_of(&[("Cargo.toml", root.as_str()), ("upstream/Cargo.toml", UPSTREAM), ("upstream/src/lib.rs", ROOT_TEXT)], |laid| {
                assert!(laid.root.findings.is_empty(), "{:?}", core::str::from_utf8(&laid.root.messages));
                let (_, member) = laid.members.iter().find(|(name, _)| *name == Name::manifest(b"upstream/Cargo.toml")).expect("upstream member");
                got = Some((member.findings.iter().map(|finding| finding.0).collect::<std::vec::Vec<u16>>(), member.out));
            });
            got.expect("laid")
        };
        let (vendored_rules, vendored_out) = under("std-vendored-upstream = [\"upstream\"]\n");
        let (allowed_rules, allowed_out) = under("std-allow-rust = [\"upstream\"]\n");
        let (bare_rules, _) = under("");
        assert!(vendored_rules.is_empty(), "a vendored upstream member is met: {vendored_rules:?}");
        assert!(allowed_rules.is_empty(), "an allowed member is met: {allowed_rules:?}");
        assert_ne!(vendored_out, allowed_out, "the two lists are two gate bytes in the units output (rule 21)");
        assert_eq!(bare_rules, [STD_NOT_BSTD], "control: named in neither list, a std-naming root is refused");
    }

    /// A core-only root: `#![no_std]` and the deny that makes the lint's `std`/`alloc` counter
    /// an error in the root (a module file is under its own top: [`root_marks_gate`]'s doc).
    const BELOW: &str = "#![no_std]\n#![deny(blaze::std_use)]\n\n#[cfg(test)]\nextern crate std;\n\npub fn f() {}\n";

    /// A `std = "bstd"` workspace whose bstd (the member `blaze-std`, itself on `std-allow-rust`)
    /// depends on `mid` (an optional dependency, root [`BELOW`]), `mid` on `leaf`, and nothing on
    /// `far`; `leaf` and `far` are Rust-edition libraries whose root is `root`, and `far` has a
    /// `src/main.rs` beside it when `far_bin`. Each of `leaf` and `far`: its findings' rules, its
    /// units output, and whether its root was a read of the layout (a row).
    fn below_bstd_laid(root: &str, far_bin: bool) -> [(std::vec::Vec<u16>, ContentId, bool); 2] {
        let bstd = package("blaze-std", "\n[dependencies]\nmid = { path = \"../mid\", optional = true }\n");
        let mid = package("mid", "\n[dependencies]\nleaf = { path = \"../leaf\" }\n");
        let (leaf, far) = (package("leaf", ""), package("far", ""));
        let bin = [("far/src/main.rs", "fn main() {}\n")];
        let files = [
            ("Cargo.toml", "[workspace]\nmembers = [\"bstd\", \"mid\", \"leaf\", \"far\"]\n\n[workspace.metadata.blaze]\nstd = \"bstd\"\nstd-allow-rust = [\"blaze-std\"]\n"),
            ("bstd/Cargo.toml", bstd.as_str()),
            ("bstd/src/lib.rs", ""),
            ("mid/Cargo.toml", mid.as_str()),
            ("mid/src/lib.rs", BELOW),
            ("leaf/Cargo.toml", leaf.as_str()),
            ("leaf/src/lib.rs", root),
            ("far/Cargo.toml", far.as_str()),
            ("far/src/lib.rs", root),
        ];
        let io = Io::simulated(SimWorld::new(1, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
        let frame = cx.frame();
        let dir = io.need_fs().expect("files").open_dir(&cx, &Path::new("data").expect("a path")).expect("open");
        for &(path, text) in files.iter().chain(bin.iter().take(usize::from(far_bin))) {
            dir.publish(&cx, &Path::new(path).expect("a path"), Content::bytes(text.as_bytes()), Durable::No).expect("write");
        }
        let erased = blaze_own::Erased::new(frame);
        let mut rows = Rows::new_in(frame);
        let laid = lay(&cx, &dir, &FromMeta { swept_at_ns: 0 }, &mut rows, blaze_toolchain::ToolchainId([0; 32]), blaze_own::testing::heap(), frame, erased.handle()).expect("laid");
        assert!(laid.root.findings.is_empty(), "{:?}", core::str::from_utf8(&laid.root.messages));
        for name in ["bstd/Cargo.toml", "mid/Cargo.toml"] {
            let (_, member) = laid.members.iter().find(|(at, _)| *at == Name::manifest(name.as_bytes())).expect("a member");
            assert!(member.findings.is_empty(), "{name}: {:?}", core::str::from_utf8(&member.messages));
        }
        let read = |path: &str| rows.rows.iter().any(|leaf| leaf.kind == sweep::LeafKind::Manifest && rows.path(leaf) == path);
        let of = |name: &str, lib: &str| {
            let (_, member) = laid.members.iter().find(|(at, _)| *at == Name::manifest(name.as_bytes())).expect("a member");
            (member.findings.iter().map(|finding| finding.0).collect::<std::vec::Vec<u16>>(), member.out, read(lib))
        };
        [of("leaf/Cargo.toml", "leaf/src/lib.rs"), of("far/Cargo.toml", "far/src/lib.rs")]
    }

    /// ORACLE: `leaf`, `#![no_std]` and denying `blaze::std_use`, reached from bstd through an
    /// optional dependency and a member between, meets `std = "bstd"` with no `std-allow-rust`
    /// row (below bstd), and so does `far`, the same root outside bstd's closure (core-only, the
    /// met kind apart: its units output differs from `leaf`'s by the gate byte alone); each root
    /// is a read of the layout (rule 21). CONTROLS, each refused with `std-not-bstd`, and the
    /// line whose removal makes it pass:
    /// (a) the root without `#![no_std]`: `marks.no_std &&` in [`root_marks_gate`];
    /// (b) a root that names `alloc` or `std` with no deny: `&& marks.denies(..Ambient)` in
    ///     [`root_marks_gate`];
    /// (c) `far` with a `src/main.rs` beside its library: `member.bins.is_empty()` in
    ///     [`std_look`] (a binary of a Rust edition has Rust's `std`); its root is not read;
    /// (d) a root with both marks and a shipped hatch, `#[cfg(feature = "std")]` over
    ///     `#[allow(blaze::std_use)]` (blaze-data's and blaze-own's bridge): `&&
    ///     !shipped_std_use_allow(root)` in [`root_marks_gate`].
    #[test]
    fn std_bstd_accepts_a_core_only_library_by_its_root_marks_and_refuses_the_controls() {
        let [(leaf, met_out, leaf_read), (far, far_out, far_read)] = below_bstd_laid(BELOW, false);
        assert_eq!(leaf, std::vec::Vec::<u16>::new(), "a no_std, core-only crate below bstd meets the rule");
        assert!(leaf_read, "the below-bstd root is a row of the layout, so its edit moves the units' source");
        assert_eq!(far, std::vec::Vec::<u16>::new(), "a core-only library above bstd meets the rule by its root marks");
        assert!(far_read, "a core-only root outside bstd's closure is a row of the layout too");
        assert_ne!(met_out, far_out, "below bstd and core-only are two gate bytes (rule 21)");

        let [(leaf, not_met_out, _), (far, _, _)] = below_bstd_laid("#![deny(blaze::std_use)]\n\npub fn f() {}\n", false);
        assert_eq!(leaf, [STD_NOT_BSTD], "(a) a root that is not #![no_std]");
        assert_eq!(far, [STD_NOT_BSTD], "(a) a root that is not #![no_std], above bstd");
        assert_ne!(met_out, not_met_out, "the gate is in the member's units output (rule 21)");

        let [(leaf, _, _), (far, _, _)] = below_bstd_laid("#![no_std]\n\nextern crate alloc;\n\npub use alloc::vec::Vec;\n", false);
        assert_eq!(leaf, [STD_NOT_BSTD], "(b) a root that may name alloc, with no deny of blaze::std_use");
        assert_eq!(far, [STD_NOT_BSTD], "(b) the same above bstd");
        let [(leaf, _, _), (far, _, _)] = below_bstd_laid("#![no_std]\n\npub fn f() -> std::vec::Vec<u8> { todo!() }\n", false);
        assert_eq!(leaf, [STD_NOT_BSTD], "(b) a root that names std, with no deny of blaze::std_use");
        assert_eq!(far, [STD_NOT_BSTD], "(b) the same above bstd");

        let [(leaf, _, _), (far, _, far_read)] = below_bstd_laid(BELOW, true);
        assert_eq!(leaf, std::vec::Vec::<u16>::new(), "(c) the library without a binary still meets the rule");
        assert_eq!(far, [STD_NOT_BSTD], "(c) a crate with a binary on a Rust edition is not met by its library's marks");
        assert!(!far_read, "(c) a crate with a binary is decided from its manifest; its root is not read");

        const BRIDGED: &str = "#![no_std]\n#![deny(blaze::std_use)]\n\n#[cfg(feature = \"std\")]\n#[allow(blaze::std_use, reason = \"the std feature's bridge\")]\nextern crate std;\n";
        let [(leaf, _, _), (far, _, _)] = below_bstd_laid(BRIDGED, false);
        assert_eq!(leaf, [STD_NOT_BSTD], "(d) a shipped std bridge under a named allow, below bstd");
        assert_eq!(far, [STD_NOT_BSTD], "(d) the same above bstd");
    }

    /// The gate's reader alone: `#![forbid(blaze::std_use)]` is a deny too; a deny of another
    /// lint, or `#![cfg_attr(not(test), no_std)]` (not `#![no_std]` by the marks, kept refused),
    /// is not; the met kind is `below`'s; a `blaze::std_use` hatch is refused unless an attribute
    /// stacked above it on the same item is `cfg(test)`. bstd itself is never `below` (it is not
    /// below itself), so its root, with the marks, would meet the gate as core-only.
    #[test]
    fn root_marks_gate_reads_no_std_the_std_use_deny_and_shipped_hatches() {
        assert_eq!(root_marks_gate(BELOW, true), StdGate::Met(StdMet::BelowBstd));
        assert_eq!(root_marks_gate(BELOW, false), StdGate::Met(StdMet::CoreOnly));
        assert_eq!(root_marks_gate("#![no_std]\n#![forbid(blaze::std_use)]\n", true), StdGate::Met(StdMet::BelowBstd));
        assert_eq!(root_marks_gate("#![no_std]\n#![deny(blaze::process_static)]\n", false), StdGate::NotMet);
        assert_eq!(root_marks_gate("#![cfg_attr(not(test), no_std)]\n#![deny(blaze::std_use)]\n", false), StdGate::NotMet);
        let test_only = "#![no_std]\n#![deny(blaze::std_use)]\n\n#[cfg(test)]\n#[allow(blaze::std_use, reason = \"the tests' models\")]\nextern crate std;\n";
        assert_eq!(root_marks_gate(test_only, false), StdGate::Met(StdMet::CoreOnly), "a test-only hatch is the test side");
        let not_test = "#![no_std]\n#![deny(blaze::std_use)]\n\n#[cfg(all(not(test), feature = \"std\"))]\n#[allow(blaze::std_use, reason = \"the bridge\")]\nextern crate std;\n";
        assert_eq!(root_marks_gate(not_test, false), StdGate::NotMet, "`all(not(test), ..)` is shipped");
        let apart = "#![no_std]\n#![deny(blaze::std_use)]\n\n#[cfg(test)]\nmod tests;\n\n#[allow(blaze::std_use, reason = \"the bridge\")]\nextern crate std;\n";
        assert_eq!(root_marks_gate(apart, false), StdGate::NotMet, "a `cfg(test)` on another item does not reach the hatch");

        // `root_marks_gate_id` is invariant to ordinary body edits while flipping on gate changes (Rule 21).
        let body_v1 = "#![no_std]\n#![deny(blaze::std_use)]\npub fn f() -> u32 { 1 }\n";
        let body_v2 = "#![no_std]\n#![deny(blaze::std_use)]\npub fn f() -> u32 { 2 + 2 }\n";
        let no_nostd = "#![deny(blaze::std_use)]\npub fn f() -> u32 { 1 }\n";
        assert_eq!(root_marks_gate_id(body_v1.as_bytes()), root_marks_gate_id(body_v2.as_bytes()));
        assert_ne!(root_marks_gate_id(body_v1.as_bytes()), root_marks_gate_id(no_nostd.as_bytes()));
        assert_ne!(root_marks_gate_id(body_v1.as_bytes()), root_marks_gate_id(&[0xff, 0xfe]));
        assert_ne!(root_marks_gate_id(no_nostd.as_bytes()), root_marks_gate_id(&[0xff, 0xfe]));
    }

    #[test]
    fn std_policy_malformed_values_emit_unread_on_root_manifest() {
        const APP: &str = "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"blaze-2026.11\"\n";
        let cases = [
            (
                "[workspace]\nmembers = [\"app\"]\n\n[workspace.metadata.blaze]\nstd = \"foo\"\n",
                "\"foo\"",
                "[workspace.metadata.blaze] std",
            ),
            (
                "[workspace]\nmembers = [\"app\"]\n\n[workspace.metadata.blaze]\nstd = 42\n",
                "42",
                "[workspace.metadata.blaze] std",
            ),
            (
                "[workspace]\nmembers = [\"app\"]\n\n[workspace.metadata.blaze]\nstd = \"bstd\"\nstd-allow-rust = 123\n",
                "123",
                "[workspace.metadata.blaze] std-allow-rust",
            ),
            (
                "[workspace]\nmembers = [\"app\"]\n\n[workspace.metadata.blaze]\nstd = \"bstd\"\nstd-allow-rust = [\"ok\", 99]\n",
                "99",
                "[workspace.metadata.blaze] std-allow-rust",
            ),
            (
                "[workspace]\nmembers = [\"app\"]\n\n[workspace.metadata.blaze]\nstd = \"bstd\"\nstd-vendored-upstream = \"rustc_abi\"\n",
                "\"rustc_abi\"",
                "[workspace.metadata.blaze] std-vendored-upstream",
            ),
            (
                "[workspace]\nmembers = [\"app\"]\n\n[workspace.metadata.blaze]\nstd = \"bstd\"\nstd-vendored-upstream = [7]\n",
                "7",
                "[workspace.metadata.blaze] std-vendored-upstream",
            ),
            (
                "[workspace]\nmembers = [\"app\"]\n\n[workspace.metadata.blaze]\nwarnings-as-errors = \"yes\"\n",
                "\"yes\"",
                "[workspace.metadata.blaze] warnings-as-errors",
            ),
            (
                "[workspace]\nmembers = [\"app\"]\n\n[workspace.metadata.blaze]\nwarnings-as-errors = 1\n",
                "1",
                "[workspace.metadata.blaze] warnings-as-errors",
            ),
        ];

        for (root_toml, expected_slice, expected_key) in cases {
            laid_of(&[("Cargo.toml", root_toml), ("app/Cargo.toml", APP), ("app/src/lib.rs", "")], |laid| {
                let [(rule, start, end, at, to)] = laid.root.findings.as_slice() else {
                    panic!("expected one UNREAD finding for `{root_toml}`, got {:?}", laid.root.findings);
                };
                let start = usize::try_from(*start).expect("start fits usize");
                let end = usize::try_from(*end).expect("end fits usize");
                let words = core::str::from_utf8(&laid.root.messages[*at..*to]).expect("UTF-8 message");
                assert_eq!(*rule, UNREAD);
                assert_eq!(&root_toml[start..end], expected_slice);
                assert!(words.contains(expected_key), "finding message should name key `{expected_key}`: {words}");
            });
        }
    }

    #[test]
    fn std_not_bstd_wording_exists_and_renders_cleanly() {
        use blaze_report::frame::words::{Area, Kind, say, wording};

        let row = wording(Area::Cli, STD_NOT_BSTD).expect("STD_NOT_BSTD wording registered in WORDINGS");
        assert_eq!(row.name, "std-not-bstd");
        assert_eq!(row.kind, Kind::Error);
        assert_eq!(row.args, 2);

        let alloc = blaze_own::testing::heap().alloc();
        let mut headline = crate::guarded::guard(blaze_own::cap::String::new(), alloc);
        let mut label = crate::guarded::guard(blaze_own::cap::String::new(), alloc);
        let name = with alloc = alloc { say(Area::Cli, STD_NOT_BSTD, &["legacy", "2024"], &mut headline.0, &mut label.0) }.expect("wording renders with 2 args");
        assert_eq!(name, "std-not-bstd");
        assert!(headline.as_str().contains("`legacy`"), "headline: {}", headline.as_str());
        assert!(headline.as_str().contains("`2024`"), "headline: {}", headline.as_str());
        assert!(headline.as_str().contains("bstd"), "headline: {}", headline.as_str());
        assert!(label.as_str().contains("blaze-2026.11"), "label: {}", label.as_str());
        assert!(label.as_str().contains("[workspace.package]"), "label: {}", label.as_str());
    }

    #[test]
    fn blaze_edition_external_dep_warns_by_default_and_escalates_with_warnings_as_errors() {
        use blaze_report::Severity;
        use blaze_report::frame::words::{Area, Kind, Policy, wording};

        const ROOT_DEFAULT: &str = "[workspace]\nmembers = [\"app\", \"sibling\"]\n\n[workspace.dependencies]\ntokio = \"1\"\n";
        const ROOT_WARN_FALSE: &str = "[workspace]\nmembers = [\"app\", \"sibling\"]\n\n[workspace.dependencies]\ntokio = \"1\"\n\n[workspace.metadata.blaze]\nwarnings-as-errors = false\n";
        const ROOT_WARN_TRUE: &str = "[workspace]\nmembers = [\"app\", \"sibling\"]\n\n[workspace.dependencies]\ntokio = \"1\"\n\n[workspace.metadata.blaze]\nwarnings-as-errors = true\n";
        const SIBLING: &str = "[package]\nname = \"sibling\"\nversion = \"0.1.0\"\nedition = \"blaze-2026.11\"\n";

        let app_for = |edition: &str| {
            format!(
                "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"{edition}\"\n\n\
                 [dependencies]\nsibling = {{ path = \"../sibling\" }}\n\
                 my_serde = {{ package = \"serde\", version = \"1\" }}\n\
                 tokio.workspace = true\n\
                 ext_git = {{ git = \"https://example.com/ext_git.git\" }}\n\n\
                 [target.'cfg(unix)'.dependencies]\nlibc = \"0.2\"\n\n\
                 [dev-dependencies]\nrand = \"0.8\"\n"
            )
        };

        let policy = Policy { borrows_are_errors: true };
        let app_blaze = app_for("blaze-2026.11");
        let expected_lines = [
            ("my_serde = { package = \"serde\", version = \"1\" }", "app\x1fserde"),
            ("tokio.workspace = true", "app\x1ftokio"),
            ("ext_git = { git = \"https://example.com/ext_git.git\" }", "app\x1fext_git"),
            ("libc = \"0.2\"", "app\x1flibc"),
        ];

        // 1. Default and explicit `warnings-as-errors = false`: Blaze-edition external normal deps
        //    emit `BLAZE_EDITION_EXTERNAL_DEP_WARN` (`Kind::Warning` -> `Severity::Warning`), NOT error.
        let mut warn_out = ContentId([0; 32]);
        let mut sibling_warn_out = ContentId([0; 32]);
        for (idx, root_toml) in [ROOT_DEFAULT, ROOT_WARN_FALSE].into_iter().enumerate() {
            laid_of(
                &[
                    ("Cargo.toml", root_toml),
                    ("app/Cargo.toml", app_blaze.as_str()),
                    ("app/src/lib.rs", ""),
                    ("sibling/Cargo.toml", SIBLING),
                    ("sibling/src/lib.rs", ""),
                ],
                |laid| {
                    assert!(laid.root.findings.is_empty(), "{:?}", core::str::from_utf8(&laid.root.messages));
                    let (_, app) = laid.members.iter().find(|(n, _)| *n == Name::manifest(b"app/Cargo.toml")).expect("app member");
                    let (_, sibling) = laid.members.iter().find(|(n, _)| *n == Name::manifest(b"sibling/Cargo.toml")).expect("sibling member");
                    assert!(sibling.findings.is_empty(), "workspace-only sibling must have 0 findings");
                    assert_eq!(app.findings.len(), expected_lines.len(), "expected only external normal deps: {:?}", app.findings);
                    for ((rule, start, end, at, to), (line, msg)) in app.findings.iter().zip(expected_lines.iter()) {
                        assert_eq!(*rule, BLAZE_EDITION_EXTERNAL_DEP_WARN);
                        let row = wording(Area::Cli, *rule).expect("warn wording");
                        assert_eq!(row.kind, Kind::Warning);
                        assert_eq!(row.kind.severity(policy), Severity::Warning);
                        assert_eq!(&app_blaze[bstd::int::idx(*start)..bstd::int::idx(*end)], *line);
                        assert_eq!(&app.messages[*at..*to], msg.as_bytes());
                    }
                    if idx == 0 {
                        warn_out = app.out;
                        sibling_warn_out = sibling.out;
                    }
                },
            );
        }

        // 2. With `[workspace.metadata.blaze] warnings-as-errors = true`, the exact same warnings
        //    escalate cleanly to `BLAZE_EDITION_EXTERNAL_DEP_ERROR` (`Kind::Error` -> `Severity::Error`)
        //    and move `app.out` without invalidating clean `sibling.out` (rule 21).
        laid_of(
            &[
                ("Cargo.toml", ROOT_WARN_TRUE),
                ("app/Cargo.toml", app_blaze.as_str()),
                ("app/src/lib.rs", ""),
                ("sibling/Cargo.toml", SIBLING),
                ("sibling/src/lib.rs", ""),
            ],
            |laid| {
                assert!(laid.root.findings.is_empty(), "{:?}", core::str::from_utf8(&laid.root.messages));
                let (_, app) = laid.members.iter().find(|(n, _)| *n == Name::manifest(b"app/Cargo.toml")).expect("app member");
                let (_, sibling) = laid.members.iter().find(|(n, _)| *n == Name::manifest(b"sibling/Cargo.toml")).expect("sibling member");
                assert_ne!(app.out, warn_out, "toggling warnings-as-errors must move affected member units out (rule 21)");
                assert_eq!(sibling.out, sibling_warn_out, "toggling warnings-as-errors must not invalidate clean members");
                assert_eq!(app.findings.len(), expected_lines.len(), "expected escalated external dep errors: {:?}", app.findings);
                for ((rule, start, end, at, to), (line, msg)) in app.findings.iter().zip(expected_lines.iter()) {
                    assert_eq!(*rule, BLAZE_EDITION_EXTERNAL_DEP_ERROR);
                    let row = wording(Area::Cli, *rule).expect("error wording");
                    assert_eq!(row.kind, Kind::Error);
                    assert_eq!(row.kind.severity(policy), Severity::Error);
                    assert_eq!(&app_blaze[bstd::int::idx(*start)..bstd::int::idx(*end)], *line);
                    assert_eq!(&app.messages[*at..*to], msg.as_bytes());
                }
            },
        );

        // 3. Zero impact on standard Rust editions (`2015`..=`2024`), even when `warnings-as-errors = true`
        //    (neither findings nor `member.out` change).
        for rust_edition in ["2015", "2018", "2021", "2024"] {
            let app_rust = app_for(rust_edition);
            let mut rust_default_out = ContentId([0; 32]);
            for (idx, root_toml) in [ROOT_DEFAULT, ROOT_WARN_TRUE].into_iter().enumerate() {
                laid_of(
                    &[
                        ("Cargo.toml", root_toml),
                        ("app/Cargo.toml", app_rust.as_str()),
                        ("app/src/lib.rs", ""),
                        ("sibling/Cargo.toml", SIBLING),
                        ("sibling/src/lib.rs", ""),
                    ],
                    |laid| {
                        assert!(laid.root.findings.is_empty(), "{:?}", core::str::from_utf8(&laid.root.messages));
                        let (_, app) = laid.members.iter().find(|(n, _)| *n == Name::manifest(b"app/Cargo.toml")).expect("app member");
                        assert!(app.findings.is_empty(), "Rust edition {rust_edition} must emit 0 external-dep findings: {:?}", app.findings);
                        if idx == 0 {
                            rust_default_out = app.out;
                        } else {
                            assert_eq!(app.out, rust_default_out, "Rust edition {rust_edition} units out must stay unchanged");
                        }
                    },
                );
            }
        }
    }

    #[test]
    fn blaze_edition_external_dep_wording_exists_and_renders_cleanly() {
        use blaze_report::Severity;
        use blaze_report::frame::words::{Area, Kind, Policy, say, wording};

        let policy = Policy { borrows_are_errors: true };
        for (rule, expected_kind, expected_sev) in [
            (BLAZE_EDITION_EXTERNAL_DEP_WARN, Kind::Warning, Severity::Warning),
            (BLAZE_EDITION_EXTERNAL_DEP_ERROR, Kind::Error, Severity::Error),
        ] {
            let row = wording(Area::Cli, rule).expect("external-crate-dep wording registered in WORDINGS");
            assert_eq!(row.name, "external-crate-dep");
            assert_eq!(row.kind, expected_kind);
            assert_eq!(row.kind.severity(policy), expected_sev);
            assert_eq!(row.args, 2);

            let alloc = blaze_own::testing::heap().alloc();
            let mut headline = crate::guarded::guard(blaze_own::cap::String::new(), alloc);
            let mut label = crate::guarded::guard(blaze_own::cap::String::new(), alloc);
            let name = with alloc = alloc { say(Area::Cli, rule, &["app", "serde"], &mut headline.0, &mut label.0) }.expect("wording renders with 2 args");
            assert_eq!(name, "external-crate-dep");
            assert!(headline.as_str().contains("`app`"), "headline: {}", headline.as_str());
            assert!(headline.as_str().contains("`serde`"), "headline: {}", headline.as_str());
            assert!(label.as_str().contains("bstd"), "label: {}", label.as_str());
            assert!(label.as_str().contains("blaze-sys"), "label: {}", label.as_str());
            assert!(label.as_str().contains("workspace crate"), "label: {}", label.as_str());
        }

        let fix = blaze_report::frame::lint_fix_box("external-crate-dep").expect("external-crate-dep FixBox");
        assert!(!fix.options.is_empty());
    }

    /// Registry proc-macro crates (`sqlx-macros`, `rasn-derive`) reaching disjoint
    /// `[patch.crates-io]` vendored `PathKind::External` packages (and their transitive path
    /// dependencies) or patched workspace members in `Cargo.lock` get `LeafKind::MacroFiles`
    /// sweep rows via [`emit_proc_macro_lock_files`] so `blaze_world::procs::identify` succeeds
    /// cleanly instead of failing with `ClosureError::Unpinned`.
    ///
    /// Proves all four incremental invariants (rules 21, 26, 60):
    /// 1. A **used runtime `[patch.crates-io]` dependency** reached only by a non-proc-macro
    ///    registry crate (`tokio-rt -> vendor/patched-runtime`) gets NO `MacroFiles` row and
    ///    editing it moves neither `units_source` nor any `MacroModule` task source.
    /// 2. **Per-closure scoping**: editing `vendor/aws-lc-sys` (used only by `sqlx-macros`)
    ///    changes `sqlx-macros`'s closure digest, `MacroModule` task source, and module key
    ///    while leaving unrelated `rasn-derive`'s closure digest, `MacroModule` task source,
    ///    and module key 100% unchanged.
    /// 3. **Layout proof preservation**: post-graph `POST_GRAPH_MACRO` rows stay out of
    ///    `units_source` and `layout_moved`, so editing `vendor/aws-lc-sys` keeps
    ///    `!followed.layout_moved` and `Stood::of(&followed).is_some()` (graph read-back
    ///    stands!), while still appearing in `changed_leaves` so the phase path updates the
    ///    affected `MacroModule` task.
    /// 4. **Zero-I/O standing reuse**: under `Stood`, `emit_proc_macro_lock_files` copies
    ///    unchanged post-graph closures (`vendor/sqlx-postgres`, `vendor/rasn-derive-impl`) with
    ///    zero disk reads while re-reading only the edited directory (`vendor/aws-lc-sys`).
    #[test]
    fn registry_proc_macro_patched_lock_deps_get_macro_files_and_identify_succeeds() {
        const ROOT_TOML: &str = "\
[workspace]
members = [\"crates/app\", \"crates/unrelated\", \"crates/patched-member\"]
exclude = [\"vendor/sqlx-postgres\", \"vendor/aws-lc-sys\", \"vendor/rasn-derive-impl\", \"vendor/patched-runtime\", \"vendor/unused\"]

[patch.crates-io]
sqlx-postgres = { path = \"vendor/sqlx-postgres\" }
rasn-derive-impl = { path = \"vendor/rasn-derive-impl\" }
patched-member = { path = \"crates/patched-member\" }
patched-runtime = { path = \"vendor/patched-runtime\" }
unused = { path = \"vendor/unused\" }
";
        const APP_TOML: &str = "\
[package]
name = \"app\"
version = \"0.1.0\"
edition = \"2024\"

[dependencies]
sqlx-macros = \"0.9.0\"
rasn-derive = \"0.29.0\"
tokio-rt = \"1.0.0\"
unrelated = { path = \"../unrelated\" }
";
        const UNRELATED_TOML: &str = "[package]\nname = \"unrelated\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";
        const PATCHED_MEMBER_TOML: &str = "[package]\nname = \"patched-member\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";
        const SQLX_PG_TOML: &str = "\
[package]
name = \"sqlx-postgres\"
version = \"0.9.0\"
edition = \"2021\"

[dependencies]
aws-lc-sys = { path = \"../aws-lc-sys\" }
";
        const AWS_LC_TOML: &str = "[package]\nname = \"aws-lc-sys\"\nversion = \"0.30.0\"\nedition = \"2021\"\n";
        const RASN_IMPL_TOML: &str = "[package]\nname = \"rasn-derive-impl\"\nversion = \"0.29.0\"\nedition = \"2021\"\n";
        const PATCHED_RT_TOML: &str = "[package]\nname = \"patched-runtime\"\nversion = \"1.0.0\"\nedition = \"2021\"\n";
        const UNUSED_TOML: &str = "[package]\nname = \"unused\"\nversion = \"0.1.0\"\nedition = \"2021\"\n";
        const LOCK_TOML: &str = "\
version = 4

[[package]]
name = \"app\"
version = \"0.1.0\"
dependencies = [\"rasn-derive\", \"sqlx-macros\", \"tokio-rt\", \"unrelated\"]

[[package]]
name = \"unrelated\"
version = \"0.1.0\"

[[package]]
name = \"tokio-rt\"
version = \"1.0.0\"
source = \"registry+https://github.com/rust-lang/crates.io-index\"
checksum = \"3333333333333333333333333333333333333333333333333333333333333333\"
dependencies = [\"patched-runtime\"]

[[package]]
name = \"patched-runtime\"
version = \"1.0.0\"

[[package]]
name = \"sqlx-macros\"
version = \"0.9.0\"
source = \"registry+https://github.com/rust-lang/crates.io-index\"
checksum = \"1111111111111111111111111111111111111111111111111111111111111111\"
dependencies = [\"sqlx-core\"]

[[package]]
name = \"sqlx-core\"
version = \"0.9.0\"
source = \"registry+https://github.com/rust-lang/crates.io-index\"
checksum = \"2222222222222222222222222222222222222222222222222222222222222222\"
dependencies = [\"sqlx-postgres\", \"patched-member\"]

[[package]]
name = \"sqlx-postgres\"
version = \"0.9.0\"
dependencies = [\"aws-lc-sys\"]

[[package]]
name = \"aws-lc-sys\"
version = \"0.30.0\"

[[package]]
name = \"patched-member\"
version = \"0.1.0\"

[[package]]
name = \"rasn-derive\"
version = \"0.29.0\"
source = \"registry+https://github.com/rust-lang/crates.io-index\"
checksum = \"4444444444444444444444444444444444444444444444444444444444444444\"
dependencies = [\"rasn-derive-impl\"]

[[package]]
name = \"rasn-derive-impl\"
version = \"0.29.0\"
";
        let make_unit = |lock: &blaze_manifest::lock::Lock<'_>, name: &str, version: &str, crate_name: &str, heap: &'static blaze_own::Heap| {
            let pkg_id = lock.named(name).next().expect("proc-macro in lock");
            blaze_unit_graph::Unit {
                package: pkg_id,
                name: blaze_unit_graph::Text::from_str_in(name, heap.alloc()),
                version: blaze_unit_graph::Text::from_str_in(version, heap.alloc()),
                kind: UnitKind::ProcMacro,
                for_host: true,
                feature_side: blaze_unit_graph::HostFeatureSide::Host,
                edition: edition::PackageEdition::DEFAULT,
                crate_name: blaze_unit_graph::Text::from_str_in(crate_name, heap.alloc()),
                root: blaze_unit_graph::Text::from_str_in("src/lib.rs", heap.alloc()),
                features: blaze_unit_graph::scratch(heap.alloc()),
                cfg: blaze_unit_graph::scratch(heap.alloc()),
                deps: blaze_unit_graph::scratch(heap.alloc()),
                build_script: None,
                links: None,
            }
        };
        let digest_of = |digests: &[(ContentId, ContentId)], subject: ContentId| -> ContentId {
            digests
                .binary_search_by_key(&subject, |(s, _)| *s)
                .ok()
                .map(|at| digests[at].1)
                .expect("closure digest for proc-macro subject")
        };
        let run_once = |aws_lc_src: &str, runtime_patch_src: &str| {
            let io = Io::simulated(SimWorld::new(1, Limits::USUAL));
            let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
            let frame = cx.frame();
            let root = io.need_fs().expect("files").open_dir(&cx, &Path::new("data").expect("a path")).expect("open");
            let put = |path: &str, text: &str| {
                root.publish(&cx, &Path::new(path).expect("a path"), Content::bytes(text.as_bytes()), Durable::No).expect("write");
            };
            put("Cargo.toml", ROOT_TOML);
            put("Cargo.lock", LOCK_TOML);
            put("crates/app/Cargo.toml", APP_TOML);
            put("crates/app/src/lib.rs", "pub fn app() {}");
            put("crates/unrelated/Cargo.toml", UNRELATED_TOML);
            put("crates/unrelated/src/lib.rs", "pub fn unrelated() {}");
            put("crates/patched-member/Cargo.toml", PATCHED_MEMBER_TOML);
            put("crates/patched-member/src/lib.rs", "pub fn pm() {}");
            put("vendor/sqlx-postgres/Cargo.toml", SQLX_PG_TOML);
            put("vendor/sqlx-postgres/src/lib.rs", "pub fn pg() {}");
            put("vendor/aws-lc-sys/Cargo.toml", AWS_LC_TOML);
            put("vendor/aws-lc-sys/src/lib.rs", aws_lc_src);
            put("vendor/rasn-derive-impl/Cargo.toml", RASN_IMPL_TOML);
            put("vendor/rasn-derive-impl/src/lib.rs", "pub fn rasn() {}");
            put("vendor/patched-runtime/Cargo.toml", PATCHED_RT_TOML);
            put("vendor/patched-runtime/src/lib.rs", runtime_patch_src);
            put("vendor/unused/Cargo.toml", UNUSED_TOML);
            put("vendor/unused/src/lib.rs", "");
            let erased = blaze_own::Erased::new(frame);
            let mut rows = Rows::new_in(frame);
            let heap = blaze_own::testing::heap();
            let laid = lay(&cx, &root, &FromMeta { swept_at_ns: 0 }, &mut rows, blaze_toolchain::ToolchainId([0; 32]), heap, frame, erased.handle()).expect("laid");
            assert!(laid.root.findings.is_empty(), "{:?}", core::str::from_utf8(&laid.root.messages));
            let units_source = sweep::units_source(rows.rows.iter().map(|leaf| (rows.path(leaf), leaf)), frame);
            assert!(
                rows.of(sweep::LeafKind::MacroFiles).next().is_none(),
                "lay() must not eagerly sweep non-member registry/runtime patches into units_source (rule 60)"
            );
            let lock = laid.lock.as_ref().expect("lock").lock;
            let parts = laid.parts.as_ref().expect("parts");
            let proc_macros = [("sqlx-macros", "0.9.0"), ("rasn-derive", "0.29.0")];
            let digests = emit_proc_macro_lock_files(
                &cx, &root, &FromMeta { swept_at_ns: 0 }, proc_macros.into_iter(), lock, parts.member_dirs(), None, &mut rows, frame,
            )
            .expect("emit proc-macro lock files");
            // Post-graph rows must NOT change `units_source` even if recomputed over `rows`.
            let units_source_after = sweep::units_source(rows.rows.iter().map(|leaf| (rows.path(leaf), leaf)), frame);
            assert_eq!(units_source, units_source_after, "POST_GRAPH_MACRO rows must stay excluded from units_source");
            let macro_dirs = macro_file_dirs(&rows, heap.alloc());
            let place = crate::macros::Place { home_root: None, checkout: "", members: Some(parts.member_dirs()), rows: &rows };
            let locked = blaze_proc_macro::module::LockedPackages::of(lock);
            let empty_git = Default::default();
            let sqlx_unit = make_unit(lock, "sqlx-macros", "0.9.0", "sqlx_macros", heap);
            let rasn_unit = make_unit(lock, "rasn-derive", "0.29.0", "rasn_derive", heap);
            let empty_graph = blaze_unit_graph::UnitGraph {
                units: blaze_unit_graph::scratch(heap.alloc()),
                resolver: blaze_unit_graph::Resolver::V2,
                meta: blaze_unit_graph::scratch(heap.alloc()),
                left_out: blaze_unit_graph::scratch(heap.alloc()),
            };
            let sqlx_key = blaze_world::procs::identify(lock, &locked, &empty_git, &empty_graph, &sqlx_unit, "test-compiler", |id| Ok(place.member_files(id)), heap.alloc())
                .expect("identify sqlx io")
                .expect("sqlx-macros must identify cleanly instead of ClosureError::Unpinned")
                .with_id(blaze_proc_macro::module::module_key);
            let rasn_key = blaze_world::procs::identify(lock, &locked, &empty_git, &empty_graph, &rasn_unit, "test-compiler", |id| Ok(place.member_files(id)), heap.alloc())
                .expect("identify rasn io")
                .expect("rasn-derive must identify cleanly instead of ClosureError::Unpinned")
                .with_id(blaze_proc_macro::module::module_key);
            let sqlx_sub = crate::macros::subject(&sqlx_unit);
            let rasn_sub = crate::macros::subject(&rasn_unit);
            let sqlx_digest = digest_of(&digests, sqlx_sub);
            let rasn_digest = digest_of(&digests, rasn_sub);
            let sqlx_part = crate::macros::part_source_with_files(units_source, sqlx_digest, sqlx_sub);
            let rasn_part = crate::macros::part_source_with_files(units_source, rasn_digest, rasn_sub);
            (units_source, (sqlx_digest, sqlx_part, sqlx_key), (rasn_digest, rasn_part, rasn_key), macro_dirs)
        };
        let (u_a, (sd_a, sp_a, sk_a), (rd_a, rp_a, rk_a), macro_dirs) = run_once("pub fn v1() {}", "pub fn rt_v1() {}");
        let macro_dirs = macro_dirs.as_slice();
        let mut unique = blaze_run::guarded::GuardedVec::new_in(blaze_own::testing::heap().alloc());
        for d in macro_dirs.iter() {
            unique.push(d.as_str());
        }
        unique.sort_unstable();
        unique.dedup();
        assert_eq!(unique.len(), macro_dirs.len(), "no duplicate MacroFiles rows: {macro_dirs:?}");
        assert!(unique.contains(&"vendor/sqlx-postgres"), "direct patched dep under sqlx-macros must have MacroFiles: {macro_dirs:?}");
        assert!(unique.contains(&"vendor/aws-lc-sys"), "transitive vendored path dep under sqlx-macros must have MacroFiles: {macro_dirs:?}");
        assert!(unique.contains(&"crates/patched-member"), "patched workspace member under sqlx-macros must have MacroFiles: {macro_dirs:?}");
        assert!(unique.contains(&"vendor/rasn-derive-impl"), "patched dep under rasn-derive must have MacroFiles: {macro_dirs:?}");
        assert!(!unique.contains(&"vendor/patched-runtime"), "used runtime [patch.crates-io] dep must NOT get MacroFiles (rule 60): {macro_dirs:?}");
        assert!(!unique.contains(&"crates/app"), "regular app member must not be eagerly swept (rule 60): {macro_dirs:?}");
        assert!(!unique.contains(&"crates/unrelated"), "unrelated workspace member must not be eagerly swept (rule 60): {macro_dirs:?}");
        assert!(!unique.contains(&"vendor/unused"), "unused patch must not be eagerly swept (rule 60): {macro_dirs:?}");
        // Editing the used runtime patch leaves units_source and BOTH proc-macros untouched (rule 60).
        let (u_rt, (sd_rt, sp_rt, sk_rt), (rd_rt, rp_rt, rk_rt), _) = run_once("pub fn v1() {}", "pub fn rt_v2_edited() {}");
        assert_eq!(u_a, u_rt, "editing used runtime patch must NOT invalidate units_source (rule 60)");
        assert_eq!((sd_a, sp_a, sk_a.as_str()), (sd_rt, sp_rt, sk_rt.as_str()), "editing used runtime patch must NOT move sqlx-macros");
        assert_eq!((rd_a, rp_a, rk_a.as_str()), (rd_rt, rp_rt, rk_rt.as_str()), "editing used runtime patch must NOT move rasn-derive");
        // Per-closure scoping: editing vendor/aws-lc-sys moves ONLY sqlx-macros, NOT rasn-derive!
        let (u_b, (sd_b, sp_b, sk_b), (rd_b, rp_b, rk_b), _) = run_once("pub fn v2() {}", "pub fn rt_v1() {}");
        assert_eq!(u_a, u_b, "registry proc-macro patch dep stays out of units_source");
        assert_ne!(sd_a, sd_b, "editing aws-lc-sys must move sqlx-macros closure digest (rule 21)");
        assert_ne!(sp_a, sp_b, "editing aws-lc-sys must invalidate sqlx-macros MacroModule task source (rule 21)");
        assert_ne!(sk_a, sk_b, "editing aws-lc-sys must move sqlx-macros module key (rule 21)");
        assert_eq!(rd_a, rd_b, "editing aws-lc-sys must NOT change unrelated rasn-derive closure digest (rule 60)");
        assert_eq!(rp_a, rp_b, "editing aws-lc-sys must NOT invalidate unrelated rasn-derive MacroModule task source (rule 60)");
        assert_eq!(rk_a, rk_b, "editing aws-lc-sys must NOT change unrelated rasn-derive module key");

        // Sweep & layout-proof test: editing vendor/aws-lc-sys preserves `Stood` graph read-back
        // (`!followed.layout_moved`) while still waking phases via `changed_leaves`, copying
        // unchanged `rasn-derive-impl` / `sqlx-postgres` with 0 extra disk reads and re-reading
        // only `vendor/aws-lc-sys`!
        let io = Io::simulated(SimWorld::new(2, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
        let frame = cx.frame();
        let root = io.need_fs().expect("files").open_dir(&cx, &Path::new("data").expect("a path")).expect("open");
        let put = |path: &str, text: &str| {
            root.publish(&cx, &Path::new(path).expect("a path"), Content::bytes(text.as_bytes()), Durable::No).expect("write");
        };
        put("Cargo.toml", ROOT_TOML);
        put("Cargo.lock", LOCK_TOML);
        put("crates/app/Cargo.toml", APP_TOML);
        put("crates/app/src/lib.rs", "pub fn app() {}");
        put("crates/unrelated/Cargo.toml", UNRELATED_TOML);
        put("crates/unrelated/src/lib.rs", "pub fn unrelated() {}");
        put("crates/patched-member/Cargo.toml", PATCHED_MEMBER_TOML);
        put("crates/patched-member/src/lib.rs", "pub fn pm() {}");
        put("vendor/sqlx-postgres/Cargo.toml", SQLX_PG_TOML);
        put("vendor/sqlx-postgres/src/lib.rs", "pub fn pg() {}");
        put("vendor/aws-lc-sys/Cargo.toml", AWS_LC_TOML);
        put("vendor/aws-lc-sys/src/lib.rs", "pub fn v1() {}");
        put("vendor/rasn-derive-impl/Cargo.toml", RASN_IMPL_TOML);
        put("vendor/rasn-derive-impl/src/lib.rs", "pub fn rasn() {}");
        put("vendor/patched-runtime/Cargo.toml", PATCHED_RT_TOML);
        put("vendor/patched-runtime/src/lib.rs", "pub fn rt_v1() {}");
        put("vendor/unused/Cargo.toml", UNUSED_TOML);
        put("vendor/unused/src/lib.rs", "");
        let erased = blaze_own::Erased::new(frame);
        let heap = blaze_own::testing::heap();
        let mut rows1 = Rows::new_in(frame);
        let laid1 = lay(&cx, &root, &FromMeta { swept_at_ns: 0 }, &mut rows1, blaze_toolchain::ToolchainId([0; 32]), heap, frame, erased.handle()).expect("laid1");
        let lock1 = laid1.lock.as_ref().expect("lock1").lock;
        let parts1 = laid1.parts.as_ref().expect("parts1");
        let proc_macros = [("sqlx-macros", "0.9.0"), ("rasn-derive", "0.29.0")];
        let digests1 = emit_proc_macro_lock_files(
            &cx, &root, &FromMeta { swept_at_ns: 0 }, proc_macros.into_iter(), lock1, parts1.member_dirs(), None, &mut rows1, frame,
        )
        .expect("emit1");
        let table = sweep::Leaves::bytes_in(&rows1, frame).expect("leaf table").to_vec();
        // Edit ONLY vendor/aws-lc-sys/src/lib.rs, then follow the saved leaf table.
        put("vendor/aws-lc-sys/src/lib.rs", "pub fn v2_edited_in_place() {}");
        let (last_leaves, older) = sweep::Leaves::of(&table).expect("parse leaves");
        assert!(older.is_none());
        let followed = sweep::Follow { stamps: FromMeta { swept_at_ns: 1_000_000_000 }, plant: sweep::Plant::None }
            .follow(&cx, &root, None, &last_leaves, frame)
            .expect("follow");
        assert!(
            !followed.layout_moved,
            "editing a post-graph registry proc-macro path dep must NOT set layout_moved (rule 60)"
        );
        assert!(
            crate::engine_units::Stood::of(&followed).is_some(),
            "editing a post-graph registry proc-macro path dep must preserve Stood graph read-back (rule 60)"
        );
        let changed = crate::engine_ready_edit::changed_leaves(&followed, heap.shared());
        assert!(
            changed.iter().any(|one| matches!(one.kind, sweep::LeafKind::MacroFiles | sweep::LeafKind::MacroFile)),
            "edited post-graph macro dep must still appear in changed_leaves to wake MacroModule: {changed:?}"
        );
        // Under Stood read-back, emit_proc_macro_lock_files reuses unchanged dirs from `followed`
        // and re-reads edited `vendor/aws-lc-sys`, updating ONLY `sqlx-macros`.
        let mut rows2 = Rows::new_in(frame);
        let digests2 = emit_proc_macro_lock_files(
            &cx, &root, &FromMeta { swept_at_ns: 1_000_000_000 }, proc_macros.into_iter(), lock1, parts1.member_dirs(), Some(&followed), &mut rows2, frame,
        )
        .expect("emit2 under Stood");
        let sqlx_sub = crate::macros::subject_of("sqlx-macros", "0.9.0");
        let rasn_sub = crate::macros::subject_of("rasn-derive", "0.29.0");
        assert_ne!(digest_of(&digests1, sqlx_sub), digest_of(&digests2, sqlx_sub), "edited aws-lc-sys must refresh sqlx-macros under Stood");
        assert_eq!(digest_of(&digests1, rasn_sub), digest_of(&digests2, rasn_sub), "unchanged rasn-derive must stand under Stood");
        assert!(
            rows2.of(sweep::LeafKind::MacroFiles).all(|leaf| leaf.post_graph_macro()),
            "copied and re-read post-graph rows must retain POST_GRAPH_MACRO flag"
        );
    }

    /// A workspace member proc-macro crate (`unibind`) reaching another workspace member through
    /// a `[dev-dependencies]` edge in `Cargo.lock` (`unibind` -> `unibind-backend` ->
    /// `unibind-test-support`) emits `LeafKind::MacroFiles` rows for its full lock closure so
    /// `blaze_world::procs::identify` succeeds cleanly instead of failing with
    /// `ClosureError::Unpinned`, while an unrelated non-proc-macro workspace member stays unswept
    /// (rule 60).
    #[test]
    fn member_proc_macro_lock_dev_dep_closure_gets_macro_files_and_identify_succeeds() {
        const ROOT_TOML: &str = "\
[workspace]
members = [\"crates/unibind\", \"crates/unibind-backend\", \"crates/unibind-test-support\", \"crates/unrelated\"]
";
        const UNIBIND_TOML: &str = "\
[package]
name = \"unibind\"
version = \"0.1.0\"
edition = \"2024\"

[lib]
proc-macro = true

[dev-dependencies]
unibind-backend = { path = \"../unibind-backend\" }
";
        const BACKEND_TOML: &str = "\
[package]
name = \"unibind-backend\"
version = \"0.1.0\"
edition = \"2024\"

[dependencies]
unibind-test-support = { path = \"../unibind-test-support\" }
";
        const SUPPORT_TOML: &str = "[package]\nname = \"unibind-test-support\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";
        const UNRELATED_TOML: &str = "[package]\nname = \"unrelated\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";
        let run_once = |support_src: &str| {
            let io = Io::simulated(SimWorld::new(1, Limits::USUAL));
            let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
            let frame = cx.frame();
            let root = io.need_fs().expect("files").open_dir(&cx, &Path::new("data").expect("a path")).expect("open");
            let put = |path: &str, text: &str| {
                root.publish(&cx, &Path::new(path).expect("a path"), Content::bytes(text.as_bytes()), Durable::No).expect("write");
            };
            put("Cargo.toml", ROOT_TOML);
            put("crates/unibind/Cargo.toml", UNIBIND_TOML);
            put("crates/unibind/src/lib.rs", "");
            put("crates/unibind-backend/Cargo.toml", BACKEND_TOML);
            put("crates/unibind-backend/src/lib.rs", "");
            put("crates/unibind-test-support/Cargo.toml", SUPPORT_TOML);
            put("crates/unibind-test-support/src/lib.rs", support_src);
            put("crates/unrelated/Cargo.toml", UNRELATED_TOML);
            put("crates/unrelated/src/lib.rs", "");
            let erased = blaze_own::Erased::new(frame);
            let mut rows = Rows::new_in(frame);
            let heap = blaze_own::testing::heap();
            let laid = lay(&cx, &root, &FromMeta { swept_at_ns: 0 }, &mut rows, blaze_toolchain::ToolchainId([0; 32]), heap, frame, erased.handle()).expect("laid");
            assert!(laid.root.findings.is_empty(), "{:?}", core::str::from_utf8(&laid.root.messages));
            let source = sweep::units_source(rows.rows.iter().map(|leaf| (rows.path(leaf), leaf)), frame);
            let macro_dirs = macro_file_dirs(&rows, heap.alloc());
            let lock = laid.lock.as_ref().expect("members lock").lock;
            let parts = laid.parts.as_ref().expect("parts");
            let place = crate::macros::Place { home_root: None, checkout: "", members: Some(parts.member_dirs()), rows: &rows };
            let locked = blaze_proc_macro::module::LockedPackages::of(lock);
            let pkg_id = lock.named("unibind").next().expect("unibind in lock");
            let unit = blaze_unit_graph::Unit {
                package: pkg_id,
                name: blaze_unit_graph::Text::from_str_in("unibind", heap.alloc()),
                version: blaze_unit_graph::Text::from_str_in("0.1.0", heap.alloc()),
                kind: UnitKind::ProcMacro,
                for_host: true,
                feature_side: blaze_unit_graph::HostFeatureSide::Host,
                edition: edition::PackageEdition::DEFAULT,
                crate_name: blaze_unit_graph::Text::from_str_in("unibind", heap.alloc()),
                root: blaze_unit_graph::Text::from_str_in("src/lib.rs", heap.alloc()),
                features: blaze_unit_graph::scratch(heap.alloc()),
                cfg: blaze_unit_graph::scratch(heap.alloc()),
                deps: blaze_unit_graph::scratch(heap.alloc()),
                build_script: None,
                links: None,
            };
            let empty_git = Default::default();
            let empty_graph = blaze_unit_graph::UnitGraph {
                units: blaze_unit_graph::scratch(heap.alloc()),
                resolver: blaze_unit_graph::Resolver::V2,
                meta: blaze_unit_graph::scratch(heap.alloc()),
                left_out: blaze_unit_graph::scratch(heap.alloc()),
            };
            let identity = blaze_world::procs::identify(lock, &locked, &empty_git, &empty_graph, &unit, "test-compiler", |id| Ok(place.member_files(id)), heap.alloc())
                .expect("identify io")
                .expect("unibind must identify cleanly across dev-dep lock closure");
            let key = identity.with_id(blaze_proc_macro::module::module_key);
            (source, macro_dirs, key)
        };
        let (src_a, macro_dirs, key_a) = run_once("pub fn s1() {}");
        let macro_dirs = macro_dirs.as_slice();
        let mut unique = blaze_run::guarded::GuardedVec::new_in(blaze_own::testing::heap().alloc());
        for d in macro_dirs.iter() {
            unique.push(d.as_str());
        }
        unique.sort_unstable();
        unique.dedup();
        assert_eq!(unique.len(), macro_dirs.len(), "no duplicate MacroFiles rows: {macro_dirs:?}");
        assert!(unique.contains(&"crates/unibind"), "member proc-macro must have MacroFiles: {macro_dirs:?}");
        assert!(unique.contains(&"crates/unibind-backend"), "dev-dep member must have MacroFiles: {macro_dirs:?}");
        assert!(unique.contains(&"crates/unibind-test-support"), "transitive dev-dep member must have MacroFiles: {macro_dirs:?}");
        assert!(!unique.contains(&"crates/unrelated"), "unrelated workspace member must not be eagerly swept (rule 60): {macro_dirs:?}");
        let (src_b, _, key_b) = run_once("pub fn s2() {}");
        assert_ne!(src_a, src_b, "editing transitive dev-dep member must move units_source (rule 21)");
        assert_eq!(key_a, key_b, "editing uncompiled dev-dep member must not invalidate UnitGraph-scoped path proc-macro key");
    }

    /// Rule 21 regression test for `UnitGraph` `TwoValues`: a workspace member with `build.rs`
    /// (`app`), a normal member dep (`normal_dep`), a build-dep (`build_dep`), and a dev-dep of
    /// that build-dep (`dev_dep`).
    ///
    /// - Editing `normal_dep` or `dev_dep` leaves `units_source` (`UnitGraph`'s key) unchanged
    ///   (rule 60) AND MUST leave `script_deps_digest` / `script_modules::subject` unchanged
    ///   so two `UnitGraph` discoveries never produce `TwoValues`.
    /// - Editing `build_dep` or `app/build.rs` moves `units_source` AND changes the module subject.
    #[test]
    fn build_script_unit_graph_key_matches_deps_digest_rule21() {
        const ROOT_TOML: &str = "\
[workspace]
members = [\"crates/app\", \"crates/normal-dep\", \"crates/build-dep\", \"crates/dev-dep\"]
";
        const APP_TOML: &str = "\
[package]
name = \"app\"
version = \"0.1.0\"
edition = \"2024\"
build = \"build.rs\"

[dependencies]
normal-dep = { path = \"../normal-dep\" }

[build-dependencies]
build-dep = { path = \"../build-dep\" }
";
        const NORMAL_TOML: &str = "[package]\nname = \"normal-dep\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";
        const BUILD_TOML: &str = "\
[package]
name = \"build-dep\"
version = \"0.1.0\"
edition = \"2024\"

[dev-dependencies]
dev-dep = { path = \"../dev-dep\" }
";
        const DEV_TOML: &str = "[package]\nname = \"dev-dep\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";

        let run_once = |normal_src: &str, dev_src: &str, build_dep_src: &str, build_rs_src: &str| {
            let io = Io::simulated(SimWorld::new(1, Limits::USUAL));
            let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
            let frame = cx.frame();
            let root = io.need_fs().expect("files").open_dir(&cx, &Path::new("data").expect("a path")).expect("open");
            let put = |path: &str, text: &str| {
                root.publish(&cx, &Path::new(path).expect("a path"), Content::bytes(text.as_bytes()), Durable::No).expect("write");
            };
            put("Cargo.toml", ROOT_TOML);
            put("crates/app/Cargo.toml", APP_TOML);
            put("crates/app/src/lib.rs", "");
            put("crates/app/build.rs", build_rs_src);
            put("crates/normal-dep/Cargo.toml", NORMAL_TOML);
            put("crates/normal-dep/src/lib.rs", normal_src);
            put("crates/build-dep/Cargo.toml", BUILD_TOML);
            put("crates/build-dep/src/lib.rs", build_dep_src);
            put("crates/dev-dep/Cargo.toml", DEV_TOML);
            put("crates/dev-dep/src/lib.rs", dev_src);

            let erased = blaze_own::Erased::new(frame);
            let mut rows = Rows::new_in(frame);
            let heap = blaze_own::testing::heap();
            let laid = lay(&cx, &root, &FromMeta { swept_at_ns: 0 }, &mut rows, blaze_toolchain::ToolchainId([0; 32]), heap, frame, erased.handle()).expect("laid");
            assert!(laid.root.findings.is_empty(), "{:?}", core::str::from_utf8(&laid.root.messages));
            let source = sweep::units_source(rows.rows.iter().map(|leaf| (rows.path(leaf), leaf)), frame);
            let lock = laid.lock.as_ref().expect("lock").lock;
            let members = laid.parts.as_ref().expect("parts").member_dirs();
            let app_id = lock.named("app").next().expect("app in lock");
            let bdep_id = lock.named("build-dep").next().expect("build-dep in lock");

            // Construct host UnitGraph containing `app`'s BuildScript -> `build-dep` Lib.
            let mk_graph = || {
                let mut bs_deps = blaze_unit_graph::scratch(heap.alloc());
                bs_deps.push(blaze_unit_graph::UnitDep {
                    name: blaze_unit_graph::Text::from_str_in("build_dep", heap.alloc()),
                    unit: blaze_unit_graph::UnitId(1),
                });
                let mut units = blaze_unit_graph::scratch(heap.alloc());
                units.push(blaze_unit_graph::Unit {
                    package: app_id,
                    name: blaze_unit_graph::Text::from_str_in("app", heap.alloc()),
                    version: blaze_unit_graph::Text::from_str_in("0.1.0", heap.alloc()),
                    kind: UnitKind::BuildScript,
                    for_host: true,
                    feature_side: blaze_unit_graph::HostFeatureSide::Target,
                    edition: edition::PackageEdition::DEFAULT,
                    crate_name: blaze_unit_graph::Text::from_str_in("build_script_build", heap.alloc()),
                    root: blaze_unit_graph::Text::from_str_in("build.rs", heap.alloc()),
                    features: blaze_unit_graph::scratch(heap.alloc()),
                    cfg: blaze_unit_graph::scratch(heap.alloc()),
                    deps: bs_deps,
                    build_script: None,
                    links: None,
                });
                units.push(blaze_unit_graph::Unit {
                    package: bdep_id,
                    name: blaze_unit_graph::Text::from_str_in("build-dep", heap.alloc()),
                    version: blaze_unit_graph::Text::from_str_in("0.1.0", heap.alloc()),
                    kind: UnitKind::Lib,
                    for_host: true,
                    feature_side: blaze_unit_graph::HostFeatureSide::Host,
                    edition: edition::PackageEdition::DEFAULT,
                    crate_name: blaze_unit_graph::Text::from_str_in("build_dep", heap.alloc()),
                    root: blaze_unit_graph::Text::from_str_in("src/lib.rs", heap.alloc()),
                    features: blaze_unit_graph::scratch(heap.alloc()),
                    cfg: blaze_unit_graph::scratch(heap.alloc()),
                    deps: blaze_unit_graph::scratch(heap.alloc()),
                    build_script: None,
                    links: None,
                });
                blaze_unit_graph::UnitGraph {
                    units,
                    resolver: blaze_unit_graph::Resolver::V2,
                    meta: blaze_unit_graph::scratch(heap.alloc()),
                    left_out: blaze_unit_graph::scratch(heap.alloc()),
                }
            };
            let graph = mk_graph();
            let ro = root.read_only();
            let files = Some(crate::macro_files::script_files_digest_in_dir(&cx, &ro, "crates/app", "build.rs", frame, frame).expect("script files"));
            let deps = blaze_proc_macro::script_unit::script_deps_digest_with(
                &graph,
                None,
                lock,
                blaze_unit_graph::UnitId(0),
                |dep_pkg| {
                    members
                        .iter()
                        .find(|p| p.id == dep_pkg)
                        .map(|p| crate::macro_files::package_files_digest_in_dir(&cx, &ro, p.dir.as_str(), frame, frame))
                        .expect("build dependency member")
                },
                frame,
            )
            .expect("deps");
            // The branch's `subject` names the script by package, version and features only; its
            // files and dependencies reach the key through the closure digest. So this test keys
            // the module by the subject together with the files and deps digests it was about.
            let subject = crate::script_modules::subject(crate::scripts::RanAs::Native, "app", "0.1.0", &[]);
            let mut hasher = blaze_ids::Hasher::new("units test: script module subject + files + deps");
            hasher.update(&subject.0);
            for part in [files, deps.as_deref()] {
                let part = part.unwrap_or("");
                hasher.update(&u64::try_from(part.len()).expect("part length").to_le_bytes());
                hasher.update(part.as_bytes());
            }
            let sub = hasher.finish();
            (source, sub)
        };

        let (src0, sub0) = run_once("pub fn n1() {}", "pub fn d1() {}", "pub fn b1() {}", "fn main() {}");
        let (src_normal, sub_normal) = run_once("pub fn n2() {}", "pub fn d1() {}", "pub fn b1() {}", "fn main() {}");
        assert_eq!(src0, src_normal, "editing normal dep must leave units_source unchanged (rule 60)");
        assert_eq!(sub0, sub_normal, "editing normal dep must leave script module subject unchanged (rule 21: no TwoValues)");

        let (src_dev, sub_dev) = run_once("pub fn n1() {}", "pub fn d2() {}", "pub fn b1() {}", "fn main() {}");
        assert_eq!(src0, src_dev, "editing build-dep dev-dep must leave units_source unchanged (rule 60)");
        assert_eq!(sub0, sub_dev, "editing build-dep dev-dep must leave script module subject unchanged (rule 21: no TwoValues)");

        let (src_bdep, sub_bdep) = run_once("pub fn n1() {}", "pub fn d1() {}", "pub fn b2() {}", "fn main() {}");
        assert_ne!(src0, src_bdep, "editing build-dep must move units_source (rule 21)");
        assert_ne!(sub0, sub_bdep, "editing build-dep must move script module subject (rule 21)");

        let (src_brs, sub_brs) = run_once("pub fn n1() {}", "pub fn d1() {}", "pub fn b1() {}", "fn main() { /* v2 */ }");
        assert_ne!(src0, src_brs, "editing build.rs must move units_source (rule 21)");
        assert_ne!(sub0, sub_brs, "editing build.rs must move script module subject (rule 21)");
    }

    #[test]
    fn manifest_start_dir_normalizes_valid_paths_and_refuses_invalid_ones() {
        let io = Io::simulated(SimWorld::new(1, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("root context");
        let frame = cx.frame();

        assert_eq!(manifest_start_dir("Cargo.toml", frame).expect("root"), "");
        assert_eq!(manifest_start_dir("./Cargo.toml", frame).expect("dot root"), "");
        assert_eq!(manifest_start_dir("apps/Cargo.toml", frame).expect("apps"), "apps");
        assert_eq!(manifest_start_dir("./apps//Cargo.toml", frame).expect("apps messy"), "apps");
        assert_eq!(manifest_start_dir("apps/sub/Cargo.toml", frame).expect("nested"), "apps/sub");

        assert_eq!(lock_path_for("", frame), "Cargo.lock");
        assert_eq!(lock_path_for("apps", frame), "apps/Cargo.lock");
        assert_eq!(lock_path_for("apps/sub", frame), "apps/sub/Cargo.lock");

        for bad in ["", "/abs/Cargo.toml", "../Cargo.toml", "apps/../Cargo.toml", "apps", "apps/Other.toml"] {
            match bstd::test::expect_err(manifest_start_dir(bad, frame)) {
                CliError::Usage(_) => {}
                other => panic!("expected Usage error for invalid --manifest-path `{bad}`, got {other:?}"),
            }
        }
    }

    /// `--manifest-path apps/Cargo.toml` anchors `Layout::new("apps", alloc)` at the repository
    /// root `.`, resolves `../crates/*` path dependencies inside the anchor (as non-member path
    /// packages), and reads `apps/Cargo.lock` instead of root `Cargo.lock`.
    #[test]
    fn manifest_path_apps_workspace_resolves_parent_path_deps_and_apps_lockfile() {
        const ROOT_WS: &str = "[workspace]\nmembers = [\"crates/shared\"]\nresolver = \"2\"\n";
        const ROOT_LOCK: &str = "version = 4\n\n[[package]]\nname = \"shared\"\nversion = \"0.1.0\"\n";
        const SHARED_TOML: &str = "[package]\nname = \"shared\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";
        const APPS_WS: &str = "\
[workspace]
members = [\"demo\"]
resolver = \"2\"

[workspace.dependencies]
shared = { path = \"../crates/shared\" }
";
        const DEMO_TOML: &str = "\
[package]
name = \"demo\"
version = \"0.1.0\"
edition = \"2024\"

[dependencies]
shared.workspace = true
";
        const APPS_LOCK: &str = "\
version = 4

[[package]]
name = \"demo\"
version = \"0.1.0\"
dependencies = [
 \"shared\",
]

[[package]]
name = \"shared\"
version = \"0.1.0\"
";
        let io = Io::simulated(SimWorld::new(1, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("root context");
        let frame = cx.frame();
        let root = io.need_fs().expect("files").open_dir(&cx, &Path::new("repo").expect("a path")).expect("open");
        let put = |path: &str, text: &str| {
            root.publish(&cx, &Path::new(path).expect("a path"), Content::bytes(text.as_bytes()), Durable::No).expect("write");
        };
        put("Cargo.toml", ROOT_WS);
        put("Cargo.lock", ROOT_LOCK);
        put("crates/shared/Cargo.toml", SHARED_TOML);
        put("crates/shared/src/lib.rs", "pub fn answer() -> u32 { 42 }\n");
        put("apps/Cargo.toml", APPS_WS);
        put("apps/Cargo.lock", APPS_LOCK);
        put("apps/demo/Cargo.toml", DEMO_TOML);
        put("apps/demo/src/main.rs", "fn main() { let _ = shared::answer(); }\n");

        let erased = blaze_own::Erased::new(frame);
        let heap = blaze_own::testing::heap();
        let mut rows = Rows::new_in(frame);
        let laid = lay_with_manifest(
            &cx,
            &root,
            &FromMeta { swept_at_ns: 0 },
            &mut rows,
            blaze_toolchain::ToolchainId([0; 32]),
            heap,
            frame,
            erased.handle(),
            Some("apps/Cargo.toml"),
        )
        .expect("apps workspace layout");

        assert!(
            laid.root.findings.is_empty(),
            "apps/Cargo.toml layout must have zero findings: {:?}",
            core::str::from_utf8(&laid.root.messages)
        );
        let [(member_name, _)] = laid.members.as_slice() else {
            panic!("expected 1 workspace member (`demo`), got {}", laid.members.len());
        };
        assert_eq!(*member_name, Name::manifest(b"apps/demo/Cargo.toml"));
        assert!(
            laid.path_roots.iter().any(|(path, _)| *path == "crates/shared/src/lib.rs"),
            "../crates/shared path dep must resolve as checkout-relative path root: {:?}",
            laid.path_roots
        );
        assert!(laid.lock.is_some(), "apps/Cargo.lock must be loaded");
        let parts = laid.parts.as_ref().expect("apps/Cargo.lock must match demo + shared");
        let dirs = parts.member_dirs();
        assert!(
            dirs.iter().any(|d| d.dir.as_str() == "apps/demo" && d.kind == blaze_world::PathKind::Member),
            "demo must be matched as PathKind::Member at apps/demo"
        );
        assert!(
            dirs.iter().any(|d| d.dir.as_str() == "crates/shared" && d.kind == blaze_world::PathKind::External),
            "shared must be matched as PathKind::External at crates/shared"
        );
        let read_paths: std::vec::Vec<&str> = rows.rows.iter().map(|leaf| rows.path(leaf)).collect();
        assert!(read_paths.contains(&"apps/Cargo.lock"), "must read apps/Cargo.lock: {read_paths:?}");
        assert!(!read_paths.contains(&"Cargo.lock"), "must not read root Cargo.lock: {read_paths:?}");

        // Verify ActiveManifestGuard routes `lay(...)` to `apps/Cargo.toml` and restores on drop.
        {
            let _guard = ActiveManifestGuard::enter(Some("apps/Cargo.toml"), heap.shared());
            let mut guarded_rows = Rows::new_in(frame);
            let guarded = lay(
                &cx,
                &root,
                &FromMeta { swept_at_ns: 0 },
                &mut guarded_rows,
                blaze_toolchain::ToolchainId([0; 32]),
                heap,
                frame,
                erased.handle(),
            )
            .expect("guarded lay");
            assert!(guarded.root.findings.is_empty());
            let [(name, _)] = guarded.members.as_slice() else { panic!("one member under guard") };
            assert_eq!(*name, Name::manifest(b"apps/demo/Cargo.toml"));
        }
        assert_eq!(active_manifest_path(frame), None, "guard must restore active manifest path on drop");
    }

    /// Issue #2437:
    /// 1. `[patch.crates-io]` pointing to `vendor/cfg-if` listed in `workspace.exclude` resolves
    ///    `UnitGraph` cleanly, tracks its manifest & crate root, and invalidates `units_source` on edit.
    /// 2. Nested workspace `workspaces/w` whose member depends on `path = "../../../libs/inner"`
    ///    (above workspace root) and `[patch.crates-io]` `path = "../../vendor/cfg-if"` resolves
    ///    cleanly with anchor-relative paths, reads `workspaces/w/Cargo.lock` and
    ///    `workspaces/w/.cargo/config.toml`, and invalidates `units_source` when `libs/inner` moves.
    /// 3. Security / negative: missing patch path produces `UNREAD` finding and an outside-anchor
    ///    `[patch.crates-io]` path fails with `UnitError::PathOutsideAnchor` (no silent fallback).
    #[test]
    fn issue_2437_excluded_vendor_patch_and_nested_parent_path_dep_resolve_and_invalidate() {
        struct NoRecords;
        impl<'a> blaze_unit_graph::Records<'a> for NoRecords {
            fn record(&mut self, _: &blaze_fetch::SourceId<'_>) -> Option<&'a [u8]> {
                None
            }
        }
        let desc = |heap: &'static blaze_own::Heap| blaze_unit_graph::TargetDesc {
            triple: blaze_unit_graph::Text::from_str_in("aarch64-apple-darwin", heap.alloc()),
            cfg: blaze_unit_graph::scratch(heap.alloc()),
        };

        // 1. Excluded `vendor/cfg-if` patched via `[patch.crates-io]` with `[workspace] members = ["."]`.
        const PATCH_ROOT: &str = "\
[package]
name = \"app\"
version = \"0.1.0\"
edition = \"2021\"

[dependencies]
cfg-if = \"1\"

[workspace]
members = [\".\"]
exclude = [\"vendor/cfg-if\"]

[patch.crates-io]
cfg-if = { path = \"vendor/cfg-if\" }
";
        const PATCH_LOCK: &str = "\
version = 4

[[package]]
name = \"app\"
version = \"0.1.0\"
dependencies = [\"cfg-if\"]

[[package]]
name = \"cfg-if\"
version = \"1.0.4\"
";
        let run_patch = |cfg_if_toml: &str| {
            let io = Io::simulated(SimWorld::new(1, Limits::USUAL));
            let cx = io.cx(BUDGET, TASK_FRAME).expect("root context");
            let frame = cx.frame();
            let root = io.need_fs().expect("files").open_dir(&cx, &Path::new("repro").expect("path")).expect("open");
            let put = |path: &str, text: &str| {
                root.publish(&cx, &Path::new(path).expect("path"), Content::bytes(text.as_bytes()), Durable::No).expect("write");
            };
            put("Cargo.toml", PATCH_ROOT);
            put("Cargo.lock", PATCH_LOCK);
            put("src/main.rs", "fn main() {}\n");
            put("vendor/cfg-if/Cargo.toml", cfg_if_toml);
            put("vendor/cfg-if/src/lib.rs", "");
            let erased = blaze_own::Erased::new(frame);
            let heap = blaze_own::testing::heap();
            let mut rows = Rows::new_in(frame);
            let mut laid = match lay(&cx, &root, &FromMeta { swept_at_ns: 0 }, &mut rows, blaze_toolchain::ToolchainId([0; 32]), heap, frame, erased.handle()) {
                Ok(laid) => laid,
                Err(error) => panic!("laid: {error}"),
            };
            assert!(laid.root.findings.is_empty(), "{:?}", core::str::from_utf8(&laid.root.messages));
            let source = sweep::units_source(rows.rows.iter().map(|leaf| (rows.path(leaf), leaf)), frame);
            let parts = laid.parts.take().expect("parts");
            let lock = laid.lock.as_ref().expect("lock");
            let graph = crate::graph::Graph::new(parts, lock, source, desc(heap), desc(heap), false, heap, frame);
            let unheld = blaze_drive::unit_graph_task::Unheld { failed: &[], refused: &[] };
            let made = match blaze_drive::unit_graph_task::run(graph.inputs(), lock.lock, NoRecords, blaze_fetch::pack::PackView::open_source_put, unheld, heap.alloc()) {
                Ok(blaze_drive::unit_graph_task::Entry::Made(made)) => made,
                Err(error) => panic!("excluded [patch.crates-io] graph failed: {error}"),
                Ok(_) => panic!("expected Made unit graph for excluded [patch.crates-io]"),
            };
            let decoded = blaze_unit_graph::record::decode(made.record.as_slice(), heap.alloc()).expect("decode");
            assert!(decoded.graph.units.iter().any(|u| u.name.as_str() == "cfg-if"));
            assert!(laid.path_roots.iter().any(|(p, _)| *p == "vendor/cfg-if/src/lib.rs"));
            assert!(graph.member_dirs().iter().any(|d| d.dir.as_str() == "vendor/cfg-if" && d.kind == blaze_world::PathKind::External));
            source
        };
        let src1 = run_patch("[package]\nname = \"cfg-if\"\nversion = \"1.0.4\"\nedition = \"2018\"\n");
        let src2 = run_patch("[package]\nname = \"cfg-if\"\nversion = \"1.0.4\"\nedition = \"2018\"\ndescription = \"edited\"\n");
        assert_ne!(src1, src2, "editing vendor/cfg-if/Cargo.toml must invalidate units_source");

        // 2. Nested workspace `workspaces/w` with member `path = "../../../libs/inner"` above workspace root.
        const OUTER_WS: &str = "[workspace]\nmembers = [\"libs/*\"]\nexclude = [\"workspaces/w\"]\n[workspace.package]\nversion = \"0.2.0\"\nedition = \"2021\"\n";
        const NESTED_WS: &str = "[workspace]\nmembers = [\"app\"]\nresolver = \"2\"\n\n[patch.crates-io]\ncfg-if = { path = \"../../vendor/cfg-if\" }\n";
        const NESTED_APP: &str = "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[dependencies]\ninner = { path = \"../../../libs/inner\" }\ncfg-if = \"1\"\n";
        const NESTED_LOCK: &str = "\
version = 4

[[package]]
name = \"app\"
version = \"0.1.0\"
dependencies = [\"cfg-if\", \"inner\"]

[[package]]
name = \"cfg-if\"
version = \"1.0.4\"

[[package]]
name = \"inner\"
version = \"0.2.0\"
";
        let run_nested = |inner_toml: &str| {
            let io = Io::simulated(SimWorld::new(1, Limits::USUAL));
            let cx = io.cx(BUDGET, TASK_FRAME).expect("root context");
            let frame = cx.frame();
            let root = io.need_fs().expect("files").open_dir(&cx, &Path::new("monorepo").expect("path")).expect("open");
            let put = |path: &str, text: &str| {
                root.publish(&cx, &Path::new(path).expect("path"), Content::bytes(text.as_bytes()), Durable::No).expect("write");
            };
            put("Cargo.toml", OUTER_WS);
            put("libs/inner/Cargo.toml", inner_toml);
            put("libs/inner/src/lib.rs", "pub fn inner() {}\n");
            put("vendor/cfg-if/Cargo.toml", "[package]\nname = \"cfg-if\"\nversion = \"1.0.4\"\nedition = \"2018\"\n");
            put("vendor/cfg-if/src/lib.rs", "");
            put("workspaces/w/Cargo.toml", NESTED_WS);
            put("workspaces/w/Cargo.lock", NESTED_LOCK);
            put("workspaces/w/.cargo/config.toml", "[build]\nrustflags = [\"--cfg\", \"nested_ws\"]\n");
            put("workspaces/w/app/Cargo.toml", NESTED_APP);
            put("workspaces/w/app/src/lib.rs", "pub fn app() {}\n");
            let erased = blaze_own::Erased::new(frame);
            let heap = blaze_own::testing::heap();
            let mut rows = Rows::new_in(frame);
            let mut laid = match lay_with_manifest(
                &cx,
                &root,
                &FromMeta { swept_at_ns: 0 },
                &mut rows,
                blaze_toolchain::ToolchainId([0; 32]),
                heap,
                frame,
                erased.handle(),
                Some("workspaces/w/Cargo.toml"),
            ) {
                Ok(laid) => laid,
                Err(error) => panic!("laid nested: {error}"),
            };
            assert!(laid.root.findings.is_empty(), "{:?}", core::str::from_utf8(&laid.root.messages));
            let source = sweep::units_source(rows.rows.iter().map(|leaf| (rows.path(leaf), leaf)), frame);
            let parts = laid.parts.take().expect("parts");
            let lock = laid.lock.as_ref().expect("lock");
            let graph = crate::graph::Graph::new(parts, lock, source, desc(heap), desc(heap), false, heap, frame);
            let unheld = blaze_drive::unit_graph_task::Unheld { failed: &[], refused: &[] };
            let made = match blaze_drive::unit_graph_task::run(graph.inputs(), lock.lock, NoRecords, blaze_fetch::pack::PackView::open_source_put, unheld, heap.alloc()) {
                Ok(blaze_drive::unit_graph_task::Entry::Made(made)) => made,
                Err(error) => panic!("nested workspace graph failed: {error}"),
                Ok(_) => panic!("expected Made unit graph for nested workspace"),
            };
            let decoded = blaze_unit_graph::record::decode(made.record.as_slice(), heap.alloc()).expect("decode");
            assert!(decoded.graph.units.iter().any(|u| u.name.as_str() == "inner"));
            assert!(decoded.graph.units.iter().any(|u| u.name.as_str() == "cfg-if"));
            assert!(laid.path_roots.iter().any(|(p, _)| *p == "libs/inner/src/lib.rs"));
            assert!(laid.path_roots.iter().any(|(p, _)| *p == "vendor/cfg-if/src/lib.rs"));
            let read_paths: std::vec::Vec<&str> = rows.rows.iter().map(|l| rows.path(l)).collect();
            assert!(read_paths.contains(&"workspaces/w/Cargo.lock"));
            assert!(read_paths.contains(&"workspaces/w/.cargo/config.toml"));
            assert!(read_paths.contains(&"libs/inner/Cargo.toml"));
            source
        };
        let nested_src1 = run_nested("[package]\nname = \"inner\"\nversion.workspace = true\nedition.workspace = true\n");
        let nested_src2 = run_nested("[package]\nname = \"inner\"\nversion.workspace = true\nedition.workspace = true\ndescription = \"changed\"\n");
        assert_ne!(nested_src1, nested_src2, "editing libs/inner/Cargo.toml must invalidate units_source");

        // 3. Negative / security: outside-anchor `[patch.crates-io]` fails cleanly with `PathOutsideAnchor`
        //    (never silently ignored and never falling through to `PathNotLaidOut`).
        const OUTSIDE_PATCH_ROOT: &str = "\
[package]
name = \"app\"
version = \"0.1.0\"
edition = \"2021\"

[dependencies]
cfg-if = \"1\"

[patch.crates-io]
cfg-if = { path = \"../outside/cfg-if\" }
";
        let io = Io::simulated(SimWorld::new(1, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("root context");
        let frame = cx.frame();
        let root = io.need_fs().expect("files").open_dir(&cx, &Path::new("outside").expect("path")).expect("open");
        root.publish(&cx, &Path::new("Cargo.toml").expect("path"), Content::bytes(OUTSIDE_PATCH_ROOT.as_bytes()), Durable::No).expect("write");
        root.publish(&cx, &Path::new("Cargo.lock").expect("path"), Content::bytes(PATCH_LOCK.as_bytes()), Durable::No).expect("write");
        root.publish(&cx, &Path::new("src/main.rs").expect("path"), Content::bytes(b"fn main() {}\n"), Durable::No).expect("write");
        let erased = blaze_own::Erased::new(frame);
        let heap = blaze_own::testing::heap();
        let mut rows = Rows::new_in(frame);
        let mut laid = match lay(&cx, &root, &FromMeta { swept_at_ns: 0 }, &mut rows, blaze_toolchain::ToolchainId([0; 32]), heap, frame, erased.handle()) {
            Ok(laid) => laid,
            Err(error) => panic!("laid: {error}"),
        };
        let source = sweep::units_source(rows.rows.iter().map(|leaf| (rows.path(leaf), leaf)), frame);
        let parts = laid.parts.take().expect("parts");
        let lock = laid.lock.as_ref().expect("lock");
        let graph = crate::graph::Graph::new(parts, lock, source, desc(heap), desc(heap), false, heap, frame);
        let unheld = blaze_drive::unit_graph_task::Unheld { failed: &[], refused: &[] };
        match blaze_drive::unit_graph_task::run(graph.inputs(), lock.lock, NoRecords, blaze_fetch::pack::PackView::open_source_put, unheld, heap.alloc()) {
            Err(blaze_drive::unit_graph_task::UnitGraphTaskError::Resolve(blaze_unit_graph::UnitError::PathOutsideAnchor { package, dep, path })) => {
                assert_eq!((package.as_str(), dep.as_str(), path.as_str()), ("[patch.crates-io]", "cfg-if", "../outside/cfg-if"));
            }
            Err(error) => panic!("expected PathOutsideAnchor for outside-anchor [patch.crates-io], got {error}"),
            Ok(_) => panic!("accepted outside-anchor [patch.crates-io]"),
        }
    }

    #[test]
    fn script_build_edges_include_legacy_tables_and_resolve_aliases() {
        let io = Io::simulated(SimWorld::new(77, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("cx");
        let root = io.need_fs().expect("fs").open_dir(&cx, &Path::new("ws").expect("ws")).expect("open");
        let put = |path: &str, text: &str| {
            root.publish(&cx, &Path::new(path).expect("path"), Content::bytes(text.as_bytes()), Durable::No).expect("write");
        };
        put("Cargo.toml", r#"[workspace.dependencies]
helper = { package = "real-helper", version = "1" }
"#);
        put("app/Cargo.toml", r#"[dependencies]
runtime = "1"
[build_dependencies]
helper.workspace = true
[target.'cfg(unix)'.build_dependencies]
native = { package = "real-native", version = "1" }
"#);
        let names = build_dep_package_names(&cx, &root, "app", blaze_world::PathKind::Member, cx.frame()).expect("build dependencies");
        assert!(names.contains("real-helper"));
        assert!(names.contains("real-native"));
        assert!(!names.contains("helper"));
        assert!(!names.contains("runtime"));
        match build_dep_package_names(&cx, &root, "missing", blaze_world::PathKind::Member, cx.frame()) {
            Err(CliError::Fs(error)) => assert_eq!(error.kind, bstd::fs::FsKind::NotFound),
            Err(error) => panic!("unexpected manifest error: {error}"),
            Ok(_) => panic!("read build dependencies without a manifest"),
        }

        put("vendor/Cargo.toml", "[workspace.dependencies]\nhelper = { package = \"nested-helper\", version = \"1\" }\n");
        put("vendor/libs/pkg/Cargo.toml", "[build-dependencies]\nhelper.workspace = true\n");
        put("other/Cargo.toml", "[package]\nworkspace = \"../vendor\"\n[build-dependencies]\nhelper.workspace = true\n");
        for dir in ["vendor/libs/pkg", "other"] {
            let names = build_dep_package_names(&cx, &root, dir, blaze_world::PathKind::External, cx.frame()).expect("nested workspace");
            assert!(names.contains("nested-helper"));
            assert!(!names.contains("real-helper"));
        }
    }

    /// Rule 23 causal test for cold leaf-crate pruning & build-script closure scoping:
    /// 1. With `ActivePackagesGuard::enter(&["leaf"])`, `units::lay` scans 0 unrelated proc-macro
    ///    crates or build scripts (`MacroFiles`/`MacroFile` = 0), and `Graph::new` scopes
    ///    `Ask::roots` strictly to `leaf`.
    /// 2. Negative control: with `ActivePackagesGuard::enter(&["macro-user"])`, `units::lay` DOES
    ///    scan `crates/mac` and `crates/mac-dep` and invalidates `units_source` when `crates/mac`
    ///    changes (Rule 21), while still skipping unrelated `crates/build-helper`.
    /// 3. Whole-workspace `script_closure_digests` on `script-pkg` scans ONLY `[build-dependencies]`
    ///    (`crates/build-helper`) and NEVER normal `[dependencies]` (`crates/normal-dep`), while
    ///    invalidating when `crates/build-helper` changes (Rule 21).
    #[test]
    fn selected_package_prunes_unrelated_macro_files_and_build_script_normal_deps() {
        const ROOT_TOML: &str = "\
[workspace]
members = [
    \"crates/leaf\",
    \"crates/macro-user\",
    \"crates/mac\",
    \"crates/mac-dep\",
    \"crates/script-pkg\",
    \"crates/build-helper\",
    \"crates/normal-dep\",
]
";
        const LEAF_TOML: &str = "[package]\nname = \"leaf\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";
        const MACRO_USER_TOML: &str = "\
[package]
name = \"macro-user\"
version = \"0.1.0\"
edition = \"2024\"

[dependencies]
mac = { path = \"../mac\" }
";
        const MAC_TOML: &str = "\
[package]
name = \"mac\"
version = \"0.1.0\"
edition = \"2024\"

[lib]
proc-macro = true

[dependencies]
mac-dep = { path = \"../mac-dep\" }
";
        const MAC_DEP_TOML: &str = "[package]\nname = \"mac-dep\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";
        const SCRIPT_PKG_TOML: &str = "\
[package]
name = \"script-pkg\"
version = \"0.1.0\"
edition = \"2024\"
build = \"build.rs\"

[dependencies]
normal-dep = { path = \"../normal-dep\" }

[build-dependencies]
build-helper = { path = \"../build-helper\" }
";
        const BUILD_HELPER_TOML: &str = "[package]\nname = \"build-helper\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";
        const NORMAL_DEP_TOML: &str = "[package]\nname = \"normal-dep\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";

        let desc = |heap: &'static blaze_own::Heap| blaze_unit_graph::TargetDesc {
            triple: blaze_unit_graph::Text::from_str_in("aarch64-apple-darwin", heap.alloc()),
            cfg: blaze_unit_graph::scratch(heap.alloc()),
        };

        let setup = |mac_src: &str, build_helper_src: &str, normal_dep_src: &str| {
            let io = Io::simulated(SimWorld::new(77, Limits::USUAL));
            let cx = io.cx(BUDGET, TASK_FRAME).expect("cx");
            let root = io.need_fs().expect("fs").open_dir(&cx, &Path::new("ws").expect("ws")).expect("open");
            let put = |path: &str, text: &str| {
                root.publish(&cx, &Path::new(path).expect("path"), Content::bytes(text.as_bytes()), Durable::No).expect("write");
            };
            put("Cargo.toml", ROOT_TOML);
            put("crates/leaf/Cargo.toml", LEAF_TOML);
            put("crates/leaf/src/lib.rs", "pub fn leaf() -> u32 { 1 }\n");
            put("crates/macro-user/Cargo.toml", MACRO_USER_TOML);
            put("crates/macro-user/src/lib.rs", "pub fn use_mac() {}\n");
            put("crates/mac/Cargo.toml", MAC_TOML);
            put("crates/mac/src/lib.rs", mac_src);
            put("crates/mac-dep/Cargo.toml", MAC_DEP_TOML);
            put("crates/mac-dep/src/lib.rs", "pub fn helper() {}\n");
            put("crates/script-pkg/Cargo.toml", SCRIPT_PKG_TOML);
            put("crates/script-pkg/build.rs", "fn main() {}\n");
            put("crates/script-pkg/src/lib.rs", "pub fn s() {}\n");
            put("crates/build-helper/Cargo.toml", BUILD_HELPER_TOML);
            put("crates/build-helper/src/lib.rs", build_helper_src);
            put("crates/normal-dep/Cargo.toml", NORMAL_DEP_TOML);
            put("crates/normal-dep/src/lib.rs", normal_dep_src);
            (io, root)
        };

        let heap = blaze_own::testing::heap();

        // 1. Leaf selection (`-p leaf`): 0 MacroFiles/MacroFile rows scanned, Ask::roots == [leaf].
        {
            let (io, root) = setup("pub fn m1() {}", "pub fn bh1() {}", "pub fn nd1() {}");
            let cx = io.cx(BUDGET, TASK_FRAME).expect("cx");
            let frame = cx.frame();
            let erased = blaze_own::Erased::new(frame);
            let mut rows = Rows::new_in(frame);
            let _guard = ActivePackagesGuard::enter(&["leaf"], heap.shared());
            let mut laid = lay(&cx, &root, &FromMeta { swept_at_ns: 0 }, &mut rows, blaze_toolchain::ToolchainId([0; 32]), heap, frame, erased.handle()).expect("laid leaf");
            bstd::test::assert_eq!(rows.of(sweep::LeafKind::MacroFiles).count(), 0, "leaf selection must scan 0 proc-macro crates");
            bstd::test::assert_eq!(rows.of(sweep::LeafKind::MacroFile).count(), 0, "leaf selection must scan 0 macro/build-script files");
            let source = sweep::units_source(rows.rows.iter().map(|leaf| (rows.path(leaf), leaf)), frame);
            let parts = laid.parts.take().expect("parts");
            let lock = laid.lock.as_ref().expect("lock");
            let graph = crate::graph::Graph::new(parts, lock, source, desc(heap), desc(heap), true, heap, frame);
            bstd::test::assert_eq!(graph.inputs().ask.roots.len(), 1, "scoped Graph::new must have exactly 1 root for -p leaf");
            let root_id = graph.inputs().ask.roots[0];
            bstd::test::assert_eq!(lock.lock.package(root_id).name.as_str(), "leaf");
        }

        // 2. Negative control (`-p macro-user`): scans crates/mac + crates/mac-dep, skips build-helper,
        //    and moves units_source when crates/mac changes (Rule 21).
        let run_macro_user = |mac_src: &str| {
            let (io, root) = setup(mac_src, "pub fn bh1() {}", "pub fn nd1() {}");
            let cx = io.cx(BUDGET, TASK_FRAME).expect("cx");
            let frame = cx.frame();
            let erased = blaze_own::Erased::new(frame);
            let mut rows = Rows::new_in(frame);
            let _guard = ActivePackagesGuard::enter(&["macro-user"], heap.shared());
            let mut laid = lay(&cx, &root, &FromMeta { swept_at_ns: 0 }, &mut rows, blaze_toolchain::ToolchainId([0; 32]), heap, frame, erased.handle()).expect("laid macro-user");
            let mut dirs = blaze_run::guarded::GuardedVec::new_in(frame.arena().alloc());
            for leaf in rows.of(sweep::LeafKind::MacroFiles) {
                dirs.push(rows.path(leaf));
            }
            assert!(dirs.iter().any(|&d| d == "crates/mac"), "selected macro-user must scan reachable crates/mac");
            assert!(dirs.iter().any(|&d| d == "crates/mac-dep"), "selected macro-user must scan transitive crates/mac-dep");
            assert!(!dirs.iter().any(|&d| d == "crates/build-helper"), "selected macro-user must skip unrelated crates/build-helper");
            let source = sweep::units_source(rows.rows.iter().map(|leaf| (rows.path(leaf), leaf)), frame);
            let parts = laid.parts.take().expect("parts");
            let lock = laid.lock.as_ref().expect("lock");
            let graph = crate::graph::Graph::new(parts, lock, source, desc(heap), desc(heap), true, heap, frame);
            bstd::test::assert_eq!(graph.inputs().ask.roots.len(), 1);
            bstd::test::assert_eq!(lock.lock.package(graph.inputs().ask.roots[0]).name.as_str(), "macro-user");
            source
        };
        let mac_src_a = run_macro_user("pub fn m1() {}");
        let mac_src_b = run_macro_user("pub fn m2() {}");
        bstd::test::assert_ne!(mac_src_a, mac_src_b, "editing reachable proc-macro crate must invalidate units_source (Rule 21)");

        // 3. Whole-workspace `script_closure_digests`: scans ONLY [build-dependencies] (`crates/build-helper`),
        //    never normal `[dependencies]` (`crates/normal-dep`).
        let run_script_closure = |build_helper_src: &str, normal_dep_src: &str| {
            let (io, root) = setup("pub fn m1() {}", build_helper_src, normal_dep_src);
            let cx = io.cx(BUDGET, TASK_FRAME).expect("cx");
            let frame = cx.frame();
            let erased = blaze_own::Erased::new(frame);
            let mut rows = Rows::new_in(frame);
            let laid = lay(&cx, &root, &FromMeta { swept_at_ns: 0 }, &mut rows, blaze_toolchain::ToolchainId([0; 32]), heap, frame, erased.handle()).expect("laid whole");
            let lock = laid.lock.as_ref().expect("lock").lock;
            let members = laid.parts.as_ref().expect("parts").member_dirs();
            let subj = ContentId::of("test script subj", b"script-pkg");
            let digests = script_closure_digests(
                &cx,
                &root,
                &FromMeta { swept_at_ns: 0 },
                core::iter::once((subj, "script-pkg", "0.1.0")),
                lock,
                members,
                None,
                &mut rows,
                frame,
                heap.alloc(),
            )
            .expect("io")
            .expect("locked");
            let mut dirs = blaze_run::guarded::GuardedVec::new_in(frame.arena().alloc());
            for leaf in rows.of(sweep::LeafKind::MacroFiles) {
                dirs.push(rows.path(leaf));
            }
            assert!(dirs.iter().any(|&d| d == "crates/build-helper"), "build-dep must be scanned");
            assert!(!dirs.iter().any(|&d| d == "crates/normal-dep"), "normal dep of script-pkg must NOT be scanned as build-script closure");
            digests[0].1
        };
        let d_base = run_script_closure("pub fn bh1() {}", "pub fn nd1() {}");
        let d_normal_edit = run_script_closure("pub fn bh1() {}", "pub fn nd2_edited() {}");
        let d_build_edit = run_script_closure("pub fn bh2_edited() {}", "pub fn nd1() {}");
        bstd::test::assert_eq!(d_base, d_normal_edit, "editing normal dep must NOT change build-script closure digest (Rule 60)");
        bstd::test::assert_ne!(d_base, d_build_edit, "editing build-dep MUST change build-script closure digest (Rule 21)");
    }

    /// Wave 15A: transitive sibling `path = "../..."` packages without a top-level `[workspace]`
    /// (`verify-worker -> ../replay-reader -> ../reencode/v5 -> ./vendor/grimrply`) resolve cleanly
    /// in `UnitGraph` (both with `Cargo.lock` and without `Cargo.lock` via `members_lock`), produce
    /// identical machine-independent record bytes across checkouts (Rule 25), and still refuse
    /// anchor-escaping `path = "../../../../../../etc"` with `UnitError::PathOutsideAnchor`.
    #[test]
    fn sibling_path_deps_transitive_chain_and_security_escape_refusal() {
        struct NoRecords;
        impl<'a> blaze_unit_graph::Records<'a> for NoRecords {
            fn record(&mut self, _: &blaze_fetch::SourceId<'_>) -> Option<&'a [u8]> {
                None
            }
        }
        let desc = |heap: &'static blaze_own::Heap| blaze_unit_graph::TargetDesc {
            triple: blaze_unit_graph::Text::from_str_in("aarch64-unknown-linux-gnu", heap.alloc()),
            cfg: blaze_unit_graph::scratch(heap.alloc()),
        };

        const VERIFY_TOML: &str = "\
[package]
name = \"grim-verify-worker\"
version = \"0.1.0\"
edition = \"2021\"

[dependencies]
grim-replay-reader = { path = \"../replay-reader\" }
grimrply = { path = \"../reencode/v5/vendor/grimrply\" }
";
        const READER_TOML: &str = "\
[package]
name = \"grim-replay-reader\"
version = \"0.1.0\"
edition = \"2021\"

[dependencies]
grim-v5-storage = { path = \"../reencode/v5\" }

[workspace]
";
        const V5_TOML: &str = "\
[package]
name = \"grim-v5-storage\"
version = \"0.1.0\"
edition = \"2021\"

[dependencies]
grimrply = { path = \"vendor/grimrply\" }

[workspace]
";
        const GRIMRPLY_TOML: &str = "\
[package]
name = \"grimrply\"
version = \"0.1.0\"
edition = \"2021\"
";
        const VERIFY_LOCK: &str = "\
version = 4

[[package]]
name = \"grim-verify-worker\"
version = \"0.1.0\"
dependencies = [\"grim-replay-reader\", \"grimrply\"]

[[package]]
name = \"grim-replay-reader\"
version = \"0.1.0\"
dependencies = [\"grim-v5-storage\"]

[[package]]
name = \"grim-v5-storage\"
version = \"0.1.0\"
dependencies = [\"grimrply\"]

[[package]]
name = \"grimrply\"
version = \"0.1.0\"
";

        let run_case = |dir_prefix: &str, with_lock: bool| -> (ContentId, [u8; 32], usize) {
            let io = Io::simulated(SimWorld::new(1501, Limits::USUAL));
            let cx = io.cx(BUDGET, TASK_FRAME).expect("root context");
            let frame = cx.frame();
            let root = io.need_fs().expect("files").open_dir(&cx, &Path::new(dir_prefix).expect("dir")).expect("open");
            let put = |path: &str, text: &str| {
                root.publish(&cx, &Path::new(path).expect("path"), Content::bytes(text.as_bytes()), Durable::No).expect("write");
            };
            put("verify-worker/Cargo.toml", VERIFY_TOML);
            if with_lock {
                put("verify-worker/Cargo.lock", VERIFY_LOCK);
            }
            put("verify-worker/src/main.rs", "fn main() {}\n");
            put("replay-reader/Cargo.toml", READER_TOML);
            put("replay-reader/src/lib.rs", "pub fn r() {}\n");
            put("reencode/v5/Cargo.toml", V5_TOML);
            put("reencode/v5/src/lib.rs", "pub fn v() {}\n");
            put("reencode/v5/vendor/grimrply/Cargo.toml", GRIMRPLY_TOML);
            put("reencode/v5/vendor/grimrply/src/lib.rs", "pub fn g() {}\n");

            let erased = blaze_own::Erased::new(frame);
            let heap = blaze_own::testing::heap();
            let mut rows = Rows::new_in(frame);
            let mut laid = lay_with_manifest(
                &cx,
                &root,
                &FromMeta { swept_at_ns: 0 },
                &mut rows,
                blaze_toolchain::ToolchainId([0; 32]),
                heap,
                frame,
                erased.handle(),
                Some("verify-worker/Cargo.toml"),
            )
            .expect("lay transitive sibling path deps");
            assert!(laid.root.findings.is_empty(), "{:?}", core::str::from_utf8(&laid.root.messages));
            let source = sweep::units_source(rows.rows.iter().map(|leaf| (rows.path(leaf), leaf)), frame);
            let parts = laid.parts.take().expect("parts");
            let lock = laid.lock.as_ref().expect("lock");
            let graph = crate::graph::Graph::new(parts, lock, source, desc(heap), desc(heap), false, heap, frame);
            let unheld = blaze_drive::unit_graph_task::Unheld { failed: &[], refused: &[] };
            let made = match blaze_drive::unit_graph_task::run(
                graph.inputs(),
                lock.lock,
                NoRecords,
                blaze_fetch::pack::PackView::open_source_put,
                unheld,
                heap.alloc(),
            ) {
                Ok(blaze_drive::unit_graph_task::Entry::Made(made)) => made,
                Err(e) => panic!("expected Made unit graph for transitive sibling path deps: {e}"),
                Ok(_) => panic!("expected Made unit graph for transitive sibling path deps"),
            };
            let decoded = blaze_unit_graph::record::decode(made.record.as_slice(), heap.alloc()).expect("decode");
            for want in ["grim-verify-worker", "grim-replay-reader", "grim-v5-storage", "grimrply"] {
                assert!(
                    decoded.graph.units.iter().any(|u| u.name.as_str() == want),
                    "unit `{want}` missing from graph"
                );
            }
            for want_root in [
                "replay-reader/src/lib.rs",
                "reencode/v5/src/lib.rs",
                "reencode/v5/vendor/grimrply/src/lib.rs",
            ] {
                assert!(
                    laid.path_roots.iter().any(|(p, _)| *p == want_root),
                    "expected path_root `{want_root}`"
                );
            }
            (source, blaze_blake3::hash(made.record.as_slice()), made.record.as_slice().len())
        };

        // Both WITH and WITHOUT Cargo.lock resolve all 4 packages cleanly, and different checkout
        // prefixes produce byte-identical units_source and UnitGraph records (Rule 25).
        let (src_a, rec_a, len_a) = run_case("checkout-alpha/grim", true);
        let (src_b, rec_b, len_b) = run_case("other-machine/nested/grim", true);
        bstd::test::assert_eq!(src_a, src_b, "units_source must be machine-path independent (Rule 25)");
        bstd::test::assert_eq!((rec_a, len_a), (rec_b, len_b), "UnitGraph record bytes must be machine-path independent (Rule 25)");
        let (src_nolock, _, len_nolock) = run_case("checkout-nolock/grim", false);
        bstd::test::assert_ne!(src_nolock, ContentId([0; 32]));
        assert!(len_nolock > 0);

        // Negative security control: escaping `path = "../../../../../../etc"` refuses loudly with PathOutsideAnchor.
        let io = Io::simulated(SimWorld::new(1502, Limits::USUAL));
        let cx = io.cx(BUDGET, TASK_FRAME).expect("root context");
        let frame = cx.frame();
        let root = io.need_fs().expect("files").open_dir(&cx, &Path::new("sec/grim").expect("dir")).expect("open");
        let evil_toml = "\
[package]
name = \"evil-worker\"
version = \"0.1.0\"
edition = \"2021\"

[dependencies]
etc = { path = \"../../../../../../etc\" }
";
        let evil_lock = "\
version = 4

[[package]]
name = \"evil-worker\"
version = \"0.1.0\"
dependencies = [\"etc\"]

[[package]]
name = \"etc\"
version = \"0.1.0\"
";
        root.publish(&cx, &Path::new("evil/Cargo.toml").expect("p"), Content::bytes(evil_toml.as_bytes()), Durable::No).expect("w");
        root.publish(&cx, &Path::new("evil/Cargo.lock").expect("p"), Content::bytes(evil_lock.as_bytes()), Durable::No).expect("w");
        root.publish(&cx, &Path::new("evil/src/main.rs").expect("p"), Content::bytes(b"fn main() {}\n"), Durable::No).expect("w");
        let erased = blaze_own::Erased::new(frame);
        let heap = blaze_own::testing::heap();
        let mut rows = Rows::new_in(frame);
        let mut laid = lay_with_manifest(
            &cx,
            &root,
            &FromMeta { swept_at_ns: 0 },
            &mut rows,
            blaze_toolchain::ToolchainId([0; 32]),
            heap,
            frame,
            erased.handle(),
            Some("evil/Cargo.toml"),
        )
        .expect("lay evil");
        let source = sweep::units_source(rows.rows.iter().map(|leaf| (rows.path(leaf), leaf)), frame);
        let parts = laid.parts.take().expect("parts");
        let lock = laid.lock.as_ref().expect("lock");
        let graph = crate::graph::Graph::new(parts, lock, source, desc(heap), desc(heap), false, heap, frame);
        let unheld = blaze_drive::unit_graph_task::Unheld { failed: &[], refused: &[] };
        match blaze_drive::unit_graph_task::run(
            graph.inputs(),
            lock.lock,
            NoRecords,
            blaze_fetch::pack::PackView::open_source_put,
            unheld,
            heap.alloc(),
        ) {
            Err(blaze_drive::unit_graph_task::UnitGraphTaskError::Resolve(
                blaze_unit_graph::UnitError::PathOutsideAnchor { package, dep, path },
            )) => {
                bstd::test::assert_eq!(package.as_str(), "evil-worker");
                bstd::test::assert_eq!(dep.as_str(), "etc");
                bstd::test::assert_eq!(path.as_str(), "../../../../../../etc");
            }
            Err(e) => panic!("expected PathOutsideAnchor for escaping path dep, got {e}"),
            Ok(_) => panic!("expected PathOutsideAnchor for escaping path dep, got Ok"),
        }
    }

    /// Rule 23 + prevent-by-construction test for `ActivePackagesGuard::enter_with_tests`:
    /// - `app` (`[[bin]] app`) depends on `dep_a` and has `[dev-dependencies] app_dev` (with `build.rs`).
    /// - `dep_a` has `[dev-dependencies] broken_dev` (with `build.rs`) and disabled optional
    ///   `opt_dep` (with `build.rs`).
    /// - `other` enables `dep_a/opt_dep`.
    ///
    /// Proves:
    /// 1. Non-test build (`enter_with_tests(&["app"], false)` + `Graph::new(..., false)`):
    ///    - `units::lay` scans 0 `MacroFile` rows for `app_dev` and `broken_dev`.
    ///    - Resolved `UnitGraph` plans 0 units and 0 `UnitKind::BuildScript` for `broken_dev`,
    ///      `opt_dep`, `app_dev`, and `other`.
    /// 2. Scoped test (`enter_with_tests(&["app"], true)` + `Graph::new(..., true)`):
    ///    - `units::lay` scans `app_dev/build.rs` while still scanning 0 rows for `broken_dev`.
    ///    - Resolved `UnitGraph` includes `app_dev` + its `BuildScript`, while STILL planning 0
    ///      units and 0 `BuildScript` for `broken_dev`, `opt_dep`, and `other`.
    /// 3. Rule 21 cache-key separation: `build -p app`, `test -p app`, and whole workspace produce
    ///    distinct `Graph::source` keys.
    #[test]
    fn non_test_package_scope_prunes_dev_and_disabled_opt_build_scripts() {
        const ROOT_TOML: &str = "\
[workspace]
members = [
    \"crates/app\",
    \"crates/dep_a\",
    \"crates/app_dev\",
    \"crates/broken_dev\",
    \"crates/opt_dep\",
    \"crates/other\",
]
resolver = \"2\"
";
        const APP_TOML: &str = "\
[package]
name = \"app\"
version = \"0.1.0\"
edition = \"2024\"

[[bin]]
name = \"app\"
path = \"src/main.rs\"

[dependencies]
dep_a = { path = \"../dep_a\" }

[dev-dependencies]
app_dev = { path = \"../app_dev\" }
";
        const DEP_A_TOML: &str = "\
[package]
name = \"dep_a\"
version = \"0.1.0\"
edition = \"2024\"

[dependencies]
opt_dep = { path = \"../opt_dep\", optional = true }

[dev-dependencies]
broken_dev = { path = \"../broken_dev\" }
";
        const APP_DEV_TOML: &str = "\
[package]
name = \"app_dev\"
version = \"0.1.0\"
edition = \"2024\"
build = \"build.rs\"
";
        const BROKEN_DEV_TOML: &str = "\
[package]
name = \"broken_dev\"
version = \"0.1.0\"
edition = \"2024\"
build = \"build.rs\"
";
        const OPT_DEP_TOML: &str = "\
[package]
name = \"opt_dep\"
version = \"0.1.0\"
edition = \"2024\"
build = \"build.rs\"
";
        const OTHER_TOML: &str = "\
[package]
name = \"other\"
version = \"0.1.0\"
edition = \"2024\"

[dependencies]
dep_a = { path = \"../dep_a\", features = [\"opt_dep\"] }
";

        struct NoRecords;
        impl<'a> blaze_unit_graph::Records<'a> for NoRecords {
            fn record(&mut self, _: &blaze_fetch::SourceId<'_>) -> Option<&'a [u8]> {
                None
            }
        }
        let desc = |heap: &'static blaze_own::Heap| blaze_unit_graph::TargetDesc {
            triple: blaze_unit_graph::Text::from_str_in("aarch64-apple-darwin", heap.alloc()),
            cfg: blaze_unit_graph::scratch(heap.alloc()),
        };

        let run_case = |selected: &[&str], include_tests: bool| {
            let io = Io::simulated(SimWorld::new(1503, Limits::USUAL));
            let cx = io.cx(BUDGET, TASK_FRAME).expect("root context");
            let frame = cx.frame();
            let root = io.need_fs().expect("files").open_dir(&cx, &Path::new("ws").expect("ws")).expect("open");
            let put = |path: &str, text: &str| {
                root.publish(&cx, &Path::new(path).expect("path"), Content::bytes(text.as_bytes()), Durable::No).expect("write");
            };
            put("Cargo.toml", ROOT_TOML);
            put("crates/app/Cargo.toml", APP_TOML);
            put("crates/app/src/main.rs", "fn main() { let _ = dep_a::v(); }\n");
            put("crates/dep_a/Cargo.toml", DEP_A_TOML);
            put("crates/dep_a/src/lib.rs", "pub fn v() -> u32 { 1 }\n");
            put("crates/app_dev/Cargo.toml", APP_DEV_TOML);
            put("crates/app_dev/build.rs", "fn main() {}\n");
            put("crates/app_dev/src/lib.rs", "pub fn helper() -> u32 { 2 }\n");
            put("crates/broken_dev/Cargo.toml", BROKEN_DEV_TOML);
            put("crates/broken_dev/build.rs", "fn main() { panic!(\"must never run\"); }\n");
            put("crates/broken_dev/src/lib.rs", "pub fn broken() {}\n");
            put("crates/opt_dep/Cargo.toml", OPT_DEP_TOML);
            put("crates/opt_dep/build.rs", "fn main() { panic!(\"must never run\"); }\n");
            put("crates/opt_dep/src/lib.rs", "pub fn opt() {}\n");
            put("crates/other/Cargo.toml", OTHER_TOML);
            put("crates/other/src/lib.rs", "pub fn o() -> u32 { dep_a::v() }\n");

            let heap = blaze_own::testing::heap();
            let erased = blaze_own::Erased::new(frame);
            let mut rows = Rows::new_in(frame);
            let _guard = ActivePackagesGuard::enter_with_tests(selected, include_tests, heap.shared());
            let mut laid = lay(&cx, &root, &FromMeta { swept_at_ns: 0 }, &mut rows, blaze_toolchain::ToolchainId([0; 32]), heap, frame, erased.handle()).expect("lay");
            let mut macro_files = std::vec::Vec::new();
            for leaf in rows.of(sweep::LeafKind::MacroFile) {
                macro_files.push(std::string::String::from(rows.path(leaf)));
            }
            let source = sweep::units_source(rows.rows.iter().map(|leaf| (rows.path(leaf), leaf)), frame);
            let parts = laid.parts.take().expect("parts");
            let lock = laid.lock.as_ref().expect("lock");
            let graph = crate::graph::Graph::new(parts, lock, source, desc(heap), desc(heap), include_tests, heap, frame);
            let unheld = blaze_drive::unit_graph_task::Unheld { failed: &[], refused: &[] };
            let made = match blaze_drive::unit_graph_task::run(
                graph.inputs(),
                lock.lock,
                NoRecords,
                blaze_fetch::pack::PackView::open_source_put,
                unheld,
                heap.alloc(),
            ) {
                Ok(blaze_drive::unit_graph_task::Entry::Made(made)) => made,
                Err(e) => panic!("expected Made unit graph: {e}"),
                Ok(_) => panic!("expected Made unit graph"),
            };
            let decoded = blaze_unit_graph::record::decode(made.record.as_slice(), heap.alloc()).expect("decode");
            let mut unit_names = std::vec::Vec::new();
            let mut script_names = std::vec::Vec::new();
            for u in decoded.graph.units.iter() {
                unit_names.push(std::string::String::from(u.name.as_str()));
                if matches!(u.kind, blaze_unit_graph::UnitKind::BuildScript) {
                    script_names.push(std::string::String::from(u.name.as_str()));
                }
            }
            (graph.source, macro_files, unit_names, script_names)
        };

        // 1. `blaze build -p app --bin app` (`include_tests = false`):
        let (build_key, build_macro_files, build_units, build_scripts) = run_case(&["app"], false);
        assert!(
            !build_macro_files.iter().any(|p| p.contains("app_dev") || p.contains("broken_dev")),
            "non-test -p app must scan 0 MacroFile rows for dev-deps, got: {build_macro_files:?}"
        );
        for forbidden in ["app_dev", "broken_dev", "opt_dep", "other"] {
            assert!(
                !build_units.iter().any(|u| u == forbidden),
                "build -p app must plan 0 units for `{forbidden}`, got: {build_units:?}"
            );
        }
        assert!(build_scripts.is_empty(), "build -p app must plan 0 build scripts, got: {build_scripts:?}");

        // 2. `blaze test -p app` (`include_tests = true`):
        let (test_key, test_macro_files, test_units, test_scripts) = run_case(&["app"], true);
        assert!(
            test_macro_files.iter().any(|p| p == "crates/app_dev/build.rs"),
            "test -p app must track app's own dev-dep build.rs, got: {test_macro_files:?}"
        );
        assert!(
            !test_macro_files.iter().any(|p| p.contains("broken_dev")),
            "test -p app must NOT scan dep_a's dev-dep build.rs, got: {test_macro_files:?}"
        );
        assert!(test_units.iter().any(|u| u == "app_dev"), "test -p app must include app_dev: {test_units:?}");
        assert_eq!(test_scripts, std::vec!["app_dev"], "test -p app must plan ONLY app_dev's build script");
        for forbidden in ["broken_dev", "opt_dep", "other"] {
            assert!(
                !test_units.iter().any(|u| u == forbidden),
                "test -p app must still plan 0 units for `{forbidden}`, got: {test_units:?}"
            );
        }

        // 3. Whole workspace (`selected = &[]`, `include_tests = true`) has a distinct key (Rule 21).
        let (whole_key, _, _, _) = run_case(&[], true);
        bstd::test::assert_ne!(build_key, test_key, "build -p app and test -p app must have distinct UnitGraph keys");
        bstd::test::assert_ne!(test_key, whole_key, "test -p app and whole workspace must have distinct UnitGraph keys");
        bstd::test::assert_ne!(build_key, whole_key, "build -p app and whole workspace must have distinct UnitGraph keys");
    }

    #[test]
    fn selected_package_bypasses_unrelated_registry_deps_and_unlocked_siblings() {
        const ROOT_TOML: &str = "\
[workspace]
resolver = \"2\"
members = [\"crates/leaf\", \"crates/core_lib\", \"crates/other\"]
";
        const LEAF_TOML: &str = "\
[package]
name = \"leaf\"
version = \"0.1.0\"
edition = \"2021\"

[dependencies]
core_lib = { path = \"../core_lib\" }
";
        const CORE_TOML: &str = "\
[package]
name = \"core_lib\"
version = \"0.1.0\"
edition = \"2021\"

[dev-dependencies]
ext = \"1.0.0\"
";
        const OTHER_TOML: &str = "\
[package]
name = \"other\"
version = \"0.1.0\"
edition = \"2021\"

[dependencies]
ext = \"1.0.0\"
";
        // Cargo.lock intentionally omits newly added `leaf`, while locking `core_lib`, `other`, and `ext`.
        const LOCK_TOML: &str = "\
version = 4

[[package]]
name = \"core_lib\"
version = \"0.1.0\"

[[package]]
name = \"ext\"
version = \"1.0.0\"
source = \"registry+https://github.com/rust-lang/crates.io-index\"
checksum = \"0000000000000000000000000000000000000000000000000000000000000000\"

[[package]]
name = \"other\"
version = \"0.1.0\"
dependencies = [
 \"ext\",
]
";
        let run_lay = |selected: &[&str]| {
            let io = Io::simulated(SimWorld::new(1504, Limits::USUAL));
            let cx = io.cx(BUDGET, TASK_FRAME).expect("root context");
            let frame = cx.frame();
            let root = io.need_fs().expect("files").open_dir(&cx, &Path::new("ws").expect("ws")).expect("open");
            let put = |path: &str, text: &str| {
                root.publish(&cx, &Path::new(path).expect("path"), Content::bytes(text.as_bytes()), Durable::No).expect("write");
            };
            put("Cargo.toml", ROOT_TOML);
            put("Cargo.lock", LOCK_TOML);
            put("crates/leaf/Cargo.toml", LEAF_TOML);
            put("crates/leaf/src/lib.rs", "pub fn f() -> u32 { core_lib::v() }\n");
            put("crates/core_lib/Cargo.toml", CORE_TOML);
            put("crates/core_lib/src/lib.rs", "pub fn v() -> u32 { 1 }\n");
            put("crates/other/Cargo.toml", OTHER_TOML);
            put("crates/other/src/lib.rs", "pub fn o() {}\n");

            let heap = blaze_own::testing::heap();
            let erased = blaze_own::Erased::new(frame);
            let mut rows = Rows::new_in(frame);
            let _guard = ActivePackagesGuard::enter_with_tests(selected, true, heap.shared());
            let laid = lay(&cx, &root, &FromMeta { swept_at_ns: 0 }, &mut rows, blaze_toolchain::ToolchainId([0; 32]), heap, frame, erased.handle()).expect("lay");
            let has_lock_unread = laid.root.findings.iter().any(|f| f.0 == crate::fetch::LOCK_UNREAD);
            let has_parts = laid.parts.is_some();
            let selected_count = laid.selected_members.as_ref().map(|v| v.len());
            let read_disk_lock = rows.rows.iter().any(|leaf| rows.path(leaf) == "Cargo.lock");
            (has_parts, has_lock_unread, selected_count, read_disk_lock)
        };

        // 1. `-p leaf`: pure workspace cone (core_lib's `ext` is dev-only and unreachable from leaf)
        // synthesizes members_lock without reading disk Cargo.lock, succeeds with 0 LOCK_UNREAD,
        // and records exactly the 2 selected manifests (`leaf` + `core_lib`).
        let (leaf_parts, leaf_unread, leaf_selected, leaf_read_lock) = run_lay(&["leaf"]);
        assert!(leaf_parts, "-p leaf must bind UnitGraph parts without needing disk Cargo.lock");
        assert!(!leaf_unread, "-p leaf must emit 0 LOCK_UNREAD findings");
        assert_eq!(leaf_selected, Some(2), "-p leaf selected_members must contain only leaf + core_lib");
        assert!(!leaf_read_lock, "-p leaf must not read disk Cargo.lock when its cone has no external deps");

        // 2. `-p other`: reaches external `ext`, reads Cargo.lock, and skips unlocked unreachable `leaf`.
        let (other_parts, other_unread, other_selected, other_read_lock) = run_lay(&["other"]);
        assert!(other_parts, "-p other must bind UnitGraph parts despite unlocked unreachable sibling `leaf`");
        assert!(!other_unread, "-p other must emit 0 LOCK_UNREAD findings");
        assert_eq!(other_selected, Some(1), "-p other selected_members must contain only `other`");
        assert!(other_read_lock, "-p other must read disk Cargo.lock for its external dep `ext`");

        // 3. Whole workspace (`selected = &[]`): still reports LOCK_UNREAD truthfully because `leaf` is unlocked.
        let (whole_parts, whole_unread, whole_selected, whole_read_lock) = run_lay(&[]);
        assert!(!whole_parts, "whole workspace must still refuse unlocked member `leaf`");
        assert!(whole_unread, "whole workspace must emit LOCK_UNREAD when a workspace member is absent from Cargo.lock");
        assert_eq!(whole_selected, None);
        assert!(whole_read_lock);
    }
}
