//! The `UnitGraph` task's work (blaze_drive::unit_graph_task; drive.md): one job a command, made when the layout and a lock were read this command.
//!
//! - **Its inputs** are known before the work: the lock's text, what the layout read (the
//!   units' source, which holds the members' manifests), the members' facts, the target's cfg
//!   from the pinned toolchain's manifest on the shelf (never a table here), and the ask. Their
//!   digest is the job's source, so a repeat stands on the graph's record and asks nothing.
//! - **Each entry** replays the resolution from the roots over the records of the `Fetch` jobs it
//!   was handed, MAPPED and read in place: a manifest is read before its dependencies are known,
//!   so the reach is fetched level by level, and a lock entry nothing reaches is never fetched
//!   nor reported. After parallel local verification, engine_units queues the level's remaining
//!   asks at once ([`Lockfile::want_ahead`]), so their fetches overlap.
//! - **A blaze-edition member's** `bstd` (or `blaze-std`) line is dropped here: the toolchain
//!   gives it (`blaze_unit_graph::implicit`), with `std`, `core` and `alloc`; none is fetched.
//! - **A `Fetch` that failed** this command leaves no graph record (an incomplete graph must never
//!   stand by its key), so the next command asks again; one refused for good is a record, and
//!   its package is unavailable in a graph that is kept.

use blaze_drive::unit_graph_task::{self, SessionEntry, UnitGraphInputs, UnitGraphSession, Unheld};
use blaze_drive::{Kind, Locate, Name, Part, Task, TaskFailure, Want, Why};
use blaze_fetch::SourceId;
use blaze_fetch::pack::PackView;
use blaze_ids::ContentId;
use blaze_manifest::layout;
use blaze_manifest::lock::{Lock, LockId, LockSource};
use blaze_own::{Alloc, Vec};
use blaze_unit_graph::{Ask, CfgAtom, NoResolver, OutsidePatch, Package, Records, Resolver, Scratch, TargetDesc};
use bstd::cx::Cx;
use bstd::mem::Frame;

use crate::CliError;
use crate::fetch::{FetchEnv, Lockfile};
use crate::work::{Did, Made, held_str};

const GRAPH_OUT_DOMAIN: &str = "blaze-cli unit graph out 1";

/// The finding number of a root's target the graph leaves out by its `required-features`
/// (blaze-unit-graph `LeftOut`): a note on the graph's record, counted as nothing (`Told`).
/// Its one argument is the whole sentence, naming the target and the features that are off.
pub(crate) const TARGET_SKIPPED: u16 = 46;

/// Native calling convention / ABI for a [`TargetTriple`].
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum TargetAbi {
    DarwinArm64,
    SysVArm64,
    SysVX86_64,
    Win64Arm64,
    Win64X86_64,
}

impl TargetAbi {
    /// Human-readable ABI identifier.
    pub(crate) const fn as_str(self) -> &'static str {
        match self {
            TargetAbi::DarwinArm64 => "darwin-arm64",
            TargetAbi::SysVArm64 => "sysv-arm64",
            TargetAbi::SysVX86_64 => "sysv-x86_64",
            TargetAbi::Win64Arm64 => "win64-arm64",
            TargetAbi::Win64X86_64 => "win64-x86_64",
        }
    }
}

/// Object / executable file format for a [`TargetTriple`].
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum ObjectFormat {
    MachO,
    Elf64,
    CoffPe32Plus,
}

impl ObjectFormat {
    /// Human-readable object format identifier.
    pub(crate) const fn as_str(self) -> &'static str {
        match self {
            ObjectFormat::MachO => "mach-o",
            ObjectFormat::Elf64 => "elf64",
            ObjectFormat::CoffPe32Plus => "coff-pe32+",
        }
    }
}

/// Runtime compilation target (`--target <TRIPLE>`), defaulting to [`TargetTriple::host`] when
/// omitted. Replaces compile-time `cfg!` hardcoding so every target triple, ABI, object format
/// (Mach-O / ELF64 / COFF-PE32+), and `cfg(target_arch / target_os)` set is selected purely from
/// this runtime value (Rule 30).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum TargetTriple {
    Aarch64AppleDarwin,
    Aarch64UnknownLinuxGnu,
    X86_64UnknownLinuxGnu,
    Aarch64PcWindowsMsvc,
    X86_64PcWindowsMsvc,
}

blaze_text::debug_variants!(TargetTriple {
    Aarch64AppleDarwin,
    Aarch64UnknownLinuxGnu,
    X86_64UnknownLinuxGnu,
    Aarch64PcWindowsMsvc,
    X86_64PcWindowsMsvc
});

impl TargetTriple {
    /// Every supported target triple in canonical order.
    pub(crate) const ALL: [TargetTriple; 5] = [
        TargetTriple::Aarch64AppleDarwin,
        TargetTriple::Aarch64UnknownLinuxGnu,
        TargetTriple::X86_64UnknownLinuxGnu,
        TargetTriple::Aarch64PcWindowsMsvc,
        TargetTriple::X86_64PcWindowsMsvc,
    ];

    /// The running host's target triple, or `None` on an unsupported host architecture/OS.
    pub(crate) const fn host() -> Option<TargetTriple> {
        if cfg!(all(target_arch = "aarch64", target_os = "macos")) {
            Some(TargetTriple::Aarch64AppleDarwin)
        } else if cfg!(all(target_arch = "aarch64", target_os = "linux")) {
            Some(TargetTriple::Aarch64UnknownLinuxGnu)
        } else if cfg!(all(target_arch = "x86_64", target_os = "linux")) {
            Some(TargetTriple::X86_64UnknownLinuxGnu)
        } else if cfg!(all(target_arch = "aarch64", target_os = "windows", target_env = "msvc")) {
            Some(TargetTriple::Aarch64PcWindowsMsvc)
        } else if cfg!(all(target_arch = "x86_64", target_os = "windows", target_env = "msvc")) {
            Some(TargetTriple::X86_64PcWindowsMsvc)
        } else {
            None
        }
    }

    /// Parses an exact canonical target triple string.
    pub(crate) fn parse(raw: &str) -> Option<TargetTriple> {
        TargetTriple::ALL.into_iter().find(|t| t.as_str() == raw)
    }

    /// Resolves an optional `--target <TRIPLE>` flag (`None` or `Some("native")` selects
    /// [`TargetTriple::host`]; any unknown triple is refused loudly, Rule 3).
    pub(crate) fn resolve(flag: Option<&str>) -> Result<TargetTriple, CliError> {
        match flag {
            None | Some("native") => match TargetTriple::host() {
                Some(t) => Ok(t),
                None => Err(CliError::Text {
                    what: "this build's machine has no default target triple; pass `--target <TRIPLE>`",
                }),
            },
            Some(raw) => match TargetTriple::parse(raw) {
                Some(t) => Ok(t),
                None => Err(CliError::Usage(
                    "unsupported `--target` triple (supported: aarch64-apple-darwin, aarch64-unknown-linux-gnu, x86_64-unknown-linux-gnu, aarch64-pc-windows-msvc, x86_64-pc-windows-msvc)",
                )),
            },
        }
    }

    /// Canonical LLVM/Rust target triple string.
    pub(crate) const fn as_str(self) -> &'static str {
        match self {
            TargetTriple::Aarch64AppleDarwin => "aarch64-apple-darwin",
            TargetTriple::Aarch64UnknownLinuxGnu => "aarch64-unknown-linux-gnu",
            TargetTriple::X86_64UnknownLinuxGnu => "x86_64-unknown-linux-gnu",
            TargetTriple::Aarch64PcWindowsMsvc => "aarch64-pc-windows-msvc",
            TargetTriple::X86_64PcWindowsMsvc => "x86_64-pc-windows-msvc",
        }
    }

    /// `cfg(target_arch = "...")` value for this target.
    pub(crate) const fn target_arch(self) -> &'static str {
        match self {
            TargetTriple::Aarch64AppleDarwin
            | TargetTriple::Aarch64UnknownLinuxGnu
            | TargetTriple::Aarch64PcWindowsMsvc => "aarch64",
            TargetTriple::X86_64UnknownLinuxGnu | TargetTriple::X86_64PcWindowsMsvc => "x86_64",
        }
    }

    /// `cfg(target_os = "...")` value for this target.
    pub(crate) const fn target_os(self) -> &'static str {
        match self {
            TargetTriple::Aarch64AppleDarwin => "macos",
            TargetTriple::Aarch64UnknownLinuxGnu | TargetTriple::X86_64UnknownLinuxGnu => "linux",
            TargetTriple::Aarch64PcWindowsMsvc | TargetTriple::X86_64PcWindowsMsvc => "windows",
        }
    }

    /// `cfg(target_env = "...")` value for this target.
    pub(crate) const fn target_env(self) -> &'static str {
        match self {
            TargetTriple::Aarch64AppleDarwin => "",
            TargetTriple::Aarch64UnknownLinuxGnu | TargetTriple::X86_64UnknownLinuxGnu => "gnu",
            TargetTriple::Aarch64PcWindowsMsvc | TargetTriple::X86_64PcWindowsMsvc => "msvc",
        }
    }

    /// `cfg(target_vendor = "...")` value for this target.
    pub(crate) const fn target_vendor(self) -> &'static str {
        match self {
            TargetTriple::Aarch64AppleDarwin => "apple",
            TargetTriple::Aarch64UnknownLinuxGnu | TargetTriple::X86_64UnknownLinuxGnu => "unknown",
            TargetTriple::Aarch64PcWindowsMsvc | TargetTriple::X86_64PcWindowsMsvc => "pc",
        }
    }

    /// `cfg(target_family = "...")` value for this target.
    pub(crate) const fn target_family(self) -> &'static str {
        match self {
            TargetTriple::Aarch64AppleDarwin
            | TargetTriple::Aarch64UnknownLinuxGnu
            | TargetTriple::X86_64UnknownLinuxGnu => "unix",
            TargetTriple::Aarch64PcWindowsMsvc | TargetTriple::X86_64PcWindowsMsvc => "windows",
        }
    }

    /// Native ABI for this target.
    pub(crate) const fn abi(self) -> TargetAbi {
        match self {
            TargetTriple::Aarch64AppleDarwin => TargetAbi::DarwinArm64,
            TargetTriple::Aarch64UnknownLinuxGnu => TargetAbi::SysVArm64,
            TargetTriple::X86_64UnknownLinuxGnu => TargetAbi::SysVX86_64,
            TargetTriple::Aarch64PcWindowsMsvc => TargetAbi::Win64Arm64,
            TargetTriple::X86_64PcWindowsMsvc => TargetAbi::Win64X86_64,
        }
    }

    /// Native object / executable format for this target.
    pub(crate) const fn object_format(self) -> ObjectFormat {
        match self {
            TargetTriple::Aarch64AppleDarwin => ObjectFormat::MachO,
            TargetTriple::Aarch64UnknownLinuxGnu | TargetTriple::X86_64UnknownLinuxGnu => {
                ObjectFormat::Elf64
            }
            TargetTriple::Aarch64PcWindowsMsvc | TargetTriple::X86_64PcWindowsMsvc => {
                ObjectFormat::CoffPe32Plus
            }
        }
    }

    /// Code-emitter [`blaze_emit::Isa`] for this target when supported by the native emitter
    /// (`None` for Windows x86-64 until its Win64 emitter path is wired in `build/`).
    pub(crate) const fn emit_isa(self) -> Option<blaze_emit::Isa> {
        match self {
            TargetTriple::Aarch64AppleDarwin => Some(blaze_emit::Isa {
                arch: blaze_emit::Arch::Arm64,
                lse: true,
                os: blaze_emit::Os::MacOs,
            }),
            TargetTriple::Aarch64UnknownLinuxGnu => Some(blaze_emit::Isa {
                arch: blaze_emit::Arch::Arm64,
                lse: true,
                os: blaze_emit::Os::Linux,
            }),
            TargetTriple::X86_64UnknownLinuxGnu => Some(blaze_emit::Isa {
                arch: blaze_emit::Arch::X86_64,
                lse: false,
                os: blaze_emit::Os::Linux,
            }),
            TargetTriple::Aarch64PcWindowsMsvc => Some(blaze_emit::Isa {
                arch: blaze_emit::Arch::Arm64,
                lse: false,
                os: blaze_emit::Os::Windows,
            }),
            TargetTriple::X86_64PcWindowsMsvc => None,
        }
    }

    /// Const equality comparison without `as` casts.
    pub(crate) const fn eq_const(self, other: TargetTriple) -> bool {
        matches!(
            (self, other),
            (TargetTriple::Aarch64AppleDarwin, TargetTriple::Aarch64AppleDarwin)
                | (TargetTriple::Aarch64UnknownLinuxGnu, TargetTriple::Aarch64UnknownLinuxGnu)
                | (TargetTriple::X86_64UnknownLinuxGnu, TargetTriple::X86_64UnknownLinuxGnu)
                | (TargetTriple::Aarch64PcWindowsMsvc, TargetTriple::Aarch64PcWindowsMsvc)
                | (TargetTriple::X86_64PcWindowsMsvc, TargetTriple::X86_64PcWindowsMsvc)
        )
    }

    /// Whether this target matches the running host machine.
    pub(crate) const fn is_host(self) -> bool {
        match TargetTriple::host() {
            Some(host) => self.eq_const(host),
            None => false,
        }
    }
}

/// Builds a [`TargetDesc`] purely from a runtime [`TargetTriple`], panic strategy cfg value,
/// and any extra `--cfg` / toolchain atoms — independent of the running host's `cfg!`.
pub(crate) fn target_desc_for<'a>(
    target: TargetTriple,
    panic_cfg: &str,
    extra_cfg: &[(&str, Option<&str>)],
    alloc: Alloc<'a>,
) -> TargetDesc<'a> {
    let mut cfg = Vec::with_capacity_in(extra_cfg.len().saturating_add(10), alloc);
    cfg.push(CfgAtom::pair("target_abi", "", alloc));
    cfg.push(CfgAtom::pair("target_arch", target.target_arch(), alloc));
    cfg.push(CfgAtom::pair("target_endian", "little", alloc));
    cfg.push(CfgAtom::pair("target_env", target.target_env(), alloc));
    cfg.push(CfgAtom::pair("target_family", target.target_family(), alloc));
    cfg.push(CfgAtom::pair("target_os", target.target_os(), alloc));
    cfg.push(CfgAtom::pair("target_pointer_width", "64", alloc));
    cfg.push(CfgAtom::pair("target_vendor", target.target_vendor(), alloc));
    cfg.push(CfgAtom::flag(target.target_family(), alloc));
    cfg.push(CfgAtom::pair(blaze_world::panic::CFG_KEY, panic_cfg, alloc));
    for &(name, value) in extra_cfg {
        cfg.push(match value {
            Some(v) => CfgAtom::pair(name, v, alloc),
            None => CfgAtom::flag(name, alloc),
        });
    }
    TargetDesc::new(target.as_str(), cfg, alloc)
}

/// This build's own host target triple string, derived from [`TargetTriple::host`].
pub(crate) const TRIPLE: &str = match TargetTriple::host() {
    Some(triple) => triple.as_str(),
    None => "",
};

/// Whether a member's dependency line names the toolchain's crate, which blaze gives with no
/// line: `bstd` (or the package `blaze-std`) in a blaze-edition member (toolchain.md, section
/// 4). The one home of the rule: the units' finding 9 and the graph's members both ask it.
pub fn toolchain_line(blaze_edition: bool, name: &str, package: &str) -> bool {
    blaze_edition && (name == "bstd" || package == "blaze-std")
}

/// Selected package reachability masks for scoping lockfile and external-dependency checks
/// when `-p` / `--package` narrows the command to a subset of workspace members.
#[derive(Clone, Copy)]
pub struct ScopeReach<'a> {
    pub members: &'a [bool],
    pub path_packages: &'a [bool],
    pub root_members: &'a [bool],
    pub include_root_dev: bool,
}

/// Whether any in-scope member or local path package names a dependency outside the checkout's
/// local packages and the toolchain (or shares a duplicate package name with any workspace
/// member/path package that requires a lockfile to disambiguate): with none, the lock is not read
/// and [`members_lock`] synthesizes the exact lock from the already-read manifests (units.rs `lay`).
/// When `scope` is `Some`, unrelated workspace members' registry/git deps or dev-deps never force
/// reading `Cargo.lock` for a pure-workspace leaf crate.
pub fn reaches_outside(units: &layout::Units<'_>, scope: Option<ScopeReach<'_>>) -> bool {
    if scope.is_none() && !units.outside_patches.is_empty() {
        return true;
    }
    let has_path_dir = |dir: &str| {
        units.members.iter().any(|m| m.dir.as_str() == dir)
            || units.path_packages.iter().any(|p| p.dir.as_str() == dir)
    };
    let dep_reaches_outside = |blaze: bool, dep: &layout::Dependency<'_>| {
        if toolchain_line(blaze, dep.name.as_str(), dep.package.as_str()) {
            return false;
        }
        match &dep.source {
            layout::Source::Member(_) => false,
            layout::Source::Path(dir) => !has_path_dir(dir.as_str()),
            layout::Source::Registry { .. } | layout::Source::Git { .. } | layout::Source::Outside(_) => true,
        }
    };
    for (idx, member) in units.members.iter().enumerate() {
        if scope.is_some_and(|s| !s.members.get(idx).copied().unwrap_or(false)) {
            continue;
        }
        let check_dev = scope.is_none_or(|s| s.include_root_dev && s.root_members.get(idx).copied().unwrap_or(false));
        let blaze = member.edition.blaze.is_some();
        if member
            .dependencies
            .iter()
            .filter(|dep| check_dev || dep.kind != layout::DepKind::Dev)
            .any(|dep| dep_reaches_outside(blaze, dep))
        {
            return true;
        }
    }
    for (idx, pkg) in units.path_packages.iter().enumerate() {
        if scope.is_some_and(|s| !s.path_packages.get(idx).copied().unwrap_or(false)) {
            continue;
        }
        let blaze = pkg.edition.blaze.is_some();
        if pkg
            .dependencies
            .iter()
            .filter(|dep| dep.kind != layout::DepKind::Dev)
            .any(|dep| dep_reaches_outside(blaze, dep))
        {
            return true;
        }
    }
    // Duplicate package names involving any in-scope package require Cargo.lock disambiguation
    // (because `members_lock` serializes every local package by name). Check each in-scope
    // package against all other local packages (`O(K * N)` instead of `O(N^2)` when scoped).
    let all_pkgs = units.members.iter().chain(units.path_packages.iter());
    for (i, a) in all_pkgs.clone().enumerate() {
        let a_in_scope = match scope {
            None => true,
            Some(s) if i < units.members.len() => s.members.get(i).copied().unwrap_or(false),
            Some(s) => s.path_packages.get(i - units.members.len()).copied().unwrap_or(false),
        };
        if !a_in_scope {
            continue;
        }
        let start = if scope.is_none() { i + 1 } else { 0 };
        for (j, b) in all_pkgs.clone().enumerate().skip(start) {
            if i != j && a.name.as_str() == b.name.as_str() {
                return true;
            }
        }
    }
    false
}

/// The lock a workspace that reaches nothing outside stands on: its members and local path
/// packages alone, each a path package with its local dependencies, in name order, as cargo
/// writes it. Made from the manifests (already the layout's reads), so no file is read: a stale
/// `Cargo.lock` beside such a workspace is never one, and the world (names.rs) is the toolchain's
/// crates and the local packages.
pub fn members_lock<'f>(units: &layout::Units<'_>, frame: &'f Frame) -> &'f [u8] {
    let total = units.members.len() + units.path_packages.len();
    let mut order: Vec<(bool, usize), &Frame> = Vec::with_capacity_in(total, frame);
    order.extend((0..units.members.len()).map(|i| (false, i)));
    order.extend((0..units.path_packages.len()).map(|i| (true, i)));
    let pkg_of = |is_path: bool, idx: usize| -> Option<&layout::Member<'_>> {
        if is_path { units.path_packages.get(idx) } else { units.members.get(idx) }
    };
    order.sort_unstable_by(|&(pa, a), &(pb, b)| {
        pkg_of(pa, a).map(|m| m.name.as_str()).cmp(&pkg_of(pb, b).map(|m| m.name.as_str()))
    });
    let mut text: Vec<u8, &'f Frame> = Vec::new_in(frame);
    text.extend_from_slice(b"version = 4\n");
    for &(is_path, at) in order.iter() {
        let Some(member) = pkg_of(is_path, at) else {
            continue;
        };
        text.extend_from_slice(b"\n[[package]]\nname = \"");
        text.extend_from_slice(member.name.as_str().as_bytes());
        text.extend_from_slice(b"\"\nversion = \"");
        text.extend_from_slice(member.version.as_ref().map_or("0.0.0", |v| v.as_str()).as_bytes());
        text.extend_from_slice(b"\"\n");
        let mut deps: Vec<&str, &Frame> = Vec::new_in(frame);
        for dep in member.dependencies.iter() {
            if is_path && dep.kind == layout::DepKind::Dev {
                continue;
            }
            match &dep.source {
                layout::Source::Member(index) => {
                    if let Some(m) = units.members.get(*index) {
                        deps.push(m.name.as_str());
                    }
                }
                layout::Source::Path(dir) => {
                    if let Some(target) = units
                        .path_packages
                        .iter()
                        .chain(units.members.iter())
                        .find(|p| p.dir.as_str() == dir.as_str())
                    {
                        deps.push(target.name.as_str());
                    }
                }
                layout::Source::Registry { .. } | layout::Source::Git { .. } | layout::Source::Outside(_) => {}
            }
        }
        deps.sort_unstable();
        deps.dedup();
        if !deps.is_empty() {
            text.extend_from_slice(b"dependencies = [\n");
            for dep in deps.iter() {
                text.extend_from_slice(b" \"");
                text.extend_from_slice(dep.as_bytes());
                text.extend_from_slice(b"\",\n");
            }
            text.extend_from_slice(b"]\n");
        }
    }
    text.into_bump_slice()
}

/// One checkout path package matched to its lock entry: a workspace member (`PathKind::Member`)
/// or a non-member path package (`PathKind::External`, from `[patch.*]` or excluded/transitive
/// path dependencies).
pub struct CheckoutDir {
    pub id: LockId,
    pub dir: blaze_unit_graph::Text<'static>,
    pub kind: blaze_world::PathKind,
}

/// The members (and non-member checkout path packages) as the layout read them, before the lock
/// is matched: each one's facts, its toolchain line dropped, and the workspace's resolver.
pub struct Members {
    packages: std::vec::Vec<Package<'static>, std::alloc::Global>,
    /// Each member's directory, anchor-relative (`""` for the root's own package), in
    /// `packages`' order: the names world reads each member's files under its own.
    dirs: Vec<blaze_unit_graph::Text<'static>, Alloc<'static>>,
    /// Non-member checkout path packages (`[patch.*]`, excluded/transitive path deps): each with
    /// its package facts, written version (if any), and checkout-relative directory.
    path_packages: Vec<(Package<'static>, Option<blaze_unit_graph::Text<'static>>, blaze_unit_graph::Text<'static>), Alloc<'static>>,
    /// Root `[patch.*]` entries whose `path` left the layout's anchor.
    outside_patches: Vec<OutsidePatch<'static>, Alloc<'static>>,
    resolver: Result<Resolver, NoResolver>,
    written: Option<std::string::String>,
}

impl Members {
    /// The facts of `units`' members and non-member path packages, on the process's `heap` (they
    /// live as long as the command).
    pub fn of(units: &layout::Units<'_>, heap: &'static blaze_own::Heap) -> Members {
        let mut packages = std::vec::Vec::with_capacity_in(units.members.len(), std::alloc::Global);
        let mut dirs = Vec::with_capacity_in(units.members.len(), heap.alloc());
        for member in units.members.iter() {
            let mut package = Package::from_member(member, heap.alloc());
            let blaze = member.edition.blaze.is_some();
            package.deps.retain(|dep| !toolchain_line(blaze, dep.key.as_str(), dep.package.as_str()));
            packages.push(package);
            dirs.push(blaze_unit_graph::Text::from_str_in(member.dir.as_str(), heap.alloc()));
        }
        let mut path_packages = Vec::with_capacity_in(units.path_packages.len(), heap.alloc());
        for pkg in units.path_packages.iter() {
            let mut package = Package::from_member(pkg, heap.alloc());
            let blaze = pkg.edition.blaze.is_some();
            package.deps.retain(|dep| !toolchain_line(blaze, dep.key.as_str(), dep.package.as_str()));
            let version = pkg.version.as_ref().map(|v| blaze_unit_graph::Text::from_str_in(v.as_str(), heap.alloc()));
            let dir = blaze_unit_graph::Text::from_str_in(pkg.dir.as_str(), heap.alloc());
            path_packages.push((package, version, dir));
        }
        let mut outside_patches = Vec::with_capacity_in(units.outside_patches.len(), heap.alloc());
        for patch in units.outside_patches.iter() {
            outside_patches.push(OutsidePatch::from_layout(patch, heap.alloc()));
        }
        let written = units.resolver.as_ref().map(|(text, _)| text.as_str());
        Members { packages, dirs, path_packages, outside_patches, resolver: Resolver::of(written, units.root_edition), written: written.map(std::string::String::from) }
    }

    /// Each member matched to its lock entry (a path entry of its name), and each non-member
    /// path package matched to its lock entry when the lock holds one (an unused `[patch]` entry
    /// is absent from `Cargo.lock` and skipped). When `reachable_members` is `Some`, an
    /// unreachable workspace member absent from `Cargo.lock` (`(None, None)`) is skipped instead
    /// of failing lock binding for the active `-p` / `--package` selection; every in-scope member
    /// (and any ambiguous duplicate entry) must still match uniquely.
    pub fn locked(self, lock: &Lock<'_>, reachable_members: Option<&[bool]>) -> Result<Parts, Unlocked> {
        let resolver = self.resolver.map_err(|NoResolver| Unlocked::Resolver { written: self.written.unwrap_or_default() })?;
        let alloc = *self.dirs.allocator();
        let mut members = std::vec::Vec::with_capacity_in(self.packages.len(), std::alloc::Global);
        let mut path_packages = Vec::with_capacity_in(self.path_packages.len(), alloc);
        // On the allocator the members' directories were made on (`Members::of`'s heap).
        let mut dirs = Vec::with_capacity_in(self.packages.len() + self.path_packages.len(), alloc);
        let mut used = with alloc = alloc {
            crate::guarded::Scratch::with_capacity(self.packages.len() + self.path_packages.len())
        };
        for (idx, (package, dir)) in self.packages.into_iter().zip(self.dirs).enumerate() {
            let mut ids = lock.named(package.name.as_str()).filter(|id| matches!(lock.package(*id).source, LockSource::Path));
            let found = (ids.next(), ids.next());
            drop(ids);
            match found {
                (Some(id), None) => {
                    with alloc = alloc { used.push(id); }
                    members.push((id, package));
                    dirs.push(CheckoutDir { id, dir, kind: blaze_world::PathKind::Member });
                }
                (None, None) if reachable_members.is_some_and(|mask| !mask.get(idx).copied().unwrap_or(false)) => {}
                _ => return Err(Unlocked::Member { name: std::string::String::from(package.name.as_str()) }),
            }
        }
        for (package, version, dir) in self.path_packages {
            let mut matched = None;
            let mut count = 0usize;
            for id in lock.named(package.name.as_str()).filter(|id| matches!(lock.package(*id).source, LockSource::Path)) {
                if !used.contains(&id) {
                    matched = Some(id);
                    count += 1;
                }
            }
            if count > 1 {
                let want = version.as_deref().unwrap_or("0.0.0");
                matched = None;
                count = 0;
                let mut buf = blaze_unit_graph::Text::new_in(alloc);
                for id in lock.named(package.name.as_str()).filter(|id| matches!(lock.package(*id).source, LockSource::Path)) {
                    if used.contains(&id) {
                        continue;
                    }
                    buf.clear();
                    let _ = core::fmt::Write::write_fmt(&mut buf, format_args!("{}", lock.package(id).version));
                    if buf.as_str() == want {
                        matched = Some(id);
                        count += 1;
                    }
                }
            }
            if let (Some(id), 1) = (matched, count) {
                with alloc = alloc { used.push(id); }
                path_packages.push((id, package));
                dirs.push(CheckoutDir { id, dir, kind: blaze_world::PathKind::External });
            }
        }
        Ok(Parts { members, path_packages, outside_patches: self.outside_patches, dirs, resolver })
    }
}

/// Why the graph has no job this command: a finding on the root manifest (`LOCK_UNREAD`).
#[derive(Debug)]
pub enum Unlocked {
    /// The workspace's `resolver` is none cargo knows.
    Resolver { written: std::string::String },
    /// A member with no path entry of its name in `Cargo.lock`, or more than one.
    Member { name: std::string::String },
}

impl core::fmt::Display for Unlocked {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Unlocked::Resolver { written } => write!(f, "`resolver = \"{written}\"` is no resolver cargo knows (1, 2 or 3)"),
            Unlocked::Member { name } => write!(f, "the member `{name}` has no one path entry in Cargo.lock: run `cargo update -w` to write it"),
        }
    }
}

/// The members (and matched non-member checkout path packages) matched to the lock, with the
/// resolver.
pub struct Parts {
    members: std::vec::Vec<(LockId, Package<'static>), std::alloc::Global>,
    path_packages: Vec<(LockId, Package<'static>), Alloc<'static>>,
    outside_patches: Vec<OutsidePatch<'static>, Alloc<'static>>,
    /// Each checkout path package's lock entry, directory (anchor-relative), and kind
    /// (workspace member or external path package).
    dirs: Vec<CheckoutDir, Alloc<'static>>,
    resolver: Resolver,
}

impl Parts {
    /// Each checkout path package's lock entry, directory (anchor-relative), and kind.
    pub fn member_dirs(&self) -> &[CheckoutDir] {
        &self.dirs
    }
}

/// The job's inputs and what its entries mapped, for the command.
pub struct Graph<'f> {
    /// The job's source (`unit_graph_task::source`), handed in `Start`.
    pub source: ContentId,
    inputs: UnitGraphInputs<'f, 'static>,
    /// The records mapped so far, by key, sorted: a re-entry or `names::world_with_mapped` maps
    /// nothing again.
    mapped: Vec<(ContentId, &'static [u8]), &'f Frame>,
    /// Each checkout path package's lock entry, directory (anchor-relative), and kind: where
    /// the names world reads that package's files ([`Graph::member_dirs`]).
    dirs: Vec<CheckoutDir, Alloc<'static>>,
    /// The rustflags blaze does not apply, said on the graph's record ([`RUSTFLAGS_NOT_APPLIED`]).
    told: Option<&'f str>,
}

impl<'f> Graph<'f> {
    /// [`Graph::new`] for the targets [`target_of`] made: what of their rustflags blaze does not
    /// apply is said on the graph's record, never dropped (rule 3). Under no `--target` the host
    /// takes the target's flags, so the target's are said.
    #[expect(clippy::too_many_arguments, reason = "graph task constructor taking target and host descriptions")]
    pub fn of(
        parts: Parts,
        lockfile: &Lockfile<'f>,
        workspace_read: ContentId,
        target: Targeted,
        host: Targeted,
        tests: bool,
        heap: &'static blaze_own::Heap,
        frame: &'f Frame,
    ) -> Graph<'f> {
        let told = RustflagsTold(&target.flags);
        let told = told.any().then(|| held_str(bstd::mem::format_in!(frame, "{told}").as_str(), frame));
        let mut graph = Graph::new(parts, lockfile, workspace_read, target.desc, host.desc, tests, heap, frame);
        graph.told = told;
        graph
    }

    /// The job of `parts` over `lockfile`, for `target` and, for the host's units (build
    /// scripts), `host` (both from [`target_of`], each asked for its unit's kind);
    /// `workspace_read` is the units' source.
    #[expect(clippy::too_many_arguments, reason = "graph task constructor taking target and host descriptions")]
    pub fn new(
        parts: Parts,
        lockfile: &Lockfile<'f>,
        workspace_read: ContentId,
        target: TargetDesc<'static>,
        host: TargetDesc<'static>,
        tests: bool,
        heap: &'static blaze_own::Heap,
        frame: &'f Frame,
    ) -> Graph<'f> {
        let selected = crate::units::active_packages(frame);
        let restrict = !selected.is_empty()
            && crate::units::all_selectors_simple(&selected)
            && selected.iter().all(|sel| {
                parts.members.iter().any(|(_, pkg)| crate::units::package_selector_matches(sel, pkg.name.as_str()))
            });
        // Keep canonical member order so selector order cannot affect Ask::roots or UnitGraph keys.
        let roots = parts.members.iter().filter_map(|(id, pkg)| {
            (!restrict || selected.iter().any(|sel| crate::units::package_selector_matches(sel, pkg.name.as_str())))
                .then_some(*id)
        });
        let ask = with alloc = heap.alloc() {
            Ask {
                roots: blaze_unit_graph::Scratch::from_iter(roots),
                features: blaze_unit_graph::Scratch::from_iter([]),
                all_features: false,
                no_default_features: false,
                tests,
            }
        };
        let members: &'f [(LockId, Package<'static>)] = std::boxed::Box::leak(std::boxed::Box::new_in(parts.members, frame));
        let path_packages: &'f [(LockId, Package<'static>)] = blaze_own::Box::into_bump_ref(blaze_own::Box::new_in(parts.path_packages, frame));
        let outside_patches: &'f [OutsidePatch<'static>] = blaze_own::Box::into_bump_ref(blaze_own::Box::new_in(parts.outside_patches, frame));
        let target: &'f TargetDesc<'static> = std::boxed::Box::leak(std::boxed::Box::new_in(target, frame));
        let host: &'f TargetDesc<'static> = std::boxed::Box::leak(std::boxed::Box::new_in(host, frame));
        let ask: &'f Ask<'static> = std::boxed::Box::leak(std::boxed::Box::new_in(ask, frame));
        let inputs = UnitGraphInputs { lock: lockfile.text, workspace_read, members, path_packages, outside_patches, resolver: parts.resolver, target, host, ask };
        Graph { source: unit_graph_task::source(&inputs), inputs, mapped: Vec::new_in(frame), dirs: parts.dirs, told: None }
    }

    /// Each checkout path package's lock entry, directory (anchor-relative), and kind.
    pub fn member_dirs(&self) -> &[CheckoutDir] {
        &self.dirs
    }

    /// The task's inputs for creating a stateful [`UnitGraphSession`].
    pub(crate) fn inputs_ref(&self) -> &UnitGraphInputs<'f, 'static> {
        &self.inputs
    }

    /// The fetched source records mapped so far during discovery, sorted by key.
    pub(crate) fn mapped_slice(&self) -> &[(ContentId, &'static [u8])] {
        &self.mapped
    }

    /// Stores an already-mapped fetched source record in `self.mapped` so both discovery and
    /// world construction share one `mmap`.
    pub(crate) fn record_mapped(&mut self, key: ContentId, mapping: blaze_core::Mapping, heap: Alloc<'static>) -> &'static [u8] {
        match self.mapped.binary_search_by(|(held, _)| held.cmp(&key)) {
            Ok(at) => match self.mapped.get(at) {
                Some(&(_, bytes)) => bytes,
                None => &[],
            },
            Err(at) => {
                let bytes = crate::fetch::hold_mapping(mapping, heap);
                self.mapped.insert_shift(at, (key, bytes));
                bytes
            }
        }
    }

    #[cfg(test)]
    pub(crate) fn inputs(&self) -> &UnitGraphInputs<'f, 'static> {
        &self.inputs
    }

    /// The graph source is the standing proof's graph half. It is derived from the lock bytes,
    /// layout reads, target and host cfg, and the request ask by `unit_graph_task::source`.
    pub(crate) fn plan_source(&self) -> ContentId {
        self.source
    }
}

/// The finding number of the rustflags blaze does not apply (blaze-manifest rustflags.rs
/// `Chosen::not_applied`): a note on the graph's record, counted as nothing (`Told`). Its one
/// argument is the whole sentence: the flags and the source they came from.
pub(crate) const RUSTFLAGS_NOT_APPLIED: u16 = 47;

/// The checkout's cargo config, as cargo names it: `.cargo/config` is read over
/// `.cargo/config.toml` when both are there.
const CARGO_CONFIG: [&str; 2] = [".cargo/config", ".cargo/config.toml"];

/// A unit's target with the rustflags cargo gives it ([`target_of`]): its description, whose cfg
/// holds the flags' `--cfg`s (so its key moves with them, rule 21), and what was chosen.
pub struct Targeted {
    pub desc: TargetDesc<'static>,
    pub flags: blaze_manifest::rustflags::Chosen<'static>,
}

/// The `rustflags` of the checkout's cargo config (blaze-manifest rustflags.rs), each file read
/// a row of the layout (`rows`: the units' source, so an edit to one, or one made or removed,
/// lays the graph again): the config file cargo reads ([`CARGO_CONFIG`]) at `workspace_dir` (and
/// falling back to the anchor root when `workspace_dir` is nested beneath it), and its `include`s
/// (relative to its `.cargo/`, merged under it in order; an absent one that is not `optional` is
/// refused). Not read yet, and so not applied: the config files of folders above the anchor and
/// `$CARGO_HOME/config.toml`.
pub fn rustflags_config(
    cx: &Cx,
    root: &bstd::fs::Dir<bstd::fs::ReadWrite>,
    workspace_dir: &str,
    stamps: &impl crate::sweep::Stamps,
    rows: &mut crate::sweep::Rows<'_>,
    heap: &'static blaze_own::Heap,
    frame: &Frame,
) -> Result<blaze_manifest::rustflags::RustflagsConfig<'static>, CliError> {
    use blaze_manifest::rustflags::{RustflagsConfig, RustflagsError};
    // Kept for the command (the graph's inputs are made from it): on the process's heap.
    let alloc = heap.alloc();
    let refused = |why: &dyn core::fmt::Display| CliError::Program(crate::ManifestRefused::of(why, frame));
    let mut config = RustflagsConfig::new(alloc);
    let mut found: Option<(&str, &str)> = None;
    let mut text = bstd::mem::Bytes::new_in(frame, "a cargo config file");
    if !workspace_dir.is_empty() {
        for path in CARGO_CONFIG {
            let candidate = bstd::mem::format_in!(frame, "{workspace_dir}/{path}");
            let candidate = candidate.into_bump_str();
            if crate::sweep::read_manifest(cx, root, stamps, candidate, rows, &mut text)? {
                let cargo_dir = bstd::mem::format_in!(frame, "{workspace_dir}/.cargo").into_bump_str();
                found = Some((candidate, cargo_dir));
                break;
            }
        }
    }
    if found.is_none() {
        for path in CARGO_CONFIG {
            if crate::sweep::read_manifest(cx, root, stamps, path, rows, &mut text)? {
                found = Some((path, ".cargo"));
                break;
            }
        }
    }
    let Some((file, cargo_dir)) = found else { return Ok(config) };
    let text = core::str::from_utf8(text.as_slice()).map_err(|_| refused(&format_args!("{file}: not UTF-8")))?;
    for include in RustflagsConfig::includes(file, text, alloc).map_err(|error| refused(&error))?.iter() {
        let path = include.path.as_str();
        if path.starts_with('/') || path.split('/').any(|part| part == "..") {
            return Err(refused(&format_args!("{file}: its `include` of `{path}` leaves `{cargo_dir}/`, which blaze does not read")));
        }
        let joined = bstd::mem::format_in!(frame, "{cargo_dir}/{path}");
        let mut included = bstd::mem::Bytes::new_in(frame, "an included cargo config file");
        if !crate::sweep::read_manifest(cx, root, stamps, joined.as_str(), rows, &mut included)? {
            match include.optional {
                true => continue,
                false => return Err(refused(&RustflagsError::IncludeMissing { file: blaze_own::String::from_str_in(file, alloc), path: blaze_own::String::from_str_in(path, alloc) })),
            }
        }
        let included = core::str::from_utf8(included.as_slice()).map_err(|_| refused(&format_args!("{}: not UTF-8", joined.as_str())))?;
        if !RustflagsConfig::includes(joined.as_str(), included, alloc).map_err(|error| refused(&error))?.is_empty() {
            return Err(refused(&RustflagsError::NestedInclude { file: blaze_own::String::from_str_in(joined.as_str(), alloc) }));
        }
        config.read(joined.as_str(), included).map_err(|error| refused(&error))?;
    }
    config.read(file, text).map_err(|error| refused(&error))?;
    Ok(config)
}

/// This build's host target as the pinned toolchain states it, for a unit of `kind`, with the
/// rustflags cargo gives that unit (no `--target`). Delegates to [`target_of_for`].
pub fn target_of(
    cx: &Cx, env: &crate::fetch::FetchEnv<'_>, config: &blaze_manifest::rustflags::RustflagsConfig<'_>, program: blaze_manifest::layout::panic::ProfilePanic, kind: &blaze_unit_graph::UnitKind<'_>, frame: &Frame,
) -> Result<Targeted, CliError> {
    let Some(host) = TargetTriple::host() else {
        return Err(CliError::Text { what: "this build's machine has no target triple the toolchain is cut for" });
    };
    target_of_for(cx, env, config, program, kind, host, false, frame)
}

/// Target `target` as the pinned toolchain states it, for a unit of `kind`, with the rustflags
/// cargo gives that unit (`target_given` reflects whether `--target <TRIPLE>` was passed).
/// The toolchain's cfg atoms are read from its manifest on the shelf under `env.home`; the unit's
/// `cfg(panic)` is derived from `program` by `blaze_world::panic::unit_panic` in place of the
/// toolchain list's atom; and each `--cfg` of the rustflags is added to the unit's cfg.
#[expect(clippy::too_many_arguments, reason = "target resolution taking capabilities, config, panic profile, unit kind, runtime target triple, and frame")]
pub(crate) fn target_of_for(
    cx: &Cx,
    env: &crate::fetch::FetchEnv<'_>,
    config: &blaze_manifest::rustflags::RustflagsConfig<'_>,
    program: blaze_manifest::layout::panic::ProfilePanic,
    kind: &blaze_unit_graph::UnitKind<'_>,
    target: TargetTriple,
    target_given: bool,
    frame: &Frame,
) -> Result<Targeted, CliError> {
    let triple = target.as_str();
    let Some(home_root) = env.home_root() else {
        return Err(CliError::Text { what: "`BLAZE_HOME` and `HOME` are not set: the toolchain's shelf, which states the target's cfg, cannot be found" });
    };
    let mut shelf = crate::toolchain::HomeShelf::open_ensured(cx, env, home_root, frame).map_err(CliError::Shelf)?;
    let id = env.toolchain;
    let manifest = blaze_toolchain::shelf::open_manifest(&mut shelf, id).map_err(CliError::Toolchain)?;
    let view = blaze_toolchain::ToolchainView::open(manifest.as_ref(), id)
        .map_err(|_| CliError::Text { what: "the pinned toolchain's manifest is refused by its reader" })?;
    let refused = |why: &dyn core::fmt::Display| CliError::Program(crate::ManifestRefused::of(why, frame));
    let cuts = blaze_world::panic::Cuts::read(view, triple).map_err(|e| refused(&e))?;
    let panic = blaze_world::panic::unit_panic(program, blaze_world::Side::Target, kind, &cuts).map_err(|e| refused(&e))?;
    let atoms = view.cfg(triple).ok_or_else(|| CliError::Text { what: "the pinned toolchain was not cut for the requested target triple" })?;
    let mut listed = Vec::new_in(frame);
    listed.extend(atoms);
    // What `rustc --print cfg` says for the target, which cargo matches `target.'cfg(..)'` against.
    let unit = blaze_manifest::rustflags::Unit {
        target_given,
        host_unit: matches!(kind, blaze_unit_graph::UnitKind::BuildScript | blaze_unit_graph::UnitKind::ProcMacro),
    };
    // Kept for the command (the graph's inputs): on the process's heap.
    let heap = env.heap.alloc();
    let flags = blaze_manifest::rustflags::choose(config, env.rustflags, triple, &listed, unit, heap).map_err(|error| refused(&error))?;
    let panic_cfg = blaze_world::panic::cfg_value(panic);
    // Use `target_desc_for` as the canonical runtime target cfg builder whenever `--target` is
    // active or the toolchain manifest's `target_os` agrees with `target` (preserving synthetic
    // fixture shelves in tests that hardcode `SHELF_CFG` with a different OS on host runs).
    let manifest_os_matches = !listed.iter().any(|&(name, val)| name == "target_os" && val != Some(target.target_os()));
    let desc = if target_given || manifest_os_matches {
        let mut extra: Vec<(&str, Option<&str>), &Frame> = Vec::with_capacity_in(listed.len().saturating_add(flags.cfg.len()), frame);
        for &(name, value) in listed.iter() {
            if name == blaze_world::panic::CFG_KEY {
                continue;
            }
            extra.push((name, value));
        }
        for (name, value) in flags.cfg.iter() {
            extra.push((name.as_str(), value.as_deref()));
        }
        target_desc_for(target, panic_cfg, extra.as_slice(), heap)
    } else {
        let mut cfg = Vec::new_in(heap);
        for &(name, value) in listed.iter() {
            if name == blaze_world::panic::CFG_KEY {
                continue;
            }
            cfg.push(match value {
                Some(value) => CfgAtom::pair(name, value, heap),
                None => CfgAtom::flag(name, heap),
            });
        }
        cfg.push(CfgAtom::pair(blaze_world::panic::CFG_KEY, panic_cfg, heap));
        for (name, value) in flags.cfg.iter() {
            cfg.push(match value {
                Some(value) => CfgAtom::pair(name.as_str(), value.as_str(), heap),
                None => CfgAtom::flag(name.as_str(), heap),
            });
        }
        TargetDesc::new(triple, cfg, heap)
    };
    Ok(Targeted { desc, flags })
}

/// The note of the rustflags a unit takes that blaze does not apply ([`RUSTFLAGS_NOT_APPLIED`]),
/// and of `target.'cfg(..)'` tables that did not settle in cargo's two turns.
struct RustflagsTold<'c, 'a>(&'c blaze_manifest::rustflags::Chosen<'a>);

impl RustflagsTold<'_, '_> {
    /// Whether there is anything to say.
    fn any(&self) -> bool {
        !self.0.not_applied.is_empty() || !self.0.settled
    }
}

impl core::fmt::Display for RustflagsTold<'_, '_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let flags = self.0;
        if !flags.not_applied.is_empty() {
            write!(f, "the rustflags of {} hold {} flag(s) blaze does not apply:", flags.from, flags.not_applied.len())?;
            for flag in flags.not_applied.iter() {
                write!(f, " `{}`", flag.as_str())?;
            }
            write!(f, "; their {} `--cfg`(s) are in every unit's cfg", flags.cfg.len())?;
        }
        if !flags.settled {
            let after = if flags.not_applied.is_empty() { "" } else { "; " };
            write!(f, "{after}the `target.'cfg(..)'` rustflags tables did not settle in cargo's two turns (cargo warns the same): the second turn's flags are taken")?;
        }
        Ok(())
    }
}

/// Why graph.rs drops an error on purpose ([`bstd::error::ignored`]).
#[derive(Clone, Copy)]
enum Ignore {
    /// A later source record that could not be mapped, after the first was kept ([`Mapped`]).
    AfterFirstUnmapped,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::AfterFirstUnmapped => "after-first-unmapped: the first source record the store could not map is the task's error, returned once the graph is resolved; a later one comes after the task is already refused",
        }
    }
}

/// The records of the `Fetch` jobs the task was handed, mapped from `<home>/.blaze/sources/` once a
/// command and read in place (never read whole).
struct Mapped<'s, 'f> {
    /// The subjects of the handed `Fetch` jobs that hold their sources, sorted.
    handed: &'s [ContentId],
    mapped: &'s mut Vec<(ContentId, &'static [u8]), &'f Frame>,
    /// Maps one record from the sources store (fetch.rs `Lockfile::map_source`).
    map: &'s mut dyn FnMut(&ContentId) -> Result<blaze_core::Mapping, CliError>,
    heap: Alloc<'static>,
    /// The first record that could not be mapped: the store's fault.
    error: &'s mut Option<CliError>,
}

impl Records<'static> for Mapped<'_, '_> {
    fn record(&mut self, source: &SourceId<'_>) -> Option<&'static [u8]> {
        let key = source.key();
        self.handed.binary_search(&key).ok()?;
        let at = match self.mapped.binary_search_by(|(held, _)| held.cmp(&key)) {
            Ok(at) => return Some(self.mapped[at].1),
            Err(at) => at,
        };
        match (self.map)(&key) {
            Ok(mapping) => {
                // Kept for the command: the bytes are read in place by every later entry and by
                // `names::world_with_mapped` without a second `mmap`.
                let bytes = crate::fetch::hold_mapping(mapping, self.heap);
                self.mapped.insert_shift(at, (key, bytes));
                Some(bytes)
            }
            // The first unmapped record is kept; a later one ends by name.
            Err(error) => {
                match *self.error {
                    None => *self.error = Some(error),
                    Some(_) => bstd::error::ignored(error, Ignore::AfterFirstUnmapped),
                }
                None
            }
        }
    }
}

/// One entry of the `UnitGraph` task (stateless entry point: allocates transient state in a
/// scratch frame rather than the global heap).
pub(crate) fn run<'f, 'b>(cx: &Cx, lockfile: &mut Lockfile<'f>, graph: &mut Graph<'f>, task: &Task<'_>, env: &FetchEnv<'_>, _frame: &'f Frame, held: &'b Frame) -> Result<Did<'b>, CliError> {
    let scratch = Frame::new(bstd::mem::Tag::Other).map_err(|_| CliError::Text { what: "a scratch frame for the dependency graph could not be reserved" })?;
    let erased = blaze_own::Erased::new(&scratch);
    let scratch_alloc = erased.handle();
    let mut session = match UnitGraphSession::new(&graph.inputs, lockfile.lock, PackView::open_source_put, scratch_alloc) {
        Ok(session) => session,
        Err(error) => {
            let words = bstd::mem::format_in!(held, "the dependency graph: {error}");
            return Ok(Did::FailedSaying(TaskFailure { name: task.name, why: Why::Refused { what: "the dependency graph could not be resolved", rule: "unit_graph_task" } }, held_str(words.as_str(), held)));
        }
    };
    run_session(cx, lockfile, graph, &mut session, task, env, held, scratch_alloc)
}

/// Advances an existing stateful [`UnitGraphSession`] by one discovery wave, keeping parsed
/// manifests and git layouts alive across `Need` waves in `scratch_alloc`.
#[expect(clippy::too_many_arguments, reason = "wave driver edge taking session, handles, and allocators")]
pub(crate) fn run_session<'s, 'f: 's, 'b>(
    cx: &Cx,
    lockfile: &mut Lockfile<'f>,
    graph: &mut Graph<'f>,
    session: &mut UnitGraphSession<'s, 'static, 's>,
    task: &Task<'_>,
    env: &FetchEnv<'_>,
    held: &'b Frame,
    scratch_alloc: Alloc<'s>,
) -> Result<Did<'b>, CliError> {
    let _cx = cx.span("unit graph: one level of the dependencies");
    let name = task.name;
    // A `Fetch` record holds its sources when its out is its subject (fetch_task::made); one
    // refused for good says so with another out.
    let mut handed = Vec::new_in(held);
    let mut refused = Vec::new_in(held);
    for input in task.inputs.iter().filter(|input| input.name.kind == Kind::Fetch) {
        match input.out == input.name.subject {
            true => handed.push(input.name.subject),
            false => refused.push(input.name.subject),
        }
    }
    handed.sort_unstable();
    refused.sort_unstable();
    let mut failed = Vec::new_in(held);
    failed.extend(task.failed.iter().filter(|need| need.kind == Kind::Fetch).map(|need| need.subject));
    failed.sort_unstable();
    // The machine's sources store beneath the home (fetch.rs `SOURCES`), where every `Fetch`
    // task wrote its unit's record: never the checkout. Mapped through the fetch's own
    // directory (fetch.rs `Lockfile::map_source`).
    let mut map = |key: &ContentId| lockfile.map_source(cx, env, key);
    let mut unmapped = None;
    let mut records = Mapped { handed: &handed, mapped: &mut graph.mapped, map: &mut map, heap: env.heap.alloc(), error: &mut unmapped };
    let unheld = Unheld { failed: &failed, refused: &refused };
    let entry = session.step_encoded(&mut records, unheld, env.heap.alloc());
    if let Some(error) = unmapped {
        let words = bstd::mem::format_in!(held, "a fetched source record could not be mapped: {error}");
        bstd::error::ignored(error, crate::Ignore::ReturnedAsText);
        return Ok(Did::Hole(
            TaskFailure { name, why: Why::Refused { what: "the dependency graph: a source record could not be mapped (the store's fault); the next command asks again", rule: "graph.rs" } },
            held_str(words.as_str(), held),
        ));
    }
    match entry {
        Ok(SessionEntry::Need(subjects)) => {
            let mut wants = Vec::with_capacity_in(subjects.len(), held);
            for subject in subjects.iter() {
                let fetch = Name::new(Kind::Fetch, *subject);
                wants.push(Want { name: fetch, home: fetch });
            }
            Ok(Did::Need(wants))
        }
        Ok(SessionEntry::NotFetched { count }) => {
            let words = bstd::mem::format_in!(held, "the dependency graph is not kept: {count} of the packages it reaches were not fetched this command; the next command asks again");
            Ok(Did::Hole(TaskFailure { name, why: Why::Refused { what: "the dependency graph: sources not fetched", rule: "unit_graph_task" } }, held_str(words.as_str(), held)))
        }
        Ok(SessionEntry::Made(made)) => {
            let mut record = Made::new_in(name, held);
            hand_graph(&mut record, made.record)?;
            record.out = ContentId::of(GRAPH_OUT_DOMAIN, record.payload_bytes()?);
            // One `MacroModule` part per proc-macro crate (macros.rs): the module lookups.
            match crate::macros::parts(graph.source, record.payload_bytes()?, scratch_alloc) {
                Ok(parts) => record.parts.extend(parts.iter().map(|(name, source)| Part { name: *name, locate: Locate::Source(*source), place: 0 })),
                Err(refused) => {
                    let words = bstd::mem::format_in!(held, "the dependency graph's own record does not decode at byte {}: {}", refused.at, refused.why);
                    return Ok(Did::FailedSaying(TaskFailure { name, why: Why::Refused { what: "the dependency graph's record", rule: "graph.rs" } }, held_str(words.as_str(), held)));
                }
            }
            // The `Script` parts are named with the `CrateScope` parts, a crate of the world each
            // (work.rs, the `UnitGraph` arm; ruling D115 (2)).
            for finding in made.findings.iter() {
                let words = bstd::mem::format_in!(held, "{finding}");
                record.find(crate::fetch::SOURCE_REFUSED, (0, 0), &[words.as_str()]);
            }
            // A target left out by its `required-features` is said, never quietly dropped
            // (rule 3): turso's bench `logical_log_serialization` (`bench`), example
            // `sync_example` (`sync`).
            for left in made.left_out.iter() {
                let words = bstd::mem::format_in!(held, "{left}");
                record.find(TARGET_SKIPPED, (0, 0), &[words.as_str()]);
            }
            // The rustflags blaze does not apply, said (rule 3): graph.rs `Graph::of`.
            if let Some(told) = graph.told {
                record.find(RUSTFLAGS_NOT_APPLIED, (0, 0), &[told]);
            }
            Ok(Did::Done(record))
        }
        Err(error) => {
            let words = bstd::mem::format_in!(held, "the dependency graph: {error}");
            Ok(Did::FailedSaying(TaskFailure { name, why: Why::Refused { what: "the dependency graph could not be resolved", rule: "unit_graph_task" } }, held_str(words.as_str(), held)))
        }
    }
}

/// Hands the graph's record `bytes` to its task's record `record` where the resolution made
/// them, on the heap, moved, never copied into the task's frame (rules 11 and 51): a
/// workspace's graph (tempo's 1,072 crates) is then bounded by the record, not by the frame, as
/// `core`'s 76 MB scope payload met its 64 MiB frame (2026-11-16 23:11). Bytes made over any
/// allocator but the heap's handle are refused (rule 3), never copied to the heap.
fn hand_graph(record: &mut Made<'_>, bytes: blaze_unit_graph::Scratch<'_, u8>) -> Result<(), CliError> {
    let Ok(bytes) = bytes.into_vec().into_global() else {
        return Err(CliError::Text { what: "the dependency graph's record was not made on the heap, so it cannot be handed whole to its task's record (graph.rs `hand_graph`)" });
    };
    Ok(record.hand(bytes)?)
}

#[cfg(test)]
mod tests {
    /// A graph record larger than its task's frame is handed to the task's record, not copied:
    /// the record reads the graph's exact bytes at the address the resolution made them, the
    /// frame grew by 0, and bytes made over another allocator (here `Global` in an `Erased` of
    /// its own) are refused, never copied. CONTROL: the copy this replaced
    /// (`record.payload.extend_from_slice(&made.record)`) panics here, the frame refusing the
    /// bytes; a copy onto the heap instead fails the address check. Prints
    /// `graph record handed: 1048576 bytes, frame grew by 0`.
    #[test]
    fn a_graph_record_larger_than_the_task_frame_is_handed_not_copied() {
        use bstd::mem::{Frame, Tag};
        use std::alloc::Global;
        const FRAME: usize = 64 << 10;
        const LEN: usize = 1 << 20;
        let bytes: std::vec::Vec<u8> = (0..LEN).map(|i| (i * 31 % 251) as u8).collect();
        let heap = blaze_own::testing::heap();
        let graph = with alloc = heap.alloc() { blaze_unit_graph::Scratch::from_iter(bytes.iter().copied()) };
        let at = graph.as_slice().as_ptr();
        let frame = Frame::with_reserve(FRAME, Tag::Other).expect("a test frame");
        assert!(LEN > frame.reserved(), "the record ({LEN} bytes) is larger than the frame ({} bytes)", frame.reserved());
        let name = blaze_drive::Name::unit_graph();
        let mut made = crate::work::Made::new_in(name, &frame);
        let before = frame.used();
        super::hand_graph(&mut made, graph).expect("the graph's record handed");
        let grew = frame.used() - before;
        assert!(made.payload_bytes().unwrap() == &bytes[..], "the record reads the graph's exact bytes");
        assert_eq!(made.payload_bytes().unwrap().as_ptr(), at, "the record reads the graph where it was made: it was copied");
        assert_eq!(grew, 0, "the task's frame grew by the graph's record");
        let other = blaze_own::Erased::new(Global);
        let mut refused = crate::work::Made::new_in(name, &frame);
        let foreign = with alloc = other.handle() { blaze_unit_graph::Scratch::from_iter(bytes[..16].iter().copied()) };
        match super::hand_graph(&mut refused, foreign) {
            Err(crate::CliError::Text { .. }) => {}
            Err(other) => panic!("bytes over another allocator were refused otherwise: {other}"),
            Ok(()) => panic!("bytes over another allocator were taken"),
        }
        assert!(refused.payload_bytes().unwrap().is_empty(), "a refused hand holds no payload");
        println!("graph record handed: {} bytes, frame grew by {grew}", made.payload_bytes().unwrap().len());
        // A released payload is refused, never read as empty bytes (rule 76).
        let freed = made.payload_bytes().unwrap().len();
        assert_eq!(made.release_handed(), freed, "the release frees the handed bytes");
        assert!(made.payload_bytes().is_err(), "a released payload is refused");
        assert_eq!(made.release_handed(), 0, "a second release frees nothing");
    }

    #[test]
    fn windows_arm64_uses_the_portable_windows_emitter_on_every_host() {
        use super::TargetTriple;
        use blaze_emit::{Arch, Isa, Os};

        let windows = Isa { arch: Arch::Arm64, lse: false, os: Os::Windows };
        assert_eq!(TargetTriple::Aarch64PcWindowsMsvc.emit_isa(), Some(windows));
        assert_eq!(TargetTriple::X86_64PcWindowsMsvc.emit_isa(), None);
        if cfg!(windows) {
            match bstd::test::expect_err(crate::run_parent::isa()) {
                crate::run_parent::ParentError::NoCodeTarget => {}
                other => panic!("expected a missing JIT target, got {other}"),
            }
        }
    }

    /// All 5 supported target triples round-trip through `TargetTriple::parse` / `resolve`,
    /// derive exact ABI + object format (Mach-O / ELF64 / COFF-PE32+), and evaluate
    /// `cfg(target_arch / target_os / target_env / unix / windows)` purely from the runtime
    /// `TargetTriple` — completely independent of host `cfg!`.
    #[test]
    fn target_triple_parses_all_five_and_derives_cfg_and_formats_independent_of_host() {
        use super::{ObjectFormat, TargetAbi, TargetTriple, target_desc_for};
        use blaze_unit_graph::Platform;

        let alloc = blaze_own::testing::heap().alloc();

        let cases = [
            (
                "aarch64-apple-darwin",
                TargetTriple::Aarch64AppleDarwin,
                "aarch64",
                "macos",
                "",
                "unix",
                TargetAbi::DarwinArm64,
                ObjectFormat::MachO,
                true,
            ),
            (
                "aarch64-unknown-linux-gnu",
                TargetTriple::Aarch64UnknownLinuxGnu,
                "aarch64",
                "linux",
                "gnu",
                "unix",
                TargetAbi::SysVArm64,
                ObjectFormat::Elf64,
                true,
            ),
            (
                "x86_64-unknown-linux-gnu",
                TargetTriple::X86_64UnknownLinuxGnu,
                "x86_64",
                "linux",
                "gnu",
                "unix",
                TargetAbi::SysVX86_64,
                ObjectFormat::Elf64,
                true,
            ),
            (
                "aarch64-pc-windows-msvc",
                TargetTriple::Aarch64PcWindowsMsvc,
                "aarch64",
                "windows",
                "msvc",
                "windows",
                TargetAbi::Win64Arm64,
                ObjectFormat::CoffPe32Plus,
                false,
            ),
            (
                "x86_64-pc-windows-msvc",
                TargetTriple::X86_64PcWindowsMsvc,
                "x86_64",
                "windows",
                "msvc",
                "windows",
                TargetAbi::Win64X86_64,
                ObjectFormat::CoffPe32Plus,
                false,
            ),
        ];

        assert_eq!(TargetTriple::ALL.len(), cases.len());
        for (raw, expected, arch, os, env, family, abi, format, is_unix) in cases {
            let parsed = TargetTriple::parse(raw).expect("supported triple must parse");
            assert!(parsed == expected, "parsed triple mismatch for {raw}");
            assert_eq!(parsed.as_str(), raw);
            assert_eq!(parsed.target_arch(), arch);
            assert_eq!(parsed.target_os(), os);
            assert_eq!(parsed.target_env(), env);
            assert_eq!(parsed.target_family(), family);
            assert!(parsed.abi() == abi, "ABI mismatch for {raw}");
            assert!(parsed.object_format() == format, "object format mismatch for {raw}");

            let resolved = match TargetTriple::resolve(Some(raw)) {
                Ok(t) => t,
                Err(e) => panic!("resolve explicit triple {raw}: {e}"),
            };
            assert!(resolved == expected, "resolved triple mismatch for {raw}");

            let desc = target_desc_for(parsed, "unwind", &[("feature", Some("cross"))], alloc);
            assert_eq!(desc.triple.as_str(), raw);

            let exact_triple = Platform::parse(raw, alloc);
            assert!(desc.holds(&exact_triple).expect("triple holds"), "{raw} must match itself");

            let arch_os_pred = std::format!("cfg(all(target_arch = \"{arch}\", target_os = \"{os}\"))");
            assert!(
                desc.holds(&Platform::parse(&arch_os_pred, alloc)).expect("arch+os cfg"),
                "{raw} must satisfy {arch_os_pred}"
            );

            let other_os = if os == "macos" { "linux" } else { "macos" };
            let wrong_os_pred = std::format!("cfg(target_os = \"{other_os}\")");
            assert!(
                !desc.holds(&Platform::parse(&wrong_os_pred, alloc)).expect("wrong os cfg"),
                "{raw} must not satisfy {wrong_os_pred}"
            );

            assert_eq!(desc.holds(&Platform::parse("cfg(unix)", alloc)).expect("unix"), is_unix);
            assert_eq!(desc.holds(&Platform::parse("cfg(windows)", alloc)).expect("windows"), !is_unix);
            assert!(desc.holds(&Platform::parse("cfg(feature = \"cross\")", alloc)).expect("extra cfg"));
        }

        // Default (`None`) and `"native"` resolve to host triple; unknown triple fails loudly.
        if let Some(host) = TargetTriple::host() {
            let def = match TargetTriple::resolve(None) {
                Ok(t) => t,
                Err(e) => panic!("default host: {e}"),
            };
            let nat = match TargetTriple::resolve(Some("native")) {
                Ok(t) => t,
                Err(e) => panic!("native alias: {e}"),
            };
            assert!(def == host);
            assert!(nat == host);
            assert!(host.is_host());
            assert_eq!(super::TRIPLE, host.as_str());
        }
        #[derive(Clone, Copy)]
        enum TestIgnore {
            ExpectedUnknownTripleRefusal,
        }
        impl bstd::error::Why for TestIgnore {
            fn id(self) -> &'static str {
                match self {
                    TestIgnore::ExpectedUnknownTripleRefusal => {
                        "expected-unknown-triple-refusal: test asserts unsupported --target triple is refused"
                    }
                }
            }
        }
        assert!(TargetTriple::parse("riscv64-unknown-linux-gnu").is_none());
        match TargetTriple::resolve(Some("riscv64-unknown-linux-gnu")) {
            Ok(unexpected) => panic!("expected unknown triple refusal, got {}", unexpected.as_str()),
            Err(e) => bstd::error::ignored(e, TestIgnore::ExpectedUnknownTripleRefusal),
        }
    }
}
