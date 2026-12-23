//! The toolchain's manifest record, written once and read in place ([`ToolchainView`]).
//! Little-endian; a text is `(offset u32, length u32)` into the strings:
//!
//! ```text
//! 0..8     b"BLZTCH03" (BLZTCH02, before the unit's sysroot byte, is refused by name)
//! 8..36    counts u32: crates, targets, units, deps, features, cfgs, bytes of strings
//! then     crates   96 each: name, version, edition, lib, root, dir (texts); role u8; pack
//!                   kind u8 (blaze-fetch's: 1 a registry crate, 3 a tree); 6 zero; pack
//!                   length u64; pack digest [32] (the pack's footer)
//! then     targets  24 each: triple (text), first unit u32, units u32, first cfg u32, cfgs u32
//! then     units    32 each: crate u32, kind u8 (1 lib, 2 proc macro, 3 build script), for the
//!                   host u8, implicit sysroot u8 (1 none, 2 core, 3 std: a fact of the unit's
//!                   root text, crate::implied), 1 zero, root (text), first feature u32,
//!                   features u32, first dep u32, deps u32. A target-side library unit's deps
//!                   include the sysroot crates its root names (`core`, `std`, `alloc`) as
//!                   edges like any other, so a reader's closure walk opens them by itself.
//! then     deps     12 each: extern name (text), unit u32 (within its target)
//! then     features  8 each: a text
//! then     cfgs     16 each: name (text), value (text; offset u32::MAX and length 0: none).
//!                   A target's cfg atoms as the pinned nightly prints them (its recorded
//!                   answers: `cfg`, `nightly_cfg`, `panic`), sorted, each once; a unit's are
//!                   these and `feature = ".."` for each of its features.
//! then     the strings
//! last 32  the BLAKE3 of every byte before it: the toolchain's id
//! ```
//!
//! A crate's files are in its pack under `dir` (`core` in the library/ pack, `crates/blaze-std`
//! in the workspace's, empty for a registry crate's own pack); `root` is relative to `dir`.
//! Many crates may share one pack. Crates are in the order the tool gives them; a target's units
//! are in blaze-unit-graph's order. Two writers of one input write equal bytes (rule 25).

use blaze_pack::Blake3;
use blaze_own::cap::Vec;
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard};

use crate::ToolchainId;
use crate::implied::ImplicitSysroot;

pub const MAGIC: &[u8; 8] = b"BLZTCH03";
const HEADER: usize = 36;
const CRATE: usize = 96;
const TARGET: usize = 24;
const UNIT: usize = 32;
const DEP: usize = 12;
const FEATURE: usize = 8;
const CFG: usize = 16;
const FOOTER: usize = 32;
/// A cfg's value offset when it has none.
const NO_VALUE: u32 = u32::MAX;

/// What a toolchain crate is to the units that are given it (toolchain.md, section 3).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Role {
    Core = 1,
    Alloc = 2,
    /// Rust's `std`.
    Std = 3,
    ProcMacro = 4,
    /// blaze's standard library: `std` under a blaze edition.
    Bstd = 5,
    /// A crate of library/ beneath core, alloc or std (a vendored copy included).
    Library = 6,
    /// A crate of blaze's workspace beneath bstd.
    Blaze = 7,
    /// A registry crate beneath bstd, its pack the one `Fetch` would store.
    Registry = 8,
}

impl Role {
    /// Stable role tag shared by the manifest and world keys.
    pub const fn byte(self) -> u8 {
        match self {
            Role::Core => 1,
            Role::Alloc => 2,
            Role::Std => 3,
            Role::ProcMacro => 4,
            Role::Bstd => 5,
            Role::Library => 6,
            Role::Blaze => 7,
            Role::Registry => 8,
        }
    }

    fn of(byte: u8) -> Option<Role> {
        [Role::Core, Role::Alloc, Role::Std, Role::ProcMacro, Role::Bstd, Role::Library, Role::Blaze, Role::Registry]
            .into_iter()
            .find(|role| role.byte() == byte)
    }
}

/// What a unit of the sysroot builds.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum UnitKind {
    Lib = 1,
    ProcMacro = 2,
    BuildScript = 3,
}

impl UnitKind {
    const fn byte(self) -> u8 {
        match self {
            UnitKind::Lib => 1,
            UnitKind::ProcMacro => 2,
            UnitKind::BuildScript => 3,
        }
    }

    fn of(byte: u8) -> Option<UnitKind> {
        [UnitKind::Lib, UnitKind::ProcMacro, UnitKind::BuildScript].into_iter().find(|kind| kind.byte() == byte)
    }
}

/// One crate, as given to [`write`].
#[derive(Clone, Copy, Debug)]
pub struct CrateIn<'s> {
    pub name: &'s str,
    pub version: &'s str,
    /// As the manifest writes it (`2021`, `2024`, `blaze-2026.11`).
    pub edition: &'s str,
    /// Its library's crate name.
    pub lib: &'s str,
    /// Its library's root file, relative to `dir`.
    pub root: &'s str,
    /// The package's folder within its pack, empty for the pack's top.
    pub dir: &'s str,
    pub role: Role,
    pub pack_kind: u8,
    pub pack_len: u64,
    pub pack: [u8; 32],
}

/// One unit of a target's sysroot graph, as given to [`write`].
#[derive(Clone, Copy, Debug)]
pub struct UnitIn<'s> {
    /// The crate's index among the crates.
    pub krate: u32,
    pub kind: UnitKind,
    pub for_host: bool,
    /// Its root file, relative to its crate's `dir`.
    pub root: &'s str,
    pub features: &'s [&'s str],
    /// (extern name, unit index within the same target), the implied sysroot edges included.
    pub deps: &'s [(&'s str, u32)],
    /// What its root's text gives it from the sysroot (crate::implied::crate_facts).
    pub sysroot: ImplicitSysroot,
}

#[derive(Clone, Copy, Debug)]
pub struct TargetIn<'s> {
    pub triple: &'s str,
    pub units: &'s [UnitIn<'s>],
    /// The target's cfg atoms, (name, value), sorted and each once.
    pub cfg: &'s [(&'s str, Option<&'s str>)],
}

/// Why bytes are not a toolchain manifest, or a manifest could not be made.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum RecordRefused {
    /// The part that is wrong.
    Form { why: &'static str },
    /// Invalid UTF-8, with the byte offset relative to the manifest string table.
    StringEncoding(core::str::Utf8Error),
    /// Its BLAKE3 is not the id it was opened as.
    NotTheId { expected: ToolchainId, found: ToolchainId },
    /// A manifest of an earlier form (`found` its first eight bytes): cut again.
    OldForm { found: [u8; 8] },
    Alloc(AllocFailure),
    /// More than `u32` of something.
    TooLarge,
}

impl core::fmt::Display for RecordRefused {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            RecordRefused::Form { why } => write!(f, "not a toolchain manifest: {why}"),
            RecordRefused::StringEncoding(why) => write!(f, "invalid toolchain manifest string table: {why}"),
            RecordRefused::NotTheId { expected, found } => write!(f, "its BLAKE3 is {found}, not the toolchain id {expected}"),
            RecordRefused::OldForm { found } => write!(
                f,
                "a toolchain manifest of form {}, cut by an earlier toolchain_cut (before each unit's implicit sysroot was recorded); this blaze reads {}: cut the toolchain again",
                core::str::from_utf8(found).unwrap_or("(not text)"),
                core::str::from_utf8(MAGIC).unwrap_or("(not text)")
            ),
            RecordRefused::Alloc(failure) => write!(f, "{failure}"),
            RecordRefused::TooLarge => f.write_str("a toolchain manifest past 4 GiB of a part"),
        }
    }
}

impl core::error::Error for RecordRefused {}

fn u32_of(n: usize) -> Result<u32, RecordRefused> {
    u32::try_from(n).map_err(|_| RecordRefused::TooLarge)
}

/// The strings being gathered, and each text's reference to them.
struct Strings(Vec<u8>);

impl Strings {
    fn text(&mut self, s: &str) -> Result<[u8; 8], RecordRefused> using alloc: Alloc<'_> {
        let at = u32_of(self.0.len())?;
        let len = u32_of(s.len())?;
        at.checked_add(len).ok_or(RecordRefused::TooLarge)?;
        self.0.try_extend_from_slice(s.as_bytes()).map_err(RecordRefused::Alloc)?;
        let [a, b, c, d] = at.to_le_bytes();
        let [e, f, g, h] = len.to_le_bytes();
        Ok([a, b, c, d, e, f, g, h])
    }
}

/// The record of `crates` and `targets`, in `alloc`. Targets are keyed by triple and
/// emitted in key order, independent of the order in which the cut requested them.
pub fn write(crates: &[CrateIn<'_>], targets: &[TargetIn<'_>], alloc: Alloc<'_>) -> Result<Vec<u8>, RecordRefused> {
    let mut sorted = with alloc = alloc {
        LinearGuard::new(Vec::try_from_slice(targets).map_err(RecordRefused::Alloc)?, move |v: Vec<TargetIn<'_>>| v.drop_with(alloc))
    };
    sorted.sort_unstable_by(|a, b| a.triple.cmp(b.triple));
    let targets = sorted.as_slice();
    let all_units = || targets.iter().flat_map(|t| t.units.iter());
    let units = targets.iter().map(|t| t.units.len()).try_fold(0usize, usize::checked_add).ok_or(RecordRefused::TooLarge)?;
    u32_of(units)?;
    let deps = all_units().map(|u| u.deps.len()).try_fold(0usize, usize::checked_add).ok_or(RecordRefused::TooLarge)?;
    let features = all_units().map(|u| u.features.len()).try_fold(0usize, usize::checked_add).ok_or(RecordRefused::TooLarge)?;
    let cfgs = targets.iter().map(|t| t.cfg.len()).try_fold(0usize, usize::checked_add).ok_or(RecordRefused::TooLarge)?;
    let counts = [crates.len(), targets.len(), units, deps, features, cfgs];
    let mut fixed = HEADER;
    for (count, size) in counts.into_iter().zip([CRATE, TARGET, UNIT, DEP, FEATURE, CFG]) {
        u32_of(count)?;
        fixed = fixed.checked_add(count.checked_mul(size).ok_or(RecordRefused::TooLarge)?).ok_or(RecordRefused::TooLarge)?;
    }
    with alloc = alloc {
        let mut strings = LinearGuard::new(Strings(Vec::new()), move |s: Strings| s.0.drop_with(alloc));
        let mut text = |s: &str| strings.text(s);
        let mut body = LinearGuard::new(Vec::new(), move |v: Vec<u8>| v.drop_with(alloc));
        body.try_reserve(fixed).map_err(RecordRefused::Alloc)?;
        body.extend_from_slice(MAGIC);
        for count in counts {
            body.extend_from_slice(&u32_of(count)?.to_le_bytes());
        }
        // The strings' length is written once they are all known.
        body.extend_from_slice(&[0; 4]);
        for c in crates {
            for s in [c.name, c.version, c.edition, c.lib, c.root, c.dir] {
                body.extend_from_slice(&text(s)?);
            }
            body.extend_from_slice(&[c.role.byte(), c.pack_kind, 0, 0, 0, 0, 0, 0]);
            body.extend_from_slice(&c.pack_len.to_le_bytes());
            body.extend_from_slice(&c.pack);
        }
        // Prefix sums cannot exceed the checked totals above.
        let (mut first_unit, mut first_cfg) = (0usize, 0usize);
        for t in targets {
            body.extend_from_slice(&text(t.triple)?);
            for n in [first_unit, t.units.len(), first_cfg, t.cfg.len()] {
                body.extend_from_slice(&u32_of(n)?.to_le_bytes());
            }
            first_unit = first_unit.strict_add(t.units.len());
            first_cfg = first_cfg.strict_add(t.cfg.len());
        }
        let (mut first_dep, mut first_feature) = (0usize, 0usize);
        for u in all_units() {
            body.extend_from_slice(&u.krate.to_le_bytes());
            body.extend_from_slice(&[u.kind.byte(), u8::from(u.for_host), u.sysroot.byte(), 0]);
            body.extend_from_slice(&text(u.root)?);
            for n in [first_feature, u.features.len(), first_dep, u.deps.len()] {
                body.extend_from_slice(&u32_of(n)?.to_le_bytes());
            }
            first_dep = first_dep.strict_add(u.deps.len());
            first_feature = first_feature.strict_add(u.features.len());
        }
        for t in targets {
            for (name, unit) in t.units.iter().flat_map(|u| u.deps.iter()) {
                body.extend_from_slice(&text(name)?);
                body.extend_from_slice(&unit.to_le_bytes());
            }
        }
        for feature in all_units().flat_map(|u| u.features.iter()) {
            body.extend_from_slice(&text(feature)?);
        }
        for (name, value) in targets.iter().flat_map(|t| t.cfg.iter()) {
            body.extend_from_slice(&text(name)?);
            match value {
                Some(value) => {
                    let encoded = text(value)?;
                    if encoded.starts_with(&NO_VALUE.to_le_bytes()) {
                        return Err(RecordRefused::TooLarge);
                    }
                    body.extend_from_slice(&encoded);
                }
                None => {
                    body.extend_from_slice(&NO_VALUE.to_le_bytes());
                    body.extend_from_slice(&[0; 4]);
                }
            }
        }
        let strings = strings.0.as_slice();
        body.get_mut(32..HEADER).ok_or(RecordRefused::Form { why: "no header" })?.copy_from_slice(&u32_of(strings.len())?.to_le_bytes());
        body.try_reserve(strings.len().checked_add(FOOTER).ok_or(RecordRefused::TooLarge)?).map_err(RecordRefused::Alloc)?;
        body.extend_from_slice(strings);
        ToolchainView::validate_body(&body)?;
        let digest = Blake3::of(&body).0;
        body.extend_from_slice(&digest);
        Ok(LinearGuard::dismiss(body))
    }
}

/// A toolchain manifest read in place, its form, ranges and id checked once ([`ToolchainView::open`]).
#[derive(Clone, Copy)]
pub struct ToolchainView<'b> {
    bytes: &'b [u8],
    crate_count: u32,
    targets: usize,
    targets_at: usize,
    units_at: usize,
    deps_at: usize,
    features_at: usize,
    cfgs_at: usize,
    strings: &'b str,
}

/// One crate of the toolchain.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CrateRow<'b> {
    pub index: u32,
    pub name: &'b str,
    pub version: &'b str,
    pub edition: &'b str,
    pub lib: &'b str,
    pub root: &'b str,
    pub dir: &'b str,
    pub role: Role,
    pub pack_kind: u8,
    pub pack_len: u64,
    pub pack: [u8; 32],
}

/// Only registry crates and trees are valid sources on the toolchain shelf.
pub fn source_pack_kind(byte: u8) -> Option<blaze_pack::pack::Kind> {
    match byte {
        1 => Some(blaze_pack::pack::Kind::Crate),
        3 => Some(blaze_pack::pack::Kind::Tree),
        _ => None,
    }
}

/// One unit of a target's sysroot graph.
#[derive(Clone, Copy)]
pub struct UnitRow<'b> {
    view: ToolchainView<'b>,
    pub krate: u32,
    pub kind: UnitKind,
    pub for_host: bool,
    /// What its root's text gives it from the sysroot (its edges are among [`UnitRow::deps`]).
    pub sysroot: ImplicitSysroot,
    pub root: &'b str,
    features: (usize, usize),
    deps: (usize, usize),
}

// validate_body checks base + count * stride against the body length before
// reading rows. Every caller bounds index by that count and fields by stride.
fn row_at(base: usize, index: usize, stride: usize) -> usize {
    base.strict_add(index.strict_mul(stride))
}

// Each parent row owns the next contiguous range of its child table.
fn ordered_end(first: usize, count: usize, seen: usize, total: usize) -> Option<usize> {
    let end = first.checked_add(count)?;
    (first == seen && end <= total).then_some(end)
}

// Keep wire indices in their original type until indexing.
fn field32(bytes: &[u8], at: usize) -> Option<u32> {
    Some(u32::from_le_bytes(bytes.get(at..)?.get(..4)?.try_into().ok()?))
}

fn le32(bytes: &[u8], at: usize) -> Option<usize> {
    usize::try_from(field32(bytes, at)?).ok()
}

impl<'b> ToolchainView<'b> {
    /// The id a record of `bytes` is named by: the BLAKE3 of all but its last 32 bytes. Nothing
    /// is checked; [`ToolchainView::open`] checks.
    pub fn id_of_bytes(bytes: &[u8]) -> ToolchainId {
        ToolchainId(Blake3::of(bytes.split_at(bytes.len().saturating_sub(FOOTER)).0).0)
    }

    /// `bytes` as the manifest of toolchain `id`: its length, its BLAKE3 against `id`, and every
    /// text, crate, unit and dependency range checked, once.
    pub fn open(bytes: &'b [u8], id: ToolchainId) -> Result<ToolchainView<'b>, RecordRefused> {
        let form = |why| RecordRefused::Form { why };
        if bytes.len() < HEADER + FOOTER {
            return Err(form("no header"));
        }
        let magic: &[u8; 8] = bytes.get(..8).ok_or(form("no header"))?.try_into().map_err(|_| form("no header"))?;
        if magic != MAGIC {
            if magic.get(..6) == MAGIC.get(..6) {
                return Err(RecordRefused::OldForm { found: *magic });
            }
            return Err(form("no header"));
        }
        let (body, footer) = bytes.split_at(bytes.len().strict_sub(FOOTER));
        let found = ToolchainId(Blake3::of(body).0);
        if found.0.as_slice() != footer {
            return Err(form("its footer is not the BLAKE3 of its bytes"));
        }
        if found != id {
            return Err(RecordRefused::NotTheId { expected: id, found });
        }
        Self::validate_body(body)
    }

    fn validate_body(bytes: &'b [u8]) -> Result<Self, RecordRefused> {
        let form = |why| RecordRefused::Form { why };
        let header = bytes.get(..HEADER).ok_or(form("no header"))?;
        let body = bytes.len();
        let read = |at| le32(bytes, at).ok_or(form("invalid manifest field"));
        let mut counts = [0usize; 7];
        for (k, count) in counts.iter_mut().enumerate() {
            *count = le32(header, row_at(8, k, 4)).ok_or(form("invalid header count"))?;
        }
        let sizes = [CRATE, TARGET, UNIT, DEP, FEATURE, CFG, 1];
        let mut at = [0usize; 7];
        let mut next = HEADER;
        for ((offset, count), size) in at.iter_mut().zip(counts).zip(sizes) {
            *offset = next;
            let len = count.checked_mul(size).ok_or(RecordRefused::TooLarge)?;
            next = next.checked_add(len).ok_or(RecordRefused::TooLarge)?;
        }
        if next != body {
            return Err(form("counts that do not add up to its size"));
        }
        let [crates, targets, units, deps, features, cfgs, strings] = counts;
        let [crates_at, targets_at, units_at, deps_at, features_at, cfgs_at, strings_at] = at;
        let view = ToolchainView {
            bytes,
            crate_count: u32_of(crates)?,
            targets,
            targets_at,
            units_at,
            deps_at,
            features_at,
            cfgs_at,
            strings: core::str::from_utf8(bytes.get(strings_at..).ok_or(form("missing string table"))?)
                .map_err(RecordRefused::StringEncoding)?,
        };
        // The writer appends each text once in table order. The whole table is UTF-8,
        // but an individual field could still end inside a multibyte character.
        let mut cursor = 0usize;
        let mut take = |row: usize| {
            if read(row)? != cursor {
                return Err(form("text outside string append order"));
            }
            let end = cursor.checked_add(read(row.strict_add(4))?).ok_or(RecordRefused::TooLarge)?;
            view.strings.get(cursor..end).ok_or(form("invalid string range or character boundary"))?;
            cursor = end;
            Ok(())
        };
        for c in 0..crates {
            for s in 0..6 {
                take(row_at(row_at(crates_at, c, CRATE), s, 8))?;
            }
        }
        for (base, count, size, offset) in [
            (targets_at, targets, TARGET, 0),
            (units_at, units, UNIT, 8),
            (deps_at, deps, DEP, 0),
            (features_at, features, FEATURE, 0),
        ] {
            for i in 0..count {
                take(row_at(base, i, size).strict_add(offset))?;
            }
        }
        for i in 0..cfgs {
            let row = row_at(cfgs_at, i, CFG);
            take(row)?;
            if field32(bytes, row.strict_add(8)).ok_or(form("invalid cfg value"))? != NO_VALUE {
                take(row.strict_add(8))?;
            }
        }
        if cursor != strings {
            return Err(form("texts do not cover strings"));
        }
        let valid_path = |path: &str| {
            blaze_pack::tree::bad_path(path).is_none() && !path.contains('\\') && !path.contains('\0') && !path.contains(':')
        };
        for c in 0..crates {
            let row = row_at(crates_at, c, CRATE);
            let root = view.text(row.strict_add(32)).ok_or(form("a crate's text outside the strings"))?;
            let dir = view.text(row.strict_add(40)).ok_or(form("a crate's text outside the strings"))?;
            let Some(&[role, pack_kind, 0, 0, 0, 0, 0, 0]) = bytes.get(row.strict_add(48)..row.strict_add(56)) else {
                return Err(form("an unknown role"));
            };
            if Role::of(role).is_none() {
                return Err(form("an unknown role"));
            }
            if source_pack_kind(pack_kind).is_none() {
                return Err(form("an unknown source pack kind"));
            }
            if (!root.is_empty() && !valid_path(root)) || (!dir.is_empty() && !valid_path(dir)) {
                return Err(form("invalid crate root or directory in source pack"));
            }
        }
        let (mut units_seen, mut cfgs_seen) = (0, 0);
        let (mut features_seen, mut deps_seen) = (0, 0);
        let mut previous = "";
        for t in 0..targets {
            let row = row_at(targets_at, t, TARGET);
            let triple = view.text(row).ok_or(form("a triple outside the strings"))?;
            if triple <= previous {
                return Err(form("target triples must be nonempty, sorted and unique"));
            }
            previous = triple;
            let (first, n) = (read(row.strict_add(8))?, read(row.strict_add(12))?);
            units_seen = ordered_end(first, n, units_seen, units)
                .ok_or(form("a target's units out of order"))?;
            let (cfg_first, cfg_n) = (read(row.strict_add(16))?, read(row.strict_add(20))?);
            cfgs_seen = ordered_end(cfg_first, cfg_n, cfgs_seen, cfgs)
                .ok_or(form("a target's cfgs out of order"))?;
            let mut last: Option<(&str, Option<&str>)> = None;
            for c in cfg_first..cfgs_seen {
                let atom = view.cfg_row(row_at(cfgs_at, c, CFG)).ok_or(form("a cfg outside the strings"))?;
                if matches!(last, Some(previous) if previous >= atom) {
                    return Err(form("a target's cfg atoms not sorted, each once"));
                }
                last = Some(atom);
            }
            let mut roles = [[false; 6]; 2];
            for u in first..units_seen {
                let unit = row_at(units_at, u, UNIT);
                let crate_index = read(unit)?;
                if crate_index >= crates {
                    return Err(form("a unit of no crate"));
                }
                let Some(&[kind, host @ 0..=1, sysroot, 0]) = bytes.get(unit.strict_add(4)..unit.strict_add(8)) else {
                    return Err(form("an unknown unit kind"));
                };
                let kind = UnitKind::of(kind).ok_or(form("an unknown unit kind"))?;
                if ImplicitSysroot::of(sysroot).is_none() {
                    return Err(form("an unknown unit kind"));
                }
                if kind == UnitKind::Lib {
                    let krate = row_at(crates_at, crate_index, CRATE);
                    let role = bytes.get(krate.strict_add(48)).copied().and_then(Role::of).ok_or(form("an unknown role"))?;
                    // Slot zero is the test harness, selected by test_unit.
                    let unique = match role {
                        Role::Core | Role::Alloc | Role::Std | Role::ProcMacro | Role::Bstd => Some(usize::from(role.byte())),
                        Role::Library if read(krate.strict_add(28))? == 4 && view.text(krate.strict_add(24)) == Some("test") => Some(0),
                        Role::Library | Role::Blaze | Role::Registry => None,
                    };
                    if let Some(index) = unique {
                        let slot = roles.get_mut(usize::from(host)).and_then(|side| side.get_mut(index)).ok_or(form("invalid sysroot slot"))?;
                        if *slot {
                            return Err(form("duplicate sysroot library role on one side"));
                        }
                        *slot = true;
                    }
                }
                if !valid_path(view.text(unit.strict_add(8)).ok_or(form("a unit's root outside the strings"))?) {
                    return Err(form("invalid unit root in source pack"));
                }
                let (ff, fnum) = (read(unit.strict_add(16))?, read(unit.strict_add(20))?);
                let (df, dnum) = (read(unit.strict_add(24))?, read(unit.strict_add(28))?);
                features_seen = ordered_end(ff, fnum, features_seen, features)
                    .ok_or(form("a unit's feature or dependency range out of order"))?;
                deps_seen = ordered_end(df, dnum, deps_seen, deps)
                    .ok_or(form("a unit's feature or dependency range out of order"))?;
                for d in df..deps_seen {
                    let dep = row_at(deps_at, d, DEP);
                    if read(dep.strict_add(8))? >= n {
                        return Err(form("a dependency on no unit of its target"));
                    }
                }
            }
        }
        if units_seen != units {
            return Err(form("units no target holds"));
        }
        if cfgs_seen != cfgs {
            return Err(form("cfgs no target holds"));
        }
        if features_seen != features || deps_seen != deps {
            return Err(form("features or dependencies no unit holds"));
        }
        Ok(view)
    }

    /// The cfg atom whose row is at `row`: `None` when a text is outside the strings, or a
    /// missing value is not written as exactly `(u32::MAX, 0)`.
    fn cfg_row(&self, row: usize) -> Option<(&'b str, Option<&'b str>)> {
        let name = self.text(row)?;
        if field32(self.bytes, row.strict_add(8))? == NO_VALUE {
            return (le32(self.bytes, row.strict_add(12))? == 0).then_some((name, None));
        }
        Some((name, Some(self.text(row.strict_add(8))?)))
    }

    fn target_row(&self, triple: &str) -> Option<usize> {
        let mut low = 0usize;
        let mut high = self.targets;
        while low < high {
            let mid = low.midpoint(high);
            let row = row_at(self.targets_at, mid, TARGET);
            match self.text(row)?.cmp(triple) {
                core::cmp::Ordering::Less => low = mid.strict_add(1),
                core::cmp::Ordering::Greater => high = mid,
                core::cmp::Ordering::Equal => return Some(row),
            }
        }
        None
    }

    /// The cfg atoms of `triple` (name, value), sorted: the target's own, before a unit's
    /// `feature = ".."`s are added. `None` when the toolchain was not cut for it.
    pub fn cfg(&self, triple: &str) -> Option<impl Iterator<Item = (&'b str, Option<&'b str>)> + 'b> {
        let row = self.target_row(triple)?;
        let (first, n) = (le32(self.bytes, row.strict_add(16))?, le32(self.bytes, row.strict_add(20))?);
        let view = *self;
        Some((first..first.checked_add(n)?).map_while(move |c| view.cfg_row(row_at(view.cfgs_at, c, CFG))))
    }

    /// The text whose reference is at `row`.
    fn text(&self, row: usize) -> Option<&'b str> {
        let (at, len) = (le32(self.bytes, row)?, le32(self.bytes, row.strict_add(4))?);
        let end = at.checked_add(len)?;
        self.strings.get(at..end)
    }

    pub fn crate_count(&self) -> u32 {
        self.crate_count
    }

    pub fn crates(&self) -> impl Iterator<Item = CrateRow<'b>> + '_ {
        (0..self.crate_count()).map_while(|c| self.crate_row(c))
    }

    /// The crate at `index`. An out-of-range index yields an invalid row with
    /// index u32::MAX and pack kind zero, rejected by source_pack_kind.
    pub fn krate(&self, index: u32) -> CrateRow<'b> {
        self.crate_row(index).unwrap_or(CrateRow {
            index: u32::MAX,
            name: "",
            version: "",
            edition: "",
            lib: "",
            root: "",
            dir: "",
            role: Role::Library,
            pack_kind: 0,
            pack_len: 0,
            pack: [0; 32],
        })
    }

    fn crate_row(&self, index: u32) -> Option<CrateRow<'b>> {
        if index >= self.crate_count {
            return None;
        }
        let row = row_at(HEADER, usize::try_from(index).ok()?, CRATE);
        let b = self.bytes;
        Some(CrateRow {
            index,
            name: self.text(row)?,
            version: self.text(row.strict_add(8))?,
            edition: self.text(row.strict_add(16))?,
            lib: self.text(row.strict_add(24))?,
            root: self.text(row.strict_add(32))?,
            dir: self.text(row.strict_add(40))?,
            role: Role::of(*b.get(row.strict_add(48))?)?,
            pack_kind: *b.get(row.strict_add(49))?,
            pack_len: u64::from_le_bytes(b.get(row.strict_add(56)..row.strict_add(64))?.try_into().ok()?),
            pack: b.get(row.strict_add(64)..row.strict_add(96))?.try_into().ok()?,
        })
    }

    /// The first crate of `role`: the toolchain's `core`, `std` or bstd.
    pub fn with_role(&self, role: Role) -> Option<CrateRow<'b>> {
        self.crates().find(|c| c.role == role)
    }

    /// The triples it has a sysroot graph for.
    pub fn triples(&self) -> impl Iterator<Item = &'b str> + '_ {
        (0..self.targets).map_while(|t| self.text(row_at(self.targets_at, t, TARGET)))
    }

    /// The sysroot's units for `triple`, in blaze-unit-graph's order; `None` when the toolchain
    /// was not cut for it.
    pub fn units(&self, triple: &str) -> Option<impl Iterator<Item = UnitRow<'b>> + 'b> {
        let row = self.target_row(triple)?;
        let (first, n) = (le32(self.bytes, row.strict_add(8))?, le32(self.bytes, row.strict_add(12))?);
        let view = *self;
        Some((first..first.checked_add(n)?).map_while(move |u| {
            let unit = row_at(view.units_at, u, UNIT);
            let b = view.bytes;
            Some(UnitRow {
                view,
                krate: field32(b, unit)?,
                kind: UnitKind::of(*b.get(unit.strict_add(4))?)?,
                for_host: *b.get(unit.strict_add(5))? == 1,
                sysroot: ImplicitSysroot::of(*b.get(unit.strict_add(6))?)?,
                root: view.text(unit.strict_add(8))?,
                features: (le32(b, unit.strict_add(16))?, le32(b, unit.strict_add(20))?),
                deps: (le32(b, unit.strict_add(24))?, le32(b, unit.strict_add(28))?),
            })
        }))
    }
}

impl<'b> UnitRow<'b> {
    pub fn features(&self) -> impl Iterator<Item = &'b str> + 'b {
        let (first, n) = self.features;
        let view = self.view;
        (first..first.strict_add(n)).map_while(move |f| view.text(row_at(view.features_at, f, FEATURE)))
    }

    /// (extern name, unit index within the target).
    pub fn deps(&self) -> impl Iterator<Item = (&'b str, u32)> + 'b {
        let (first, n) = self.deps;
        let view = self.view;
        (first..first.strict_add(n)).map_while(move |d| {
            let row = row_at(view.deps_at, d, DEP);
            Some((view.text(row)?, field32(view.bytes, row.strict_add(8))?))
        })
    }
}

#[cfg(test)]
mod tests {
    use super::{CRATE, FOOTER, HEADER, TARGET, UNIT, CrateIn, RecordRefused, Role, TargetIn, ToolchainView, UnitIn, UnitKind, write};
    use crate::ImplicitSysroot;
    use crate::tests::Bytes;

    const CORE: CrateIn<'static> = CrateIn {
        name: "core", version: "0.0.0", edition: "2024", lib: "core", root: "lib.rs",
        dir: "", role: Role::Core, pack_kind: 3, pack_len: 0, pack: [0; 32],
    };
    const LIB: UnitIn<'static> = UnitIn {
        krate: 0, kind: UnitKind::Lib, for_host: false, root: "lib.rs",
        features: &["a"], deps: &[], sysroot: ImplicitSysroot::None,
    };

    #[test]
    fn target_keys_are_unique_and_independent_of_request_order() {
        let alloc = blaze_own::testing::heap().alloc();
        let a = TargetIn { triple: "a", units: &[LIB], cfg: &[] };
        let b = TargetIn { triple: "b", units: &[], cfg: &[("unix", None)] };
        let record = match write(&[CORE], &[b, a], alloc) {
            Ok(value) => value,
            Err(err) => panic!("two targets: {err:?}"),
        };
        let bytes = Bytes::own(record);
        let record = match write(&[CORE], &[a, b], alloc) {
            Ok(value) => value,
            Err(err) => panic!("ordered: {err:?}"),
        };
        let ordered = Bytes::own(record);
        assert_eq!(bytes.as_ref(), ordered.as_ref());
        let bytes = bytes.as_ref();
        let view = match ToolchainView::open(bytes, ToolchainView::id_of_bytes(bytes)) {
            Ok(value) => value,
            Err(err) => panic!("valid: {err:?}"),
        };
        let Some(units) = view.units("a") else { panic!("a") };
        assert_eq!(units.count(), 1);
        let Some(cfg) = view.cfg("b") else { panic!("b") };
        assert!(cfg.eq([("unix", None)]));
        assert!(matches!(write(&[CORE], &[a, b, a], alloc).map(Bytes::own), Err(RecordRefused::Form { .. })));
    }

    #[test]
    fn roles_are_unique_per_side_and_paths_stay_in_pack() {
        let alloc = blaze_own::testing::heap().alloc();
        let t = TargetIn { triple: "t", units: &[LIB, LIB], cfg: &[] };
        assert!(write(&[CORE], &[t], alloc).map(Bytes::own).is_err());
        let harness = CrateIn { role: Role::Library, lib: "test", ..CORE };
        assert!(write(&[harness], &[t], alloc).map(Bytes::own).is_err());
        let both = TargetIn { units: &[LIB, UnitIn { for_host: true, ..LIB }], ..t };
        assert!(write(&[CORE], &[both], alloc).map(Bytes::own).is_ok());
        for bad in [CrateIn { pack_kind: 2, ..CORE }, CrateIn { dir: "../x", ..CORE }, CrateIn { root: "/x", ..CORE }] {
            assert!(write(&[bad], &[both], alloc).map(Bytes::own).is_err());
        }
        let escape = TargetIn { units: &[UnitIn { root: "..\\x", ..LIB }], ..t };
        assert!(write(&[CORE], &[escape], alloc).map(Bytes::own).is_err());
    }

    #[test]
    fn manifest_rejects_invalid_utf8_and_split_characters() {
        let alloc = blaze_own::testing::heap().alloc();
        let record = match write(&[CORE], &[], alloc) {
            Ok(value) => value,
            Err(err) => panic!("valid: {err:?}"),
        };
        let mut bytes = Bytes::own(record);
        let bytes = bytes.as_mut();
        let end = bytes.len() - FOOTER;
        let Some(body) = bytes.get_mut(..end) else { panic!("body") };
        let boundary = HEADER + CRATE + CORE.name.len();
        let pair = boundary - 1..boundary + 1;
        let Some(field) = body.get_mut(pair.clone()) else { panic!("name and version") };
        field.copy_from_slice(&[0xff, b'0']);
        assert!(matches!(ToolchainView::validate_body(body), Err(RecordRefused::StringEncoding(why)) if why.valid_up_to() == CORE.name.len() - 1));
        let Some(field) = body.get_mut(pair) else { panic!("name and version") };
        field.copy_from_slice("é".as_bytes());
        assert!(matches!(ToolchainView::validate_body(body), Err(RecordRefused::Form { .. })));
    }

    #[test]
    fn crate_index_cannot_address_another_table() {
        let alloc = blaze_own::testing::heap().alloc();
        let record = match write(&[CORE], &[], alloc) {
            Ok(value) => value,
            Err(err) => panic!("valid: {err:?}"),
        };
        let bytes = Bytes::own(record);
        let bytes = bytes.as_ref();
        let view = match ToolchainView::open(bytes, ToolchainView::id_of_bytes(bytes)) {
            Ok(value) => value,
            Err(err) => panic!("valid: {err:?}"),
        };
        assert_eq!(view.krate(0).name, CORE.name);
        for index in [view.crate_count(), u32::MAX] {
            let row = view.krate(index);
            assert_eq!(row.index, u32::MAX);
            assert_eq!(row.pack_kind, 0);
            assert!(super::source_pack_kind(row.pack_kind).is_none());
        }
    }

    #[test]
    fn even_a_matching_digest_cannot_alias_or_orphan_rows() {
        let alloc = blaze_own::testing::heap().alloc();
        let host = UnitIn { for_host: true, deps: &[("core", 0)], ..LIB };
        let units = [LIB, host];
        let t = TargetIn { triple: "t", units: &units, cfg: &[] };
        let record = match write(&[CORE], &[t], alloc) {
            Ok(value) => value,
            Err(err) => panic!("valid ranges: {err:?}"),
        };
        let bytes = Bytes::own(record);
        let second = HEADER + CRATE + TARGET + UNIT;
        for (at, value) in [(second + 16, 0u32), (second + 20, u32::MAX), (second + 28, 0), (second + 8, 0)] {
            let mut changed = Bytes::copy(bytes.as_ref());
            let changed = changed.as_mut();
            changed[at..at + 4].copy_from_slice(&value.to_le_bytes());
            let id = ToolchainView::id_of_bytes(changed);
            let footer = changed.len() - FOOTER;
            changed[footer..].copy_from_slice(&id.0);
            assert!(matches!(ToolchainView::open(changed, id), Err(RecordRefused::Form { .. })));
        }
    }
}
