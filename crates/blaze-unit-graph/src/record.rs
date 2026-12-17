//! The unit graph as a record (docs/plan/design/units.md, "The record").
//!
//! - [`encode`]: the graph's bytes, a function of the graph alone: units in their order (by
//!   package, kind and configuration), each list sorted, every number little-endian, every text
//!   length-prefixed. Two builders of one graph write equal bytes (rule 25), and nothing of what
//!   was read to make it (a manifest's comments, its line numbers, a key) is in them: an edit
//!   that does not change resolution leaves the record byte-equal, so everything keyed by its
//!   digest downstream is cut off early. The one exception is each package's `CARGO_PKG_*`
//!   metadata ([`UnitGraph::meta`]), which crates read: an `authors` edit changes the bytes,
//!   and a crate's own tasks rerun only where a read list holds a value that moved.
//! - [`decode`]: the bytes back, every length and index checked once; `encode(decode(b)) == b`.
//! - [`Source`]: the record's source digest, what it read, in the order read: the lock's bytes
//!   (which pin every dependency's sources, so their manifests are covered by it), each
//!   workspace manifest and listing the layout read, the resolver and lock-bound checkout
//!   facts, the target and host descriptions, the ask,
//!   and the toolchain's id when the sysroot's units are joined. The driver keys the task by it
//!   (its key is H(tool, kind, subject, source)); the record is valid by that key.

#![blaze::sans_io]

mod resolution;

use core::fmt;

use blaze_ids::{ContentId, Hasher};
use blaze_manifest::layout::Entry;
use blaze_manifest::lock::LockId;
use blaze_own::{Alloc, AllocFailure, String};
use edition::{Edition, PackageEdition};

use crate::resolve::unit_cfg;
use crate::{Ask, CfgAtom, ExtraUnit, HostFeatureSide, LeftOut, LeftOutKind, PackageMeta, Resolver, Scratch, TargetDesc, Text, Unit, UnitDep, UnitGraph, UnitId, UnitKind, try_scratch_capacity};

/// The record's form. A change to it is a new magic; an older one is refused by it.
/// `BUG2`: each package's `CARGO_PKG_*` metadata after the unavailable ids. `BUG3`: no
/// unavailable ids and no `incomplete` flag: a graph is whole or not made (states.md 35).
/// `BUG4`: the targets left out by `required-features` after the metadata.
/// `BUG5`: bit 1 of each unit's flags byte stores `feature_side == HostFeatureSide::Host`.
pub const MAGIC: &[u8; 4] = b"BUG5";
/// v6 invalidates graphs predating canonical target order and feature validation.
pub const SOURCE_DOMAIN: &str = "blaze-unit-graph: what a request's unit graph read, v6";

/// Layout checks the anchor before rebasing a shared target to its package.
/// Only that rebase can contribute parents, all at the start. The record
/// omits the package directory, so it can check spelling but not anchor depth.
fn valid_root(root: &str) -> bool {
    blaze_pack::tree::bad_path(root.trim_start_matches("../")).is_none()
}

fn resolver_tag(resolver: Resolver) -> u8 {
    match resolver {
        Resolver::V1 => 1,
        Resolver::V2 => 2,
        Resolver::V3 => 3,
    }
}

/// A unit whose cfg set is not the one its platform, features and kind make: the graph was
/// not made by [`crate::Resolution`] for these platforms, and its record would not decode to it.
/// The reserved unit ID `u32::MAX` signals a record representation or allocation failure.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct NotItsCfg {
    pub unit: UnitId,
}

impl fmt::Display for NotItsCfg {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.unit.0 == u32::MAX {
            return f.write_str("cannot represent or allocate the unit graph record");
        }
        write!(f, "unit {}'s cfg set is not the one its platform, features and kind make", self.unit.0)
    }
}

enum InvalidRow {
    MetadataOrder,
    OmissionOrder,
    EmptyOmission,
}

impl InvalidRow {
    fn at(self, at: usize) -> RecordRefused {
        let why = match self {
            Self::MetadataOrder => "package metadata not strictly by id",
            Self::OmissionOrder => "left-out targets not strictly by (package, kind, name)",
            Self::EmptyOmission => "a target left out with no feature off",
        };
        RecordRefused { at, why }
    }
}

impl From<InvalidRow> for NotItsCfg {
    fn from(error: InvalidRow) -> Self {
        match error {
            InvalidRow::MetadataOrder | InvalidRow::OmissionOrder | InvalidRow::EmptyOmission => RECORD_FAILURE,
        }
    }
}

/// Validate each ordered column while streaming it, so both readers can reject
/// an invalid key before allocating or visiting the rest of its row.
#[derive(Default)]
struct RecordOrder<'a> {
    meta: Option<LockId>,
    left: Option<(LockId, LeftOutKind, &'a str)>,
}

impl<'a> RecordOrder<'a> {
    fn metadata(&mut self, id: LockId) -> Result<(), InvalidRow> {
        if self.meta.is_some_and(|last| last >= id) {
            return Err(InvalidRow::MetadataOrder);
        }
        self.meta = Some(id);
        Ok(())
    }

    fn omitted(&mut self, package: LockId, kind: LeftOutKind, name: &'a str, off: usize) -> Result<(), InvalidRow> {
        if off == 0 {
            return Err(InvalidRow::EmptyOmission);
        }
        let key = (package, kind, name);
        if self.left.is_some_and(|last| last >= key) {
            return Err(InvalidRow::OmissionOrder);
        }
        self.left = Some(key);
        Ok(())
    }
}

/// The graph's bytes. Each unit's cfg set is not written: it is its platform's atoms (the two
/// platforms are written once), its features and its kind's flags, remade on decode; a unit
/// whose cfg is other than that is [`NotItsCfg`].
pub fn encode<'g, 'r>(graph: &UnitGraph<'g>, target: &TargetDesc<'g>, host: &TargetDesc<'g>, alloc: Alloc<'r>) -> Result<Scratch<'r, u8>, NotItsCfg> {
    let refused = RECORD_FAILURE;
    let bytes = try_scratch_capacity(1024, alloc)?;
    let mut w = Writer(bytes);
    w.bytes(MAGIC)?;
    w.u8(resolver_tag(graph.resolver))?;
    for desc in [target, host] {
        // Both readers require strictly increasing platform atoms.
        if !desc.cfg.as_slice().windows(2).all(|pair| matches!(pair, [a, b] if a < b)) {
            return Err(refused);
        }
        w.text(&desc.triple)?;
        w.count(desc.cfg.len())?;
        for atom in desc.cfg.iter() {
            w.atom(atom)?;
        }
    }
    w.count(graph.units.len())?;
    // The same walk as decode checks bounds on both dependency and script
    // edges before following them, including the reserved no-script sentinel.
    if crate::cycle(graph.units.as_slice(), alloc)?.is_some() {
        return Err(refused);
    }
    // count has already established that every position fits a non-sentinel UnitId.
    for (at, unit) in (0..u32::MAX).zip(graph.units.iter()) {
        let desc = if unit.for_host { host } else { target };
        if !cfg_is(unit, desc) {
            return Err(NotItsCfg { unit: UnitId(at) });
        }
        w.u32(unit.package.0)?;
        w.text(&unit.name)?;
        w.text(&unit.version)?;
        match &unit.kind {
            UnitKind::Lib => w.u8(0)?,
            UnitKind::ProcMacro => w.u8(1)?,
            UnitKind::Bin(name) => {
                w.u8(2)?;
                w.text(name)?;
            }
            UnitKind::BuildScript => w.u8(3)?,
            UnitKind::Test { bin: None } => w.u8(4)?,
            UnitKind::Test { bin: Some(name) } => {
                w.u8(5)?;
                w.text(name)?;
            }
            // The target's name, then its flags and required features: all in the record, so
            // two targets of one package, or one whose `harness` changed, are two records.
            UnitKind::IntegrationTest(extra) => w.extra(6, extra)?,
            UnitKind::Example(extra) => w.extra(7, extra)?,
            UnitKind::Bench(extra) => w.extra(8, extra)?,
        }
        w.u8(u8::from(unit.for_host) | (u8::from(unit.feature_side == HostFeatureSide::Host) << 1))?;
        match unit.edition.blaze {
            Some(blaze) => {
                // The manifest spelling alone determines syntax on decode.
                if unit.edition.syntax != blaze.rust() {
                    return Err(refused);
                }
                w.u8(1)?;
                w.text(blaze.manifest())?;
            }
            None => {
                w.u8(0)?;
                w.u16(u16::try_from(unit.edition.syntax.number())?)?;
            }
        }
        w.text(&unit.crate_name)?;
        if !valid_root(&unit.root) {
            return Err(refused);
        }
        w.text(&unit.root)?;
        w.count(unit.features.len())?;
        for feature in unit.features.iter() {
            w.text(feature)?;
        }
        w.count(unit.deps.len())?;
        for dep in unit.deps.iter() {
            w.text(&dep.name)?;
            w.u32(dep.unit.0)?;
        }
        w.u32(unit.build_script.map_or(u32::MAX, |id| id.0))?;
        match &unit.links {
            None => w.u8(0)?,
            Some(links) => {
                w.u8(1)?;
                w.text(links)?;
            }
        }
    }
    // Each package's metadata (`CARGO_PKG_*`), by id: what a crate's environment reads.
    let mut order = RecordOrder::default();
    w.count(graph.meta.len())?;
    for (id, meta) in graph.meta.iter() {
        order.metadata(*id)?;
        w.u32(id.0)?;
        for value in meta.values() {
            w.text(value)?;
        }
    }
    // The targets left out by `required-features`, in the graph's order.
    w.count(graph.left_out.len())?;
    for left in graph.left_out.iter() {
        order.omitted(left.package, left.kind, left.name.as_str(), left.off.len())?;
        w.u32(left.package.0)?;
        w.text(&left.package_name)?;
        w.u8(match left.kind {
            LeftOutKind::Bin => 0,
            LeftOutKind::Test => 1,
            LeftOutKind::Example => 2,
            LeftOutKind::Bench => 3,
        })?;
        w.text(&left.name)?;
        w.count(left.off.len())?;
        for feature in left.off.iter() {
            w.text(feature)?;
        }
    }
    Ok(w.0)
}

fn is_test(kind: &UnitKind<'_>) -> bool {
    crate::extra::has_test_cfg(kind)
}

fn sorted<T: Ord>(values: &[T]) -> bool {
    values.iter().zip(values.iter().skip(1)).all(|(a, b)| a <= b)
}

fn strictly_sorted_atoms(atoms: &[CfgAtom<'_>]) -> bool {
    atoms.iter().zip(atoms.iter().skip(1)).all(|(a, b)| a < b)
}

/// Whether `unit`'s cfg is the exact sorted, deduplicated set [`crate::resolve::unit_cfg`] makes
/// on `desc`, verified in-place with zero heap allocations.
fn cfg_is<'a>(unit: &Unit<'a>, desc: &TargetDesc<'a>) -> bool {
    // `unit_cfg` always produces strictly sorted, deduplicated atoms.
    if !unit.cfg.as_slice().windows(2).all(|pair| matches!(pair, [a, b] if a < b)) {
        return false;
    }
    let test = is_test(&unit.kind);
    let unwinds = crate::resolve::ignores_profile_panic(&unit.kind);
    let proc_macro = unit.kind == UnitKind::ProcMacro;
    let has_unit_atom = |name: &str, value: Option<&str>| {
        unit.cfg.as_slice()
            .binary_search_by(|atom| atom.name.as_str().cmp(name).then_with(|| atom.value.as_deref().cmp(&value)))
            .is_ok()
    };
    // 1. Every atom `unit_cfg` emits must be present in `unit.cfg`.
    for atom in desc.cfg.iter() {
        if unwinds && atom.name.as_str() == crate::resolve::PANIC_KEY {
            continue;
        }
        if !has_unit_atom(atom.name.as_str(), atom.value.as_deref()) {
            return false;
        }
    }
    if unwinds && !has_unit_atom(crate::resolve::PANIC_KEY, Some("unwind")) {
        return false;
    }
    for feature in unit.features.iter() {
        if !has_unit_atom("feature", Some(feature.as_str())) {
            return false;
        }
    }
    if !has_unit_atom("debug_assertions", None) {
        return false;
    }
    if test && !has_unit_atom("test", None) {
        return false;
    }
    if proc_macro && !has_unit_atom("proc_macro", None) {
        return false;
    }
    // 2. Every atom present in `unit.cfg` must be justified by one of the sources above.
    // Stage-0's structural slice comparison cannot use Text's lexical Ord.
    // Compare the same string views as the binary search below.
    let features_sorted = unit.features.as_slice().windows(2)
        .all(|pair| matches!(pair, [a, b] if a.as_str() <= b.as_str()));
    for atom in unit.cfg.iter() {
        let name = atom.name.as_str();
        let val = atom.value.as_deref();
        let expected = (name == "debug_assertions" && val.is_none())
            || (test && name == "test" && val.is_none())
            || (proc_macro && name == "proc_macro" && val.is_none())
            || (unwinds && name == crate::resolve::PANIC_KEY && val == Some("unwind"))
            || (name == "feature"
                && val.is_some_and(|f| {
                    if features_sorted {
                        unit.features.as_slice().binary_search_by(|feat| feat.as_str().cmp(f)).is_ok()
                    } else {
                        unit.features.iter().any(|feat| feat.as_str() == f)
                    }
                }))
            || (!(unwinds && name == crate::resolve::PANIC_KEY) && desc.cfg.as_slice().binary_search(atom).is_ok());
        if !expected {
            return false;
        }
    }
    true
}

/// Bytes that are not a unit graph's record: where, and what is wrong there.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RecordRefused {
    pub at: usize,
    pub why: &'static str,
}

impl fmt::Display for RecordRefused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "not a unit graph's record at byte {}: {}", self.at, self.why)
    }
}

/// A record read back: the graph and the two platforms it was made for.
pub struct Decoded<'a> {
    pub graph: UnitGraph<'a>,
    pub target: TargetDesc<'a>,
    pub host: TargetDesc<'a>,
}

/// The graph of a record's bytes, every length, tag and unit index checked.
pub fn decode<'a>(bytes: &[u8], alloc: Alloc<'a>) -> Result<Decoded<'a>, RecordRefused> {
    let mut r = Reader { bytes, at: 0, alloc };
    if r.take(4)? != MAGIC {
        return Err(RecordRefused { at: 0, why: "another magic (an older form, or not a record)" });
    }
    let resolver = match r.u8()? {
        1 => Resolver::V1,
        2 => Resolver::V2,
        3 => Resolver::V3,
        _ => return r.refuse("no such resolver"),
    };
    let target = r.platform()?;
    let host = r.platform()?;
    let n = r.count(38)?;
    let mut units: Scratch<'a, Unit<'a>> = r.column(n)?;
    for _ in 0..n {
        let package = LockId(r.u32()?);
        let name = r.text()?;
        let version = r.text()?;
        let kind = match r.u8()? {
            0 => UnitKind::Lib,
            1 => UnitKind::ProcMacro,
            2 => UnitKind::Bin(r.text()?),
            3 => UnitKind::BuildScript,
            4 => UnitKind::Test { bin: None },
            5 => UnitKind::Test { bin: Some(r.text()?) },
            tag @ 6..=8 => {
                let name = r.text()?;
                let flags = r.u8()?;
                if flags > 3 {
                    return r.refuse("unknown target flags");
                }
                let nr = r.count(4)?;
                let mut required_features: Scratch<'a, Text<'a>> = r.column(nr)?;
                for _ in 0..nr {
                    required_features.push(r.text()?);
                }
                let extra = ExtraUnit { name, harness: flags & 1 != 0, test: flags & 2 != 0, required_features };
                match tag {
                    6 => UnitKind::IntegrationTest(extra),
                    7 => UnitKind::Example(extra),
                    _ => UnitKind::Bench(extra),
                }
            }
            _ => return r.refuse("no such unit kind"),
        };
        let flags = r.u8()?;
        if flags > 3 {
            return r.refuse("unknown unit flags");
        }
        let edition = r.edition_ref()?;
        let crate_name = r.text()?;
        let root = r.root()?;
        let root = r.owned(root)?;
        let nf = r.count(4)?;
        let mut features: Scratch<'a, Text<'a>> = r.column(nf)?;
        for _ in 0..nf {
            features.push(r.text()?);
        }
        let for_host = flags & 1 != 0;
        let feature_side = if flags & 2 != 0 { HostFeatureSide::Host } else { HostFeatureSide::Target };
        let desc = if for_host { &host } else { &target };
        let cfg = unit_cfg(desc, features.as_slice(), is_test(&kind), crate::resolve::ignores_profile_panic(&kind), kind == UnitKind::ProcMacro, alloc)
            .map_err(|error| r.allocation(error, "cannot allocate unit cfg"))?;
        let nd = r.count(8)?;
        let mut deps: Scratch<'a, UnitDep<'a>> = r.column(nd)?;
        for _ in 0..nd {
            let name = r.text()?;
            let unit = r.unit(n)?;
            deps.push(UnitDep { name, unit });
        }
        let build_script = match r.u32()? {
            u32::MAX => None,
            id if usize::try_from(id).is_ok_and(|index| index < n) => Some(UnitId(id)),
            _ => return r.refuse("a build script past the last unit"),
        };
        let links = match r.u8()? {
            0 => None,
            1 => Some(r.text()?),
            _ => return r.refuse("a links tag"),
        };
        units.push(Unit {
            package,
            name,
            version,
            kind,
            for_host,
            feature_side,
            edition,
            crate_name,
            root,
            features,
            cfg,
            deps,
            build_script,
            links,
        });
    }
    let mut order = RecordOrder::default();
    let nm = r.count(36)?;
    let mut meta: Scratch<'a, (LockId, PackageMeta<'a>)> = r.column(nm)?;
    for _ in 0..nm {
        let id = LockId(r.u32()?);
        order.metadata(id).map_err(|error| error.at(r.at))?;
        let mut values: [Text<'a>; 8] = core::array::from_fn(|_| String::new_in(alloc));
        for value in values.iter_mut() {
            *value = r.text()?;
        }
        meta.push((id, PackageMeta::new(values)));
    }
    let nl = r.count(21)?;
    let mut left_out: Scratch<'a, LeftOut<'a>> = r.column(nl)?;
    for _ in 0..nl {
        let package = LockId(r.u32()?);
        let package_name = r.text()?;
        let kind = match r.u8()? {
            0 => LeftOutKind::Bin,
            1 => LeftOutKind::Test,
            2 => LeftOutKind::Example,
            3 => LeftOutKind::Bench,
            _ => return r.refuse("no such left-out target kind"),
        };
        let name = r.str_ref()?;
        let no = r.count(4)?;
        order.omitted(package, kind, name, no).map_err(|error| error.at(r.at))?;
        let name = r.owned(name)?;
        let mut off: Scratch<'a, Text<'a>> = r.column(no)?;
        for _ in 0..no {
            off.push(r.text()?);
        }
        left_out.push(LeftOut { package, package_name, kind, name, off });
    }
    if r.at != bytes.len() {
        return r.refuse("bytes after the record");
    }
    if crate::cycle(units.as_slice(), alloc).map_err(|error| r.allocation(error, "cannot allocate cycle walk"))?.is_some() {
        return r.refuse("cycle in unit dependencies");
    }
    Ok(Decoded { graph: UnitGraph { units, resolver, meta, left_out }, target, host })
}

/// Borrowed target kind returned by [`scan_units`] with zero string or cfg allocations.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ScannedKind<'b> {
    Lib,
    ProcMacro,
    Bin(&'b str),
    BuildScript,
    Test { bin: Option<&'b str> },
    IntegrationTest { name: &'b str, harness: bool, test: bool, required_features_met: bool },
    Example { name: &'b str, harness: bool, test: bool, required_features_met: bool },
    Bench { name: &'b str, harness: bool, test: bool, required_features_met: bool },
}

impl ScannedKind<'_> {
    /// Whether this unit kind carries `#[cfg(test)]`, matching `extra::has_test_cfg`.
    pub const fn has_test_cfg(&self) -> bool {
        match *self {
            ScannedKind::Test { .. } => true,
            ScannedKind::IntegrationTest { harness, .. } | ScannedKind::Bench { harness, .. } => harness,
            ScannedKind::Lib | ScannedKind::ProcMacro | ScannedKind::Bin(_) | ScannedKind::BuildScript | ScannedKind::Example { .. } => false,
        }
    }
}

/// Lightweight zero-copy view of one unit decoded by [`scan_units`], carrying every field needed
/// for binary/test target selection and `MemberUnitIndex` resolution without allocating `unit_cfg`,
/// `deps`, `meta`, `left_out`, or per-unit strings.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ScannedUnit<'b> {
    pub index: usize,
    pub name: &'b str,
    pub version: &'b str,
    pub kind: ScannedKind<'b>,
    pub for_host: bool,
    pub edition: PackageEdition,
    pub crate_name: &'b str,
    pub root: &'b str,
    pub has_test_cfg: bool,
    pub has_build_script: bool,
}

/// Zero-copy, zero-excess-alloc scan of a `BUG5` unit-graph record: validates the entire record
/// (magic, version, platforms, unit indices, UTF-8, metadata order, left-out order, trailing
/// bytes) while borrowing every string directly from `bytes` and skipping `unit_cfg`, `deps`,
/// `meta`, and `left_out` allocations. Only [`decode`] checks the graph for cycles.
pub fn scan_units<'b, 'a>(bytes: &'b [u8], alloc: Alloc<'a>) -> Result<Scratch<'a, ScannedUnit<'b>>, RecordRefused> {
    let mut r = Reader { bytes, at: 0, alloc };
    if r.take(4)? != MAGIC {
        return Err(RecordRefused { at: 0, why: "another magic (an older form, or not a record)" });
    }
    match r.u8()? {
        1..=3 => {}
        _ => return r.refuse("no such resolver"),
    }
    let target_has_test = r.skip_platform()?;
    let host_has_test = r.skip_platform()?;
    let n = r.count(38)?;
    let mut units: Scratch<'a, ScannedUnit<'b>> = r.column(n)?;
    let mut req_scratch = crate::scratch(alloc);
    let mut feat_scratch = crate::scratch(alloc);
    for index in 0..n {
        let _package = r.u32()?;
        let name = r.str_ref()?;
        let version = r.str_ref()?;
        req_scratch.clear();
        let kind_tag = r.u8()?;
        let mut extra_info: Option<(u8, &'b str, bool, bool)> = None;
        let simple_kind = match kind_tag {
            0 => Some(ScannedKind::Lib),
            1 => Some(ScannedKind::ProcMacro),
            2 => Some(ScannedKind::Bin(r.str_ref()?)),
            3 => Some(ScannedKind::BuildScript),
            4 => Some(ScannedKind::Test { bin: None }),
            5 => Some(ScannedKind::Test { bin: Some(r.str_ref()?) }),
            tag @ 6..=8 => {
                let target_name = r.str_ref()?;
                let flags = r.u8()?;
                if flags > 3 {
                    return r.refuse("unknown target flags");
                }
                let nr = r.count(4)?;
                with alloc = alloc {
                    req_scratch.values_mut().try_reserve(nr).map_err(|error| r.allocation(error, "cannot allocate feature scan"))?;
                    for _ in 0..nr {
                        let required = r.str_ref()?;
                        // Resolution::required_off already checked dep/feature before
                        // admitting this target. Only local names occur in unit.features.
                        if !required.split_once('/').is_some_and(|(dep, feature)| {
                            !dep.is_empty() && !feature.is_empty() && !feature.contains('/')
                        }) {
                            req_scratch.push(required);
                        }
                    }
                }
                extra_info = Some((tag, target_name, flags & 1 != 0, flags & 2 != 0));
                None
            }
            _ => return r.refuse("no such unit kind"),
        };
        let flags = r.u8()?;
        if flags > 3 {
            return r.refuse("unknown unit flags");
        }
        let for_host = flags & 1 != 0;
        let edition = r.edition_ref()?;
        let crate_name = r.str_ref()?;
        let root = r.root()?;
        let nf = r.count(4)?;
        let required_features_met = if req_scratch.is_empty() {
            for _ in 0..nf {
                r.str_ref()?;
            }
            true
        } else {
            feat_scratch.clear();
            with alloc = alloc {
                feat_scratch.values_mut().try_reserve(nf).map_err(|error| r.allocation(error, "cannot allocate feature scan"))?;
                for _ in 0..nf {
                    feat_scratch.push(r.str_ref()?);
                }
            }
            // Resolution sorts features, but encode also accepts hand-built graphs.
            // Order only the borrowed scratch column before searching it.
            if !feat_scratch.as_slice().windows(2).all(|pair| matches!(pair, [a, b] if a <= b)) {
                feat_scratch.as_mut_slice().sort_unstable();
            }
            req_scratch.iter().all(|f| feat_scratch.as_slice().binary_search(f).is_ok())
        };
        let kind = match (simple_kind, extra_info) {
            (Some(k), None) => k,
            (Some(_), Some(_)) => return r.refuse("conflicting unit kinds"),
            (None, Some((6, target_name, harness, test))) => ScannedKind::IntegrationTest { name: target_name, harness, test, required_features_met },
            (None, Some((7, target_name, harness, test))) => ScannedKind::Example { name: target_name, harness, test, required_features_met },
            (None, Some((_, target_name, harness, test))) => ScannedKind::Bench { name: target_name, harness, test, required_features_met },
            (None, None) => return r.refuse("no such unit kind"),
        };
        let has_test_cfg = (if for_host { host_has_test } else { target_has_test }) || kind.has_test_cfg();
        let nd = r.count(8)?;
        for _ in 0..nd {
            r.str_ref()?;
            r.unit(n)?;
        }
        let has_build_script = match r.u32()? {
            u32::MAX => false,
            id if usize::try_from(id).is_ok_and(|u| u < n) => true,
            _ => return r.refuse("a build script past the last unit"),
        };
        match r.u8()? {
            0 => {}
            1 => {
                r.str_ref()?;
            }
            _ => return r.refuse("a links tag"),
        }
        units.push(ScannedUnit { index, name, version, kind, for_host, edition, crate_name, root, has_test_cfg, has_build_script });
    }
    let nm = r.count(36)?;
    let mut order = RecordOrder::default();
    for _ in 0..nm {
        let id = LockId(r.u32()?);
        order.metadata(id).map_err(|error| error.at(r.at))?;
        for _ in 0..8 {
            r.str_ref()?;
        }
    }
    let nl = r.count(21)?;
    for _ in 0..nl {
        let package = LockId(r.u32()?);
        let _package_name = r.str_ref()?;
        let kind = match r.u8()? {
            0 => LeftOutKind::Bin,
            1 => LeftOutKind::Test,
            2 => LeftOutKind::Example,
            3 => LeftOutKind::Bench,
            _ => return r.refuse("no such left-out target kind"),
        };
        let name = r.str_ref()?;
        let no = r.count(4)?;
        order.omitted(package, kind, name, no).map_err(|error| error.at(r.at))?;
        for _ in 0..no {
            r.str_ref()?;
        }
    }
    if r.at != bytes.len() {
        return r.refuse("bytes after the record");
    }
    Ok(units)
}

/// The digest of what a request's unit graph read: the record's source.
pub struct Source(Hasher);

impl Default for Source {
    fn default() -> Source {
        Source::new()
    }
}

impl Source {
    pub fn new() -> Source {
        Source(Hasher::new(SOURCE_DOMAIN))
    }

    /// The lock's bytes: they pin each dependency's sources (a crate's SHA-256, a git commit),
    /// so the manifests read from those records are covered by it.
    pub fn lock(&mut self, bytes: &[u8]) -> &mut Source {
        self.0.part(b"lock").part(bytes);
        self
    }

    /// The digest of everything the workspace's layout read, when another task (the driver's
    /// `Units`) read it: in place of [`Source::manifest`] and [`Source::listing`] one by one.
    pub fn workspace(&mut self, digest: &[u8; 32]) -> &mut Source {
        self.0.part(b"workspace").part(digest);
        self
    }

    /// A workspace manifest the layout read (`None`: there was none at `path`).
    pub fn manifest(&mut self, path: &str, text: Option<&str>) -> &mut Source {
        self.0.part(b"manifest").part(path.as_bytes());
        match text {
            Some(text) => self.0.part(b"some").part(text.as_bytes()),
            None => self.0.part(b"none"),
        };
        self
    }

    /// A workspace directory listing the layout read (`None`: no such directory).
    pub fn listing(&mut self, dir: &str, entries: Option<&[Entry<'_>]>) -> &mut Source {
        self.0.part(b"listing").part(dir.as_bytes());
        match entries {
            Some(entries) => {
                self.count(entries.len());
                for e in entries {
                    self.0.part(e.name.as_bytes()).part(&[u8::from(e.is_dir)]);
                }
            }
            None => {
                self.0.part(b"none");
            }
        }
        self
    }

    /// The target's or the host's description (`role`: `"target"` or `"host"`).
    pub fn platform(&mut self, role: &str, desc: &TargetDesc<'_>) -> &mut Source {
        let TargetDesc { triple, cfg } = desc;
        self.0.part(role.as_bytes()).part(triple.as_bytes());
        self.count(cfg.len());
        for CfgAtom { name, value } in cfg.iter() {
            self.0.part(name.as_bytes());
            match value {
                Some(v) => self.0.part(b"=").part(v.as_bytes()),
                None => self.0.part(b"flag"),
            };
        }
        self
    }

    /// What was asked: the roots (positions in the lock, which the lock's bytes fix), the
    /// features and the flags.
    pub fn ask(&mut self, ask: &Ask<'_>) -> &mut Source {
        let Ask { roots, features, all_features, no_default_features, tests } = ask;
        self.0.part(b"ask");
        self.count(roots.len());
        for root in roots.iter() {
            self.0.part(&root.0.to_le_bytes());
        }
        self.texts(features.as_slice());
        self.0.part(&[u8::from(*all_features), u8::from(*no_default_features), u8::from(*tests)]);
        self
    }

    /// The toolchain's id, when the sysroot's units are joined.
    pub fn toolchain(&mut self, id: &[u8; 32]) -> &mut Source {
        self.0.part(b"toolchain").part(id);
        self
    }

    pub fn finish(&self) -> ContentId {
        self.0.finish()
    }
}

struct Writer<'a>(Scratch<'a, u8>);

const RECORD_FAILURE: NotItsCfg = NotItsCfg { unit: UnitId(u32::MAX) };

// The public encoder reserves one ID for all failures outside a particular
// unit's cfg. Keep that contract in one place, including allocation overflow.
impl From<AllocFailure> for NotItsCfg {
    fn from(error: AllocFailure) -> Self {
        match error {
            AllocFailure::CapacityOverflow { .. } | AllocFailure::Refused { .. } => RECORD_FAILURE,
        }
    }
}

impl From<core::num::TryFromIntError> for NotItsCfg {
    fn from(_: core::num::TryFromIntError) -> Self {
        RECORD_FAILURE
    }
}

impl Writer<'_> {
    fn bytes(&mut self, bytes: &[u8]) -> Result<(), NotItsCfg> {
        with alloc = self.0.alloc() {
            self.0.values_mut().try_extend_from_slice(bytes)?;
            Ok(())
        }
    }

    fn u8(&mut self, v: u8) -> Result<(), NotItsCfg> {
        self.bytes(&[v])
    }

    fn u16(&mut self, v: u16) -> Result<(), NotItsCfg> {
        self.bytes(&v.to_le_bytes())
    }

    fn u32(&mut self, v: u32) -> Result<(), NotItsCfg> {
        self.bytes(&v.to_le_bytes())
    }

    fn count(&mut self, len: usize) -> Result<(), NotItsCfg> {
        self.u32(u32::try_from(len)?)
    }

    fn text(&mut self, s: &str) -> Result<(), NotItsCfg> {
        self.count(s.len())?;
        self.bytes(s.as_bytes())
    }

    fn atom(&mut self, atom: &CfgAtom<'_>) -> Result<(), NotItsCfg> {
        self.text(&atom.name)?;
        match &atom.value {
            None => self.u8(0),
            Some(value) => {
                self.u8(1)?;
                self.text(value)
            }
        }
    }

    fn extra(&mut self, tag: u8, extra: &ExtraUnit<'_>) -> Result<(), NotItsCfg> {
        self.u8(tag)?;
        self.text(&extra.name)?;
        self.u8(u8::from(extra.harness) | (u8::from(extra.test) << 1))?;
        self.count(extra.required_features.len())?;
        for feature in extra.required_features.iter() {
            self.text(feature)?;
        }
        Ok(())
    }
}

struct Reader<'b, 'a> {
    bytes: &'b [u8],
    at: usize,
    alloc: Alloc<'a>,
}

impl<'b, 'a> Reader<'b, 'a> {
    fn refuse<T>(&self, why: &'static str) -> Result<T, RecordRefused> {
        Err(RecordRefused { at: self.at, why })
    }

    fn allocation(&self, error: AllocFailure, refused: &'static str) -> RecordRefused {
        let why = match error {
            AllocFailure::CapacityOverflow { .. } => "record allocation exceeds addressable capacity",
            AllocFailure::Refused { .. } => refused,
        };
        RecordRefused { at: self.at, why }
    }

    fn take(&mut self, n: usize) -> Result<&'b [u8], RecordRefused> {
        let Some(end) = self.at.checked_add(n) else {
            return self.refuse("record offset overflow");
        };
        let Some(bytes) = self.bytes.get(self.at..end) else {
            return self.refuse("cut short");
        };
        self.at = end;
        Ok(bytes)
    }

    fn fixed<const N: usize>(&mut self) -> Result<[u8; N], RecordRefused> {
        let mut bytes = [0; N];
        bytes.copy_from_slice(self.take(N)?);
        Ok(bytes)
    }

    fn u8(&mut self) -> Result<u8, RecordRefused> {
        Ok(u8::from_le_bytes(self.fixed()?))
    }

    fn u16(&mut self) -> Result<u16, RecordRefused> {
        Ok(u16::from_le_bytes(self.fixed()?))
    }

    fn u32(&mut self) -> Result<u32, RecordRefused> {
        Ok(u32::from_le_bytes(self.fixed()?))
    }

    /// Validate the minimum wire size of all elements before reserving a column.
    fn count(&mut self, min_bytes: usize) -> Result<usize, RecordRefused> {
        let Ok(n) = usize::try_from(self.u32()?) else { return self.refuse("a count past usize") };
        if n.checked_mul(min_bytes).is_some_and(|size| size <= self.bytes.len().saturating_sub(self.at)) {
            Ok(n)
        } else {
            self.refuse("a count past the record's end")
        }
    }

    fn column<T>(&self, n: usize) -> Result<Scratch<'a, T>, RecordRefused> {
        try_scratch_capacity(n, self.alloc).map_err(|error| self.allocation(error, "cannot allocate record column"))
    }

    fn str_ref(&mut self) -> Result<&'b str, RecordRefused> {
        let Ok(n) = usize::try_from(self.u32()?) else { return self.refuse("a string length past usize") };
        let at = self.at;
        let bytes = self.take(n)?;
        match core::str::from_utf8(bytes) {
            Ok(s) => Ok(s),
            Err(error) => Err(RecordRefused { at: at + error.valid_up_to(), why: "text that is not UTF-8" }),
        }
    }

    fn root(&mut self) -> Result<&'b str, RecordRefused> {
        let at = self.at;
        let path = self.str_ref()?;
        if !valid_root(path) {
            return Err(RecordRefused { at, why: "invalid package-relative unit root" });
        }
        Ok(path)
    }

    fn text(&mut self) -> Result<Text<'a>, RecordRefused> {
        let s = self.str_ref()?;
        self.owned(s)
    }

    fn owned(&self, s: &str) -> Result<Text<'a>, RecordRefused> {
        String::try_from_str_in(s, self.alloc).map_err(|error| self.allocation(error, "cannot allocate record text"))
    }

    /// Validates a platform section without allocating strings, returning whether the platform's
    /// cfg atoms already include bare `test`.
    fn skip_platform(&mut self) -> Result<bool, RecordRefused> {
        let _triple = self.str_ref()?;
        let n = self.count(5)?;
        let mut last: Option<(&'b str, Option<&'b str>)> = None;
        let mut has_test = false;
        for _ in 0..n {
            let name = self.str_ref()?;
            let value = match self.u8()? {
                0 => None,
                1 => Some(self.str_ref()?),
                _ => return self.refuse("a cfg atom's value tag"),
            };
            if last.is_some_and(|prev| prev >= (name, value)) {
                return self.refuse("a platform's atoms out of order");
            }
            last = Some((name, value));
            if name == "test" && value.is_none() {
                has_test = true;
            }
        }
        Ok(has_test)
    }

    fn edition_ref(&mut self) -> Result<PackageEdition, RecordRefused> {
        let at = self.at;
        match self.u8()? {
            0 => {
                let syntax = match self.u16()? {
                    2015 => Edition::Edition2015,
                    2018 => Edition::Edition2018,
                    2021 => Edition::Edition2021,
                    2024 => Edition::Edition2024,
                    _ => return Err(RecordRefused { at, why: "no such Rust edition" }),
                };
                Ok(PackageEdition { syntax, blaze: None })
            }
            1 => {
                let written = self.str_ref()?;
                match PackageEdition::of_manifest(written) {
                    Ok(edition) if edition.blaze.is_some() => Ok(edition),
                    Ok(_) | Err(_) => Err(RecordRefused { at, why: "no such blaze edition" }),
                }
            }
            _ => Err(RecordRefused { at, why: "an edition's tag" }),
        }
    }

    /// A platform: its triple and its atoms, which must be sorted and distinct.
    fn platform(&mut self) -> Result<TargetDesc<'a>, RecordRefused> {
        let triple = self.text()?;
        let n = self.count(5)?;
        let mut cfg: Scratch<'a, CfgAtom<'a>> = self.column(n)?;
        for _ in 0..n {
            let name = self.text()?;
            let value = match self.u8()? {
                0 => None,
                1 => Some(self.text()?),
                _ => return self.refuse("a cfg atom's value tag"),
            };
            let atom = CfgAtom { name, value };
            if cfg.as_slice().last().is_some_and(|last| *last >= atom) {
                return self.refuse("a platform's atoms out of order");
            }
            cfg.push(atom);
        }
        Ok(TargetDesc { triple, cfg })
    }

    fn unit(&mut self, n: usize) -> Result<UnitId, RecordRefused> {
        let id = self.u32()?;
        match usize::try_from(id).is_ok_and(|index| index < n) {
            true => Ok(UnitId(id)),
            false => self.refuse("a dependency past the last unit"),
        }
    }
}

#[cfg(test)]
mod scan_tests {
    use blaze_manifest::lock::LockId;
    use blaze_own::String;
    use edition::{BlazeEdition, Edition, PackageEdition};

    use super::{RecordRefused, ScannedKind, decode, encode, scan_units};
    use crate::resolve::unit_cfg;
    use crate::{CfgAtom, ExtraUnit, HostFeatureSide, LeftOut, LeftOutKind, PackageMeta, Resolver, TargetDesc, Unit, UnitDep, UnitGraph, UnitId, UnitKind, scratch};

    #[test]
    fn encode_refuses_invalid_edges_and_inconsistent_editions() {
        let alloc = blaze_own::testing::heap().alloc();
        let s = |v: &str| String::from_str_in(v, alloc);
        let desc = TargetDesc { triple: s("aarch64-apple-darwin"), cfg: scratch(alloc) };
        let make = |edition, dep, build_script| {
            let mut deps = scratch(alloc);
            if let Some(dep) = dep {
                deps.push(dep);
            }
            let mut units = scratch(alloc);
            units.push(Unit {
                package: LockId(0),
                name: s("app"),
                version: s("1.0.0"),
                kind: UnitKind::Lib,
                for_host: false,
                feature_side: HostFeatureSide::Target,
                edition,
                crate_name: s("app"),
                root: s("src/lib.rs"),
                features: scratch(alloc),
                cfg: crate::must_ok(
                    unit_cfg(&desc, &[], test: false, unwinds: false, proc_macro: false, alloc: alloc),
                    "lib cfg",
                ),
                deps,
                build_script,
                links: None,
            });
            let graph = UnitGraph { units, resolver: Resolver::V3, meta: scratch(alloc), left_out: scratch(alloc) };
            encode(&graph, target: &desc, host: &desc, alloc: alloc)
        };
        for blaze in BlazeEdition::ALL {
            let edition = PackageEdition { syntax: blaze.rust(), blaze: Some(blaze) };
            let bytes = crate::must_ok(make(edition, None, None), "consistent edition");
            let back = crate::must_ok(decode(bytes.as_slice(), alloc), "consistent graph");
            assert_eq!(back.graph.units.get(0).map(|unit| unit.edition), Some(edition));
            assert!(make(PackageEdition { syntax: Edition::Edition2021, ..edition }, None, None).is_err());
            // Self-cycle, one past the last unit, and the absent-script marker as a real ID.
            for id in [UnitId(0), UnitId(1), UnitId(u32::MAX)] {
                let dep = UnitDep { name: s("dep"), unit: id };
                assert!(make(edition, Some(dep), None).is_err());
                assert!(make(edition, None, Some(id)).is_err());
            }
        }
    }

    #[test]
    fn encode_requires_ordered_metadata_and_justified_omissions() {
        let alloc = blaze_own::testing::heap().alloc();
        let s = |v: &str| String::from_str_in(v, alloc);
        let desc = TargetDesc { triple: s("aarch64-apple-darwin"), cfg: scratch(alloc) };
        let mut graph = UnitGraph { units: scratch(alloc), resolver: Resolver::V3, meta: scratch(alloc), left_out: scratch(alloc) };
        for second in [LockId(0), LockId(1), LockId(2)] {
            graph.meta.clear();
            graph.meta.push((LockId(1), PackageMeta::unstated(alloc)));
            graph.meta.push((second, PackageMeta::unstated(alloc)));
            assert_eq!(encode(&graph, target: &desc, host: &desc, alloc: alloc).is_ok(), second > LockId(1));
        }
        let omitted = |name: &str, features: &[&str]| {
            let mut off = scratch(alloc);
            for &feature in features {
                off.push(s(feature));
            }
            LeftOut { package: LockId(1), package_name: s("app"), kind: LeftOutKind::Bin, name: s(name), off }
        };
        graph.left_out.push(omitted("a", &[]));
        assert!(encode(&graph, target: &desc, host: &desc, alloc: alloc).is_err());
        for second in ["a", "b", "c"] {
            graph.left_out.clear();
            graph.left_out.push(omitted("b", &["feature"]));
            graph.left_out.push(omitted(second, &["feature"]));
            assert_eq!(encode(&graph, target: &desc, host: &desc, alloc: alloc).is_ok(), second > "b");
        }
        let bytes = crate::must_ok(encode(&graph, target: &desc, host: &desc, alloc: alloc), "ordered rows");
        assert!(decode(bytes.as_slice(), alloc).is_ok());
        assert!(scan_units(bytes.as_slice(), alloc).is_ok());
    }

    #[test]
    fn record_text_identifies_the_first_invalid_byte() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut reader = super::Reader { bytes: b"\x03\0\0\0ab\xff", at: 0, alloc };
        assert_eq!(reader.str_ref(), Err(RecordRefused { at: 6, why: "text that is not UTF-8" }));
    }

    #[test]
    fn scan_units_matches_decode_and_refuses_corrupt_records() {
        let alloc = blaze_own::testing::heap().alloc();
        let s = |v: &str| String::from_str_in(v, alloc);
        let target = TargetDesc {
            triple: s("aarch64-apple-darwin"),
            cfg: {
                let mut c = scratch(alloc);
                c.push(CfgAtom { name: s("target_arch"), value: Some(s("aarch64")) });
                c.push(CfgAtom { name: s("unix"), value: None });
                c
            },
        };
        let host = TargetDesc { triple: s("aarch64-apple-darwin"), cfg: scratch(alloc) };
        let ed = PackageEdition { syntax: Edition::Edition2024, blaze: None };

        let make_unit = |kind, name: &str, crate_name: &str, root: &str, for_host: bool, feature_side: HostFeatureSide, feats: &[&str], build_script: Option<UnitId>| {
            let mut features = scratch(alloc);
            for &f in feats {
                features.push(s(f));
            }
            let desc = if for_host { &host } else { &target };
            let cfg = crate::must_ok(unit_cfg(
                desc,
                features.as_slice(),
                crate::extra::has_test_cfg(&kind),
                crate::resolve::ignores_profile_panic(&kind),
                kind == UnitKind::ProcMacro,
                alloc,
            ), "unit cfg");
            Unit {
                package: LockId(0),
                name: s(name),
                version: s("0.1.0"),
                kind,
                for_host,
                feature_side,
                edition: ed,
                crate_name: s(crate_name),
                root: s(root),
                features,
                cfg,
                deps: scratch(alloc),
                build_script,
                links: None,
            }
        };

        let mut units = scratch(alloc);
        units.push(make_unit(UnitKind::BuildScript, "app", "build_script_build", "build.rs", true, HostFeatureSide::Target, &[], None));
        units.push(make_unit(UnitKind::Lib, "app", "app", "src/lib.rs", false, HostFeatureSide::Target, &["alpha"], Some(UnitId(0))));
        units.push(make_unit(UnitKind::Bin(s("cli")), "app", "cli", "src/main.rs", false, HostFeatureSide::Target, &["alpha"], Some(UnitId(0))));
        units.push(make_unit(UnitKind::Test { bin: None }, "app", "app", "src/lib.rs", false, HostFeatureSide::Target, &["alpha"], Some(UnitId(0))));
        units.push(make_unit(
            UnitKind::IntegrationTest(ExtraUnit {
                name: s("it_ok"),
                harness: true,
                test: true,
                required_features: {
                    let mut r = scratch(alloc);
                    r.push(s("alpha"));
                    r.push(s("beta"));
                    r
                },
            }),
            "app",
            "it_ok",
            "tests/it_ok.rs",
            false,
            HostFeatureSide::Target,
            &["alpha", "beta"],
            None,
        ));
        units.push(make_unit(
            UnitKind::IntegrationTest(ExtraUnit {
                name: s("it_missing"),
                harness: false,
                test: true,
                required_features: {
                    let mut r = scratch(alloc);
                    r.push(s("gamma"));
                    r
                },
            }),
            "app",
            "it_missing",
            "tests/it_missing.rs",
            false,
            HostFeatureSide::Target,
            &["alpha"],
            None,
        ));
        // Host-side orphan BuildScript (no server unit) exercises bit 1 (`HostFeatureSide::Host`) round-trip.
        units.push(make_unit(UnitKind::BuildScript, "libc", "build_script_build", "build.rs", true, HostFeatureSide::Host, &["std"], None));
        // Add a dependency edge on unit 1 -> unit 0 to exercise dep skipping.
        units[1].deps.push(UnitDep { name: s("bs"), unit: UnitId(0) });

        let mut graph = UnitGraph { units, resolver: Resolver::V3, meta: scratch(alloc), left_out: scratch(alloc) };
        let encoded = crate::must_ok(encode(&graph, &target, &host, alloc), "encode unit graph");
        let full = crate::must_ok(decode(encoded.as_slice(), alloc), "full decode");
        let scanned = crate::must_ok(scan_units(encoded.as_slice(), alloc), "scan_units");

        assert_eq!(scanned.len(), full.graph.units.len());
        assert_eq!(full.graph.units[0].feature_side, HostFeatureSide::Target);
        assert_eq!(full.graph.host_unit_side(UnitId(0)), HostFeatureSide::Target);
        assert_eq!(full.graph.units[6].feature_side, HostFeatureSide::Host);
        assert_eq!(full.graph.host_unit_side(UnitId(6)), HostFeatureSide::Host);
        for (sc, u) in scanned.iter().zip(full.graph.units.iter()) {
            assert_eq!(sc.name, u.name.as_str());
            assert_eq!(sc.version, u.version.as_str());
            assert_eq!(sc.crate_name, u.crate_name.as_str());
            assert_eq!(sc.root, u.root.as_str());
            assert_eq!(sc.for_host, u.for_host);
            assert_eq!(sc.edition, u.edition);
            assert_eq!(sc.has_build_script, u.build_script.is_some());
            assert_eq!(sc.has_test_cfg, u.cfg.iter().any(|c| c.name == "test" && c.value.is_none()));
        }
        assert_eq!(
            scanned[4].kind,
            ScannedKind::IntegrationTest { name: "it_ok", harness: true, test: true, required_features_met: true }
        );
        assert_eq!(
            scanned[5].kind,
            ScannedKind::IntegrationTest { name: "it_missing", harness: false, test: true, required_features_met: false }
        );

        // Reversing the written feature list changes neither cfg nor target selection.
        graph.units[4].features.as_mut_slice().reverse();
        let reversed = crate::must_ok(encode(&graph, &target, &host, alloc), "unsorted features");
        let rescanned = crate::must_ok(scan_units(reversed.as_slice(), alloc), "scan unsorted features");
        assert_eq!(rescanned[4].kind, scanned[4].kind);

        graph.units[0].root = s("../../shared/build.rs");
        let mut shared = crate::must_ok(encode(&graph, &target, &host, alloc), "shared build script");
        let path = b"../../shared/build.rs";
        let at = crate::must_some(shared.as_slice().windows(path.len()).position(|part| part == path), "encoded root");
        shared[at] = b'/';
        assert!(decode(shared.as_slice(), alloc).is_err());
        assert!(scan_units(shared.as_slice(), alloc).is_err());
        for bad in ["", "../", "src/../build.rs", "src//build.rs", "C:/build.rs", "src\\build.rs", "build\0.rs"] {
            graph.units[0].root = s(bad);
            assert!(encode(&graph, &target, &host, alloc).is_err());
        }

        // Corrupt magic and truncated payload must be refused identically.
        let mut bad_magic = crate::scratch(alloc);
        bad_magic.extend_from_slice(encoded.as_slice());
        bad_magic[0] = b'X';
        assert!(scan_units(bad_magic.as_slice(), alloc).is_err());
        // Refuse after both feature columns have grown, then discard a successful scan.
        let counting = blaze_own::testing::Counting::new(alloc);
        let erased = blaze_own::Erased::new(&counting);
        assert!(scan_units(&encoded[..encoded.len() - 1], erased.handle()).is_err());
        counting.assert_empty();
        assert!(scan_units(encoded.as_slice(), erased.handle()).is_ok());
        counting.assert_empty();
    }

    #[test]
    fn previous_magic_bug4_is_refused() {
        let alloc = blaze_own::testing::heap().alloc();
        let s = |v: &str| String::from_str_in(v, alloc);
        let desc = TargetDesc { triple: s("aarch64-apple-darwin"), cfg: scratch(alloc) };
        let graph = UnitGraph { units: scratch(alloc), resolver: Resolver::V3, meta: scratch(alloc), left_out: scratch(alloc) };
        let mut bytes = crate::must_ok(encode(&graph, &desc, &desc, alloc), "encode empty graph");
        assert_eq!(&bytes[..4], b"BUG5");
        bytes[..4].copy_from_slice(b"BUG4");
        assert_eq!(decode(bytes.as_slice(), alloc).err(), Some(RecordRefused { at: 0, why: "another magic (an older form, or not a record)" }));
        assert_eq!(scan_units(bytes.as_slice(), alloc).err(), Some(RecordRefused { at: 0, why: "another magic (an older form, or not a record)" }));
    }
}
