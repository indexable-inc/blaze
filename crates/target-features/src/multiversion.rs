//! `#[blaze::multiversion]`'s levels (docs/plan/design/simd.md, "`#[blaze::multiversion]`"):
//! which clones a function gets, with which target features, and which one runs on a CPU.
//!
//! A level is written as a CPU of the target's table ([`crate::cpus`]: `x86-64-v3`) or as rustc's
//! feature names, comma-separated (`avx512f,avx512vl`). Lists only add features. Repetitions
//! are idempotent and signed compiler switches such as `+avx,-avx` are invalid.
//! A [`Plan`] is the levels of one function
//! in one unit: each level's set is the unit's with the level's, closed by what each implies; a
//! level that adds nothing to the unit is dropped, so a unit already compiled for the machine it
//! runs on has no clone. [`Plan::select`] picks the clone to run from the features at hand: those
//! the CPU reports, when the dispatch cell is filled, or those of a calling clone, when one
//! multiversioned function calls another directly.
//!
//! The invariant every user of a plan relies on: a clone is entered only where every feature of
//! its set is present. `select` returns only a clone whose added features are all at hand, and
//! the unit's own are the program's precondition, as they are of every function of the unit.
//!
//! Pure data and pure functions: the front end names the levels (the attribute), the code
//! generator the unit's features, std's detection the CPU's.

use core::fmt;

use blaze_ids::{ContentId, Hasher};
use blaze_own::FixedVec;

use crate::{TargetArch, TargetFeature, TargetFeatureSet, cpus};

/// The most levels one function names: a bound on the clones of one function, well under the
/// code generator's feature sets per process.
pub const MOST_LEVELS: usize = 8;
const _: () = assert!(MOST_LEVELS <= crate::index_from_le_bytes(u16::MAX.to_le_bytes()));

/// What [`Plan::key`] hashes in.
pub const KEY_DOMAIN: &str = "blaze v2 multiversion plan 1";

/// The levels of `#[blaze::multiversion]` with no list, least preferred first. x86 has its
/// three microarchitecture levels past the baseline. Every other target has none: AArch64's
/// baseline has `neon`, and `core::simd` has no scalable vectors for SVE to widen.
pub fn default_levels(arch: TargetArch) -> &'static [&'static str] {
    match arch {
        TargetArch::X86 => &["x86-64-v2", "x86-64-v3", "x86-64-v4"],
        TargetArch::Arm
        | TargetArch::AArch64
        | TargetArch::Hexagon
        | TargetArch::PowerPC
        | TargetArch::Mips
        | TargetArch::Nvptx
        | TargetArch::RiscV
        | TargetArch::Wasm
        | TargetArch::Bpf
        | TargetArch::Xtensa
        | TargetArch::Csky
        | TargetArch::LoongArch
        | TargetArch::IbmZ
        | TargetArch::Sparc
        | TargetArch::M68k
        | TargetArch::Avr
        | TargetArch::Other => &[],
    }
}

/// One clone of a multiversioned function: the level it was named by and what it is compiled
/// with.
#[cfg_attr(not(blaze), derive(Clone, Copy, Debug, PartialEq, Eq))]
pub struct Level<'a> {
    /// The level as the attribute (or [`default_levels`]) wrote it.
    pub name: &'a str,
    /// Every feature the clone's code may use: the unit's and the level's, with what each
    /// implies. Part of the clone's code identity.
    pub features: TargetFeatureSet,
    /// `features` without the unit's: what the CPU must be found to have for the clone to run.
    /// Never empty.
    pub added: TargetFeatureSet,
}

/// Why a function's levels are no plan.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Refusal<'a> {
    /// The requested feature table disagrees with the target triple.
    ArchMismatch { triple: &'a str, arch: TargetArch },
    /// A feature in the baseline belongs to another architecture.
    UnitFeature { triple: &'a str, name: &'static str },
    /// Level `at` (from 0) is empty, or names an empty feature (`"avx2,,fma"`).
    Empty { at: usize },
    /// `name`, in level `level`, is no CPU of the target and no target feature of its arch.
    Unknown { level: &'a str, name: &'a str, triple: &'a str },
    /// A clone cannot change a target-wide setting such as the calling convention.
    InternalOnly { level: &'a str, name: &'static str, reason: &'static str },
    /// Two levels come to one set of features: their clones would be one code under two names.
    Same { first: &'a str, second: &'a str },
    /// More than [`MOST_LEVELS`] levels.
    TooMany { levels: usize },
}

impl fmt::Display for Refusal<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Refusal::ArchMismatch { triple, arch } => write!(
                f,
                "target `{triple}` cannot use the {arch:?} feature table for `#[blaze::multiversion]`"
            ),
            Refusal::UnitFeature { triple, name } => write!(
                f,
                "unit feature `{name}` is unavailable on target `{triple}`"
            ),
            Refusal::Empty { at } => write!(
                f,
                "level {at} of `#[blaze::multiversion]` is empty or names an empty feature: a \
                 level is a CPU (`\"x86-64-v3\"`) or target features (`\"avx2,fma\"`)"
            ),
            Refusal::Unknown { level, name, triple } if level == name => write!(
                f,
                "level `{level}` of `#[blaze::multiversion]` is no CPU of target `{triple}` \
                 (target_features::cpus) and no target feature of its architecture"
            ),
            Refusal::Unknown { level, name, triple } => write!(
                f,
                "`{name}` in level `{level}` of `#[blaze::multiversion]` is no target feature of \
                 target `{triple}`'s architecture"
            ),
            Refusal::InternalOnly { level, name, reason } => write!(
                f,
                "level `{level}` of `#[blaze::multiversion]` cannot enable `{name}`: {reason}"
            ),
            Refusal::Same { first, second } => write!(
                f,
                "levels `{first}` and `{second}` of `#[blaze::multiversion]` enable the same \
                 target features in this unit: each level must add something the others lack"
            ),
            Refusal::TooMany { levels } => write!(
                f,
                "`#[blaze::multiversion]` names {levels} levels; a function has at most \
                 {MOST_LEVELS}"
            ),
        }
    }
}

impl core::error::Error for Refusal<'_> {}

/// What [`Plan::select`] picked.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Selected {
    /// The function as the unit compiles it: no clone's features are all at hand.
    Baseline,
    /// The clone at this index of [`Plan::clones`].
    Clone(usize),
}

/// The clones of one multiversioned function in one unit, in the order its levels were declared:
/// least preferred first.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Plan<'a> {
    arch: TargetArch,
    /// The unit's features with what they imply: the baseline's set.
    unit: TargetFeatureSet,
    clones: FixedVec<Level<'a>, MOST_LEVELS>,
}

impl<'a> Plan<'a> {
    /// Resolve the attribute's levels or the architecture defaults for an empty list.
    /// The inline table borrows name strings, so constructing and cloning plans never
    /// allocates storage for them.
    pub fn new(
        triple: &'a str,
        arch: TargetArch,
        unit: &TargetFeatureSet,
        levels: &[&'a str],
    ) -> Result<Self, Refusal<'a>> {
        // Explicit lists bypass CPU lookup, and some CPU models (Wasm mvp) have
        // no features to resolve. Check the table before either path. A custom
        // target with an unrecognized prefix can still supply its own arch.
        let cpus = cpus::of(triple);
        // A triple's architecture component can differ from cfg(target_arch),
        // particularly on the feature-only cross targets without CPU records.
        let prefix = triple.split_once('-').map_or(triple, |(prefix, _)| prefix);
        let expected = match prefix {
            "i386" | "i486" | "i586" | "i686" | "x86_64h" => TargetArch::X86,
            "aarch64_be" | "aarch64_32" | "arm64" | "arm64e" => TargetArch::AArch64,
            "powerpc64le" | "powerpc64le_elfv2" => TargetArch::PowerPC,
            "bpfel" | "bpfeb" => TargetArch::Bpf,
            "mipsel" | "mips64el" | "mipsisa32r6" | "mipsisa32r6el"
            | "mipsisa64r6" | "mipsisa64r6el" => TargetArch::Mips,
            "sparcv9" => TargetArch::Sparc,
            "armeb" => TargetArch::Arm,
            name if name.strip_prefix("armv")
                .or_else(|| name.strip_prefix("armebv"))
                .or_else(|| name.strip_prefix("thumbv"))
                .is_some_and(|v| v.as_bytes().first().is_some_and(u8::is_ascii_digit)
                    && v.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'.')) => TargetArch::Arm,
            // The ISA suffix can include vector, versioned and multi-letter extensions.
            name if name.starts_with("riscv32") || name.starts_with("riscv64") => TargetArch::RiscV,
            name => TargetArch::from_target_arch(name),
        };
        if expected != arch && (expected != TargetArch::Other || cpus.is_some()) {
            return Err(Refusal::ArchMismatch { triple, arch });
        }
        let levels = if levels.is_empty() { default_levels(arch) } else { levels };
        if levels.len() > MOST_LEVELS {
            return Err(Refusal::TooMany { levels: levels.len() });
        }
        let unit = unit.implied_in(arch);
        // Generic implication keeps foreign bits unchanged. They must never enter
        // a clone as unchecked preconditions or disappear from its dispatch mask.
        for feature in unit.iter() {
            if arch.entry_of(feature).is_none() {
                return Err(Refusal::UnitFeature { triple, name: feature.name() });
            }
        }
        let mut clones: FixedVec<Level<'a>, MOST_LEVELS> = FixedVec::new();
        for (at, &name) in levels.iter().enumerate() {
            let named = level_features(triple, cpus, arch, at, name)?;
            let features = unit.union(&named.implied_in(arch));
            let added: TargetFeatureSet =
                features.iter().filter(|it| !unit.contains(*it)).collect();
            // Check the closed delta for both CPU models and explicit lists. A target-wide
            // setting already present in the unit stays common to every clone.
            for feature in added.iter() {
                let restriction = arch
                    .entry_of(feature)
                    .and_then(|entry| crate::TABLES.internal_only.get(entry))
                    .copied()
                    .ok_or(Refusal::Unknown { level: name, name: feature.name(), triple })?;
                if let Some(reason) = restriction {
                    return Err(Refusal::InternalOnly { level: name, name: feature.name(), reason });
                }
            }
            if added.is_empty() {
                // The unit already has the level: its clone would be the baseline again.
                continue;
            }
            if let Some(first) = clones.iter().find(|level| level.features == features) {
                return Err(Refusal::Same { first: first.name, second: name });
            }
            clones
                .push(Level { name, features, added })
                .map_err(|full| Refusal::TooMany { levels: full.cap + 1 })?;
        }
        Ok(Plan { arch, unit, clones })
    }

    /// The clones, least preferred first. Empty when the unit has every level already.
    pub fn clones(&self) -> &[Level<'a>] {
        &self.clones
    }

    /// The baseline's features: the unit's, with what they imply.
    pub fn unit(&self) -> &TargetFeatureSet {
        &self.unit
    }

    /// The clone to run where the features `has` are present, beside the unit's own: the last
    /// declared one whose added features are all in `has`, else the baseline.
    pub fn select(&self, has: &TargetFeatureSet) -> Selected {
        match self.clones.iter().rposition(|it| has.is_superset(&it.added)) {
            Some(at) => Selected::Clone(at),
            None => Selected::Baseline,
        }
    }

    /// The key of the function's dispatch table: the arch, the baseline's features, and each
    /// clone's level and features in order. Two plans that select differently differ in it.
    pub fn key(&self) -> ContentId {
        let mut hasher = Hasher::new(KEY_DOMAIN);
        hasher.update(&[self.arch.discriminant()]);
        hash_set(&mut hasher, &self.unit);
        // MOST_LEVELS fits u16. Preserve the key's four-byte count.
        hasher.update(&u32::from(crate::table_index(self.clones.len())).to_le_bytes());
        for clone in self.clones() {
            hasher.part(clone.name.as_bytes());
            hash_set(&mut hasher, &clone.features);
        }
        hasher.finish()
    }
}

/// `set` by its features' names, in the order of their bytes, counted.
fn hash_set(hasher: &mut Hasher, set: &TargetFeatureSet) {
    let count: u32 = set.0.array().iter().map(|word| word.count_ones()).sum();
    hasher.update(&count.to_le_bytes());
    for name in set.names() {
        hasher.part(name.as_bytes());
    }
}

/// The features level `name` (the `at`th) names on target `triple`: a CPU's, as rustc gives
/// them, or each feature of a comma-separated list, which must be of `arch`'s table.
fn level_features<'a>(
    triple: &'a str,
    cpus: Option<&cpus::Cpus>,
    arch: TargetArch,
    at: usize,
    name: &'a str,
) -> Result<TargetFeatureSet, Refusal<'a>> {
    if name.is_empty() {
        return Err(Refusal::Empty { at });
    }
    let resolve = |feature: &'a str| {
        TargetFeature::from_name(feature)
            .filter(|&it| arch.entry_of(it).is_some())
            .ok_or(Refusal::Unknown { level: name, name: feature, triple })
    };
    let mut set = TargetFeatureSet::EMPTY;
    if let Some(cpu) = cpus.and_then(|it| it.features(name)) {
        for &feature in cpu {
            // rustc's cfg output also records static CRT linkage on targets such as musl.
            // It is fixed for the program and cannot be dispatched on.
            if feature != "crt-static" {
                set.insert(resolve(feature)?);
            }
        }
        return Ok(set);
    }
    for feature in name.split(',') {
        if feature.is_empty() {
            return Err(Refusal::Empty { at });
        }
        set.insert(resolve(feature)?);
    }
    Ok(set)
}

#[cfg(test)]
mod tests {
    use blaze_own::{Alloc, FixedString, String as OwnString, format_in};
    use blaze_sim::{Config, Tape};

    use super::*;

    /// The tests' allocator: the test heap (D102).
    type H = Alloc<'static>;
    type String = OwnString<H>;

    fn a() -> H {
        blaze_own::testing::heap().alloc()
    }

    const LINUX: &str = "x86_64-unknown-linux-gnu";

    /// A small lattice of x86 features: `avx2` implies `avx`, `fma` implies `avx`, `avx512f`
    /// implies `avx2`, `fma` and `f16c`, and `bmi2`, `popcnt` and `lzcnt` imply nothing here.
    const UNIVERSE: [&str; 7] = ["avx", "avx2", "fma", "avx512f", "bmi2", "popcnt", "lzcnt"];

    fn feature(name: &str) -> TargetFeature {
        TargetFeature::from_name(name).unwrap_or_else(|| panic!("{name} is no target feature"))
    }

    /// The features of [`UNIVERSE`] whose bit is set in `mask`, as written (not closed).
    fn subset(mask: u8) -> TargetFeatureSet {
        let names = UNIVERSE.iter().enumerate().filter(|(at, _)| mask & (1 << at) != 0);
        names.map(|(_, name)| feature(name)).collect()
    }

    /// `mask`'s features as a level: a comma-separated list.
    fn level(mask: u8) -> FixedString<64> {
        let names = UNIVERSE.iter().enumerate().filter(|(at, _)| mask & (1 << at) != 0);
        let mut level = FixedString::new();
        for (at, (_, name)) in names.enumerate() {
            if at > 0 {
                assert!(level.try_push(',').is_ok());
            }
            assert!(level.try_push_str(name).is_ok());
        }
        level
    }

    /// x86-64's baseline, which every unit of the tests has.
    fn baseline() -> TargetFeatureSet {
        ["fxsr", "sse", "sse2", "x87"].into_iter().map(feature).collect()
    }

    fn plan<'a>(unit: &TargetFeatureSet, levels: &[&'a str]) -> Result<Plan<'a>, Refusal<'a>> {
        Plan::new(LINUX, TargetArch::X86, unit, levels)
    }

    /// The oracle, from the plan's public data alone: `selected` is a clone every added feature
    /// of which `has` holds, and no later clone is one; the baseline only when no clone is.
    fn check(plan: &Plan<'_>, has: &TargetFeatureSet, selected: Selected) -> Result<(), String> {
        let supported = |level: &Level<'_>| level.added.iter().all(|it| has.contains(it));
        let best = plan.clones().iter().enumerate().rev().find(|(_, level)| supported(level));
        match selected {
            Selected::Clone(at) => {
                let Some(clone) = plan.clones().get(at) else {
                    return Err(format_in!(a(), "clone {at} of {} was selected", plan.clones().len()));
                };
                if let Some(lacks) = clone.added.iter().find(|it| !has.contains(*it)) {
                    return Err(format_in!(
                        a(),
                        "clone `{}` was selected on a CPU without `{}`",
                        clone.name,
                        lacks.name()
                    ));
                }
                match best {
                    Some((index, best)) if index > at => Err(format_in!(
                        a(),
                        "clone `{}` was selected though `{}`, declared after it, is supported",
                        clone.name,
                        best.name
                    )),
                    Some(_) | None => Ok(()),
                }
            }
            Selected::Baseline => match best {
                Some((_, best)) => Err(format_in!(
                    a(),
                    "the baseline was selected though clone `{}` is supported",
                    best.name
                )),
                None => Ok(()),
            },
        }
    }

    /// A planted bug: the most preferred clone, whatever the CPU has.
    fn select_without_asking(plan: &Plan<'_>, _has: &TargetFeatureSet) -> Selected {
        match plan.clones().len() {
            0 => Selected::Baseline,
            clones => Selected::Clone(clones - 1),
        }
    }

    /// A planted bug: never a clone.
    fn select_the_baseline(_plan: &Plan<'_>, _has: &TargetFeatureSet) -> Selected {
        Selected::Baseline
    }

    /// A drawn case: a unit past the baseline, up to four levels, and what the CPU has (closed
    /// by what it implies, as a CPU's features are). Check valid plans while the names live.
    fn drawn(tape: &Tape, inspect: impl FnOnce(&Plan<'_>, TargetFeatureSet)) {
        let unit = baseline().union(&subset(tape.int_in(0..=127u8, "unit mask")));
        // A level names at least one feature, so masks start at one.
        let names = tape.vec(0..=4, "level masks", |tape| {
            level(tape.int_in(0..=126u8, "level mask") + 1)
        });
        // No levels would ask for the defaults: a drawn plan names its own.
        if names.is_empty() {
            return;
        }
        let mut levels: FixedVec<&str, MOST_LEVELS> = FixedVec::new();
        assert!(levels.try_extend(names.iter().map(|name| name.as_str())).is_ok());
        let has = subset(tape.int_in(0..=127u8, "cpu mask")).implied_in(TargetArch::X86);
        match plan(&unit, &levels) {
            Ok(plan) => inspect(&plan, has),
            Err(Refusal::Same { .. }) => {}
            Err(other) => panic!("levels {levels:?}: {other}"),
        }
    }

    /// The invariant: the clone selected is supported by the CPU (every feature it adds to the
    /// unit is present), and no supported clone is declared after it; the baseline is selected
    /// only when no clone is supported.
    #[test]
    fn the_selected_clone_is_supported_and_the_best() {
        blaze_sim::check(Config::DEFAULT, |tape| {
            drawn(tape, |plan, has| {
                if let Err(why) = check(plan, &has, plan.select(&has)) {
                    panic!("{plan:?} on {has:?}: {why}");
                }
            });
        });
    }

    #[test]
    fn the_oracle_catches_a_clone_the_cpu_lacks() -> Result<(), Refusal<'static>> {
        let plan = plan(&baseline(), &["avx2", "avx512f"])?;
        let has = subset(0b11).implied_in(TargetArch::X86);
        assert_eq!(check(&plan, &has, plan.select(&has)), Ok(()), "the selection as it is passes");
        let result = check(&plan, &has, select_without_asking(&plan, &has));
        assert!(
            matches!(&result, Err(why) if why.contains(
                "clone `avx512f` was selected on a CPU without `avx512f`"
            )),
            "{result:?}"
        );
        Ok(())
    }

    #[test]
    fn the_oracle_catches_the_baseline_chosen_over_a_supported_clone(
    ) -> Result<(), Refusal<'static>> {
        let plan = plan(&baseline(), &["avx2", "avx512f"])?;
        let has = subset(0b11).implied_in(TargetArch::X86);
        assert_eq!(check(&plan, &has, plan.select(&has)), Ok(()), "the selection as it is passes");
        let result = check(&plan, &has, select_the_baseline(&plan, &has));
        assert!(
            matches!(&result, Err(why) if why.contains(
                "the baseline was selected though clone `avx2`"
            )),
            "{result:?}"
        );
        // And a clone that is supported but not the best.
        let has = subset(0b1111).implied_in(TargetArch::X86);
        let result = check(&plan, &has, Selected::Clone(0));
        assert!(
            matches!(&result, Err(why) if why.contains(
                "though `avx512f`, declared after it, is supported"
            )),
            "{result:?}"
        );
        Ok(())
    }

    /// Every subset of the lattice as the CPU, against plans of every shape the levels take:
    /// nested, unordered, overlapping, a level the unit has.
    #[test]
    fn every_cpu_of_the_lattice_gets_its_best_clone() -> Result<(), Refusal<'static>> {
        let plans: &[(&[&str], &[&str])] = &[
            (&[], &["avx2", "avx512f"]),
            (&[], &["avx512f", "avx2"]),
            (&[], &["bmi2,popcnt", "avx2,fma", "avx2,fma,bmi2,lzcnt"]),
            (&["avx2"], &["avx", "avx2", "avx512f"]),
            (&["avx512f", "bmi2", "popcnt", "lzcnt"], &["avx2,fma", "avx512f"]),
        ];
        for (unit, levels) in plans {
            let unit = baseline().union(&unit.iter().map(|it| feature(it)).collect());
            let plan = plan(&unit, levels)?;
            for mask in 0..=127u8 {
                for has in [subset(mask), subset(mask).implied_in(TargetArch::X86)] {
                    if let Err(why) = check(&plan, &has, plan.select(&has)) {
                        panic!("{levels:?} on {has:?}: {why}");
                    }
                }
            }
            // No feature at hand is the baseline; every feature is the last clone, if any.
            assert_eq!(plan.select(&TargetFeatureSet::EMPTY), Selected::Baseline);
            let all = subset(127).implied_in(TargetArch::X86);
            let last = plan.clones().len().checked_sub(1);
            assert_eq!(plan.select(&all), last.map_or(Selected::Baseline, Selected::Clone));
        }
        Ok(())
    }

    /// The invariant: no two clones of a plan have one feature set, and none has the unit's, so
    /// the baseline and the clones are compiled with pairwise different sets and (their feature
    /// names being part of an instance's shape) never share a code identity.
    #[test]
    fn clones_never_share_a_feature_set() {
        blaze_sim::check(Config::DEFAULT, |tape| {
            drawn(tape, |plan, _| {
                if let Err(why) = distinct(plan.unit(), plan.clones()) {
                    panic!("{plan:?}: {why}");
                }
            });
        });
    }

    /// The oracle of [`clones_never_share_a_feature_set`].
    fn distinct(unit: &TargetFeatureSet, clones: &[Level<'_>]) -> Result<(), String> {
        for (at, clone) in clones.iter().enumerate() {
            if clone.features == *unit || clone.added.is_empty() {
                return Err(format_in!(a(), "clone `{}` is compiled as the baseline is", clone.name));
            }
            if !clone.features.is_superset(unit) {
                return Err(format_in!(a(), "clone `{}` lacks a feature of its unit", clone.name));
            }
            if let Some(same) = clones.iter().take(at).find(|it| it.features == clone.features) {
                return Err(format_in!(a(), "clones `{}` and `{}` have one set", same.name, clone.name));
            }
        }
        Ok(())
    }

    #[test]
    fn the_oracle_catches_two_clones_of_one_set() -> Result<(), Refusal<'static>> {
        let plan = plan(&baseline(), &["avx2", "avx512f"])?;
        assert_eq!(distinct(plan.unit(), plan.clones()), Ok(()), "the plan as it is passes");
        // The planted bug: a plan that kept a level twice, and one that kept the unit's own.
        let [first, second] = plan.clones() else { panic!("{plan:?}") };
        let twice = [*first, *second, *first];
        let result = distinct(plan.unit(), &twice);
        assert!(
            matches!(&result, Err(why) if why.contains(
                "clones `avx2` and `avx2` have one set"
            )),
            "{result:?}"
        );
        // The `avx512f` clone alone: beside it the `avx2` clone, a subset of this unit, would
        // be caught first, as lacking a feature of its unit.
        let result = distinct(&second.features, &[*second]);
        assert!(
            matches!(&result, Err(why) if why.contains(
                "clone `avx512f` is compiled as the baseline is"
            )),
            "{result:?}"
        );
        Ok(())
    }

    #[test]
    fn a_level_is_the_units_features_with_its_own_and_what_they_imply(
    ) -> Result<(), Refusal<'static>> {
        let levels = plan(&baseline(), &["avx2", "avx512f"])?;
        let [v3, v4] = levels.clones() else { panic!("{levels:?}") };
        for name in ["sse2", "avx", "avx2"] {
            assert!(v3.features.contains(feature(name)), "avx2 has {name}");
        }
        assert!(!v3.features.contains(feature("avx512f")) && !v3.added.contains(feature("sse2")));
        for name in ["avx2", "fma", "f16c", "avx512f"] {
            assert!(v4.added.contains(feature(name)), "avx512f adds {name}");
        }
        // A unit that has a level already keeps no clone of it: a dev build for this machine.
        let unit = baseline().union(&subset(0b10));
        let kept = plan(&unit, &["avx", "avx2", "avx512f"])?;
        assert!(kept.clones().iter().map(|it| it.name).eq(["avx512f"]));
        let all = baseline().union(&subset(127));
        assert!(plan(&all, &["avx2", "avx512f"])?.clones().is_empty());
        Ok(())
    }

    #[test]
    fn the_defaults_are_the_targets_levels() -> Result<(), Refusal<'static>> {
        // x86: the three levels, as the CPU table has them, each past the one before.
        let x86 = plan(&baseline(), &[])?;
        let names = x86.clones().iter().map(|it| it.name);
        assert!(names.eq(["x86-64-v2", "x86-64-v3", "x86-64-v4"]));
        let [v2, v3, v4] = x86.clones() else { panic!("{x86:?}") };
        assert!(v2.features.contains(feature("sse4.2")) && !v2.features.contains(feature("avx")));
        assert!(v3.features.contains(feature("avx2")) && v3.features.is_superset(&v2.features));
        assert!(v4.features.contains(feature("avx512f")) && v4.features.is_superset(&v3.features));
        // A machine of level 3 runs clone 1; one of the baseline, the baseline.
        assert_eq!(x86.select(&v3.features), Selected::Clone(1));
        assert_eq!(x86.select(&baseline()), Selected::Baseline);
        // AArch64 and a target with no table: no level, so no clone.
        let neon: TargetFeatureSet = [feature("neon")].into_iter().collect();
        let arm = Plan::new("aarch64-apple-darwin", TargetArch::AArch64, &neon, &[]);
        assert!(arm?.clones().is_empty());
        let other = Plan::new("avr-none", TargetArch::Avr, &TargetFeatureSet::EMPTY, &[]);
        assert!(other?.clones().is_empty());
        Ok(())
    }

    #[test]
    fn cpu_levels_require_arch_features_but_ignore_crt_linkage() -> Result<(), Refusal<'static>> {
        let musl = "x86_64-unknown-linux-musl";
        let defaults = Plan::new(musl, TargetArch::X86, &baseline(), &[])?;
        assert_eq!(defaults, plan(&baseline(), &[])?);
        for name in ["crt-static", "avx2,crt-static"] {
            let result = Plan::new(musl, TargetArch::X86, &baseline(), &[name]);
            assert!(matches!(result, Err(Refusal::Unknown { name: "crt-static", .. })));
        }
        let wrong_arch =
            Plan::new(LINUX, TargetArch::AArch64, &TargetFeatureSet::EMPTY, &["x86-64-v3"]);
        assert!(matches!(wrong_arch, Err(Refusal::ArchMismatch { .. })));
        Ok(())
    }

    #[test]
    fn clones_cannot_change_target_wide_settings() {
        for (arch, name) in [
            (TargetArch::X86, "soft-float"),
            (TargetArch::Arm, "atomics-32"),
            (TargetArch::RiscV, "forced-atomics"),
            (TargetArch::Xtensa, "windowed"),
            (TargetArch::AArch64, "fp-armv8"),
        ] {
            let result = Plan::new("custom", arch, &TargetFeatureSet::EMPTY, &[name]);
            assert!(matches!(result, Err(Refusal::InternalOnly { name: bad, .. }) if bad == name));
        }
        // The restriction belongs to the architecture's entry, not the global feature name.
        let arm = Plan::new("custom", TargetArch::Arm, &TargetFeatureSet::EMPTY, &["fp-armv8"]);
        assert!(arm.is_ok());
        let unit = baseline().with(feature("retpoline-indirect-calls"));
        assert!(plan(&unit, &["retpoline-indirect-calls,avx2"]).is_ok());
    }

    #[test]
    fn dispatch_checks_the_baseline_and_requires_all_added_features(
    ) -> Result<(), Refusal<'static>> {
        for (triple, arch, foreign) in [
            (LINUX, TargetArch::X86, "neon"),
            ("aarch64-apple-darwin", TargetArch::AArch64, "avx2"),
            ("riscv64gcv-unknown-linux-gnu", TargetArch::RiscV, "simd128"),
            ("wasm32-unknown-unknown", TargetArch::Wasm, "zba"),
        ] {
            let unit = TargetFeatureSet::of(&[feature(foreign)]);
            let result = Plan::new(triple, arch, &unit, &[]);
            assert_eq!(result, Err(Refusal::UnitFeature { triple, name: foreign }));
        }
        for switches in ["+avx,-avx", "-avx,+avx", "avx,-avx"] {
            assert!(matches!(plan(&baseline(), &[switches]), Err(Refusal::Unknown { .. })));
        }
        let reversed = plan(&baseline(), &["avx2", "avx,avx"])?;
        let [first, _] = reversed.clones() else { panic!("{reversed:?}") };
        assert_eq!(reversed.select(&first.features), Selected::Clone(1));
        assert_eq!(reversed.select(&subset(2)), Selected::Baseline);
        Ok(())
    }

    #[test]
    fn levels_that_are_no_plan_are_refused_by_name() {
        fn refused<'a>(levels: &[&'a str]) -> Refusal<'a> {
            match plan(&baseline(), levels) {
                Err(why) => why,
                Ok(plan) => panic!("expected refusal for {levels:?}, got {plan:?}"),
            }
        }
        assert_eq!(refused(&[""]), Refusal::Empty { at: 0 });
        assert_eq!(refused(&["avx2", "avx2,,fma"]), Refusal::Empty { at: 1 });
        let unknown = refused(&["avx2", "avx9000"]);
        let shown = format_in!(a(), "{unknown}");
        assert!(shown.contains("level `avx9000`"), "{unknown}");
        assert!(shown.contains(LINUX), "{unknown}");
        // A feature of another arch's table is none of this one's.
        let neon = refused(&["avx2,neon"]);
        assert!(format_in!(a(), "{neon}").contains("`neon` in level `avx2,neon`"), "{neon}");
        // `avx2` and `avx,avx2` are one set; so are a CPU and its features spelled out.
        let same = refused(&["avx2", "avx,avx2"]);
        assert_eq!(same, Refusal::Same { first: "avx2", second: "avx,avx2" });
        assert!(format_in!(a(), "{same}").contains("`avx2` and `avx,avx2`"), "{same}");
        let many = ["avx"; MOST_LEVELS + 1];
        assert_eq!(refused(&many), Refusal::TooMany { levels: MOST_LEVELS + 1 });
    }

    /// The dispatch table's key covers what selection reads: the levels, their order, their
    /// sets and the unit's; and is the same for the same plan (deterministic-output).
    #[test]
    fn the_key_covers_the_levels_their_order_and_the_unit() -> Result<(), Refusal<'static>> {
        let base = baseline();
        let key = plan(&base, &["avx2", "avx512f"])?.key();
        assert_eq!(key, plan(&base, &["avx2", "avx512f"])?.key());
        let keys = [
            key,
            plan(&base, &["avx512f", "avx2"])?.key(),
            plan(&base, &["avx2"])?.key(),
            plan(&base, &["avx2,bmi2", "avx512f"])?.key(),
            plan(&base.union(&subset(1)), &["avx2", "avx512f"])?.key(),
            plan(&base, &["x86-64-v3"])?.key(),
        ];
        for (at, one) in keys.iter().enumerate() {
            assert!(keys.iter().take(at).all(|it| it != one), "key {at} is another's");
        }
        Ok(())
    }
}
