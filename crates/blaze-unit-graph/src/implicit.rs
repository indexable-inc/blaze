//! What a unit is given with nothing in its manifest: the toolchain's crates and its prelude
//! (docs/plan/design/toolchain.md, section 3; std.md, "The blaze edition: opting in").
//! The one home of the rule: the driver, the names library and the ladder ask [`implicit`].
//!
//! | unit | `core` | `alloc` | `std` names | prelude |
//! |---|---|---|---|---|
//! | Rust edition | yes | by `extern crate alloc` | Rust's `std` | `std::prelude::rust_20xx` |
//! | blaze edition (lib, bin, test) | yes | by `extern crate alloc` | bstd; Rust's `std` none | bstd's `prelude::blaze_2026_11` |
//! | a build script | as a Rust edition unit | | | |
//! | a proc macro | also `proc_macro` | | | |
//!
//! [`PackageEdition::forces_cap_prelude`] selects `bstd::prelude::blaze_2026_11` for
//! non-host units in both `blaze-2026.11` and `blaze-2027`.
//!
//! A blaze-edition binary (a `bin` or an example) is also given its entry ([`Implicit::entry`],
//! D104): its root's `fn main` is the input of `std::main` (bstd's `#[bstd::main]`) with no
//! attribute written, so the parameters it names are its grants.
//!
//! bstd has one extern name, `std`; `bstd::..` in a blaze-edition crate is a finding (names'
//! Cli 8), never a second name (rule 30). There is no opt-in to Rust's `std` under the edition.
//! The toolchain's own crates (core, alloc, std and what they are built from) are not given
//! this: they say `#![no_core]`/`#![no_std]` and name what they use in their manifests.

use edition::{BlazeEdition, Edition, Extensions, PackageEdition};

use crate::UnitKind;

/// A unit of the toolchain's graph for a target: its index in the toolchain manifest's unit
/// list (blaze-toolchain `ToolchainView::units`), never a [`crate::UnitId`] of the workspace.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ToolchainUnit(pub u32);

/// The toolchain's library units for one target and side (target, or host for build scripts
/// and proc macros), as the driver found them in the manifest by role.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Sysroot {
    pub core: ToolchainUnit,
    pub alloc: ToolchainUnit,
    /// Rust's `std`.
    pub std: ToolchainUnit,
    pub proc_macro: ToolchainUnit,
    pub bstd: ToolchainUnit,
}

/// Which `std` a unit's code names `std`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StdIs {
    /// Rust's `std`.
    Rust,
    /// bstd, under the blaze edition.
    Bstd(BlazeEdition),
}

impl StdIs {
    pub const fn forces_cap_prelude(self) -> bool {
        match self {
            Self::Rust => false,
            Self::Bstd(blaze) => blaze.forces_cap_prelude(),
        }
    }

    pub const fn forces_auto_drop_with(self) -> bool {
        match self {
            Self::Rust => false,
            Self::Bstd(blaze) => blaze.forces_auto_drop_with(),
        }
    }

    pub const fn forces_native_entry_and_test(self) -> bool {
        match self {
            Self::Rust => false,
            Self::Bstd(blaze) => blaze.forces_native_entry_and_test(),
        }
    }

    pub const fn forces_comptime_type_position(self) -> bool {
        match self {
            Self::Rust => false,
            Self::Bstd(blaze) => blaze.forces_comptime_type_position(),
        }
    }

    pub const fn forces_safe_defaults(self) -> bool {
        match self {
            Self::Rust => false,
            Self::Bstd(blaze) => blaze.forces_safe_defaults(),
        }
    }

    pub const fn forces_explicit_effects(self) -> bool {
        match self {
            Self::Rust => false,
            Self::Bstd(blaze) => blaze.forces_explicit_effects(),
        }
    }

    pub const fn forces_single_canonical_syntax(self) -> bool {
        match self {
            Self::Rust => false,
            Self::Bstd(blaze) => blaze.forces_single_canonical_syntax(),
        }
    }

    pub const fn forces_checked_arith(self) -> bool {
        match self {
            Self::Rust => false,
            Self::Bstd(blaze) => blaze.forces_checked_arith(),
        }
    }

    pub const fn forces_named_ambiguous_args(self) -> bool {
        match self {
            Self::Rust => false,
            Self::Bstd(blaze) => blaze.forces_named_ambiguous_args(),
        }
    }

    pub const fn denies_glob_imports(self) -> bool {
        match self {
            Self::Rust => false,
            Self::Bstd(blaze) => blaze.denies_glob_imports(),
        }
    }

    pub const fn forces_witness_diagnostics(self) -> bool {
        match self {
            Self::Rust => false,
            Self::Bstd(blaze) => blaze.forces_witness_diagnostics(),
        }
    }

    /// The Blaze edition of a unit given the Blaze standard library.
    pub const fn blaze_edition(self) -> Option<BlazeEdition> {
        match self {
            Self::Rust => None,
            Self::Bstd(edition) => Some(edition),
        }
    }

    /// The unit's syntax extensions before source attributes are applied.
    pub const fn default_extensions(self) -> Extensions {
        match self.blaze_edition() {
            Some(edition) => edition.default_extensions(),
            None => Extensions::NONE,
        }
    }

    /// Whether arbitrary-width integer builtins (`u1`..`u127`, `i1`..`i127`, `bf16`, `f8e4m3`,
    /// `f8e5m2`) are enabled by default without `#![blaze::arbitrary_ints]`.
    pub const fn default_arbitrary_ints(self) -> bool {
        match self.blaze_edition() {
            Some(edition) => edition.default_arbitrary_ints(),
            None => false,
        }
    }

    /// Language features enabled automatically by default for this unit (`&[]` on Rust editions).
    pub const fn default_lang_features(self) -> &'static [&'static str] {
        match self.blaze_edition() {
            Some(edition) => edition.default_lang_features(),
            None => &[],
        }
    }
}

/// The prelude a unit's modules have in scope: a module of its `std`'s `prelude`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Prelude {
    /// `std::prelude::rust_2015` .. `rust_2024`.
    Rust(Edition),
    /// bstd's `prelude::blaze_2026_11`.
    Blaze(BlazeEdition),
}

impl Prelude {
    pub const fn forces_cap_prelude(self) -> bool {
        match self {
            Self::Rust(edition) => edition.forces_cap_prelude(),
            Self::Blaze(blaze) => blaze.forces_cap_prelude(),
        }
    }

    /// The module's name within `std::prelude`.
    pub const fn module(self) -> &'static str {
        match self {
            Prelude::Rust(Edition::Edition2015) => "rust_2015",
            Prelude::Rust(Edition::Edition2018) => "rust_2018",
            Prelude::Rust(Edition::Edition2021) => "rust_2021",
            Prelude::Rust(Edition::Edition2024) => "rust_2024",
            Prelude::Blaze(blaze) => blaze.prelude(),
        }
    }
}

/// What a unit is given.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Implicit {
    pub std: StdIs,
    pub prelude: Prelude,
    /// `proc_macro` in its extern prelude: a proc-macro unit.
    pub proc_macro: bool,
    /// D104: the root's `fn main` is expanded by `std::main` unasked (a blaze-edition binary:
    /// [`Implicit::binary`]). The names library reads it (blaze-scope `LowerCx::entry`).
    pub entry: bool,
}

/// What a unit of `edition` and `kind` is given. Build scripts and proc-macro targets use
/// Rust's prelude and externs. The manifest layout rejects those targets in Blaze packages.
pub fn implicit(edition: PackageEdition, kind: &UnitKind<'_>) -> Implicit {
    let host_side = matches!(kind, UnitKind::BuildScript | UnitKind::ProcMacro);
    let (std, prelude) = match edition.blaze {
        Some(blaze) if !host_side && edition.forces_cap_prelude() => (StdIs::Bstd(blaze), Prelude::Blaze(blaze)),
        None | Some(_) => (StdIs::Rust, Prelude::Rust(edition.syntax)),
    };
    let it = Implicit { std, prelude, proc_macro: matches!(kind, UnitKind::ProcMacro), entry: false };
    match kind {
        UnitKind::Bin(_) | UnitKind::Example(_) => it.binary(),
        UnitKind::Lib | UnitKind::ProcMacro | UnitKind::BuildScript | UnitKind::Test { .. } | UnitKind::IntegrationTest(_) | UnitKind::Bench(_) => it,
    }
}

impl Implicit {
    pub const fn forces_cap_prelude(self) -> bool {
        self.prelude.forces_cap_prelude()
    }

    pub const fn forces_auto_drop_with(self) -> bool {
        self.std.forces_auto_drop_with()
    }

    pub const fn forces_native_entry_and_test(self) -> bool {
        self.std.forces_native_entry_and_test()
    }

    pub const fn forces_comptime_type_position(self) -> bool {
        self.std.forces_comptime_type_position()
    }

    pub const fn forces_safe_defaults(self) -> bool {
        self.std.forces_safe_defaults()
    }

    pub const fn forces_explicit_effects(self) -> bool {
        self.std.forces_explicit_effects()
    }

    pub const fn forces_single_canonical_syntax(self) -> bool {
        self.std.forces_single_canonical_syntax()
    }

    pub const fn forces_checked_arith(self) -> bool {
        self.std.forces_checked_arith()
    }

    pub const fn forces_named_ambiguous_args(self) -> bool {
        self.std.forces_named_ambiguous_args()
    }

    pub const fn denies_glob_imports(self) -> bool {
        self.std.denies_glob_imports()
    }

    pub const fn forces_witness_diagnostics(self) -> bool {
        self.std.forces_witness_diagnostics()
    }

    /// What a binary of this unit's edition is given: under a blaze edition, its entry
    /// ([`Implicit::entry`]); a Rust edition's binary writes its own `fn main`. The one home of
    /// the rule: [`implicit`] asks it for a `bin` or an example, and a caller that builds a
    /// program crate without a unit kind (blaze-ladder's program crate) asks it directly.
    pub const fn binary(self) -> Implicit {
        Implicit { entry: self.std.forces_native_entry_and_test(), ..self }
    }

    /// The extern prelude it adds, sorted by name: (name, toolchain unit). `alloc` is not in
    /// it; [`Implicit::extern_crate`] gives it to `extern crate alloc;`.
    pub fn externs(&self, sysroot: &Sysroot) -> impl Iterator<Item = (&'static str, ToolchainUnit)> {
        let std = match self.std {
            StdIs::Rust => sysroot.std,
            StdIs::Bstd(_) => sysroot.bstd,
        };
        let proc_macro = self.proc_macro.then_some(("proc_macro", sysroot.proc_macro));
        [Some(("core", sysroot.core)), proc_macro, Some(("std", std))].into_iter().flatten()
    }

    /// The toolchain crate `extern crate <name>;` names beyond the extern prelude: `alloc`,
    /// and `proc_macro` (for Rust-edition units and proc-macro targets; a blaze-edition unit
    /// has no Rust `std` or `proc_macro`, so its resolution never depends on whether another
    /// crate in the workspace uses Rust's toolchain).
    pub fn extern_crate(&self, name: &str, sysroot: &Sysroot) -> Option<ToolchainUnit> {
        match name {
            "alloc" => Some(sysroot.alloc),
            "proc_macro" => (matches!(self.std, StdIs::Rust) || self.proc_macro).then_some(sysroot.proc_macro),
            _ => self.externs(sysroot).find(|(it, _)| *it == name).map(|(_, unit)| unit),
        }
    }
}

#[cfg(test)]
mod tests {
    use edition::{BlazeEdition, Edition, Extensions, PackageEdition};

    use super::{Implicit, Prelude, StdIs, Sysroot, ToolchainUnit, implicit};
    use crate::{UnitKind, must_ok};

    fn package(written: &str) -> PackageEdition {
        must_ok(PackageEdition::of_manifest(written), written)
    }

    fn check_edition_flags(it: Implicit, expected: bool) {
        assert_eq!(it.std.forces_cap_prelude(), expected);
        assert_eq!(it.forces_cap_prelude(), expected);
        assert_eq!(it.std.forces_auto_drop_with(), expected);
        assert_eq!(it.forces_auto_drop_with(), expected);
        assert_eq!(it.std.forces_native_entry_and_test(), expected);
        assert_eq!(it.forces_native_entry_and_test(), expected);
        assert_eq!(it.std.forces_comptime_type_position(), expected);
        assert_eq!(it.forces_comptime_type_position(), expected);
        assert_eq!(it.std.forces_safe_defaults(), expected);
        assert_eq!(it.forces_safe_defaults(), expected);
        assert_eq!(it.std.forces_explicit_effects(), expected);
        assert_eq!(it.forces_explicit_effects(), expected);
        assert_eq!(it.std.forces_single_canonical_syntax(), expected);
        assert_eq!(it.forces_single_canonical_syntax(), expected);
        assert_eq!(it.std.forces_checked_arith(), expected);
        assert_eq!(it.forces_checked_arith(), expected);
        assert_eq!(it.std.forces_named_ambiguous_args(), expected);
        assert_eq!(it.forces_named_ambiguous_args(), expected);
        assert_eq!(it.std.denies_glob_imports(), expected);
        assert_eq!(it.denies_glob_imports(), expected);
        assert_eq!(it.std.forces_witness_diagnostics(), expected);
        assert_eq!(it.forces_witness_diagnostics(), expected);
    }

    fn check_rust(it: Implicit, syntax: Edition) {
        assert_eq!(it.std, StdIs::Rust);
        assert_eq!(it.prelude, Prelude::Rust(syntax));
        check_edition_flags(it, false);
        assert!(!it.prelude.forces_cap_prelude());
        assert_eq!(it.std.blaze_edition(), None);
        assert_eq!(it.std.default_extensions(), Extensions::NONE);
        assert!(!it.std.default_arbitrary_ints());
        assert!(it.std.default_lang_features().is_empty());
    }

    const SYSROOT: Sysroot = Sysroot {
        core: ToolchainUnit(0),
        alloc: ToolchainUnit(1),
        std: ToolchainUnit(2),
        proc_macro: ToolchainUnit(3),
        bstd: ToolchainUnit(4),
    };

    fn check_externs(edition: &str, kind: &UnitKind<'_>, expected: &[(&str, u32)]) {
        let edition = package(edition);
        let it = implicit(edition, kind);
        assert!(it.externs(&SYSROOT).map(|(name, unit)| (name, unit.0)).eq(expected.iter().copied()));
    }

    #[test]
    fn the_blaze_edition_names_bstd_std_and_rust_std_nothing() {
        for (written, blaze) in [
            ("blaze-2026.11", BlazeEdition::Blaze2026_11),
            ("blaze-2027", BlazeEdition::Blaze2027),
        ] {
            check_blaze(written, blaze);
        }
    }

    fn check_blaze(written: &str, blaze: BlazeEdition) {
        let edition = package(written);
        for kind in [UnitKind::Lib, UnitKind::Test { bin: None }] {
            let it = implicit(edition, &kind);
            assert_eq!(it.std, StdIs::Bstd(blaze));
            assert_eq!(it.std.blaze_edition(), Some(blaze));
            assert_eq!(it.prelude, Prelude::Blaze(blaze));
            check_edition_flags(it, true);
            assert!(it.prelude.forces_cap_prelude());
            assert_eq!(it.std.default_extensions(), Extensions::ALL_BLAZE);
            assert!(it.std.default_arbitrary_ints());
            assert_eq!(it.std.default_lang_features(), BlazeEdition::DEFAULT_LANG_FEATURES);
            assert_eq!(it.prelude.module(), "blaze_2026_11");
            check_externs(written, &kind, &[("core", 0), ("std", 4)]);
            // No name reaches Rust's std (unit 2).
            for name in ["std", "core", "alloc", "proc_macro", "bstd"] {
                assert_ne!(it.extern_crate(name, &SYSROOT), Some(SYSROOT.std), "{name}");
            }
            assert_eq!(it.extern_crate("bstd", &SYSROOT), None);
            assert_eq!(it.extern_crate("proc_macro", &SYSROOT), None);
            assert_eq!(it.extern_crate("alloc", &SYSROOT), Some(SYSROOT.alloc));
        }
    }

    /// D104: only a blaze-edition binary's root `fn main` is `std::main`'s input. A library, a
    /// test harness, a build script and a proc macro of the edition are not entries, nor is any
    /// unit of a Rust edition (its `fn main` is Rust's). A planted `entry: true` on `Lib` fails
    /// the first loop.
    #[test]
    fn a_blaze_binary_is_an_entry_and_nothing_else_is() {
        let blaze = package("blaze-2026.11");
        let rust = package("2024");
        for kind in [UnitKind::Lib, UnitKind::Test { bin: None }, UnitKind::BuildScript, UnitKind::ProcMacro] {
            assert!(!implicit(blaze, &kind).entry, "{kind:?} of the blaze edition is no entry");
        }
        assert!(implicit(blaze, &UnitKind::Lib).binary().entry, "a blaze program crate is one");
        assert!(!implicit(rust, &UnitKind::Lib).binary().entry, "a Rust binary writes its own main");
        assert!(!implicit(blaze, &UnitKind::BuildScript).binary().entry, "a build script is a Rust unit");
    }

    #[test]
    fn build_scripts_and_proc_macros_are_rust_units() {
        for written in ["blaze-2026.11", "blaze-2027"] {
            check_externs(written, &UnitKind::BuildScript, &[("core", 0), ("std", 2)]);
            check_externs(written, &UnitKind::ProcMacro, &[("core", 0), ("proc_macro", 3), ("std", 2)]);
            for kind in [UnitKind::BuildScript, UnitKind::ProcMacro] {
                check_rust(implicit(package(written), &kind), Edition::Edition2024);
            }
        }
    }

    #[test]
    fn rust_editions_get_rust_std_and_their_prelude() {
        for (written, module) in [("2015", "rust_2015"), ("2018", "rust_2018"), ("2021", "rust_2021"), ("2024", "rust_2024")] {
            check_externs(written, &UnitKind::Lib, &[("core", 0), ("std", 2)]);
            let edition = package(written);
            let it = implicit(edition, &UnitKind::Lib);
            check_rust(it, edition.syntax);
            assert_eq!(it.prelude.module(), module);
            assert_eq!(it.extern_crate("proc_macro", &SYSROOT), Some(SYSROOT.proc_macro));
        }
    }
}
