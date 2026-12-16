//! Which units of the graph are a proc-macro crate's code, and so what each unit is given
//! without naming it: the one rule of the list (rule 30).
//!
//! The Reference, "Procedural macros": "Procedural macro crates ... implicitly link to the
//! compiler-provided `proc_macro` crate", which is in their extern prelude with no
//! `extern crate`. The unit graph makes TWO units of a proc-macro library when tests are asked
//! (`blaze check` asks them): the proc macro itself (`UnitKind::ProcMacro`) and its test
//! harness (`UnitKind::Test { bin: None }`, the same root file). The harness compiles the same
//! text (`use proc_macro::TokenStream;` at its head), so it is given what the proc macro is
//! given (cargo passes `--extern proc_macro` to every unit of a proc-macro target, its test
//! too). Before this rule the harness was given a plain library's prelude: on the two-member
//! workspace pm-small, `blaze check` printed "error[unresolved] mac/src/lib.rs:1:5 no
//! `proc_macro` in this scope" for the harness alone, while the proc macro resolved.
//!
//! Sans-IO, like its parent: nothing here reads a file.

#![blaze::sans_io]

use blaze_hash::cap::Set;
use blaze_manifest::lock::LockId;
use blaze_own::Alloc;
use blaze_unit_graph::{Implicit, Unit, UnitKind, implicit};

use crate::guarded::{Guarded, guard};

/// Index the packages whose library is a proc macro once for both sides of the graph.
pub(super) struct MacroCrates<'a> {
    packages: Guarded<'a, Set<LockId>>,
}

impl<'a> MacroCrates<'a> {
    pub(super) fn new(units: &[Unit<'_>], alloc: Alloc<'a>) -> Self {
        let mut packages = guard(Set::new(), alloc);
        with alloc = alloc {
            for u in units {
                if u.kind == UnitKind::ProcMacro {
                    packages.0.insert(u.package);
                }
            }
        }
        Self { packages }
    }

    /// A proc macro's library harness compiles its code too. A binary harness never does.
    pub(super) fn is_macro_crate(&self, u: &Unit<'_>) -> bool {
        match &u.kind {
            UnitKind::ProcMacro => true,
            UnitKind::Test { bin: None } => self.packages.0.contains(&u.package),
            UnitKind::Lib
            | UnitKind::Bin(_)
            | UnitKind::BuildScript
            | UnitKind::Test { bin: Some(_) }
            | UnitKind::IntegrationTest(_)
            | UnitKind::Example(_)
            | UnitKind::Bench(_) => false,
        }
    }

    /// Give the harness the same extern prelude and Rust std as the proc macro.
    pub(super) fn unit_implicit(&self, u: &Unit<'_>) -> Implicit {
        if self.is_macro_crate(u) { implicit(u.edition, &UnitKind::ProcMacro) } else { implicit(u.edition, &u.kind) }
    }
}
