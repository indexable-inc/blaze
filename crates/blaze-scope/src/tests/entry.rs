//! The one-call entry, `resolve::resolve_crates`, on small crates written here: what a later
//! stage asks of its `Names`.

use std::vec::Vec;

use blaze_id::{ContentId, CrateItemKey};
use blaze_own::Alloc;
use blaze_surface::{DefKind, Edition, Namespace, PathKind, ScopeError, Unresolved, Visibility};
use blaze_unit_graph::{Implicit, Prelude, StdIs};

use crate::graph::Sysroot;
use crate::names::{Why, Written};
use crate::resolve::{CrateInput, Names, NamesError, SourceTexts, Unread, resolve_crates};
use crate::task::{Serial, WalkNote};

/// Each crate's files, by its index.
pub(super) struct Texts(pub(super) &'static [&'static [(&'static str, &'static str)]]);

impl<'a> SourceTexts<'a> for Texts {
    fn read(&self, krate: usize, path: &str) -> Option<&'a str> {
        self.0.get(krate)?.iter().find(|(p, _)| *p == path).map(|(_, t)| *t)
    }
}

const RUST: Implicit = Implicit { std: StdIs::Rust, prelude: Prelude::Rust(edition::Edition::Edition2021), proc_macro: false, entry: false };

pub(super) fn input(name: &'static str, root: &'static str, deps: &'static [(&'static str, usize)]) -> CrateInput<'static> {
    CrateInput {
        name,
        key: CrateItemKey(ContentId::of("blaze-scope test crate", name.as_bytes())),
        edition: Edition::E2021,
        implicit: RUST,
        root,
        shown_from: "/",
        features: &[],
        deps,
        cfg: &[],
        #[cfg(feature = "build-script")]
        script: None,
    }
}

/// Crates resolved with no sysroot (each root `#![no_core]`), one thread.
pub(super) fn resolved(crates: &[CrateInput<'static>], texts: &'static Texts) -> Names<'static> {
    resolve_crates(crates, Sysroot::default(), texts, &Serial, super::SyncFrame::leaked()).unwrap_or_else(|e| panic!("resolve_crates: {e}"))
}

struct Inventory {
    texts: Texts,
    paths: &'static [&'static str],
}

impl SourceTexts<'static> for Inventory {
    fn read(&self, krate: usize, path: &str) -> Option<&'static str> {
        self.texts.read(krate, path)
    }

    fn dir_modules(&self, krate: usize, root: &str) -> Result<Option<&'static [&'static str]>, Unread<'static>> {
        assert_eq!((krate, root), (0, "/pkg/src/lib.rs"));
        Ok(Some(self.paths))
    }
}

impl Inventory {
    fn try_resolve(&self, std: StdIs) -> Result<Names<'static>, NamesError<'static>> {
        let krate = super::macro_edition::caller("/pkg/src/lib.rs", std);
        resolve_crates(&[krate], Sysroot::default(), self, &Serial, super::SyncFrame::leaked())
    }

    fn resolve(&self, std: StdIs) -> Names<'static> {
        match self.try_resolve(std) {
            Ok(names) => names,
            Err(error) => panic!("directory modules: {error}"),
        }
    }
}

const BLAZE: StdIs = StdIs::Bstd(edition::BlazeEdition::Blaze2026_11);
const IMPORT: &str = "#![no_core]\nuse helper::answer;";
const ANSWER: &str = "pub fn answer() {}";

#[test]
fn invalid_or_stale_inventories_fail_only_when_enabled() {
    let mut inventory = Inventory {
        texts: Texts(&[&[("/pkg/src/lib.rs", IMPORT)]]),
        paths: &["src/helper.rs", "src/helper/mod.rs"],
    };
    assert!(inventory.try_resolve(StdIs::Rust).is_ok());
    assert!(matches!(inventory.try_resolve(BLAZE), Err(NamesError::DirModules {
        error: blaze_surface::DirModuleError::Duplicate { path: "helper", .. }, ..
    })));
    inventory.paths = &["src/helper.rs"];
    assert!(matches!(inventory.try_resolve(BLAZE), Err(NamesError::SourceUnread {
        error: Unread { path: "/pkg/src/helper.rs", .. }, ..
    })));
}

#[test]
fn directory_only_module_cannot_supply_an_explicit_source_file() {
    let inventory = Inventory {
        texts: Texts(&[&[
            ("/pkg/src/lib.rs", "#![no_core]\n#[path = \"sub\"] mod alias;"),
            ("/pkg/src/sub/leaf.rs", ANSWER),
        ]]),
        paths: &["src/sub/leaf.rs"],
    };
    let names = inventory.resolve(BLAZE);
    let root = names.root(0);
    assert!(names.krate(0).tree.notes.iter().any(|note| {
        matches!(note, WalkNote::PathFileNotFound { path, .. } if path.as_str() == "/pkg/src/sub")
    }));
    assert_eq!(names.try_lookup(root, Namespace::Types, "alias"), Ok(None));
    let Ok(Some(sub)) = names.try_lookup(root, Namespace::Types, "sub") else { panic!("missing sub") };
    let leaf = Written { kind: PathKind::Plain, segments: &["leaf", "answer"] };
    assert!(names.item_at(sub.def.key, Namespace::Values, leaf, names.alloc()).is_ok());
}

#[test]
fn root_mod_rs_requires_an_explicit_path() {
    let mut inventory = Inventory {
        texts: Texts(&[&[
            ("/pkg/src/lib.rs", r#"#![no_core]
                #[path = "mod.rs"] mod helper;
                use helper::answer;"#),
            ("/pkg/src/mod.rs", ANSWER),
        ]]),
        paths: &["src/mod.rs"],
    };
    let names = inventory.resolve(BLAZE);
    assert!(matches!(names.try_lookup(names.root(0), Namespace::Values, "answer"), Ok(Some(_))));
    inventory.texts = Texts(&[&[("/pkg/src/lib.rs", "#![no_core]"), ("/pkg/src/mod.rs", ANSWER)]]);
    assert!(matches!(inventory.try_resolve(BLAZE), Err(NamesError::DirModules {
        error: blaze_surface::DirModuleError::InvalidPath { file: "src/mod.rs" }, ..
    })));
}

#[test]
fn explicit_path_exempts_only_its_target_from_identifier_validation() {
    let mut inventory = Inventory {
        texts: Texts(&[&[
            ("/pkg/src/lib.rs", "#![no_core]\n#[path = \"legacy-name.rs\"] mod helper; use helper::answer;"),
            ("/pkg/src/legacy-name.rs", ANSWER),
            ("/pkg/src/bad-name.rs", ANSWER),
        ]]),
        paths: &["src/legacy-name.rs"],
    };
    let names = inventory.resolve(BLAZE);
    assert!(matches!(names.try_lookup(names.root(0), Namespace::Values, "answer"), Ok(Some(_))));
    inventory.paths = &["src/legacy-name.rs", "src/bad-name.rs"];
    assert!(matches!(inventory.try_resolve(BLAZE), Err(NamesError::DirModules {
        error: blaze_surface::DirModuleError::InvalidIdentifier { file: "src/bad-name.rs", segment: "bad-name" }, ..
    })));
}

#[test]
fn explicit_path_reserves_the_file_even_when_cfg_disables_the_declaration() {
    let enabled = Inventory {
        texts: Texts(&[&[
            ("/pkg/src/lib.rs", "#![no_core]\n#[path = \"alt.rs\"] mod helper;"),
            ("/pkg/src/alt.rs", ANSWER),
        ]]),
        paths: &["src/alt.rs"],
    };
    let disabled = Inventory {
        texts: Texts(&[&[
            ("/pkg/src/lib.rs", "#![no_core]\n#[cfg(any())] #[path = \"alt.rs\"] mod helper;"),
            ("/pkg/src/alt.rs", ANSWER),
        ]]),
        paths: enabled.paths,
    };
    let nested = Inventory {
        texts: Texts(&[&[
            ("/pkg/src/lib.rs", "#![no_core]\n#[cfg_attr(all(), cfg(any()), path = \"alt.rs\")] mod helper;"),
            ("/pkg/src/alt.rs", ANSWER),
        ]]),
        paths: enabled.paths,
    };
    let computed = Inventory {
        texts: Texts(&[&[
            ("/pkg/src/lib.rs", "#![no_core]\n#[cfg(any())] #[path = concat!(\"alt\", \".rs\")] mod helper;"),
            ("/pkg/src/alt.rs", ANSWER),
        ]]),
        paths: enabled.paths,
    };
    for (inventory, active) in [(&enabled, true), (&disabled, false), (&nested, false), (&computed, false)] {
        let names = inventory.resolve(BLAZE);
        let root = names.root(0);
        assert_eq!(names.try_lookup(root, Namespace::Types, "alt"), Ok(None));
        assert_eq!(names.try_lookup(root, Namespace::Types, "helper").map(|binding| binding.is_some()), Ok(active));
    }
}

#[test]
fn suppressed_siblings_cannot_reserve_other_files_in_either_walk_order() {
    const HIDE_B: &str = r#"#[cfg(any())] #[path = "b.rs"] mod b_alias;"#;
    for texts in [
        Texts(&[&[
            ("/pkg/src/lib.rs", "#![no_core]"),
            ("/pkg/src/a.rs", HIDE_B),
            ("/pkg/src/b.rs", r#"#[cfg(any())] #[path = "c.rs"] mod c_alias;"#),
            ("/pkg/src/c.rs", ANSWER),
        ]]),
        Texts(&[&[
            ("/pkg/src/lib.rs", "#![no_core]"),
            ("/pkg/src/a.rs", ANSWER),
            ("/pkg/src/b.rs", r#"#[cfg(any())] #[path = "a.rs"] mod a_alias;"#),
            ("/pkg/src/c.rs", HIDE_B),
        ]]),
    ] {
        let inventory = Inventory { texts, paths: &["src/a.rs", "src/b.rs", "src/c.rs"] };
        let names = inventory.resolve(BLAZE);
        let root = names.root(0);
        assert_eq!(names.try_lookup(root, Namespace::Types, "b"), Ok(None));
        for name in ["a", "c"] {
            assert!(matches!(names.try_lookup(root, Namespace::Types, name), Ok(Some(_))));
        }
    }
}

#[test]
fn restored_file_parent_drops_claims_from_shadowed_directory_children() {
    // a hides p.rs, so the walk queues a synthetic p alongside sub/deeper.
    // Their children load together. The leaf releases p.rs just as c claims x.
    let inventory = Inventory {
        texts: Texts(&[&[
            ("/pkg/src/lib.rs", "#![no_core]"),
            ("/pkg/src/a.rs", r#"#[cfg(any())] #[path = "p.rs"] mod hidden;"#),
            ("/pkg/src/p.rs", "mod c {}"),
            ("/pkg/src/p/c.rs", r#"#[cfg(any())] #[path = "../x.rs"] mod hidden;"#),
            ("/pkg/src/sub/deeper/leaf.rs", r#"#[cfg(any())] #[path = "../../a.rs"] mod hidden;"#),
            ("/pkg/src/x.rs", ANSWER),
        ]]),
        paths: &["src/a.rs", "src/p.rs", "src/p/c.rs", "src/sub/deeper/leaf.rs", "src/x.rs"],
    };
    let names = inventory.resolve(BLAZE);
    let root = names.root(0);
    assert_eq!(names.try_lookup(root, Namespace::Types, "a"), Ok(None));
    for name in ["p", "x"] {
        assert!(matches!(names.try_lookup(root, Namespace::Types, name), Ok(Some(_))));
    }
}

#[test]
fn restored_file_parent_shadows_a_self_claiming_directory_child() {
    // The leaf releases p.rs in the same walk that discovers the self-claim.
    // Only the synthetic p exposes p/c.rs. The restored file defines c inline.
    let inventory = Inventory {
        texts: Texts(&[&[
            ("/pkg/src/lib.rs", "#![no_core]"),
            ("/pkg/src/a.rs", r#"#[cfg(any())] #[path = "p.rs"] mod hidden;"#),
            ("/pkg/src/p.rs", "mod c {}"),
            ("/pkg/src/p/c.rs", r#"#[cfg(any())] #[path = "c.rs"] mod hidden;"#),
            ("/pkg/src/sub/deeper/leaf.rs", r#"#[cfg(any())] #[path = "../../a.rs"] mod hidden;"#),
            ("/pkg/src/x.rs", ANSWER),
        ]]),
        paths: &["src/a.rs", "src/p.rs", "src/p/c.rs", "src/sub/deeper/leaf.rs", "src/x.rs"],
    };
    let names = inventory.resolve(BLAZE);
    let root = names.root(0);
    assert_eq!(names.try_lookup(root, Namespace::Types, "a"), Ok(None));
    for name in ["p", "x"] {
        assert!(matches!(names.try_lookup(root, Namespace::Types, name), Ok(Some(_))));
    }
}

#[test]
fn mutually_disabling_siblings_report_a_walk_cycle() {
    let inventory = Inventory {
        texts: Texts(&[&[
            ("/pkg/src/lib.rs", "#![no_core]"),
            ("/pkg/src/a.rs", r#"#[cfg(any())] #[path = "b.rs"] mod b_alias;"#),
            ("/pkg/src/b.rs", r#"#[cfg(any())] #[path = "a.rs"] mod a_alias;"#),
        ]]),
        paths: &["src/a.rs", "src/b.rs"],
    };
    assert!(matches!(inventory.try_resolve(BLAZE), Err(NamesError::ClaimCycle { .. })));
}

#[test]
fn disabled_claim_cycle_through_a_later_descendant_reports_claim_cycle() {
    let inventory = Inventory {
        texts: Texts(&[&[
            ("/pkg/src/lib.rs", "#![no_core]"),
            ("/pkg/src/a.rs", r#"#[cfg(any())] #[path = "b.rs"] mod b_alias;"#),
            ("/pkg/src/b.rs", r#"#[cfg(any())] #[path = "sub/c.rs"] mod c_alias;"#),
            ("/pkg/src/sub/c.rs", r#"#[cfg(any())] #[path = "../a.rs"] mod a_alias;"#),
        ]]),
        paths: &["src/a.rs", "src/b.rs", "src/sub/c.rs"],
    };
    assert!(matches!(inventory.try_resolve(BLAZE), Err(NamesError::ClaimCycle { .. })));
}

#[test]
fn later_descendant_can_break_a_provisional_claim_cycle() {
    let inventory = Inventory {
        texts: Texts(&[&[
            ("/pkg/src/lib.rs", "#![no_core]"),
            ("/pkg/src/a.rs", r#"#[cfg(any())] #[path = "b.rs"] mod b_alias;"#),
            ("/pkg/src/b.rs", r#"#[cfg(any())] #[path = "a.rs"] mod a_alias;"#),
            ("/pkg/src/sub/leaf.rs", r#"#[cfg(any())] #[path = "../a.rs"] mod hidden;"#),
        ]]),
        paths: &["src/a.rs", "src/b.rs", "src/sub/leaf.rs"],
    };
    let names = inventory.resolve(BLAZE);
    let root = names.root(0);
    assert_eq!(names.try_lookup(root, Namespace::Types, "a"), Ok(None));
    assert!(matches!(names.try_lookup(root, Namespace::Types, "b"), Ok(Some(_))));
}

#[test]
fn nested_path_claims_apply_before_discovering_descendants() {
    let inventory = Inventory {
        texts: Texts(&[&[
            ("/pkg/src/lib.rs", "#![no_core]\n#[path = \"sub/legacy-name.rs\"] mod helper;"),
            ("/pkg/src/sub/legacy-name.rs", ANSWER),
            ("/pkg/src/child/mod.rs", "#[path = \"other-name.rs\"] mod local; use self::local::answer;"),
            ("/pkg/src/child/other-name.rs", ANSWER),
        ]]),
        paths: &["src/sub/legacy-name.rs", "src/child/mod.rs", "src/child/other-name.rs"],
    };
    let names = inventory.resolve(BLAZE);
    let root = names.root(0);
    assert_eq!(names.try_lookup(root, Namespace::Types, "sub"), Ok(None));
    for name in ["helper", "child"] {
        let Ok(Some(module)) = names.try_lookup(root, Namespace::Types, name) else { panic!("missing {name}") };
        assert!(matches!(names.try_lookup(module.def.key, Namespace::Values, "answer"), Ok(Some(_))));
    }
}

#[test]
fn file_backed_child_claims_paths_relative_to_its_source_directory() {
    let inventory = Inventory {
        texts: Texts(&[&[
            ("/pkg/src/lib.rs", "#![no_core]"),
            ("/pkg/src/child.rs", r#"
                #[cfg_attr(all(), path = "./old-name.rs")] mod local;
                #[cfg(any())] #[path = "dir/../alt.rs"] mod hidden;
                use self::local::answer;
            "#),
            ("/pkg/src/old-name.rs", ANSWER),
            ("/pkg/src/alt.rs", ANSWER),
        ]]),
        paths: &["src/alt.rs", "src/child.rs", "src/old-name.rs"],
    };
    let names = inventory.resolve(BLAZE);
    let root = names.root(0);
    assert_eq!(names.try_lookup(root, Namespace::Types, "alt"), Ok(None));
    let Ok(Some(child)) = names.try_lookup(root, Namespace::Types, "child") else { panic!("missing child") };
    assert!(matches!(names.try_lookup(child.def.key, Namespace::Values, "answer"), Ok(Some(_))));
}

#[test]
fn outside_module_claims_a_path_back_inside_the_inventory() {
    let inventory = Inventory {
        texts: Texts(&[&[
            ("/pkg/src/lib.rs", "#![no_core]\n#[path = \"../outside/foo.rs\"] mod out;"),
            ("/pkg/outside/foo.rs", r#"#[path = "../src/alt.rs"] mod alias;"#),
            ("/pkg/src/alt.rs", ANSWER),
        ]]),
        paths: &["src/alt.rs"],
    };
    let names = inventory.resolve(BLAZE);
    let root = names.root(0);
    let Ok(Some(out)) = names.try_lookup(root, Namespace::Types, "out") else { panic!("missing out") };
    let answer = Written { kind: PathKind::Plain, segments: &["alias", "answer"] };
    assert!(names.item_at(out.def.key, Namespace::Values, answer, names.alloc()).is_ok());
    assert_eq!(names.try_lookup(root, Namespace::Types, "alt"), Ok(None));
}

#[test]
fn unmatched_parent_above_root_neither_loads_nor_claims_the_clamped_file() {
    let enabled = Texts(&[&[
        ("/pkg/src/lib.rs", r#"#![no_core]
            #[path = "../../../pkg/src/alt.rs"] mod alias;"#),
        ("/pkg/src/alt.rs", ANSWER),
    ]]);
    let disabled = Texts(&[&[
        ("/pkg/src/lib.rs", r#"#![no_core]
            #[cfg(any())] #[path = "../../../pkg/src/alt.rs"] mod alias;"#),
        ("/pkg/src/alt.rs", ANSWER),
    ]]);
    for (texts, active) in [(enabled, true), (disabled, false)] {
        let inventory = Inventory { texts, paths: &["src/alt.rs"] };
        let names = inventory.resolve(BLAZE);
        let root = names.root(0);
        assert!(matches!(names.try_lookup(root, Namespace::Types, "alt"), Ok(Some(_))));
        assert_eq!(names.try_lookup(root, Namespace::Types, "alias"), Ok(None));
        assert_eq!(names.krate(0).tree.notes.iter().any(|note| {
            matches!(note, WalkNote::PathFileNotFound { .. })
        }), active);
    }
}

#[test]
fn inactive_drive_path_does_not_claim_a_local_file() {
    let inventory = Inventory {
        texts: Texts(&[&[
            ("/pkg/src/lib.rs", r#"#![no_core]
                #[cfg(any())] #[path = "C:/../alt.rs"] mod hidden;"#),
            ("/pkg/src/alt.rs", ANSWER),
        ]]),
        paths: &["src/alt.rs"],
    };
    let names = inventory.resolve(BLAZE);
    assert!(matches!(names.try_lookup(names.root(0), Namespace::Types, "alt"), Ok(Some(_))));
}

#[test]
fn active_drive_path_reports_the_original_path_and_leaves_alt_implicit() {
    let inventory = Inventory {
        texts: Texts(&[&[
            ("/pkg/src/lib.rs", r#"#![no_core]
                #[path = "C:/../alt.rs"] mod alias;"#),
            ("/pkg/src/alt.rs", ANSWER),
        ]]),
        paths: &["src/alt.rs"],
    };
    let names = inventory.resolve(BLAZE);
    let root = names.root(0);
    assert!(names.krate(0).tree.notes.iter().any(|note| {
        matches!(note, WalkNote::PathFileNotFound { path, .. } if path.as_str() == "C:/../alt.rs")
    }));
    assert_eq!(names.try_lookup(root, Namespace::Types, "alias"), Ok(None));
    let answer = Written { kind: PathKind::Plain, segments: &["alt", "answer"] };
    assert!(names.item_at(root, Namespace::Values, answer, names.alloc()).is_ok());
}

#[test]
fn absolute_inventory_path_exposes_only_the_alias() {
    let inventory = Inventory {
        texts: Texts(&[&[
            ("/pkg/src/lib.rs", r#"#![no_core]
                #[path = "/pkg/src/alt.rs"] mod alias;"#),
            ("/pkg/src/alt.rs", ANSWER),
        ]]),
        paths: &["src/alt.rs"],
    };
    let names = inventory.resolve(BLAZE);
    let root = names.root(0);
    let answer = Written { kind: PathKind::Plain, segments: &["alias", "answer"] };
    assert!(names.item_at(root, Namespace::Values, answer, names.alloc()).is_ok());
    assert_eq!(names.try_lookup(root, Namespace::Types, "alt"), Ok(None));
}

#[test]
fn escaped_inventory_path_exposes_only_the_alias() {
    let inventory = Inventory {
        texts: Texts(&[&[
            ("/pkg/src/lib.rs", r#"#![no_core]
                #[path = "\x61lt.rs"] mod alias;"#),
            ("/pkg/src/alt.rs", ANSWER),
        ]]),
        paths: &["src/alt.rs"],
    };
    let names = inventory.resolve(BLAZE);
    let root = names.root(0);
    assert!(names.krate(0).tree.notes.is_empty());
    let answer = Written { kind: PathKind::Plain, segments: &["alias", "answer"] };
    assert!(names.item_at(root, Namespace::Values, answer, names.alloc()).is_ok());
    assert_eq!(names.try_lookup(root, Namespace::Types, "alt"), Ok(None));
}

#[test]
fn relocated_module_claims_both_ambiguous_child_files() {
    let inventory = Inventory {
        texts: Texts(&[&[
            ("/pkg/src/lib.rs", "#![no_core]\n#[path = \"alt.rs\"] mod alias;"),
            ("/pkg/src/alt.rs", "mod child;"),
            ("/pkg/src/child.bl", ANSWER),
            ("/pkg/src/child.rs", ANSWER),
        ]]),
        paths: &["src/alt.rs", "src/child.bl", "src/child.rs"],
    };
    let names = inventory.resolve(BLAZE);
    assert!(names.krate(0).tree.notes.iter().any(|note| {
        matches!(note, WalkNote::AmbiguousFiles { name, first, second, .. }
            if *name == "child" && first.as_str() == "/pkg/src/child.bl" && second.as_str() == "/pkg/src/child.rs")
    }));
    assert_eq!(names.try_lookup(names.root(0), Namespace::Types, "child"), Ok(None));
}

#[test]
fn relocated_ambiguous_child_cannot_reappear_as_a_directory() {
    let inventory = Inventory {
        texts: Texts(&[&[
            ("/pkg/src/lib.rs", "#![no_core]\n#[path = \"alt.rs\"] mod alias;"),
            ("/pkg/src/alt.rs", "mod child;"),
            ("/pkg/src/child.rs", ANSWER),
            ("/pkg/src/child/mod.rs", ANSWER),
            ("/pkg/src/child/leaf.rs", ANSWER),
        ]]),
        paths: &["src/alt.rs", "src/child.rs", "src/child/mod.rs", "src/child/leaf.rs"],
    };
    let names = inventory.resolve(BLAZE);
    assert!(names.krate(0).tree.notes.iter().any(|note| {
        matches!(note, WalkNote::BothFiles { .. })
    }));
    assert_eq!(names.try_lookup(names.root(0), Namespace::Types, "child"), Ok(None));
}

#[test]
fn plain_module_claims_precomposed_filename() {
    let inventory = Inventory {
        texts: Texts(&[&[
            ("/pkg/src/lib.rs", "#![no_core]\nmod caf\u{00e9};"),
            ("/pkg/src/caf\u{00e9}.rs", ANSWER),
        ]]),
        paths: &["src/caf\u{00e9}.rs"],
    };
    let names = inventory.resolve(BLAZE);
    assert!(names.krate(0).tree.notes.is_empty());
    assert!(matches!(names.try_lookup(names.root(0), Namespace::Types, "caf\u{00e9}"), Ok(Some(_))));
}

#[test]
fn relocated_kelvin_sign_reserves_ascii_directory() {
    let inventory = Inventory {
        texts: Texts(&[&[
            ("/pkg/src/lib.rs", "#![no_core]\n#[path = \"alt.rs\"] mod alias;"),
            ("/pkg/src/alt.rs", "mod \u{212A};"),
            ("/pkg/src/K/leaf.rs", ANSWER),
        ]]),
        paths: &["src/alt.rs", "src/K/leaf.rs"],
    };
    let names = inventory.resolve(BLAZE);
    assert_eq!(names.try_lookup(names.root(0), Namespace::Types, "K"), Ok(None));
}

#[test]
fn relocated_module_claims_its_plain_child() {
    let inventory = Inventory {
        texts: Texts(&[&[
            ("/pkg/src/lib.rs", "#![no_core]\n#[path = \"alt.rs\"] mod alias;"),
            ("/pkg/src/alt.rs", "mod child;"),
            ("/pkg/src/child.rs", ANSWER),
            ("/pkg/src/child/leaf.rs", ANSWER),
        ]]),
        paths: &["src/alt.rs", "src/child.rs", "src/child/leaf.rs"],
    };
    let names = inventory.resolve(BLAZE);
    let root = names.root(0);
    let Ok(Some(alias)) = names.try_lookup(root, Namespace::Types, "alias") else { panic!("missing alias") };
    let answer = Written { kind: PathKind::Plain, segments: &["child", "answer"] };
    assert!(names.item_at(alias.def.key, Namespace::Values, answer, names.alloc()).is_ok());
    assert_eq!(names.try_lookup(root, Namespace::Types, "child"), Ok(None));
}

#[test]
fn relocated_module_claims_its_cfg_disabled_plain_child() {
    let inventory = Inventory {
        texts: Texts(&[&[
            ("/pkg/src/lib.rs", "#![no_core]\n#[path = \"alt.rs\"] mod alias;"),
            ("/pkg/src/alt.rs", "#[cfg(any())] mod child;"),
            ("/pkg/src/child.rs", ANSWER),
            ("/pkg/src/child/leaf.rs", ANSWER),
        ]]),
        paths: &["src/alt.rs", "src/child.rs", "src/child/leaf.rs"],
    };
    let names = inventory.resolve(BLAZE);
    let root = names.root(0);
    let Ok(Some(alias)) = names.try_lookup(root, Namespace::Types, "alias") else { panic!("missing alias") };
    assert_eq!(names.try_lookup(alias.def.key, Namespace::Types, "child"), Ok(None));
    assert_eq!(names.try_lookup(root, Namespace::Types, "child"), Ok(None));
}

#[test]
fn duplicate_inline_modules_share_pending_files_and_directories() {
    let inventory = Inventory {
        texts: Texts(&[&[
            ("/pkg/src/lib.rs", "#![no_core]\nmod a {} mod a {}"),
            ("/pkg/src/a/leaf.rs", ANSWER),
            ("/pkg/src/a/sub/leaf.rs", ANSWER),
        ]]),
        paths: &["src/a/leaf.rs", "src/a/sub/leaf.rs"],
    };
    let names = inventory.resolve(BLAZE);
    for path in ["/pkg/src/a/leaf.rs", "/pkg/src/a/sub", "/pkg/src/a/sub/leaf.rs"] {
        assert_eq!(names.krate(0).files.iter().filter(|file| file.path == path).count(), 1, "{path}");
    }
}

#[test]
fn cfg_exclusions_do_not_publish_or_resurrect_directory_modules() {
    let inventory = Inventory {
        texts: Texts(&[&[
            ("/pkg/src/lib.rs", "#![no_core]\n#[cfg(any())] mod written;"),
            ("/pkg/src/disabled.rs", "#![cfg(any())]\npub fn answer() {}"),
        ]]),
        paths: &["src/written.rs", "src/disabled.rs", "src/disabled/leaf.rs"],
    };
    let names = inventory.resolve(BLAZE);
    for name in ["written", "disabled"] {
        assert_eq!(names.try_lookup(names.root(0), Namespace::Types, name), Ok(None));
    }
    assert_eq!(names.krate(0).tree.modules.len(), 1);
}

#[test]
fn helper_import_requires_a_blaze_inventory_or_an_explicit_declaration() {
    static IMPLICIT: Inventory = Inventory {
        texts: Texts(&[&[("/pkg/src/lib.rs", IMPORT), ("/pkg/src/helper.rs", ANSWER)]]),
        paths: &["src/helper.rs"],
    };
    let explicit = Inventory {
        texts: Texts(&[&[
            ("/pkg/src/lib.rs", "#![no_core]\nmod helper; use helper::answer;"),
            ("/pkg/src/helper.rs", ANSWER),
        ]]),
        paths: IMPLICIT.paths,
    };
    for names in [
        IMPLICIT.resolve(BLAZE),
        IMPLICIT.resolve(StdIs::Bstd(edition::BlazeEdition::Blaze2027)),
        explicit.resolve(StdIs::Rust),
        explicit.resolve(BLAZE),
    ] {
        let root = names.root(0);
        let Ok(Some(import)) = names.try_lookup(root, Namespace::Values, "answer") else {
            panic!("missing import from helper.rs")
        };
        let qualified = Written { kind: PathKind::Plain, segments: &["helper", "answer"] };
        assert_eq!(names.item_at(root, Namespace::Values, qualified, names.alloc()).map(|item| item.def), Ok(import.def));
        assert_eq!(names.item_text(import.def.key).map(|item| item.text), Some(ANSWER));
        assert!(names.krate(0).done.values().all(|done| done.scope.0.errors.is_empty()));
    }
    let no_inventory = resolved(&[super::macro_edition::caller("/pkg/src/lib.rs", BLAZE)], &IMPLICIT.texts);
    for names in [IMPLICIT.resolve(StdIs::Rust), no_inventory] {
        assert_eq!(names.try_lookup(names.root(0), Namespace::Types, "helper"), Ok(None));
        assert_eq!(names.krate(0).files.len(), 1);
    }
}

#[test]
fn directory_only_and_file_backed_modules_own_their_children() {
    let inventory = Inventory {
        texts: Texts(&[&[
            ("/pkg/src/lib.rs", "#![no_core]\nmod written;"),
            ("/pkg/src/written.rs", "use self::leaf::answer;"),
            ("/pkg/src/written/leaf.rs", ANSWER),
            ("/pkg/src/sub/mod.rs", "use self::leaf::answer;"),
            ("/pkg/src/sub/leaf.rs", ANSWER),
            ("/pkg/src/virtual_parent/leaf.rs", ANSWER),
        ]]),
        paths: &[
            "src/virtual_parent/leaf.rs", "src/sub/leaf.rs", "src/written/leaf.rs",
            "src/sub/mod.rs", "src/written.rs",
        ],
    };
    let names = inventory.resolve(BLAZE);
    let root = names.root(0);
    assert_eq!(names.try_lookup(root, Namespace::Types, "leaf"), Ok(None));
    for name in ["sub", "virtual_parent", "written"] {
        let Ok(Some(parent)) = names.try_lookup(root, Namespace::Types, name) else { panic!("missing {name}") };
        let Ok(Some(leaf)) = names.try_lookup(parent.def.key, Namespace::Types, "leaf") else { panic!("missing {name}::leaf") };
        let Ok(Some(answer)) = names.try_lookup(leaf.def.key, Namespace::Values, "answer") else { panic!("missing answer") };
        assert_eq!(names.module_of(answer.def.key), Some(leaf.def.key));
        let imported = names.try_lookup(parent.def.key, Namespace::Values, "answer");
        assert_eq!(imported.map(|binding| binding.map(|b| b.def)), Ok((name != "virtual_parent").then_some(answer.def)));
    }
}

#[test]
fn canonical_inline_parent_keeps_its_inventory_descendants() {
    let inventory = Inventory {
        texts: Texts(&[&[
            ("/pkg/src/lib.rs", "#![no_core]\nmod \u{212A} {}"),
            ("/pkg/src/K/leaf.rs", "pub fn answer() -> i32 { 42 }"),
        ]]),
        paths: &["src/K/leaf.rs"],
    };
    let names = inventory.resolve(BLAZE);
    // Implicit children are private, so resolve the full path from their parent.
    let Ok(Some(parent)) = names.try_lookup(names.root(0), Namespace::Types, "\u{212A}") else {
        panic!("missing written parent")
    };
    let answer = Written { kind: PathKind::Crate, segments: &["\u{212A}", "leaf", "answer"] };
    assert!(names.item_at(parent.def.key, Namespace::Values, answer, names.alloc()).is_ok());
}

#[test]
fn written_inline_module_shadows_its_inventory_file() {
    let inventory = Inventory {
        texts: Texts(&[&[
            ("/pkg/src/lib.rs", "#![no_core]\nmod helper { pub fn written() {} } use helper::written;"),
            ("/pkg/src/helper.rs", ANSWER),
        ]]),
        paths: &["src/helper.rs"],
    };
    let names = inventory.resolve(BLAZE);
    let root = names.root(0);
    let Ok(Some(helper)) = names.try_lookup(root, Namespace::Types, "helper") else { panic!("missing helper") };
    assert_eq!(names.try_lookup(helper.def.key, Namespace::Values, "answer"), Ok(None));
    assert!(matches!(names.try_lookup(root, Namespace::Values, "written"), Ok(Some(_))));
}

const DEP: &str = "#![no_core]
#[macro_export]
macro_rules! made { () => {} }
pub mod a {
    pub fn open() {}
    fn shut() {}
    pub struct Kept;
    pub struct Named { x: u8 }
    pub enum Way { Up, #[cfg(nothing)] Gone, Down(u8) }
    impl Kept {
        #[cfg(nothing)]
        fn gone() {}
        pub fn new() -> Kept { Kept }
        const C: u8 = 0;
    }
}
";

const USER: &str = "#![no_core]
pub fn main() {}
";

static TEXTS: Texts = Texts(&[&[("/user/lib.rs", USER)], &[("/dep/lib.rs", DEP)]]);

/// libc's shape (libc-0.2.191 src/lib.rs): a `#[macro_use] mod macros;` defines `cfg_if!`, and
/// the crate's `extern crate .. as core;` and its modules are written inside `cfg_if!` calls.
const SHAPED: &str = "#![no_core]
#[macro_use]
mod macros;
cfg_if! { extern crate dep as core; }
cfg_if! { mod unix; }
pub use core::a::open;
";

const SHAPED_MACROS: &str = "macro_rules! cfg_if { ($($t:tt)*) => { $($t)* } }
";

/// `::core::a::Named` is the derives' path form (`::core::clone::Clone`): `::` begins at the
/// extern prelude, which holds the macro-written `core` (the Reference, "Paths", "Path
/// qualifiers": `::` from 2018 begins at the extern prelude).
const SHAPED_UNIX: &str = "cfg_if! { pub fn u() {} }
pub use core::a::Kept;
pub use ::core::a::Named;
";

static SHAPED_TEXTS: Texts = Texts(&[&[("/user/lib.rs", SHAPED), ("/user/macros.rs", SHAPED_MACROS), ("/user/unix.rs", SHAPED_UNIX)], &[("/dep/lib.rs", DEP)]]);

#[test]
fn generated_module_reports_both_files_and_takes_flat_file() {
    static SOURCES: Texts = Texts(&[&[
        ("/user/lib.rs", "#![no_core]\nmacro_rules! make { () => { mod x; } } make!{} use x::answer;"),
        ("/user/x.rs", ANSWER),
        ("/user/x/mod.rs", "pub fn other() {}"),
    ]]);
    let names = resolved(&[input("user", "/user/lib.rs", &[])], &SOURCES);
    assert!(names.krate(0).tree.notes.iter().any(|note| matches!(note, WalkNote::BothFiles { .. })));
    assert!(matches!(names.try_lookup(names.root(0), Namespace::Values, "answer"), Ok(Some(_))));
}

#[test]
fn private_enum_bounds_direct_and_aliased_variant_exports() {
    static SOURCES: Texts = Texts(&[&[("/user/lib.rs", "#![no_core]
        enum E { V, W }
        use self::E as Alias;
        pub use self::E::V;
        pub use self::Alias::W;")]]);
    let names = resolved(&[input("user", "/user/lib.rs", &[])], &SOURCES);
    for variant in ["V", "W"] {
        for ns in [Namespace::Types, Namespace::Values] {
            assert!(matches!(names.try_lookup(names.root(0), ns, variant),
                Ok(Some(binding)) if matches!(binding.vis, Visibility::Crate(_))));
        }
        assert!(names.krate(0).done.iter().any(|(_, done)| done.scope.0.errors.iter().any(|error| {
            matches!(error, ScopeError::WiderReexport { name, .. } if *name == variant)
        })), "{variant}");
    }
}

#[test]
fn private_alias_does_not_narrow_public_enum_variants() {
    static SOURCES: Texts = Texts(&[
        &[("/user/lib.rs", "#![no_core]
            pub enum E { V }
            use self::E as Alias;
            pub use self::Alias::V;
            use dep::External as Imported;
            pub use self::Imported::W;")],
        &[("/dep/lib.rs", "#![no_core] pub enum External { W }")],
    ]);
    let crates = [input("user", "/user/lib.rs", &[("dep", 1)]), input("dep", "/dep/lib.rs", &[])];
    let names = resolved(&crates, &SOURCES);
    for variant in ["V", "W"] {
        for ns in [Namespace::Types, Namespace::Values] {
            assert!(matches!(names.try_lookup(names.root(0), ns, variant),
                Ok(Some(binding)) if binding.vis == Visibility::Public), "{variant} in {ns:?}");
        }
    }
    assert!(!names.krate(0).done.iter().any(|(_, done)| done.scope.0.errors.iter().any(|error| {
        matches!(error, ScopeError::WiderReexport { .. })
    })));
}

#[test]
fn held_body_imports_variant_through_alias_of_unloaded_enum() -> Result<(), std::string::String> {
    use crate::prepares::Prepares;
    use crate::resolve::{BodyDeps, solve_held_body};
    use crate::surface::BlockScopes;
    use crate::task::Par;

    struct HoldBodies;
    impl Par for HoldBodies {
        fn map<T, F: Fn(usize) -> T>(&self, n: usize, f: F, out: &mut crate::guarded::GuardedVec<'_, T>) {
            Serial.map(n, f, out);
        }

        fn block_scopes(&self) -> BlockScopes {
            BlockScopes::Bodies
        }
    }

    static SOURCES: Texts = Texts(&[&[("/user/lib.rs", "#![no_core]
        mod inner { pub enum E { V } }
        use inner::E as Alias;
        fn f() { use crate::Alias::V; }")]]);
    let bump = super::SyncFrame::leaked();
    let krate = input("user", "/user/lib.rs", &[]);
    let names = resolve_crates(&[krate], Sysroot::default(), &SOURCES, &HoldBodies, bump)
        .map_err(|error| std::format!("{error}"))?;
    let c = names.krate(0);
    let body = *c.bodies.first().ok_or("expected a held body for f")?;
    let deps = BodyDeps::of_names(&names, 0, bump.alloc());
    let solved = solve_held_body(c, &deps, &krate, 0, body, &SOURCES, Prepares::new_in(bump), bump)
        .map_err(|error| std::format!("{error}"))?;
    assert_eq!(solved.reads.modules.as_slice(), &[names.root(0)]);
    let [owner] = solved.reads.enums.as_slice() else {
        return Err(std::format!("expected only E, got {:?}", solved.reads.enums));
    };
    let [variant] = names.variants(*owner).ok_or("missing variants for E")? else {
        return Err(std::string::String::from("expected E to have one variant"));
    };
    let [(_, scope)] = solved.scopes.as_slice() else {
        return Err(std::format!("expected one block in f, got {}", solved.scopes.len()));
    };
    assert!(scope.0.errors.is_empty(), "{:?}", scope.0.errors);
    for ns in [Namespace::Types, Namespace::Values] {
        assert_eq!(scope.0.get(ns, "V").map(|binding| binding.def.key), Some(variant.key), "{ns:?}");
    }
    Ok(())
}

#[test]
fn self_glob_fails_as_an_import() {
    static SOURCES: Texts = Texts(&[&[("/user/lib.rs", "#![no_core]\nuse self::*;")]]);
    let names = resolved(&[input("user", "/user/lib.rs", &[])], &SOURCES);
    assert!(names.krate(0).done.iter().any(|(_, done)| done.scope.0.errors.iter().any(|error| {
        matches!(error, ScopeError::Import { why: Unresolved::NotFound, .. })
    })));
}

#[test]
fn path_root_segment_is_the_extern_prelude_from_2018() {
    let crates = [input("user", "/user/lib.rs", &[("dep", 1)]), input("dep", "/dep/lib.rs", &[])];
    let names = resolved(&crates, &TEXTS);
    let root = names.root(0);
    let at = |segments: &'static [&'static str]| names.item_at(root, Namespace::Values, Written { kind: PathKind::Plain, segments }, Alloc::global());
    let open = at(&["{{root}}", "dep", "a", "open"]).unwrap_or_else(|e| panic!("`{{{{root}}}}::dep::a::open`: {e}"));
    assert_eq!(open.krate, 1, "`::dep::a::open` is dep's");
    let main = at(&["{{root}}", "main"]).map(|f| f.def);
    assert_eq!(main.map_err(|e| (e.at, e.why)), Err((1, Why::NotFound)), "`::main` names no crate in 2021");
}

/// The Reference, "Extern crate declarations" and "Extern prelude": an `extern crate` in the
/// crate root adds its name to the extern prelude, also when a macro's expansion writes it.
#[test]
fn libc_shape_macro_written_extern_crate_and_modules() {
    let crates = [input("user", "/user/lib.rs", &[("dep", 1)]), input("dep", "/dep/lib.rs", &[])];
    let names = resolved(&crates, &SHAPED_TEXTS);
    let root = names.root(0);
    let at = |ns, segments: &'static [&'static str]| names.item_at(root, ns, Written { kind: PathKind::Plain, segments }, Alloc::global());
    let open = at(Namespace::Values, &["open"]).unwrap_or_else(|e| panic!("`open`, imported through the macro-written `core`: {e}"));
    assert_eq!(open.krate, 1, "`open` is dep's");
    let u = at(Namespace::Values, &["unix", "u"]).unwrap_or_else(|e| panic!("`unix::u`, written by `cfg_if!` in a macro-written module: {e}"));
    assert_eq!(u.krate, 0, "`unix::u` is user's");
    let kept = at(Namespace::Types, &["unix", "Kept"]).unwrap_or_else(|e| {
        let errors: std::vec::Vec<_> = names.krate(0).done.values().map(|d| &d.scope.0.errors).collect();
        panic!("`unix::Kept`, imported in the macro-written module through `core`: {e}; errors {errors:?}; notes {:?}", names.notes(0))
    });
    assert_eq!(kept.krate, 1, "`Kept` is dep's");
    let named = at(Namespace::Types, &["unix", "Named"]).unwrap_or_else(|e| panic!("`unix::Named`, imported by `::core::a::Named`: {e}"));
    assert_eq!(named.krate, 1, "`Named` is dep's");
}

#[test]
fn item_at_names_a_dependency_s_macro_and_says_why_not() {
    let crates = [input("user", "/user/lib.rs", &[("dep", 1)]), input("dep", "/dep/lib.rs", &[])];
    let names = resolved(&crates, &TEXTS);
    let root = names.root(0);
    let at = |ns, segments: &'static [&'static str]| names.item_at(root, ns, Written { kind: PathKind::Plain, segments }, Alloc::global());
    let made = at(Namespace::Macros, &["dep", "made"]).unwrap_or_else(|e| panic!("`dep::made`: {e}"));
    assert_eq!(made.krate, 1, "`dep::made` is dep's");
    assert_eq!(made.macro_src.map(|m| m.name), Some("made"), "`dep::made`'s source");
    let open = at(Namespace::Values, &["dep", "a", "open"]).unwrap_or_else(|e| panic!("`dep::a::open`: {e}"));
    assert_eq!((open.krate, open.def.kind, open.macro_src.is_none()), (1, DefKind::Other, true), "`dep::a::open`");
    let shut = at(Namespace::Values, &["dep", "a", "shut"]).map(|f| f.def);
    assert_eq!(shut.map_err(|e| (e.at, e.why)), Err((2, Why::Private)), "`dep::a::shut` is private to dep");
    let none = at(Namespace::Macros, &["dep", "unmade"]).map(|f| f.def);
    assert_eq!(none.map_err(|e| (e.at, e.why)), Err((1, Why::NotFound)), "`dep::unmade`");
    // A segment before the last is a type: `open` is a value, so not found there.
    let through_fn = at(Namespace::Values, &["dep", "a", "open", "more"]).map(|f| f.def);
    assert_eq!(through_fn.map_err(|e| (e.at, e.why)), Err((2, Why::NotFound)), "`dep::a::open::more`");
    let assoc = at(Namespace::Values, &["dep", "a", "Kept", "new"]).map(|f| f.def);
    assert_eq!(assoc.map_err(|e| (e.at, e.why)), Err((3, Why::NotAModule)), "`dep::a::Kept::new` is the type checker's");
}

#[test]
fn members_ctors_and_variants_are_as_written_under_the_cfg() {
    let crates = [input("user", "/user/lib.rs", &[("dep", 1)]), input("dep", "/dep/lib.rs", &[])];
    let names = resolved(&crates, &TEXTS);
    let root = names.root(0);
    let def = |segments: &'static [&'static str]| {
        names.item_at(root, Namespace::Types, Written { kind: PathKind::Plain, segments }, Alloc::global()).unwrap_or_else(|e| panic!("{segments:?}: {e}")).def.key
    };
    let kept = def(&["dep", "a", "Kept"]);
    assert_eq!(names.ctor(kept), Some(kept), "a unit struct is its own constructor");
    assert_eq!(names.ctor(def(&["dep", "a", "Named"])), None, "a struct with named fields has none");
    let way: Vec<&str> = names.variants(def(&["dep", "a", "Way"])).unwrap_or(&[]).iter().map(|v| v.name).collect();
    assert_eq!(way, ["Up", "Down"], "variants in order, the cfg'd-out one gone");
    let impls = &names.krate(1).tables.impls;
    assert_eq!(impls.len(), 1, "dep's one impl");
    let members: Vec<Option<&str>> = names.members(impls[0].key).unwrap_or(&[]).iter().map(|m| m.name).collect();
    assert_eq!(members, [Some("new"), Some("C")], "the impl's members in order, the cfg'd-out one gone");
}

/// Reduced from the pinned library's core/src/num/mod.rs (`impl u32 { uint_impl! { Self = u32,
/// BITS = 32, MAX = 4294967295, .. } }`, whose transcription writes `pub const BITS`,
/// `pub const MAX` and the methods), a trait whose provided methods a call writes, and a call
/// that writes another call.
const MEMBERS_BY_CALLS: &str = "#![no_core]
macro_rules! uint_impl {
    (Self = $SelfT:ty, BITS = $BITS:literal, MAX = $MaxV:literal,) => {
        pub const MIN: Self = 0;
        pub const MAX: Self = $MaxV;
        pub const BITS: u32 = $BITS;
        pub const fn count_ones(self) -> u32 { 0 }
        more_impl! { $SelfT }
    };
}
macro_rules! more_impl { ($T:ty) => { pub const fn is_zero(self) -> bool { true } }; }
macro_rules! provided { () => { fn hello(&self) {} fn bye(&self) {} }; }
pub struct U;
impl U {
    uint_impl! { Self = U, BITS = 32, MAX = 4294967295, }
    pub fn written() {}
}
pub trait Greet { fn name(&self); provided!(); }
";

static MEMBERS_TEXTS: Texts = Texts(&[&[("/m/lib.rs", MEMBERS_BY_CALLS)]]);

/// The Reference, "Macro invocation": "A macro invocation expands a macro at compile time and
/// replaces the invocation with the result of the macro. Macros may be invoked in the following
/// situations: [..] Items including associated items". A call in an `impl` or `trait` body is
/// expanded through the same hook as a module's, and each associated item it writes (a call it
/// writes in turn too) is the owner's member, keyed by owner, kind and name, carrying the call
/// that wrote it.
#[test]
fn a_macro_call_in_an_impl_or_trait_body_writes_its_members() {
    let crates = [input("m", "/m/lib.rs", &[])];
    let names = resolved(&crates, &MEMBERS_TEXTS);
    let impls = &names.krate(0).tables.impls;
    assert_eq!(impls.len(), 1, "one impl");
    let members = names.members(impls[0].key).unwrap_or(&[]);
    let mut named: Vec<&str> = members.iter().filter_map(|m| m.name).collect();
    named.sort_unstable();
    assert_eq!(named, ["BITS", "MAX", "MIN", "count_ones", "is_zero", "written"], "every member the calls wrote, beside the written one");
    let by = |name: &str| members.iter().find(|m| m.name == Some(name)).map(|m| m.written_by);
    assert_eq!(by("written"), Some(None), "a written member names no call");
    let (max, zero) = (by("MAX").flatten(), by("is_zero").flatten());
    assert!(max.is_some() && zero.is_some() && max != zero, "each member names the call that wrote it: {max:?} {zero:?}");
    let root = names.root(0);
    let greet = names
        .item_at(root, Namespace::Types, Written { kind: PathKind::Plain, segments: &["Greet"] }, Alloc::global())
        .unwrap_or_else(|e| panic!("`Greet`: {e}"))
        .def
        .key;
    let mut provided: Vec<&str> = names.members(greet).unwrap_or(&[]).iter().filter_map(|m| m.name).collect();
    provided.sort_unstable();
    assert_eq!(provided, ["bye", "hello", "name"], "the trait's provided methods a call wrote");
}

/// serde_core's shape (serde_core-1.0.229 src/macros.rs): `forward_to_deserialize_any!` is
/// `#[macro_export(local_inner_macros)]` and writes `forward_to_deserialize_any_helper!{..}`
/// calls, single-name, in an `impl Deserializer` body of a crate that never names the helper.
const INNER_DEP: &str = "#![no_core]
#[macro_export(local_inner_macros)]
macro_rules! outer { ($($f:ident)*) => { $(helper!{$f})* } }
#[doc(hidden)]
#[macro_export]
macro_rules! helper { ($f:ident) => { fn $f() {} } }
";

const INNER_USER: &str = "#![no_core]
use dep::outer;
pub struct S;
impl S { outer! { a b } }
";

static INNER_TEXTS: Texts = Texts(&[&[("/user/lib.rs", INNER_USER)], &[("/dep/lib.rs", INNER_DEP)]]);

/// The Reference, "Macros By Example", "Hygiene": "Additionally, the `local_inner_macros` key
/// can be used to automatically prefix all contained macro invocations with `$crate::`." The
/// helper a `local_inner_macros` macro's body calls by one name is the defining crate's, found
/// from the calling crate where no such name is in scope, and the members it writes are the
/// impl's.
#[test]
fn a_local_inner_macros_body_calls_its_own_crate_s_macros() {
    let crates = [input("user", "/user/lib.rs", &[("dep", 1)]), input("dep", "/dep/lib.rs", &[])];
    let names = resolved(&crates, &INNER_TEXTS);
    let impls = &names.krate(0).tables.impls;
    assert_eq!(impls.len(), 1, "one impl");
    let mut named: Vec<&str> = names.members(impls[0].key).unwrap_or(&[]).iter().filter_map(|m| m.name).collect();
    named.sort_unstable();
    assert_eq!(named, ["a", "b"], "the members the defining crate's helper wrote");
}

/// Same-crate `#[macro_export(local_inner_macros)]`: invoking it inside a submodule that defines a
/// shadowing `macro_rules! helper` MUST still resolve `helper!` to the crate root's exported
/// macro (`$crate::helper!`), never the submodule's local shadow.
const SAME_CRATE_INNER: &str = "#![no_core]
#[macro_export(local_inner_macros)]
macro_rules! outer { ($f:ident) => { helper!{$f} } }
#[macro_export]
macro_rules! helper { ($f:ident) => { fn $f() {} } }
pub mod sub {
    macro_rules! helper { ($f:ident) => { fn shadowed_wrong() {} } }
    pub struct S;
    impl S { crate::outer! { from_root } }
}
";

static SAME_CRATE_INNER_TEXTS: Texts = Texts(&[&[("/same/lib.rs", SAME_CRATE_INNER)]]);

#[test]
fn same_crate_local_inner_macros_resolves_at_crate_root_over_submodule_shadow() {
    let crates = [input("same", "/same/lib.rs", &[])];
    let names = resolved(&crates, &SAME_CRATE_INNER_TEXTS);
    let impls = &names.krate(0).tables.impls;
    assert_eq!(impls.len(), 1, "one impl");
    let named: Vec<&str> = names.members(impls[0].key).unwrap_or(&[]).iter().filter_map(|m| m.name).collect();
    assert_eq!(named, ["from_root"], "same-crate local_inner_macros must resolve at crate root, not submodule shadow");
}

/// The pinned library's shape (alloc's `use core::str;` beside `&str` and `str::from_utf8`): a
/// module named `str` in scope beside the built-in type `str`.
const STR_DEP: &str = "#![no_core]
pub mod str { pub fn from_utf8() {} }
";

const STR_USER: &str = "#![no_core]
use dep::str;
pub fn f(_: &str) { str::from_utf8(); }
pub mod own {
    pub struct str;
    pub fn g(_: &str) {}
}
";

static STR_TEXTS: Texts = Texts(&[&[("/user/lib.rs", STR_USER)], &[("/dep/lib.rs", STR_DEP)]]);

/// The Reference, "Preludes", "Language prelude": "The language prelude includes names of types
/// and attributes that are built-in to the language. The language prelude is always in scope."
/// and "Scopes", "Prelude scopes": "The prelude names may be shadowed by declarations in a
/// module." It says nothing of a module of a built-in type's name; the pinned library writes
/// `use core::str;` and then `&str` and `str::from_utf8(..)` in one file, so a whole one-segment
/// path in type position whose lexical binding is a MODULE is the built-in type (a module is never
/// a type), while as a path's first segment the module stands; a struct of the name shadows the
/// built-in as the Reference says.
#[test]
fn builtin_type_name_beside_a_module_of_its_name() {
    let crates = [input("user", "/user/lib.rs", &[("dep", 1)]), input("dep", "/dep/lib.rs", &[])];
    let names = resolved(&crates, &STR_TEXTS);
    let root = names.root(0);
    let path = |module, ns, segments: &'static [&'static str]| {
        names.path(module, ns, Written { kind: PathKind::Plain, segments }, Alloc::global()).unwrap_or_else(|e| panic!("{segments:?}: {e}"))
    };
    let ty = path(root, Namespace::Types, &["str"]);
    assert_eq!((ty.def, ty.consumed), (crate::builtin::builtin_type("str").expect("`str` is built in"), 1), "`&str` beside `use dep::str;`");
    let call = path(root, Namespace::Values, &["str", "from_utf8"]);
    assert_eq!(call.consumed, 2, "`str::from_utf8` walks through the module");
    assert_eq!(names.crate_of(call.def.key), Some(1), "`str::from_utf8` is dep's fn");
    let own = names.item_at(root, Namespace::Types, Written { kind: PathKind::Plain, segments: &["own"] }, Alloc::global()).unwrap_or_else(|e| panic!("`own`: {e}"));
    let shadow = path(own.def.key, Namespace::Types, &["str"]);
    assert_eq!((shadow.def.kind, names.crate_of(shadow.def.key)), (DefKind::Other, Some(0)), "`struct str;` shadows the built-in");
    assert_ne!(Some(shadow.def), crate::builtin::builtin_type("str"), "the local struct, not the built-in");
}

/// The `uint` crate's `#[doc(hidden)] pub use core as core_;` and its `construct_uint!`
/// writing `$crate::core_::ops::Mul` (expanded in discv5): a `pub use` of an extern-prelude
/// crate under a new name is a public re-export (the Reference, "Use declarations", "Use
/// visibility"), so `uint::core_::ops::Mul` resolves from any crate, from the user's own text and
/// from the expansion of uint's macro alike. The `extern crate base;` stands for the `extern crate
/// core;` every root is given (private): `base` names that item first, and a single `use` of an
/// extern crate item keeps its own visibility (rustc's `pub_use_of_private_extern_crate_hack` in
/// `Resolver::import`; at most a lint, never a narrower binding).
const UINT: &str = "#![no_core]
extern crate base;
#[doc(hidden)]
pub use base as base_;
#[macro_export]
macro_rules! construct {
    () => { pub use $crate::base_::ops::Mul as Made; };
}
";
const BASE: &str = "#![no_core]
pub mod ops { pub trait Mul {} }
";
const UINT_USER: &str = "#![no_core]
uint::construct!();
";
static UINT_TEXTS: Texts = Texts(&[&[("/user/lib.rs", UINT_USER)], &[("/uint/lib.rs", UINT)], &[("/base/lib.rs", BASE)]]);

#[test]
fn a_pub_use_of_a_crate_renamed_is_a_public_re_export() {
    let crates = [input("user", "/user/lib.rs", &[("uint", 1)]), input("uint", "/uint/lib.rs", &[("base", 2)]), input("base", "/base/lib.rs", &[])];
    let names = resolved(&crates, &UINT_TEXTS);
    let root = names.root(0);
    let at = |segments: &'static [&'static str]| names.item_at(root, Namespace::Types, Written { kind: PathKind::Plain, segments }, Alloc::global());
    let plain = at(&["uint", "base_", "ops", "Mul"]).unwrap_or_else(|e| panic!("`uint::base_::ops::Mul`: {e}"));
    assert_eq!(plain.krate, 2, "`uint::base_::ops::Mul` is base's");
    let made = at(&["Made"]).unwrap_or_else(|e| {
        let errors: Vec<_> = names.krate(0).done.values().map(|d| &d.scope.0.errors).collect();
        panic!("`Made`, imported by uint's macro through `$crate::base_`: {e}; errors {errors:?}")
    });
    assert_eq!(made.krate, 2, "`Made` is base's `Mul`");
}

/// Rule 3: a crate resolved while a dependency it names is not finished is refused by name
/// (`NamesError::DepNotFinished`), never resolved with that name left out of its root. The
/// wrong version (the dependency dropped from the extern prelude) resolves `user` and fails
/// here with `resolved anyway`. Passes printing nothing.
#[test]
fn a_dependency_not_finished_is_refused_by_name() {
    let crates = [input("user", "/user/lib.rs", &[("dep", 1)]), input("dep", "/dep/lib.rs", &[])];
    let frame = blaze_mem::Frame::new(blaze_mem::Tag::Nameres).expect("frame");
    let erased = blaze_own::Erased::new(&frame);
    let bump = erased.bump();
    let alloc = bump.alloc();
    let graph = crate::resolve::graph_of(&crates, Sysroot::default(), alloc).unwrap_or_else(|e| panic!("the graph: {e}"));
    // Nothing finished: `dep` is not resolved before `user`.
    let finished: [Option<crate::crate_scope::Dep<'_>>; 2] = [None, None];
    let by_prefix = blaze_hash::HashMap::new_in(alloc);
    let built = crate::resolve::Built { crates: &finished, by_prefix: &by_prefix, asked: None };
    let got = crate::resolve::resolve_one(
        &graph,
        &crates[0],
        crate::graph::CrateId(0),
        0,
        &built,
        &TEXTS,
        &Serial,
        crate::prepares::Prepares::new_in(bump),
        &crate::expansions::KeptExpansions::none(alloc),
        bump,
    );
    match got {
        Err(crate::resolve::NamesError::DepNotFinished { krate, name, dep }) => assert_eq!((krate, name, dep), ("user", "dep", "dep")),
        Err(e) => panic!("another refusal: {e}"),
        Ok(_) => panic!("resolved anyway: `dep` left out of user's root"),
    }
}

/// Regression for `sha1_smol@1.0.1` (`r#try!` in a body): `body_macros::Scoped::resolve` must
/// strip the `r#` raw-identifier prefix on macro path segments (matching `task::lower::unraw`
/// on definitions) while still refusing unknown raw-identifier macro names.
#[test]
fn raw_ident_macro_call_strips_r_hash_prefix() {
    use blaze_expand::ProcKind;
    use blaze_zir::body::by_name::{MacroNames, PathAt};

    static RAW_TEXTS: Texts = Texts(&[&[(
        "/k/src/lib.rs",
        "#![no_core]\n#[macro_export]\nmacro_rules! r#try { ($e:expr) => { $e }; }\n",
    )]]);
    let mut k = input("k", "/k/src/lib.rs", &[]);
    k.shown_from = "/k/";
    let names = resolved(&[k], &RAW_TEXTS);
    let scoped = crate::body_macros::Scoped { names: &names, module: names.root(0), prepared: None };
    let frame = blaze_mem::Frame::new(blaze_mem::Tag::Nameres).expect("frame");
    let erased = blaze_own::Erased::new(&frame);
    let alloc = erased.bump().alloc();
    for call_path in ["r#try", "crate::r#try", "self::r#try"] {
        if let Err(err) = scoped.resolve(call_path, PathAt::default(), ProcKind::FnLike, alloc) {
            panic!("expected raw-ident macro path `{call_path}` to resolve, got {err:?}");
        }
    }
    assert!(
        scoped.resolve("r#missing", PathAt::default(), ProcKind::FnLike, alloc).is_err(),
        "unknown raw-ident macro path must still fail resolution"
    );
}
