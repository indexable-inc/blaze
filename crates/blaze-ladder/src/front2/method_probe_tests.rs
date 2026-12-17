//! The method probe keeps a trait candidate only where its trait ref may hold: the impl the
//! solver selects has its where-clauses evaluated, nested auto-trait goals included, so a
//! candidate whose clause is decided false is dropped and the probe goes on to the next
//! autoref ("autoref specialization"); an undecided clause (an inference variable, a closure's
//! captures before they are inferred) keeps it (rustc_hir_typeck method/probe.rs
//! `consider_probe`, `TraitCandidate`, `predicate_may_hold`). When nothing applies, E0599 names
//! the first candidate's failing clause and the trait ref it is required by (blaze-typeck
//! rules/method.rs `failed_impl_clause`, `unmet_impl_clause`).
//!
//! Each row's pick is made visible to the check by the type the method returns: `Is::kind`
//! gives `u8`, `Isnt::kind` gives `&'static str`, and the row binds the one rustc picks.

use crate::crates::{DirShelf, Inputs, Toolchain, UserCrate};
use crate::front2::project::{BodyRef, ProjectWorld};
use crate::refusal::SourceFile;

const SOURCE: &str = r#"
#![feature(auto_traits, negative_impls)]
use core::cell::Cell;

auto trait Pure {}
impl<T: ?Sized> !Pure for core::cell::UnsafeCell<T> {}

// The brief's program, as written.
struct P<T>(T);
trait Yes { fn ok(&self) -> bool { true } }
impl<T: Pure> Yes for P<T> {}
trait No { fn ok(&self) -> bool { false } }
impl<T> No for &P<T> {}
fn brief() { assert!(!(&P(core::cell::Cell::new(0))).ok()); assert!((&P(0u8)).ok()); }

// The same probe with the pick in the type.
struct R<T>(T);
trait Is { fn kind(&self) -> u8 { 1 } }
impl<T: Pure> Is for R<T> {}
trait Isnt { fn kind(&self) -> &'static str { "impure" } }
impl<T> Isnt for &R<T> {}

// `R<u8>: Is` holds at the first step, by value.
fn pure_by_value() { let _v: u8 = (&R(0u8)).kind(); }
// `R<Cell<u8>>: Is` selects the impl and `Cell<u8>: Pure` fails: dropped, and the autoref
// step's `Isnt` is the pick.
fn impure_by_autoref() { let _v: &str = (&R(Cell::new(0u8))).kind(); }

// Closures whose captures another body decided (an opaque type's auto traits leak).
fn reads_nothing() -> impl Fn() -> u8 { || 1 }
fn reads_cell(c: &Cell<u8>) -> impl Fn() -> u8 + '_ { move || c.get() }
fn closure_pure() { let _v: u8 = (&R(reads_nothing())).kind(); }
fn closure_impure() { let c = Cell::new(0u8); let _v: &str = (&R(reads_cell(&c))).kind(); }

// A closure of this body: its captures are inferred after the body is typed, so at the probe
// `{closure}: Pure` is undecided and `Is` is kept and picked, as rustc does.
fn local_closure_pure() { let _v: u8 = (&R(|| 1u8)).kind(); }
// CONTROL, rustc rejects: `Is` is picked as above, then `&Cell<u8>: Pure` fails (E0277).
fn local_closure_cell() { let c = Cell::new(0u8); let _v: u8 = (&R(|| c.get())).kind(); }

// CONTROL: `R<?T>: Is` is undecided at the probe (`?T` a variable), so `Is` is kept and picked
// (dropping it would pick `Isnt` and refuse `_v: u8`).
fn ambiguous_kept() { let r = R(Default::default()); let _v: u8 = (&r).kind(); let _w: u16 = r.0; }

// CONTROL: both candidates' clauses fail. E0599 names the first candidate's (by value,
// `Shared: Pure` required by `Q<Shared>: First`).
struct Shared(Cell<u8>);
struct Q<T>(T);
trait First { fn get(&self) -> u8 { 1 } }
impl<T: Pure> First for Q<T> {}
trait Second { fn get(&self) -> u8 { 2 } }
impl<T: Clone> Second for &Q<T> {}
fn both_fail() { let _ = (&Q(Shared(Cell::new(0)))).get(); }

fn main() {}
"#;

/// Prints `test front2::method_probe_tests::a_trait_candidate_whose_impl_clause_fails_is_dropped ... ok`.
#[test]
fn a_trait_candidate_whose_impl_clause_fails_is_dropped() {
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let home = crate::must_ok(std::env::var("HOME"), "HOME is set");
    let shelf = std::format!("{home}/{}", blaze_paths::home::TOOLCHAIN);
    let tc = crate::must_ok(Toolchain::open(&mut DirShelf::new(shelf)), "installed toolchain");
    let files = [("/probe_clauses/src/main.rs".to_string(), SOURCE.to_string())];
    let edition = crate::must_ok(edition::PackageEdition::of_manifest("2024"), "Rust 2024");
    let user = UserCrate { name: "probe_clauses", dir: "/probe_clauses/", root: "/probe_clauses/src/main.rs", files: &files, edition, panic: blaze_build::Panic::Unwind };
    let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "checker frame");
    let erased = blaze_own::Erased::new(&frame);
    let inputs = crate::must_ok(Inputs::new(&user, &tc), "fixture inputs");
    let crates = inputs.crates();
    let names = crate::must_ok(inputs.resolve(&crates, erased.bump()), "fixture names");
    let sources = [SourceFile { path: "src/main.rs", text: SOURCE }];
    let mut world = crate::must_ok(ProjectWorld::new(&names, &frame, &sources, alloc), "front2");
    let bodies = world.bodies(alloc);
    let body = |name: &str| {
        bodies
            .iter()
            .find_map(|&(body, _)| match body {
                BodyRef::Free(k) if names.item_text(k)?.name == Some(name) => Some(body),
                BodyRef::Free(_) | BodyRef::Member { .. } => None,
            })
            .unwrap_or_else(|| panic!("missing fixture function `{name}`"))
    };

    // Rust accepts each, with the pick its binding names.
    for name in ["brief", "pure_by_value", "impure_by_autoref", "closure_pure", "closure_impure", "local_closure_pure", "ambiguous_kept"] {
        let v = world.check(body(name), alloc);
        assert!(v.is_clean() && v.undecided.is_empty() && v.gaps.is_empty(), "{name}: {v:?}");
    }

    // rustc picks `Is` for a closure of the body (its captures undecided at the probe), then
    // reports the capture's `Cell` (E0277), not a mismatched `u8` (E0308).
    let v = world.check(body("local_closure_cell"), alloc);
    assert!(v.refused.is_none() && v.gaps.is_empty(), "local_closure_cell: {v:?}");
    assert!(!v.diagnostics.is_empty() && v.diagnostics.iter().all(|d| d.code == "E0277"), "local_closure_cell: {v:?}");

    // No candidate applies: one E0599 at the method, naming the FIRST candidate's clause.
    let v = world.check(body("both_fail"), alloc);
    assert!(v.refused.is_none() && v.gaps.is_empty(), "both_fail: {v:?}");
    let [d] = v.diagnostics.as_slice() else { panic!("one E0599 for `get`: {v:?}") };
    assert_eq!(d.code, "E0599", "{v:?}");
    assert!(d.text.contains("Pure") && d.text.contains("First") && !d.text.contains("Clone"), "the first candidate's bound: {v:?}");
}
