//! E0496 end to end: a body whose head declares a lifetime named as one already in scope is
//! not checked as if the inner name were the outer (heads_regions.rs `Scope::item`,
//! `ClauseBinder::of`, `RegionsRefusal::Shadowed`); sibling items reusing a name are clean.

use crate::crates::{DirShelf, Inputs, Toolchain, UserCrate};
use crate::front2::project::{BodyRef, ProjectWorld};
use crate::refusal::SourceFile;

const SOURCE: &str = r#"
pub struct L<'a>(&'a u8);
pub trait Tr {}
impl<'a> L<'a> {
    // E0496: the method's `'a` shadows the impl's.
    pub fn shadows<'a>(&self, x: &'a u8) -> &'a u8 { x }
    // E0496: a where predicate's `for<'a>` inside the impl's `'a`.
    pub fn binder_shadows(&self) where for<'a> &'a u8: Tr {}
    // CONTROLS: another name; the same other name in a sibling method.
    pub fn other<'b>(&self, x: &'b u8) -> &'b u8 { x }
    pub fn other_again<'b>(&self, x: &'b u8) -> &'b u8 { x }
}
// CONTROL: `'a` in two sibling free fns.
pub fn free_a<'a>(x: &'a u8) -> &'a u8 { x }
pub fn free_a_again<'a>(x: &'a u8) -> &'a u8 { x }
fn main() {}
"#;

/// Prints `test front2::lifetime_shadow_tests::a_head_shadowing_a_lifetime_in_scope_is_refused ... ok`.
#[test]
fn a_head_shadowing_a_lifetime_in_scope_is_refused() {
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let home = crate::must_ok(std::env::var("HOME"), "HOME is set");
    let shelf = std::format!("{home}/{}", blaze_paths::home::TOOLCHAIN);
    let tc = crate::must_ok(Toolchain::open(&mut DirShelf::new(shelf.as_str().into())), "installed toolchain");
    let files = [("/shadow/src/main.rs".to_string(), SOURCE.to_string())];
    let edition = crate::must_ok(edition::PackageEdition::of_manifest("2024"), "Rust 2024");
    let user = UserCrate { name: "shadow", dir: "/shadow/", root: "/shadow/src/main.rs", files: &files, edition, panic: blaze_build::Panic::Unwind };
    let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "checker frame");
    let erased = blaze_own::Erased::new(&frame);
    let inputs = crate::must_ok(Inputs::new(&user, &tc), "fixture inputs");
    let crates = inputs.crates();
    let names = crate::must_ok(inputs.resolve(&crates, erased.bump()), "fixture names");
    let sources = [SourceFile { path: "src/main.rs", text: SOURCE }];
    let mut world = crate::must_ok(ProjectWorld::new(&names, &frame, &sources, alloc), "front2");
    let bodies = world.bodies(alloc);
    let body = |want: &str| {
        bodies
            .iter()
            .find_map(|&(body, _)| match body {
                BodyRef::Member { name, .. } if name == want => Some(body),
                BodyRef::Free(k) if names.item_text(k)?.name == Some(want) => Some(body),
                BodyRef::Member { .. } | BodyRef::Free(_) => None,
            })
            .unwrap_or_else(|| panic!("missing fixture fn `{want}`"))
    };
    for name in ["other", "other_again", "free_a", "free_a_again"] {
        let v = world.check(body(name), alloc);
        assert!(v.is_clean() && v.refused.is_none(), "CONTROL {name}: {v:?}");
    }
    // Before the fix `shadows` checked clean, its `'a` read as the impl's.
    for name in ["shadows", "binder_shadows"] {
        let v = world.check(body(name), alloc);
        assert!(!v.is_clean(), "{name} must not check clean (E0496): {v:?}");
    }
}
