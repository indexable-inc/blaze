//! End-to-end integration tests for PL-3: View Types (`&self.{a, mut b}`, `&T.{a, mut b}`,
//! `&self.{.. - b}`, `&self.{}` + private inherent method `FieldView` inference) through the full
//! `parser -> blaze-zir -> front2/heads -> blaze-typeck -> front2/view_infer -> blaze-borrow
//! -> blaze-flow` pipeline.

use crate::test_assert::Must;
use blaze_ladder::crates::{Inputs, Toolchain};
use blaze_ladder::front2::project::{BodyRef, ProjectWorld};
use blaze_ladder::program_texts::ProgramTexts;
use blaze_ladder::refusal::SourceFile;
use blaze_ladder::run::NewFront;
use blaze_own::Alloc;

const PRELUDE: &str = r#"
#[lang = "pointee_sized"]
pub trait PointeeSized {}
#[lang = "meta_sized"]
pub trait MetaSized: PointeeSized {}
#[lang = "sized"]
pub trait Sized: MetaSized {}
#[lang = "legacy_receiver"]
pub trait LegacyReceiver: PointeeSized {}
impl<T: PointeeSized> LegacyReceiver for &T {}
impl<T: PointeeSized> LegacyReceiver for &mut T {}
#[lang = "clone"]
pub trait Clone: Sized {
    fn clone(&self) -> Self;
}
#[lang = "copy"]
pub trait Copy: Clone {}
impl Clone for u32 {
    fn clone(&self) -> u32 { *self }
}
impl Copy for u32 {}
impl<T: PointeeSized> Clone for &T {
    fn clone(&self) -> Self { *self }
}
impl<T: PointeeSized> Copy for &T {}
#[lang = "add"]
pub trait Add<Rhs = Self> {
    type Output;
    fn add(self, rhs: Rhs) -> Self::Output;
}
impl Add for u32 {
    type Output = u32;
    fn add(self, rhs: u32) -> u32 { self + rhs }
}
#[lang = "add_assign"]
pub trait AddAssign<Rhs = Self> {
    fn add_assign(&mut self, rhs: Rhs);
}
impl AddAssign for u32 {
    fn add_assign(&mut self, rhs: u32) { *self += rhs; }
}
"#;
const HEADER: &str = r#"#![feature(no_core, lang_items, intrinsics, rustc_attrs, unboxed_closures)]
#![no_core]
#![no_main]
mod prelude;
use prelude::*;
"#;

const SOURCE: &str = r#"
pub struct State {
    pub a: u32,
    pub b: u32,
    pub c: u32,
}

impl State {
    // --- Explicit views: positive typeck & borrowck helpers ---
    pub fn read_a(&self.{a}) -> &u32 {
        &self.a
    }

    pub fn bump_b(&self.{mut b}) {
        self.b += 1;
    }

    pub fn bump_a(&self.{mut a}) {
        self.a += 1;
    }

    pub fn mixed_a_mut_b(&self.{a, mut b}) -> &u32 {
        self.b += self.a;
        &self.a
    }

    pub fn mixed_a_mut_c(&self.{a, mut c}) {
        self.c += self.a;
    }

    pub fn read_not_b(&self.{.. - b}) -> u32 {
        self.a + self.c
    }

    pub fn read_not_b_ref(&self.{.. - b}) -> &u32 {
        &self.a
    }

    pub fn empty_view(&self.{}) -> u32 {
        42
    }

    pub fn coerce_ok(&self.{a, mut b}) -> u32 {
        self.bump_b();
        *self.read_a()
    }

    pub fn takes_whole(&self) -> u32 {
        self.a + self.b + self.c
    }

    // --- Explicit views: negative typeck cases ---
    pub fn err_read_outside(&self.{a}) -> u32 {
        self.b
    }

    pub fn err_read_excluded(&self.{.. - b}) -> u32 {
        self.b
    }

    pub fn err_mutate_shared(&self.{a, mut b}) {
        self.a = 99;
    }

    pub fn err_narrow_to_whole(&self.{a}) -> u32 {
        self.takes_whole()
    }

    pub fn err_narrow_missing_field(&self.{a}) {
        self.bump_b();
    }

    pub fn err_unknown_field(&self.{nonexistent}) -> u32 {
        0
    }

    pub fn err_duplicate_field(&self.{a, a}) -> u32 {
        self.a
    }

    // --- Explicit views: borrowck split-borrow proofs ---
    pub fn borrow_disjoint_explicit(&mut self) -> u32 {
        let a = self.read_a();
        self.bump_b();
        *a
    }

    pub fn borrow_mixed_disjoint_explicit(&mut self) -> u32 {
        let a = self.mixed_a_mut_b();
        self.mixed_a_mut_c();
        *a
    }

    pub fn borrow_complement_disjoint(&mut self) -> u32 {
        let b = &mut self.b;
        let a = self.read_not_b_ref();
        *b += *a;
        *b
    }

    pub fn borrow_conflict_explicit(&mut self) -> u32 {
        let a = self.read_a();
        self.bump_a();
        *a
    }

    // --- Private inherent helpers (NO view annotations -> auto-inferred FieldView!) ---
    fn priv_read_a(&self) -> &u32 {
        &self.a
    }

    fn priv_bump_b(&mut self) {
        self.b += 1;
    }

    fn priv_chain_b(&mut self) {
        self.priv_bump_b();
    }

    fn priv_bump_a(&mut self) {
        self.a += 1;
    }

    pub fn borrow_disjoint_private_inferred(&mut self) -> u32 {
        let a = self.priv_read_a();
        self.priv_bump_b();
        *a
    }

    pub fn borrow_disjoint_private_transitive(&mut self) -> u32 {
        let a = self.priv_read_a();
        self.priv_chain_b();
        *a
    }

    pub fn borrow_conflict_private_inferred(&mut self) -> u32 {
        let a = self.priv_read_a();
        self.priv_bump_a();
        *a
    }
}

// --- Free functions taking `&T.{...}` / `&mut T.{...}` ---
pub fn free_view_ok(s: &State.{a, mut b}) -> u32 {
    s.b += s.a;
    s.a
}

pub fn free_view_err_outside(s: &State.{a, mut b}) -> u32 {
    s.c
}

pub fn free_view_err_mut_shared(s: &State.{a, mut b}) {
    s.a = 1;
}

pub fn combine_disjoint(x: &State.{a}, y: &mut State.{b}) -> u32 {
    y.b += x.a;
    x.a
}

pub fn combine_conflict(x: &State.{a}, y: &State.{mut a}) -> u32 {
    y.a += x.a;
    x.a
}

pub fn call_free_disjoint(s: &mut State) -> u32 {
    combine_disjoint(s, s)
}

pub fn call_free_conflict(s: &mut State) -> u32 {
    combine_conflict(s, s)
}

pub fn call_free_explicit_refs_disjoint() -> u32 {
    let mut s = State { a: 1, b: 2, c: 3 };
    combine_disjoint(&s, &mut s)
}

pub fn call_free_explicit_refs_conflict() -> u32 {
    let mut s = State { a: 1, b: 2, c: 3 };
    combine_conflict(&s, &mut s)
}

fn main() {}
"#;

#[test]
fn view_types_end_to_end_parse_typeck_infer_and_borrowck() {
    let source = [HEADER, SOURCE].concat();
    let files = [
        SourceFile { path: "src/main.rs", text: &source },
        SourceFile { path: "src/prelude.rs", text: PRELUDE },
    ];
    let alloc = Alloc::global();
    let tc = Toolchain::none(alloc);
    let new = NewFront {
        package: "view_types_e2e",
        edition: "2024",
        shelf: None,
        overflow: blaze_build::OverflowChecks::Off,
    };
    let texts = ProgramTexts::new(&files, "src/main.rs", new, &tc, blaze_build::Panic::Unwind)
        .must("fixture texts");
    let user = texts.user();
    let inputs = Inputs::new(&user, &tc).must("fixture inputs");
    let crates = inputs.crates();
    let names = inputs.resolve(&crates, blaze_own::testing::bump()).must("fixture names");
    let frame = blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer).must("checker frame");
    let mut world = ProjectWorld::new(&names, &frame, &files, alloc).must("body checker");
    let bodies = world.bodies(alloc);

    let free_ref = |name: &'static str| -> BodyRef<'_> {
        bodies
            .iter()
            .find_map(|&(b, _)| match b {
                BodyRef::Free(k) if names.item_text(k).and_then(|t| t.name) == Some(name) => {
                    Some(b)
                }
                BodyRef::Free(_) | BodyRef::Member { .. } => None,
            })
            .unwrap_or_else(|| panic!("missing free fn `{name}`"))
    };
    let method_ref = |name: &'static str| -> BodyRef<'_> {
        bodies
            .iter()
            .find_map(|&(b, _)| match b {
                BodyRef::Member { name: m, is_trait: false, .. } if m == name => Some(b),
                BodyRef::Free(_) | BodyRef::Member { .. } => None,
            })
            .unwrap_or_else(|| panic!("missing method `{name}`"))
    };

    // 1. Positive methods & free functions: both typeck AND borrowck must pass clean!
    for name in [
        "read_a",
        "bump_b",
        "bump_a",
        "mixed_a_mut_b",
        "mixed_a_mut_c",
        "read_not_b",
        "read_not_b_ref",
        "empty_view",
        "coerce_ok",
        "borrow_disjoint_explicit",
        "borrow_mixed_disjoint_explicit",
        "borrow_complement_disjoint",
        "borrow_disjoint_private_inferred",
        "borrow_disjoint_private_transitive",
    ] {
        let mut shown = String::new();
        let (types, borrows) = world.check_borrows_shown(method_ref(name), &mut shown, alloc);
        assert!(types.is_clean(), "method `{name}` typeck failed: {types:?}");
        assert!(
            borrows.findings.is_empty() && borrows.refused.is_none(),
            "method `{name}` borrowck failed: findings={:?}, refused={:?}\n--- FLOW ---\n{shown}",
            borrows.findings,
            borrows.refused
        );
    }
    for name in [
        "free_view_ok",
        "combine_disjoint",
        "call_free_disjoint",
        "call_free_explicit_refs_disjoint",
    ] {
        let (types, borrows) = world.check_borrows(free_ref(name), alloc);
        assert!(types.is_clean(), "free fn `{name}` typeck failed: {types:?}");
        assert!(
            borrows.findings.is_empty() && borrows.refused.is_none(),
            "free fn `{name}` borrowck failed: findings={:?}, refused={:?}",
            borrows.findings,
            borrows.refused
        );
    }

    // 2. Negative typeck cases: each MUST fail typeck with a descriptive diagnostic naming the field!
    let typeck_negatives: &[(BodyRef<'_>, &str, &str)] = &[
        (method_ref("err_read_outside"), "err_read_outside", "b"),
        (method_ref("err_read_excluded"), "err_read_excluded", "b"),
        (method_ref("err_mutate_shared"), "err_mutate_shared", "a"),
        (method_ref("err_narrow_to_whole"), "err_narrow_to_whole", "partial view"),
        (method_ref("err_narrow_missing_field"), "err_narrow_missing_field", "b"),
        (method_ref("err_unknown_field"), "err_unknown_field", "nonexistent"),
        (method_ref("err_duplicate_field"), "err_duplicate_field", "duplicate"),
        (free_ref("free_view_err_outside"), "free_view_err_outside", "c"),
        (free_ref("free_view_err_mut_shared"), "free_view_err_mut_shared", "a"),
    ];
    for &(bref, label, expected_substr) in typeck_negatives {
        let types = world.check(bref, alloc);
        assert!(
            !types.diagnostics.is_empty(),
            "expected typeck error for `{label}`, got clean verdict: {types:?}"
        );
        assert!(
            types.diagnostics.iter().any(|d| d.text.contains(expected_substr)),
            "expected `{label}` diagnostic to mention `{expected_substr}`, got {:?}",
            types.diagnostics
        );
    }

    // 3. Negative borrowck cases: types pass clean, borrowck MUST reject conflicting views!
    for (bref, label) in [
        (method_ref("borrow_conflict_explicit"), "borrow_conflict_explicit"),
        (method_ref("borrow_conflict_private_inferred"), "borrow_conflict_private_inferred"),
        (free_ref("call_free_conflict"), "call_free_conflict"),
        (free_ref("call_free_explicit_refs_conflict"), "call_free_explicit_refs_conflict"),
    ] {
        let (types, borrows) = world.check_borrows(bref, alloc);
        assert!(types.is_clean(), "expected `{label}` types clean before borrowck, got {types:?}");
        assert!(
            !borrows.findings.is_empty(),
            "expected borrowck conflict for `{label}`, got clean borrows (refused={:?})",
            borrows.refused
        );
    }
}
