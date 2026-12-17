//! Single-crate edition fixtures through the manifest, resolver and front2 checker.

use super::assertions::{must_ok, must_some};
use blaze_ladder::crates::{Inputs, Toolchain};
use blaze_ladder::front2::project::{BodyRef, BodyVerdict, ProjectWorld};
use blaze_ladder::front2::project_records::Listing;
use blaze_ladder::program_texts::ProgramTexts;
use blaze_ladder::refusal::SourceFile;
use blaze_ladder::run::NewFront;
use blaze_scope::resolve::Names;

const ROOT: &str = "src/main.rs";

pub(super) fn with_names<T>(edition: &str, source: &str, inspect: impl for<'n> FnOnce(&'n Names<'n>) -> T) -> T {
    let files = [SourceFile { path: ROOT, text: source }];
    let tc = Toolchain::none(blaze_own::testing::heap().alloc());
    let front = NewFront { package: "edition_test", edition, shelf: None, overflow: blaze_build::OverflowChecks::Off };
    let texts = must_ok(ProgramTexts::new(&files, ROOT, front, &tc, blaze_build::Panic::Unwind), "texts");
    let user = texts.user();
    let inputs = must_ok(Inputs::new(&user, &tc), "crate inputs");
    let crates = inputs.crates();
    let names = must_ok(inputs.resolve(&crates, blaze_own::testing::bump()), "resolve names");
    inspect(&names)
}

pub(super) fn check(edition: &str, source: &str, function: &str, inspect: impl FnOnce(&BodyVerdict<'_>)) {
    with_names(edition, source, |names| {
        let files = [SourceFile { path: ROOT, text: source }];
        let alloc = blaze_own::testing::heap().alloc();
        let frame = must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "inference frame");
        let mut world = must_ok(ProjectWorld::new(names, &frame, &files, alloc), "front2");
        let bodies = world.listed_with(Listing::FnsAndInitializers, alloc);
        let target = bodies.iter().find_map(|item| match item.body {
            BodyRef::Free(key) => (names.item_text(key)?.name == Some(function)).then_some(item.body),
            BodyRef::Member { name, .. } => (name == function).then_some(item.body),
        });
        inspect(&world.check(must_some(target, function), alloc));
    });
}

pub(super) fn check_borrows(edition: &str, source: &str, cases: &[(&str, Option<&str>)]) {
    with_names(edition, source, |names| {
        let files = [SourceFile { path: ROOT, text: source }];
        let alloc = blaze_own::testing::heap().alloc();
        let frame = must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "inference frame");
        let mut world = must_ok(ProjectWorld::new(names, &frame, &files, alloc), "front2");
        for &(name, expected) in cases {
            let key = names.items(0).find_map(|(key, _, _)| (names.item_text(key)?.name == Some(name)).then_some(key));
            let (types, borrows) = world.check_borrows(BodyRef::Free(must_some(key, name)), alloc);
            assert!(types.is_clean() && types.undecided.is_empty() && borrows.refused.is_none(),
                "{edition} {name}: {types:?} {borrows:?}");
            if let Some(code) = expected {
                assert!(borrows.findings.iter().any(|d| d.code == code), "{edition} {name}: {borrows:?}");
            } else {
                assert!(borrows.is_clean(), "{edition} {name}: {borrows:?}");
            }
        }
    });
}
