//! The package edition controls written globs even in blocks with no other items.
use super::assertions::must_ok;
use super::check::with_names;
use blaze_scope::names::Written;
use blaze_scope::resolve::NamesNote;
use blaze_scope::task::LowerNoteKind;
use blaze_surface::{Namespace, PathKind, ScopeError};
use edition::BlazeEdition;

const MODULE: &str = "#![no_core]\nmod inner { pub fn answer() -> i32 { 42 } }";
const GLOB: &str = "inner::*";

#[test]
fn module_and_block_globs_are_refused_at_the_use_statement() {
    let module = format!("{MODULE}\nuse {GLOB};");
    let block = format!("{MODULE}\nfn probe() {{ use {GLOB}; }}");
    for edition in [BlazeEdition::Blaze2026_11, BlazeEdition::Blaze2027] {
        for source in [&module, &block] {
            with_names(edition.manifest(), source, |names| {
                let [NamesNote::Lower(note)] = names.notes(0) else {
                    panic!("expected a wildcard refusal in {source}: {:?}", names.notes(0));
                };
                assert_eq!(note.kind, LowerNoteKind::WildcardImport {
                    file: "/edition_test/src/main.rs", edition,
                });
                assert_eq!(note.what, GLOB);
                assert_eq!(Some(must_ok(usize::try_from(note.at.offset), "offset")), source.find("use inner"));
                let mut errors = names.krate(0).done.values().flat_map(|d| d.scope.as_ref().errors.iter());
                let Some(ScopeError::Import { path, segment: 1, .. }) = errors.next() else {
                    panic!("missing resolution error at the star in {source}");
                };
                assert!(path.segments.iter().copied().eq(["inner", "*"]));
                assert!(errors.next().is_none());
            });
        }
    }
}

#[test]
fn explicit_import_and_rust_glob_resolve_the_same_definition() {
    for (edition, path) in [(BlazeEdition::Blaze2026_11.manifest(), "inner::answer"), ("2024", GLOB)] {
        let source = format!("{MODULE}\nuse {path};");
        with_names(edition, &source, |names| {
            assert!(names.notes(0).is_empty(), "{:?}", names.notes(0));
            assert!(names.krate(0).done.values().all(|d| d.scope.as_ref().errors.is_empty()));
            let resolve = |segments: &[&str]| {
                let written = Written { kind: PathKind::Plain, segments };
                must_ok(names.item_at(names.root(0), Namespace::Values, written, blaze_own::Alloc::global()),
                    "resolve answer").def.key
            };
            assert_eq!(resolve(&["answer"]), resolve(&["inner", "answer"]));
        });
    }
}
