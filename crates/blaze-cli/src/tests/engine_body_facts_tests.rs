//! A BODY'S RUN FACTS ARE A RECORD (run.md, "Run and test read the engine's answer", piece E1;
//! engine_body_facts.rs). A child of main.rs's tests, over engine_check_tests.rs's helpers.
//!
//! On the engine: after a fresh check of one crate with a clean fn and a fn with a type error,
//! each `BodyCheck` name of the stored answer has a record whose facts read `Clean` and
//! `Errors { errors: 1, .. }` and cover one item each; a second command with nothing changed
//! reads the same bytes back and puts none; a one-body edit puts exactly one, and the facts of
//! the edited tree equal a fresh command's (rule 26).
//!
//! PLANTED CONTROL (rule 23): a `class_of` that answers `Clean` for everything fails the
//! assertion "the fn with a type error is Errors { errors: 1 }" of
//! `a_body_s_run_facts_are_put_with_its_row_and_stand_with_it`, and the `class_of` test's
//! `Errors`, `Untyped` and `Typed` rows.

use super::engine_answer_rows_tests::with_store;
use super::engine_check_tests::engine_from;
use super::{Io, Limits, MANIFEST, SimWorld, engine_check, write};

use blaze_drive::{Kind, Name};
use blaze_engine::Stage;

use crate::engine_body_facts::{self as facts, BodyFacts, Class};
use crate::store::Store as _;

#[test]
fn facts_preserve_store_and_cas_key_types() {
    let typed = Some(blaze_drive::Key(blaze_ids::ContentId([7; 32])));
    let ir = Some(blaze_cas::Key(blaze_ids::ContentId([9; 32])));
    let deps = Some(blaze_drive::Key(blaze_ids::ContentId([11; 32])));
    let mut bytes = blaze_own::Vec::new_in(blaze_own::testing::heap().alloc());
    assert_eq!(facts::write_with_body_ir(Class::Clean, &[], typed, ir, deps, &mut bytes), Ok(()));
    assert_eq!(facts::read(&bytes), Ok(BodyFacts::new(Class::Clean, &[], typed, ir, deps)));
}

/// Expected: no finding is `Clean`; an error rule is counted and the first kept; a rule of the
/// not-finished kind wins over errors (the first such); an advice-only rule is no error.
#[test]
fn a_class_is_one_rule_over_a_task_s_findings_rules() {
    use crate::body_types::{BORROWS_ARE_ERRORS, BORROWS_NOT_CHECKED, TYPES, TYPES_NOT_CHECKED};
    assert_eq!(facts::class_of([]), Class::Clean, "no finding");
    assert_eq!(facts::class_of([TYPES]), Class::Errors { errors: core::num::NonZeroU32::MIN, first: TYPES }, "one error");
    assert_eq!(facts::class_of([TYPES, TYPES]), Class::Errors { errors: core::num::NonZeroU32::new(2).expect("2 is not zero"), first: TYPES }, "two errors");
    assert_eq!(facts::class_of([TYPES, TYPES_NOT_CHECKED]), Class::Untyped { rule: TYPES_NOT_CHECKED }, "types not checked wins over an error");
    assert_eq!(facts::class_of([crate::work::NOT_RUN]), Class::Untyped { rule: crate::work::NOT_RUN }, "not run");
    // A typed-whole body whose borrow check was refused: Typed, whether or not borrows are errors
    // (the reader decides; the record says what was checked).
    assert_eq!(facts::class_of([BORROWS_NOT_CHECKED]), Class::Typed { rule: BORROWS_NOT_CHECKED }, "types whole, borrows not checked");
    assert_eq!(facts::class_of([BORROWS_NOT_CHECKED, TYPES]), Class::Errors { errors: core::num::NonZeroU32::MIN, first: TYPES }, "an error beats the borrow note");
    assert_eq!(facts::class_of([BORROWS_NOT_CHECKED, TYPES_NOT_CHECKED]), Class::Untyped { rule: TYPES_NOT_CHECKED }, "types not whole beats the borrow note");
    let _ = BORROWS_ARE_ERRORS;
}

/// One crate: `good` clean, `bad` with a type error.
fn one_crate(io: &Io, good: &str) {
    write(io, "Cargo.toml", MANIFEST);
    write(io, "src/lib.rs", &format!("pub fn good() -> u8 {{\n    {good}\n}}\n\npub fn bad() -> u8 {{\n    true\n}}\n"));
}

/// The facts record's payload of every `BodyCheck` name of the stored answer, by name: found
/// through the answer's record map and the store, as a later command finds it.
fn stored_facts(io: &Io) -> std::vec::Vec<(Name, std::vec::Vec<u8>)> {
    with_store(io, |cx, store, opts, _| {
        let frame = cx.frame();
        let name = crate::engine_answer::root_name(opts.place.checkout, frame);
        let pointer = match crate::engine_answer::load_pointer(cx, store, &name) {
            Ok(Some(Ok(p))) => p,
            Ok(Some(Err(e))) => panic!("its pointer reads: {e:?}"),
            Ok(None) => panic!("a stored answer"),
            Err(e) => panic!("the store reads: {e:?}"),
        };
        let (kept, _) = match crate::engine_answer::load_answer(cx, store, pointer.root, opts.heap.shared()) {
            Ok(Ok(ans)) => ans,
            Ok(Err(e)) => panic!("its pages read: {e:?}"),
            Err(e) => panic!("the store reads: {e:?}"),
        };
        let mut found = std::vec::Vec::new();
        for (name, key) in kept.records.iter().filter(|(name, _)| name.kind == Kind::BodyCheck) {
            let held = match store.get(cx, *key) {
                Ok(Some(h)) => h,
                Ok(None) => panic!("{name:?}: the answer names a facts record the store lacks"),
                Err(e) => panic!("the store reads: {e:?}"),
            };
            let payload = match blaze_drive::record::open(held.bytes) {
                Ok(blaze_drive::record::Stored::Whole(view)) => view.payload.to_vec(),
                Ok(blaze_drive::record::Stored::Shape(_)) => panic!("{name:?}: its facts record is no whole drive record"),
                Err(e) => panic!("{name:?}: cannot open its facts record: {e:?}"),
            };
            found.push((*name, payload));
        }
        found
    })
}

/// The Bodies stage's entered tasks and puts of a request.
fn bodies_counts(checked: &engine_check::Checked) -> (usize, usize) {
    let stage = Stage::Bodies.index();
    (bstd::int::idx(checked.stages[stage].entered), usize::try_from(checked.records.lines[stage].puts).expect("fixture index fits usize"))
}

/// Expected: (b) after a fresh check, a record a body, `Clean` for `good` and `Errors { errors:
/// 1 }` for `bad`, each covering one item, all keys distinct; one put a body entered. (c) A
/// second command with nothing changed enters nothing, puts no facts record, and its records'
/// bytes equal the first's. (d) A one-body edit enters one body and puts one facts record; the
/// stored facts equal those of a fresh command on the edited tree (rule 26).
#[test]
fn a_body_s_run_facts_are_put_with_its_row_and_stand_with_it() {
    let io = Io::simulated(SimWorld::new(11, Limits::USUAL));
    one_crate(&io, "1");
    let (_, fresh) = engine_from(&io, 2, true);
    let (entered, puts) = bodies_counts(&fresh);
    let first = stored_facts(&io);
    println!("fresh: {entered} bodies entered, {puts} facts records put, {} stored", first.len());
    assert!(entered >= 2, "the fixture's two bodies were entered: {entered}");
    assert_eq!((puts, first.len()), (entered, entered), "one facts record put a body entered, each body's name has one in the answer");
    let read: std::vec::Vec<BodyFacts<'_>> = first.iter().map(|(name, bytes)| facts::read(bytes).unwrap_or_else(|error| panic!("{name:?}: {error}"))).collect();
    let errors: std::vec::Vec<Class> = read.iter().map(|one| one.class).filter(|class| matches!(class, Class::Errors { .. })).collect();
    // D191: every unit that holds a body checks it, a row each, and each row puts its facts: the
    // library's and its test build's row of the fn with a type error are both Errors.
    assert_eq!(errors.len(), 2, "exactly the fn with a type error is Errors, in its 2 units' rows (D191): {read:?}");
    assert!(matches!(errors[0], Class::Errors { errors, .. } if errors.get() == 1), "the fn with a type error is Errors {{ errors: 1 }}: {errors:?}");
    assert!(read.iter().any(|one| one.class == Class::Clean), "the clean fn is Clean: {read:?}");
    assert!(read.iter().all(|one| matches!(one.class, Class::Clean | Class::Errors { .. })), "both bodies were checked whole: {read:?}");
    assert!(read.iter().all(|one| one.covers.len() == 1), "each fn covers its own item: {read:?}");
    let mut keys: std::vec::Vec<[u8; 16]> = read.iter().map(|one| one.covers[0]).collect();
    keys.sort();
    keys.dedup();
    assert_eq!(keys.len(), read.len(), "the covered keys are distinct: {read:?}");

    // (c) Nothing changed: the facts stand as they were, none put.
    let (_, again) = engine_from(&io, 2, false);
    let (entered_again, puts_again) = bodies_counts(&again);
    assert_eq!((entered_again, puts_again), (0, 0), "nothing changed: no body entered, no facts record put");
    assert_eq!(stored_facts(&io), first, "the facts read back after the command equal the bytes made");

    // (d) One body edited: one entered, one put, the same facts as a fresh command's.
    one_crate(&io, "2");
    let (_, edited) = engine_from(&io, 2, false);
    let (entered_edit, puts_edit) = bodies_counts(&edited);
    println!("one-body edit: {entered_edit} bodies entered, {puts_edit} facts records put");
    assert_eq!((entered_edit, puts_edit), (2, 2), "one body edited: its 2 units' rows entered, a facts record put each (D191)");
    let after = stored_facts(&io);
    let clean = Io::simulated(SimWorld::new(11, Limits::USUAL));
    one_crate(&clean, "2");
    let _ = engine_from(&clean, 2, true);
    assert_eq!(after, stored_facts(&clean), "a restore equals a fresh build in bytes (rule 26)");
}
