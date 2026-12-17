//! KEYS FROM TOKENS, AT THE COMMAND (blaze-zir, "Identity"; lane K1): the edit rows that
//! token keys move, over engine_edit_rows_tests.rs's world, each with the oracle (the answer
//! equals a fresh request's). The digest's own rows, and the control that puts trivia back into
//! the key, are tested by ZIR's digest tests. R2 and R4 are in the rows file.
//!
//! Expected lines: the rows' own (`row K.. : outlines N, ...`), and `token keys: the error moved
//! from <line> to <line> with no body entered`.

use super::{BUDGET, Io, Limits, MANIFEST, Path, SimWorld, Status, TASK_FRAME, WS, lang_shelf, stdout, write};

use super::engine_edit_rows_tests::{A_LIB, a_lib_above, a_lib_doc, a_lib_wrong, a_lib_wrong_inside, Oracle, Seen, cold, entered_existing, findings, request, seen, settle, world};
use blaze_engine::Stage;

#[test]
fn file_items_whole_ignores_part_placement() {
    let io = world(A_LIB);
    let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
    let root = io.need_fs().expect("files").open_dir(&cx, &Path::new(WS.dir).expect("checkout path")).expect("checkout");
    let slot = "a/src/lib.rs";
    let outline = |text: &str| {
        write(&io, slot, text);
        let job = crate::work::Job {
            name: blaze_drive::Name::file(slot.as_bytes()), slot, flags: 0,
            edition: blaze_surface::Edition::E2024.byte(),
            expect: blaze_ids::ContentId::of(crate::sweep::FILE_DOMAIN, text.as_bytes()),
            lints: None,
        };
        crate::work::outline_file(&cx, &root, &job, cx.frame(), std::alloc::Global)
            .unwrap_or_else(|_| panic!("outline input")).expect("outline")
    };
    let old = outline("fn f() {}\n");
    let prefix = "// moved down\n\n";
    let new = outline(&format!("{prefix}fn f() {{}}\n"));
    let place = |row: &crate::work::Record<std::alloc::Global>| {
        row.parts.iter().find(|part| part.name.kind == blaze_drive::Kind::Signature).expect("function part").place
    };
    assert_eq!(old.out, new.out, "the file's WHOLE cell must stand");
    assert_eq!(new.parts.len(), old.parts.len());
    assert_eq!(place(&new) - place(&old), u32::try_from(prefix.len()).expect("fixture size fits u32"));
    assert_ne!(old.out, outline("fn g() {}\n").out, "a renamed part moves WHOLE");
}

#[test]
fn private_static_initializer_does_not_move_its_head() {
    use super::engine_check_tests::{engine_opts, opts};

    let digest = |text: &str| {
        let outline = blaze_zir::file_items::outline(text, blaze_surface::Edition::E2024, blaze_own::testing::heap().alloc());
        let at = blaze_surface::ItemIndex(0);
        (crate::engine_heads::outline_head_source(&outline, at, text), outline.item(at).hash)
    };
    let old = digest("static N: usize /* = */ = 1;");
    let edited = digest("static N: usize /* = */ = /* initializer trivia */ { 200 };");
    assert_eq!(old.0, edited.0);
    assert_ne!(old.1, edited.1, "the initializer's definition must still move");
    assert_ne!(old.0, digest("static N: u32 /* = */ = 1;").0);
    assert_ne!(digest("pub static N: usize = 1;").0, digest("pub static N: usize = 2;").0);
    assert_ne!(digest("const N: usize = 1; type A = [u8; N];").0, digest("const N: usize = 2; type A = [u8; N];").0);

    let io = Io::simulated(SimWorld::new(17, Limits::USUAL));
    write(&io, "Cargo.toml", "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2024\"\n");
    write(&io, "src/lib.rs", "static N: u8 = 1;\npub fn get() -> u8 { N }\n");
    let (_, cold) = engine_opts(&io, opts(&io, 2, false));
    assert_ne!(cold.status.0, Status::FAILED.0);
    assert!(cold.stages[Stage::Heads.index()].entered > 0);

    write(&io, "src/lib.rs", "static N: u8 = /* new initializer */ true;\npub fn get() -> u8 { N }\n");
    let (findings, edit) = engine_opts(&io, opts(&io, 2, false));
    assert!(edit.from_last, "the edit must start with the frozen head");
    assert_eq!(edit.stages[Stage::Heads.index()].entered, 0);
    assert!(edit.stages[Stage::Bodies.index()].entered > 0);
    assert_eq!(edit.status.0, Status::FAILED.0);
    assert!(findings.iter().any(|(code, _)| code == "types") && stdout(&io).contains("E0308"),
        "the initializer must still be type checked: {findings:?}");
}

#[test]
fn private_static_value_edits_invalidate_array_heads() {
    use super::engine_check_tests::{CALLSITE_SUPPORT, engine_opts, opts};

    fn check_edit(before: &str, after: &str) {
        let io = Io::simulated(SimWorld::new(17, Limits::USUAL));
        write(&io, "Cargo.toml", MANIFEST);
        write(&io, "src/lib.rs", before);
        let toolchain = lang_shelf(&io);
        let check_opts = || {
            let mut options = opts(&io, 2, false);
            options.toolchain = toolchain;
            options
        };
        let (_, cold) = engine_opts(&io, check_opts());
        assert_ne!(cold.status.0, Status::FAILED.0, "{}", stdout(&io));
        write(&io, "src/lib.rs", after);
        let (_, edit) = engine_opts(&io, check_opts());
        assert!(edit.from_last && edit.stages[Stage::Heads.index()].entered > 0);
        assert_eq!(edit.status.0, Status::FAILED.0, "{}", stdout(&io));
        assert!(stdout(&io).contains("E0308"), "{}", stdout(&io));
    }

    const READER: &str = "pub fn takes(_: [u8; N]) {}\npub fn check() { takes([0; 1]); }\n";
    check_edit(&format!("static N: usize = 1;\n{READER}"), &format!("static N: usize = 2;\n{READER}"));

    let line = CALLSITE_SUPPORT.lines().count() + 1;
    let static_and_reader = format!("static N: usize = line!() as usize;\npub fn takes(_: [u8; N]) {{}}\npub fn check() {{ takes([0; {line}]); }}\n");
    check_edit(&format!("{CALLSITE_SUPPORT}{static_and_reader}"), &format!("{CALLSITE_SUPPORT}\n{static_and_reader}"));
}

#[test]
fn plain_rust_main_body_edit_keeps_crate_scope() {
    use super::engine_check_tests::{engine_opts, opts};

    let io = Io::simulated(SimWorld::new(17, Limits::USUAL));
    write(&io, "Cargo.toml", "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2024\"\n");
    write(&io, "src/main.rs", "fn main() { let _ = 1u8; }\n");
    let (_, cold) = engine_opts(&io, opts(&io, 2, false));
    assert_ne!(cold.status.0, Status::FAILED.0);
    assert!(cold.stages[Stage::Names.index()].entered > 0);

    write(&io, "src/main.rs", "fn main() { let _ = 2u8; }\n");
    let (_, edit) = engine_opts(&io, opts(&io, 2, false));
    assert_ne!(edit.status.0, Status::FAILED.0);
    assert!(edit.from_last, "the edit must start with the saved crate scope");
    assert_eq!(edit.stages[Stage::Names.index()].entered, 0);
    assert!(edit.stages[Stage::Bodies.index()].entered > 0);

    write(&io, "src/main.rs", "fn main() { fn local() {} local(); }\n");
    let (_, new_item) = engine_opts(&io, opts(&io, 2, false));
    assert_ne!(new_item.status.0, Status::FAILED.0);
    assert!(new_item.stages[Stage::Names.index()].entered > 0, "a local item changes the scope");
}

/// How many `error[` lines `lines` prints, and the first.
fn errors(lines: &[std::string::String]) -> (usize, Option<&str>) {
    (findings(lines).filter(|line| line.contains("error[")).count(), findings(lines).find(|line| line.contains("error[")))
}

/// RULE 71 THROUGH A STANDING BODY: a comment line inside `wrong`, above its one error. The
/// body's key stands (a comment is no token), so its check is not entered, and its stored
/// finding, a token place (engine_bodies.rs `FoundAt::Tokens`), prints at the line it is on now,
/// one down, as a fresh request prints it. CONTROL: the line printed did move.
#[test]
fn a_finding_below_a_grown_comment_prints_at_its_new_line_unchecked() {
    let io = world(&a_lib_wrong());
    let first = cold(&io, "K1");
    let before = errors(&first.lines);
    assert_eq!(before.0, 1, "K1 CONTROL: the cold request prints the planted error once: {:?}", first.lines);
    write(&io, "a/src/lib.rs", &a_lib_wrong_inside());
    let now = request(&io, false);
    let after = errors(&now.lines);
    let wrong = seen(&io, "K1", "a/src/lib.rs::wrong");
    let row = settle(&io, "K1 a comment inside a body above its error", &now, Oracle::Equal);
    assert_eq!(wrong, Seen::Earlier, "K1: `wrong`'s body key stands: its check was not entered");
    assert_eq!(row.bodies, 0, "K1: no body entered: the finding is placed by its tokens");
    assert_eq!(after.0, 1, "K1: the one error is printed: {:?}", now.lines);
    assert_ne!(after.1, before.1, "K1 CONTROL: the error's printed line moved with the comment");
    println!("token keys: the error moved from {:?} to {:?} with no body entered", before.1, after.1);
}

/// A DOC EDIT (rule 21: a doc is tokens): a doc comment added to `base` moves its head, so `base`
/// and a reader of its head are entered; `twice`, beside it, is not.
#[test]
fn a_doc_edit_enters_its_item() {
    let io = world(A_LIB);
    let _ = cold(&io, "K2");
    write(&io, "a/src/lib.rs", &a_lib_doc());
    let now = request(&io, false);
    let base = seen(&io, "K2", "a/src/lib.rs::base");
    let twice = seen(&io, "K2", "a/src/lib.rs::twice");
    let row = settle(&io, "K2 a doc added", &now, Oracle::Equal);
    assert_eq!(base, Seen::Last, "K2: the doc moved `base`'s key: it was entered");
    assert_eq!(twice, Seen::Earlier, "K2: the doc on `base` entered `twice`");
    assert!(row.heads >= 1, "K2: `base`'s head was entered: {row:?}");
}

/// A FN ADDED ABOVE: every later item's line moves, no existing key does (item-relative, and no
/// key holds an offset): `base` and its reader `b::from_base` stand; the new fn is entered.
#[test]
fn a_fn_added_above_moves_no_existing_key() {
    let io = world(A_LIB);
    let _ = cold(&io, "K3");
    write(&io, "a/src/lib.rs", &a_lib_above());
    let now = request(&io, false);
    let above = seen(&io, "K3", "a/src/lib.rs::above");
    let base = seen(&io, "K3", "a/src/lib.rs::base");
    let from_base = seen(&io, "K3", "b/src/lib.rs::from_base");
    let existing = entered_existing(&now.checked, Stage::Bodies);
    let row = settle(&io, "K3 a fn added above", &now, Oracle::Equal);
    println!("row K3: bodies entered that existed before {existing} (R6's `CrateScope` reads, pinned there)");
    assert_eq!(above, Seen::Last, "K3: the new fn's body was entered");
    assert_eq!((base, from_base), (Seen::Earlier, Seen::Earlier), "K3: a fn added above moved `base`'s key or its reader's");
    assert!(row.outlines == 1, "K3: one outline: {row:?}");
}
