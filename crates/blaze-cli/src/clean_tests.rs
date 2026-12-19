//! `blaze clean` on scratch folders of the simulated world: the checkout `ws`, the home `/h`
//! (the sim's `h`), each command run as `main` runs it, its printed lines read back.

use blaze_own::cap::String;
use bstd::fs::{Content, Durable};
use bstd::io::{Io, Limits, SimWorld};
use bstd::mem::TASK_FRAME;
use bstd::path::Path;
use bstd::test::{BUDGET, expect_ok};

use super::{CleanError, NOTHING};
use crate::guarded::{Scratch, format_scratch, guard};
use crate::layout::{LAYOUT, Scope, kept_at_home, of};
use crate::CliError;

/// A simulated world holding `files` (path beneath the sim's root, text).
fn world(files: &[(&str, &str)]) -> Io {
    let io = Io::simulated(SimWorld::new(17, Limits::USUAL));
    let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
    let root = io.need_fs().expect("files").root();
    for (path, text) in files {
        // Each folder made as a folder, as a real disk holds one (the simulation's `publish`
        // names a file's folders without making them, and `rmdir` of such a name is refused).
        for (at, _) in path.match_indices('/') {
            let folder = Path::new(&path[..at]).expect("a path");
            if root.stat(&cx, &folder).expect("stat").is_none() {
                root.make_dir(&cx, &folder, Durable::No).expect("a folder");
            }
        }
        root.publish(&cx, &Path::new(path).expect("a path"), Content::bytes(text.as_bytes()), Durable::No).expect("write");
    }
    io
}

/// `blaze clean <words>` with `HOME=/h`, on the files `io` holds now: its result and what it
/// printed.
fn clean(
    io: &Io,
    words: &[&str],
) -> (Result<bstd::entry::Status, CliError>, crate::guarded::Guarded<'static, blaze_own::cap::String>) {
    let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
    let before = io.script(|host| host.out.len()).expect("a simulated world");
    let fs = io.need_fs().expect("fs");
    let result = super::run_with(&cx, &fs, words.iter().copied(), Some(crate::home::HomeRoot::UserHome("/h")), &io.need_out().expect("out"));
    let alloc = blaze_own::testing::heap().alloc();
    let said = io
        .script(|host| {
            let text = core::str::from_utf8(&host.out[before..]).expect("text");
            with alloc = alloc {
                crate::guarded::guard(blaze_own::cap::String::from_str(text), alloc)
            }
        })
        .expect("a simulated world");
    (result, said)
}

fn there(io: &Io, path: &str) -> bool {
    let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
    io.need_fs().expect("files").root().stat(&cx, &Path::new(path).expect("a path")).expect("stat").is_some()
}

const TAG: &str = "Signature: 8a477f597d28d172789f06886806bc55\n# This file is a cache directory tag created by blaze: its plain store.\n# For information about cache directory tags see https://bford.info/cachedir/\n";

const WS_ROOT: &blaze_paths::ConstPath = &blaze_paths::ConstPath::new("ws");
const WS_BLAZE: &blaze_paths::ConstPath = &WS_ROOT.join(blaze_paths::checkout::STATE);
const WS_PROFILE: &blaze_paths::ConstPath = &WS_ROOT.join(blaze_paths::checkout::PROFILE);
const WS_START: &blaze_paths::ConstPath = &WS_ROOT.join(blaze_paths::checkout::START);
const WS_RECORDS: &blaze_paths::ConstPath = &WS_ROOT.join(blaze_paths::checkout::RECORDS);
const WS_RECORDS_R1: &blaze_paths::ConstPath = &WS_RECORDS.join("r1");
const WS_LEAVES: &blaze_paths::ConstPath = &WS_ROOT.join(blaze_paths::checkout::LEAVES);
const WS_LEAVES_DEEP_L1: &blaze_paths::ConstPath = &WS_LEAVES.join("deep/l1");
const WS_FSEVENTS: &blaze_paths::ConstPath = &WS_ROOT.join(blaze_paths::checkout::FSEVENTS);
const WS_FSEVENTS_COOKIE: &blaze_paths::ConstPath = &WS_FSEVENTS.join("4242-1");
const WS_NOTES: &blaze_paths::ConstPath = &WS_BLAZE.join("notes.md");

const H_ROOT: &blaze_paths::ConstPath = &blaze_paths::ConstPath::new("h");
const H_BLAZE: &blaze_paths::ConstPath = &H_ROOT.join(blaze_paths::home::ROOT);
const H_STORE: &blaze_paths::ConstPath = &H_ROOT.join(blaze_paths::home::STORE);
const H_STORE_TAG: &blaze_paths::ConstPath = &H_STORE.join("CACHEDIR.TAG");
const H_STORE_HEAD: &blaze_paths::ConstPath = &H_STORE.join("head");
const H_STORE_SEG1: &blaze_paths::ConstPath = &H_STORE.join("seg-0000000000000001");
const H_STORE_SEG9: &blaze_paths::ConstPath = &H_STORE.join("seg-0000000000000009");
const H_STORE_F4S2: &blaze_paths::ConstPath = &H_STORE.join("f4s2");
const H_STORE_F4S2_HEAD: &blaze_paths::ConstPath = &H_STORE.join("f4s2/head");
const H_STORE_NOTES: &blaze_paths::ConstPath = &H_STORE.join("notes");
const OWN_SEG_PATH: &blaze_paths::ConstPath = &H_STORE.join("f6s3/seg-0000000000000001");
const OWN_HEAD_PATH: &blaze_paths::ConstPath = &H_STORE.join("f6s3/head");
const H_TOOLCHAIN: &blaze_paths::ConstPath = &H_ROOT.join(blaze_paths::home::TOOLCHAIN);
const H_TOOLCHAIN_RLIB: &blaze_paths::ConstPath = &H_TOOLCHAIN.join("abc/lib.rlib");
const H_SOURCES: &blaze_paths::ConstPath = &H_ROOT.join(blaze_paths::home::SOURCES);
const H_SOURCES_CRATE: &blaze_paths::ConstPath = &H_SOURCES.join("x.crate");
const H_RUN: &blaze_paths::ConstPath = &H_ROOT.join(blaze_paths::home::RUN);
const H_RUN_RECORDS: &blaze_paths::ConstPath = &H_ROOT.join(blaze_paths::home::RUN_RECORDS);
const H_RUN_RECORDS_ABC: &blaze_paths::ConstPath = &H_RUN_RECORDS.join("abc");
const H_RUN_OTHER_X: &blaze_paths::ConstPath = &H_RUN.join("other/x");
const H_PM: &blaze_paths::ConstPath = &H_ROOT.join(blaze_paths::home::PROC_MACRO);
const H_PM_EXPANSIONS: &blaze_paths::ConstPath = &H_PM.join("expansions");
const H_PM_EXPANSIONS_E1: &blaze_paths::ConstPath = &H_PM_EXPANSIONS.join("e1");
const H_SDK_ANSWERS: &blaze_paths::ConstPath = &H_ROOT.join(blaze_paths::home::SDK_ANSWERS);
const H_SDK_ANSWERS_S1: &blaze_paths::ConstPath = &H_SDK_ANSWERS.join("s1");
const H_NATIVE_WORK: &blaze_paths::ConstPath = &H_ROOT.join(blaze_paths::home::NATIVE_WORK);
const H_NATIVE_WORK_N1: &blaze_paths::ConstPath = &H_NATIVE_WORK.join("n1");
const H_ROSTER_R1: &blaze_paths::ConstPath = &H_BLAZE.join("roster/r1");
const H_TEST_TMP: &blaze_paths::ConstPath = &H_ROOT.join(crate::test_drive::TEMPS);
const H_TEST_TMP_T1: &blaze_paths::ConstPath = &H_TEST_TMP.join("t1");

/// A checkout with sources and blaze's state, and a home with a store and a toolchain shelf.
fn usual() -> Io {
    world(&[
        ("ws/Cargo.toml", "[package]\n"),
        ("ws/src/lib.rs", "fn f() {}\n"),
        (WS_PROFILE.as_str(), "profile\n"),
        (WS_RECORDS_R1.as_str(), "0123456789"),
        (WS_LEAVES_DEEP_L1.as_str(), "abc"),
        (H_STORE_TAG.as_str(), TAG),
        (OWN_SEG, "segment bytes"),
        (OWN_HEAD, "head"),
        (H_TOOLCHAIN_RLIB.as_str(), "toolchain"),
        (H_SOURCES_CRATE.as_str(), "source"),
    ])
}

/// This blaze's store files in the fixtures: under plain_place.rs `STORE_DIR` (a test below
/// holds them there).
const OWN_SEG: &str = OWN_SEG_PATH.as_str();
const OWN_HEAD: &str = OWN_HEAD_PATH.as_str();

#[test]
fn the_fixtures_name_this_blazes_store() {
    assert!(
        OWN_HEAD.starts_with(&format!("h/{}/{}/", blaze_paths::home::ROOT, crate::store::plain_place::STORE_DIR)),
        "update OWN_SEG and OWN_HEAD to {}",
        crate::store::plain_place::STORE_DIR
    );
    assert!(OWN_SEG.starts_with(&format!("h/{}/{}/", blaze_paths::home::ROOT, crate::store::plain_place::STORE_DIR)));
}

/// No flag, a home holding the legacy layout and an older blaze's folder beside this one's:
/// both other forms go (the legacy layout's own files alone), this blaze's folder, the cache
/// tag, a name of no store's shape and the checkout's sources stay.
#[test]
fn clean_removes_the_other_forms_and_keeps_this_blazes_store() {
    let io = world(&[
        ("ws/src/lib.rs", "fn f() {}\n"),
        (H_STORE_TAG.as_str(), TAG),
        (OWN_HEAD, "head"),
        (H_STORE_HEAD.as_str(), "old head"),
        (H_STORE_SEG9.as_str(), "old segment"),
        (H_STORE_F4S2_HEAD.as_str(), "older"),
        (H_STORE_NOTES.as_str(), "mine"),
    ]);
    let (result, said) = clean(&io, &["ws"]);
    let said = said.0.as_str();
    println!("blaze clean ws, with other forms:\n{said}");
    expect_ok(result);
    let legacy = "old head".len() + "old segment".len();
    let home_store = blaze_paths::home::STORE;
    assert_eq!(
        said,
        format!(
            "removed the format 4 store's files directly in /h/{home_store}: 2 files, {legacy} bytes freed\nremoved /h/{home_store}/f4s2, a store of another blaze's forms: 1 file, 5 bytes freed\n"
        )
    );
    for gone in [H_STORE_HEAD.as_str(), H_STORE_SEG9.as_str(), H_STORE_F4S2.as_str()] {
        assert!(!there(&io, gone), "{gone} was kept");
    }
    for kept in [OWN_HEAD, H_STORE_TAG.as_str(), H_STORE_NOTES.as_str(), "ws/src/lib.rs"] {
        assert!(there(&io, kept), "{kept} was removed");
    }
    let (again, said) = clean(&io, &["ws"]);
    let said = said.0.as_str();
    expect_ok(again);
    assert_eq!(said, format!("{NOTHING}\n"));
}

#[test]
fn the_tag_blaze_writes_is_the_tag_clean_wants() {
    assert_eq!(super::HOME_STORE, format!("{}/{}", blaze_paths::home::ROOT, crate::store::plain_place::STORE_ROOT));
    assert!(crate::store::plain_place::STORE_DIR.starts_with(&format!("{}/", crate::store::plain_place::STORE_ROOT)), "this blaze's store is not a folder of the root");
    assert_eq!(TAG.as_bytes(), blaze_cas::plain::CACHEDIR_SIGNATURE, "the test's copy of the tag");
    assert!(super::blazes_tag(TAG.as_bytes()));
    assert!(!super::blazes_tag(b"Signature: 8a477f597d28d172789f06886806bc55\n# made by another tool\n"));
    assert!(!super::blazes_tag(b""));
}

/// No flag: the checkout's `.blaze` goes, every source stays, the home is not touched; a
/// second clean has nothing to remove.
#[test]
fn clean_removes_exactly_the_checkouts_state() {
    let io = usual();
    let (result, said) = clean(&io, &["ws"]);
    let said = said.0.as_str();
    println!("blaze clean ws:\n{said}");
    expect_ok(result);
    let freed = "profile\n".len() + "0123456789".len() + "abc".len();
    assert_eq!(said, format!("removed {}: 3 files, {freed} bytes freed\n", WS_BLAZE.as_str()));
    assert!(!there(&io, WS_BLAZE.as_str()));
    for kept in ["ws/Cargo.toml", "ws/src/lib.rs", H_STORE_TAG.as_str(), H_TOOLCHAIN_RLIB.as_str()] {
        assert!(there(&io, kept), "{kept} was removed");
    }
    let (again, said) = clean(&io, &["ws"]);
    let said = said.0.as_str();
    println!("blaze clean ws, again:\n{said}");
    expect_ok(again);
    assert_eq!(said, format!("{NOTHING}\n"));
}

/// `--store`: the store goes too; the toolchain shelf and the sources beside it stay.
#[test]
fn clean_store_removes_the_store_and_leaves_the_toolchain() {
    let io = usual();
    let (result, said) = clean(&io, &["ws", "--store"]);
    let said = said.0.as_str();
    println!("blaze clean ws --store:\n{said}");
    expect_ok(result);
    let checkout = "profile\n".len() + "0123456789".len() + "abc".len();
    let store = TAG.len() + "segment bytes".len() + "head".len();
    assert_eq!(
        said,
        format!(
            "removed {}: 3 files, {checkout} bytes freed\nremoved /h/{}: 3 files, {store} bytes freed\n",
            WS_BLAZE.as_str(),
            blaze_paths::home::STORE,
        )
    );
    assert!(!there(&io, H_STORE.as_str()));
    for kept in [H_TOOLCHAIN_RLIB.as_str(), H_SOURCES_CRATE.as_str(), "ws/src/lib.rs"] {
        assert!(there(&io, kept), "{kept} was removed");
    }
    let (again, said) = clean(&io, &["ws", "--store"]);
    let said = said.0.as_str();
    println!("blaze clean ws --store, again:\n{said}");
    expect_ok(again);
    assert_eq!(said, format!("{NOTHING}\n"));
}

/// A `.blaze` holding a name blaze does not write is refused by that name, and nothing is
/// removed, not even the store asked for beside it.
#[test]
fn a_checkout_folder_not_blazes_is_refused_and_nothing_goes() {
    let io = usual();
    {
        let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
        let root = io.need_fs().expect("files").root();
        root.publish(&cx, &Path::new(WS_NOTES.as_str()).expect("a path"), Content::bytes(b"mine"), Durable::No).expect("write");
    }
    let (result, said) = clean(&io, &["ws", "--store"]);
    let said = said.0.as_str();
    let refusal = match result {
        Err(CliError::Clean(refusal @ CleanError::Unknown { .. })) => refusal,
        other => panic!("not refused by name: {other:?}"),
    };
    let words = refusal.to_string();
    println!("blaze clean ws --store, with {}: {words}", WS_NOTES.as_str());
    assert!(words.contains("the checkout's .blaze/notes.md is not a name blaze writes under .blaze"), "{words}");
    assert!(words.contains("nothing was removed"), "{words}");
    assert_eq!(said, "");
    for kept in [WS_NOTES.as_str(), WS_PROFILE.as_str(), H_STORE_TAG.as_str()] {
        assert!(there(&io, kept), "{kept} was removed");
    }
}

/// The home given as the checkout: its `.blaze` holds the store and the shelf, never a
/// checkout's names, so it is refused and nothing goes.
#[test]
fn the_home_as_a_checkout_is_refused() {
    let io = usual();
    let (result, _) = clean(&io, &["h"]);
    let refusal = match result {
        Err(CliError::Clean(refusal @ CleanError::Unknown { .. })) => refusal,
        other => panic!("not refused by name: {other:?}"),
    };
    println!("blaze clean h: {refusal}");
    assert!(there(&io, H_STORE_TAG.as_str()));
    assert!(there(&io, H_TOOLCHAIN_RLIB.as_str()));
}

/// A store folder without blaze's tag (none, or another tool's) is not blaze's store: refused,
/// nothing removed, the checkout's state included.
#[test]
fn a_store_without_blazes_tag_is_refused_and_nothing_goes() {
    for (tag, why) in [(None, "holds no CACHEDIR.TAG"), (Some("Signature: 8a477f597d28d172789f06886806bc55\n# another tool\n"), "holds a CACHEDIR.TAG that blaze did not write")] {
        let mut files = vec![(WS_PROFILE.as_str(), "profile\n"), (H_STORE_SEG1.as_str(), "segment bytes")];
        if let Some(tag) = tag {
            files.push((H_STORE_TAG.as_str(), tag));
        }
        let io = world(&files);
        let (result, said) = clean(&io, &["ws", "--store"]);
        let said = said.0.as_str();
        let refusal = match result {
            Err(CliError::Clean(refusal @ CleanError::NotTheStore { .. })) => refusal,
            other => panic!("not refused by name: {other:?}"),
        };
        let words = refusal.to_string();
        println!("blaze clean ws --store, a store that {why}: {words}");
        assert_eq!(words, format!("blaze clean --store: the home's {} {why}, so it is not blaze's store; nothing was removed", blaze_paths::home::STORE));
        assert_eq!(said, "");
        assert!(there(&io, H_STORE_SEG1.as_str()));
        assert!(there(&io, WS_PROFILE.as_str()));
    }
}

/// Every entry of the one list is a name under `CHECKOUT_STATE`, its path that name there, and
/// the writers name theirs from it.
#[test]
fn the_checkout_list_is_the_writers_list() {
    use super::{CHECKOUT_ENTRIES, CHECKOUT_STATE, CheckoutEntry};
    for (entry, name) in CheckoutEntry::ALL.iter().zip(CHECKOUT_ENTRIES) {
        assert_eq!(entry.name(), name);
        assert_eq!(entry.path(), format!("{CHECKOUT_STATE}/{name}"), "{entry:?}'s path is not its name under {CHECKOUT_STATE}");
    }
    for written in [crate::print::PROFILE, crate::engine_start::START_PROFILE, crate::store::OLD_CHECKOUT[0], crate::store::OLD_CHECKOUT[1]] {
        let name = written.strip_prefix(&format!("{CHECKOUT_STATE}/")).unwrap_or_else(|| panic!("{written} is not under {CHECKOUT_STATE}"));
        assert!(CHECKOUT_ENTRIES.contains(&name), "{written} is written but `clean` refuses it");
    }
}

/// `run`'s writer (engine_start.rs `write_start_profile`, which every `run` and `test` calls after
/// its start, well or not — also ensuring `.blaze/.gitignore` exists) and the check's profile,
/// then `clean`: all three are blaze's, removed, and the clean succeeds. Before the one list,
/// `start.txt` was refused by name after any `run`.
#[test]
fn clean_after_run_removes_the_starts_profile() {
    let io = world(&[("ws/Cargo.toml", "[package]\n"), ("ws/src/main.rs", "fn main() {}\n")]);
    {
        let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
        let fs = io.need_fs().expect("files");
        let ws = fs.open_dir(&cx, &Path::new("ws").expect("a path")).expect("the checkout");
        ws.make_dir(&cx, &Path::new(super::CHECKOUT_STATE).expect("a path"), Durable::No).expect("a folder");
        ws.publish(&cx, &Path::new(crate::print::PROFILE).expect("a path"), Content::bytes(b"check profile\n"), Durable::No).expect("the check's profile");
        let phases = crate::phases::Phases::new(io.need_clock().expect("a clock"));
        crate::engine_start::write_start_profile(&cx, &ws, &phases, cx.frame()).expect("the start's profile");
    }
    assert!(there(&io, WS_START.as_str()), "run's writer wrote no start.txt");
    let (result, said) = clean(&io, &["ws"]);
    let said = said.0.as_str();
    println!("blaze clean ws, after a run:\n{said}");
    expect_ok(result);
    assert!(said.starts_with(&format!("removed {}: 3 files, ", WS_BLAZE.as_str())), "{said}");
    assert!(!there(&io, WS_BLAZE.as_str()));
    assert!(there(&io, "ws/src/main.rs"));
}

/// A home with no store root at all (a new user, one who never ran blaze), and a home that
/// does not exist (HOME names a folder never made): `clean` without and with `--store`
/// succeeds, nothing of the home to remove.
#[test]
fn a_home_with_no_store_is_nothing_to_remove() {
    for words in [&["ws"][..], &["ws", "--store"][..]] {
        let io = world(&[("ws/src/lib.rs", "fn f() {}\n"), (H_TOOLCHAIN_RLIB.as_str(), "toolchain")]);
        let (result, said) = clean(&io, words);
        let said = said.0.as_str();
        assert_eq!(expect_ok(result), bstd::entry::Status::OK, "{words:?}");
        assert_eq!(said, format!("{NOTHING}\n"), "{words:?}");
        assert!(there(&io, H_TOOLCHAIN_RLIB.as_str()));
        let io = world(&[("ws/src/lib.rs", "fn f() {}\n")]);
        assert!(!there(&io, "h"), "the fixture has a home");
        let (result, said) = clean(&io, words);
        let said = said.0.as_str();
        assert_eq!(expect_ok(result), bstd::entry::Status::OK, "{words:?}, no home folder");
        assert_eq!(said, format!("{NOTHING}\n"), "{words:?}, no home folder");
    }
}

/// Without `--store`, a home's store root with no blaze tag is not looked into, said so; the
/// checkout is still cleaned, and the root's files stay. (`--store` refuses it: the test above.)
#[test]
fn an_untagged_store_root_is_said_and_left_without_store() {
    let io = world(&[(WS_PROFILE.as_str(), "profile\n"), (H_STORE_SEG1.as_str(), "segment bytes")]);
    let (result, said) = clean(&io, &["ws"]);
    let said = said.0.as_str();
    println!("blaze clean ws, an untagged home store:\n{said}");
    expect_ok(result);
    assert_eq!(
        said,
        format!(
            "removed {}: 1 file, 8 bytes freed\nthe home's {} holds no CACHEDIR.TAG, so it is not shown to be blaze's store: no store in it was looked at or removed\n",
            WS_BLAZE.as_str(),
            blaze_paths::home::STORE,
        )
    );
    assert!(there(&io, H_STORE_SEG1.as_str()));
    assert!(!there(&io, WS_BLAZE.as_str()));
}

/// A checkout with no state at all, and no home store: nothing to remove, status 0.
#[test]
fn nothing_there_is_nothing_to_remove() {
    let io = world(&[("ws/src/lib.rs", "fn f() {}\n"), ("h/.profile", "")]);
    let (result, said) = clean(&io, &["ws", "--store"]);
    let said = said.0.as_str();
    assert_eq!(expect_ok(result), bstd::entry::Status::OK);
    assert_eq!(said, format!("{NOTHING}\n"));
}

/// `--all`: removes the checkout state, the home store, AND all derived caches listed in
/// `layout.rs` (`Scope::All`: `run/records`, `proc-macro/expansions`, `sdk-answers`, `native-work`,
/// `test/tmp`) while keeping `toolchain`, `sources`, and `roster`.
#[test]
fn clean_all_removes_store_and_derived_caches_and_keeps_toolchain_and_sources() {
    let io = world(&[
        ("ws/src/lib.rs", "fn f() {}\n"),
        (WS_PROFILE.as_str(), "p"),
        (H_STORE_TAG.as_str(), TAG),
        (OWN_HEAD, "head"),
        (H_RUN_RECORDS_ABC.as_str(), "jit"),
        (H_PM_EXPANSIONS_E1.as_str(), "exp"),
        (H_SDK_ANSWERS_S1.as_str(), "sdk"),
        (H_ROSTER_R1.as_str(), "ros"),
        (H_NATIVE_WORK_N1.as_str(), "nat"),
        (H_TEST_TMP_T1.as_str(), "tmp"),
        (H_TOOLCHAIN_RLIB.as_str(), "toolchain"),
        (H_SOURCES_CRATE.as_str(), "source"),
    ]);
    let (result, said) = clean(&io, &["ws", "--all"]);
    let said = said.0.as_str();
    expect_ok(result);
    assert!(said.contains(&format!("removed /h/{}:", blaze_paths::home::STORE)), "{said}");
    assert!(said.contains(&format!("removed /h/{}:", blaze_paths::home::RUN_RECORDS)), "{said}");
    assert!(said.contains(&format!("removed /h/{}/expansions:", blaze_paths::home::PROC_MACRO)), "{said}");
    for gone in [
        WS_BLAZE.as_str(),
        H_STORE.as_str(),
        H_RUN_RECORDS.as_str(),
        H_PM_EXPANSIONS.as_str(),
        H_SDK_ANSWERS.as_str(),
        H_NATIVE_WORK.as_str(),
        H_TEST_TMP.as_str(),
    ] {
        assert!(!there(&io, gone), "{gone} was not removed by --all");
    }
    for kept in [
        H_TOOLCHAIN_RLIB.as_str(),
        H_SOURCES_CRATE.as_str(),
        H_ROSTER_R1.as_str(),
        "ws/src/lib.rs",
    ] {
        assert!(there(&io, kept), "{kept} was removed by --all");
    }
}

/// A checkout a file watch ran in holds its cookies (blaze-core fsevents.rs `COOKIE_AREA`):
/// `clean` removes them with the rest. Before `fsevents` was a `CheckoutEntry`, this clean was
/// refused by that name and nothing went (remove the variant and this test fails so).
#[test]
fn clean_after_a_watch_removes_its_cookies() {
    let io = world(&[("ws/src/lib.rs", "fn f() {}\n"), (WS_PROFILE.as_str(), "p"), (WS_FSEVENTS_COOKIE.as_str(), "")]);
    assert_eq!(super::CheckoutEntry::Cookies.path(), blaze_paths::checkout::FSEVENTS, "blaze-core fsevents.rs `COOKIE_AREA` (private there) moved");
    let (result, said) = clean(&io, &["ws"]);
    let said = said.0.as_str();
    println!("blaze clean ws, after a watch:\n{said}");
    expect_ok(result);
    assert_eq!(said, format!("removed {}: 2 files, 1 bytes freed\n", WS_BLAZE.as_str()));
    assert!(!there(&io, WS_BLAZE.as_str()));
    assert!(there(&io, "ws/src/lib.rs"));
}

/// `--all` on a home holding every row's folder AND folders no row names: beside a row (`mine`,
/// `run/other` and `test/keep` in a row's parent, `sdk-answers-old` a row's name with more)
/// and a file in `.blaze`. Each `All` row's folder goes, said with what it held; every planted
/// folder, the kept rows (each said with why) and the sources stay. Removal is by each row's
/// exact path, so nothing a listing shows is matched.
#[test]
fn clean_all_removes_only_the_tables_folders() {
    let alloc = blaze_own::testing::heap().alloc();
    let planted = ["h/.blaze/mine/notes", H_RUN_OTHER_X.as_str(), "h/.blaze/test/keep/x", "h/.blaze/sdk-answers-old/x", "h/.blaze/notes.txt"];
    let files = with alloc = alloc {
        let mut files = Scratch::new();
        for (path, text) in [("ws/src/lib.rs", "fn f() {}\n"), (H_STORE_TAG.as_str(), TAG), (OWN_HEAD, "head")] {
            files.push((guard(String::from_str(path), alloc), text));
        }
        for row in LAYOUT.iter().filter(|row| row.place == super::Place::Home && row.scope != Scope::Store) {
            files.push((format_scratch(alloc, format_args!("h/{}/f", row.path)), "x"));
        }
        for path in planted {
            files.push((guard(String::from_str(path), alloc), "mine"));
        }
        files
    };
    let pairs = with alloc = alloc {
        let mut pairs = Scratch::with_capacity(files.len());
        for (path, text) in files.iter() {
            pairs.push((path.0.as_str(), *text));
        }
        pairs
    };
    let io = world(&pairs);
    let (result, said) = clean(&io, &["ws", "--all"]);
    let said = said.0.as_str();
    println!("blaze clean ws --all, with planted folders:\n{said}");
    expect_ok(result);
    for row in of(Scope::All) {
        assert!(!there(&io, &format!("h/{}", row.path)), "{} was not removed by --all", row.path);
        assert!(said.contains(&format!("removed /h/{}: 1 file, 1 bytes freed ({})\n", row.path, row.holds)), "{} not said with what it held:\n{said}", row.path);
    }
    for (row, why) in kept_at_home() {
        assert!(there(&io, &format!("h/{}/f", row.path)), "{} (kept: {why}) was removed", row.path);
        assert!(said.contains(&format!("kept: {}: {why}\n", row.short())), "{} kept without saying why:\n{said}", row.path);
    }
    assert!(said.contains("kept: proc-macro/modules: made by the bootstrap builder, no command rebuilds it\n"), "{said}");
    for path in planted {
        assert!(there(&io, path), "{path}, which no row names, was removed");
    }
    assert!(!there(&io, H_STORE.as_str()));
}

/// A row's folder that is a link (here `test/tmp`, pointing out of the home): `--all` refuses it
/// by name before removing anything, so the checkout's state, the store and every other row's
/// folder stay, and the link's target is never reached.
#[test]
fn clean_all_refuses_a_linked_folder_and_removes_nothing() {
    let io = world(&[
        (WS_PROFILE.as_str(), "p"),
        (H_STORE_TAG.as_str(), TAG),
        (OWN_HEAD, "head"),
        (H_SDK_ANSWERS_S1.as_str(), "sdk"),
        (H_RUN_RECORDS_ABC.as_str(), "jit"),
        ("elsewhere/precious", "mine"),
    ]);
    let link = blaze_core::FileName::new(&format!("h/{}", crate::test_drive::TEMPS)).expect("a name");
    io.with_sim(|sim| sim.symlink(&link, "/elsewhere")).expect("a simulated world");
    let (result, said) = clean(&io, &["ws", "--all"]);
    let said = said.0.as_str();
    let refusal = match result {
        Err(CliError::Clean(refusal @ CleanError::Link { .. })) => refusal,
        other => panic!("a linked folder was not refused by name: {other:?}\n{said}"),
    };
    let words = refusal.to_string();
    println!("blaze clean ws --all, test/tmp a link: {words}");
    assert!(words.contains(&format!("the home's {} is a link", crate::test_drive::TEMPS)), "{words}");
    assert_eq!(said, "", "something was said removed before the refusal");
    for kept in [WS_PROFILE.as_str(), H_STORE_TAG.as_str(), OWN_HEAD, H_SDK_ANSWERS_S1.as_str(), H_RUN_RECORDS_ABC.as_str(), "elsewhere/precious"] {
        assert!(there(&io, kept), "{kept} was removed although the clean was refused");
    }
}

/// `blaze clean <dir>` (without `--store`) unroots every cached answer root belonging to that
/// checkout (whole-workspace, auxiliary `.answer`/`.reach`/`.journal`, and scoped `.s.*` roots)
/// and prunes its pointer from `BASES_ROOT`, while leaving other checkouts' roots and the shared
/// store intact. A second `blaze clean <dir>` reports `nothing to remove`.
#[test]
fn clean_unroots_checkouts_cached_answers_and_keeps_other_checkouts() {
    use blaze_cas::plain::{Namespace, ROOT_LIFE_NS, Settings};
    use blaze_drive::Key;
    use blaze_ids::ContentId;
    use blaze_keyed::kind::ReservedTag;

    let io = world(&[
        ("ws/Cargo.toml", "[package]\nname = \"ws\"\nversion = \"0.1.0\"\nedition = \"2024\"\n"),
        ("ws/src/lib.rs", "pub fn f() -> u8 { 1 }\n"),
        ("other/Cargo.toml", "[package]\nname = \"other\"\nversion = \"0.1.0\"\nedition = \"2024\"\n"),
        ("other/src/lib.rs", "pub fn g() -> u8 { 2 }\n"),
        (H_STORE_TAG.as_str(), TAG),
    ]);
    let cx = io.cx(BUDGET, TASK_FRAME).expect("root context");
    let fs = io.need_fs().expect("fs");
    let host = io.need_host().expect("host");
    let mut rng = io.need_rng().expect("rng");
    let heap = blaze_own::testing::heap();
    let frame = cx.frame();

    let ws_root = crate::engine_answer::root_name("ws", frame);
    let ws_scoped = crate::engine_answer::scoped_root_name(
        "ws",
        crate::engine_check::CheckScope::Test { packages: &["ws"], bin: None, bin_roots: &[] },
        frame,
    );
    let other_root = crate::engine_answer::root_name("other", frame);
    assert!(crate::engine_answer::is_checkout_root(ws_scoped.as_str(), ws_root.as_str()), "scoped root shares checkout prefix");
    assert!(!crate::engine_answer::is_checkout_root(other_root.as_str(), ws_root.as_str()), "other checkout has distinct prefix");

    let ws_ptr = Key(ContentId::of("clean test ws ptr", b"ws"));
    let other_ptr = Key(ContentId::of("clean test other ptr", b"other"));
    let store_home = crate::store::Home::of(&cx, &fs, Some(crate::store::HomeRoot::UserHome("/h"))).expect("home");
    {
        let facts = crate::store::Facts { boot: Some(1), nonce: 11 };
        let lent = store_home.open_store(&Settings::default(), facts, heap.alloc()).expect("open store");
        let put = |k: Key, bytes: &[u8]| {
            lent.put_parts(&blaze_cas::Key(k.0), Namespace::LOCAL, ReservedTag::Drive.tag(), &[bytes]).expect("put");
        };
        put(ws_ptr, b"ws-pointer-payload");
        put(other_ptr, b"other-pointer-payload");
        let ws_cas = blaze_cas::Key(ws_ptr.0);
        let other_cas = blaze_cas::Key(other_ptr.0);
        lent.root_for(ws_root.as_str(), &[ws_cas], ROOT_LIFE_NS).expect("pin ws root");
        let ws_answer = blaze_own::text::format(frame, core::format_args!("{}.answer", ws_root.as_str()));
        lent.root_for(ws_answer.as_str(), &[ws_cas], ROOT_LIFE_NS).expect("pin ws answer");
        lent.root_for(ws_scoped.as_str(), &[ws_cas], ROOT_LIFE_NS).expect("pin ws scoped");
        lent.root_for(other_root.as_str(), &[other_cas], ROOT_LIFE_NS).expect("pin other root");

        let bases = [
            crate::engine_answer::Base {
                workspace: ContentId::of("clean test ws", b"ws"),
                lock: ContentId([0; 32]),
                layout: ContentId::of("clean test layout", b"ws"),
                root: ContentId([0; 32]),
                pointer: ws_ptr,
                seq: 2,
            },
            crate::engine_answer::Base {
                workspace: ContentId::of("clean test ws", b"other"),
                lock: ContentId([0; 32]),
                layout: ContentId::of("clean test layout", b"other"),
                root: ContentId([0; 32]),
                pointer: other_ptr,
                seq: 1,
            },
        ];
        let bases_bytes = crate::engine_answer::encode_bases(&bases, frame);
        let bases_key = Key(ContentId::of("blaze-cli engine-check bases 2", bases_bytes.as_slice()));
        put(bases_key, bases_bytes.as_slice());
        lent.root_for(crate::engine_answer::BASES_ROOT, &[blaze_cas::Key(bases_key.0)], ROOT_LIFE_NS).expect("pin bases");
        lent.root_for(crate::engine_answer::BASES_KEPT_ROOT, &[ws_cas, other_cas], ROOT_LIFE_NS).expect("pin bases kept");
        lent.commit().expect("commit");
    }

    let before = io.script(|h| h.out.len()).expect("sim");
    let out = io.need_out().expect("out");
    let result = super::run_with_store(
        &cx,
        &fs,
        ["ws"].into_iter(),
        Some(crate::home::HomeRoot::UserHome("/h")),
        &out,
        Some(super::StoreClean { host: &host, rng: &mut rng, heap }),
    );
    let said = io
        .script(|h| blaze_own::String::from_str_in(core::str::from_utf8(&h.out[before..]).expect("utf8"), frame))
        .expect("sim");
    expect_ok(result);
    assert!(said.as_str().contains("cleared 3 cached answer roots for this checkout"), "unexpected output:\n{said}");

    // Verify ws roots are gone, other checkout's root survives, and BASES_ROOT pruned ws_ptr only.
    {
        let facts = crate::store::Facts { boot: Some(1), nonce: 12 };
        let lent = store_home.open_store(&Settings::default(), facts, heap.alloc()).expect("reopen store");
        assert!(!lent.has_root(ws_root.as_str()), "ws whole root must be unrooted");
        let ws_answer = blaze_own::text::format(frame, core::format_args!("{}.answer", ws_root.as_str()));
        assert!(!lent.has_root(ws_answer.as_str()), "ws answer root must be unrooted");
        assert!(!lent.has_root(ws_scoped.as_str()), "ws scoped root must be unrooted");
        assert!(lent.has_root(other_root.as_str()), "other checkout's root must stay intact");
        let bases_rec = lent.root_named(crate::engine_answer::BASES_ROOT).expect("BASES_ROOT kept for other checkout");
        let bases_key_bytes = lent.get(&bases_rec).expect("get").expect("present").bytes;
        let bases_key = blaze_cas::Key(ContentId(bases_key_bytes.try_into().expect("32 bytes")));
        let bases_payload = lent.get(&bases_key).expect("get").expect("present").bytes;
        let decoded = crate::engine_answer::decode_bases(bases_payload, frame).expect("valid bases");
        assert_eq!(decoded.len(), 1, "only other checkout's base should remain");
        assert_eq!(decoded[0].pointer, other_ptr, "ws pointer pruned from BASES_ROOT");
    }

    // Second clean has nothing left to remove.
    let before2 = io.script(|h| h.out.len()).expect("sim");
    let again = super::run_with_store(
        &cx,
        &fs,
        ["ws"].into_iter(),
        Some(crate::home::HomeRoot::UserHome("/h")),
        &out,
        Some(super::StoreClean { host: &host, rng: &mut rng, heap }),
    );
    let said2 = io
        .script(|h| blaze_own::String::from_str_in(core::str::from_utf8(&h.out[before2..]).expect("utf8"), frame))
        .expect("sim");
    expect_ok(again);
    assert_eq!(said2.as_str(), blaze_own::text::format(frame, core::format_args!("{NOTHING}\n")).as_str());
}

/// Legacy pre-flatten checkouts hold `<checkout>/.blaze/v2/{profile.txt, start.txt}` beside
/// current checkout files. When every entry inside the legacy `v2` folder is a known
/// `CheckoutEntry`, `blaze clean` removes `.blaze` (including `v2`) cleanly while keeping
/// sources and the home intact.
#[test]
fn clean_removes_legacy_v2_checkout_subdir_when_all_entries_are_blazes() {
    const WS_V2: &blaze_paths::ConstPath = &WS_BLAZE.join("v2");
    const WS_V2_PROFILE: &blaze_paths::ConstPath = &WS_V2.join(blaze_paths::checkout::names::PROFILE);
    const WS_V2_START: &blaze_paths::ConstPath = &WS_V2.join(blaze_paths::checkout::names::START);
    let io = world(&[
        ("ws/Cargo.toml", "[package]\n"),
        ("ws/src/lib.rs", "fn f() {}\n"),
        (WS_PROFILE.as_str(), "new-prof\n"),
        (WS_V2_PROFILE.as_str(), "old-prof\n"),
        (WS_V2_START.as_str(), "old-start\n"),
        (H_STORE_TAG.as_str(), TAG),
        (OWN_HEAD, "head"),
        (H_TOOLCHAIN_RLIB.as_str(), "toolchain"),
    ]);
    let (result, said) = clean(&io, &["ws"]);
    let said = said.0.as_str();
    println!("blaze clean ws, with legacy v2 subdir:\n{said}");
    expect_ok(result);
    let freed = "new-prof\n".len() + "old-prof\n".len() + "old-start\n".len();
    assert_eq!(said, format!("removed {}: 3 files, {freed} bytes freed\n", WS_BLAZE.as_str()));
    assert!(!there(&io, WS_BLAZE.as_str()));
    assert!(!there(&io, WS_V2.as_str()));
    for kept in ["ws/Cargo.toml", "ws/src/lib.rs", H_STORE_TAG.as_str(), H_TOOLCHAIN_RLIB.as_str()] {
        assert!(there(&io, kept), "{kept} was removed");
    }
    let (again, said) = clean(&io, &["ws"]);
    let said = said.0.as_str();
    expect_ok(again);
    assert_eq!(said, format!("{NOTHING}\n"));
}

/// A legacy `v2` folder inside checkout state holding ANY unknown/user file (or legacy home
/// shelves like `store`/`toolchain`), or a symlink named `v2`, is refused safely and nothing is
/// removed.
#[test]
fn clean_refuses_legacy_v2_checkout_subdir_with_unknown_file_or_link() {
    const WS_V2: &blaze_paths::ConstPath = &WS_BLAZE.join("v2");
    const WS_V2_PROFILE: &blaze_paths::ConstPath = &WS_V2.join(blaze_paths::checkout::names::PROFILE);
    const WS_V2_NOTES: &blaze_paths::ConstPath = &WS_V2.join("my_precious_notes.txt");
    const OLD_HOME_V2: &blaze_paths::ConstPath = &blaze_paths::ConstPath::new("oldhome").join(blaze_paths::checkout::STATE).join("v2");
    const OLD_HOME_TAG: &blaze_paths::ConstPath = &OLD_HOME_V2.join("store/CACHEDIR.TAG");
    const OLD_HOME_TC: &blaze_paths::ConstPath = &OLD_HOME_V2.join("toolchain/abc/lib.rlib");

    // 1. Unknown user file inside legacy `v2/`: refused with CleanError::Unknown naming the path.
    let io = world(&[
        ("ws/src/lib.rs", "fn f() {}\n"),
        (WS_PROFILE.as_str(), "profile\n"),
        (WS_V2_PROFILE.as_str(), "old\n"),
        (WS_V2_NOTES.as_str(), "do not delete"),
        (H_STORE_TAG.as_str(), TAG),
        (OWN_HEAD, "head"),
    ]);
    let (result, said) = clean(&io, &["ws", "--store"]);
    let said = said.0.as_str();
    let refusal = match result {
        Err(CliError::Clean(refusal @ CleanError::Unknown { .. })) => refusal,
        other => panic!("unknown file inside legacy v2 was not refused: {other:?}"),
    };
    let words = refusal.to_string();
    println!("blaze clean ws --store, with {}: {words}", WS_V2_NOTES.as_str());
    let expected_rel = format!("{}/v2/my_precious_notes.txt", blaze_paths::checkout::STATE);
    assert!(words.contains(expected_rel.as_str()), "{words}");
    assert!(words.contains("nothing was removed"), "{words}");
    assert_eq!(said, "");
    for kept in [WS_V2_NOTES.as_str(), WS_V2_PROFILE.as_str(), WS_PROFILE.as_str(), H_STORE_TAG.as_str()] {
        assert!(there(&io, kept), "{kept} was removed");
    }

    // 2. Legacy pre-flatten home passed as checkout (`store`, `toolchain` under `v2`):
    //    must still be refused safely.
    let legacy_home = world(&[
        (OLD_HOME_TAG.as_str(), TAG),
        (OLD_HOME_TC.as_str(), "toolchain"),
    ]);
    let (result, said) = clean(&legacy_home, &["oldhome"]);
    let said = said.0.as_str();
    match result {
        Err(CliError::Clean(CleanError::Unknown { .. })) => {}
        other => panic!("legacy home as checkout must be refused: {other:?}"),
    }
    assert_eq!(said, "");
    assert!(there(&legacy_home, OLD_HOME_TAG.as_str()));
    assert!(there(&legacy_home, OLD_HOME_TC.as_str()));

    // 3. Symlink `v2`: refused with CleanError::Link, never followed.
    let linked = world(&[
        (WS_PROFILE.as_str(), "profile\n"),
        ("elsewhere/precious", "mine"),
    ]);
    let link = blaze_core::FileName::new(WS_V2.as_str()).expect("a name");
    linked.with_sim(|sim| sim.symlink(&link, "/elsewhere")).expect("a simulated world");
    let (result, said) = clean(&linked, &["ws"]);
    let said = said.0.as_str();
    match result {
        Err(CliError::Clean(CleanError::Link { .. })) => {}
        other => panic!("symlink legacy v2 must be refused: {other:?}"),
    }
    assert_eq!(said, "");
    assert!(there(&linked, WS_PROFILE.as_str()));
    assert!(there(&linked, "elsewhere/precious"));
}

#[test]
fn clean_store_and_all_honor_blaze_home_without_touching_user_home() {
    let io = world(&[
        ("ws/Cargo.toml", "[package]\n"),
        (WS_PROFILE.as_str(), "prof\n"),
        ("custom/bh/store/CACHEDIR.TAG", TAG),
        ("custom/bh/store/f8s4/head", "head"),
        ("custom/bh/test/tmp/run1/out", "tmp"),
        ("custom/bh/toolchain/abc/lib.rlib", "tc"),
        (H_STORE_TAG.as_str(), TAG),
        (H_STORE_HEAD.as_str(), "keep-home-store"),
        ("h/.blaze/test/tmp/run1/out", "keep-home-tmp"),
    ]);

    let run_bh = |words: &[&str]| {
        let Ok(cx) = io.cx(BUDGET, TASK_FRAME) else { panic!("root cx") };
        let Some(before) = io.script(|host| host.out.len()) else { panic!("sim") };
        let Ok(fs) = io.need_fs() else { panic!("fs") };
        let Ok(out) = io.need_out() else { panic!("out") };
        let res = super::run_with(
            &cx,
            &fs,
            words.iter().copied(),
            Some(crate::home::HomeRoot::BlazeHome("/custom/bh")),
            &out,
        );
        let alloc = blaze_own::testing::heap().alloc();
        let Some(said) = io.script(|host| {
            let Ok(text) = core::str::from_utf8(&host.out[before..]) else { panic!("utf8") };
            with alloc = alloc {
                guard(String::from_str(text), alloc)
            }
        }) else {
            panic!("sim");
        };
        (res, said)
    };

    let (res, said) = run_bh(&["ws", "--store"]);
    expect_ok(res);
    assert!(said.0.as_str().contains("/custom/bh/store"), "{}", said.0.as_str());
    assert!(!there(&io, "custom/bh/store/CACHEDIR.TAG"), "BLAZE_HOME store must be removed");
    assert!(there(&io, "custom/bh/test/tmp/run1/out"), "--store must keep test/tmp");
    assert!(there(&io, "custom/bh/toolchain/abc/lib.rlib"), "--store must keep toolchain");
    assert!(there(&io, H_STORE_HEAD.as_str()), "$HOME/.blaze/store must be untouched");
    assert!(there(&io, "h/.blaze/test/tmp/run1/out"), "$HOME/.blaze/test/tmp must be untouched");

    let (res_all, said_all) = run_bh(&["ws", "--all"]);
    expect_ok(res_all);
    assert!(said_all.0.as_str().contains("/custom/bh/test/tmp"), "{}", said_all.0.as_str());
    assert!(said_all.0.as_str().contains("kept: toolchain"), "{}", said_all.0.as_str());
    assert!(!there(&io, "custom/bh/test/tmp/run1/out"), "--all must remove BLAZE_HOME/test/tmp");
    assert!(there(&io, "custom/bh/toolchain/abc/lib.rlib"), "--all must keep BLAZE_HOME/toolchain");
    assert!(there(&io, H_STORE_HEAD.as_str()), "$HOME/.blaze/store must remain untouched");
    assert!(there(&io, "h/.blaze/test/tmp/run1/out"), "$HOME/.blaze/test/tmp must remain untouched");
}
