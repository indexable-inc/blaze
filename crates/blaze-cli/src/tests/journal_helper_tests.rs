//! journal_helper.rs's sans-IO decision of a look at its own executable ([`look_at`]).
//!
//! THE ORACLE, independent of its order of checks: a look ends the helper exactly when the
//! file is gone, or its stamp moved and the build read at it is not this one (another, none, or
//! unreadable); a moved stamp of this build is kept; an unmoved stamp reads nothing. Planted,
//! caught: a moved stamp taken as the same file ([`LookPlant::StampOnly`]), which would let a
//! helper of a replaced build live on.

use bstd::int::Int as _;
use std::format;

use blaze_core::{FileName, sim::Journal};
use blaze_sim::{Broke, Config, Tape, check, control};
use bstd::fs::{Content, Durable, Stamp};
use bstd::host::BuildId;
use bstd::io::{Io, Limits, SimWorld};

use crate::source_tree::file_contribution;

use super::{
    Answer, Ask, AskId, CliError, Driver, Duration, Frame, FsError, FsKind, Helper, HelperError,
    LookPlant, Looked, LtHash, Me, Path, Step, Tag, look_at, since,
};

fn stamp(tape: &Tape, label: &'static str) -> Stamp {
    // Few values, so equal stamps come up as often as moved ones.
    Stamp {
        len: tape.below(2, label),
        modified_ns: tape.below(2, label),
        changed_ns: tape.below(2, label),
        ino: tape.below(2, label),
        dev: 1,
    }
}

/// What the file's head says, as the tape picks it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Head {
    Own,
    Other,
    NoId,
    Unreadable,
}

fn one_look(tape: &Tape, plant: LookPlant) -> Result<(), Broke> {
    let own = BuildId::of(b"the helper's own build").expect("an id");
    let other = BuildId::of(b"a build installed over it").expect("an id");
    let was = stamp(tape, "the stamp kept");
    let now = (!tape.one_in(5, "the file gone")).then(|| stamp(tape, "the stamp now"));
    let head = *tape
        .pick(&[Head::Own, Head::Other, Head::NoId, Head::Unreadable], "its head")
        .expect("four");
    let mut reads = 0u32;
    let (looked, read) = look_at(
        own,
        was,
        now,
        || {
            reads += 1;
            match head {
                Head::Own => Ok(Some(own)),
                Head::Other => Ok(Some(other)),
                Head::NoId => Ok(None),
                Head::Unreadable => Err(()),
            }
        },
        plant,
    );
    let moved = now.is_some_and(|now| now != was);
    let want = match now {
        None => Looked::Replaced,
        Some(now) if now == was => Looked::Same,
        Some(now) => match head {
            Head::Own => Looked::Moved(now),
            Head::Other | Head::NoId | Head::Unreadable => Looked::Replaced,
        },
    };
    if looked != want {
        return Err(Broke::Oracle(format!(
            "a look at the executable misjudged it: got {looked:?}, want {want:?} (kept {was:?}, now {now:?}, head {head:?}, {plant:?})"
        )));
    }
    if (reads == 1) != moved || read.is_some() != moved {
        return Err(Broke::Oracle(format!(
            "a look at the executable misjudged it: its head read {reads} time(s) with the stamp moved: {moved} ({plant:?})"
        )));
    }
    Ok(())
}

#[test]
fn a_look_ends_the_helper_exactly_when_its_build_is_gone() {
    check(Config::cases(2000), |tape| one_look(tape, LookPlant::None));
}

#[test]
fn control_a_moved_stamp_taken_as_the_same_file() {
    control(Config::cases(2000), LookPlant::None, LookPlant::StampOnly, "misjudged it", one_look);
}

#[test]
fn held_journal_edits_drain_only_the_changed_files_and_items() {
    fn checkout(files: usize) -> [(usize, usize, u64); 2] {
        const BASE: &[u8] = b"pub fn value() -> u32 { 1 }";
        const CHANGED: &[u8] = b"pub fn value() -> u32 { 2 }";
        const ASSET: &[u8] = b"before";
        const CHANGED_ASSET: &[u8] = b"after";
        let io = Io::simulated(SimWorld::new(37, Limits::USUAL));
        io.with_sim(|sim| sim.set_journal(Journal::FsEvents)).expect("journal enabled");
        let cx = io.cx(Duration::from_secs(30), 8 << 20).expect("context");
        let root = io
            .need_fs()
            .expect("files")
            .open_dir(&cx, &Path::new("ws").expect("path"))
            .expect("checkout");
        let clock = io.need_clock().expect("clock");
        let publish = |name: &str, bytes: &[u8]| {
            root.publish(&cx, &Path::new(name).expect("path"), Content::bytes(bytes), Durable::No)
                .expect("publish");
        };
        let names: std::vec::Vec<_> = (0..files).map(|i| format!("file_{i}.rs")).collect();
        for name in &names {
            publish(name.as_str(), BASE);
        }
        publish("nested/unchanged.rs", BASE);
        publish("settings.txt", ASSET);
        publish("target/already_ignored.rs", BASE);

        let root_ro = root.read_only();
        let mut held = root_ro.hold_changes(&cx).expect("journal stream");
        let mut driver = Driver::new(&cx, &root, &mut held, &clock, clock.now(), blaze_own::testing::heap()).expect("driver");
        let build = BuildId::of(b"journal overlay test").expect("build id");
        let me = Me::of(&build, None, None, cx.frame());
        let tables = Frame::new(Tag::Other).expect("journal tables");
        let mut core =
            Helper::new_in(since::Config::new(), me.version, me.checkout, 7, driver.now(), &tables)
                .expect("journal core");
        let first = Step { flush: true, exit: None };
        assert!(driver.steps(&cx, &mut core, first).expect("initial flush").is_none());
        let ask = |driver: &mut Driver<'_, '_>, core: &mut Helper<&Frame>, id, place| {
            let ask = Ask { version: me.version, since: Some(place) };
            let step = core.asked(id, &ask, driver.now()).expect("ask");
            assert!(driver.steps(&cx, core, step).expect("flush the edits").is_none());
            let Some((answered, Answer::Vouched { place, .. })) = core.take_answer() else {
                panic!("expected a vouched answer from the previous place");
            };
            assert_eq!(id, answered);
            place
        };
        let check_hash = |driver: &Driver<'_, '_>, first: &[u8], deleted: bool, added: bool| {
            let mut cold = LtHash::zero();
            for (i, name) in names.iter().enumerate() {
                if i == 1 && deleted {
                    continue;
                }
                let bytes = if i == 0 { first } else { BASE };
                cold.add(&file_contribution(name, bytes, true));
            }
            if added {
                cold.add(&file_contribution("added.rs", CHANGED, true));
            }
            cold.add(&file_contribution("nested/unchanged.rs", BASE, true));
            let asset = if deleted { CHANGED_ASSET } else { ASSET };
            cold.add(&file_contribution("settings.txt", asset, false));
            assert_eq!(driver.last_lthash.to_bytes(), cold.to_bytes());
        };
        check_hash(&driver, BASE, false, false);
        io.with_sim(|sim| sim.fail_lists(FileName::new("ws").expect("checkout name"), u32::MAX))
            .expect("checkout listings disabled after the baseline");
        match root.own_entries(&cx) {
            Err(FsError { kind: FsKind::Driver(message), .. }) => {
                assert!(message.contains("Permission denied"), "{message}");
            }
            Err(error) => panic!("expected a simulated listing failure, got {error}"),
            Ok(_) => panic!("checkout listings should be disabled"),
        }

        let bytes_before = io.with_sim(|sim| sim.bytes_read()).expect("read counter");
        publish(&names[0], CHANGED);
        root.remove(&cx, &Path::new(&names[1]).expect("path"), Durable::No).expect("remove");
        publish("added.rs", CHANGED);
        publish("settings.txt", CHANGED_ASSET);
        publish("target/ignored.rs", CHANGED);
        let place = ask(&mut driver, &mut core, AskId(1), since::Place { instance: 7, seq: 1 });
        check_hash(&driver, CHANGED, true, true);
        let edit = (driver.last_delta_files, driver.last_delta_items, driver.overlay_delta_hits);
        assert_eq!(edit.0, 4);
        assert!(edit.1 >= 3);
        assert_eq!(edit.2, 4);
        let bytes_after = io.with_sim(|sim| sim.bytes_read()).expect("read counter");
        assert_eq!(bytes_after - bytes_before, (2 * CHANGED.len() + CHANGED_ASSET.len()).widen_to::<u64>());

        let bytes_before = bytes_after;
        publish(&names[0], BASE);
        publish(&names[1], BASE);
        publish(&names[2], BASE); // An unchanged save emits no delta.
        publish("settings.txt", ASSET);
        root.remove(&cx, &Path::new("added.rs").expect("path"), Durable::No).expect("remove");
        let place = ask(&mut driver, &mut core, AskId(2), place);
        check_hash(&driver, BASE, false, false);
        let revert = (driver.last_delta_files, driver.last_delta_items, driver.overlay_delta_hits);
        assert_eq!(revert.0, 4);
        assert!(revert.1 >= 3);
        assert_eq!(revert.2, 8);
        let bytes_after = io.with_sim(|sim| sim.bytes_read()).expect("read counter");
        assert_eq!(bytes_after - bytes_before, (3 * BASE.len() + ASSET.len()).widen_to::<u64>());

        // A directory event may stand for an entire renamed-in subtree. The helper must
        // refuse it rather than vouch for a source hash that omits unnamed descendants.
        publish("new/source.rs", BASE);
        let step = core
            .asked(AskId(3), &Ask { version: me.version, since: Some(place) }, driver.now())
            .expect("ask after a directory change");
        match driver.steps(&cx, &mut core, step) {
            Err(CliError::JournalHelper(HelperError::SourceSubtree { path })) => {
                assert_eq!(path.as_ref(), "new");
            }
            Err(error) => panic!("expected the new subtree to be refused, got {error}"),
            Ok(_) => panic!("a directory event must prevent vouching for the source hash"),
        }
        drop(driver);
        held.end(&cx).expect("end stream");
        [edit, revert]
    }

    assert_eq!(checkout(8), checkout(128));
}
