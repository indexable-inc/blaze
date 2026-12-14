//! Compare two independent cold publications, including the bytes behind the answer keys.

use core::cell::RefCell;
use core::num::NonZeroU32;
use std::vec::Vec;

use blaze_drive::{Key, Kind, Name};
use blaze_engine::{Answer, CellId};
use blaze_ids::ContentId;

use super::super::RecordKeys;
use super::{CheckScope, Io, Limits, SimWorld, install_test_shelf, run_check, write_file};
use crate::engine_head_notes::Refused;
use crate::engine_heads::HeadsStage;
use crate::store::Store;

#[derive(Debug, PartialEq, Eq)]
struct Signature {
    name: Name,
    out: ContentId,
    defines: Vec<(blaze_drive::cells::Cell, ContentId)>,
    reads: Vec<(CellId, ContentId)>,
    findings: u32,
    failed: bool,
    record: Option<Vec<u8>>,
}

#[derive(Debug, PartialEq, Eq)]
struct Publication {
    signatures: Vec<Signature>,
    refused: Vec<Refused>,
    frames: Vec<Vec<u8>>,
}

// Only the coordinator sets up the request and observes its committed output.
// Concurrent simulator tests and worker threads never inherit this observer.
std::thread_local! {
    static OBSERVER: RefCell<Option<(NonZeroU32, Option<Publication>)>> = const { RefCell::new(None) };
}

pub(super) fn workers() -> NonZeroU32 {
    OBSERVER.with_borrow(|observer| observer.as_ref().map_or(NonZeroU32::MIN, |(workers, _)| *workers))
}

pub(super) fn with_workers<R>(io: &Io, inline: &bstd::Cx, requested: NonZeroU32, run: impl FnOnce(&bstd::Cx) -> R) -> R {
    if requested.get() <= inline.workers() {
        run(inline)
    } else {
        io.with_test_workers(requested, run)
    }
}

pub(in crate::engine_check) fn capture(
    cx: &bstd::Cx,
    store: &mut dyn Store<'_>,
    records: &RecordKeys<'_>,
    answer: &Answer<'_>,
    heads: &HeadsStage,
    frames: &[Key],
) {
    OBSERVER.with_borrow_mut(|observer| {
        let Some((requested, result)) = observer else { return };
        assert!(cx.workers() >= requested.get(), "check ran on fewer workers than requested");
        assert!(result.is_none(), "one publication per cold check");
        assert!(heads.unit_counts().most_splits >= 4, "exercise at least four file shards in one unit");
        let mut bytes = |key| {
            store.get(cx, key).expect("read published key").expect("missing published bytes").bytes.to_vec()
        };
        let mut signatures = Vec::new();
        for (&name, row) in answer.rows.iter() {
            if name.kind != Kind::Signature {
                continue;
            }
            let record = records.get(name).expect("signature key").map(&mut bytes);
            if record.is_none() {
                // Whole-task refusals and signatures with no owning unit publish no record.
                let expected = if row.failed { crate::work::failed_out() } else { crate::engine_heads::no_units_out(name) };
                assert_eq!(row.out, expected, "missing signature record for {name}");
            }
            signatures.push(Signature {
                name,
                out: row.out,
                defines: row.defines.to_vec(),
                reads: row.reads.to_vec(),
                findings: row.findings,
                failed: row.failed,
                record,
            });
        }
        // The answer map has no iteration order. Preserve read order and publication order.
        signatures.sort_unstable_by_key(|signature| signature.name);
        *result = Some(Publication {
            signatures,
            refused: heads.refused.to_vec(),
            frames: frames.iter().copied().map(bytes).collect(),
        });
    });
}

fn cold(workers: NonZeroU32) -> (Publication, u32, u32) {
    let io = Io::simulated(SimWorld::new(141, Limits::USUAL));
    let toolchain = install_test_shelf(&io);
    write_file(&io, "Cargo.toml", "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[lib]\ntest = false\n");
    write_file(&io, "Cargo.lock", "version = 4\n\n[[package]]\nname = \"app\"\nversion = \"0.1.0\"\n");
    write_file(&io, "src/lib.rs", "pub mod data; pub mod left; pub mod right; pub mod pair;\n");
    // Keep the shared diamond valid and force a real finding in the same publication.
    write_file(&io, "src/data.rs", "pub struct Value(pub u32);\npub struct Bad { pub x: Missing }\n");
    write_file(&io, "src/left.rs", "pub struct Left(pub crate::data::Value);\n");
    write_file(&io, "src/right.rs", "pub struct Right(pub crate::data::Value);\n");
    write_file(&io, "src/pair.rs", "pub struct Pair(pub crate::left::Left, pub crate::right::Right);\n");

    struct Reset;
    impl Drop for Reset {
        fn drop(&mut self) {
            OBSERVER.set(None);
        }
    }
    let _reset = Reset;
    OBSERVER.set(Some((workers, None)));
    let (errors, checked) = run_check(&io, toolchain, CheckScope::Whole);
    let published = OBSERVER.take().expect("active observer").1.expect("cold check must publish");
    (published, errors, checked.failures)
}

#[test]
fn push_shard_heads_publish_identical_signatures_reads_findings_and_frames() {
    let (serial, errors, failures) = cold(NonZeroU32::MIN);
    assert!(serial.signatures.iter().any(|row| row.findings > 0));
    assert!(!serial.refused.is_empty());
    assert!(serial.signatures.iter().filter(|row| row.record.is_some()).count() >= 4);
    assert!(serial.signatures.iter().any(|row| row.reads.iter().any(|(id, _)| {
        id.of.kind == Kind::Signature && id.of != row.name
    })), "the shared type must produce a cross-item read");
    assert!(!serial.frames.is_empty());
    assert_eq!((serial, errors, failures), cold(NonZeroU32::new(4).expect("four workers")));
}
