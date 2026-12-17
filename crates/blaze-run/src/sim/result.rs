//! The result record and the `Flaky` finding (docs/plan/design/test.md, "End state", piece
//! 4; rules 25, 26 and 3): every value round-trips to equal bytes; every cut of a record is a
//! typed refusal; a failure is filed beside a pass at one address, both stay readable, and the
//! pair is exactly one `Flaky` finding, never a retry.
//!
//! Expected lines (`lanecheck.sh blaze-run test result`):
//! `test sim::result::every_result_round_trips ... ok`,
//! `test sim::result::every_cut_of_a_record_is_refused ... ok`,
//! `test sim::result::a_failure_beside_a_pass_is_one_flaky_finding ... ok`.
use super::key;
use crate::test_support::{must_ok, must_some};
use crate::guarded::GuardedVec;
use crate::plan::{Address, Failure, NotKept};
use crate::postings::FnName;
use crate::result::{
    AtAddress, Captured, Ended, FLAKY_RULE, FileError, Filing, Finding, Flaky, OUTPUT_CAP, PASS_LEN, Passed, Place,
    Refusal, ResultError, Slot, TEXT_CAP, VERSION, Verdict, file, flaky, open,
};
use crate::{CheckoutKey, Nanos, TestId};

const TEST: TestId = TestId(key_const(11));
const ADDRESS: Address = Address(key_const(42));

/// `super::key` as a const: the first eight bytes are `n`.
const fn key_const(n: u8) -> [u8; 32] {
    let mut out = [0; 32];
    out[0] = n;
    out
}

fn pass(run: u64, kept: Result<(), NotKept>) -> Passed {
    Passed { run: CheckoutKey(key(run)), micros: 1_234, kept, output: None }
}

fn failed<'r>(run: u64, ended: Ended<'r>, output: Captured<'r>) -> Verdict<'r> {
    Verdict::Fail(crate::result::Failed { run: CheckoutKey(key(run)), micros: 9_876, ended, output })
}

/// Every pass (kept, and not kept for each reason), and every ending with and without a place,
/// with no output, a short output and an output over the cap.
fn table<'r>(short: &'r [u8], long: &'r [u8], refused: &'r str) -> GuardedVec<'static, Verdict<'r>> {
    let mut out = GuardedVec::from_iter([Verdict::Pass(pass(1, Ok(())))]);
    out.push(Verdict::Pass(Passed { output: Some(key(5)), ..pass(1, Ok(())) }));
    for why in [
        NotKept::Clock,
        NotKept::Network,
        NotKept::WroteOutside,
        NotKept::Foreign,
        NotKept::Unsandboxed,
        NotKept::Descriptor,
        NotKept::Threads,
        NotKept::Untraced,
    ] {
        out.push(Verdict::Pass(pass(2, Err(why))));
    }
    let here = Some(Place { item: FnName(key(7)), offset: 31 });
    let endings = [
        Ended::Panicked { message: "assertion failed: x == 1", at: here },
        Ended::Panicked { message: "", at: None },
        Ended::DidNotPanic,
        Ended::PanicTextMissing { message: "it went bang ü", at: here },
        Ended::PanicTextMissing { message: "bang", at: None },
        Ended::Signal { number: 11 },
        Ended::Signal { number: -6 },
        Ended::TimedOut { after: Nanos(60_000_000_123) },
        Ended::Refused { refusal: Refusal::Write, what: refused },
        Ended::Refused { refusal: Refusal::Connect, what: "203.0.113.9:443" },
        Ended::Refused { refusal: Refusal::Spawn, what: "/bin/sh" },
        Ended::Refused { refusal: Refusal::Call, what: "ptrace" },
        Ended::NoReport { code: 0, torn: 0 },
        Ended::NoReport { code: -1, torn: 37 },
    ];
    for ended in endings {
        out.push(failed(3, ended, Captured::NONE));
        out.push(failed(3, ended, Captured::of([5; 32], short)));
        out.push(failed(3, ended, Captured::of([6; 32], long)));
    }
    out
}

/// A pass keeps its optional capture and a failure keeps its local metadata. Reopening and
/// writing either record again gives the same bytes (rule 26).
#[test]
fn every_result_round_trips() {
    assert_eq!(VERSION, 3);
    assert_eq!(PASS_LEN, 16);
    let long = GuardedVec::from_iter(core::iter::repeat_n(b'y', OUTPUT_CAP + 1_000));
    let refused = "/Users/someone/.ssh/known_hosts";
    for value in table(b"hello\n\xff", &long, refused) {
        let bytes = must_ok(value.encode(blaze_own::testing::heap().alloc()), "a table value encodes");
        let opened = must_ok(open(bytes.as_slice()), "written bytes open");
        match value {
            Verdict::Pass(p) => {
                if p.output.is_none() {
                    assert_eq!(bytes.len(), PASS_LEN);
                }
                assert_eq!(opened, Verdict::Pass(Passed { output: p.output, ..Passed::canonical(p.kept) }));
            }
            Verdict::Fail(_) => {
                assert_eq!(opened, value);
            }
        }
        let again = must_ok(opened.encode(blaze_own::testing::heap().alloc()), "an opened value encodes");
        assert_eq!(again.as_slice(), bytes.as_slice());
    }
    // An output over the cap keeps its last bytes and says how many it cut.
    let captured = Captured::of([6; 32], &long);
    assert_eq!((captured.tail.len(), captured.cut()), (OUTPUT_CAP, 1_000));
    // A text over its cap is refused at write, by name (the driver files `capped(text)`).
    let huge = "z".repeat(TEXT_CAP + 1);
    let over = failed(3, Ended::Panicked { message: &huge, at: None }, Captured::NONE);
    assert_eq!(
        over.encode(blaze_own::testing::heap().alloc()).map(|b| b.len()),
        Err(ResultError::TooLong { field: crate::result::Capped::Text, len: TEXT_CAP + 1, cap: TEXT_CAP })
    );
    assert_eq!(crate::result::capped(&huge).len(), TEXT_CAP);
}

/// Every prefix and suffix extension of every record is refused, and a byte its form does
/// not allow is refused by its place.
#[test]
fn every_cut_of_a_record_is_refused() {
    let long = GuardedVec::from_iter(core::iter::repeat_n(b'y', OUTPUT_CAP + 10));
    for value in table(b"out", &long, "/etc/passwd") {
        let bytes = must_ok(value.encode(blaze_own::testing::heap().alloc()), "a table value encodes");
        let bytes = bytes.as_slice();
        for len in 0..bytes.len() {
            let refused = open(&bytes[..len]);
            assert!(
                matches!(refused, Err(ResultError::Short { .. } | ResultError::Length { .. })),
                "a record cut to {len} of {} bytes gave {refused:?}",
                bytes.len()
            );
        }
        let mut more = GuardedVec::from_iter(bytes.iter().copied());
        more.push(0);
        assert!(matches!(open(&more), Err(ResultError::Length { .. })));
    }
    // Unknown kind, kept reason, or output tag, and nonzero padding are named by byte.
    let pass = must_ok(Verdict::Pass(pass(1, Ok(()))).encode(blaze_own::testing::heap().alloc()), "a pass encodes");
    assert_eq!(pass.len(), PASS_LEN);
    let mut bad = pass.clone();
    bad[10] = 2;
    assert_eq!(open(&bad), Err(ResultError::Tag { at: 10, byte: 2 }));
    let mut bad = pass.clone();
    bad[15] = 1;
    assert_eq!(open(&bad), Err(ResultError::NotZero { at: 15 }));
    let mut bad = pass.clone();
    bad[8] = 2;
    assert_eq!(open(&bad), Err(ResultError::Tag { at: 8, byte: 2 }));
    let mut bad = pass.clone();
    // 9: one past the last reason (`NotKept::Untraced` is 8).
    bad[9] = 9;
    assert_eq!(open(&bad), Err(ResultError::Tag { at: 9, byte: 9 }));
    // A signal number on a panic is a field its ending does not use.
    let panic = must_ok(
        failed(3, Ended::DidNotPanic, Captured::NONE).encode(blaze_own::testing::heap().alloc()),
        "a failure encodes",
    );
    let mut bad = panic.clone();
    bad[60] = 9;
    assert_eq!(open(&bad), Err(ResultError::NotZero { at: 60 }));
}

/// An address's two slots, as the store holds them: each written once.
#[derive(Default)]
struct Store {
    pass: Option<GuardedVec<'static, u8>>,
    failure: Option<GuardedVec<'static, u8>>,
}

impl Store {
    fn at(&self) -> AtAddress<'_> {
        let pass = self.pass.as_deref().map(|bytes| match open(bytes) {
            Ok(Verdict::Pass(pass)) => pass,
            other @ (Ok(Verdict::Fail(_)) | Err(_)) => panic!("the pass slot holds {other:?}"),
        });
        let failure = self.failure.as_deref().map(|bytes| match open(bytes) {
            Ok(Verdict::Fail(failure)) => failure,
            other @ (Ok(Verdict::Pass(_)) | Err(_)) => panic!("the failure slot holds {other:?}"),
        });
        AtAddress { pass, failure }
    }

    /// Files `new` as the driver does; the finding, when there is one.
    fn file(&mut self, new: &Verdict<'_>) -> Option<Finding> {
        let filed = must_ok(file(TEST, ADDRESS, &self.at(), new), "a kept pass or a failure files");
        let bytes = must_ok(new.encode(blaze_own::testing::heap().alloc()), "encodes");
        match filed.filing {
            Filing::Write(Slot::Pass) => {
                assert!(self.pass.is_none(), "a pass written over a pass");
                self.pass = Some(bytes);
            }
            Filing::Write(Slot::Failure) => {
                assert!(self.failure.is_none(), "a failure written over a failure");
                self.failure = Some(bytes);
            }
            Filing::Held(_) => {}
        }
        filed.flaky
    }
}

/// test.md: "a failure is filed beside the pass at its address, and both at one address is a
/// `Flaky` finding naming the two runs"; rule 3: nothing is retried.
#[test]
fn a_failure_beside_a_pass_is_one_flaky_finding() {
    let passed = Passed::KEPT;
    let first = failed(2, Ended::Panicked { message: "boom", at: None }, Captured::of([1; 32], b"first\n"));
    let second = failed(3, Ended::Signal { number: 11 }, Captured::of([2; 32], b"second\n"));
    let expected = Finding {
        rule: FLAKY_RULE,
        start: 0,
        end: 0,
        flaky: Flaky {
            test: TEST,
            address: ADDRESS,
            passed: CheckoutKey([0; 32]),
            failed: CheckoutKey(key(2)),
            why: Failure::Panicked,
        },
    };

    // A pass, then a failure: both readable, one finding; a second failure adds none and
    // leaves the first in its slot; a second pass adds none.
    let mut store = Store::default();
    let mut found = GuardedVec::default();
    for value in [Verdict::Pass(passed), first, second, Verdict::Pass(passed)] {
        found.extend(store.file(&value));
    }
    assert_eq!(found.as_slice(), &[expected]);
    assert_eq!(open(must_some(store.pass.as_deref(), "the pass slot")), Ok(Verdict::Pass(passed)));
    assert_eq!(open(must_some(store.failure.as_deref(), "the failure slot")), Ok(first));
    assert_eq!(found[0], flaky(TEST, ADDRESS, &passed, &match first {
        Verdict::Fail(f) => f,
        Verdict::Pass(_) => unreachable!("`first` is a failure"),
    }));

    // A failure, then a pass: the same one finding.
    let mut store = Store::default();
    let mut found = GuardedVec::default();
    for value in [first, Verdict::Pass(passed), second] {
        found.extend(store.file(&value));
    }
    assert_eq!(found.as_slice(), &[expected]);

    // A pass not kept is never filed.
    let unkept = Verdict::Pass(pass(1, Err(NotKept::Clock)));
    assert_eq!(
        file(TEST, ADDRESS, &AtAddress::EMPTY, &unkept),
        Err(FileError::NotKept { test: TEST, why: NotKept::Clock })
    );

    // Its words, exactly.
    let mut words = String::new();
    must_ok(expected.message(&mut words), "a String takes the words");
    assert_eq!(
        words,
        "test 0b00000000000000 passed and failed at address 2a00000000000000: it passed on checkout \
         0000000000000000 and panicked on checkout 0200000000000000, so its result rests on something its \
         asks do not name"
    );
}
