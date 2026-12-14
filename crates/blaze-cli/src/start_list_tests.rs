//! The start list's form and its root (rules 25, 26): bytes are a function of the rows and the
//! certificate alone; what is read back is what was written; a list under another certificate
//! yields its symbols and nothing else; the cap and every malformed input are typed refusals
//! named by what they are; and writing a list equal to the one held writes nothing. The oracle is
//! the model rows `row(n)` (rule 8), never another reader's answer.


use blaze_cas::plain::{Lent, Settings as StoreSettings};
use blaze_core::FileName;
use blaze_core::sim::{Faults, Sim};
use blaze_ids::ContentId;
use blaze_ladder::code_records::CodeKey;
use blaze_launch::wire::RecordId;
use blaze_launch::wire::run::Symbol;
use crate::guarded::Scratch;

use super::{
    CapError, Certificate, EntryForm, EntryLine, HEAD, Held, LONGEST, ListName, MOST_ROWS, ROW,
    ReadError, Row, Rows, StartHead, VERSION, Wrote, encode_lines, held, read, word_form, write,
};
use crate::store::plain_place::{Facts, StoreAlloc, after_answer, config, open, test_cx};

/// Model row `n`: every word distinct from every other row's.
fn row(n: u32) -> Row {
    let word = |what: u8| {
        let mut out = [what; 32];
        out[..4].copy_from_slice(&n.to_le_bytes());
        out
    };
    Row { symbol: Symbol(word(1)), key: CodeKey(ContentId(word(2))), record: RecordId(word(3)) }
}

fn rows(count: u32) -> std::vec::Vec<Row> {
    (0..count).map(row).collect()
}

fn process(sim: Sim, n: u64) -> Lent<Sim, StoreAlloc> {
    let alloc = blaze_own::testing::heap().alloc();
    let cfg = config(FileName::new("store").expect("a name"), &StoreSettings::default(), Facts { boot: Some(1), nonce: 9000 + n }, alloc);
    open(sim, cfg, alloc).expect("the store opens")
}

fn back(lent: Lent<Sim, StoreAlloc>) -> Sim {
    lent.into_store().into_driver()
}

const TODAY: Certificate = Certificate::for_tests([0x7a; 32]);
const OTHER: Certificate = Certificate::for_tests([0x7b; 32]);

/// The model run's head: a Rust start's shim, and a personality routine.
const ENTRY: StartHead = StartHead {
    line: EntryLine { form: EntryForm::CMain, symbol: blaze_code::record::Symbol([0x5e; 32]) },
    personality: Some(GuestPersonality::Routine(blaze_code::record::Symbol([0x9e; 32]))),
};

#[test]
fn rust_arm64_seh_v1_is_replayed_only_for_todays_certificate() {
    let frame = bstd::mem::Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("frame");
    let erased = blaze_own::Erased::new(&frame);
    let alloc = erased.handle();
    let personality = GuestPersonality::RustArm64SehV1(blaze_code::record::Symbol([0x9e; 32]));
    let head = StartHead { personality: Some(personality), ..ENTRY };
    let mut bytes = with alloc = alloc { crate::guarded::Scratch::new() };
    encode_lines_to(&TODAY, head, &rows(1), |chunk| {
        with alloc = alloc { bytes.extend_from_slice(chunk); }
    }).expect("one row fits");
    assert_eq!(&bytes[84..88], &2u32.to_le_bytes());
    let view = read(bytes.as_slice(), alloc).expect("guest ABI reads");
    let Held::Today(today) = view.under(&TODAY) else { panic!("certificate mismatch") };
    assert_eq!(today.head(), head);
    assert!(matches!(view.under(&OTHER), Held::Other(_)));
}

/// Asserts: encode then read gives the certificate and every row in order; encoding the read
/// rows again gives equal bytes (deterministic); under today's certificate the rows come back
/// with keys and records, under another only the symbols, in the list's order.
/// Prints "start list: 300 rows round trip, equal bytes on rewrite; another certificate yields 300 symbols only".
#[test]
fn rows_round_trip_and_another_certificate_yields_symbols_only() {
    let frame = bstd::mem::Frame::with_reserve(1 << 22, bstd::mem::Tag::Other).expect("the test's frame");
    let erased = blaze_own::Erased::new(&frame);
    let alloc = erased.handle();
    let model = rows(300);
    let mut bytes = with alloc = alloc { Scratch::new() };
    with alloc = alloc { encode_lines(&TODAY, ENTRY, &model, &mut bytes) }.expect("300 rows fit");
    assert_eq!(bytes.len(), HEAD + 300 * ROW);
    let view = read(bytes.as_slice(), alloc).expect("a list reads");
    let back: std::vec::Vec<Row> = view.iter().collect();
    assert_eq!(back, model, "the rows read are not the rows written");
    let mut again = with alloc = alloc { Scratch::new() };
    // The certificate written is read back: the list is today's under it (below), another's
    // under any other (the last match).
    let entry = match view.under(&TODAY) {
        Held::Today(today) => {
            assert_eq!(today.iter().collect::<std::vec::Vec<_>>(), model);
            today.head()
        }
        Held::Other(_) => panic!("today's certificate read as another"),
    };
    assert_eq!(entry, ENTRY, "the entry line read is not the one written");
    with alloc = alloc { encode_lines(&TODAY, entry, &back, &mut again) }.expect("again");
    assert_eq!(again.as_slice(), bytes.as_slice(), "a rewrite of the rows read is other bytes");
    match view.under(&OTHER) {
        Held::Other(symbols) => {
            let got: std::vec::Vec<Symbol> = symbols.iter().collect();
            let want: std::vec::Vec<Symbol> = model.iter().map(|row| row.symbol).collect();
            assert_eq!(got, want, "another certificate's symbols are not the list's, in order");
        }
        Held::Today(_) => panic!("another certificate's rows were handed out with keys and records: old code could be placed"),
    }
    std::println!("start list: 300 rows round trip, equal bytes on rewrite; another certificate yields 300 symbols only");
}

/// Asserts: `Rows` takes 8,192 rows and refuses the 8,193rd naming its symbol; `encode` of
/// 8,193 rows refuses the same row; a list of exactly 8,192 rows reads.
/// Prints "start list: 8192 rows kept, row 8193 refused by its symbol".
#[test]
fn the_cap_refuses_row_8193_by_name() {
    let frame = bstd::mem::Frame::with_reserve(1 << 24, bstd::mem::Tag::Other).expect("the test's frame");
    let erased = blaze_own::Erased::new(&frame);
    let alloc = erased.handle();
    let mut kept = Rows::new_in(alloc);
    let limit = u32::try_from(MOST_ROWS).expect("row limit");
    for n in 0..limit {
        kept.push(row(n)).expect("under the cap");
    }
    assert!(kept.is_full());
    let past = row(limit);
    assert_eq!(kept.push(past), Err(CapError::Full { symbol: past.symbol }), "row 8,193 was taken or refused without its name");
    let mut over = rows(limit);
    over.push(past);
    let mut bytes = with alloc = alloc { Scratch::new() };
    let refused = with alloc = alloc { encode_lines(&TODAY, ENTRY, &over, &mut bytes) };
    assert_eq!(refused, Err(CapError::Full { symbol: past.symbol }));
    assert!(bytes.is_empty(), "a refused encode wrote bytes");
    with alloc = alloc { kept.encode(&TODAY, ENTRY, &mut bytes) }.expect("the cap itself fits");
    assert_eq!(bytes.len(), LONGEST);
    assert_eq!(read(bytes.as_slice(), alloc).expect("a full list reads").len(), MOST_ROWS);
    std::println!("start list: 8192 rows kept, row 8193 refused by its symbol");
}

/// Asserts: every cut of a list short of its length is `Short` (inside the head) or `Length`
/// (inside the rows); a byte past its end is `Length`; input past `LONGEST` is `Oversized`
/// before anything is read; another magic, another version, a count past the cap and a symbol
/// in two rows are each their own refusal. A reader that trusted the head's count would read
/// past the bytes of a cut list.
/// Prints "start list: every truncation and overlong input refused by kind".
#[test]
fn truncated_or_oversized_input_is_a_typed_error() {
    let frame = bstd::mem::Frame::with_reserve(1 << 23, bstd::mem::Tag::Other).expect("the test's frame");
    let erased = blaze_own::Erased::new(&frame);
    let alloc = erased.handle();
    let mut bytes = with alloc = alloc { Scratch::new() };
    with alloc = alloc { encode_lines(&TODAY, ENTRY, &rows(3), &mut bytes) }.expect("3 rows");
    let whole = bytes.as_slice();
    for cut in 0..whole.len() {
        match read(&whole[..cut], alloc) {
            Err(ReadError::Short { len }) => assert!(cut < HEAD && len == cut),
            Err(ReadError::Length { len, want }) => assert!(cut >= HEAD && len == cut && want == whole.len()),
            other => panic!("a list cut at {cut} of {} read as {other:?}", whole.len()),
        }
    }
    let mut long = std::vec::Vec::from(whole);
    long.push(0);
    assert_eq!(read(&long, alloc).map(|_| ()), Err(ReadError::Length { len: whole.len() + 1, want: whole.len() }));
    let huge = std::vec![0u8; LONGEST + 1];
    assert_eq!(read(&huge, alloc).map(|_| ()), Err(ReadError::Oversized { len: LONGEST + 1 }));
    let mut magic = std::vec::Vec::from(whole);
    magic[0] ^= 1;
    assert!(matches!(read(&magic, alloc), Err(ReadError::Magic { .. })));
    let mut version = std::vec::Vec::from(whole);
    version[8..12].copy_from_slice(&(VERSION + 1).to_le_bytes());
    assert_eq!(read(&version, alloc).map(|_| ()), Err(ReadError::Version { found: VERSION + 1 }));
    // The version just before today's, derived from the constant (rule 26): an old home's list
    // is reported as old at its head and remade, never read on to fail at an entry.
    let mut older = std::vec::Vec::from(whole);
    older[8..12].copy_from_slice(&(VERSION - 1).to_le_bytes());
    assert_eq!(read(&older, alloc).map(|_| ()), Err(ReadError::Old { found: VERSION - 1 }), "the previous version's list was read, or refused as something else");
    let mut count = std::vec::Vec::from(whole);
    let too_many = u32::try_from(MOST_ROWS + 1).expect("oversized row count");
    count[12..16].copy_from_slice(&too_many.to_le_bytes());
    assert_eq!(read(&count, alloc).map(|_| ()), Err(ReadError::TooMany { rows: too_many }));
    // The first word no launcher form has, derived from the one table of forms (`word_form`),
    // never a literal: a form added later moves it.
    let unknown = (0u32..).find(|&word| word_form(word).is_none()).expect("a word no form has");
    let mut form = std::vec::Vec::from(whole);
    form[48..52].copy_from_slice(&unknown.to_le_bytes());
    assert_eq!(read(&form, alloc).map(|_| ()), Err(ReadError::Form { found: unknown }), "an entry form no launcher has was read");
    let mut word = std::vec::Vec::from(whole);
    word[84..88].copy_from_slice(&3u32.to_le_bytes());
    assert_eq!(read(&word, alloc).map(|_| ()), Err(ReadError::Personality { found: 3 }), "a personality word past 2 was read");
    let mut stray = std::vec::Vec::from(whole);
    stray[84..88].copy_from_slice(&0u32.to_le_bytes());
    assert_eq!(read(&stray, alloc).map(|_| ()), Err(ReadError::Personality { found: 0 }), "no routine with a symbol that is not zero was read");
    let none = StartHead { personality: None, ..ENTRY };
    let mut unnamed = with alloc = alloc { Scratch::new() };
    with alloc = alloc { encode_lines(&TODAY, none, &rows(1), &mut unnamed) }.expect("1 row");
    match read(unnamed.as_slice(), alloc).expect("a list naming no routine").under(&TODAY) {
        Held::Today(today) => assert_eq!(today.head(), none, "a head naming no routine read back as another"),
        Held::Other(_) => panic!("today's certificate read as another"),
    }
    let mut twice = with alloc = alloc { Scratch::new() };
    with alloc = alloc { encode_lines(&TODAY, ENTRY, &[row(1), row(2), row(1)], &mut twice) }.expect("the encoder does not dedup");
    assert_eq!(read(twice.as_slice(), alloc).map(|_| ()), Err(ReadError::Twice { symbol: row(1).symbol }));
    std::println!("start list: every truncation and overlong input refused by kind");
}

/// Three processes run A, B, then A again over one store. Both generations must retain
/// every placement group, and an equal rewrite must leave no uncommitted bytes.
#[test]
fn launch_descriptors_survive_a_certificate_round_trip() {
    use blaze_emit::{Arch, Isa, Os};
    use blaze_ids::producer::Producers;
    use blaze_ladder::run::{OverflowChecks, Panic};

    let frame = bstd::mem::Frame::with_reserve(1 << 22, bstd::mem::Tag::Other).expect("the test's frame");
    let erased = blaze_own::Erased::new(&frame);
    let alloc = erased.handle();
    let isa = Isa { arch: Arch::Arm64, os: Os::MacOs, lse: true };
    let producer = Producers::for_tests(b"launch test").get();
    let builder = crate::run_parent::builder_for("2024", OverflowChecks::On, Panic::Unwind, producer, isa).expect("a run builder");
    let root = "hello/src/main.rs";
    let name = ListName::for_launch(root, &TODAY, &builder);
    let other = ListName::for_launch(root, &OTHER, &builder);
    assert_ne!(name, ListName::for_launch("another/src/main.rs", &TODAY, &builder));
    let mut changed = builder;
    changed.isa.lse = false;
    assert_ne!(name, ListName::for_launch(root, &TODAY, &changed));
    changed = builder;
    changed.producer = Producers::for_tests(b"another builder").get();
    assert_ne!(name, ListName::for_launch(root, &TODAY, &changed));
    let mut first = with alloc = alloc { Scratch::new() };
    with alloc = alloc { encode_lines(&TODAY, ENTRY, &rows(5), &mut first) }.expect("5 rows");
    let cx = test_cx();
    let lent = process(Sim::new(1, Faults::default()), 1);
    assert_eq!(held(&lent, &name).expect("a read"), None, "a list before any was written");
    assert_eq!(write(&lent, &name, None, first.as_slice()).expect("a write"), Wrote::Written);
    after_answer(&cx, &lent, 0).expect("the commit after the answer");
    let lent = process(back(lent), 2);
    let kept = held(&lent, &name).expect("a read").expect("the list written");
    assert_eq!(kept, first.as_slice(), "the next process read other bytes");
    let puts = lent.counts().puts;
    assert_eq!(write(&lent, &name, Some(kept), first.as_slice()).expect("a write"), Wrote::Nothing);
    assert_eq!((lent.counts().puts, lent.uncommitted_bytes()), (puts, 0), "an equal list wrote");
    let mut second = with alloc = alloc { Scratch::new() };
    with alloc = alloc { encode_lines(&OTHER, ENTRY, &rows(2), &mut second) }.expect("2 rows");
    assert_eq!(held(&lent, &other).expect("a read"), None, "B inherited A's descriptor");
    assert_eq!(write(&lent, &other, None, second.as_slice()).expect("a write"), Wrote::Written);
    after_answer(&cx, &lent, 0).expect("the commit after the answer");
    let lent = process(back(lent), 3);
    for (certificate, count) in [(TODAY, 5), (OTHER, 2)] {
        let key = ListName::for_launch(root, &certificate, &builder);
        let bytes = held(&lent, &key).expect("a read").expect("a retained generation");
        let Held::Today(today) = read(bytes, alloc).expect("a list").under(&certificate) else {
            panic!("another certificate displaced this generation");
        };
        assert_eq!(today.head(), ENTRY);
        assert!(today.groups().map(|group| group.code()).eq((0..count).map(row)), "missing or changed placement groups");
    }
}
