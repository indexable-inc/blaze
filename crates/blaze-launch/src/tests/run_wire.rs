//! The run wire's bytes ([`crate::wire::run`]): every message is one item of the core
//! deterministic encoding (blaze-cbor's `check`, the oracle), reads back as the message it was,
//! and every cut of it is a typed refusal; a patch-protocol item, a run item of another schema
//! and an unknown variant are refused by name.

use crate::tests::deterministic;
use blaze_sim::{Config, Tape};

use crate::wire::run::{
    COMPLETION_FRAME_MAX, Declared, Down, Failure, FnSigHash, HookKind, Needed, PANIC_PAYLOAD_MAX,
    PanicPayload, PatchBind, RUN_SCHEMA, SlotSig, Symbol, TestCompletion, Up,
};
use crate::wire::{Ask, List, RecordId, WireError, split};
use crate::{Slot, Thread, Tier, Txn};

/// A message with what it borrows owned, so a drawn one outlives its draw.
#[derive(Clone, Debug)]
enum Owned {
    Need { need: Needed, thread: u64 },
    Declare { pairs: Vec<Declared> },
    Publish { slot: u32, optimized: bool, record: [u8; 32] },
    Positioned { slot: u32, optimized: bool, record: [u8; 32], values: Vec<u8> },
    Hooks { slot: u32, kind: HookKind },
    Promote { slot: u32, record: [u8; 32], inlined: Vec<Slot>, values: Vec<u8> },
    Bytes { record: [u8; 32], at: u64, total: u64, part: Vec<u8> },
    SlotSig { pairs: Vec<SlotSig> },
    PatchSlot { txn: u64, binds: Vec<PatchBind>, together: bool },
    UpdateBlob { asset_id: u64, bytes: Vec<u8> },
    Failed { need: Needed, why: OwnedFailure },
}

#[derive(Clone, Debug)]
enum OwnedFailure {
    Unresolved,
    Refused([u8; 32]),
    Panicked,
    NotBuilt(String),
    Overran(u64),
}

pub(super) enum Message<'a> {
    Up(Up),
    Down(Down<'a>),
}

impl Owned {
    fn message(&self) -> Message<'_> {
        match self {
            Owned::Need { need, thread } => Message::Up(Up::Need { need: *need, thread: Thread(*thread) }),
            Owned::Declare { pairs } => Message::Down(Down::Declare { pairs: List::of(pairs) }),
            Owned::Publish { slot, optimized, record } => Message::Down(Down::Publish {
                slot: Slot(*slot),
                tier: if *optimized { Tier::Optimized } else { Tier::Zero },
                record: RecordId(*record),
            }),
            Owned::Positioned { slot, optimized, record, values } => Message::Down(Down::Positioned {
                slot: Slot(*slot),
                tier: if *optimized { Tier::Optimized } else { Tier::Zero },
                record: RecordId(*record),
                values,
            }),
            Owned::Hooks { slot, kind } => Message::Down(Down::Hooks { slot: Slot(*slot), kind: *kind }),
            Owned::Promote { slot, record, inlined, values } => Message::Down(Down::Promote {
                slot: Slot(*slot),
                record: RecordId(*record),
                inlined: List::of(inlined),
                values,
            }),
            Owned::Bytes { record, at, total, part } => Message::Down(Down::Bytes { record: RecordId(*record), at: *at, total: *total, part }),
            Owned::SlotSig { pairs } => Message::Down(Down::SlotSig { pairs: List::of(pairs) }),
            Owned::PatchSlot { txn, binds, together } => Message::Down(Down::PatchSlot {
                txn: Txn(*txn),
                binds: List::of(binds),
                together: *together,
            }),
            Owned::UpdateBlob { asset_id, bytes } => Message::Down(Down::UpdateBlob {
                asset_id: *asset_id,
                bytes,
            }),
            Owned::Failed { need, why } => {
                let why = match why {
                    OwnedFailure::Unresolved => Failure::Unresolved,
                    OwnedFailure::Refused(findings) => Failure::Refused { findings: *findings },
                    OwnedFailure::Panicked => Failure::Panicked,
                    OwnedFailure::NotBuilt(what) => Failure::NotBuilt { what: what.as_str() },
                    OwnedFailure::Overran(bound) => Failure::Overran { bound: *bound },
                };
                Message::Down(Down::Failed { need: *need, why })
            }
        }
    }
}

/// A number from each width a head has, so every head length is written and read.
fn number(tape: &Tape) -> u64 {
    match tape.below(5, "width") {
        0 => tape.below(24, "tiny"),
        1 => tape.range(24..256, "byte"),
        2 => tape.range(256..65_536, "short"),
        3 => tape.range(65_536..(1 << 32), "word"),
        _ => tape.range(1 << 32..u64::MAX, "long"),
    }
}

fn small(tape: &Tape) -> u32 {
    u32::try_from(number(tape) & u64::from(u32::MAX)).expect("low word")
}

fn bytes32(tape: &Tape) -> [u8; 32] {
    let mut out = [0; 32];
    out[..8].copy_from_slice(&number(tape).to_le_bytes());
    out[31] = u8::try_from(tape.below(256, "last byte")).expect("bounded draw");
    out
}

fn need(tape: &Tape) -> Needed {
    match tape.coin("need by symbol") {
        true => Needed::Symbol(Symbol(bytes32(tape))),
        false => Needed::Slot(Slot(small(tape))),
    }
}

fn owned(tape: &Tape) -> Owned {
    match tape.below(11, "message") {
        0 => Owned::Need { need: need(tape), thread: number(tape) },
        1 => {
            let count = usize::try_from(tape.below(5, "pairs")).expect("bounded draw");
            let pairs = (0..count).map(|_| Declared { symbol: Symbol(bytes32(tape)), slot: Slot(small(tape)) }).collect();
            Owned::Declare { pairs }
        }
        2 => Owned::Publish { slot: small(tape), optimized: tape.coin("optimized"), record: bytes32(tape) },
        3 => Owned::Positioned {
            slot: small(tape),
            optimized: tape.coin("optimized"),
            record: bytes32(tape),
            values: (0..tape.range(1..8, "position fields")).flat_map(|_| small(tape).max(1).to_le_bytes()).collect(),
        },
        4 => Owned::Hooks {
            slot: small(tape),
            kind: [HookKind::Plain, HookKind::Count, HookKind::Mark, HookKind::Hook, HookKind::Span]
                [tape.index(5, "hook kind")],
        },
        5 => {
            let count = usize::try_from(tape.below(5, "inlined")).expect("bounded draw");
            let inlined = (0..count).map(|_| Slot(small(tape))).collect();
            Owned::Promote {
                slot: small(tape),
                record: bytes32(tape),
                inlined,
                values: (0..tape.below(4, "values")).flat_map(|_| small(tape).to_le_bytes()).collect(),
            }
        }
        6 => {
            // A part of shape the decode takes: not empty, within its total, a total within
            // BYTES_RECORD_MOST (wire/bytes.rs).
            let part: Vec<u8> = (0..tape.range(1..40, "part")).map(|_| u8::try_from(tape.below(256, "byte")).expect("bounded draw")).collect();
            let at = tape.below(1 << 20, "at");
            let total = at + crate::wide(part.len()) + tape.below(1 << 20, "after");
            Owned::Bytes { record: bytes32(tape), at, total, part }
        }
        7 => {
            let count = usize::try_from(tape.below(5, "slot_sigs")).expect("bounded draw");
            let pairs = (0..count)
                .map(|_| SlotSig { slot: Slot(small(tape)), sig_hash: FnSigHash(bytes32(tape)) })
                .collect();
            Owned::SlotSig { pairs }
        }
        8 => {
            let count = usize::try_from(tape.below(5, "patch_binds")).expect("bounded draw");
            let binds = (0..count)
                .map(|_| PatchBind {
                    slot: Slot(small(tape)),
                    record: RecordId(bytes32(tape)),
                    sig_hash: FnSigHash(bytes32(tape)),
                })
                .collect();
            Owned::PatchSlot { txn: number(tape), binds, together: tape.coin("together") }
        }
        9 => {
            let bytes: Vec<u8> =
                (0..tape.below(40, "blob")).map(|_| u8::try_from(tape.below(256, "byte")).expect("bounded draw")).collect();
            Owned::UpdateBlob { asset_id: number(tape), bytes }
        }
        _ => {
            let why = match tape.below(5, "failure") {
                0 => OwnedFailure::Unresolved,
                1 => OwnedFailure::Refused(bytes32(tape)),
                2 => OwnedFailure::Panicked,
                3 => OwnedFailure::NotBuilt(["", "a", "unsized locals", "ünïcode"][tape.index(4, "what")].to_owned()),
                _ => OwnedFailure::Overran(number(tape)),
            };
            Owned::Failed { need: need(tape), why }
        }
    }
}

pub(super) fn encoded(message: &Message<'_>, id: u64) -> Vec<u8> {
    let mut out = Vec::new();
    match message {
        Message::Up(up) => up.encode(id, &mut out),
        Message::Down(down) => down.encode(id, &mut out),
    }
    .expect("a message this short fits a frame");
    out
}

/// Invariant: every run-wire message is one frame whose item is deterministic CBOR, reads
/// back with its id as the message it was (and not as the other direction's), and EVERY cut of
/// the item is refused, never read as a shorter message. Expected: passes with no output.
#[test]
fn every_run_message_round_trips_and_every_cut_is_refused() {
    blaze_sim::check(Config::cases(400), |tape: &Tape| {
        let owned = owned(tape);
        let id = number(tape);
        let message = owned.message();
        let mut stream = encoded(&message, id);
        let one = stream.len();
        stream.extend_from_slice(&encoded(&message, id));
        let (item, took) = split(&stream).expect("a frame").expect("a whole frame");
        assert_eq!(took, one, "{owned:?}");
        if let Err(why) = deterministic(item) {
            panic!("{owned:?} is not deterministic CBOR: {why}");
        }
        match message {
            Message::Up(up) => {
                assert_eq!(Up::decode(item), Ok((id, up)));
                assert_eq!(Up::decode(&stream[4..]), Err(WireError::Left { at: item.len() }));
                assert!(Down::decode(item).is_err(), "an up message read as a down one: {owned:?}");
            }
            Message::Down(down) => {
                assert_eq!(Down::decode(item), Ok((id, down)));
                assert_eq!(Down::decode(&stream[4..]), Err(WireError::Left { at: item.len() }));
                assert!(Up::decode(item).is_err(), "a down message read as an up one: {owned:?}");
            }
        }
        // Not a patch-protocol message either.
        assert!(Ask::decode(item).is_err(), "a run message read as the patch protocol's: {owned:?}");
        for cut in 0..item.len() {
            assert!(
                Up::decode(&item[..cut]).is_err() && Down::decode(&item[..cut]).is_err(),
                "{owned:?} cut to {cut} of {} bytes was read",
                item.len()
            );
        }
    });
}

#[test]
fn partial_position_words_are_refused_at_the_byte_string() {
    for len in 1..4 {
        let values = &[0; 4][..len];
        let down = Down::Positioned { slot: Slot(1), tier: Tier::Zero, record: RecordId([0; 32]), values };
        let frame = encoded(&Message::Down(down), 1);
        let item = &frame[4..];
        assert_eq!(
            Down::decode(item),
            Err(WireError::Range { at: item.len() - len - 1, what: "source positions must be whole u32 values" })
        );
    }
}

/// `Need { need: Slot(3), thread: 7 }` under id 1, byte for byte: `{id, run, body}` with its
/// keys in the order of their encodings.
const NEED: [u8; 46] = [
    0, 0, 0, 42, // the frame's length
    0xa3, // a map of 3
    0x62, b'i', b'd', 0x01, //
    0x63, b'r', b'u', b'n', 0x08, // the run schema
    0x64, b'b', b'o', b'd', b'y', //
    0xa1, 0x64, b'N', b'e', b'e', b'd', //
    0xa2, //
    0x64, b'n', b'e', b'e', b'd', //
    0xa1, 0x64, b'S', b'l', b'o', b't', 0x03, //
    0x66, b't', b'h', b'r', b'e', b'a', b'd', 0x07,
];

/// The encoding is pinned: a need is these bytes, which the oracle takes as deterministic.
/// Expected: passes with no output.
#[test]
fn a_need_by_slot_is_these_bytes() {
    assert_eq!(RUN_SCHEMA, 8, "a schema step changes the pinned bytes: update NEED");
    let need = Up::Need { need: Needed::Slot(Slot(3)), thread: Thread(7) };
    assert_eq!(encoded(&Message::Up(need), 1), NEED);
    assert_eq!(deterministic(&NEED[4..]).map_err(|it| it.to_string()), Ok(()));
    assert_eq!(Up::decode(&NEED[4..]), Ok((1, need)));
}

/// What is not a message of this wire is refused by name: a run item of another schema, a
/// patch-protocol item, an unknown variant, a symbol not of 32 bytes. Expected: passes with no
/// output.
#[test]
fn what_is_not_a_run_message_is_refused_by_name() {
    let item = &NEED[4..];
    // Schema 1 (the one before `Up::Fault` carried registers) in the `run` key's value (byte 9
    // of the item).
    let mut other = item.to_vec();
    other[9] = 0x01;
    assert_eq!(Up::decode(&other), Err(WireError::RunSchema { said: 1 }));
    assert!(WireError::RunSchema { said: 1 }.to_string().contains("schema 1"));
    other[9] = 0x03;
    assert_eq!(Down::decode(&other), Err(WireError::RunSchema { said: 3 }));

    // The patch protocol's `Need`: `{id, body, schema}` is refused at its second key.
    let mut patch = Vec::new();
    Ask::Need { slot: Slot(3), thread: Thread(7) }.encode(1, &mut patch).expect("a frame");
    assert_eq!(Up::decode(&patch[4..]), Err(WireError::Key { at: 5, want: "run" }));

    // `Nead`: a variant this wire has not, named at its byte (the text's head, byte 16).
    let mut unknown = item.to_vec();
    unknown[18] = b'a';
    assert_eq!(Up::decode(&unknown), Err(WireError::Variant { at: 16 }));

    // A need by a symbol of 31 bytes.
    let mut short = Vec::new();
    Up::Need { need: Needed::Symbol(Symbol([9; 32])), thread: Thread(7) }.encode(1, &mut short).expect("a frame");
    let item = &short[4..];
    let at = item.windows(2).position(|it| it == [0x58, 32]).expect("the symbol's head");
    let mut cut_symbol = item[..at].to_vec();
    cut_symbol.extend_from_slice(&[0x58, 31]);
    cut_symbol.extend_from_slice(&item[at + 2..at + 2 + 31]);
    cut_symbol.extend_from_slice(&item[at + 2 + 32..]);
    assert_eq!(Up::decode(&cut_symbol), Err(WireError::Range { at, what: "a symbol is 32 bytes" }));
}

/// Schema 7 did not distinguish Rust ARM64 SEH from ordinary personalities.
#[test]
fn previous_run_schema_7_is_rejected() {
    let mut prev = NEED[4..].to_vec();
    prev[9] = 0x07;
    assert_eq!(Up::decode(&prev), Err(WireError::RunSchema { said: 7 }));
    assert_eq!(Down::decode(&prev), Err(WireError::RunSchema { said: 7 }));
}

/// Previous run wire schema 6 (before `Down::{SlotSig, PatchSlot, UpdateBlob}`) is refused by name.
#[test]
fn previous_run_schema_6_is_rejected() {
    let mut prev = NEED[4..].to_vec();
    prev[9] = 0x06;
    assert_eq!(Up::decode(&prev), Err(WireError::RunSchema { said: 6 }));
    assert_eq!(Down::decode(&prev), Err(WireError::RunSchema { said: 6 }));
}

#[test]
fn completion_requires_positive_evidence_and_preserves_the_old_unwind_marker() {
    use TestCompletion::{NormalReturn, Panicked};
    let mut out = [0; COMPLETION_FRAME_MAX];
    // A premature exit(0) leaves an empty channel or file.
    assert!(TestCompletion::decode_frame(&[]).is_err());
    assert!(TestCompletion::decode_marker(&[]).is_err());
    assert_eq!(NormalReturn.encode(&mut out), b"\0\0\0\x06BT\x01\0\0\0");
    assert_eq!(Panicked(None).encode(&mut out), &[0, 0, 0, 1, b'1']);
    assert_eq!(TestCompletion::decode_marker(b"1"), Ok(Panicked(None)));
    assert!(TestCompletion::decode_frame(&NEED).is_err());

    for completion in [
        NormalReturn,
        Panicked(None),
        Panicked(Some(PanicPayload::new(""))),
        Panicked(Some(PanicPayload::new("boom\0\n雪"))),
    ] {
        let frame = completion.encode(&mut out);
        assert_eq!(TestCompletion::decode_frame(frame), Ok(completion));
        assert_eq!(TestCompletion::decode_marker(&frame[4..]), Ok(completion));
        for cut in 0..frame.len() {
            assert!(TestCompletion::decode_frame(&frame[..cut]).is_err());
            if cut >= 4 {
                assert!(TestCompletion::decode_marker(&frame[4..cut]).is_err());
            }
        }
        let mut trailing = frame.to_vec();
        trailing.push(0);
        assert!(TestCompletion::decode_frame(&trailing).is_err());
        assert!(TestCompletion::decode_marker(&trailing[4..]).is_err());
    }
}

#[test]
fn panic_text_is_bounded_at_a_character_boundary_and_keeps_its_truncation_flag() {
    assert_eq!(PanicPayload::from_any(&"boom"), Some(PanicPayload::new("boom")));
    assert_eq!(PanicPayload::from_any(&17u32), None);
    let mut out = [0; COMPLETION_FRAME_MAX];
    let exact = "a".repeat(PANIC_PAYLOAD_MAX);
    let text = PanicPayload::from_any(&exact).expect("owned string");
    assert!(!text.truncated());
    assert_eq!(TestCompletion::Panicked(Some(text)).encode(&mut out).len(), COMPLETION_FRAME_MAX);
    for spare in 0..4 {
        let prefix = &exact[..PANIC_PAYLOAD_MAX - spare];
        let long = format!("{prefix}\u{10000}");
        let payload = PanicPayload::new(&long);
        assert_eq!(payload.message(), prefix);
        assert!(payload.truncated());
        let completion = TestCompletion::Panicked(Some(payload));
        assert_eq!(TestCompletion::decode_frame(completion.encode(&mut out)), Ok(completion));
    }
}

#[test]
fn completion_rejects_unknown_tags_invalid_text_and_inconsistent_lengths() {
    let mut out = [0; COMPLETION_FRAME_MAX];
    let frame = TestCompletion::Panicked(Some(PanicPayload::new("x"))).encode(&mut out);
    for (at, value) in [(6, 2), (7, 0), (7, 2), (7, 3), (8, 0x10), (9, 0), (10, 0xff)] {
        let mut broken = frame.to_vec();
        broken[at] = value;
        assert!(TestCompletion::decode_frame(&broken).is_err());
    }
    assert!(TestCompletion::decode_frame(&u32::MAX.to_be_bytes()).is_err());
}

#[test]
fn guest_reports_only_the_escaping_string_and_resumes_the_original_panic() {
    use std::panic::{AssertUnwindSafe, catch_unwind, panic_any};

    let mut reports = Vec::new();
    let returned = crate::blaze_test_entry!(|| {
        assert!(catch_unwind(|| panic!("caught")).is_err());
        42
    }, |text: &str| reports.push(text.to_owned()));
    assert_eq!(returned, 42);
    assert!(reports.is_empty());

    let long = "x".repeat(PANIC_PAYLOAD_MAX + 1);
    let escaped = catch_unwind(AssertUnwindSafe(|| {
        crate::blaze_test_entry!(|| panic_any(long.clone()), |text: &str| reports.push(text.to_owned()))
    })).expect_err("the guest must resume the panic");
    assert_eq!(escaped.downcast_ref::<String>(), Some(&long));
    assert_eq!(reports, [long]);

    let opaque = catch_unwind(AssertUnwindSafe(|| {
        crate::blaze_test_entry!(|| panic_any(17u32), |text: &str| reports.push(text.to_owned()))
    })).expect_err("non-string panic");
    assert_eq!(opaque.downcast_ref::<u32>(), Some(&17));
    assert_eq!(reports.len(), 1);
}
