//! The patch protocol's bytes: every message, written by this crate's hand codec, is one item
//! of RFC 8949's core deterministic encoding as blaze-cbor's `check` holds it, and reads back
//! as the message it was; and what is not a message of this schema is refused.

use crate::tests::deterministic;
use blaze_sim::{Config, Tape};

use crate::wire::{
    Arch, Ask, Bind, LONGEST_FRAME, List, Os, ProgramId, RecordId, SCHEMA, StaticDef, Tell,
    WireError, split,
};
use crate::{CodeId, Slot, Thread, Tier, Txn};

/// A message with what it borrows owned, so a drawn one outlives its draw.
#[derive(Clone, Debug)]
enum Owned {
    Hello {
        program: [u8; 32],
        pid: u64,
        arm: bool,
        mac: bool,
        page: u32,
        holds: Option<[u8; 32]>,
        running: bool,
    },
    Need { slot: u32, thread: u64 },
    Applied { txn: u64, epoch: u64 },
    Failed { txn: u64, why: String },
    Frames { txn: u64, held: Vec<Slot> },
    Ended { domain: u64, marks: Vec<u8>, needs: Option<String> },
    Restarting { txn: u64 },
    Welcome { slots: u32 },
    Start { entry: u32, inits: Vec<u32> },
    Record { id: [u8; 32], bytes: Vec<u8> },
    Statics { defs: Vec<(u32, [u8; 32])>, refs: Vec<u32> },
    Edit { txn: u64, binds: Vec<OwnedBind>, refs: Vec<u32>, declare: u32, together: bool },
    Refused { slot: u32, diagnostic: String },
    Probe { txn: u64, slots: Vec<Slot> },
    Restart { txn: u64, why: String },
    Unheld { why: String },
    Image { bytes: Vec<u8> },
}

/// A bind without its refs: every bind of a drawn edit shares the edit's one list.
#[derive(Clone, Copy, Debug)]
struct OwnedBind {
    slot: u32,
    record: [u8; 32],
    code: [u8; 32],
    optimized: bool,
    len: u64,
    align: u32,
}

/// What a message borrows that is not in its [`Owned`] as it is: the lists of structs.
#[derive(Default)]
struct Lists<'a> {
    binds: Vec<Bind<'a>>,
    defs: Vec<StaticDef<'a>>,
}

enum Message<'a> {
    Ask(Ask<'a>),
    Tell(Tell<'a>),
}

impl Owned {
    /// The lists of structs `message` borrows.
    fn lists(&self) -> Lists<'_> {
        match self {
            Owned::Edit { binds, refs, .. } => Lists {
                binds: binds
                    .iter()
                    .map(|bind| Bind {
                        slot: Slot(bind.slot),
                        record: RecordId(bind.record),
                        code: CodeId(bind.code),
                        tier: if bind.optimized { Tier::Optimized } else { Tier::Zero },
                        len: bind.len,
                        align: bind.align,
                        refs: List::of(refs),
                    })
                    .collect(),
                defs: Vec::new(),
            },
            Owned::Statics { defs, refs } => Lists {
                binds: Vec::new(),
                defs: defs
                    .iter()
                    .map(|(number, record)| StaticDef {
                        number: *number,
                        record: RecordId(*record),
                        refs: List::of(refs),
                    })
                    .collect(),
            },
            Owned::Hello { .. }
            | Owned::Need { .. }
            | Owned::Applied { .. }
            | Owned::Failed { .. }
            | Owned::Frames { .. }
            | Owned::Ended { .. }
            | Owned::Restarting { .. }
            | Owned::Welcome { .. }
            | Owned::Start { .. }
            | Owned::Record { .. }
            | Owned::Refused { .. }
            | Owned::Probe { .. }
            | Owned::Restart { .. }
            | Owned::Unheld { .. }
            | Owned::Image { .. } => Lists::default(),
        }
    }

    fn message<'a>(&'a self, lists: &'a Lists<'a>) -> Message<'a> {
        match self {
            Owned::Hello { program, pid, arm, mac, page, holds, running } => {
                Message::Ask(Ask::Hello {
                    program: ProgramId(*program),
                    pid: *pid,
                    arch: if *arm { Arch::Aarch64 } else { Arch::X86_64 },
                    os: if *mac { Os::Macos } else { Os::Linux },
                    page: *page,
                    holds: *holds,
                    running: *running,
                })
            }
            Owned::Need { slot, thread } => {
                Message::Ask(Ask::Need { slot: Slot(*slot), thread: Thread(*thread) })
            }
            Owned::Applied { txn, epoch } => {
                Message::Ask(Ask::Applied { txn: Txn(*txn), epoch: *epoch })
            }
            Owned::Failed { txn, why } => Message::Ask(Ask::Failed { txn: Txn(*txn), why }),
            Owned::Frames { txn, held } => {
                Message::Ask(Ask::Frames { txn: Txn(*txn), held: List::of(held) })
            }
            Owned::Ended { domain, marks, needs } => {
                Message::Ask(Ask::Ended { domain: *domain, marks, needs: needs.as_deref() })
            }
            Owned::Restarting { txn } => Message::Ask(Ask::Restarting { txn: Txn(*txn) }),
            Owned::Welcome { slots } => Message::Tell(Tell::Welcome { slots: *slots }),
            Owned::Start { entry, inits } => {
                Message::Tell(Tell::Start { entry: Slot(*entry), inits: List::of(inits) })
            }
            Owned::Record { id, bytes } => {
                Message::Tell(Tell::Record { id: RecordId(*id), bytes })
            }
            Owned::Statics { .. } => {
                Message::Tell(Tell::Statics { defs: List::of(&lists.defs) })
            }
            Owned::Edit { txn, declare, together, .. } => Message::Tell(Tell::Edit {
                txn: Txn(*txn),
                binds: List::of(&lists.binds),
                declare: *declare,
                together: *together,
            }),
            Owned::Refused { slot, diagnostic } => {
                Message::Tell(Tell::Refused { slot: Slot(*slot), diagnostic })
            }
            Owned::Probe { txn, slots } => {
                Message::Tell(Tell::Probe { txn: Txn(*txn), slots: List::of(slots) })
            }
            Owned::Restart { txn, why } => Message::Tell(Tell::Restart { txn: Txn(*txn), why }),
            Owned::Unheld { why } => Message::Tell(Tell::Unheld { why }),
            Owned::Image { bytes } => Message::Tell(Tell::Image { bytes }),
        }
    }
}

fn pick(tape: &Tape, max: usize, label: &'static str) -> usize {
    tape.int_in(0..=max, label)
}

/// A number at the edge of a CBOR head's size, or any.
fn number(tape: &Tape) -> u64 {
    const EDGES: [u64; 10] =
        [0, 23, 24, 255, 256, 65_535, 65_536, 0xffff_ffff, 0x1_0000_0000, u64::MAX];
    match pick(tape, 2, "number kind") {
        0 => EDGES[pick(tape, EDGES.len() - 1, "edge")],
        1 => crate::wide(pick(tape, 1000, "number")),
        _ => {
            let high = crate::wide(pick(tape, crate::index(u32::MAX), "high half"));
            (high << 32) | crate::wide(pick(tape, crate::index(u32::MAX), "low half"))
        }
    }
}

fn small(tape: &Tape) -> u32 {
    u32::try_from(number(tape) & u64::from(u32::MAX)).expect("low word")
}

fn id(tape: &Tape) -> [u8; 32] {
    let seed = number(tape).to_le_bytes();
    core::array::from_fn(|at| seed[at % 8] ^ u8::try_from(at).expect("small index"))
}

fn text(tape: &Tape) -> String {
    const TEXTS: [&str; 5] =
        ["", "x", "the record of `main` is not in the store", "λ → 走る", "a\u{0}b"];
    let text = TEXTS[pick(tape, TEXTS.len() - 1, "text")];
    // Past the lengths one byte and two bytes of head hold.
    text.repeat(1 + pick(tape, 2, "text repeats") * 150)
}

fn slots(tape: &Tape) -> Vec<Slot> {
    (0..pick(tape, 30, "slots")).map(|_| Slot(small(tape))).collect()
}

fn owned(tape: &Tape) -> Owned {
    match pick(tape, 16, "message") {
        16 => Owned::Image { bytes: (0..pick(tape, 300, "bytes")).map(|at| at.to_le_bytes()[0]).collect() },
        0 => Owned::Hello {
            program: id(tape),
            pid: number(tape),
            arm: tape.bool("arm"),
            mac: tape.bool("mac"),
            page: small(tape),
            holds: tape.bool("holds").then(|| id(tape)),
            running: tape.bool("running"),
        },
        1 => Owned::Need { slot: small(tape), thread: number(tape) },
        2 => Owned::Applied { txn: number(tape), epoch: number(tape) },
        3 => Owned::Failed { txn: number(tape), why: text(tape) },
        4 => Owned::Frames { txn: number(tape), held: slots(tape) },
        5 => Owned::Ended {
            domain: number(tape),
            marks: (0..pick(tape, 300, "marks")).map(|_| u8::try_from(pick(tape, 1, "mark")).expect("bounded draw")).collect(),
            needs: tape.bool("needs").then(|| text(tape)),
        },
        6 => Owned::Restarting { txn: number(tape) },
        7 => Owned::Welcome { slots: small(tape) },
        14 => Owned::Unheld { why: text(tape) },
        13 => Owned::Start {
            entry: small(tape),
            inits: (0..pick(tape, 30, "inits")).map(|_| small(tape)).collect(),
        },
        11 => Owned::Record {
            id: id(tape),
            bytes: (0..pick(tape, 300, "bytes")).map(|at| at.to_le_bytes()[0]).collect(),
        },
        12 => Owned::Statics {
            defs: (0..pick(tape, 20, "defs")).map(|_| (small(tape), id(tape))).collect(),
            refs: (0..pick(tape, 30, "refs")).map(|_| small(tape)).collect(),
        },
        8 => Owned::Edit {
            txn: number(tape),
            binds: (0..pick(tape, 20, "binds"))
                .map(|_| OwnedBind {
                    slot: small(tape),
                    record: id(tape),
                    code: id(tape),
                    optimized: tape.bool("optimized"),
                    len: number(tape),
                    align: small(tape),
                })
                .collect(),
            refs: (0..pick(tape, 30, "refs")).map(|_| small(tape)).collect(),
            declare: small(tape),
            together: tape.bool("together"),
        },
        9 => Owned::Refused { slot: small(tape), diagnostic: text(tape) },
        10 => Owned::Probe { txn: number(tape), slots: slots(tape) },
        _ => Owned::Restart { txn: number(tape), why: text(tape) },
    }
}

/// The frame of `message` under `id`.
fn encoded(message: &Message<'_>, id: u64) -> Vec<u8> {
    let mut out = Vec::new();
    match message {
        Message::Ask(ask) => ask.encode(id, &mut out),
        Message::Tell(tell) => tell.encode(id, &mut out),
    }
    .expect("a message this short fits a frame");
    out
}

/// The invariant: every message is written as one frame whose item is in the core
/// deterministic encoding (so one message has one encoding), and reads back, with its id, as
/// the message it was; two frames on one stream split where the first ends.
#[test]
fn every_message_is_deterministic_cbor_and_reads_back() {
    blaze_sim::check(Config::cases(400), message_reads_back);
}

fn message_reads_back(tape: &Tape) {
    let owned = owned(tape);
    let id = number(tape);
    let lists = owned.lists();
    let message = owned.message(&lists);
    let mut stream = encoded(&message, id);
    let one = stream.len();
    stream.extend_from_slice(&encoded(&message, id));

    let (item, took) = split(&stream).expect("a frame").expect("a whole frame");
    assert_eq!(took, one, "{owned:?}");
    assert_eq!(split(&stream[..one - 1]), Ok(None), "a frame short of its last byte is not here");
    if let Err(why) = deterministic(item) {
        panic!("{owned:?} is not deterministic CBOR: {why}");
    }
    match message {
        Message::Ask(ask) => {
            assert_eq!(Ask::decode(item), Ok((id, ask)));
            assert!(Tell::decode(item).is_err(), "an ask read as a tell: {owned:?}");
        }
        Message::Tell(tell) => {
            assert_eq!(Tell::decode(item), Ok((id, tell)));
            assert!(Ask::decode(item).is_err(), "a tell read as an ask: {owned:?}");
        }
    }
    // Any cut of the item is refused, never read as a shorter message.
    let cut = pick(tape, item.len() - 1, "cut");
    assert!(Ask::decode(&item[..cut]).is_err() && Tell::decode(&item[..cut]).is_err());
}

/// `Need { slot: 3, thread: 7 }` under id 1, byte for byte: the map `{id, body, schema}` with
/// its keys in the order of their encodings, the body a map of the variant to its fields.
const NEED: [u8; 43] = [
    0, 0, 0, 39, // the frame's length
    0xa3, // a map of 3
    0x62, b'i', b'd', 0x01, //
    0x64, b'b', b'o', b'd', b'y', //
    0xa1, 0x64, b'N', b'e', b'e', b'd', //
    0xa2, //
    0x64, b's', b'l', b'o', b't', 0x03, //
    0x66, b't', b'h', b'r', b'e', b'a', b'd', 0x07, //
    0x66, b's', b'c', b'h', b'e', b'm', b'a', 0x03,
];

#[test]
fn a_need_is_these_bytes() {
    let need = Ask::Need { slot: Slot(3), thread: Thread(7) };
    let mut out = Vec::new();
    need.encode(1, &mut out).expect("encoded");
    assert_eq!(out, NEED);
    assert_eq!(SCHEMA, 3, "the bytes above say schema 3");
    assert_eq!(Ask::decode(&NEED[4..]), Ok((1, need)));
}

/// `NEED`'s item with the bytes from `at` replaced by `with`.
fn need_with(at: usize, with: &[u8]) -> Vec<u8> {
    let mut item = NEED[4..].to_vec();
    drop(item.splice(at..at + with.len(), with.iter().copied()));
    item
}

#[test]
fn what_is_not_a_message_of_this_schema_is_refused_by_name() {
    // Another schema, though the body is one this schema could read.
    let other = need_with(38, &[0x01]);
    assert_eq!(Ask::decode(&other), Err(WireError::Schema { said: 1 }));
    // A variant this schema has not.
    let nope = need_with(12, b"Nope");
    assert_eq!(Ask::decode(&nope), Err(WireError::Variant { at: 11 }));
    // Bytes after the item.
    let mut more = NEED[4..].to_vec();
    more.push(0);
    assert_eq!(Ask::decode(&more), Err(WireError::Left { at: 39 }));
    // A length past what a frame carries is refused before the item is waited for.
    let long = (LONGEST_FRAME + 1).to_be_bytes();
    assert_eq!(split(&long), Err(WireError::Long { len: u64::from(LONGEST_FRAME) + 1 }));
    assert_eq!(split(&[0, 0]), Ok(None));
}

#[test]
fn impossible_container_counts_fail_at_the_head() {
    let mut map = crate::wire::cbor::Reader::new(&[0xa1, 0]);
    assert_eq!(map.map(1, "one pair"), Err(WireError::Short { at: 0 }));
    for head in [0x9b, 0xbb] {
        let item = need_with(10, &[head, 255, 255, 255, 255, 255, 255, 255, 255]);
        assert_eq!(Ask::decode(&item), Err(WireError::Short { at: 10 }));
    }
}

#[test]
fn a_direct_decode_enforces_the_frame_limit() {
    let item = std::vec![0; crate::index(LONGEST_FRAME) + 1];
    let error = WireError::Long { len: u64::from(LONGEST_FRAME) + 1 };
    assert_eq!(Ask::decode(&item), Err(error));
    assert_eq!(Tell::decode(&item), Err(error));
    let mut out = NEED.to_vec();
    let image = Tell::Image { bytes: &item };
    assert!(matches!(image.encode(2, &mut out), Err(WireError::Long { .. })));
    assert_eq!(out, NEED);
}

#[test]
fn invalid_reader_ranges_neither_read_nor_finish() {
    let bytes = [0xf6, 1];
    for (from, to) in [(0, 3), (1, 0), (usize::MAX, usize::MAX)] {
        let mut reader = crate::wire::cbor::Reader::within(&bytes, from, to);
        let error = WireError::Range { at: from, what: "invalid reader range" };
        assert!(!reader.null());
        assert_eq!(reader.uint(), Err(error));
        assert_eq!(reader.skip(1), Err(error));
        assert_eq!(reader.end(), Err(error));
    }
    assert_eq!(crate::wire::cbor::Reader::within(&bytes, 2, 2).end(), Ok(()));
    let mut reader = crate::wire::cbor::Reader::within(&bytes, 1, 2);
    assert_eq!(reader.uint(), Ok(1));
    assert!(reader.since(0).is_empty());
    assert_eq!(reader.since(1), &[1]);
}

/// The control of the invariant above: bytes that differ from a message only in what the
/// deterministic encoding forbids (a number in a longer head than it needs, two keys in the
/// other order) are refused by blaze-cbor's check, the oracle, and by this crate's reader.
#[test]
fn the_oracle_catches_a_longer_head_and_keys_out_of_order() {
    assert_eq!(deterministic(&NEED[4..]).map_err(|it| it.to_string()), Ok(()));

    // The slot, 3, in a two-byte head.
    let mut long = NEED[4..].to_vec();
    drop(long.splice(22..23, [0x18, 0x03]));
    assert!(deterministic(&long).is_err(), "the oracle took a number in a longer head");
    assert_eq!(Ask::decode(&long), Err(WireError::NotShortest { at: 22 }));

    // `thread` before `slot`.
    let item = &NEED[4..];
    let mut swapped = item[..17].to_vec();
    swapped.extend_from_slice(&item[23..31]);
    swapped.extend_from_slice(&item[17..23]);
    swapped.extend_from_slice(&item[31..]);
    assert_eq!(swapped.len(), 39);
    assert!(deterministic(&swapped).is_err(), "the oracle took keys out of order");
    assert_eq!(Ask::decode(&swapped), Err(WireError::Key { at: 17, want: "slot" }));
}

/// A `Hello` of these fields under id 1, its item as the launcher writes it.
fn hello_item(holds: Option<[u8; 32]>, running: bool) -> Vec<u8> {
    let hello = Ask::Hello {
        program: ProgramId([5; 32]),
        pid: 9,
        arch: Arch::X86_64,
        os: Os::Linux,
        page: 4096,
        holds,
        running,
    };
    let mut out = Vec::new();
    hello.encode(1, &mut out).expect("a hello fits a frame");
    out[4..].to_vec()
}

/// The invariant: a `Hello` reads back as itself with a start image's check word and without
/// one, running or not, in the deterministic encoding, its seven keys in the order of their
/// encodings. The control: a check word of 31 bytes is refused by name, never read as `None`.
#[test]
fn a_hello_round_trips_with_and_without_what_it_holds() {
    for holds in [None, Some([0xab; 32])] {
        for running in [false, true] {
            let item = hello_item(holds, running);
            assert_eq!(deterministic(&item).map_err(|it| it.to_string()), Ok(()), "{holds:?} {running}");
            let Ok((1, Ask::Hello { holds: read, running: ran, program, .. })) = Ask::decode(&item) else {
                panic!("{holds:?} {running}: {:?}", Ask::decode(&item));
            };
            assert_eq!((read, ran, program), (holds, running, ProgramId([5; 32])));
        }
    }
    // The control: the check word's byte string one byte short. Its head is `0x58 0x20`
    // (a byte string of 32), found by the bytes that follow it.
    let item = hello_item(Some([0xab; 32]), false);
    let at = item.windows(34).position(|it| it[..2] == [0x58, 0x20] && it[2..] == [0xab; 32]).expect("the check word");
    let mut short = item[..at].to_vec();
    short.extend_from_slice(&[0x58, 0x1f]);
    short.extend_from_slice(&item[at + 2..at + 33]);
    short.extend_from_slice(&item[at + 34..]);
    assert_eq!(
        Ask::decode(&short),
        Err(WireError::Range { at, what: "a start image's check word is 32 bytes" })
    );
}

/// The invariant: a `Hello` of the five fields a launcher said before `holds` and `running`
/// is read as holding nothing and not running, so a daemon answers it as it answered every
/// launcher before. The control: a map of 6 is neither, and is refused.
#[test]
fn a_hello_of_five_fields_holds_nothing_and_is_not_running() {
    let five = |fields: usize| {
        let mut out = Vec::new();
        let mut to = crate::wire::cbor::Writer::new(&mut out);
        to.map(3);
        to.text("id");
        to.uint(1);
        to.text("body");
        to.map(1);
        to.text("Hello");
        to.map(fields);
        to.text("os");
        to.text("Linux");
        to.text("pid");
        to.uint(9);
        to.text("arch");
        to.text("X86_64");
        to.text("page");
        to.uint(4096);
        to.text("program");
        to.bytes(&[5; 32]);
        to.text("schema");
        to.uint(u64::from(SCHEMA));
        out
    };
    let item = five(5);
    assert_eq!(deterministic(&item).map_err(|it| it.to_string()), Ok(()));
    assert_eq!(
        Ask::decode(&item),
        Ok((
            1,
            Ask::Hello {
                program: ProgramId([5; 32]),
                pid: 9,
                arch: Arch::X86_64,
                os: Os::Linux,
                page: 4096,
                holds: None,
                running: false,
            }
        ))
    );
    assert_eq!(item, five(5), "one encoding");
    // The control.
    assert!(Ask::decode(&five(6)).is_err(), "a hello of 6 fields was read");
}

/// The hand writer's heads are blaze-cbor's shortest form, byte for byte, at each edge of each
/// head size (one byte, then 1, 2, 4 and 8 bytes after it), for a number and for a length.
/// The control: the writer's bytes are refused by the oracle once a head is one byte longer.
#[test]
fn the_writer_heads_are_these_bytes() {
    let cases: [(u64, &[u8]); 9] = [
        (0, &[0x00]),
        (23, &[0x17]),
        (24, &[0x18, 24]),
        (0xff, &[0x18, 0xff]),
        (0x100, &[0x19, 0x01, 0x00]),
        (0xffff, &[0x19, 0xff, 0xff]),
        (0x1_0000, &[0x1a, 0x00, 0x01, 0x00, 0x00]),
        (0xffff_ffff, &[0x1a, 0xff, 0xff, 0xff, 0xff]),
        (0x1_0000_0000, &[0x1b, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00]),
    ];
    for (n, want) in cases {
        let mut out = Vec::new();
        crate::wire::cbor::Writer::new(&mut out).uint(n);
        assert_eq!(out, want, "{n}");
        assert_eq!(deterministic(&out), Ok(()), "{n}");
        if let Ok(count) = usize::try_from(n) {
            let mut out = Vec::new();
            crate::wire::cbor::Writer::new(&mut out).array(count);
            assert_eq!(out[0], want[0] | 0x80, "an array of {n}: its head's first byte");
            assert_eq!(out[1..], want[1..], "an array of {n}");
        }
    }
    let mut long = Vec::new();
    crate::wire::cbor::Writer::new(&mut long).uint(23);
    drop(long.splice(0..1, [0x18, 23]));
    assert!(deterministic(&long).is_err(), "the oracle took 23 in a two-byte head");
}
