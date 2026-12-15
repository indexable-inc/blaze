//! Rust's rule: a program's `main` runs in the program's own process, which ends with its
//! status (the Reference, "Crates and source files": "the main function"; the library's
//! process.rs: "`exit` ... the exit code is passed through to the underlying OS"). The
//! parent's part is the code it hands that process: a function's slot is told once before
//! its record, every later call of it gets the same slot, a symbol with no record is refused
//! by name, never answered with another's code, and a function is built only when the program
//! first calls it (run.md D124), from a body the gate left clean.
//!
//! The lazy parent's model program: `main` calls `a` and `b`, `a` calls `leaf`. An entry is its
//! declared rows ([`ToyForm`]), its record the entry's bytes; the maker counts its calls.

use core::cell::{Cell, RefCell};
use std::collections::BTreeSet;

use blaze_cas::plain::{Liveness, Settings as StoreSettings};
use blaze_code::record::{Space, Target};
use blaze_core::FileName;
use blaze_core::sim::{Faults, Sim};
use blaze_ladder::body_ids::{BodyId, DeclaredList, EntryBuffer, Make, Read, RowKind};
use blaze_ladder::code_records::MemoryStore;
use blaze_ladder::run::special::EntryForm as LineForm;
use blaze_ladder::run::special::EntryLine;
use blaze_ladder::{Covariant, format_covariant};
use blaze_own::cap::String as CapString;
use blaze_tier::record::{self, BasicDeclares, Emitted, Reloc, RelocKind};
use bstd::io::{Io, Limits, SimWorld};
use bstd::mem::TASK_FRAME;
use bstd::test::BUDGET;

use super::{
    Alloc, BodyIds, Builder, Built, ByHash, COLD_DEPTH2_MAX_TEXT_BYTES, COLD_PREFETCH_FANOUT,
    COLD_SPEC_MAX_TEXT_BYTES, CapScratch, CapVec, CodeBuilder, CodeKey, CodeRefusal, CodeStore,
    CodeSymbol, Codes, Datum, Down, EntryError, ExecutedSym, Exit, Folder, Form, Front, Gate, Isa,
    ItemKey, Kept, Lazy, List, ListHeld, Met, Needed, Needs, NotRunnable, OptOverride, Os,
    OverflowChecks, ParentError, PgoWeights, PooledJob, PooledLookup, Publication, RecordId,
    Resolve, Resolved, Row, RunError, Runnable, Sent, Settings, Slot, SpecGroup, SpecialMade,
    SpeculatedSym, Start, StartHead, Symbol, Tally, Tier, TierName, TodayGroup, TodayRows, Up,
    VerifiedRecordBytes, WireOut, ahead_of, ahead_of_closed, cold_spec_limit, content_key, split,
    start_list, status_of, wire_out,
};
use crate::run_ids::{Checked, Missing};
use crate::start_list::Line;
use crate::store::plain_place::{Facts, config, open};

/// The certificate the tests' lists are written and replayed under (a planted one: no answer is
/// behind it).
const LISTED: start_list::Certificate = start_list::Certificate::for_tests([0x5e; 32]);

/// The head the tests' lists are written with.
fn list_head() -> StartHead {
    StartHead { line: EntryLine { form: LineForm::Unit, symbol: CodeSymbol([0x5f; 32]) }, personality: None }
}

/// Encode individual test rows under [`LISTED`].
fn listed<'a>(lines: &[Line], alloc: Alloc<'a>) -> CapScratch<'a, u8> {
    with alloc = alloc {
        let mut bytes = CapScratch::new();
        start_list::encode_lines(&LISTED, list_head(), lines, &mut bytes).expect("a small list");
        bytes
    }
}

/// The list in `bytes` read back under its own certificate: today's rows.
pub(super) fn today_rows<'b>(bytes: &'b [u8], alloc: Alloc<'_>) -> TodayRows<'b> {
    let start_list::Held::Today(rows) = start_list::read(bytes, alloc).expect("the list reads").under(&LISTED) else { panic!("the list under its own certificate is not today's") };
    rows
}

/// The groups of the list in `bytes`, under its own certificate.
fn today_groups<'b, 'a>(bytes: &'b [u8], alloc: Alloc<'a>) -> Covariant<'a, CapVec<TodayGroup<'b>>> {
    let mut out = Covariant::new(CapVec::new(), alloc);
    with alloc = alloc { out.extend_from_iter(today_rows(bytes, alloc).groups()); }
    out
}

/// This run's first answers as rows (the list it writes at exit).
pub(super) fn first_lines(needs: &Needs<'_>) -> std::vec::Vec<Line> {
    needs.first().lines().collect()
}

pub(super) fn frames(bytes: &[u8]) -> std::vec::Vec<std::string::String> {
    let mut said = std::vec::Vec::new();
    let mut at = 0;
    while let Some((item, len)) = split(&bytes[at..]).expect("a frame") {
        let (_, down) = Down::decode(item).expect("a run wire message");
        said.push(match down {
            Down::Declare { pairs } => {
                let pairs: std::vec::Vec<_> = pairs.iter().map(|it| (it.symbol.0[0], it.slot.0)).collect();
                format!("Declare {pairs:?}")
            }
            Down::Publish { slot, record, .. } => format!("Publish {} {}", slot.0, record.0[0]),
            Down::Positioned { slot, record, values, .. } => format!("Positioned {} {} {values:?}", slot.0, record.0[0]),
            Down::Failed { why, .. } => format!("Failed {why:?}"),
            Down::Personality { slot } => format!("Personality {}", slot.0),
            Down::RustArm64SehV1 { slot } => format!("RustArm64SehV1 {}", slot.0),
            Down::Native { library, words } => format!("Native {} {}", library.0[0], words.len()),
            Down::Data { data } => {
                let data: std::vec::Vec<_> = data.iter().map(|it| (it.symbol.0[0], it.record.0[0])).collect();
                format!("Data {data:?}")
            }
            Down::ThreadLocals { descriptor, ender } => format!("ThreadLocals {} {}", descriptor.0[0], ender.0[0]),
            Down::Hooks { slot, kind } => format!("Hooks {} {kind:?}", slot.0),
            Down::Promote { slot, record, inlined, .. } => format!("Promote {} {} {}", slot.0, record.0[0], inlined.len()),
            Down::Bytes { record, at, total, part } => format!("Bytes {} {at} {total} {}", record.0[0], part.len()),
            Down::SlotSig { pairs } => format!("SlotSig {}", pairs.len()),
            Down::PatchSlot { txn, binds, together } => format!("PatchSlot {} {} {together}", txn.0, binds.len()),
            Down::UpdateBlob { asset_id, bytes } => format!("UpdateBlob {asset_id} {}", bytes.len()),
        });
        at += len;
    }
    said
}

pub(super) fn need(need: Needed) -> std::vec::Vec<u8> {
    let mut out = std::vec::Vec::new();
    Up::Need { need, thread: blaze_launch::Thread(1) }.encode(7, &mut out).expect("a need encodes");
    out
}

/// A fixed table: symbol 1 has record 10, symbol 2 record 20, each declaring nothing.
struct Fixed;

impl Resolve for Fixed {
    fn resolve(&mut self, symbol: &Symbol) -> Result<Resolved<'_>, ParentError> {
        let n = symbol.0[0];
        Ok(match (n == 1 || n == 2) && symbol.0 == [n; 32] {
            true => Resolved::Record { key: CodeKey(blaze_ids::ContentId([n; 32])), record: RecordId([n * 10; 32]), declares: &[], data: &[], named: &[], sent: Sent::NONE },
            false => Resolved::Unknown,
        })
    }
}

/// Prints "run_parent: declared once, slot 0 published twice, unknown symbol Unresolved".
/// A parent that declared on every need, numbered a second slot for one symbol, or answered
/// an unknown symbol with a record fails it.
#[test]
fn a_symbol_is_declared_once_and_an_unknown_one_refused() {
    let frame = bstd::mem::Frame::with_reserve(1 << 16, bstd::mem::Tag::Other).expect("the test's frame");
    let erased = blaze_own::Erased::new(&frame);
    let alloc = erased.handle();
    let mut needs = Needs::new(alloc);
    let mut inbox = need(Needed::Symbol(Symbol([1; 32])));
    inbox.extend_from_slice(&need(Needed::Slot(Slot(0))));
    inbox.extend_from_slice(&need(Needed::Symbol(Symbol([9; 32]))));
    let half = need(Needed::Symbol(Symbol([2; 32])));
    inbox.extend_from_slice(&half[..3]);
    let mut out = wire_out(alloc);
    let taken = needs.serve(&mut Fixed, &inbox, &mut out).expect("served");
    assert_eq!(taken, inbox.len() - 3, "a frame not all here is left for the next read");
    assert_eq!(frames(&out), ["Declare [(1, 0)]", "Publish 0 10", "Publish 0 10", "Failed Unresolved"]);
    assert_eq!(status_of(Exit::Exited(3)), 3);
    assert_eq!(status_of(Exit::Signaled(9)), 137);
    println!("run_parent: declared once, slot 0 published twice, unknown symbol Unresolved");
}

#[test]
fn child_status_preserves_success_and_windows_failures() {
    assert_eq!(status_of(Exit::Exited(0)), 0);
    assert_eq!(status_of(Exit::Exited(255)), 255);
    assert_eq!(status_of(Exit::Exited(259)), 3);
    let zero_low_byte = if cfg!(windows) { 1 } else { 0 };
    assert_eq!(status_of(Exit::Exited(256)), zero_low_byte);
    assert_eq!(status_of(Exit::Exited(0xc000_0100u32.cast_signed())), zero_low_byte);
    assert_eq!(status_of(Exit::Exited(0xc000_0005u32.cast_signed())), 5);
}

/// A `Resolve` over a fixed table that counts each symbol's asks: symbol 1's record
/// declares symbols 2 and 3; symbol 2's declares 1 (a cycle); symbol 9 is unknown.
struct Counting<'a> {
    asks: Covariant<'a, CapVec<(u8, u32)>>,
    one: [Symbol; 2],
    two: [Symbol; 1],
}

impl Resolve for Counting<'_> {
    fn resolve(&mut self, symbol: &Symbol) -> Result<Resolved<'_>, ParentError> {
        let sym = symbol.0[0];
        match self.asks.iter_mut().find(|(k, _)| *k == sym) {
            Some((_, n)) => *n += 1,
            None => with alloc = self.asks.get().1 { self.asks.push((sym, 1)) },
        }
        let key = CodeKey(blaze_ids::ContentId([symbol.0[0]; 32]));
        Ok(match symbol.0[0] {
            1 => Resolved::Record { key, record: RecordId([10; 32]), declares: &self.one, data: &[], named: &[], sent: Sent::NONE },
            2 => Resolved::Record { key, record: RecordId([20; 32]), declares: &self.two, data: &[], named: &[], sent: Sent::NONE },
            3 => Resolved::Record { key, record: RecordId([30; 32]), declares: &[], data: &[], named: &[], sent: Sent::NONE },
            _ => Resolved::Unknown,
        })
    }
}

/// Asserts: (1) each symbol is resolved ONCE however many needs name it, by symbol or by
/// slot, the unknown one included; (2) a record's own slot and the slots of every symbol it
/// declares go out in one `Declare` BEFORE its `Publish`, and a symbol already declared is
/// never declared again; (3) the first-answer order is 1 then 2, each once, with its key and
/// record; (4) a start list placed ahead declares every row in one `Declare`, then publishes
/// each in order, and a need of a placed row asks the resolver nothing.
/// Prints "run_parent resolve: 1, 2 and 9 asked once each; Declare before Publish; ahead rows ask nothing".
#[test]
fn a_symbol_is_resolved_once_and_declared_before_published() {
    let frame = bstd::mem::Frame::with_reserve(1 << 16, bstd::mem::Tag::Other).expect("the test's frame");
    let erased = blaze_own::Erased::new(&frame);
    let alloc = erased.handle();
    let mut counting = Counting { asks: Covariant::new(CapVec::new(), alloc), one: [Symbol([2; 32]), Symbol([3; 32])], two: [Symbol([1; 32])] };
    let mut needs = Needs::new(alloc);
    let mut inbox = need(Needed::Symbol(Symbol([1; 32])));
    inbox.extend_from_slice(&need(Needed::Symbol(Symbol([1; 32]))));
    inbox.extend_from_slice(&need(Needed::Slot(Slot(0))));
    inbox.extend_from_slice(&need(Needed::Symbol(Symbol([9; 32]))));
    inbox.extend_from_slice(&need(Needed::Symbol(Symbol([9; 32]))));
    inbox.extend_from_slice(&need(Needed::Slot(Slot(1))));
    inbox.extend_from_slice(&need(Needed::Slot(Slot(1))));
    let mut out = wire_out(alloc);
    let taken = needs.serve(&mut counting, &inbox, &mut out).expect("served");
    assert_eq!(taken, inbox.len());
    assert_eq!(
        frames(&out),
        ["Declare [(1, 0), (2, 1), (3, 2)]", "Publish 0 10", "Publish 0 10", "Publish 0 10", "Failed Unresolved", "Failed Unresolved", "Publish 1 20", "Publish 1 20"],
        "a record's slots are told before it, once"
    );
    counting.asks.sort_unstable();
    assert_eq!(counting.asks.as_slice(), [(1, 1), (2, 1), (9, 1)], "a symbol was resolved more than once, or 3 (never needed) was resolved");
    let mut first = Covariant::new(CapVec::new(), alloc);
    with alloc = alloc { first.extend_from_iter(first_lines(&needs).iter().filter_map(Line::code).map(|row| (row.symbol.0[0], row.key.0.0[0], row.record.0[0]))); }
    assert_eq!(first.as_slice(), [(1, 1, 10), (2, 2, 20)], "the first-answer order");

    let rows = [
        Line::Code(Row { symbol: Symbol([5; 32]), key: CodeKey(blaze_ids::ContentId([5; 32])), record: RecordId([50; 32]) }),
        Line::Code(Row { symbol: Symbol([6; 32]), key: CodeKey(blaze_ids::ContentId([6; 32])), record: RecordId([60; 32]) }),
    ];
    let mut ahead = Needs::new(alloc);
    let mut none = Counting { asks: Covariant::new(CapVec::new(), alloc), one: [Symbol([2; 32]), Symbol([3; 32])], two: [Symbol([1; 32])] };
    let mut out = wire_out(alloc);
    let list = listed(&rows, alloc);
    ahead.place_ahead(&today_groups(&list, alloc), &mut out).expect("placed");
    ahead.serve(&mut none, &need(Needed::Symbol(Symbol([6; 32]))), &mut out).expect("served");
    assert_eq!(frames(&out), ["Declare [(5, 0), (6, 1)]", "Publish 0 50", "Publish 1 60", "Publish 1 60"]);
    assert!(none.asks.is_empty(), "a placed row was resolved again: {:?}", none.asks.as_slice());
    assert_eq!(first_lines(&ahead), rows, "placed rows are this run's first answers, in the list's order");
    println!("run_parent resolve: 1, 2 and 9 asked once each; Declare before Publish; ahead rows ask nothing");
}

// The lazy parent's model.

const MAIN: u128 = 0xA001;
const A: u128 = 0xA002;
const B: u128 = 0xA003;
pub(super) const LEAF: u128 = 0xA004;

/// The statics model's root: it calls `leaf` and names static `S`.
pub(super) const SHOUT: u128 = 0xA005;
/// Two statics whose values point at each other (a cycle: one batch).
pub(super) const S: u128 = 0xA0E1;
pub(super) const T: u128 = 0xA0E2;

/// The wire model's root: it calls `echo` and `shout`, and names no static.
pub(super) const HUB: u128 = 0xA008;
/// Made on demand (`hub`'s callee), the FIRST record of its run to name `S`.
pub(super) const ECHO: u128 = 0xA007;
/// A fn touching thread-local [`V`]: its entry declares `V` (its template is a row), and its
/// record names `V`'s template and the thread-local descriptor ([`toy_named`]).
const THREADY: u128 = 0xA006;
/// The thread-local `THREADY` touches.
const V: u128 = 0xA0E3;
/// The length that marks a thread-local row in a toy entry (a static's is `u32::MAX`).
const TLS_ROW: u32 = u32::MAX - 1;

/// The thread-locals each item's entry declares.
const THREAD_LOCALS: [(u128, &[u128]); 1] = [(THREADY, &[V])];

/// A fn that makes a `&dyn` of a type: its record names vtable [`W`], whose datum its entry
/// carries (code_records.rs form 6), and calls `leaf` (the vtable's method word's instance).
pub(super) const DYN: u128 = 0xA009;
/// The vtable `DYN` names.
pub(super) const W: u128 = 0xA0E4;
/// The length that marks a vtable row in a toy entry: the vtable's id, its datum the id's bytes.
const VT_ROW: u32 = u32::MAX - 2;

/// The vtables each item's entry carries.
const VTABLES: [(u128, &[u128]); 1] = [(DYN, &[W])];

/// A toy vtable's symbol: its own domain, so it is no static's or fn's.
fn vtable_of(item: u128) -> Symbol {
    let mut bytes = [0u8; 27];
    bytes[..11].copy_from_slice(b"toy vtable ");
    bytes[11..].copy_from_slice(&item.to_le_bytes());
    Symbol(blaze_blake3::hash(&bytes))
}

/// Each fn's callees.
const CALLS: [(u128, &[u128]); 9] = [(MAIN, &[A, B]), (A, &[LEAF]), (B, &[]), (LEAF, &[]), (SHOUT, &[LEAF]), (HUB, &[ECHO, SHOUT]), (ECHO, &[LEAF]), (THREADY, &[]), (DYN, &[LEAF])];

/// The statics each item's entry declares (a fn's code names them; a static's value does).
const NAMES: [(u128, &[u128]); 4] = [(SHOUT, &[S]), (S, &[T]), (T, &[S]), (ECHO, &[S])];

/// What a toy record names, the model's stand-in for a code record's `Space::Static` and
/// `Space::Tls` targets (code_records.rs `statics::each_static_named`): its static rows'
/// statics, and for a thread-local row its template and the thread-local descriptor (the
/// emitter's access sequence loads both).
fn for_each_toy_named(entry: &[u8], mut f: impl FnMut(Symbol)) {
    let mut at = 0;
    while at + 16 < entry.len() {
        let mut wide = [0u8; 16];
        wide.copy_from_slice(&entry[at..at + 16]);
        let len = u32::from_le_bytes([entry[at + 16], entry[at + 17], entry[at + 18], entry[at + 19]]);
        if len == u32::MAX {
            f(static_of(u128::from_le_bytes(wide)));
            at += 20;
            continue;
        }
        if len == TLS_ROW {
            f(tls_of(u128::from_le_bytes(wide)));
            f(Symbol(run_tls_descriptor()));
            at += 20;
            continue;
        }
        if len == VT_ROW {
            f(vtable_of(u128::from_le_bytes(wide)));
            at += 20;
            continue;
        }
        at += 20 + bstd::int::idx(len);
    }
}

/// Each vtable row of a toy entry: its id.
fn for_each_toy_vtable(entry: &[u8], mut f: impl FnMut(u128) -> Result<(), ParentError>) -> Result<(), ParentError> {
    let mut at = 0;
    while at + 16 < entry.len() {
        let mut wide = [0u8; 16];
        wide.copy_from_slice(&entry[at..at + 16]);
        let len = u32::from_le_bytes([entry[at + 16], entry[at + 17], entry[at + 18], entry[at + 19]]);
        if len == VT_ROW {
            f(u128::from_le_bytes(wide))?;
        }
        at += match len {
            u32::MAX | TLS_ROW | VT_ROW => 20,
            len => 20 + bstd::int::idx(len),
        };
    }
    Ok(())
}

/// Item `item`'s static rows in order: each the static's key and the length `u32::MAX`;
/// then its thread-local rows, each the key and [`TLS_ROW`].
fn static_rows(item: u128, mut write: impl FnMut(&[u8])) {
    for &(_, statics) in NAMES.iter().filter(|(k, _)| *k == item) {
        for s in statics.iter() {
            write(&s.to_le_bytes());
            write(&u32::MAX.to_le_bytes());
        }
    }
    for &(_, locals) in THREAD_LOCALS.iter().filter(|(k, _)| *k == item) {
        for v in locals.iter() {
            write(&v.to_le_bytes());
            write(&TLS_ROW.to_le_bytes());
        }
    }
    for &(_, tables) in VTABLES.iter().filter(|(k, _)| *k == item) {
        for w in tables.iter() {
            write(&w.to_le_bytes());
            write(&VT_ROW.to_le_bytes());
        }
    }
}

fn tls_of(item: u128) -> Symbol {
    Symbol(blaze_ladder::symbols::tls_symbol(ItemKey(item)).0)
}

pub(super) fn static_of(item: u128) -> Symbol {
    Symbol(blaze_ladder::symbols::static_symbol(ItemKey(item)).0)
}

/// A fn's instance name with no arguments: its key and a count of 0 (symbols.rs).
fn name_of(item: u128) -> [u8; 20] {
    let mut name = [0u8; 20];
    name[..16].copy_from_slice(&item.to_le_bytes());
    name
}

pub(super) fn symbol_of(item: u128) -> Symbol {
    Symbol(blaze_ladder::symbols::fn_symbol_of_name(&name_of(item)).0)
}

/// The model's personality routine: named before anything is published, never called (the
/// model never throws), so no fn of [`CALLS`].
const PERSONALITY: u128 = 0xA00F;

/// The run's roots: `main` alone, called directly; the model is built to unwind, so its head
/// names [`PERSONALITY`].
pub(super) struct ToyStart {
    root: u128,
    main: [u8; 20],
}

impl Start for ToyStart {
    fn head(&self) -> StartHead {
        StartHead { line: EntryLine { form: LineForm::Unit, symbol: CodeSymbol(symbol_of(self.root).0) }, personality: Some(GuestPersonality::Routine(CodeSymbol(symbol_of(PERSONALITY).0))) }
    }

    fn root_count(&self) -> usize {
        1
    }

    fn root_row(&self, _i: usize) -> (ItemKey, &[u8]) {
        (ItemKey(self.root), &self.main)
    }

    fn maker_entry(&self) -> Option<ItemKey> {
        Some(ItemKey(self.root))
    }

    fn special(&self, _symbol: &CodeSymbol, _builder: &Builder, _store: &mut dyn CodeStore, _alloc: Alloc<'_>) -> Result<Option<SpecialMade>, ParentError> {
        Ok(None)
    }
}

/// Every fn a workspace body, with a BodyCheck record that read one fact; `clean` is what the
/// gate left.
pub(super) struct ToyIds {
    reads: [Read; 1],
    clean: bool,
}

const FACT: [u8; 32] = [0xfa; 32];
const DIGEST: [u8; 32] = [0xd1; 32];

impl BodyIds for ToyIds {
    fn body_check(&self, item: ItemKey) -> Option<BodyId<'_>> {
        (CALLS.iter().any(|(f, _)| *f == item.0) || NAMES.iter().any(|(k, _)| *k == item.0) || item.0 == V).then(|| BodyId { key: blaze_ids::ContentId::of("run parent test body", &item.0.to_le_bytes()), reads: &self.reads })
    }

    fn today(&self, fact: &[u8; 32]) -> Option<[u8; 32]> {
        (*fact == FACT).then_some(DIGEST)
    }

    fn crate_fact(&self, _item: ItemKey) -> Option<Read> {
        Some(Read { fact: FACT, digest: DIGEST })
    }
}

/// Every fn a workspace body with a row: clean, or with no record, through the one gate
/// (run_ids.rs `Checked::runs`).
impl Gate for ToyIds {
    fn runnable(&self, item: ItemKey) -> Result<Runnable, NotRunnable> {
        match self.clean {
            true => Checked::Clean,
            false => Checked::Absent(Missing::NoRecord),
        }
        .runs(item)
    }
}

/// The maker: an entry is its declared rows, per row the tabled fn (16), the name's length
/// (4) and the name.
pub(super) struct ToyMaker<'t> {
    calls: &'t Cell<usize>,
    /// Whether the bodies have typed records (engine_body_record.rs): a clean front's do; a
    /// make of a body without one is the typed gap, as the run's reader answers it.
    typed: bool,
}

/// The run's reader's answer for a body with no typed record (engine_body_record.rs
/// `StoreTyped`), as the maker hands it up.
fn no_typed_record(key: ItemKey) -> RunError {
    use blaze_ladder::front2::program::Front2Refusal;
    use blaze_ladder::front2::program::lazy::LazyRefusal;
    use blaze_ladder::front2::program::lazy::typed::TypedGap;
    RunError::Front2(Front2Refusal::Lazy(LazyRefusal::Typed { function: Box::from("a toy body"), gap: TypedGap::NoRecord { key } }))
}

impl Make for ToyMaker<'_> {
    type Error = RunError;
    /// As the run's maker: handed the gate's proof (run_parent.rs `Front::Maker`).
    type Grant = crate::code_pool::PoolGrant<Runnable>;

    fn make(&mut self, _grant: &Self::Grant, tabled: ItemKey, _name: &[u8], entry: &mut EntryBuffer<'_>) -> Result<(), RunError> {
        self.calls.set(self.calls.get() + 1);
        if !self.typed {
            return Err(no_typed_record(tabled));
        }
        with alloc = entry.get().1 {
            let (_, callees) = CALLS.iter().find(|(f, _)| *f == tabled.0).ok_or(RunError::OneBody { key: tabled, why: "no such fn in the model" })?;
            for &callee in callees.iter() {
                let name = name_of(callee);
                entry.extend_from_slice(&callee.to_le_bytes());
                entry.extend_from_slice(&u32::try_from(name.len()).expect("fixture length").to_le_bytes());
                entry.extend_from_slice(&name);
            }
            static_rows(tabled.0, |bytes| entry.extend_from_slice(bytes));
            // The entry's own mark, so two leaves' records differ.
            entry.extend_from_slice(&tabled.0.to_le_bytes());
        }
        Ok(())
    }

    /// A static's entry: its static rows and its mark (counted with the instances' makes).
    fn make_static(&mut self, _grant: &Self::Grant, item: ItemKey, entry: &mut EntryBuffer<'_>) -> Result<(), RunError> {
        self.calls.set(self.calls.get() + 1);
        with alloc = entry.get().1 {
            static_rows(item.0, |bytes| entry.extend_from_slice(bytes));
            entry.extend_from_slice(&item.0.to_le_bytes());
        }
        Ok(())
    }

    /// A thread-local's template entry: its mark alone (counted with the others).
    fn make_thread_local(&mut self, _grant: &Self::Grant, item: ItemKey, entry: &mut EntryBuffer<'_>) -> Result<(), RunError> {
        self.calls.set(self.calls.get() + 1);
        with alloc = entry.get().1 {
            entry.extend_from_slice(&item.0.to_le_bytes());
        }
        Ok(())
    }
}

struct ToyForm;

impl Form for ToyForm {
    fn declared(&self, entry: &[u8], out: &mut DeclaredList<'_>) -> Result<(), EntryError> {
        if entry.starts_with(&record::MAGIC) {
            return crate::run_bytes::RawRecordForm.declared(entry, out);
        }
        // The rows, then the 16-byte mark.
        let mut at = 0;
        while at + 16 < entry.len() {
            let mut wide = [0u8; 16];
            wide.copy_from_slice(&entry[at..at + 16]);
            let len = u32::from_le_bytes([entry[at + 16], entry[at + 17], entry[at + 18], entry[at + 19]]);
            // A static row: its key, the length `u32::MAX`, no name.
            if len == u32::MAX {
                out.push_static(ItemKey(u128::from_le_bytes(wide)));
                at += 20;
                continue;
            }
            if len == TLS_ROW {
                out.push_thread_local(ItemKey(u128::from_le_bytes(wide)));
                at += 20;
                continue;
            }
            // A vtable is carried, not declared (its datum rides in the entry).
            if len == VT_ROW {
                at += 20;
                continue;
            }
            let len = bstd::int::idx(len);
            out.push(ItemKey(u128::from_le_bytes(wide)), &entry[at + 20..at + 20 + len]);
            at += 20 + len;
        }
        Ok(())
    }
}

/// The model's front end: what was made of it is counted.
pub(super) struct ToyFront<'t> {
    pub(super) calls: &'t Cell<usize>,
    pub(super) starts: &'t Cell<usize>,
    pub(super) clean: bool,
    /// The fn the run starts at: `MAIN`, or `SHOUT` for the statics model.
    pub(super) root: u128,
}

impl Publication for ToyFront<'_> {
    fn for_publication(&mut self, symbol: [u8; 32], record: &[u8], no_personality: bool, _values: &mut Covariant<'_, CapVec<u8>>) -> Result<bool, ParentError> {
        if !no_personality {
            return Ok(false);
        }
        let view = blaze_tier::record::read(record).map_err(|why| ParentError::Decode { symbol, why })?;
        Ok(view.unwind().map_err(|why| ParentError::Unwind { symbol, why })?.lands())
    }
}

impl<'t> Front for ToyFront<'t> {
    type Start = ToyStart;
    type Ids = ToyIds;
    type Maker = ToyMaker<'t>;

    fn start(&mut self) -> Result<ToyStart, ParentError> {
        self.starts.set(self.starts.get() + 1);
        Ok(ToyStart { root: self.root, main: name_of(self.root) })
    }

    fn ids(&mut self) -> Result<ToyIds, ParentError> {
        Ok(ToyIds { reads: [Read { fact: FACT, digest: DIGEST }], clean: self.clean })
    }

    fn maker(&mut self, _start: &ToyStart, _ids: &ToyIds) -> Result<ToyMaker<'t>, ParentError> {
        // A body that is not clean has no typed record (the Bodies stage puts one per clean body).
        Ok(ToyMaker { calls: self.calls, typed: self.clean })
    }

    fn form(&self) -> &dyn Form {
        &ToyForm
    }

    fn record_of<'e>(&self, entry: &'e [u8]) -> Result<&'e [u8], EntryError> {
        Ok(entry)
    }

    fn statics_named(&self, entry: &[u8], out: &mut Covariant<'_, CapVec<Symbol>>) -> Result<(), EntryError> {
        for_each_toy_named(entry, |sym| with alloc = out.get().1 { out.push(sym) });
        Ok(())
    }

    /// A toy vtable's datum is its id's bytes.
    fn each_vtable(&self, _symbol: [u8; 32], entry: &[u8], each: &mut dyn FnMut(Symbol, &[u8]) -> Result<(), ParentError>) -> Result<(), ParentError> {
        for_each_toy_vtable(entry, |w| each(vtable_of(w), &w.to_le_bytes()))
    }
}

/// The records folder: the ids filed, and each record's bytes (the wire checker reads what a
/// published record names).
#[derive(Default)]
pub(super) struct ToyFolder {
    pub(super) held: BTreeSet<[u8; 32]>,
    bytes: std::collections::BTreeMap<[u8; 32], std::vec::Vec<u8>>,
}

/// The files control's model: a record is held once filed, as a file is.
impl Folder for &mut ToyFolder {
    fn begin(&mut self) {}

    fn file(&mut self, record: &[u8]) -> Result<RecordId, ParentError> {
        let id = blaze_blake3::hash(record);
        self.held.insert(id);
        self.bytes.insert(id, record.to_vec());
        Ok(RecordId(id))
    }

    fn kept(&mut self, _record: RecordId, _kept: Kept, _store: &mut dyn CodeStore) -> Result<(), ParentError> {
        Ok(())
    }

    fn ahead<F: Front>(&mut self, _symbol: Symbol, record: &RecordId, _code: Option<CodeKey>, _front: &F, _store: &dyn CodeStore) -> Result<bool, ParentError> {
        Ok(self.held.contains(&record.0))
    }

    fn take(&mut self) -> Sent<'_> {
        Sent::NONE
    }

    fn read<F: Front>(&self, record: &RecordId, _front: &F, _store: &dyn CodeStore, into: &mut bstd::mem::Bytes<'_>) -> Result<(), ParentError> {
        let Some(bytes) = self.bytes.get(&record.0) else {
            return Err(ParentError::Sent { record: record.0, why: crate::run_bytes::SentWhy::NotKept });
        };
        into.try_extend(bytes).map_err(|_| ParentError::Sent { record: record.0, why: crate::run_bytes::SentWhy::NoRoom { len: bytes.len() } })
    }
}

pub(super) fn builder() -> Builder {
    Builder {
        isa: Isa { arch: blaze_emit::Arch::Arm64, os: Os::MacOs, lse: true },
        tier: TierName::Reference,
        settings: Settings::baseline(OverflowChecks::On, blaze_ladder::run::Panic::Unwind),
        toolchain: blaze_toolchain::PINNED,
        producer: blaze_ids::producer::Producers::for_tests(b"run parent test builder").get::<CodeBuilder>(),
        edition: edition::PackageEdition::of_manifest("2024").expect("2024 is an edition"),
    }
}

fn symbols(declares: &[Symbol]) -> std::vec::Vec<Symbol> {
    declares.to_vec()
}

/// Asserts: (1) the first run's resolve of `main` makes ONE instance (the maker called once),
/// files its record, and declares `a` and `b` without making them; (2) a second run over the
/// same store finds `main`'s entry and makes nothing; (3) the closing line counts each. A
/// parent that walked ahead (made `a`, `b` or `leaf` before they are asked) fails (1); one that
/// keyed nothing fails (2).
/// Prints "lazy parent: first run made 1 of 4 reached-or-declared, second run found 1 made 0".
#[test]
fn the_entry_makes_one_instance_and_a_second_run_makes_none() {
    let io = Io::simulated(SimWorld::new(3, Limits::USUAL));
    let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
    let frame = bstd::mem::Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("the test's frame");
    let erased = blaze_own::Erased::new(&frame);
    let alloc = erased.handle();
    let mut store = MemoryStore::new_in(alloc);
    let mut folder = ToyFolder::default();
    let (calls, starts) = (Cell::new(0), Cell::new(0));

    let mut lazy = Lazy::new(&cx, ToyFront { calls: &calls, starts: &starts, clean: true, root: MAIN }, &mut folder, &mut store, builder(), alloc);
    assert!(lazy.is_cold(), "the front end was made before any need");
    let (record, declares) = match lazy.resolve(&symbol_of(MAIN)).expect("main resolves") {
        Resolved::Record { record, declares, .. } => (record, symbols(declares)),
        Resolved::Unknown => panic!("main is unknown"),
        Resolved::Waiting => panic!("main waited for its code under `Codes::Serial`"),
    };
    assert_eq!(declares, [symbol_of(A), symbol_of(B)], "main's record declares a and b, in its entry's order");
    assert_eq!(calls.get(), 1, "the maker made more than main: the walk went ahead of what was asked");
    let first = lazy.tally();
    assert_eq!(first, Tally { reached: 1, found: 0, made: 1, unkeyed: 0, ..Tally::default() });
    drop(lazy);
    assert!(folder.held.contains(&record.0), "main's record was published without its file");
    assert_eq!(store.puts, 1, "main's entry was not put, or another was");

    let mut again = Lazy::new(&cx, ToyFront { calls: &calls, starts: &starts, clean: true, root: MAIN }, &mut folder, &mut store, builder(), alloc);
    let second = match again.resolve(&symbol_of(MAIN)).expect("main resolves") {
        Resolved::Record { record: same, declares, .. } => {
            assert_eq!(same, record, "the found record is another than the made one");
            assert_eq!(symbols(declares), [symbol_of(A), symbol_of(B)]);
            again.tally()
        }
        Resolved::Unknown => panic!("main is unknown on the second run"),
        Resolved::Waiting => panic!("main waited for its code under `Codes::Serial`"),
    };
    assert_eq!(second, Tally { reached: 1, found: 1, made: 0, unkeyed: 0, ..Tally::default() });
    assert_eq!(calls.get(), 1, "the second run made an instance its store holds");
    println!("lazy parent: first run {first}; second run {second}");
}

/// Asserts: a workspace body whose check is `Absent` today is refused by name
/// (`NotChecked` naming `main`) and the maker is never called; an unknown symbol is `Unknown`.
/// A parent that built an unchecked body, or answered an unknown symbol with a record, fails it.
/// Prints "lazy parent: an unchecked body refused by name, an unknown symbol Unknown".
#[test]
fn an_absent_workspace_body_is_refused_and_an_unknown_symbol_is_unknown() {
    let io = Io::simulated(SimWorld::new(3, Limits::USUAL));
    let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
    let frame = bstd::mem::Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("the test's frame");
    let erased = blaze_own::Erased::new(&frame);
    let alloc = erased.handle();
    let mut store = MemoryStore::new_in(alloc);
    let mut folder = ToyFolder::default();
    let (calls, starts) = (Cell::new(0), Cell::new(0));
    let mut lazy = Lazy::new(&cx, ToyFront { calls: &calls, starts: &starts, clean: false, root: MAIN }, &mut folder, &mut store, builder(), alloc);
    match lazy.resolve(&symbol_of(MAIN)) {
        Err(ParentError::NotChecked { function, path: None, symbol, why }) => {
            assert_eq!((function, symbol, why), (ItemKey(MAIN), symbol_of(MAIN).0, NotRunnable::Checked(Checked::Absent(Missing::NoRecord))));
        }
        other => panic!("an unchecked body was answered: {other:?}"),
    }
    assert_eq!(calls.get(), 0, "an unchecked body was built");
    drop(lazy);
    // Unknown only once the walk from the roots has stepped every row and no record declares it.
    let mut clean = Lazy::new(&cx, ToyFront { calls: &calls, starts: &starts, clean: true, root: MAIN }, &mut folder, &mut store, builder(), alloc);
    match clean.resolve(&Symbol([9; 32])) {
        Ok(Resolved::Unknown) => {}
        other => panic!("an unknown symbol was answered with a record: {other:?}"),
    }
    assert_eq!(calls.get(), 4, "the walk from the roots did not step every row before answering Unknown");
    println!("lazy parent: an unchecked body refused by name, an unknown symbol Unknown");
}

/// Asserts THE ORDER (D163 part 2): a body with no typed record (one that is not clean: the
/// Bodies stage puts a record per clean body only, engine_bodies.rs) is refused by the run GATE
/// (`NotChecked`, run_ids.rs `RunIds::runnable`) before the maker, which reads the typed
/// records, is ever asked: the user meets the check's verdict, never the reader's
/// `TypedGap::NoRecord`. Control: the same maker asked past the gate answers the typed gap, so a
/// parent that made before it gated fails on the error's kind, not only on the count.
/// Prints "lazy parent: a body with no typed record is refused by the gate before the reader".
#[test]
fn a_body_with_no_typed_record_is_refused_by_the_gate_first() {
    let io = Io::simulated(SimWorld::new(3, Limits::USUAL));
    let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
    let frame = bstd::mem::Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("the test's frame");
    let erased = blaze_own::Erased::new(&frame);
    let alloc = erased.handle();
    let mut store = MemoryStore::new_in(alloc);
    let mut folder = ToyFolder::default();
    let (calls, starts) = (Cell::new(0), Cell::new(0));
    let mut lazy = Lazy::new(&cx, ToyFront { calls: &calls, starts: &starts, clean: false, root: MAIN }, &mut folder, &mut store, builder(), alloc);
    match lazy.resolve(&symbol_of(MAIN)) {
        Err(ParentError::NotChecked { function, why, .. }) => assert_eq!((function, why), (ItemKey(MAIN), NotRunnable::Checked(Checked::Absent(Missing::NoRecord)))),
        other => panic!("a body with no typed record was not refused by the gate: {other:?}"),
    }
    assert_eq!(calls.get(), 0, "the maker (the typed records' reader) was asked before the gate");
    drop(lazy);

    // Control: past the gate, the maker of a body with no typed record answers the gap.
    let grant = crate::code_pool::PoolGrant::for_tests(Checked::Clean.runs(ItemKey(MAIN)).expect("a clean body is runnable"));
    let mut entry = EntryBuffer::new(CapVec::new(), alloc);
    let mut maker = ToyMaker { calls: &calls, typed: false };
    match maker.make(&grant, ItemKey(MAIN), &name_of(MAIN), &mut entry) {
        Err(RunError::Front2(blaze_ladder::front2::program::Front2Refusal::Lazy(blaze_ladder::front2::program::lazy::LazyRefusal::Typed { gap: blaze_ladder::front2::program::lazy::typed::TypedGap::NoRecord { key }, .. }))) => assert_eq!(key, ItemKey(MAIN)),
        other => panic!("control: the maker past the gate did not answer the typed gap: {other:?}"),
    }
    println!("lazy parent: a body with no typed record is refused by the gate before the reader");
}

/// Asserts (UNWIND.md 3.3, piece P3): with no start list the head comes from the roots, and the
/// personality routine is named before anything else is written: its slot's `Declare`, then
/// `Personality` naming that slot, then `main`'s answer under the next slot. Control: a head
/// naming no routine (built `panic = "abort"`) writes nothing.
/// Prints "lazy parent: the personality named before the first publish; none for abort".
#[test]
fn the_personality_is_named_before_the_first_publish() {
    let io = Io::simulated(SimWorld::new(3, Limits::USUAL));
    let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
    let frame = bstd::mem::Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("the test's frame");
    let erased = blaze_own::Erased::new(&frame);
    let alloc = erased.handle();
    let mut store = MemoryStore::new_in(alloc);
    let mut folder = ToyFolder::default();
    let (calls, starts) = (Cell::new(0), Cell::new(0));
    let mut lazy = Lazy::new(&cx, ToyFront { calls: &calls, starts: &starts, clean: true, root: MAIN }, &mut folder, &mut store, builder(), alloc);
    let mut needs = Needs::new(alloc);
    let mut kept = with alloc = alloc { CapScratch::new() };
    let mut out = wire_out(alloc);
    let head = ahead_of(None, &mut lazy, &mut needs, &mut kept, &mut out).expect("the roots");
    assert_eq!(head.personality, Some(GuestPersonality::Routine(CodeSymbol(symbol_of(PERSONALITY).0))), "the roots' head names no routine");
    needs.serve(&mut lazy, &need(Needed::Symbol(symbol_of(MAIN))), &mut out).expect("served");
    let said = frames(&out);
    assert_eq!(said[..2], [format!("Declare [({}, 0)]", symbol_of(PERSONALITY).0[0]), "Personality 0".to_owned()], "the personality was not named first: {said:?}");
    let published = said.iter().position(|frame| frame.starts_with("Publish")).expect("main was published");
    assert!(published > 1, "a record was published before the personality was named: {said:?}");
    assert!(said[published].starts_with("Publish 1 "), "main was not published under the slot after the routine's: {said:?}");
    let mut windows = Needs::new(alloc);
    let mut windows_out = wire_out(alloc);
    let guest = GuestPersonality::RustArm64SehV1(CodeSymbol(symbol_of(PERSONALITY).0));
    windows.name_personality(Some(guest), &mut windows_out).expect("named ARM64 personality");
    assert_eq!(frames(&windows_out), [said[0].clone(), "RustArm64SehV1 0".to_owned()]);
    let mut abort = Needs::new(alloc);
    let mut nothing = wire_out(alloc);
    abort.name_personality(None, &mut nothing).expect("nothing to name");
    assert!(nothing.is_empty(), "a program built to abort was told a personality: {:?}", frames(&nothing));
    println!("lazy parent: the personality named before the first publish; none for abort");
}

/// Asserts: (1) a start list under today's certificate gives the entry line and places its
/// rows with NO front end made (the roots never asked for, the `Option` still `None`), and a
/// need of a placed row asks nothing; (2) a row whose record's file is gone is not placed, and
/// its need is resolved like a first call (the control: without the file check it would be
/// published from a missing file); (3) a callee of a placed record is reached by stepping the
/// placed row (found, not made) and made alone.
/// Prints "lazy parent: today's list placed cold; a row without its file resolved; a placed row's callee made alone".
#[test]
fn a_list_under_todays_certificate_starts_cold() {
    let io = Io::simulated(SimWorld::new(3, Limits::USUAL));
    let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
    let frame = bstd::mem::Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("the test's frame");
    let erased = blaze_own::Erased::new(&frame);
    let alloc = erased.handle();
    let mut store = MemoryStore::new_in(alloc);
    let mut folder = ToyFolder::default();
    let (calls, starts) = (Cell::new(0), Cell::new(0));
    // A first run: main resolved, its row the list's.
    let mut first = Lazy::new(&cx, ToyFront { calls: &calls, starts: &starts, clean: true, root: MAIN }, &mut folder, &mut store, builder(), alloc);
    let line = first.head().expect("the roots");
    let mut needs = Needs::new(alloc);
    let mut out = wire_out(alloc);
    needs.serve(&mut first, &need(Needed::Symbol(symbol_of(MAIN))), &mut out).expect("served");
    drop(first);
    let mut rows = first_lines(&needs);
    // A row whose file is gone: b, with a record never filed.
    let gone = Row { symbol: symbol_of(B), key: CodeKey(blaze_ids::ContentId([0xb; 32])), record: RecordId([0xee; 32]) };
    rows.push(Line::Code(gone));
    let mut bytes = with alloc = alloc { CapScratch::new() };
    with alloc = alloc { start_list::encode_lines(&LISTED, line, &rows, &mut bytes) }.expect("two rows");
    let start_list::Held::Today(placed) = start_list::read(bytes.as_slice(), alloc).expect("a list").under(&LISTED) else { panic!("today's list read as another's") };

    starts.set(0);
    calls.set(0);
    let mut lazy = Lazy::new(&cx, ToyFront { calls: &calls, starts: &starts, clean: true, root: MAIN }, &mut folder, &mut store, builder(), alloc);
    let mut needs = Needs::new(alloc);
    let mut kept = with alloc = alloc { CapScratch::new() };
    let mut out = wire_out(alloc);
    let entry = ahead_of(Some(placed), &mut lazy, &mut needs, &mut kept, &mut out).expect("placed");
    assert_eq!(entry, line, "the list's head is not the one written");
    let mut kept_lines = Covariant::new(CapVec::new(), alloc);
    with alloc = alloc { kept_lines.extend_from_iter(kept.iter().flat_map(|group| group.view().lines())); }
    assert_eq!(kept_lines.as_slice(), &rows[..1], "a row whose record's file is gone was placed");
    // The routine named from the list's head, first: its slot declared, then `Personality`,
    // before the placed row's `Publish`.
    let said = frames(&out);
    assert_eq!(said[..2], [format!("Declare [({}, 0)]", symbol_of(PERSONALITY).0[0]), "Personality 0".to_owned()], "the personality was not named first: {said:?}");
    assert!(said[2..].iter().any(|frame| frame.starts_with("Publish")), "the placed row was not published: {said:?}");
    needs.serve(&mut lazy, &need(Needed::Symbol(symbol_of(MAIN))), &mut out).expect("served");
    assert!(lazy.is_cold(), "a list under today's certificate made the front end");
    assert_eq!(starts.get(), 0);

    // b's file is gone: resolved like a first call.
    needs.serve(&mut lazy, &need(Needed::Symbol(symbol_of(B))), &mut out).expect("served");
    assert!(!lazy.is_cold(), "a row without its file was answered from the list");
    assert_eq!(calls.get(), 1, "b was not made alone (main is found by stepping its placed row)");
    // a, a callee of placed main: made alone.
    needs.serve(&mut lazy, &need(Needed::Symbol(symbol_of(A))), &mut out).expect("served");
    assert_eq!(calls.get(), 2, "a was not made, or leaf was made before it was asked");
    assert_eq!(lazy.tally(), Tally { reached: 3, found: 1, made: 2, unkeyed: 0, need_rpcs: 3, ..Tally::default() });
    println!("lazy parent: today's list placed cold; a row without its file resolved; a placed row's callee made alone");
}

/// Asserts (answer (c)): a callee no placed row leads to (`leaf`, asked first, as when the start
/// list's cap broke the chain) is reached by walking forward from the roots (main, then a, which
/// declares it), not answered `Unknown`; each row stepped ahead is served once at its own first
/// call from what its step made (no second make), a third ask of it is `ResolvedTwice`, and a
/// row the walk did not step (b) is made at its call. A parent that answered leaf `Unknown`, or
/// refused a stepped-ahead row as resolved twice, fails it.
/// Prints "lazy parent: an unreached callee walked to from the roots; rows stepped ahead served once".
#[test]
fn an_unreached_callee_is_walked_to_from_the_roots() {
    let io = Io::simulated(SimWorld::new(3, Limits::USUAL));
    let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
    let frame = bstd::mem::Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("the test's frame");
    let erased = blaze_own::Erased::new(&frame);
    let alloc = erased.handle();
    let mut store = MemoryStore::new_in(alloc);
    let mut folder = ToyFolder::default();
    let (calls, starts) = (Cell::new(0), Cell::new(0));
    let mut lazy = Lazy::new(&cx, ToyFront { calls: &calls, starts: &starts, clean: true, root: MAIN }, &mut folder, &mut store, builder(), alloc);
    match lazy.resolve(&symbol_of(LEAF)).expect("leaf resolves") {
        Resolved::Record { declares, .. } => assert!(declares.is_empty(), "leaf declares nothing"),
        Resolved::Unknown => panic!("an unreached callee was answered Unknown"),
        Resolved::Waiting => panic!("leaf waited for its code under `Codes::Serial`"),
    }
    assert_eq!(calls.get(), 3, "main and a are stepped to reach leaf, then leaf is made");
    match lazy.resolve(&symbol_of(A)).expect("a, stepped ahead, is served") {
        Resolved::Record { declares, .. } => assert_eq!(symbols(declares), [symbol_of(LEAF)]),
        Resolved::Unknown => panic!("a is unknown"),
        Resolved::Waiting => panic!("a waited for its code under `Codes::Serial`"),
    }
    match lazy.resolve(&symbol_of(MAIN)).expect("main, stepped ahead, is served") {
        Resolved::Record { declares, .. } => assert_eq!(symbols(declares), [symbol_of(A), symbol_of(B)]),
        Resolved::Unknown => panic!("main is unknown"),
        Resolved::Waiting => panic!("main waited for its code under `Codes::Serial`"),
    }
    assert_eq!(calls.get(), 3, "a row stepped ahead was made again at its call");
    match lazy.resolve(&symbol_of(A)) {
        Err(ParentError::ResolvedTwice { .. }) => {}
        other => panic!("a served row was served again: {other:?}"),
    }
    match lazy.resolve(&symbol_of(B)) {
        Ok(Resolved::Record { .. }) => {}
        other => panic!("b, never stepped, is made at its call: {other:?}"),
    }
    assert_eq!(calls.get(), 4);
    assert_eq!(lazy.tally(), Tally { reached: 4, found: 0, made: 4, unkeyed: 0, ..Tally::default() });
    println!("lazy parent: an unreached callee walked to from the roots; rows stepped ahead served once");
}

/// Asserts (run.md, "Statics in the run"): a record that names static `S`, whose value points
/// at `T`, whose value points back at `S`, is answered with BOTH statics' data, each made once
/// and filed, `S` first, never as declared slots; the cycle is one batch and neither is sent
/// again (`leaf`, asked later, brings none); a static's symbol is no need (`Unknown`). On the
/// wire the order is `Declare`, `Data`, `Publish`, and the record that brought data is a
/// start-list group, its data before its row (start_list.rs version 4). A second run over the same store finds all three and makes nothing.
/// Controls: a parent that sent a static per record, or as a slot, or after the `Publish`, fails.
/// Prints "lazy parent: statics told once with the first record, Declare Data Publish; second run found 3".
#[test]
fn a_records_statics_are_told_once_before_its_publish() {
    let io = Io::simulated(SimWorld::new(3, Limits::USUAL));
    let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
    let frame = bstd::mem::Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("the test's frame");
    let erased = blaze_own::Erased::new(&frame);
    let alloc = erased.handle();
    let mut store = MemoryStore::new_in(alloc);
    let mut folder = ToyFolder::default();
    let (calls, starts) = (Cell::new(0), Cell::new(0));

    let mut lazy = Lazy::new(&cx, ToyFront { calls: &calls, starts: &starts, clean: true, root: SHOUT }, &mut folder, &mut store, builder(), alloc);
    let (declares, data) = match lazy.resolve(&symbol_of(SHOUT)).expect("shout resolves") {
        Resolved::Record { declares, data, .. } => (symbols(declares), data.to_vec()),
        Resolved::Unknown => panic!("shout is unknown"),
        Resolved::Waiting => panic!("shout waited for its code under `Codes::Serial`"),
    };
    assert_eq!(declares, [symbol_of(LEAF)], "a static was declared as a slot");
    let mut told = Covariant::new(CapVec::new(), alloc);
    with alloc = alloc { told.extend_from_iter(data.iter().map(|d| d.symbol)); }
    assert_eq!(told.as_slice(), [static_of(S), static_of(T)], "the record's statics, its own first, the cycle once");
    assert_eq!(calls.get(), 3, "shout, S and T each made once");
    assert_eq!(lazy.tally(), Tally { reached: 3, found: 0, made: 3, unkeyed: 0, ..Tally::default() });
    match lazy.resolve(&static_of(S)) {
        Ok(Resolved::Unknown) => {}
        other => panic!("a static's symbol was answered as a need: {other:?}"),
    }
    match lazy.resolve(&symbol_of(LEAF)).expect("leaf resolves") {
        Resolved::Record { data, .. } => assert!(data.is_empty(), "a static told already was sent again"),
        Resolved::Unknown => panic!("leaf is unknown"),
        Resolved::Waiting => panic!("leaf waited for its code under `Codes::Serial`"),
    }
    drop(lazy);
    for d in data.iter() {
        assert!(folder.held.contains(&d.record.0), "a static's datum was told without its file");
    }

    let mut again = Lazy::new(&cx, ToyFront { calls: &calls, starts: &starts, clean: true, root: SHOUT }, &mut folder, &mut store, builder(), alloc);
    let mut needs = Needs::new(alloc);
    let mut out = wire_out(alloc);
    needs.serve(&mut again, &need(Needed::Symbol(symbol_of(SHOUT))), &mut out).expect("served");
    let said = frames(&out);
    let mut kinds = Covariant::new(CapVec::new(), alloc);
    with alloc = alloc { kinds.extend_from_iter(said.iter().map(|frame| frame.split(' ').next().unwrap_or(""))); }
    assert_eq!(kinds.as_slice(), ["Declare", "Data", "Publish"], "{said:?}");
    let datum = |s: u128| data.iter().find(|d| d.symbol == static_of(s)).map(|d| (d.symbol.0[0], d.record.0[0])).expect("told");
    assert_eq!(said[1], format!("Data {:?}", [datum(S), datum(T)]), "the found data are the made data");
    let mut codes = Covariant::new(CapVec::new(), alloc);
    with alloc = alloc { codes.extend_from_iter(first_lines(&needs).iter().filter_map(Line::code).map(|row| row.symbol)); }
    let mut kept = Covariant::new(CapVec::new(), alloc);
    with alloc = alloc {
        kept.extend_from_iter(first_lines(&needs).iter().filter_map(|line| match line {
            Line::Datum(datum) => Some(datum.symbol),
            Line::Code(_) | Line::Named(_) | Line::Values(_) => None,
        }));
    }
    assert_eq!((codes.as_slice(), kept.as_slice()), (&[symbol_of(SHOUT)][..], &[static_of(S), static_of(T)][..]), "the record that brought data is not a start-list group with its data before it");
    assert_eq!(again.tally(), Tally { reached: 3, found: 3, made: 0, unkeyed: 0, need_rpcs: 1, ..Tally::default() });
    assert_eq!(calls.get(), 4, "the second run made a static or an instance its store holds");
    println!("lazy parent: statics told once with the first record, Declare Data Publish; second run found {}", again.tally().found);
}

/// Symbols 1 and 2 each name static 0x51; 1 is answered first and brings its datum, 2 brings
/// none (sent already); 3 names no static; 4 names static 0x77, which nothing sends.
struct TwoNamers {
    told: [Datum; 1],
    s: [Symbol; 1],
    rogue: [Symbol; 1],
}

impl Resolve for TwoNamers {
    fn resolve(&mut self, symbol: &Symbol) -> Result<Resolved<'_>, ParentError> {
        let n = symbol.0[0];
        let key = CodeKey(blaze_ids::ContentId([n; 32]));
        let record = RecordId([n * 10; 32]);
        Ok(match n {
            1 => Resolved::Record { key, record, declares: &[], data: &self.told, named: &self.s, sent: Sent::NONE },
            2 => Resolved::Record { key, record, declares: &[], data: &[], named: &self.s, sent: Sent::NONE },
            3 => Resolved::Record { key, record, declares: &[], data: &[], named: &[], sent: Sent::NONE },
            4 => Resolved::Record { key, record, declares: &[], data: &[], named: &self.rogue, sent: Sent::NONE },
            _ => Resolved::Unknown,
        })
    }
}

/// Asserts (run.md, "Statics in the run"; start_list.rs version 4): (1) every first answer is
/// a start-list group in order, a record naming a static an EARLIER answer sent included: the
/// datum once, in its first namer's group, before that namer's row; the later namer's group
/// names it and carries no datum; `Data` precedes the first namer's `Publish`. (2) A record
/// naming a static nothing sent is refused by name (`StaticUnsent`) and NO `Publish` of it is
/// written: `Needs::publish` is the one writer. CONTROLS: record a group's datum from `data`
/// rather than the batch sent, and symbol 2's group holds the datum again, failing (1);
/// publish without checking `named` and a `Publish` of record 40 follows, failing (2).
/// Prints "run_parent: a record naming a static sent before is a group after the datum's; one never sent is refused".
#[test]
fn a_record_naming_a_static_told_before_is_a_group_after_its_datum() {
    let frame = bstd::mem::Frame::with_reserve(1 << 16, bstd::mem::Tag::Other).expect("the test's frame");
    let erased = blaze_own::Erased::new(&frame);
    let alloc = erased.handle();
    let mut namers = TwoNamers { told: [Datum { symbol: Symbol([0x51; 32]), record: RecordId([0x52; 32]) }], s: [Symbol([0x51; 32])], rogue: [Symbol([0x77; 32])] };
    let mut needs = Needs::new(alloc);
    let mut inbox = need(Needed::Symbol(Symbol([1; 32])));
    inbox.extend_from_slice(&need(Needed::Symbol(Symbol([2; 32]))));
    inbox.extend_from_slice(&need(Needed::Symbol(Symbol([3; 32]))));
    let mut out = wire_out(alloc);
    needs.serve(&mut namers, &inbox, &mut out).expect("served");
    let said = frames(&out);
    let mut kinds = Covariant::new(CapVec::new(), alloc);
    with alloc = alloc { kinds.extend_from_iter(said.iter().map(|frame| frame.split(' ').next().unwrap_or(""))); }
    assert_eq!(kinds.as_slice(), ["Declare", "Data", "Publish", "Declare", "Publish", "Declare", "Publish"], "{said:?}");
    let (one, two, three) = (Symbol([1; 32]), Symbol([2; 32]), Symbol([3; 32]));
    let row = |symbol: Symbol| {
        let n = symbol.0[0];
        Line::Code(Row { symbol, key: CodeKey(blaze_ids::ContentId([n; 32])), record: RecordId([n * 10; 32]) })
    };
    assert_eq!(
        first_lines(&needs),
        &[Line::Datum(namers.told[0]), Line::Named(namers.s[0]), row(one), Line::Named(namers.s[0]), row(two), row(three)][..],
        "the first answers are not each a group in order, the datum once before its first namer"
    );

    let mut rogue = wire_out(alloc);
    match needs.serve(&mut namers, &need(Needed::Symbol(Symbol([4; 32]))), &mut rogue) {
        Err(ParentError::StaticUnsent { record, symbol, touches_tls: false, .. }) if record == [40; 32] && symbol == [0x77; 32] => {}
        refused => panic!("a record naming a static never sent was not refused by name: {refused:?}"),
    }
    assert!(!frames(&rogue).iter().any(|frame| frame.starts_with("Publish")), "a record naming an unsent static was published: {:?}", frames(&rogue));
    println!("run_parent: a record naming a static sent before is a group after the datum's; one never sent is refused");
}

/// THE WIRE INVARIANT (run.md, "Statics in the run"; the child's `StaticNotTold`): reading the
/// parent's messages in order, every `Publish` names a record whose every static (what
/// [`for_each_toy_named`] reads from its bytes in `folder`) an EARLIER `Data` sent, and no static is sent
/// twice. The publishes checked, or the first breach, named.
pub(super) fn statics_before_publish(bytes: &[u8], folder: &ToyFolder) -> Result<usize, std::string::String> {
    let mut sent: BTreeSet<[u8; 32]> = BTreeSet::new();
    let mut published = 0;
    let mut at = 0;
    while let Some((item, len)) = split(&bytes[at..]).map_err(|why| format!("a frame at {at}: {why:?}"))? {
        let (_, down) = Down::decode(item).map_err(|why| format!("a message at {at}: {why:?}"))?;
        match down {
            Down::Data { data } => {
                for datum in data.iter() {
                    if !sent.insert(datum.symbol.0) {
                        return Err(format!("static {:02x?} sent twice", &datum.symbol.0[..6]));
                    }
                }
            }
            // The thread-local descriptor: the child makes it when told (wire/thread_locals.rs).
            Down::ThreadLocals { descriptor, .. } => {
                if !sent.insert(descriptor.0) {
                    return Err(format!("the thread-local descriptor {:02x?} told twice", &descriptor.0[..6]));
                }
            }
            Down::Publish { record, .. } | Down::Positioned { record, .. } => {
                let entry = folder.bytes.get(&record.0).ok_or_else(|| format!("record {:02x?} published and never filed", &record.0[..6]))?;
                let mut breach = None;
                let mut check = |static_: Symbol| {
                    if breach.is_none() && !sent.contains(&static_.0) {
                        breach = Some(format!("record {:02x?} published before a `Data` sent static {:02x?}", &record.0[..6], &static_.0[..6]));
                    }
                };
                if let Ok(code) = blaze_tier::record::read(entry) {
                    blaze_ladder::code_records::statics::each_code_static_named(&code, |static_| check(Symbol(static_.0)));
                } else {
                    for_each_toy_named(entry, check);
                }
                if let Some(err) = breach {
                    return Err(err);
                }
                published += 1;
            }
            Down::Declare { .. }
            | Down::Failed { .. }
            | Down::Personality { .. }
            | Down::Native { .. }
            | Down::Hooks { .. }
            | Down::Promote { .. }
            | Down::Bytes { .. }
            | Down::SlotSig { .. }
            | Down::PatchSlot { .. }
            | Down::UpdateBlob { .. } => {}
        }
        at += len;
    }
    Ok(published)
}

/// The wire checker's planted bug: a `Publish` of `shout`'s record before the `Data` of `S`
/// and `T` is caught, and the same messages in the right order pass. A checker that never
/// looked fails the first assert.
/// Prints "wire checker: a Publish before its Data is caught".
#[test]
fn the_wire_checker_catches_a_publish_before_its_data() {
    let frame = bstd::mem::Frame::with_reserve(1 << 16, bstd::mem::Tag::Other).expect("the test's frame");
    let erased = blaze_own::Erased::new(&frame);
    let alloc = erased.handle();
    let mut folder = ToyFolder::default();
    let mut entry: Covariant<'_, CapVec<u8>> = Covariant::new(CapVec::new(), alloc);
    with alloc = alloc {
        static_rows(SHOUT, |bytes| entry.extend_from_slice(bytes));
        entry.extend_from_slice(&SHOUT.to_le_bytes());
    }
    let record = (&mut folder).file(&entry).expect("filed");
    let data = [Datum { symbol: static_of(S), record: RecordId([1; 32]) }, Datum { symbol: static_of(T), record: RecordId([2; 32]) }];
    let publish = |out: &mut WireOut<Alloc<'_>>| Down::Publish { slot: Slot(0), tier: Tier::Zero, record }.encode(0, out).expect("Publish encodes");
    let send = |out: &mut WireOut<Alloc<'_>>| Down::Data { data: List::of(&data) }.encode(1, out).expect("Data encodes");
    let mut wrong = wire_out(alloc);
    publish(&mut wrong);
    send(&mut wrong);
    assert!(statics_before_publish(&wrong, &folder).is_err(), "a Publish before its Data passed the checker");
    let mut right = wire_out(alloc);
    send(&mut right);
    publish(&mut right);
    assert_eq!(statics_before_publish(&right, &folder), Ok(1));
    println!("wire checker: a Publish before its Data is caught");
}

/// Asserts the wire invariant ([`statics_before_publish`]) over every path a record reaches
/// the child by, in one lazy parent over the toy program:
/// - the personality named at the start (`Needs::name_personality`), and a need of it that
///   resolves to nothing (`Failed`);
/// - the root (`hub`, no static);
/// - a record made ON DEMAND that is the first to name `S` (`echo`): `S` and `T` (a static in a
///   static, a cycle) go in one `Data` before it;
/// - a second record naming `S` (`shout`), with no `Data`, and the same record published AGAIN;
/// - the next run's start-list groups placed ahead (`Needs::place_ahead`): the list holds all
///   four first answers, `echo`'s group with the data of `S` and `T` before its row, so the
///   replay's `Data` goes before `echo`'s and `shout`'s `Publish`;
/// - a record touching a thread-local (`thready`, the hello world's old stop): the template of
///   `V` goes in a `Data` and the descriptor in one `ThreadLocals`, both before its `Publish`;
///   a second record touching `V` (the same record again) sends neither again.
/// CONTROLS: the planted bug in `the_wire_checker_catches_a_publish_before_its_data`; and run
/// 3's messages with the `ThreadLocals` cut out (a parent that never told the descriptor) fail
/// the checker, naming the descriptor.
/// Prints "wire: every Publish stands on its statics; 5 + 7 + 1 publishes checked; the descriptor told once, before its first namer".
#[test]
fn every_publish_stands_on_its_statics_on_the_wire() {
    let io = Io::simulated(SimWorld::new(3, Limits::USUAL));
    let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
    let frame = bstd::mem::Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("the test's frame");
    let erased = blaze_own::Erased::new(&frame);
    let alloc = erased.handle();
    let mut store = MemoryStore::new_in(alloc);
    let mut folder = ToyFolder::default();
    let (calls, starts) = (Cell::new(0), Cell::new(0));

    let mut out = wire_out(alloc);
    let mut needs = Needs::new(alloc);
    let first = {
        let mut lazy = Lazy::new(&cx, ToyFront { calls: &calls, starts: &starts, clean: true, root: HUB }, &mut folder, &mut store, builder(), alloc);
        let head = lazy.head().expect("the head");
        needs.name_personality(head.personality, &mut out).expect("the personality named");
        let mut inbox = need(Needed::Symbol(symbol_of(HUB)));
        for item in [ECHO, SHOUT, SHOUT, LEAF, PERSONALITY] {
            inbox.extend_from_slice(&need(Needed::Symbol(symbol_of(item))));
        }
        needs.serve(&mut lazy, &inbox, &mut out).expect("served");
        first_lines(&needs)
    };
    let said = frames(&out);
    assert!(said.iter().any(|frame| frame.starts_with("Personality")) && said.iter().any(|frame| frame.starts_with("Failed")), "{said:?}");
    assert_eq!(statics_before_publish(&out, &folder), Ok(5), "run 1: {said:?}");
    let mut rows = Covariant::new(CapVec::new(), alloc);
    with alloc = alloc { rows.extend_from_iter(first.iter().filter_map(Line::code).map(|row| row.symbol)); }
    assert_eq!(rows.as_slice(), [symbol_of(HUB), symbol_of(ECHO), symbol_of(SHOUT), symbol_of(LEAF)], "the start list lost a first answer, a namer of a static or not");

    let mut again = wire_out(alloc);
    let list = listed(&first, alloc);
    {
        let groups = today_groups(&list, alloc);
        let mut needs = Needs::new(alloc);
        let mut lazy = Lazy::new(&cx, ToyFront { calls: &calls, starts: &starts, clean: true, root: HUB }, &mut folder, &mut store, builder(), alloc);
        needs.place_ahead(&groups, &mut again).expect("placed");
        lazy.placed(&groups);
        let mut inbox = need(Needed::Symbol(symbol_of(HUB)));
        inbox.extend_from_slice(&need(Needed::Symbol(symbol_of(ECHO))));
        inbox.extend_from_slice(&need(Needed::Symbol(symbol_of(SHOUT))));
        needs.serve(&mut lazy, &inbox, &mut again).expect("served from the list");
    }
    // The four groups placed (echo's with the `Data` of S and T), then three needs of placed
    // rows published again.
    assert_eq!(statics_before_publish(&again, &folder), Ok(7), "run 2: {:?}", frames(&again));

    let mut thready = wire_out(alloc);
    {
        let mut needs = Needs::new(alloc);
        let mut lazy = Lazy::new(&cx, ToyFront { calls: &calls, starts: &starts, clean: true, root: THREADY }, &mut folder, &mut store, builder(), alloc);
        needs.serve(&mut lazy, &need(Needed::Symbol(symbol_of(THREADY))), &mut thready).expect("a record touching a thread-local served");
    }
    let said = frames(&thready);
    let mut kinds = Covariant::new(CapVec::new(), alloc);
    with alloc = alloc { kinds.extend_from_iter(said.iter().map(|frame| frame.split(' ').next().unwrap_or(""))); }
    assert_eq!(kinds.as_slice(), ["Declare", "Data", "ThreadLocals", "Publish"], "run 3: {said:?}");
    assert_eq!(statics_before_publish(&thready, &folder), Ok(1), "run 3: {said:?}");
    // The control: the same messages with the `ThreadLocals` cut out.
    let tls = run_tls_descriptor();
    #[cfg(all(windows, target_arch = "aarch64"))]
    assert_eq!(tls, blaze_code::tls::windows_hosted_descriptor().0);
    assert_ne!(tls, blaze_code::tls::windows_descriptor().0);
    let mut untold = Covariant::new(CapVec::new(), alloc);
    let mut at = 0;
    while let Some((item, len)) = split(&thready[at..]).expect("run 3's frames") {
        if !matches!(Down::decode(item), Ok((_, Down::ThreadLocals { .. }))) {
            with alloc = alloc { untold.extend_from_slice(&thready[at..at + len]); }
        }
        at += len;
    }
    let breach = statics_before_publish(&untold, &folder).expect_err("a Publish naming the descriptor, never told, passed the checker");
    assert!(breach.contains(&format!("{:02x?}", &tls[..6])), "the breach does not name the descriptor: {breach}");
    println!("wire: every Publish stands on its statics; 5 + 7 + 1 publishes checked; the descriptor told once, before its first namer");
}

/// Asserts (run.md, "Statics in the run"; code_records.rs `VtableDatum`): a record naming a
/// vtable (`dyn`'s, `W`) is published only after a `Data` carrying the vtable's datum, the datum
/// filed in the records folder under its content, and its method word's instance (`leaf`)
/// declared in the same `Declare`; the namer's start-list group is the datum, the name, its row; a second need of the record
/// sends the datum no more. CONTROL: the same messages with the `Data` cut out (a parent that
/// never sent the vtable) fail the wire checker, naming the vtable.
/// Prints "wire: a vtable's datum is sent before its first namer, once; a cut `Data` is caught".
#[test]
fn a_record_naming_a_vtable_stands_on_its_datum() {
    let io = Io::simulated(SimWorld::new(3, Limits::USUAL));
    let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
    let frame = bstd::mem::Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("the test's frame");
    let erased = blaze_own::Erased::new(&frame);
    let alloc = erased.handle();
    let mut store = MemoryStore::new_in(alloc);
    let mut folder = ToyFolder::default();
    let (calls, starts) = (Cell::new(0), Cell::new(0));
    let mut out = wire_out(alloc);
    let first = {
        let mut needs = Needs::new(alloc);
        let mut lazy = Lazy::new(&cx, ToyFront { calls: &calls, starts: &starts, clean: true, root: DYN }, &mut folder, &mut store, builder(), alloc);
        let mut inbox = need(Needed::Symbol(symbol_of(DYN)));
        inbox.extend_from_slice(&need(Needed::Symbol(symbol_of(DYN))));
        needs.serve(&mut lazy, &inbox, &mut out).expect("a record naming a vtable served");
        let mut rows = Covariant::new(CapVec::new(), alloc);
        with alloc = alloc {
            rows.extend_from_iter(first_lines(&needs).iter().map(|line| match line {
                Line::Datum(datum) => ('d', datum.symbol),
                Line::Named(symbol) => ('n', *symbol),
                Line::Code(row) => ('c', row.symbol),
                Line::Values(_) => ('v', Symbol([0; 32])),
            }));
        }
        rows
    };
    let said = frames(&out);
    let mut kinds = Covariant::new(CapVec::new(), alloc);
    with alloc = alloc { kinds.extend_from_iter(said.iter().map(|frame| frame.split(' ').next().unwrap_or(""))); }
    assert_eq!(kinds.as_slice(), ["Declare", "Data", "Publish", "Publish"], "{said:?}");
    assert_eq!(first.as_slice(), [('d', vtable_of(W)), ('n', vtable_of(W)), ('c', symbol_of(DYN))], "a record naming a vtable is not a group with the vtable's datum before its row");
    let mut sent = Covariant::new(CapVec::new(), alloc);
    let mut at = 0;
    while let Some((item, len)) = split(&out[at..]).expect("the frames") {
        match Down::decode(item).expect("a message").1 {
            Down::Declare { pairs } => assert!(pairs.iter().any(|it| it.symbol == symbol_of(LEAF)), "the method word's instance was not declared: {said:?}"),
            Down::Data { data } => with alloc = alloc { sent.extend_from_iter(data.iter().map(|it| (it.symbol, it.record))) },
            Down::Publish { .. }
            | Down::Positioned { .. }
            | Down::Failed { .. }
            | Down::Personality { .. }
            | Down::Native { .. }
            | Down::ThreadLocals { .. }
            | Down::Hooks { .. }
            | Down::Promote { .. }
            | Down::Bytes { .. }
            | Down::SlotSig { .. }
            | Down::PatchSlot { .. }
            | Down::UpdateBlob { .. } => {}
        }
        at += len;
    }
    let datum = W.to_le_bytes();
    assert_eq!(sent.as_slice(), [(vtable_of(W), RecordId(blaze_blake3::hash(&datum)))], "the Data is not the vtable's datum, filed by its content");
    assert!(folder.held.contains(&blaze_blake3::hash(&datum)), "the vtable's datum was sent and never filed");
    assert_eq!(statics_before_publish(&out, &folder), Ok(2), "{said:?}");
    // The control: the `Data` cut out.
    let mut cut = Covariant::new(CapVec::new(), alloc);
    let mut at = 0;
    while let Some((item, len)) = split(&out[at..]).expect("the frames") {
        if !matches!(Down::decode(item), Ok((_, Down::Data { .. }))) {
            with alloc = alloc { cut.extend_from_slice(&out[at..at + len]); }
        }
        at += len;
    }
    let breach = statics_before_publish(&cut, &folder).expect_err("a Publish naming a vtable never sent passed the checker");
    assert!(breach.contains(&format!("{:02x?}", &vtable_of(W).0[..6])), "the breach does not name the vtable: {breach}");
    println!("wire: a vtable's datum is sent before its first namer, once; a cut `Data` is caught");
}

/// The model's start with the head's routine chosen: `routine` false is a program built to
/// unwind whose lang crates declare no `#[lang = "eh_personality"]` fn.
struct Headed {
    toy: ToyStart,
    routine: bool,
}

impl Start for Headed {
    fn head(&self) -> StartHead {
        let head = self.toy.head();
        StartHead { personality: head.personality.filter(|_| self.routine), ..head }
    }

    fn root_count(&self) -> usize {
        self.toy.root_count()
    }

    fn root_row(&self, i: usize) -> (ItemKey, &[u8]) {
        self.toy.root_row(i)
    }

    fn maker_entry(&self) -> Option<ItemKey> {
        self.toy.maker_entry()
    }

    fn special(&self, symbol: &CodeSymbol, builder: &Builder, store: &mut dyn CodeStore, alloc: Alloc<'_>) -> Result<Option<SpecialMade>, ParentError> {
        self.toy.special(symbol, builder, store, alloc)
    }
}

/// The model's front end where `a`'s record lands (its entry ends with `a`'s mark): `a` holds a
/// value whose drop unwinding must run across its call of `leaf`. `main` lands nowhere.
struct Landing<'t> {
    toy: ToyFront<'t>,
    routine: bool,
}

impl Publication for Landing<'_> {
    fn for_publication(&mut self, _symbol: [u8; 32], record: &[u8], no_personality: bool, _values: &mut Covariant<'_, CapVec<u8>>) -> Result<bool, ParentError> {
        Ok(no_personality && record.ends_with(&A.to_le_bytes()))
    }
}

impl<'t> Front for Landing<'t> {
    type Start = Headed;
    type Ids = ToyIds;
    type Maker = ToyMaker<'t>;

    fn start(&mut self) -> Result<Headed, ParentError> {
        Ok(Headed { toy: self.toy.start()?, routine: self.routine })
    }

    fn ids(&mut self) -> Result<ToyIds, ParentError> {
        self.toy.ids()
    }

    fn maker(&mut self, start: &Headed, ids: &ToyIds) -> Result<ToyMaker<'t>, ParentError> {
        self.toy.maker(&start.toy, ids)
    }

    fn form(&self) -> &dyn Form {
        &ToyForm
    }

    fn record_of<'e>(&self, entry: &'e [u8]) -> Result<&'e [u8], EntryError> {
        Ok(entry)
    }

    fn statics_named(&self, entry: &[u8], out: &mut Covariant<'_, CapVec<Symbol>>) -> Result<(), EntryError> {
        self.toy.statics_named(entry, out)
    }

    fn each_vtable(&self, symbol: [u8; 32], entry: &[u8], each: &mut dyn FnMut(Symbol, &[u8]) -> Result<(), ParentError>) -> Result<(), ParentError> {
        self.toy.each_vtable(symbol, entry, each)
    }

    fn path_of(&mut self, item: ItemKey) -> Option<Box<str>> {
        (item.0 == A).then(|| Box::from("toy::a"))
    }
}

/// Rule 4 (blaze-ladder personality.rs): a program built to unwind that declares no personality
/// routine runs while no record lands. Asserts: with no routine, `main` (no row lands) resolves
/// to its record, and `a` (a row lands) is refused as `NoPersonality` naming `a` by key and path,
/// its record never filed; control: the same model with a routine named resolves `a`. A parent
/// that refused at the start fails the first; one that published `a`'s record fails the second.
/// Prints "lazy parent: no routine, `main` runs and `a` is refused: <error>".
#[test]
fn a_record_that_lands_with_no_routine_is_refused_naming_its_fn() {
    let io = Io::simulated(SimWorld::new(3, Limits::USUAL));
    let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
    let frame = bstd::mem::Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("the test's frame");
    let erased = blaze_own::Erased::new(&frame);
    let alloc = erased.handle();
    let (calls, starts) = (Cell::new(0), Cell::new(0));
    let toy = || ToyFront { calls: &calls, starts: &starts, clean: true, root: MAIN };

    let mut store = MemoryStore::new_in(alloc);
    let mut folder = ToyFolder::default();
    let mut lazy = Lazy::new(&cx, Landing { toy: toy(), routine: false }, &mut folder, &mut store, builder(), alloc);
    match lazy.resolve(&symbol_of(MAIN)) {
        Ok(Resolved::Record { .. }) => {}
        Ok(Resolved::Unknown) => panic!("`main` lands nowhere and was answered Unknown"),
        Ok(Resolved::Waiting) => panic!("`main` waited for its code under `Codes::Serial`"),
        Err(why) => panic!("`main` lands nowhere and was refused: {why}"),
    }
    let refused = match lazy.resolve(&symbol_of(A)) {
        Err(why @ ParentError::NoPersonality { .. }) => why,
        Err(other) => panic!("`a` was refused for another cause: {other}"),
        Ok(_) => panic!("`a`'s record lands and was answered with no routine named"),
    };
    let ParentError::NoPersonality { function, path, symbol } = &refused else { unreachable!("matched above") };
    assert_eq!((*function, path.as_deref(), *symbol), (Some(ItemKey(A)), Some("toy::a"), symbol_of(A).0));
    let shown = format!("{refused}");
    assert!(shown.contains("fn `toy::a`") && shown.contains("eh_personality"), "{shown}");
    drop(lazy);
    assert_eq!(folder.held.len(), 1, "a record past `main`'s was filed: `a`'s, which was refused");

    let mut store = MemoryStore::new_in(alloc);
    let mut folder = ToyFolder::default();
    let mut named = Lazy::new(&cx, Landing { toy: toy(), routine: true }, &mut folder, &mut store, builder(), alloc);
    named.resolve(&symbol_of(MAIN)).expect("`main` resolves with a routine");
    match named.resolve(&symbol_of(A)) {
        Ok(Resolved::Record { .. }) => {}
        other => panic!("`a` was refused with a routine named: {other:?}"),
    }
    println!("lazy parent: no routine, `main` runs and `a` is refused: {shown}");
}

/// A sink that writes each event down as its `Debug` text, and says whether it wants paths.
struct Recorder<'a> {
    seen: core::cell::RefCell<Covariant<'a, CapVec<Covariant<'a, CapString>>>>,
    paths: bool,
}

impl blaze_screen::Watch for Recorder<'_> {
    fn see(&self, step: blaze_screen::Step<'_>) {
        let mut seen = self.seen.borrow_mut();
        let owner = seen.get().1;
        with alloc = owner {
            seen.push(format_covariant(owner, format_args!("{step:?}")));
        }
    }

    fn paths(&self) -> bool {
        self.paths
    }
}

/// The model's front end with a sink: everything is `ToyFront`'s; a fn's path is `toy::<key>`
/// and each one named is counted.
struct Watched<'t, 'a> {
    toy: ToyFront<'t>,
    watch: &'t Recorder<'a>,
    named: &'t Cell<usize>,
}

fn toy_path<'a>(item: u128, alloc: Alloc<'a>) -> Covariant<'a, CapString> {
    format_covariant(alloc, format_args!("toy::{item:#x}"))
}

impl Publication for Watched<'_, '_> {
    fn for_publication(&mut self, symbol: [u8; 32], record: &[u8], no_personality: bool, values: &mut Covariant<'_, CapVec<u8>>) -> Result<bool, ParentError> {
        self.toy.for_publication(symbol, record, no_personality, values)
    }
}

impl<'t> Front for Watched<'t, '_> {
    type Start = ToyStart;
    type Ids = ToyIds;
    type Maker = ToyMaker<'t>;

    fn start(&mut self) -> Result<ToyStart, ParentError> {
        self.toy.start()
    }

    fn ids(&mut self) -> Result<ToyIds, ParentError> {
        self.toy.ids()
    }

    fn maker(&mut self, start: &ToyStart, ids: &ToyIds) -> Result<ToyMaker<'t>, ParentError> {
        self.toy.maker(start, ids)
    }

    fn form(&self) -> &dyn Form {
        self.toy.form()
    }

    fn record_of<'e>(&self, entry: &'e [u8]) -> Result<&'e [u8], EntryError> {
        self.toy.record_of(entry)
    }

    fn statics_named(&self, entry: &[u8], out: &mut Covariant<'_, CapVec<Symbol>>) -> Result<(), EntryError> {
        self.toy.statics_named(entry, out)
    }

    fn each_vtable(&self, symbol: [u8; 32], entry: &[u8], each: &mut dyn FnMut(Symbol, &[u8]) -> Result<(), ParentError>) -> Result<(), ParentError> {
        self.toy.each_vtable(symbol, entry, each)
    }

    fn path_of(&mut self, item: ItemKey) -> Option<Box<str>> {
        self.named.set(self.named.get() + 1);
        Some(Box::from(toy_path(item.0, self.watch.seen.borrow().get().1).as_str()))
    }

    fn watch(&self) -> &dyn blaze_screen::Watch {
        self.watch
    }
}

/// Asserts: a recorded run of the model emits, for each first call, the fn being answered
/// (with its path when the sink wants paths) and then how it was answered, in the order the
/// program asks: `main` made, then `a` made; a second run over the same store finds `main`.
/// A sink that wants no paths gets `None` and the front is never asked to name one (the
/// control: a parent that named paths for a sink that shows nothing pays a lookup per call).
/// The loop's events ride the same sink through `Resolve::watch`.
/// Prints "run events: first run [..]; second run [..]".
#[test]
fn a_recorded_run_emits_each_first_call_and_how_it_was_answered() {
    let io = Io::simulated(SimWorld::new(3, Limits::USUAL));
    let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
    let frame = bstd::mem::Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("the test's frame");
    let erased = blaze_own::Erased::new(&frame);
    let alloc = erased.handle();
    let mut store = MemoryStore::new_in(alloc);
    let mut folder = ToyFolder::default();
    let (calls, starts, named) = (Cell::new(0), Cell::new(0), Cell::new(0));
    let toy = || ToyFront { calls: &calls, starts: &starts, clean: true, root: MAIN };
    let resolving = |item: u128| format_covariant(alloc, format_args!("Resolving {{ path: Some({:?}) }}", toy_path(item, alloc).as_str()));

    let first = Recorder { seen: core::cell::RefCell::new(Covariant::new(CapVec::new(), alloc)), paths: true };
    let mut lazy = Lazy::new(&cx, Watched { toy: toy(), watch: &first, named: &named }, &mut folder, &mut store, builder(), alloc);
    if let Some(event) = first.seen.borrow().first() {
        panic!("an event before any need: {:?}", event.as_str());
    }
    lazy.resolve(&symbol_of(MAIN)).expect("main resolves");
    lazy.resolve(&symbol_of(A)).expect("a resolves");
    Resolve::watch(&lazy).see(blaze_screen::Step::Answers);
    drop(lazy);
    let r_main = resolving(MAIN);
    let r_a = resolving(A);
    let first_seen = first.seen.borrow();
    let mut first_strs = Covariant::new(CapVec::new(), alloc);
    with alloc = alloc { first_strs.extend_from_iter(first_seen.iter().map(|s| s.as_str())); }
    assert_eq!(first_strs.as_slice(), [r_main.as_str(), "Answered(Made)", r_a.as_str(), "Answered(Made)", "Answers"]);
    assert_eq!(named.get(), 2, "each fn stepped is named once");

    let second = Recorder { seen: core::cell::RefCell::new(Covariant::new(CapVec::new(), alloc)), paths: false };
    let mut again = Lazy::new(&cx, Watched { toy: toy(), watch: &second, named: &named }, &mut folder, &mut store, builder(), alloc);
    again.resolve(&symbol_of(MAIN)).expect("main resolves on the second run");
    drop(again);
    let second_seen = second.seen.borrow();
    let mut second_strs = Covariant::new(CapVec::new(), alloc);
    with alloc = alloc { second_strs.extend_from_iter(second_seen.iter().map(|s| s.as_str())); }
    assert_eq!(second_strs.as_slice(), ["Resolving { path: None }", "Answered(Found)"]);
    assert_eq!(named.get(), 2, "a sink that wants no paths had one named");
    println!("run events: first run {:?}; second run {:?}", first_strs.as_slice(), second_strs.as_slice());
}

/// Asserts: (1) the program's native library is the run's first frame, its two words numbered
/// slots 0 and 1 in word order, and the personality's `Declare` after it tells its own pair
/// alone (slot 2), so no word is declared twice; (2) the control: told after a slot was
/// numbered, it is refused by name ([`ParentError::NativeLate`]) and nothing is written.
/// Prints "native: the library told first, its words slots 0 and 1; told late refused".
#[test]
fn the_native_library_is_the_first_frame() {
    let frame = bstd::mem::Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("the test's frame");
    let erased = blaze_own::Erased::new(&frame);
    let alloc = erased.handle();
    let words = [Symbol([7; 32]), Symbol([8; 32])];
    let mut needs = Needs::new(alloc);
    let mut out = wire_out(alloc);
    needs.tell_native(RecordId([5; 32]), &words, &mut out).expect("told first");
    needs.name_personality(Some(GuestPersonality::Routine(CodeSymbol([9; 32]))), &mut out).expect("the personality named");
    let said = frames(&out);
    assert_eq!(said, ["Native 5 2", "Declare [(9, 2)]", "Personality 2"], "the library was not the first frame: {said:?}");
    let (_, first) = Down::decode(split(&out).expect("a frame").expect("one frame").0).expect("a run wire message");
    let Down::Native { words: told, .. } = first else { panic!("the first frame is no Native") };
    let mut pairs = Covariant::new(CapVec::new(), alloc);
    with alloc = alloc { pairs.extend_from_iter(told.iter().map(|it| (it.symbol, it.slot.0))); }
    assert_eq!(pairs.as_slice(), [(words[0], 0), (words[1], 1)], "the words were not numbered in word order");

    let mut late = Needs::new(alloc);
    let mut before = wire_out(alloc);
    late.name_personality(Some(GuestPersonality::Routine(CodeSymbol([9; 32]))), &mut before).expect("the personality named");
    let mut after = wire_out(alloc);
    match late.tell_native(RecordId([5; 32]), &words, &mut after) {
        Err(ParentError::NativeLate { slots: 1 }) => {}
        refused => panic!("a late library was not refused: {refused:?}"),
    }
    assert!(after.is_empty(), "a refused library wrote a frame");
    println!("native: the library told first, its words slots 0 and 1; told late refused");
}

/// Asserts that `Needs::arm_lazy_native` sends NO `Down::Native` for pure records, sends
/// `Down::Native` BEFORE `Down::Publish` on the first foreign publication while reusing any
/// already-declared word slot (and assigning fresh slots to remaining words in word order), and
/// sends `Down::Native` at most once even if multiple foreign publications follow.
#[test]
fn lazy_native_sends_before_first_foreign_record_and_reuses_declared_slots() {
    let frame = bstd::mem::Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("the test's frame");
    let erased = blaze_own::Erased::new(&frame);
    let alloc = erased.handle();
    let word_a = Symbol([1; 32]);
    let word_b = Symbol([2; 32]);
    let foreign_1 = Symbol([3; 32]);
    let foreign_2 = Symbol([4; 32]);
    let words = [word_a, word_b];
    let library = RecordId([5; 32]);

    struct LazyModel {
        foreign_1: Symbol,
        foreign_2: Symbol,
    }
    impl Resolve for LazyModel {
        fn resolve(&mut self, symbol: &Symbol) -> Result<Resolved<'_>, ParentError> {
            Ok(Resolved::Record {
                key: CodeKey(blaze_ids::ContentId(symbol.0)),
                record: RecordId(symbol.0),
                declares: &[],
                data: &[],
                named: &[],
                sent: Sent::NONE,
            })
        }

        fn publication_with_native(
            &mut self,
            symbol: &Symbol,
            _values: &mut Covariant<'_, CapVec<u8>>,
            needs_native: &mut bool,
        ) -> Result<Resolved<'_>, ParentError> {
            if *symbol == self.foreign_1 || *symbol == self.foreign_2 {
                *needs_native = true;
            }
            self.resolve(symbol)
        }
    }

    let mut needs = Needs::new(alloc);
    needs.arm_lazy_native(library, &words);
    let mut out = wire_out(alloc);
    needs.name_personality(Some(GuestPersonality::Routine(CodeSymbol([9; 32]))), &mut out).expect("personality");

    let mut model = LazyModel { foreign_1, foreign_2 };
    // 1. Pure call to `word_a` (also exported to C): assigns slot 1 and must NOT send `Native`.
    out.clear();
    assert!(needs.answer(Needed::Symbol(word_a), &mut model, &mut out).expect("pure answer"));
    let pure_frames = frames(&out);
    assert!(
        !pure_frames.iter().any(|f| f.starts_with("Native ")),
        "pure record must not trigger Down::Native: {pure_frames:?}"
    );

    // 2. First foreign call: must emit `Native 5 2` BEFORE `Declare`/`Publish`, reusing slot 1
    //    for `word_a` and assigning slot 2 for `word_b`, then slot 3 for `foreign_1`.
    out.clear();
    assert!(needs.answer(Needed::Symbol(foreign_1), &mut model, &mut out).expect("foreign 1"));
    let foreign_frames = frames(&out);
    assert_eq!(foreign_frames.first().map(|s| s.as_str()), Some("Native 5 2"), "Native must precede foreign Publish: {foreign_frames:?}");
    let (_, first) = Down::decode(split(&out).expect("frame").expect("one").0).expect("down");
    let Down::Native { words: told, .. } = first else { panic!("first frame must be Native") };
    let pairs: Covariant<'_, CapVec<(Symbol, u32)>> = {
        let mut p = Covariant::new(CapVec::new(), alloc);
        for it in told.iter() {
            with alloc = alloc { p.push((it.symbol, it.slot.0)); }
        }
        p
    };
    assert_eq!(pairs.as_slice(), &[(word_a, 1), (word_b, 2)], "word_a reuses slot 1; word_b gets slot 2");

    // 3. Second foreign call: Native already sent, must NOT send a second Native frame.
    out.clear();
    assert!(needs.answer(Needed::Symbol(foreign_2), &mut model, &mut out).expect("foreign 2"));
    let second_frames = frames(&out);
    assert!(
        !second_frames.iter().any(|f| f.starts_with("Native ")),
        "Native must be sent at most once: {second_frames:?}"
    );
}

#[test]
fn publish_precomputed_emits_bytes_declare_data_publish_and_answers_later_needs_without_resolving() {
    let frame = bstd::mem::Frame::with_reserve(1 << 18, bstd::mem::Tag::Other).expect("frame");
    let erased = blaze_own::Erased::new(&frame);
    let alloc = erased.handle();
    let mut needs = Needs::new(alloc);
    let mut out = wire_out(alloc);

    let fn_sym = Symbol([0x11; 32]);
    let callee_sym = Symbol([0x22; 32]);
    let static_sym = Symbol([0x33; 32]);
    let fn_bytes = b"fn-code-record";
    let datum_bytes = b"static-datum";
    let fn_rec = RecordId(blaze_blake3::hash(fn_bytes));
    let datum_rec = RecordId(blaze_blake3::hash(datum_bytes));
    let datum = Datum { symbol: static_sym, record: datum_rec };

    assert!(!needs.is_settled(&fn_sym));
    let first = needs
        .publish_precomputed(
            fn_sym,
            fn_rec,
            &[callee_sym],
            &[datum],
            &[static_sym],
            &[],
            &[(fn_rec, fn_bytes), (datum_rec, datum_bytes)],
            &mut out,
        )
        .expect("precomputed publish");
    assert!(first);
    assert!(needs.is_settled(&fn_sym));

    // Second precomputed publish of the same symbol is an idempotent no-op.
    let len_after_first = out.len();
    let second = needs
        .publish_precomputed(fn_sym, fn_rec, &[callee_sym], &[datum], &[static_sym], &[], &[], &mut out)
        .expect("idempotent second publish");
    assert!(!second);
    assert_eq!(out.len(), len_after_first);

    // Wire order: Bytes before Declare, Declare before Data, Data before Publish.
    let mut seen: Covariant<'_, CapVec<&str>> = Covariant::new(CapVec::new(), alloc);
    let mut rest = out.as_slice();
    while let Some((item, len)) = split(rest).expect("whole frame") {
        let (_, down) = Down::decode(item).expect("valid down frame");
        let kind = match down {
            Down::Bytes { .. } => "Bytes",
            Down::Declare { .. } => "Declare",
            Down::Data { .. } => "Data",
            Down::Publish { .. } => "Publish",
            Down::Positioned { .. }
            | Down::Failed { .. }
            | Down::Personality { .. }
            | Down::Native { .. }
            | Down::ThreadLocals { .. }
            | Down::Hooks { .. }
            | Down::Promote { .. }
            | Down::SlotSig { .. }
            | Down::PatchSlot { .. }
            | Down::UpdateBlob { .. } => "Other",
        };
        with alloc = alloc { seen.push(kind); }
        rest = &rest[len..];
    }
    assert_eq!(seen.as_slice(), ["Bytes", "Bytes", "Declare", "Data", "Publish"]);

    // Subsequent `Up::Need` for the pre-published symbol answers directly without calling `Resolve`.
    struct NeverResolve;
    impl Resolve for NeverResolve {
        fn resolve(&mut self, _symbol: &Symbol) -> Result<Resolved<'_>, ParentError> {
            panic!("pre-published symbol must not hit the resolver");
        }
        fn publication(&mut self, _symbol: &Symbol, _values: &mut Covariant<'_, CapVec<u8>>) -> Result<Resolved<'_>, ParentError> {
            panic!("pre-published symbol must not hit the resolver");
        }
    }
    let mut reply = wire_out(alloc);
    needs.serve(&mut NeverResolve, &need(Needed::Symbol(fn_sym)), &mut reply).expect("answered from cache");
    let (item, _) = split(&reply).expect("whole frame").expect("one reply");
    assert!(matches!(Down::decode(item).expect("valid"), (_, Down::Publish { record, .. }) if record == fn_rec));
}

/// Asserts (Rule 21, Rule 23, Rule 76): under a prior certificate (`Held::Other`),
/// `ahead_of_closed` (1) ALWAYS fetches today's fresh `StartHead` from `lazy.head()` (never
/// reuses the prior list's head), (2) places ONLY groups whose code content key is in
/// `VerifiedClosedContents` while leaving workspace groups unresolved for on-demand resolution,
/// and (3) planted-bug / invalidation control: when `VerifiedClosedContents` is empty (e.g.
/// `closed_crates_digest` moved), places ZERO groups.
#[test]
fn ahead_of_closed_places_only_verified_closed_groups_with_fresh_head() {
    let io = Io::simulated(SimWorld::new(5, Limits::USUAL));
    let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
    let frame = bstd::mem::Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("the test's frame");
    let erased = blaze_own::Erased::new(&frame);
    let alloc = erased.handle();
    let mut store = MemoryStore::new_in(alloc);
    let mut folder = ToyFolder::default();
    let (calls, starts) = (Cell::new(0), Cell::new(0));

    // Run 1 under LISTED: resolve MAIN (workspace) and A (closed callee).
    let mut first = Lazy::new(&cx, ToyFront { calls: &calls, starts: &starts, clean: true, root: MAIN }, &mut folder, &mut store, builder(), alloc);
    let old_head = StartHead { line: EntryLine { form: blaze_ladder::run::special::EntryForm::Unit, symbol: CodeSymbol([0xee; 32]) }, personality: None };
    let mut needs = Needs::new(alloc);
    let mut out = wire_out(alloc);
    needs.serve(&mut first, &need(Needed::Symbol(symbol_of(MAIN))), &mut out).expect("main served");
    needs.serve(&mut first, &need(Needed::Symbol(symbol_of(A))), &mut out).expect("a served");
    drop(first);

    let rows = first_lines(&needs);
    assert_eq!(rows.len(), 2, "expected MAIN and A rows");
    let Line::Code(main_row) = rows[0] else { panic!("expected code row for MAIN") };
    let Line::Code(a_row) = rows[1] else { panic!("expected code row for A") };
    let mut bytes = with alloc = alloc { CapScratch::new() };
    with alloc = alloc { start_list::encode_lines(&LISTED, old_head, &rows, &mut bytes) }.expect("encoded list");

    // Read under a DIFFERENT certificate -> Held::Other(symbols).
    let other_cert = start_list::Certificate::for_tests([0x99; 32]);
    let start_list::Held::Other(symbols) = start_list::read(bytes.as_slice(), alloc).expect("list reads").under(&other_cert) else {
        panic!("different certificate must yield Held::Other");
    };

    // Control 1: with ONLY A's key in VerifiedClosedContents, A is placed, MAIN is NOT placed,
    // and head is freshly built from today's roots (NOT old_head).
    let closed = crate::test_cache::VerifiedClosedContents::for_tests(&[a_row.key.0.0], alloc);
    starts.set(0);
    calls.set(0);
    let mut lazy = Lazy::new(&cx, ToyFront { calls: &calls, starts: &starts, clean: true, root: MAIN }, &mut folder, &mut store, builder(), alloc);
    let mut needs2 = Needs::new(alloc);
    let mut kept = with alloc = alloc { CapScratch::new() };
    let mut out2 = wire_out(alloc);
    let head = ahead_of_closed(symbols, &closed, &mut lazy, &mut needs2, &mut kept, &mut out2).expect("ahead_of_closed");
    assert_eq!(starts.get(), 1, "ahead_of_closed must build today's fresh StartHead from roots");
    assert_ne!(head, old_head, "ahead_of_closed must never reuse the old certificate's StartHead");
    assert_eq!(kept.len(), 1, "only closed group A should be placed");
    assert_eq!(kept[0].code().symbol, a_row.symbol);
    assert_ne!(kept[0].code().symbol, main_row.symbol);

    // Asking for placed A answers without calling the resolver; asking for MAIN resolves normally.
    out2.clear();
    needs2.serve(&mut lazy, &need(Needed::Symbol(symbol_of(A))), &mut out2).expect("placed A served");
    assert_eq!(calls.get(), 0, "placed closed group A must not recompile");
    drop(lazy);

    // Control 2 (invalidation): when VerifiedClosedContents is empty (closed_crates_digest moved),
    // ZERO groups are placed from Held::Other.
    let empty_closed = crate::test_cache::VerifiedClosedContents::empty(alloc);
    let mut lazy3 = Lazy::new(&cx, ToyFront { calls: &calls, starts: &starts, clean: true, root: MAIN }, &mut folder, &mut store, builder(), alloc);
    let mut needs3 = Needs::new(alloc);
    let mut kept3 = with alloc = alloc { CapScratch::new() };
    let mut out3 = wire_out(alloc);
    let _ = ahead_of_closed(symbols, &empty_closed, &mut lazy3, &mut needs3, &mut kept3, &mut out3).expect("empty closed");
    assert!(kept3.is_empty(), "empty VerifiedClosedContents must place zero groups");
}

#[test]
fn multi_demand_lazy_supports_concurrent_in_flight_pgo_ranking_and_held_speculative_errors() {
    let io = Io::simulated(SimWorld::new(7, Limits::USUAL));
    let cx = io.cx(BUDGET, TASK_FRAME).expect("cx");
    let heap = blaze_own::testing::heap();
    let shared = heap.shared();
    let frame = bstd::mem::Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("frame");
    let erased = blaze_own::Erased::new(&frame);
    let alloc = erased.handle();

    let mut store = MemoryStore::new_in(alloc);
    let mut folder = ToyFolder::default();
    let (calls, starts) = (Cell::new(0), Cell::new(0));
    let mut lazy = Lazy::new(&cx, ToyFront { calls: &calls, starts: &starts, clean: true, root: MAIN }, &mut folder, &mut store, builder(), alloc);
    lazy.make_by(Codes::Pooled);

    // 1. Begin MAIN on demand, verify duplicate demand returns AlreadyInFlight with 0 duplicate makes.
    let main_sym = symbol_of(MAIN);
    let PooledLookup::Begun(main_job) = lazy.begin_pooled_demand(&main_sym, shared).expect("begin MAIN") else {
        panic!("expected Begun(MAIN)");
    };
    assert_eq!(main_job.symbol, main_sym.0);
    assert_eq!(lazy.in_flight_len(), 1);
    let PooledLookup::AlreadyInFlight { waiting_on } = lazy.begin_pooled_demand(&main_sym, shared).expect("dup MAIN") else {
        panic!("expected AlreadyInFlight(MAIN)");
    };
    assert_eq!(waiting_on, main_sym.0);
    assert_eq!(calls.get(), 0, "main thread maker must not run under Codes::Pooled");

    // 2. Finish MAIN with PGO weights ranking B (1000) above A (50); verify callees returned in B, A order!
    let worker_calls = Cell::new(0);
    let mut worker_maker = ToyMaker { calls: &worker_calls, typed: true };
    let mut main_entry = EntryBuffer::new(CapVec::new(), alloc);
    main_job.order.make(&mut worker_maker, &crate::code_pool::PoolGrant::for_tests(main_job.proof), main_job.name.as_slice(), &mut main_entry).expect("make MAIN");
    let mut pgo: ByHash<[u8; 32], u64, Alloc<'_>> = ByHash::new_in(alloc);
    pgo.insert(symbol_of(A).0, 50);
    pgo.insert(symbol_of(B).0, 1000);
    let mut callees = Covariant::new(CapVec::new(), alloc);
    let mut cached_ready = Covariant::new(CapVec::new(), alloc);
    assert!(
        lazy.finish_pooled_symbol(main_sym.0, main_entry.as_slice(), None, None, Some(&pgo), 64, shared, &mut callees, &mut cached_ready)
            .expect("finish MAIN")
    );
    assert_eq!(callees.len(), 2, "MAIN declares both B and A");
    assert_eq!(callees[0].0.symbol, symbol_of(B).0, "higher-PGO callee B must be ranked first");
    assert_eq!(callees[0].1, 1000);
    assert_eq!(callees[1].0.symbol, symbol_of(A).0, "lower-PGO callee A must be ranked second");
    assert_eq!(callees[1].1, 50);
    // Both A and B are concurrently in_flight now!
    assert_eq!(lazy.in_flight_len(), 2);

    // 3. Publish MAIN while A and B are BOTH still in_flight (zero head-of-line blocking!).
    let mut needs = Needs::new(alloc);
    let mut out = wire_out(alloc);
    assert!(needs.answer(Needed::Symbol(main_sym), &mut lazy, &mut out).expect("answer MAIN"));

    // 4. Demand B (upgrades in-place from Speculative -> Demand) and finish B while A stays in_flight!
    let b_sym = symbol_of(B);
    let PooledLookup::AlreadyInFlight { waiting_on } = lazy.begin_pooled_demand(&b_sym, shared).expect("demand B") else {
        panic!("expected AlreadyInFlight(B)");
    };
    assert_eq!(waiting_on, b_sym.0);
    let b_job = callees.remove_shift(0).0;
    let a_job = callees.remove_shift(0).0;
    let mut b_entry = EntryBuffer::new(CapVec::new(), alloc);
    b_job.order.make(&mut worker_maker, &crate::code_pool::PoolGrant::for_tests(b_job.proof), b_job.name.as_slice(), &mut b_entry).expect("make B");
    let mut b_callees = Covariant::new(CapVec::new(), alloc);
    let mut b_cached_ready = Covariant::new(CapVec::new(), alloc);
    assert!(
        lazy.finish_pooled_symbol(b_sym.0, b_entry.as_slice(), None, None, Some(&pgo), 64, shared, &mut b_callees, &mut b_cached_ready)
            .expect("finish B")
    );
    assert!(matches!(lazy.begin_pooled_demand(&b_sym, shared).expect("B ready"), PooledLookup::Ready));
    assert!(needs.answer(Needed::Symbol(b_sym), &mut lazy, &mut out).expect("answer B while A still in_flight"));

    // 5. Fail speculative A: held until actually demanded (returns Ok(None)); demanding A surfaces CodeRefused!
    let make_refusal = |msg: &str| {
        let mut s = blaze_own::String::new_in(shared);
        s.push_str(msg);
        CodeRefusal { at: None, cause: None, walk: s, instance: None, site: None, whole: true }
    };
    match bstd::test::expect_ok(lazy.fail_pooled_demand(a_job.symbol, make_refusal("speculative failure"))) {
        None => {}
        Some(err) => panic!("speculative refusal must be held, not surfaced immediately: {err:?}"),
    }
    assert!(!lazy.has_in_flight(a_job.symbol));
    match lazy.begin_pooled_demand(&symbol_of(A), shared) {
        Err(ParentError::CodeRefused { symbol, .. }) => assert_eq!(symbol, a_job.symbol),
        Err(other) => panic!("demanding A after held speculative refusal must surface CodeRefused, got Err({other:?})"),
        Ok(PooledLookup::Ready) => panic!("demanding A after held speculative refusal must surface CodeRefused, got Ok(Ready)"),
        Ok(PooledLookup::Unknown) => panic!("demanding A after held speculative refusal must surface CodeRefused, got Ok(Unknown)"),
        Ok(PooledLookup::Begun(_)) => panic!("demanding A after held speculative refusal must surface CodeRefused, got Ok(Begun)"),
        Ok(PooledLookup::AlreadyInFlight { waiting_on }) => {
            panic!("demanding A after held speculative refusal must surface CodeRefused, got Ok(AlreadyInFlight({waiting_on:?}))")
        }
    }

    // 6. Now begin A on Demand and fail it: must return Ok(Some(CodeRefused)) immediately!
    let PooledLookup::Begun(a_demand_job) = lazy.begin_pooled_demand(&symbol_of(A), shared).expect("re-begin A") else {
        panic!("expected Begun(A)");
    };
    let surfaced = bstd::test::expect_ok(lazy.fail_pooled_demand(a_demand_job.symbol, make_refusal("demand failure")));
    match surfaced {
        Some(ParentError::CodeRefused { symbol, .. }) => assert_eq!(symbol, a_demand_job.symbol, "demand refusal must surface immediately"),
        other => panic!("demand refusal must surface immediately, got {other:?}"),
    }
    assert_eq!(lazy.in_flight_len(), 0);
}

/// Regression for Root Cause B (`run_parent.rs::begin_pooled_demand`): probing an unknown symbol
/// while speculative jobs are in flight must NOT upgrade those speculative jobs to `Demand`, and
/// must settle `PooledLookup::Unknown` (and `Needs::answer` -> `Resolved::Unknown`) promptly once
/// the in-flight window drains instead of re-chaining indefinitely onto unrelated speculative work.
#[test]
fn begin_pooled_demand_unknown_symbol_settles_promptly_after_in_flight_window_drains() {
    let io = Io::simulated(SimWorld::new(11, Limits::USUAL));
    let cx = match io.cx(BUDGET, TASK_FRAME) {
        Ok(c) => c,
        Err(err) => panic!("cx: {err:?}"),
    };
    let heap = blaze_own::testing::heap();
    let shared = heap.shared();
    let frame = match bstd::mem::Frame::with_reserve(1 << 20, bstd::mem::Tag::Other) {
        Ok(f) => f,
        Err(err) => panic!("frame: {err:?}"),
    };
    let erased = blaze_own::Erased::new(&frame);
    let alloc = erased.handle();

    let mut store = MemoryStore::new_in(alloc);
    let mut folder = ToyFolder::default();
    let (calls, starts) = (Cell::new(0), Cell::new(0));
    let mut lazy = Lazy::new(&cx, ToyFront { calls: &calls, starts: &starts, clean: true, root: MAIN }, &mut folder, &mut store, builder(), alloc);
    lazy.make_by(Codes::Pooled);

    // 1. Begin and finish MAIN so B and A are both speculatively in_flight.
    let main_sym = symbol_of(MAIN);
    let PooledLookup::Begun(main_job) = must_ok(lazy.begin_pooled_demand(&main_sym, shared), "begin MAIN") else {
        panic!("expected Begun(MAIN)");
    };
    let worker_calls = Cell::new(0);
    let mut worker_maker = ToyMaker { calls: &worker_calls, typed: true };
    let mut main_entry = EntryBuffer::new(CapVec::new(), alloc);
    main_job.order.make(&mut worker_maker, &crate::code_pool::PoolGrant::for_tests(main_job.proof), main_job.name.as_slice(), &mut main_entry).expect("make MAIN");
    let mut callees = Covariant::new(CapVec::new(), alloc);
    let mut cached_ready = Covariant::new(CapVec::new(), alloc);
    assert!(
        must_ok(
            lazy.finish_pooled_symbol(main_sym.0, main_entry.as_slice(), None, None, None, 64, shared, &mut callees, &mut cached_ready),
            "finish MAIN",
        )
    );
    assert_eq!(callees.len(), 2, "MAIN prefetches A and B speculatively");

    // 2. Probe an unknown symbol while A and B are speculatively in_flight: waits on the oldest
    //    in-flight job WITHOUT upgrading speculative jobs to `Demand`.
    let unknown_sym = Symbol([0xFE; 32]);
    let first_wait = match must_ok(lazy.begin_pooled_demand(&unknown_sym, shared), "probe unknown 1") {
        PooledLookup::AlreadyInFlight { waiting_on } => waiting_on,
        PooledLookup::Ready | PooledLookup::Unknown | PooledLookup::Begun(_) => panic!("expected AlreadyInFlight while in_flight is non-empty"),
    };

    // Finish `first_wait` cleanly so its row transitions `How::Making -> How::Done`.
    let first_pos = callees
        .iter()
        .position(|(j, _)| j.symbol == first_wait)
        .expect("first_wait in callees");
    let first_job = callees.remove_shift(first_pos).0;
    let second_job = callees.remove_shift(0).0;
    let second_sym = second_job.symbol;
    let mut first_entry = EntryBuffer::new(CapVec::new(), alloc);
    first_job
        .order
        .make(&mut worker_maker, &crate::code_pool::PoolGrant::for_tests(first_job.proof), first_job.name.as_slice(), &mut first_entry)
        .expect("make first");
    let mut next_callees = Covariant::new(CapVec::new(), alloc);
    cached_ready.clear();
    assert!(
        must_ok(
            lazy.finish_pooled_symbol(first_wait, first_entry.as_slice(), None, None, None, 64, shared, &mut next_callees, &mut cached_ready),
            "finish first",
        )
    );

    // Next probe waits on `second_sym` (still in the original in-flight window).
    let second_wait = match must_ok(lazy.begin_pooled_demand(&unknown_sym, shared), "probe unknown 2") {
        PooledLookup::AlreadyInFlight { waiting_on } => waiting_on,
        PooledLookup::Ready | PooledLookup::Unknown | PooledLookup::Begun(_) => panic!("expected AlreadyInFlight on remaining original in-flight job"),
    };
    assert_eq!(second_wait, second_sym);

    // Finish `second_sym` (still does not declare `unknown_sym`).
    let mut second_entry = EntryBuffer::new(CapVec::new(), alloc);
    second_job
        .order
        .make(&mut worker_maker, &crate::code_pool::PoolGrant::for_tests(second_job.proof), second_job.name.as_slice(), &mut second_entry)
        .expect("make second");
    let mut second_callees = Covariant::new(CapVec::new(), alloc);
    cached_ready.clear();
    assert!(
        must_ok(
            lazy.finish_pooled_symbol(second_sym, second_entry.as_slice(), None, None, None, 64, shared, &mut second_callees, &mut cached_ready),
            "finish second",
        )
    );

    // Finish any leaf prefetched by A (e.g. LEAF) so all reachable rows are done, and verify
    // probing an unknown symbol while a speculative job is in flight NEVER upgrades it to Demand:
    // if `next_callees` or `second_callees` has a speculative callee (LEAF), probe once, fail it
    // speculatively -> must return Ok(None) (held), then re-finish or drain and settle Unknown.
    for (job, _) in next_callees.into_items().chain(second_callees.into_items()) {
        let sym = job.symbol;
        let _ = must_ok(lazy.begin_pooled_demand(&unknown_sym, shared), "probe with leaf in_flight");
        let mut msg = blaze_own::String::new_in(shared);
        msg.push_str("speculative dead-code refusal");
        match lazy.fail_pooled_demand(
            sym,
            CodeRefusal { at: None, cause: None, walk: msg, instance: None, site: None, whole: true },
        ) {
            Ok(None) => {}
            Ok(Some(err)) => {
                panic!("unknown-symbol wait must not upgrade speculative job to Demand, got {err:?}");
            }
            Err(err) => panic!("fail speculative leaf: {err:?}"),
        }
        match lazy.begin_pooled_demand(&Symbol(sym), shared) {
            Err(ParentError::CodeRefused { symbol, .. }) => assert_eq!(symbol, sym),
            Err(other) => panic!("expected CodeRefused for held leaf, got {other:?}"),
            Ok(_) => panic!("expected held speculative refusal for leaf"),
        }
        let PooledLookup::Begun(re_job) = must_ok(lazy.begin_pooled_demand(&Symbol(sym), shared), "re-begin leaf") else {
            panic!("expected Begun(leaf)");
        };
        let mut leaf_entry = EntryBuffer::new(CapVec::new(), alloc);
        re_job
            .order
            .make(&mut worker_maker, &crate::code_pool::PoolGrant::for_tests(re_job.proof), re_job.name.as_slice(), &mut leaf_entry)
            .expect("make leaf");
        let mut c3 = Covariant::new(CapVec::new(), alloc);
        let mut r3 = Covariant::new(CapVec::new(), alloc);
        assert!(
            must_ok(
                lazy.finish_pooled_symbol(sym, leaf_entry.as_slice(), None, None, None, 64, shared, &mut c3, &mut r3),
                "finish leaf",
            )
        );
    }

    // Once the in-flight window drains without discovering `unknown_sym`, `begin_pooled_demand`
    // MUST settle `PooledLookup::Unknown` promptly AND `Needs::answer` MUST settle `Ok(true)`.
    assert!(
        matches!(must_ok(lazy.begin_pooled_demand(&unknown_sym, shared), "settle unknown"), PooledLookup::Unknown),
        "unknown symbol must settle PooledLookup::Unknown once original in-flight window drains"
    );
    let mut needs = Needs::new(alloc);
    let mut out = wire_out(alloc);
    assert!(
        must_ok(needs.answer(Needed::Symbol(unknown_sym), &mut lazy, &mut out), "answer unknown"),
        "Needs::answer must emit Unknown failure immediately instead of returning Waiting"
    );
}

#[test]
fn needs_o1_symbol_slot_key_try_answer_settled_and_fail_overran() {
    let frame = bstd::mem::Frame::with_reserve(1 << 16, bstd::mem::Tag::Other).expect("frame");
    let erased = blaze_own::Erased::new(&frame);
    let alloc = erased.handle();
    let mut needs = Needs::new(alloc);
    let mut out = wire_out(alloc);

    let sym1 = Symbol([1; 32]);
    let sym9 = Symbol([9; 32]);
    assert_eq!(needs.decode_symbol(Needed::Symbol(sym1)).expect("decode"), sym1);
    match bstd::test::expect_err(needs.decode_symbol(Needed::Slot(Slot(0)))) {
        ParentError::UndeclaredSlot { slot: 0 } => {}
        other => panic!("expected UndeclaredSlot {{ slot: 0 }}, got {other:?}"),
    }
    assert!(!needs.try_answer_settled(Needed::Symbol(sym1), &mut out).expect("unsettled"));
    assert!(needs.symbol_slot_key(&sym1.0).is_none());

    // Settle sym1 (Published) and sym9 (Unknown) via Fixed resolver.
    assert!(needs.answer(Needed::Symbol(sym1), &mut Fixed, &mut out).expect("answer 1"));
    assert!(needs.answer(Needed::Symbol(sym9), &mut Fixed, &mut out).expect("answer 9"));
    assert_eq!(
        needs.symbol_slot_key(&sym1.0),
        Some((Slot(0), CodeKey(blaze_ids::ContentId(sym1.0)))),
        "O(1) symbol_slot_key must return (Slot, CodeKey)"
    );
    assert!(needs.symbol_slot_key(&sym9.0).is_none(), "Unknown symbol has no slot_key");

    // Non-blocking try_answer_settled handles both Published (by Slot) and Unknown without touching resolver.
    out.clear();
    assert!(needs.try_answer_settled(Needed::Slot(Slot(0)), &mut out).expect("settled 1"));
    assert!(needs.try_answer_settled(Needed::Symbol(sym9), &mut out).expect("settled 9"));
    needs.fail_overran(Needed::Slot(Slot(0)), blaze_run::Nanos(123_456), &mut out).expect("fail_overran");
    assert_eq!(
        frames(&out),
        ["Publish 0 10", "Failed Unresolved", "Failed Overran { bound: 123456 }"],
    );
}

#[test]
fn prewarm_pgo_frontier_cold_start_bfs_and_publish_unsolicited() {
    let io = Io::simulated(SimWorld::new(19, Limits::USUAL));
    let cx = io.cx(BUDGET, TASK_FRAME).expect("cx");
    let heap = blaze_own::testing::heap();
    let shared = heap.shared();
    let frame = bstd::mem::Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("frame");
    let erased = blaze_own::Erased::new(&frame);
    let alloc = erased.handle();

    let mut store = MemoryStore::new_in(alloc);
    // Warm ONLY `MAIN` and `A` in `store` (leaving `B` and `LEAF` as cache misses), then start
    // a cold `Lazy` with NO prior `start_list` (`prior_symbols = None`).
    {
        let mut folder = ToyFolder::default();
        let (calls, starts) = (Cell::new(0), Cell::new(0));
        let mut seed_lazy = Lazy::new(&cx, ToyFront { calls: &calls, starts: &starts, clean: true, root: MAIN }, &mut folder, &mut store, builder(), alloc);
        let mut seed_needs = Needs::new(alloc);
        let mut seed_out = wire_out(alloc);
        assert!(seed_needs.answer(Needed::Symbol(symbol_of(MAIN)), &mut seed_lazy, &mut seed_out).expect("seed MAIN"));
        assert!(seed_needs.answer(Needed::Symbol(symbol_of(A)), &mut seed_lazy, &mut seed_out).expect("seed A"));
    }

    let mut folder = ToyFolder::default();
    let (calls, starts) = (Cell::new(0), Cell::new(0));
    let mut lazy = Lazy::new(&cx, ToyFront { calls: &calls, starts: &starts, clean: true, root: MAIN }, &mut folder, &mut store, builder(), alloc);
    lazy.make_by(Codes::Pooled);

    let mut pgo: ByHash<[u8; 32], u64, Alloc<'_>> = ByHash::new_in(alloc);
    pgo.insert(symbol_of(MAIN).0, 100);
    pgo.insert(symbol_of(A).0, 900);
    pgo.insert(symbol_of(B).0, 500);
    pgo.insert(symbol_of(LEAF).0, 1200);

    let mut jobs: Covariant<'_, CapVec<(PooledJob, u64)>> = Covariant::new(CapVec::new(), alloc);
    let mut cached_ready: Covariant<'_, CapVec<([u8; 32], u64)>> = Covariant::new(CapVec::new(), alloc);
    let enqueued = lazy.prewarm_pgo_frontier(None, &[], Some(&pgo), 64, shared, &mut jobs, &mut cached_ready);
    assert_eq!(calls.get(), 0, "cold-start PGO frontier warm-up must not compile on the main thread");
    assert_eq!(enqueued, 2, "must enqueue both uncached B and transitive uncached LEAF");

    // Cached ancestors `MAIN` and `A` are stepped via BFS into `ahead` and reported in `cached_ready`.
    assert_eq!(
        cached_ready.as_slice(),
        &[(symbol_of(MAIN).0, 100), (symbol_of(A).0, 900)],
        "cached MAIN then cached A must be staged in BFS weight order"
    );
    // Uncached misses are begun in descending PGO weight order (`LEAF` 1200 before `B` 500).
    assert_eq!(jobs.len(), 2);
    assert_eq!(jobs[0].0.symbol, symbol_of(LEAF).0);
    assert_eq!(jobs[0].1, 1200);
    assert_eq!(jobs[1].0.symbol, symbol_of(B).0);
    assert_eq!(jobs[1].1, 500);

    // Proactively publish `cached_ready` via `Needs::publish_unsolicited` without any `Up::Need`.
    let mut needs = Needs::new(alloc);
    let mut out = wire_out(alloc);
    for &(sym, _) in cached_ready.iter() {
        assert!(
            needs.publish_unsolicited(SpeculatedSym(Symbol(sym)), &mut lazy, &mut out).expect("publish cached"),
            "settled ahead symbol must publish unsolicited"
        );
    }
    assert!(needs.symbol_slot_key(&symbol_of(MAIN).0).is_some(), "MAIN slot/key bound by publish_unsolicited");
    assert!(needs.symbol_slot_key(&symbol_of(A).0).is_some(), "A slot/key bound by publish_unsolicited");
    assert!(
        first_lines(&needs).is_empty(),
        "unsolicited speculative publications MUST NOT pollute first_answer/start_list until actually executed"
    );
    assert!(!needs.is_executed(&symbol_of(MAIN).0));
    assert!(!needs.is_executed(&symbol_of(A).0));

    // Marking symbols as actually executed (demand trap or non-zero TierUpUp::Heat) commits them to start_list.
    assert!(needs.mark_executed(ExecutedSym(symbol_of(MAIN))).expect("mark MAIN"));
    assert!(needs.mark_executed(ExecutedSym(symbol_of(A))).expect("mark A"));
    assert!(!needs.mark_executed(ExecutedSym(symbol_of(MAIN))).expect("repeat MAIN"), "second mark_executed is idempotent");
    assert_eq!(first_lines(&needs).len(), 2, "executed symbols must commit to first_answer rows");

    // Repeat call for already-published symbol, in-flight symbol, or unknown symbol is a non-blocking no-op.
    let before = out.len();
    assert!(!needs.publish_unsolicited(SpeculatedSym(symbol_of(MAIN)), &mut lazy, &mut out).expect("repeat MAIN"));
    assert!(!needs.publish_unsolicited(SpeculatedSym(symbol_of(B)), &mut lazy, &mut out).expect("in-flight B"));
    assert!(!needs.publish_unsolicited(SpeculatedSym(Symbol([0xEE; 32])), &mut lazy, &mut out).expect("unknown"));
    assert_eq!(out.len(), before, "no-op publish_unsolicited calls must emit zero wire bytes");
}

#[test]
fn prewarm_pgo_frontier_and_prefetch_scale_past_16_with_spec_limit() {
    const FAN_ROOT: u128 = 0x7000;
    const FAN_COUNT: usize = 24;
    const FAN_BASE: u128 = 0x7100;

    fn fan_name(item: u128) -> [u8; 20] {
        name_of(item)
    }
    fn fan_sym(item: u128) -> Symbol {
        symbol_of(item)
    }

    struct FanForm;
    impl Form for FanForm {
        fn declared(&self, entry: &[u8], out: &mut DeclaredList<'_>) -> Result<(), EntryError> {
            let mut at = 0;
            while at + 20 <= entry.len() {
                let item = u128::from_le_bytes(entry[at..at + 16].try_into().expect("item"));
                let len = bstd::int::idx(u32::from_le_bytes(entry[at + 16..at + 20].try_into().expect("len")));
                let name = &entry[at + 20..at + 20 + len];
                out.push(ItemKey(item), name);
                at += 20 + len;
            }
            Ok(())
        }
    }
    static FAN_FORM: FanForm = FanForm;

    struct FanStart {
        root_name: [u8; 20],
    }
    impl Start for FanStart {
        fn head(&self) -> StartHead {
            StartHead {
                line: EntryLine { form: LineForm::Unit, symbol: CodeSymbol(fan_sym(FAN_ROOT).0) },
                personality: None,
            }
        }
        fn root_count(&self) -> usize {
            1
        }
        fn root_row(&self, _i: usize) -> (ItemKey, &[u8]) {
            (ItemKey(FAN_ROOT), &self.root_name)
        }
        fn maker_entry(&self) -> Option<ItemKey> {
            Some(ItemKey(FAN_ROOT))
        }
        fn special(&self, _: &CodeSymbol, _: &Builder, _: &mut dyn CodeStore, _: Alloc<'_>) -> Result<Option<SpecialMade>, ParentError> {
            Ok(None)
        }
    }

    struct FanIds {
        reads: [Read; 1],
    }
    impl BodyIds for FanIds {
        fn body_check(&self, item: ItemKey) -> Option<BodyId<'_>> {
            Some(BodyId {
                key: blaze_ids::ContentId::of("fanout test body", &item.0.to_le_bytes()),
                reads: &self.reads,
            })
        }
        fn today(&self, fact: &[u8; 32]) -> Option<[u8; 32]> {
            (*fact == FACT).then_some(DIGEST)
        }
        fn crate_fact(&self, _item: ItemKey) -> Option<Read> {
            Some(self.reads[0])
        }
    }
    impl Gate for FanIds {
        fn runnable(&self, item: ItemKey) -> Result<Runnable, NotRunnable> {
            Checked::Clean.runs(item)
        }
    }

    struct FanMaker;
    impl Make for FanMaker {
        type Error = RunError;
        type Grant = crate::code_pool::PoolGrant<Runnable>;
        fn make(&mut self, _: &Self::Grant, tabled: ItemKey, _: &[u8], entry: &mut EntryBuffer<'_>) -> Result<(), RunError> {
            with alloc = entry.get().1 {
                if tabled.0 == FAN_ROOT {
                    for i in 0..FAN_COUNT {
                        let callee = FAN_BASE + bstd::int::Cast::<usize, u128>::widen(i);
                        let n = fan_name(callee);
                        entry.extend_from_slice(&callee.to_le_bytes());
                        entry.extend_from_slice(&u32::try_from(n.len()).expect("fixture length").to_le_bytes());
                        entry.extend_from_slice(&n);
                    }
                }
                entry.extend_from_slice(&tabled.0.to_le_bytes());
            }
            Ok(())
        }
        fn make_static(&mut self, _: &Self::Grant, _: ItemKey, _: &mut EntryBuffer<'_>) -> Result<(), RunError> {
            Ok(())
        }
        fn make_thread_local(&mut self, _: &Self::Grant, _: ItemKey, _: &mut EntryBuffer<'_>) -> Result<(), RunError> {
            Ok(())
        }
        fn verify(&mut self, _: ItemKey, _: &[u8], _: &[u8]) -> Result<Option<blaze_ladder::code_records::reads::Verdict>, RunError> {
            Ok(None)
        }
    }

    struct FanFront;
    impl Publication for FanFront {
        fn for_publication(&mut self, _: [u8; 32], _: &[u8], _: bool, _: &mut Covariant<'_, CapVec<u8>>) -> Result<bool, ParentError> {
            Ok(false)
        }
    }
    impl Front for FanFront {
        type Start = FanStart;
        type Ids = FanIds;
        type Maker = FanMaker;
        fn start(&mut self) -> Result<FanStart, ParentError> {
            Ok(FanStart { root_name: fan_name(FAN_ROOT) })
        }
        fn ids(&mut self) -> Result<FanIds, ParentError> {
            Ok(FanIds { reads: [Read { fact: FACT, digest: DIGEST }] })
        }
        fn maker(&mut self, _: &FanStart, _: &FanIds) -> Result<FanMaker, ParentError> {
            Ok(FanMaker)
        }
        fn form(&self) -> &dyn Form {
            &FAN_FORM
        }
        fn record_of<'e>(&self, entry: &'e [u8]) -> Result<&'e [u8], EntryError> {
            Ok(entry)
        }
        fn statics_named(&self, _: &[u8], _: &mut Covariant<'_, CapVec<Symbol>>) -> Result<(), EntryError> {
            Ok(())
        }
        fn each_vtable(&self, _: [u8; 32], _: &[u8], _: &mut dyn FnMut(Symbol, &[u8]) -> Result<(), ParentError>) -> Result<(), ParentError> {
            Ok(())
        }
    }

    let io = Io::simulated(SimWorld::new(23, Limits::USUAL));
    let cx = io.cx(BUDGET, TASK_FRAME).expect("cx");
    let heap = blaze_own::testing::heap();
    let shared = heap.shared();
    let frame = bstd::mem::Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("frame");
    let erased = blaze_own::Erased::new(&frame);
    let alloc = erased.handle();

    let mut store = MemoryStore::new_in(alloc);
    // 1. Test `finish_pooled_symbol` prefetching > 16 PGO-weighted direct callees (24 callees with `spec_limit = 24`).
    {
        let mut folder = ToyFolder::default();
        let mut lazy = Lazy::new(&cx, FanFront, &mut folder, &mut store, builder(), alloc);
        lazy.make_by(Codes::Pooled);
        let root_sym = fan_sym(FAN_ROOT);
        let PooledLookup::Begun(root_job) = lazy.begin_pooled_demand(&root_sym, shared).expect("begin root") else {
            panic!("expected Begun(FAN_ROOT)");
        };
        let mut root_entry = EntryBuffer::new(CapVec::new(), alloc);
        let mut worker = FanMaker;
        root_job.order.make(&mut worker, &crate::code_pool::PoolGrant::for_tests(root_job.proof), root_job.name.as_slice(), &mut root_entry).expect("make root");
        let mut pgo: ByHash<[u8; 32], u64, Alloc<'_>> = ByHash::new_in(alloc);
        for i in 0..FAN_COUNT {
            pgo.insert(
                fan_sym(FAN_BASE + bstd::int::Cast::<usize, u128>::widen(i)).0,
                crate::pgo_store::PGO_OPT_PROMOTE_THRESHOLD + bstd::int::Cast::<usize, u64>::widen(i),
            );
        }
        let mut callees = Covariant::new(CapVec::new(), alloc);
        let mut cached_ready = Covariant::new(CapVec::new(), alloc);
        assert!(
            lazy.finish_pooled_symbol(root_sym.0, root_entry.as_slice(), None, None, Some(&pgo), FAN_COUNT, shared, &mut callees, &mut cached_ready)
                .expect("finish root")
        );
        assert_eq!(callees.len(), FAN_COUNT, "hot PGO-weighted spec_limit=24 must prefetch all 24 callees (past old cap of 16)");
        assert_eq!(lazy.in_flight_len(), FAN_COUNT);
        lazy.withdraw_all_in_flight().expect("withdraw");

        // Only half a deeper hop fits before cumulative credit runs out.
        // Return its rows to Waiting so restarting from edge zero would duplicate them.
        let mut wave = crate::code_pool::ReachableWave::for_run(false, alloc).expect("cold wave");
        wave.ready(root_sym.0, 1);
        let cold = crate::code_pool::ReachableRoots(None);
        let half = COLD_PREFETCH_FANOUT / 2;
        let limit = FAN_COUNT + half;
        callees.clear();
        for pass in 0..2 {
            let (parent, depth) = wave.next_parent(limit).expect("remaining edges");
            assert_eq!((parent, depth), (root_sym.0, 2));
            lazy.prefetch_wave(parent, depth, &cold, limit, shared, None, &mut wave, &mut callees, &mut cached_ready);
            assert_eq!(callees.len(), (pass + 1) * half);
            assert_eq!(lazy.tally().wave_resumed_jobs, pass * half);
            lazy.withdraw_all_in_flight().expect("release wave permits");
            if pass == 0 {
                assert!(!lazy.can_prefetch_wave(limit));
                for _ in 0..half {
                    lazy.note_executed_speculative();
                }
            }
        }
        assert_eq!(wave.next_parent(limit), None, "resume must preserve deeper-hop fanout");
        let unique: BTreeSet<_> = callees.iter().map(|(job, _)| job.symbol).collect();
        assert_eq!(unique.len(), COLD_PREFETCH_FANOUT);
    }

    // 2. Now `FAN_ROOT` is cached in `store`: test `prewarm_pgo_frontier` with `prior_symbols = None`
    // and `spec_limit = 20` (> 16, < 24) picks the top 20 callees in strict descending PGO weight order.
    {
        let mut folder = ToyFolder::default();
        let mut lazy = Lazy::new(&cx, FanFront, &mut folder, &mut store, builder(), alloc);
        lazy.make_by(Codes::Pooled);
        let mut pgo: ByHash<[u8; 32], u64, Alloc<'_>> = ByHash::new_in(alloc);
        pgo.insert(fan_sym(FAN_ROOT).0, 5000);
        for i in 0..FAN_COUNT {
            pgo.insert(fan_sym(FAN_BASE + bstd::int::Cast::<usize, u128>::widen(i)).0, bstd::int::Cast::<usize, u64>::widen(i) + 10);
        }
        let mut jobs = Covariant::new(CapVec::new(), alloc);
        let mut cached_ready = Covariant::new(CapVec::new(), alloc);
        let enqueued = lazy.prewarm_pgo_frontier(None, &[], Some(&pgo), 20, shared, &mut jobs, &mut cached_ready);
        assert_eq!(cached_ready.len(), 1);
        assert_eq!(cached_ready[0].0, fan_sym(FAN_ROOT).0);
        assert_eq!(enqueued, 20, "spec_limit=20 must enqueue 20 speculative jobs (> 16)");
        assert_eq!(jobs.len(), 20);
        assert_eq!(jobs[0].1, (bstd::int::Cast::<usize, u64>::widen(FAN_COUNT) - 1) + 10, "highest-weight callee must be scheduled first");
        assert_eq!(jobs[19].1, (bstd::int::Cast::<usize, u64>::widen(FAN_COUNT) - 20) + 10, "20th callee must match exact top-20 cutoff");
        for pair in jobs.as_slice().windows(2) {
            assert!(pair[0].1 >= pair[1].1, "enqueued jobs must be in non-increasing weight order");
        }
    }
}

fn must_ok<T>(r: Result<T, ParentError>, msg: &str) -> T {
    match r {
        Ok(v) => v,
        Err(e) => panic!("{msg}: {e:?}"),
    }
}

#[test]
fn speculative_completion_does_not_recursively_prefetch_unweighted_cold_callees() {
    let io = Io::simulated(SimWorld::new(29, Limits::USUAL));
    let cx = io.cx(BUDGET, TASK_FRAME).expect("cx");
    let heap = blaze_own::testing::heap();
    let shared = heap.shared();
    let frame = bstd::mem::Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("frame");
    let erased = blaze_own::Erased::new(&frame);
    let alloc = erased.handle();

    // 1. Cold run (`pgo_weights = None`): bounded 2-hop wavefront (`COLD_SPEC_MAX_DEPTH = 2`):
    //    - Demand `MAIN` (depth 0) prefetches direct callees `A` and `B` at depth 1;
    //    - Finishing depth-1 speculative `A` prefetches small depth-2 `LEAF`;
    //    - Finishing depth-2 speculative `LEAF` MUST NOT prefetch depth-3 `DEEP` (zero unbounded
    //      snowball); and a cached wrapper in `HomeCodeStore` passes through to `out_cached_ready`
    //      while still discovering uncached callees behind it.
    {
        const D0: u128 = 0x9100;
        const D1: u128 = 0x9101;
        const D2: u128 = 0x9102;
        const D3: u128 = 0x9103;
        const D2_BIG: u128 = 0x9104;
        const D4: u128 = 0x9105;
        const D5: u128 = 0x9106;

        struct ChainForm;
        impl Form for ChainForm {
            fn declared(&self, entry: &[u8], out: &mut DeclaredList<'_>) -> Result<(), EntryError> {
                let mut at = 0;
                while at + 20 <= entry.len() {
                    let item = u128::from_le_bytes(entry[at..at + 16].try_into().expect("item"));
                    let len = bstd::int::idx(u32::from_le_bytes(entry[at + 16..at + 20].try_into().expect("len")));
                    out.push(ItemKey(item), &entry[at + 20..at + 20 + len]);
                    at += 20 + len;
                }
                Ok(())
            }
        }
        static CHAIN_FORM: ChainForm = ChainForm;

        struct ChainStart {
            root: (u128, [u8; 20]),
        }
        impl Start for ChainStart {
            fn head(&self) -> StartHead {
                StartHead { line: EntryLine { form: LineForm::Unit, symbol: CodeSymbol(symbol_of(D0).0) }, personality: None }
            }
            fn root_count(&self) -> usize { 1 }
            fn root_row(&self, _: usize) -> (ItemKey, &[u8]) { (ItemKey(self.root.0), &self.root.1) }
            fn maker_entry(&self) -> Option<ItemKey> { Some(ItemKey(D0)) }
            fn special(&self, _: &CodeSymbol, _: &Builder, _: &mut dyn CodeStore, _: Alloc<'_>) -> Result<Option<SpecialMade>, ParentError> { Ok(None) }
        }

        struct ChainIds { reads: [Read; 1] }
        impl BodyIds for ChainIds {
            fn body_check(&self, item: ItemKey) -> Option<BodyId<'_>> {
                Some(BodyId { key: blaze_ids::ContentId::of("chain depth body", &item.0.to_le_bytes()), reads: &self.reads })
            }
            fn today(&self, fact: &[u8; 32]) -> Option<[u8; 32]> { (*fact == FACT).then_some(DIGEST) }
            fn crate_fact(&self, _: ItemKey) -> Option<Read> { Some(self.reads[0]) }
        }
        impl Gate for ChainIds {
            fn runnable(&self, item: ItemKey) -> Result<Runnable, NotRunnable> { Checked::Clean.runs(item) }
        }

        struct ChainMaker;
        impl Make for ChainMaker {
            type Error = RunError;
            type Grant = crate::code_pool::PoolGrant<Runnable>;
            fn make(&mut self, _: &Self::Grant, tabled: ItemKey, _: &[u8], entry: &mut EntryBuffer<'_>) -> Result<(), RunError> {
                with alloc = entry.get().1 {
                    let push_callee = |c: u128, buf: &mut CapVec<u8>| {
                        let n = name_of(c);
                        buf.extend_from_slice(&c.to_le_bytes());
                        buf.extend_from_slice(&u32::try_from(n.len()).expect("fixture length").to_le_bytes());
                        buf.extend_from_slice(&n);
                    };
                    match tabled.0 {
                        D0 => push_callee(D1, entry),
                        D1 => {
                            push_callee(D2_BIG, entry);
                            push_callee(D2, entry);
                        }
                        D2 => push_callee(D3, entry),
                        D3 => push_callee(D4, entry),
                        D4 => push_callee(D5, entry),
                        _ => {}
                    }
                    entry.extend_from_slice(&tabled.0.to_le_bytes());
                }
                Ok(())
            }
            fn make_static(&mut self, _: &Self::Grant, _: ItemKey, _: &mut EntryBuffer<'_>) -> Result<(), RunError> { Ok(()) }
            fn make_thread_local(&mut self, _: &Self::Grant, _: ItemKey, _: &mut EntryBuffer<'_>) -> Result<(), RunError> { Ok(()) }
            fn verify(&mut self, _: ItemKey, _: &[u8], _: &[u8]) -> Result<Option<blaze_ladder::code_records::reads::Verdict>, RunError> { Ok(None) }
        }

        struct ChainFront;
        impl Publication for ChainFront {
            fn for_publication(&mut self, _: [u8; 32], _: &[u8], _: bool, _: &mut Covariant<'_, CapVec<u8>>) -> Result<bool, ParentError> { Ok(false) }
        }
        impl Front for ChainFront {
            type Start = ChainStart;
            type Ids = ChainIds;
            type Maker = ChainMaker;
            fn start(&mut self) -> Result<ChainStart, ParentError> { Ok(ChainStart { root: (D0, name_of(D0)) }) }
            fn ids(&mut self) -> Result<ChainIds, ParentError> { Ok(ChainIds { reads: [Read { fact: FACT, digest: DIGEST }] }) }
            fn maker(&mut self, _: &ChainStart, _: &ChainIds) -> Result<ChainMaker, ParentError> { Ok(ChainMaker) }
            fn form(&self) -> &dyn Form { &CHAIN_FORM }
            fn record_of<'e>(&self, entry: &'e [u8]) -> Result<&'e [u8], EntryError> { Ok(entry) }
            fn statics_named(&self, _: &[u8], _: &mut Covariant<'_, CapVec<Symbol>>) -> Result<(), EntryError> { Ok(()) }
            fn each_vtable(&self, _: [u8; 32], _: &[u8], _: &mut dyn FnMut(Symbol, &[u8]) -> Result<(), ParentError>) -> Result<(), ParentError> { Ok(()) }
            fn item_text_bytes(&mut self, item: ItemKey) -> Option<usize> {
                if item.0 == D2_BIG { Some(COLD_DEPTH2_MAX_TEXT_BYTES + 1) } else { Some(256) }
            }
        }

        let mut store = MemoryStore::new_in(alloc);
        let mut folder = ToyFolder::default();
        {
            let mut lazy = Lazy::new(&cx, ChainFront, &mut folder, &mut store, builder(), alloc);
            lazy.make_by(Codes::Pooled);

            let mut worker = ChainMaker;
            let PooledLookup::Begun(d0_job) = must_ok(lazy.begin_pooled_demand(&symbol_of(D0), shared), "begin D0") else {
                panic!("expected Begun(D0)");
            };
            let mut d0_entry = EntryBuffer::new(CapVec::new(), alloc);
            d0_job.order.make(&mut worker, &crate::code_pool::PoolGrant::for_tests(d0_job.proof), d0_job.name.as_slice(), &mut d0_entry).expect("make D0");
            let mut d0_callees = Covariant::new(CapVec::new(), alloc);
            let mut cached_ready = Covariant::new(CapVec::new(), alloc);
            assert!(must_ok(lazy.finish_pooled_symbol(d0_job.symbol, d0_entry.as_slice(), None, None, None, 136, shared, &mut d0_callees, &mut cached_ready), "finish D0"));
            assert_eq!(d0_callees.len(), 1, "Demand D0 (depth 0) must prefetch depth-1 D1");
            let d1_job = d0_callees.remove_shift(0).0;
            assert_eq!(d1_job.symbol, symbol_of(D1).0);

            // Finishing depth-1 speculative D1 prefetches small depth-2 D2, while skipping >4 KiB D2_BIG.
            let mut d1_entry = EntryBuffer::new(CapVec::new(), alloc);
            d1_job.order.make(&mut worker, &crate::code_pool::PoolGrant::for_tests(d1_job.proof), d1_job.name.as_slice(), &mut d1_entry).expect("make D1");
            let mut d1_callees = Covariant::new(CapVec::new(), alloc);
            assert!(must_ok(lazy.finish_pooled_symbol(d1_job.symbol, d1_entry.as_slice(), None, None, None, 136, shared, &mut d1_callees, &mut cached_ready), "finish D1"));
            assert_eq!(d1_callees.len(), 1, "depth-1 cold speculative D1 must prefetch small depth-2 D2 only");
            let d2_job = d1_callees.remove_shift(0).0;
            assert_eq!(d2_job.symbol, symbol_of(D2).0);
            assert!(!lazy.has_in_flight(symbol_of(D2_BIG).0), "depth-2 > 4 KiB callee must be skipped");

            // Finishing depth-2 speculative D2 prefetches depth-3 D3, and depth-3 D3 prefetches
            // depth-4 D4; depth-4 D4 MUST NOT prefetch depth-5 D5 (bounded at COLD_SPEC_MAX_DEPTH = 4).
            let mut d2_entry = EntryBuffer::new(CapVec::new(), alloc);
            d2_job.order.make(&mut worker, &crate::code_pool::PoolGrant::for_tests(d2_job.proof), d2_job.name.as_slice(), &mut d2_entry).expect("make D2");
            let mut d2_callees = Covariant::new(CapVec::new(), alloc);
            assert!(must_ok(lazy.finish_pooled_symbol(d2_job.symbol, d2_entry.as_slice(), None, None, None, 136, shared, &mut d2_callees, &mut cached_ready), "finish D2"));
            assert_eq!(d2_callees.len(), 1, "depth-2 cold speculative D2 must prefetch depth-3 D3 under COLD_SPEC_MAX_DEPTH = 4");
            let d3_job = d2_callees.remove_shift(0).0;
            assert_eq!(d3_job.symbol, symbol_of(D3).0);

            let mut d3_entry = EntryBuffer::new(CapVec::new(), alloc);
            d3_job.order.make(&mut worker, &crate::code_pool::PoolGrant::for_tests(d3_job.proof), d3_job.name.as_slice(), &mut d3_entry).expect("make D3");
            let mut d3_callees = Covariant::new(CapVec::new(), alloc);
            assert!(must_ok(lazy.finish_pooled_symbol(d3_job.symbol, d3_entry.as_slice(), None, None, None, 136, shared, &mut d3_callees, &mut cached_ready), "finish D3"));
            assert_eq!(d3_callees.len(), 1, "depth-3 cold speculative D3 must prefetch depth-4 D4 under COLD_SPEC_MAX_DEPTH = 4");
            let d4_job = d3_callees.remove_shift(0).0;
            assert_eq!(d4_job.symbol, symbol_of(D4).0);

            let mut d4_entry = EntryBuffer::new(CapVec::new(), alloc);
            d4_job.order.make(&mut worker, &crate::code_pool::PoolGrant::for_tests(d4_job.proof), d4_job.name.as_slice(), &mut d4_entry).expect("make D4");
            let mut d4_callees = Covariant::new(CapVec::new(), alloc);
            assert!(must_ok(lazy.finish_pooled_symbol(d4_job.symbol, d4_entry.as_slice(), None, None, None, 136, shared, &mut d4_callees, &mut cached_ready), "finish D4"));
            assert!(d4_callees.is_empty(), "depth-4 cold speculative completion must NOT prefetch depth-5 D5");
            assert!(!lazy.has_in_flight(symbol_of(D5).0), "D5 must not be started speculatively");

            // Once D4 is confirmed executed (`prefetch_executed_symbol`), depth resets to 0 and D5 prefetches!
            lazy.note_executed_speculative();
            lazy.prefetch_executed_symbol(symbol_of(D4).0, None, 136, shared, &mut d4_callees, &mut cached_ready);
            assert_eq!(d4_callees.len(), 1, "confirmed-executed D4 resets depth to 0 and prefetches D5");
            assert_eq!(d4_callees[0].0.symbol, symbol_of(D5).0);
            must_ok(lazy.withdraw_all_in_flight(), "withdraw");
        }

        // Second fresh Lazy over the same store where D1 and D2 are now cached, D3 is uncached:
        // finishing D0 must pass through cached D1 & D2 into `cached_ready` AND discover uncached D3!
        {
            let mut lazy2 = Lazy::new(&cx, ChainFront, &mut folder, &mut store, builder(), alloc);
            lazy2.make_by(Codes::Pooled);
            let mut out_jobs = Covariant::new(CapVec::new(), alloc);
            let mut out_cached = Covariant::new(CapVec::new(), alloc);
            assert!(matches!(must_ok(lazy2.begin_pooled_demand(&symbol_of(D0), shared), "D0 cached"), PooledLookup::Ready));
            let mut needs2 = Needs::new(alloc);
            let mut wire2 = wire_out(alloc);
            assert!(must_ok(needs2.answer(Needed::Symbol(symbol_of(D0)), &mut lazy2, &mut wire2), "answer D0"));
            lazy2.prefetch_last_served(None, 136, shared, &mut out_jobs, &mut out_cached);
            assert_eq!(out_cached.as_slice(), &[symbol_of(D1).0, symbol_of(D2).0], "cached wrapper callees must emit to out_cached_ready");
            assert_eq!(out_jobs.len(), 2, "pass-through across cached D1->D2 must uncover uncached D2_BIG (<= 32 KiB) and D3");
            assert_eq!(out_jobs[0].0.symbol, symbol_of(D2_BIG).0);
            assert_eq!(out_jobs[1].0.symbol, symbol_of(D3).0);
            must_ok(lazy2.withdraw_all_in_flight(), "withdraw2");
        }
    }

    // 2. Partial PGO map (`pgo_weights = Some`): finishing speculative `A` skips unweighted `LEAF`
    //    (weight 0) AND cold-weight `LEAF` (weight 250 < `PGO_OPT_PROMOTE_THRESHOLD`), preventing
    //    exponential speculative-from-speculative fan-out; ONLY hot PGO weight (`>= threshold`)
    //    fans out from a speculative completion!
    for leaf_weight in [0u64, 250u64, crate::pgo_store::PGO_OPT_PROMOTE_THRESHOLD] {
        let mut store = MemoryStore::new_in(alloc);
        let mut folder = ToyFolder::default();
        let (calls, starts) = (Cell::new(0), Cell::new(0));
        let mut lazy = Lazy::new(&cx, ToyFront { calls: &calls, starts: &starts, clean: true, root: MAIN }, &mut folder, &mut store, builder(), alloc);
        lazy.make_by(Codes::Pooled);

        let mut pgo: ByHash<[u8; 32], u64, Alloc<'_>> = ByHash::new_in(alloc);
        pgo.insert(symbol_of(A).0, 100);
        pgo.insert(symbol_of(B).0, 50);
        if leaf_weight > 0 {
            pgo.insert(symbol_of(LEAF).0, leaf_weight);
        }

        let main_sym = symbol_of(MAIN);
        let PooledLookup::Begun(main_job) = must_ok(lazy.begin_pooled_demand(&main_sym, shared), "begin MAIN") else {
            panic!("expected Begun(MAIN)");
        };
        let worker_calls = Cell::new(0);
        let mut worker_maker = ToyMaker { calls: &worker_calls, typed: true };
        let mut main_entry = EntryBuffer::new(CapVec::new(), alloc);
        main_job.order.make(&mut worker_maker, &crate::code_pool::PoolGrant::for_tests(main_job.proof), main_job.name.as_slice(), &mut main_entry).expect("make MAIN");
        let mut callees = Covariant::new(CapVec::new(), alloc);
        let mut cached_ready = Covariant::new(CapVec::new(), alloc);
        assert!(must_ok(
            lazy.finish_pooled_symbol(main_sym.0, main_entry.as_slice(), None, None, Some(&pgo), 136, shared, &mut callees, &mut cached_ready),
            "finish MAIN",
        ));
        let a_pos = callees.iter().position(|(j, _)| j.symbol == symbol_of(A).0).expect("A prefetched");
        let a_job = callees.remove_shift(a_pos).0;

        let mut a_entry = EntryBuffer::new(CapVec::new(), alloc);
        a_job.order.make(&mut worker_maker, &crate::code_pool::PoolGrant::for_tests(a_job.proof), a_job.name.as_slice(), &mut a_entry).expect("make A");
        let mut a_callees = Covariant::new(CapVec::new(), alloc);
        assert!(must_ok(
            lazy.finish_pooled_symbol(a_job.symbol, a_entry.as_slice(), None, None, Some(&pgo), 136, shared, &mut a_callees, &mut cached_ready),
            "finish speculative A",
        ));
        if leaf_weight < crate::pgo_store::PGO_OPT_PROMOTE_THRESHOLD {
            assert!(
                a_callees.is_empty(),
                "speculative completion must skip weight={leaf_weight} (< PGO_OPT_PROMOTE_THRESHOLD) LEAF"
            );
            assert!(!lazy.has_in_flight(symbol_of(LEAF).0));
        } else {
            assert_eq!(a_callees.len(), 1, "speculative completion must prefetch hot PGO-weighted LEAF");
            assert_eq!(a_callees[0].0.symbol, symbol_of(LEAF).0);
            assert_eq!(a_callees[0].1, leaf_weight);
        }
        must_ok(lazy.withdraw_all_in_flight(), "withdraw");
    }
}

#[test]
fn cold_prefetch_caps_fanout_and_skips_giant_items_while_pgo_bypasses_size_gate() {
    const ROOT: u128 = 0x8000;
    const BASE: u128 = 0x8100;
    const TOTAL_CALLEES: usize = 10;
    const SECOND_ROOT: u128 = 0x8001;
    const SECOND_BASE: u128 = 0x8200;

    assert_eq!(cold_spec_limit(136), 68, "18-core spec_limit=136 must derive spec_limit/2 = 68 cold headroom");
    assert_eq!(cold_spec_limit(64), 32);
    assert_eq!(cold_spec_limit(32), COLD_PREFETCH_FANOUT);
    assert_eq!(cold_spec_limit(4), 4);
    assert_eq!(cold_spec_limit(2), 2);

    struct SizedForm;
    impl Form for SizedForm {
        fn declared(&self, entry: &[u8], out: &mut DeclaredList<'_>) -> Result<(), EntryError> {
            let mut at = 0;
            while at + 20 <= entry.len() {
                let item = u128::from_le_bytes(entry[at..at + 16].try_into().expect("item"));
                let len = bstd::int::idx(u32::from_le_bytes(entry[at + 16..at + 20].try_into().expect("len")));
                let name = &entry[at + 20..at + 20 + len];
                out.push(ItemKey(item), name);
                at += 20 + len;
            }
            Ok(())
        }
    }
    static SIZED_FORM: SizedForm = SizedForm;

    struct SizedStart {
        roots: [(u128, [u8; 20]); 2],
    }
    impl Start for SizedStart {
        fn head(&self) -> StartHead {
            StartHead {
                line: EntryLine { form: LineForm::Unit, symbol: CodeSymbol(symbol_of(ROOT).0) },
                personality: None,
            }
        }
        fn root_count(&self) -> usize {
            self.roots.len()
        }
        fn root_row(&self, i: usize) -> (ItemKey, &[u8]) {
            (ItemKey(self.roots[i].0), &self.roots[i].1)
        }
        fn maker_entry(&self) -> Option<ItemKey> {
            Some(ItemKey(ROOT))
        }
        fn special(&self, _: &CodeSymbol, _: &Builder, _: &mut dyn CodeStore, _: Alloc<'_>) -> Result<Option<SpecialMade>, ParentError> {
            Ok(None)
        }
    }

    struct SizedIds {
        reads: [Read; 1],
    }
    impl BodyIds for SizedIds {
        fn body_check(&self, item: ItemKey) -> Option<BodyId<'_>> {
            Some(BodyId {
                key: blaze_ids::ContentId::of("sized fanout test body", &item.0.to_le_bytes()),
                reads: &self.reads,
            })
        }
        fn today(&self, fact: &[u8; 32]) -> Option<[u8; 32]> {
            (*fact == FACT).then_some(DIGEST)
        }
        fn crate_fact(&self, _: ItemKey) -> Option<Read> {
            Some(self.reads[0])
        }
    }
    impl Gate for SizedIds {
        fn runnable(&self, item: ItemKey) -> Result<Runnable, NotRunnable> {
            Checked::Clean.runs(item)
        }
    }

    struct SizedMaker;
    impl Make for SizedMaker {
        type Error = RunError;
        type Grant = crate::code_pool::PoolGrant<Runnable>;
        fn make(&mut self, _: &Self::Grant, tabled: ItemKey, _: &[u8], entry: &mut EntryBuffer<'_>) -> Result<(), RunError> {
            with alloc = entry.get().1 {
                if tabled.0 == ROOT {
                    for i in 0..TOTAL_CALLEES {
                        let callee = BASE + bstd::int::Cast::<usize, u128>::widen(i);
                        let n = name_of(callee);
                        entry.extend_from_slice(&callee.to_le_bytes());
                        entry.extend_from_slice(&u32::try_from(n.len()).expect("fixture length").to_le_bytes());
                        entry.extend_from_slice(&n);
                    }
                } else if tabled.0 == SECOND_ROOT {
                    for i in 0..4usize {
                        let callee = SECOND_BASE + bstd::int::Cast::<usize, u128>::widen(i);
                        let n = name_of(callee);
                        entry.extend_from_slice(&callee.to_le_bytes());
                        entry.extend_from_slice(&u32::try_from(n.len()).expect("fixture length").to_le_bytes());
                        entry.extend_from_slice(&n);
                    }
                }
                entry.extend_from_slice(&tabled.0.to_le_bytes());
            }
            Ok(())
        }
        fn make_static(&mut self, _: &Self::Grant, _: ItemKey, _: &mut EntryBuffer<'_>) -> Result<(), RunError> {
            Ok(())
        }
        fn make_thread_local(&mut self, _: &Self::Grant, _: ItemKey, _: &mut EntryBuffer<'_>) -> Result<(), RunError> {
            Ok(())
        }
        fn verify(&mut self, _: ItemKey, _: &[u8], _: &[u8]) -> Result<Option<blaze_ladder::code_records::reads::Verdict>, RunError> {
            Ok(None)
        }
    }

    struct SizedFront;
    impl Publication for SizedFront {
        fn for_publication(&mut self, _: [u8; 32], _: &[u8], _: bool, _: &mut Covariant<'_, CapVec<u8>>) -> Result<bool, ParentError> {
            Ok(false)
        }
    }
    impl Front for SizedFront {
        type Start = SizedStart;
        type Ids = SizedIds;
        type Maker = SizedMaker;
        fn start(&mut self) -> Result<SizedStart, ParentError> {
            Ok(SizedStart { roots: [(ROOT, name_of(ROOT)), (SECOND_ROOT, name_of(SECOND_ROOT))] })
        }
        fn ids(&mut self) -> Result<SizedIds, ParentError> {
            Ok(SizedIds { reads: [Read { fact: FACT, digest: DIGEST }] })
        }
        fn maker(&mut self, _: &SizedStart, _: &SizedIds) -> Result<SizedMaker, ParentError> {
            Ok(SizedMaker)
        }
        fn form(&self) -> &dyn Form {
            &SIZED_FORM
        }
        fn record_of<'e>(&self, entry: &'e [u8]) -> Result<&'e [u8], EntryError> {
            Ok(entry)
        }
        fn statics_named(&self, _: &[u8], _: &mut Covariant<'_, CapVec<Symbol>>) -> Result<(), EntryError> {
            Ok(())
        }
        fn each_vtable(&self, _: [u8; 32], _: &[u8], _: &mut dyn FnMut(Symbol, &[u8]) -> Result<(), ParentError>) -> Result<(), ParentError> {
            Ok(())
        }
        fn item_text_bytes(&mut self, item: ItemKey) -> Option<usize> {
            // Callees 0 and 1 are giant (> 4096 bytes), callee 2 is right at boundary (4096),
            // and remaining callees are small (256 bytes).
            if item.0 == BASE || item.0 == BASE + 1 {
                Some(COLD_SPEC_MAX_TEXT_BYTES + 1024)
            } else if item.0 == BASE + 2 {
                Some(COLD_SPEC_MAX_TEXT_BYTES)
            } else {
                Some(256)
            }
        }
    }

    let io = Io::simulated(SimWorld::new(31, Limits::USUAL));
    let cx = io.cx(BUDGET, TASK_FRAME).expect("cx");
    let heap = blaze_own::testing::heap();
    let shared = heap.shared();
    let frame = bstd::mem::Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("frame");
    let erased = blaze_own::Erased::new(&frame);
    let alloc = erased.handle();

    // 1. Cold run (`pgo_weights = None`): giant callees 0 & 1 are skipped (> 4096 bytes),
    //    boundary callee 2 (4096 bytes) is included, fanout stops at COLD_PREFETCH_FANOUT = 4,
    //    and a second Demand cannot exceed total `cold_spec_limit`.
    {
        let mut store = MemoryStore::new_in(alloc);
        let mut folder = ToyFolder::default();
        let mut lazy = Lazy::new(&cx, SizedFront, &mut folder, &mut store, builder(), alloc);
        lazy.make_by(Codes::Pooled);

        let root_sym = symbol_of(ROOT);
        let PooledLookup::Begun(root_job) = must_ok(lazy.begin_pooled_demand(&root_sym, shared), "begin ROOT") else {
            panic!("expected Begun(ROOT)");
        };
        let mut worker = SizedMaker;
        let mut root_entry = EntryBuffer::new(CapVec::new(), alloc);
        root_job.order.make(&mut worker, &crate::code_pool::PoolGrant::for_tests(root_job.proof), root_job.name.as_slice(), &mut root_entry).expect("make ROOT");

        let mut callees = Covariant::new(CapVec::new(), alloc);
        let mut cached_ready = Covariant::new(CapVec::new(), alloc);
        assert!(must_ok(
            lazy.finish_pooled_symbol(root_sym.0, root_entry.as_slice(), None, None, None, 4, shared, &mut callees, &mut cached_ready),
            "finish ROOT",
        ));
        assert_eq!(callees.len(), 4, "cold demand prefetch must cap fanout at cold_spec_limit(4)=4");
        let got: std::vec::Vec<[u8; 32]> = callees.iter().map(|(j, _)| j.symbol).collect();
        let expected = [
            symbol_of(BASE + 2).0,
            symbol_of(BASE + 3).0,
            symbol_of(BASE + 4).0,
            symbol_of(BASE + 5).0,
        ];
        assert_eq!(got.as_slice(), &expected, "giant items (> COLD_SPEC_MAX_TEXT_BYTES) must be skipped while boundary + 3 small items prefetch");
        assert!(!lazy.has_in_flight(symbol_of(BASE).0), "giant callee 0 must wait until demanded");
        assert!(!lazy.has_in_flight(symbol_of(BASE + 1).0), "giant callee 1 must wait until demanded");

        // With 4 cold speculative jobs already in flight and `cold_spec_limit(4) == 4`,
        // finishing a second Demand must not add any further cold speculative jobs!
        let second_sym = symbol_of(SECOND_ROOT);
        let PooledLookup::Begun(second_job) = must_ok(lazy.begin_pooled_demand(&second_sym, shared), "begin SECOND_ROOT") else {
            panic!("expected Begun(SECOND_ROOT)");
        };
        let mut second_entry = EntryBuffer::new(CapVec::new(), alloc);
        second_job.order.make(&mut worker, &crate::code_pool::PoolGrant::for_tests(second_job.proof), second_job.name.as_slice(), &mut second_entry).expect("make SECOND_ROOT");
        let mut second_callees = Covariant::new(CapVec::new(), alloc);
        assert!(must_ok(
            lazy.finish_pooled_symbol(second_sym.0, second_entry.as_slice(), None, None, None, 4, shared, &mut second_callees, &mut cached_ready),
            "finish SECOND_ROOT",
        ));
        assert!(second_callees.is_empty(), "total cold in-flight speculative jobs must respect cold_spec_limit");
        must_ok(lazy.withdraw_all_in_flight(), "withdraw");
    }

    // 1b. On an 18-core Mac (`spec_limit = 136`, `cold_spec_limit = 17`), a cold Demand fans out
    //     past 4 up to `cold_spec_limit` (all 8 non-giant callees in this fixture) to feed idle workers!
    {
        let mut store = MemoryStore::new_in(alloc);
        let mut folder = ToyFolder::default();
        let mut lazy = Lazy::new(&cx, SizedFront, &mut folder, &mut store, builder(), alloc);
        lazy.make_by(Codes::Pooled);

        let root_sym = symbol_of(ROOT);
        let PooledLookup::Begun(root_job) = must_ok(lazy.begin_pooled_demand(&root_sym, shared), "begin ROOT") else {
            panic!("expected Begun(ROOT)");
        };
        let mut worker = SizedMaker;
        let mut root_entry = EntryBuffer::new(CapVec::new(), alloc);
        root_job.order.make(&mut worker, &crate::code_pool::PoolGrant::for_tests(root_job.proof), root_job.name.as_slice(), &mut root_entry).expect("make ROOT");

        let mut callees = Covariant::new(CapVec::new(), alloc);
        let mut cached_ready = Covariant::new(CapVec::new(), alloc);
        assert!(must_ok(
            lazy.finish_pooled_symbol(root_sym.0, root_entry.as_slice(), None, None, None, 136, shared, &mut callees, &mut cached_ready),
            "finish ROOT 18-core",
        ));
        assert_eq!(callees.len(), TOTAL_CALLEES - 2, "18-core cold Demand must fan out up to cold_spec_limit(136)=17, skipping only giant callees 0 & 1");
        must_ok(lazy.withdraw_all_in_flight(), "withdraw");
    }

    // 2. PGO-weighted run (`pgo_weights = Some`): hot giant callee 0 (`5000 >= threshold`)
    //    bypasses the cold size gate, whereas cold giant callee 1 (`100 < threshold`)
    //    stays gated by `COLD_SPEC_MAX_TEXT_BYTES`!
    {
        let mut store = MemoryStore::new_in(alloc);
        let mut folder = ToyFolder::default();
        let mut lazy = Lazy::new(&cx, SizedFront, &mut folder, &mut store, builder(), alloc);
        lazy.make_by(Codes::Pooled);

        let mut pgo: ByHash<[u8; 32], u64, Alloc<'_>> = ByHash::new_in(alloc);
        pgo.insert(symbol_of(BASE).0, 5000);
        pgo.insert(symbol_of(BASE + 1).0, 100);
        for i in 2..TOTAL_CALLEES {
            pgo.insert(
                symbol_of(BASE + bstd::int::Cast::<usize, u128>::widen(i)).0,
                crate::pgo_store::PGO_OPT_PROMOTE_THRESHOLD + bstd::int::Cast::<usize, u64>::widen(i) * 100,
            );
        }

        let root_sym = symbol_of(ROOT);
        let PooledLookup::Begun(root_job) = must_ok(lazy.begin_pooled_demand(&root_sym, shared), "begin ROOT") else {
            panic!("expected Begun(ROOT)");
        };
        let mut worker = SizedMaker;
        let mut root_entry = EntryBuffer::new(CapVec::new(), alloc);
        root_job.order.make(&mut worker, &crate::code_pool::PoolGrant::for_tests(root_job.proof), root_job.name.as_slice(), &mut root_entry).expect("make ROOT");

        let mut callees = Covariant::new(CapVec::new(), alloc);
        let mut cached_ready = Covariant::new(CapVec::new(), alloc);
        assert!(must_ok(
            lazy.finish_pooled_symbol(root_sym.0, root_entry.as_slice(), None, None, Some(&pgo), 136, shared, &mut callees, &mut cached_ready),
            "finish ROOT with PGO",
        ));
        assert_eq!(callees.len(), TOTAL_CALLEES - 1, "hot PGO callees bypass cold cap while cold giant callee 1 is skipped");
        assert_eq!(callees[0].0.symbol, symbol_of(BASE).0, "highest-PGO giant callee 0 must be ranked #1");
        assert_eq!(callees[0].1, 5000);
        assert!(
            !callees.iter().any(|(j, _)| j.symbol == symbol_of(BASE + 1).0),
            "cold-weight (< PGO_OPT_PROMOTE_THRESHOLD) giant callee 1 must remain gated by COLD_SPEC_MAX_TEXT_BYTES"
        );
        must_ok(lazy.withdraw_all_in_flight(), "withdraw");
    }
}

struct OptFront<'t> {
    inner: ToyFront<'t>,
    opt_map: std::collections::BTreeMap<[u8; 32], std::vec::Vec<u8>>,
    opt_values: std::collections::BTreeMap<[u8; 32], std::vec::Vec<u8>>,
    hits: Cell<usize>,
    probed: RefCell<std::vec::Vec<Symbol>>,
}

impl Publication for OptFront<'_> {
    fn for_publication(&mut self, symbol: [u8; 32], record: &[u8], no_personality: bool, values: &mut Covariant<'_, CapVec<u8>>) -> Result<bool, ParentError> {
        if let Some(vals) = self.opt_values.get(&symbol)
            && blaze_tier::record::read(record).is_ok_and(|v| v.position_slots() != 0)
        {
            with alloc = values.get().1 { values.extend_from_slice(vals.as_slice()); }
            return Ok(false);
        }
        self.inner.for_publication(symbol, record, no_personality, values)
    }
}

impl<'t> Front for OptFront<'t> {
    type Start = ToyStart;
    type Ids = ToyIds;
    type Maker = ToyMaker<'t>;

    fn start(&mut self) -> Result<ToyStart, ParentError> {
        self.inner.start()
    }
    fn ids(&mut self) -> Result<ToyIds, ParentError> {
        self.inner.ids()
    }
    fn maker(&mut self, start: &ToyStart, ids: &ToyIds) -> Result<ToyMaker<'t>, ParentError> {
        self.inner.maker(start, ids)
    }
    fn form(&self) -> &dyn Form {
        self.inner.form()
    }
    fn record_of<'e>(&self, entry: &'e [u8]) -> Result<&'e [u8], EntryError> {
        self.inner.record_of(entry)
    }
    fn statics_named(&self, entry: &[u8], out: &mut Covariant<'_, CapVec<Symbol>>) -> Result<(), EntryError> {
        self.inner.statics_named(entry, out)
    }
    fn each_vtable(&self, symbol: [u8; 32], entry: &[u8], each: &mut dyn FnMut(Symbol, &[u8]) -> Result<(), ParentError>) -> Result<(), ParentError> {
        self.inner.each_vtable(symbol, entry, each)
    }
    fn opt_record_for<'b>(
        &mut self,
        symbol: Symbol,
        _base_key: CodeKey,
        _baseline: &dyn Fn(&[u8; 32]) -> Option<[u8; 32]>,
        out: &'b mut Covariant<'_, CapVec<u8>>,
    ) -> Result<Option<VerifiedRecordBytes<'b>>, ParentError>
    where
        Self: 'b,
    {
        self.probed.borrow_mut().push(symbol);
        if let Some(bytes) = self.opt_map.get(&symbol.0) {
            self.hits.set(self.hits.get() + 1);
            with alloc = out.get().1 { out.extend_from_slice(bytes.as_slice()); }
            let view = blaze_tier::record::read(out.as_slice())
                .map_err(|why| ParentError::Decode { symbol: symbol.0, why })?;
            Ok(Some(view.verified_bytes()))
        } else {
            Ok(None)
        }
    }
}

#[test]
fn a_vtable_pointer_can_supply_identical_bytes_under_a_different_symbol() {
    use crate::run_bytes::RunBytes;
    use blaze_ladder::code_records::CodeClass;

    let alloc = blaze_own::testing::heap().alloc();
    let mut store = MemoryStore::new_in(alloc);
    let (calls, starts) = (Cell::new(0), Cell::new(0));
    let front = ToyFront { calls: &calls, starts: &starts, clean: true, root: DYN };
    let mut entry = Covariant::new(CapVec::new(), alloc);
    with alloc = alloc {
        static_rows(DYN, |bytes| entry.extend_from_slice(bytes));
        entry.extend_from_slice(&DYN.to_le_bytes());
    }
    let under = content_key(&entry);
    store.put(CodeClass::Program, under, &entry).expect("carrier");
    let bytes = W.to_le_bytes();
    let record = RecordId(blaze_blake3::hash(&bytes));
    let mut folder = RunBytes::new(alloc);
    folder.kept(record, Kept::Vtable { under }, &mut store).expect("pointer");
    assert!(folder.ahead(vtable_of(W + 1), &record, None, &front, &store).expect("alias"));
    assert_eq!(folder.take().each().next(), Some((record, bytes.as_slice())));
}

#[test]
fn startup_cycle_checks_inlined_baselines_and_keeps_unavailable_targets_at_baseline() {
    use blaze_code::record::Word;
    use blaze_ladder::code_records::CodeClass;
    use blaze_ladder::run::make_one::export_lto::LtoProducerId;
    use blaze_tier::record::{DeclaredKind, DeclaredRow};
    use crate::boot_image::{self, Geometry, ImageView, SLOT_FLAG_OPT};
    use crate::own_process::{TierUpFront, portable_opt_machine, save_opt_cas_with_inlined};

    const C: u128 = 0xA010;
    const D: u128 = 0xA011;
    let io = Io::simulated(SimWorld::new(51, Limits::USUAL));
    let cx = io.cx(BUDGET, TASK_FRAME).expect("cx");
    let alloc = blaze_own::testing::heap().alloc();
    let settings = StoreSettings { trusted_writer: crate::store::TRUSTED_BUILDER, ..StoreSettings::default() };
    let mut cfg = config(FileName::new("store").expect("dir"), &settings, Facts { boot: Some(1), nonce: 19 }, alloc);
    cfg.liveness = Liveness::Reached;
    let lent = open(Sim::new(52, Faults::default()), cfg, alloc).expect("open opt store");
    let isa = builder().isa;
    let machine = portable_opt_machine(isa);
    let producer = crate::producers::lto_producer_id(&builder()).expect("LTO producer");
    let (calls, starts) = (Cell::new(0), Cell::new(0));
    let front = |id| TierUpFront::new(ToyFront { calls: &calls, starts: &starts, clean: true, root: A }, &lent, isa, machine, id, alloc);
    let mut store = MemoryStore::new_in(alloc);
    let declare_call = |code: &mut Emitted<'_>, target| with alloc = alloc {
        code.relro.resize(8, 0);
        let symbol = CodeSymbol(symbol_of(target).0);
        code.targets.push(Target { space: Space::Func, symbol });
        code.words.push(Word { at: 0, target: 0, addend: 0 });
        code.declared.push(DeclaredRow { symbol, kind: DeclaredKind::Instance, item: target, at: 0, len: 20 });
        code.text.extend_from_slice(&name_of(target));
    };
    let mut baseline = |item, instruction: u32| with alloc = alloc {
        let mut code = Emitted::new_in(alloc);
        code.code.extend_from_slice(&instruction.to_le_bytes());
        code.code.extend_from_slice(&0xd65f_03c0u32.to_le_bytes());
        if item == A {
            declare_call(&mut code, B);
        } else if item == D {
            declare_call(&mut code, SHOUT);
        }
        let bytes = record::encoded(&record::seal(code).expect("baseline"), alloc);
        let key = CodeKey(blaze_ids::ContentId::of("startup test baseline", bytes.as_slice()));
        store.put(CodeClass::Program, key, bytes.as_slice()).expect("put baseline");
        Row { symbol: symbol_of(item), key, record: RecordId(blaze_blake3::hash(bytes.as_slice())) }
    };
    let a = baseline(A, 0xd280_0020);
    let b = baseline(B, 0xd280_0040);
    let c = baseline(C, 0xd280_0060);
    let d = baseline(D, 0xd280_00a0);
    let changed_b = baseline(B, 0xd280_0080);
    let rows = [a, b, c];
    let head = StartHead { line: EntryLine { form: LineForm::Unit, symbol: CodeSymbol(a.symbol.0) }, personality: None };
    let mut roots = Covariant::new(CapVec::new(), alloc);
    let mut optimized = ByHash::new_in(alloc);
    // A retains a recursive edge to inlined B. Both LEAF and SHOUT are cold.
    // D declares SHOUT in its baseline. C's opt-only LEAF edge must fail.
    for (row, target) in [(a, B), (b, A), (c, LEAF), (d, SHOUT), (changed_b, A)] {
        let mut code = Emitted::new_in(alloc);
        with alloc = alloc { code.code.extend_from_slice(&0xd65f_03c0u32.to_le_bytes()); }
        declare_call(&mut code, target);
        let bytes = record::encoded(&record::seal(code).expect("optimized function"), alloc);
        let deps = [(b.symbol.0, [0x55; 32])];
        assert!(save_opt_cas_with_inlined(
            &lent, row.symbol.0, row.key.0.0, isa, machine.features, producer, bytes.as_slice(),
            if row == a { &deps } else { &[] },
            |sym| (*sym == b.symbol.0).then_some(b.key.0.0), &mut roots, alloc,
        ).expect("save opt"));
        optimized.insert(row.key.0.0, RecordId(blaze_blake3::hash(bytes.as_slice())));
    }
    assert_eq!(roots.len(), 6, "five code pointers and the BZSI manifest");
    // Only A and D executed. A needs B's inline proof and a call slot.
    // C was speculative too, but nothing needs it. The A/B cycle terminates.
    let mut c_bytes = Covariant::new(CapVec::new(), alloc);
    let mut overrides = {
        let mut needs = Needs::new(alloc);
        for row in [a, d, b, c] {
            let slot = needs.slot_of(row.symbol).expect("declare");
            needs.enter(row.symbol, Met::Published { slot, record: row.record, key: Some(row.key) }).expect("publish");
            if row == a || row == d {
                needs.first_answer(row, &[]).expect("executed");
            } else {
                needs.speculated.insert(row.symbol.0, SpecGroup { row, named: Covariant::new(CapVec::new(), alloc) });
            }
        }
        let folder = crate::run_bytes::Chosen::Inline(crate::run_bytes::RunBytes::new(alloc));
        let mut lazy = Lazy::new(&cx, front(producer), folder, &mut store, builder(), alloc);
        let mut selected = ByHash::new_in(alloc);
        assert!(crate::own_process::scan_exit_image(
            &mut lazy, &mut needs, cx.frame(), &mut roots, &mut selected,
        ).expect("close inline and cold edges"));
        assert_eq!(selected.len(), 3);
        assert_eq!(selected.get(&a.symbol.0).expect("caller").inlined, &[(b.symbol.0, b.key.0.0)]);
        assert_eq!(needs.start_tally(Built::No, ListHeld::Today).answered, 2);
        assert_eq!(first_lines(&needs), [Line::Code(a), Line::Code(d), Line::Code(b)]);
        assert!(!needs.is_executed(&b.symbol.0));
        assert!(!needs.is_executed(&c.symbol.0));
        assert!(lazy.is_cold());
        selected
    };
    let encode = |lines: &[Line]| {
        let mut bytes = with alloc = alloc { CapScratch::new() };
        with alloc = alloc { start_list::encode_lines(&LISTED, head, lines, &mut bytes) }.expect("encode baseline list");
        bytes
    };
    let other_producer = LtoProducerId::from_parts([0x17; 32], b"changed driver", b"test");
    // B's new key has its own valid override. Only A's dependency check should fail.
    for (current, id, preloaded) in [(rows, producer, 2), ([a, changed_b, c], producer, 1), (rows, other_producer, 0)] {
        let list = encode(&current.map(Line::Code));
        let mut lazy = Lazy::new(&cx, front(id), crate::run_bytes::RunBytes::new(alloc), &mut store, builder(), alloc);
        let mut needs = Needs::new(alloc);
        let mut kept = with alloc = alloc { CapScratch::new() };
        let mut out = wire_out(alloc);
        ahead_of(Some(today_rows(&list, alloc)), &mut lazy, &mut needs, &mut kept, &mut out).expect("wire placement");
        let loaded = lazy.image_sources().0;
        assert_eq!(loaded.loaded_opt_count(), preloaded);
        for row in current {
            let selected = id == producer && (row.symbol == b.symbol || (row == a && current[1] == b));
            assert_eq!(loaded.is_opt_served_on_first_need(&row.symbol.0), selected);
            let expected = if selected { *optimized.get(&row.key.0.0).expect("saved opt") } else { row.record };
            assert_eq!(needs.published_record(&row.symbol.0), Some(expected));
            assert_eq!(needs.symbol_slot_key(&row.symbol.0).map(|(_, key)| key), Some(row.key));
        }
        assert!(frames(&out).iter().all(|frame| !frame.starts_with("Promote ")));
        assert_eq!(encode(&first_lines(&needs)).as_slice(), list.as_slice());
    }

    let rows = [a, b, c, d];
    let list = encode(&rows.map(Line::Code));
    let groups = today_groups(&list, alloc);
    let mut reader = front(producer);
    // Keep the actual scan's inline proofs. Supply C separately to exercise
    // the builder's independent rejection of an opt-only declaration.
    let proof = reader.opt_record_for(c.symbol, c.key, &|_| None, &mut c_bytes)
        .expect("read C").expect("cached C");
    overrides.insert(c.symbol.0, boot_image::OptOverride::new(c, &[], proof, &[]));
    let geometry = Geometry::for_page_size(16_384).expect("geometry");
    // A can declare a cold call to B, but that cannot prove B's inlined body.
    let mut prefix = with alloc = alloc { crate::guarded::Scratch::new() };
    let projected = boot_image::build_from_today_groups_with_opt(
        head, &groups[..1], &reader, &store, Some(&overrides), None, geometry, true, alloc, &mut prefix,
    ).expect("build A without B's proof");
    assert!(projected.built);
    let projected = ImageView::verify(&prefix).expect("verify projected image");
    assert_eq!(projected.header.opt_slot_count, 0);
    assert_eq!(projected.slot(0).record_id, a.record.0);
    let changed = encode(&[Line::Code(a), Line::Code(changed_b)]);
    let changed_groups = today_groups(&changed, alloc);
    let mut stale = with alloc = alloc { crate::guarded::Scratch::new() };
    boot_image::build_from_today_groups_with_opt(
        head, &changed_groups, &reader, &store, Some(&overrides), None, geometry, false, alloc, &mut stale,
    ).expect("project onto changed baselines");
    let stale = ImageView::verify(&stale).expect("verify changed image");
    assert_eq!(stale.header.opt_slot_count, 0, "neither an old caller nor an old inline proof may cross keys");
    let mut image = with alloc = alloc { crate::guarded::Scratch::new() };
    let built = boot_image::build_from_today_groups_with_opt(
        head, &groups, &reader, &store, Some(&overrides), None, geometry, false, alloc, &mut image,
    ).expect("build image");
    assert!(built.built);
    assert_eq!(built.omitted, 0, "unavailable opt target must keep the baseline group");
    let key = boot_image::ImageKey::full(&LISTED, head, &list, geometry, isa, None);
    let record = blaze_launch_rt::bzex::ImageRecord::new(&image);
    let extent = record.extent();
    let saved = boot_image::save_record(&lent, key, record).expect("publish image");
    assert_eq!(saved.record.0.0, extent.id.0);
    assert!(lent.needs_commit());
    lent.commit().expect("commit image and opt records");
    assert!(!lent.needs_commit());
    for _ in 2..=3 {
        let (keys, bytes) = boot_image::load_cas(&lent, key).expect("read image").expect("image hit");
        assert_eq!(keys, saved);
        let view = ImageView::verify(bytes).expect("verify image");
        assert_eq!(view.header.opt_slot_count, 3);
        let cold = (0..view.slot_count()).map(|i| view.slot(i))
            .find(|slot| slot.symbol == symbol_of(SHOUT).0).expect("declared cold target");
        assert_eq!(cold.code_off, boot_image::NONE_U32);
        assert!((0..view.slot_count()).all(|i| view.slot(i).symbol != symbol_of(LEAF).0));
        let mut needs = Needs::new(alloc);
        needs.load_boot_image(&view, &groups).expect("load image");
        for row in rows {
            let (slot, baseline) = needs.symbol_slot_key(&row.symbol.0).expect("placed group");
            assert_eq!(baseline, row.key);
            let entry = view.slot(usize::try_from(slot.0).expect("slot index"));
            assert_eq!(entry.flags & SLOT_FLAG_OPT != 0, row != c);
            let expected = if row == c { row.record } else { *optimized.get(&row.key.0.0).expect("saved opt") };
            assert_eq!(needs.published_record(&row.symbol.0), Some(expected));
        }
        assert_eq!(encode(&first_lines(&needs)).as_slice(), list.as_slice());
        assert!(!lent.needs_commit(), "reusing the committed image staged a write");
    }
    assert_eq!((calls.get(), starts.get()), (0, 0));
}

#[test]
fn cached_opt_records_wait_for_static_data_on_demand_and_replay() {
    let io = Io::simulated(SimWorld::new(37, Limits::USUAL));
    let cx = io.cx(BUDGET, TASK_FRAME).expect("cx");
    let frame = bstd::mem::Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("frame");
    let erased = blaze_own::Erased::new(&frame);
    let alloc = erased.handle();
    let mut store = MemoryStore::new_in(alloc);
    let mut folder = ToyFolder::default();
    let (calls, starts) = (Cell::new(0), Cell::new(0));

    let mut opt = Emitted::new_in(alloc);
    with alloc = alloc {
        opt.code.extend_from_slice(&0xd65f_03c0u32.to_le_bytes()); // ret
        opt.relro.extend_from_slice(&[0; 8]);
        let target = opt.target(Target { space: Space::Static, symbol: blaze_ladder::symbols::static_symbol(ItemKey(T)) });
        opt.relocs.push(Reloc { at: 0, in_relro: true, kind: RelocKind::Abs64, target, addend: 0 });
    }
    record::declare(&mut opt, &BasicDeclares).expect("declare opt static");
    let opt_bytes = record::encoded(&record::seal(opt).expect("seal opt static"), alloc);
    let opt_id = RecordId(blaze_blake3::hash(opt_bytes.as_slice()));

    let front = || OptFront {
        inner: ToyFront { calls: &calls, starts: &starts, clean: true, root: HUB },
        opt_map: [HUB, ECHO, LEAF].into_iter().map(|item| (symbol_of(item).0, opt_bytes.as_slice().to_vec())).collect(),
        opt_values: std::collections::BTreeMap::new(),
        hits: Cell::new(0),
        probed: RefCell::new(std::vec::Vec::new()),
    };
    let mut out = wire_out(alloc);
    let lines = {
        let mut lazy = Lazy::new(&cx, front(), &mut folder, &mut store, builder(), alloc);
        let mut needs = Needs::new(alloc);
        for item in [HUB, ECHO, LEAF] {
            assert!(needs.answer(Needed::Symbol(symbol_of(item)), &mut lazy, &mut out).expect("answer"));
        }
        assert_eq!(lazy.image_sources().0.hits.get(), 3);
        first_lines(&needs)
    };
    let rows: std::vec::Vec<Row> = lines.iter().copied().filter_map(|line| line.code()).collect();
    assert_eq!(rows.len(), 3);
    assert!(rows.iter().all(|row| row.record != opt_id));
    let published = |bytes: &[u8]| {
        let mut records = std::vec::Vec::new();
        let mut at = 0;
        while let Some((frame, len)) = split(&bytes[at..]).expect("wire frame") {
            if let (_, Down::Publish { record, .. }) = Down::decode(frame).expect("down frame") {
                records.push(record);
            }
            at += len;
        }
        records
    };
    // HUB cannot bring T. ECHO brings S and its dependency T in one batch. LEAF finds T placed.
    let expected = [rows[0].record, opt_id, opt_id];
    assert_eq!(published(&out), expected);
    assert_eq!(statics_before_publish(&out, &folder), Ok(3));

    let list = listed(&lines, alloc);
    let mut replay = wire_out(alloc);
    {
        let mut lazy = Lazy::new(&cx, front(), &mut folder, &mut store, builder(), alloc);
        let mut needs = Needs::new(alloc);
        let mut kept = with alloc = alloc { CapScratch::new() };
        ahead_of(Some(today_rows(&list, alloc)), &mut lazy, &mut needs, &mut kept, &mut replay).expect("replay");
        assert_eq!(lazy.image_sources().0.hits.get(), 3);
        assert_eq!(first_lines(&needs), lines);
    }
    assert_eq!(published(&replay), expected);
    assert_eq!(statics_before_publish(&replay, &folder), Ok(3));
}

#[test]
fn place_groups_loads_opt_records_including_positioned_and_preserves_canonical_start_list() {
    let io = Io::simulated(SimWorld::new(37, Limits::USUAL));
    let cx = io.cx(BUDGET, TASK_FRAME).expect("cx");
    let frame = bstd::mem::Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("frame");
    let erased = blaze_own::Erased::new(&frame);
    let alloc = erased.handle();
    let mut store = MemoryStore::new_in(alloc);

    // 1. Seed `-O0` entries for `MAIN`, `A`, and `B` into `store` and capture their canonical `Row`s.
    let (main_row, a_row, b_row) = {
        let (calls, starts) = (Cell::new(0), Cell::new(0));
        let mut lazy = Lazy::new(
            &cx,
            ToyFront { calls: &calls, starts: &starts, clean: true, root: MAIN },
            crate::run_bytes::RunBytes::new(alloc),
            &mut store,
            builder(),
            alloc,
        );
        let mut needs = Needs::new(alloc);
        let mut out = wire_out(alloc);
        assert!(needs.answer(Needed::Symbol(symbol_of(MAIN)), &mut lazy, &mut out).expect("answer MAIN"));
        assert!(needs.answer(Needed::Symbol(symbol_of(A)), &mut lazy, &mut out).expect("answer A"));
        assert!(needs.answer(Needed::Symbol(symbol_of(B)), &mut lazy, &mut out).expect("answer B"));
        let rows: std::vec::Vec<Row> = first_lines(&needs).into_iter().filter_map(|l| l.code()).collect();
        assert_eq!(rows.len(), 3);
        (rows[0], rows[1], rows[2])
    };

    // Build a start list where `MAIN` and `A` are position-free and `B` is positioned (`Values` row).
    let pos_values = [42u32.to_le_bytes(), 7u32.to_le_bytes()].concat();
    let mut lines: std::vec::Vec<Line> = std::vec![Line::Code(main_row), Line::Code(a_row)];
    lines.extend(start_list::Values::rows(&pos_values).map(Line::Values));
    lines.push(Line::Code(b_row));
    let list_bytes = listed(&lines, alloc);
    let today = today_rows(&list_bytes, alloc);

    // 2. Provide real sealed opt `CodeRecord`s for BOTH position-free `MAIN` AND positioned `B`
    //    (with a `Position` row resolved via `for_publication`); leave `A` without opt.
    let opt_main_bytes = with alloc = alloc {
        let mut rec = blaze_tier::record::Emitted::new_in(alloc);
        rec.code.extend_from_slice(&0xd280_0540u32.to_le_bytes()); // mov x0, #42
        rec.code.extend_from_slice(&0xd65f_03c0u32.to_le_bytes()); // ret
        let out = blaze_tier::record::encoded(&blaze_tier::record::seal(rec).expect("seal main opt"), alloc);
        out.as_slice().to_vec()
    };
    let opt_main_id = RecordId(blaze_blake3::hash(&opt_main_bytes));
    assert_ne!(opt_main_id, main_row.record, "opt record id must differ from canonical -O0 id");

    let opt_b_values = [99u32.to_le_bytes()].concat();
    let opt_b_bytes = with alloc = alloc {
        let mut rec = blaze_tier::record::Emitted::new_in(alloc);
        rec.code.extend_from_slice(&0xd280_0100u32.to_le_bytes()); // mov x0, #8
        rec.code.extend_from_slice(&0xd65f_03c0u32.to_le_bytes()); // ret
        rec.relro.extend_from_slice(&0u32.to_le_bytes());
        rec.position_slots.push(blaze_code::record::PositionRow {
            part: blaze_code::record::PositionPart::Relro,
            at: 0,
            item: 7,
            site: 1,
            field: blaze_code::record::PositionField::Line,
        });
        let out = blaze_tier::record::encoded(&blaze_tier::record::seal(rec).expect("seal positioned b opt"), alloc);
        out.as_slice().to_vec()
    };
    let opt_b_id = RecordId(blaze_blake3::hash(&opt_b_bytes));
    assert_ne!(opt_b_id, b_row.record, "opt positioned B record id must differ from -O0 id");

    let mut opt_map = std::collections::BTreeMap::new();
    opt_map.insert(main_row.symbol.0, opt_main_bytes.clone());
    opt_map.insert(b_row.symbol.0, opt_b_bytes.clone());
    let mut opt_values = std::collections::BTreeMap::new();
    opt_values.insert(b_row.symbol.0, opt_b_values.clone());

    let (calls, starts) = (Cell::new(0), Cell::new(0));
    let front = OptFront {
        inner: ToyFront { calls: &calls, starts: &starts, clean: true, root: MAIN },
        opt_map,
        opt_values,
        hits: Cell::new(0),
        probed: RefCell::new(std::vec::Vec::new()),
    };
    let mut lazy = Lazy::new(&cx, front, crate::run_bytes::RunBytes::new(alloc), &mut store, builder(), alloc);
    let mut needs = Needs::new(alloc);
    let mut kept = with alloc = alloc { CapScratch::new() };
    let mut out = wire_out(alloc);

    let _head = ahead_of(Some(today), &mut lazy, &mut needs, &mut kept, &mut out).expect("ahead_of");
    assert!(lazy.is_cold(), "place_groups opt replay must not build the front end");
    assert_eq!(kept.len(), 3, "all 3 groups must be placed");
    let (opt_front, _) = lazy.image_sources();
    assert_eq!(opt_front.hits.get(), 2, "both position-free MAIN and positioned B must record opt hits");
    assert!(
        opt_front.probed.borrow().contains(&b_row.symbol),
        "positioned group B must be probed for opt substitution"
    );

    // Inspect decoded wire frames: opt Publish for MAIN, -O0 Publish for A,
    // and opt Positioned with B's resolved opt values for B; zero wasted -O0 bytes sent for MAIN or B.
    let mut sent_bytes: std::collections::BTreeMap<[u8; 32], std::vec::Vec<u8>> = std::collections::BTreeMap::new();
    let mut published: std::vec::Vec<(Slot, RecordId)> = std::vec::Vec::new();
    let mut positioned: std::vec::Vec<(Slot, RecordId, std::vec::Vec<u8>)> = std::vec::Vec::new();
    let mut at = 0usize;
    while let Some((item, len)) = split(&out[at..]).expect("wire frame") {
        let (_, down) = Down::decode(item).expect("down frame");
        match down {
            Down::Bytes { record, part, .. } => {
                sent_bytes.entry(record.0).or_default().extend_from_slice(part);
            }
            Down::Publish { slot, record, .. } => published.push((slot, record)),
            Down::Positioned { slot, record, values, .. } => positioned.push((slot, record, values.to_vec())),
            Down::Declare { .. }
            | Down::Failed { .. }
            | Down::Personality { .. }
            | Down::Native { .. }
            | Down::Data { .. }
            | Down::ThreadLocals { .. }
            | Down::Hooks { .. }
            | Down::Promote { .. }
            | Down::SlotSig { .. }
            | Down::PatchSlot { .. }
            | Down::UpdateBlob { .. } => {}
        }
        at += len;
    }
    assert_eq!(sent_bytes.get(&opt_main_id.0), Some(&opt_main_bytes), "opt bytes for MAIN must be sent inline");
    assert_eq!(sent_bytes.get(&opt_b_id.0), Some(&opt_b_bytes), "opt bytes for positioned B must be sent inline");
    assert!(!sent_bytes.contains_key(&main_row.record.0), "superseded -O0 bytes for MAIN must not be sent");
    assert!(!sent_bytes.contains_key(&b_row.record.0), "superseded -O0 bytes for B must not be sent");
    assert_eq!(published, [(Slot(0), opt_main_id), (Slot(1), a_row.record)], "MAIN must publish opt id and A must publish -O0 id");
    assert_eq!(positioned, [(Slot(2), opt_b_id, opt_b_values)], "positioned B must publish opt Positioned frame with resolved opt values");

    // Persisted start list keeps canonical -O0 RecordIds AND canonical -O0 pos_values for B!
    assert_eq!(first_lines(&needs), lines, "start_list recorded by place_groups must retain canonical -O0 RecordIds and values");
    let mut repeat = wire_out(alloc);
    assert!(needs.try_answer_settled(Needed::Slot(Slot(0)), &mut repeat).expect("repeat MAIN"));
    let (item, _) = split(&repeat).expect("repeat frame").expect("one frame");
    let (_, down) = Down::decode(item).expect("decode repeat");
    assert!(
        matches!(down, Down::Publish { slot, record, .. } if slot == Slot(0) && record == opt_main_id),
        "repeat need for opt-placed MAIN must re-publish opt record id"
    );

    // An optimized payload can be byte-identical to its baseline. The certified values
    // then serve both roles, even if the override supplies different coordinates.
    let same_record = OptOverride {
        record: b_row.record,
        values: with alloc = alloc { Covariant::new(CapVec::from_slice(&[0; 8]), alloc) },
        named: Covariant::new(CapVec::new(), alloc),
    };
    let mut same = Needs::new(alloc);
    let mut wire = wire_out(alloc);
    same.place_ahead_with_records(kept.as_slice(), &[None, None, Some(same_record)], &mut wire)
        .expect("same-record placement");
    assert_eq!(same.start_tally(Built::No, ListHeld::Today).positioned, 1);
    assert_eq!(first_lines(&same), lines);
}

const S_MAIN: u128 = 0x9100;
const S_A: u128 = 0x9101;
const S_B: u128 = 0x9102;
const S_LEAF: u128 = 0x9103;
const S_STATIC: u128 = 0x9199;

fn snow_static_symbol() -> Symbol {
    Symbol(blaze_ladder::symbols::static_symbol(ItemKey(S_STATIC)).0)
}

struct SnowForm;
impl Form for SnowForm {
    fn declared(&self, entry: &[u8], out: &mut DeclaredList<'_>) -> Result<(), EntryError> {
        let item = u128::from_le_bytes(entry[..16].try_into().expect("item"));
        match item {
            S_MAIN => {
                out.push(ItemKey(S_A), &name_of(S_A));
                out.push(ItemKey(S_B), &name_of(S_B));
            }
            S_A | S_B => {
                out.push(ItemKey(S_LEAF), &name_of(S_LEAF));
                out.push_static(ItemKey(S_STATIC));
            }
            _ => {}
        }
        Ok(())
    }
}
static SNOW_FORM: SnowForm = SnowForm;

struct SnowStart {
    root_name: [u8; 20],
}
impl Start for SnowStart {
    fn head(&self) -> StartHead {
        StartHead {
            line: EntryLine { form: LineForm::Unit, symbol: CodeSymbol(symbol_of(S_MAIN).0) },
            personality: None,
        }
    }
    fn root_count(&self) -> usize {
        1
    }
    fn root_row(&self, _: usize) -> (ItemKey, &[u8]) {
        (ItemKey(S_MAIN), &self.root_name)
    }
    fn maker_entry(&self) -> Option<ItemKey> {
        Some(ItemKey(S_MAIN))
    }
    fn special(&self, _: &CodeSymbol, _: &Builder, _: &mut dyn CodeStore, _: Alloc<'_>) -> Result<Option<SpecialMade>, ParentError> {
        Ok(None)
    }
}

struct SnowIds {
    reads: [Read; 1],
}
impl BodyIds for SnowIds {
    fn body_check(&self, item: ItemKey) -> Option<BodyId<'_>> {
        Some(BodyId {
            key: blaze_ids::ContentId::of("snowball test body", &item.0.to_le_bytes()),
            reads: &self.reads,
        })
    }
    fn today(&self, fact: &[u8; 32]) -> Option<[u8; 32]> {
        (*fact == FACT).then_some(DIGEST)
    }
    fn crate_fact(&self, _: ItemKey) -> Option<Read> {
        Some(self.reads[0])
    }
}
impl Gate for SnowIds {
    fn runnable(&self, item: ItemKey) -> Result<Runnable, NotRunnable> {
        Checked::Clean.runs(item)
    }
}

struct SnowMaker;
impl Make for SnowMaker {
    type Error = RunError;
    type Grant = crate::code_pool::PoolGrant<Runnable>;
    fn make(&mut self, _: &Self::Grant, tabled: ItemKey, _: &[u8], entry: &mut EntryBuffer<'_>) -> Result<(), RunError> {
        with alloc = entry.get().1 {
            entry.extend_from_slice(&tabled.0.to_le_bytes());
        }
        Ok(())
    }
    fn make_static(&mut self, _: &Self::Grant, item: ItemKey, entry: &mut EntryBuffer<'_>) -> Result<(), RunError> {
        with alloc = entry.get().1 {
            entry.extend_from_slice(&item.0.to_le_bytes());
        }
        Ok(())
    }
    fn make_thread_local(&mut self, _: &Self::Grant, _: ItemKey, _: &mut EntryBuffer<'_>) -> Result<(), RunError> {
        Ok(())
    }
    fn verify(&mut self, _: ItemKey, _: &[u8], _: &[u8]) -> Result<Option<blaze_ladder::code_records::reads::Verdict>, RunError> {
        Ok(None)
    }
}

struct SnowFront;
impl Publication for SnowFront {
    fn for_publication(&mut self, _: [u8; 32], _: &[u8], _: bool, _: &mut Covariant<'_, CapVec<u8>>) -> Result<bool, ParentError> {
        Ok(false)
    }
}
impl Front for SnowFront {
    type Start = SnowStart;
    type Ids = SnowIds;
    type Maker = SnowMaker;
    fn start(&mut self) -> Result<SnowStart, ParentError> {
        Ok(SnowStart { root_name: name_of(S_MAIN) })
    }
    fn ids(&mut self) -> Result<SnowIds, ParentError> {
        Ok(SnowIds { reads: [Read { fact: FACT, digest: DIGEST }] })
    }
    fn maker(&mut self, _: &SnowStart, _: &SnowIds) -> Result<SnowMaker, ParentError> {
        Ok(SnowMaker)
    }
    fn form(&self) -> &dyn Form {
        &SNOW_FORM
    }
    fn record_of<'e>(&self, entry: &'e [u8]) -> Result<&'e [u8], EntryError> {
        Ok(entry)
    }
    fn statics_named(&self, entry: &[u8], out: &mut Covariant<'_, CapVec<Symbol>>) -> Result<(), EntryError> {
        let item = u128::from_le_bytes(entry[..16].try_into().expect("item"));
        if item == S_A || item == S_B {
            with alloc = out.get().1 { out.push(snow_static_symbol()); }
        }
        Ok(())
    }
    fn each_vtable(&self, _: [u8; 32], _: &[u8], _: &mut dyn FnMut(Symbol, &[u8]) -> Result<(), ParentError>) -> Result<(), ParentError> {
        Ok(())
    }
}

/// Multi-run anti-snowball regression test (5 consecutive runs with speculative prefetching +
/// `BPG1` PGO recording enabled):
/// - Program graph: `MAIN` -> (`A`, `B`), `A` -> `LEAF`, `B` -> `LEAF`; both `A` and `B` reference
///   a shared static `S`.
/// - On every run, ONLY `MAIN` and `A` actually execute (`B` and `LEAF` are speculatively
///   prefetched and published unsolicited on the wire, with `B` published BEFORE `A` so `S` is
///   first emitted alongside unexecuted `SpeculatedSym(B)`!).
/// - Proves across ALL 5 runs:
///   1. `start_list` (`needs.first()`) stays flat at `[MAIN, S, A]` (NEVER includes `B` or `LEAF`),
///   2. `BPG1` PGO stays flat at `{MAIN, A}` (NEVER snowballs to `B` or `LEAF`),
///   3. Topological static pull-in preserves static `S` before `A` in `start_list` even though `S`
///      originally rode on unexecuted `SpeculatedSym(B)`'s wire batch (zero `StaticUnsent`!),
///   4. Per-run total speculative compiles remain bounded by `<= spec_limit + 2 * need_rpcs`.
#[test]
fn speculative_prefetch_does_not_snowball_start_list_or_bpg1_across_five_runs() {
    let io = Io::simulated(SimWorld::new(77, Limits::USUAL));
    let cx = io.cx(BUDGET, TASK_FRAME).expect("cx");
    let heap = blaze_own::testing::heap();
    let shared = heap.shared();
    let alloc = heap.alloc();

    let sim = Sim::new(78, Faults::default());
    let mut cfg = config(
        FileName::new("store").expect("dir"),
        &StoreSettings::default(),
        Facts { boot: Some(1), nonce: 7 },
        alloc,
    );
    cfg.liveness = Liveness::Reached;
    let lent = match open(sim, cfg, alloc) {
        Ok(l) => l,
        Err(e) => panic!("open store: {e:?}"),
    };
    let pgo_ptr = crate::pgo_store::pgo_ptr_key(blaze_ids::ContentId::of("snowball test", b"shape"));

    let mut code_store = MemoryStore::new_in(alloc);
    let mut folder = ToyFolder::default();
    let mut saved_start_list: Option<std::vec::Vec<u8>> = None;
    let spec_limit = 8usize;

    for run_idx in 0..5usize {
        let mut lazy = Lazy::new(&cx, SnowFront, &mut folder, &mut code_store, builder(), alloc);
        lazy.make_by(Codes::Pooled);

        // Load persisted BPG1 weights from previous runs.
        let pgo: Option<ByHash<[u8; 32], u64, Alloc<'_>>> = match crate::pgo_store::load_pgo(&lent, &pgo_ptr) {
            Ok(Some((_, bytes))) => match crate::pgo_store::hot_symbols_in(bytes, alloc) {
                Ok(m) => Some(m),
                Err(e) => panic!("decode pgo: {e:?}"),
            },
            Ok(None) => None,
            Err(e) => panic!("load pgo: {e:?}"),
        };

        let mut needs = Needs::new(alloc);
        let mut out = wire_out(alloc);

        // Replay prior start_list if present (proving static S precedes A with zero StaticUnsent!).
        if let Some(ref sl_bytes) = saved_start_list {
            let mut kept = with alloc = alloc { CapScratch::new() };
            let today = today_rows(sl_bytes.as_slice(), alloc);
            let _head = match ahead_of(Some(today), &mut lazy, &mut needs, &mut kept, &mut out) {
                Ok(h) => h,
                Err(e) => panic!("run {run_idx}: ahead_of replay failed: {e:?}"),
            };
        }

        // Run startup PGO prewarm + publish settled speculative items unsolicited.
        let pgo_ref: Option<&dyn PgoWeights> = pgo.as_ref().map(|p| p as &dyn PgoWeights);
        let mut pre_jobs = Covariant::new(CapVec::new(), alloc);
        let mut cached_ready = Covariant::new(CapVec::new(), alloc);
        let _ = lazy.prewarm_pgo_frontier(None, &[], pgo_ref, spec_limit, shared, &mut pre_jobs, &mut cached_ready);
        for &(sym, _) in cached_ready.iter() {
            let _ = must_ok(needs.publish_unsolicited(SpeculatedSym(Symbol(sym)), &mut lazy, &mut out), "pub prewarm");
        }

        let mut worker = SnowMaker;
        let mut finish_job = |job: PooledJob, lazy: &mut Lazy<'_, '_, SnowFront, &mut ToyFolder>, out_callees: &mut Covariant<'_, CapVec<(PooledJob, u64)>>| {
            let mut entry = EntryBuffer::new(CapVec::new(), alloc);
            match job.order.kind {
                RowKind::Instance => {
                    job.order.make(&mut worker, &crate::code_pool::PoolGrant::for_tests(job.proof), job.name.as_slice(), &mut entry).expect("make fn");
                }
                RowKind::Static => {
                    job.order.make(&mut worker, &crate::code_pool::PoolGrant::for_tests(job.proof), job.name.as_slice(), &mut entry).expect("make static");
                }
                RowKind::ThreadLocal => {}
            }
            let mut cached_ready = Covariant::new(CapVec::new(), alloc);
            let _ = must_ok(
                lazy.finish_pooled_symbol(job.symbol, entry.as_slice(), None, None, pgo_ref, spec_limit, shared, out_callees, &mut cached_ready),
                "finish pooled",
            );
        };

        // Run 0: demand MAIN -> speculatively finishes B (which emits static S FIRST!) and A,
        // publishes B unsolicited, then child executes A (which shares static S!).
        let mut need_rpcs = 0usize;
        if !must_ok(needs.try_answer_settled(Needed::Symbol(symbol_of(S_MAIN)), &mut out), "try MAIN") {
            need_rpcs += 1;
            let PooledLookup::Begun(main_job) = must_ok(lazy.begin_pooled_demand(&symbol_of(S_MAIN), shared), "begin MAIN") else {
                panic!("run {run_idx}: expected Begun(MAIN)");
            };
            let mut callees = Covariant::new(CapVec::new(), alloc);
            finish_job(main_job, &mut lazy, &mut callees);
            assert!(must_ok(needs.answer(Needed::Symbol(symbol_of(S_MAIN)), &mut lazy, &mut out), "answer MAIN"));

            // Complete B BEFORE A, including static S, and publish B unsolicited!
            let b_idx = callees.iter().position(|(j, _)| j.symbol == symbol_of(S_B).0).expect("B prefetched");
            let b_job = callees.remove_shift(b_idx).0;
            let mut b_callees = Covariant::new(CapVec::new(), alloc);
            finish_job(b_job, &mut lazy, &mut b_callees);
            // Make static S (discovered by demanding B's readiness) so B can publish unsolicited
            // (sending S on the wire first, BEFORE A!).
            while let PooledLookup::Begun(dep_job) = must_ok(lazy.begin_pooled_demand(&symbol_of(S_B), shared), "begin B dep") {
                let mut dep_callees = Covariant::new(CapVec::new(), alloc);
                finish_job(dep_job, &mut lazy, &mut dep_callees);
            }
            assert!(
                must_ok(needs.publish_unsolicited(SpeculatedSym(symbol_of(S_B)), &mut lazy, &mut out), "pub B unsolicited"),
                "run {run_idx}: B publishes unsolicited with static S"
            );
            assert!(!needs.is_executed(&symbol_of(S_B).0), "run {run_idx}: unsolicited B must NOT be executed");
            assert_eq!(needs.image_datum_owner(&snow_static_symbol().0), Some(symbol_of(S_B).0));

            // Now complete speculative A and publish it unsolicited too, then child executes A!
            if let Some(a_idx) = callees.iter().position(|(j, _)| j.symbol == symbol_of(S_A).0) {
                let a_job = callees.remove_shift(a_idx).0;
                let mut a_callees = Covariant::new(CapVec::new(), alloc);
                finish_job(a_job, &mut lazy, &mut a_callees);
            }
            let _ = must_ok(needs.publish_unsolicited(SpeculatedSym(symbol_of(S_A)), &mut lazy, &mut out), "pub A unsolicited");
            assert!(!needs.is_executed(&symbol_of(S_A).0));
            // Child executes A (simulated via demand or TierUpUp::Heat -> mark_executed).
            assert!(must_ok(needs.mark_executed(ExecutedSym(symbol_of(S_A))), "mark A"));
            assert_eq!(needs.image_datum_owner(&snow_static_symbol().0), None);
        }

        // Verify speculative compile budget invariant.
        assert!(
            lazy.speculative_begun <= spec_limit + 2 * need_rpcs.max(1),
            "run {run_idx}: speculative_begun={} exceeded budget",
            lazy.speculative_begun
        );

        // Verify start_list stays FLAT across all 5 runs: ONLY MAIN, static S (before A), and A!
        let lines = first_lines(&needs);
        let code_syms: std::vec::Vec<[u8; 32]> = lines
            .iter()
            .filter_map(|l| match l {
                Line::Code(r) => Some(r.symbol.0),
                Line::Datum(_) | Line::Named(_) | Line::Values(_) => None,
            })
            .collect();
        assert_eq!(
            code_syms,
            vec![symbol_of(S_MAIN).0, symbol_of(S_A).0],
            "run {run_idx}: start_list code rows must stay flat at [MAIN, A] (never snowballing B or LEAF)"
        );
        let s_pos = lines.iter().position(|l| matches!(l, Line::Datum(r) if r.symbol == snow_static_symbol()));
        let a_pos = lines.iter().position(|l| matches!(l, Line::Code(r) if r.symbol == symbol_of(S_A)));
        assert!(
            s_pos.is_some() && s_pos < a_pos,
            "run {run_idx}: static S pulled from unexecuted B's wire batch must precede A in start_list"
        );

        // Encode start_list for the next run.
        let next_sl = listed(lines.as_slice(), alloc);
        saved_start_list = Some(next_sl.as_slice().to_vec());

        // Persist BPG1 using ONLY `needs.first()` (executed symbols) — identical to `own_process.rs`.
        let executed_for_pgo: std::vec::Vec<([u8; 32], u32)> = code_syms.iter().map(|&s| (s, 1)).collect();
        if let Err(e) = crate::pgo_store::record_jit_pgo_call_counts(&lent, &pgo_ptr, executed_for_pgo.as_slice(), &[], alloc) {
            panic!("record pgo: {e:?}");
        }
        let pgo_bytes = match crate::pgo_store::load_pgo(&lent, &pgo_ptr) {
            Ok(Some((_, b))) => b,
            Ok(None) => panic!("reload pgo: missing"),
            Err(e) => panic!("reload pgo: {e:?}"),
        };
        let pgo_after = match crate::pgo_store::hot_symbols_in(pgo_bytes, alloc) {
            Ok(m) => m,
            Err(e) => panic!("decode pgo: {e:?}"),
        };
        assert_eq!(pgo_after.len(), 2, "run {run_idx}: BPG1 must stay flat at 2 executed symbols");
        assert!(pgo_after.contains_key(&symbol_of(S_MAIN).0));
        assert!(pgo_after.contains_key(&symbol_of(S_A).0));
        assert!(!pgo_after.contains_key(&symbol_of(S_B).0), "run {run_idx}: unexecuted B must NEVER enter BPG1");
        assert!(!pgo_after.contains_key(&symbol_of(S_LEAF).0), "run {run_idx}: unexecuted LEAF must NEVER enter BPG1");

        must_ok(lazy.withdraw_all_in_flight(), "withdraw");
    }
}
