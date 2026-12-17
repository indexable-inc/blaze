//! The run mode in simulation (rule 43): a fake parent from an in-memory record, a memory that
//! records what a reader of the slot word would see after every step, and two threads firing
//! one stub. Each test prints the line its doc comment names.

use blaze_code::record::{OWN_RELRO, Space, Symbol, Target, Word};
use blaze_code::unwind::Frame;
use blaze_launch::wire::run::{Declared, Down, Needed, Symbol as WireSymbol, Up};
use blaze_launch::wire::{List, RecordId, split};
use blaze_launch::{Slot, Thread, Tier};
use blaze_own::{Alloc, cap};
use crate::guarded::{Guarded, guard};
use blaze_run::{Nanos, SlotId};
use blaze_tier::record::{BasicDeclares, Emitted, Reloc, RelocKind, Sealed, declare, encoded, seal};

use super::{Act, Event, Memory, Outside, Placing, Plant, RecordSource, RunMode, RunModeError, ThreadKey};
use crate::code_unwind::Step;

const ADRP_X16: u32 = 0x9000_0010;
const LDR_X16: u32 = 0xF940_0210;
use blaze_code::a64::{BLR_X16, RET};

/// The simulated reservation: slot words, address words and thunks, then the code area 1 GiB on
/// (every `adrp` reaches).
const WORDS: u64 = 0x1_0000_0000;
const ADDRESS_WORDS: u64 = WORDS + 0x80_0000;
const THUNKS: u64 = WORDS + 0x100_0000;
const AREA: u64 = WORDS + 0x4000_0000;

const F: Symbol = Symbol([1; 32]);
const G: Symbol = Symbol([2; 32]);

#[test]
fn close_refuses_a_partial_frame_or_record_even_without_waiters() {
    let alloc = blaze_own::testing::heap().alloc();
    let mut acts = guard(cap::Vec::new(), alloc);
    let id = RecordId([7; 32]);
    let mut wire = guard(cap::Vec::new(), alloc);
    Down::Bytes { record: id, at: 0, total: 2, part: &[1] }.encode(1, &mut (&mut wire.get_mut().0, alloc)).unwrap();
    let mut partial = RunMode::new(alloc);
    let cut = wire.as_slice().len() - 1;
    partial.on(Event::Frame(&wire.as_slice()[..cut]), &mut acts).unwrap();
    assert_eq!(partial.on(Event::Closed, &mut acts), Err(RunModeError::Wire(super::WireError::Short { at: cut })));

    let mut mode = RunMode::new(alloc);
    mode.on(Event::Frame(wire.as_slice()), &mut acts).unwrap();
    assert_eq!(mode.on(Event::Closed, &mut acts), Err(RunModeError::Sent {
        record: id,
        why: super::SentRefused::Partial { got: 1, total: 2 },
    }));
}

#[test]
fn slot_signature_replay_cannot_change_the_live_abi() {
    let alloc = blaze_own::testing::heap().alloc();
    let mut acts = guard(cap::Vec::new(), alloc);
    let mut mode = RunMode::new(alloc);
    let slot = Slot(7);
    let (local, _) = mode.declare_pair(WireSymbol(F.0), slot).unwrap();
    let initial = super::FnSigHash([1; 32]);
    let same = [super::SlotSig { slot, sig_hash: initial }; 2];
    mode.down(Down::SlotSig { pairs: List::of(&same) }, &mut acts).unwrap();
    let changed = [super::SlotSig { slot, sig_hash: super::FnSigHash([2; 32]) }];
    assert!(matches!(
        mode.down(Down::SlotSig { pairs: List::of(&changed) }, &mut acts),
        Err(RunModeError::Wire(super::WireError::Range { .. }))
    ));
    assert_eq!(mode.sig_hash(local), Some(initial));
}

#[test]
fn pending_statics_preserve_order_and_detect_duplicates_across_frames_after_growth() {
    use blaze_launch::wire::data::Datum;
    let alloc = blaze_own::testing::heap().alloc();
    let mut acts = guard(cap::Vec::new(), alloc);
    let mut mode = RunMode::new(alloc);
    let data: [Datum; 40] = core::array::from_fn(|i| {
        let mut symbol = [0; 32];
        let byte = u8::try_from(i).expect("40 fixture rows");
        symbol[31] = byte; // shared prefix forces collisions during growth
        Datum { symbol: WireSymbol(symbol), record: RecordId([byte; 32]) }
    });
    mode.down(Down::Data { data: List::of(&data) }, &mut acts).unwrap();
    for (i, row) in data.iter().enumerate() {
        assert_eq!(mode.told.entries.get().0[i], (row.symbol.0, row.record));
    }
    assert_eq!(
        mode.down(Down::Data { data: List::of(&data[39..]) }, &mut acts),
        Err(RunModeError::StaticTwice { symbol: data[39].symbol })
    );
}

#[test]
fn promotion_clear_deduplicates_only_until_drain() {
    let mut mode = RunMode::new(blaze_own::testing::heap().alloc());
    let slots = [Slot(64), Slot(63), Slot(super::MOST_SLOTS - 1), Slot(0)];
    for _ in 0..2 {
        for slot in slots {
            mode.record_cleared_promote_slot(slot);
            mode.record_cleared_promote_slot(slot);
        }
        let mut drained = guard(cap::Vec::new(), blaze_own::testing::heap().alloc());
        mode.drain_cleared_promote_slots(|slot| drained.extend([slot]));
        assert_eq!(drained.as_slice(), &slots);
    }
}

#[test]
fn osr_publishes_before_arming_and_forwards_the_arm_failure() {
    use crate::poll::{OsrRegistry, PlacedRecords};

    let registry = OsrRegistry::new();
    let denied = crate::sys::SysError { call: "arm", errno: 13, at: 0, len: 4096 };
    let result = RunMode::publish_osr(&registry, AREA, 2, AREA + 64, || {
        assert_eq!(registry.variant(AREA, 2), Some(AREA + 64));
        Err(denied)
    });
    assert_eq!(result, Err(RunModeError::Sys(denied)));
    let refused = RunMode::publish_osr(&registry, AREA, 3, 0, || panic!("armed without a target"));
    assert!(matches!(refused, Err(RunModeError::NotBuilt { .. })));
}

#[test]
fn patch_cancels_queued_osr_before_copy_and_blocks_requests_for_retired_layout() {
    let alloc = blaze_own::testing::heap().alloc();
    let mut mode = RunMode::new(alloc);
    let mut acts = guard(cap::Vec::new(), alloc);
    let mut writes = guard(cap::Vec::new(), alloc);
    let mut memory = Sim::new(alloc);
    let source = One { id: RecordId([1; 32]), bytes: guard(cap::Vec::new(), alloc) };
    mode.enable_tier_up(1, 1);
    assert!(!mode.notify_hot(SlotId(u32::MAX), &mut memory).unwrap());
    let (local, _) = mode.declare_pair(WireSymbol(F.0), Slot(7)).unwrap();
    assert!(!mode.request_osr(local, 0, 1, 1).unwrap());
    mode.observe.publish(Slot(local.0), AREA, &mut writes);
    with alloc = alloc { mode.fast_code_at.get_mut().0.push(super::FastBody::Pinned(AREA)); }
    assert!(mode.request_osr(local, 0, 1, 1).unwrap());
    mode.queue_install_osr(local, 0, source.id, &[], &mut acts);
    mode.observe.publish(Slot(local.0), AREA + 64, &mut writes);
    assert!(!mode.request_osr(local, 0, 1, 1).unwrap());
    mode.install_osr(local, 0, source.id, &source, &mut memory).unwrap();
    assert!(mode.position_inputs.get().0.is_empty());
    assert!(memory.log.as_slice().is_empty());
}

pub(super) fn encoded_record<'a>(sealed: &Sealed<'_>) -> Guarded<'a, cap::Vec<u8>> using alloc: Alloc<'a> {
    guard(encoded(sealed, alloc).into_vec(), alloc)
}

/// `f`: `call g; ret`, with a standard frame, so it has an unwind entry to register.
fn record(alloc: Alloc<'static>) -> Guarded<'static, cap::Vec<u8>> {
    let mut r = Emitted::new_in(alloc);
    with alloc = alloc {
        for inst in [ADRP_X16, LDR_X16, BLR_X16, RET] {
            r.code.extend_from_slice(&inst.to_le_bytes());
        }
        let g = r.target(Target { space: Space::Func, symbol: G });
        r.relocs.push(Reloc { at: 0, in_relro: false, kind: RelocKind::GotPage21, target: g, addend: 0 });
        r.relocs.push(Reloc { at: 4, in_relro: false, kind: RelocKind::GotPageOff12, target: g, addend: 0 });
        r.unwind_frame = Some(Frame::PLAIN);
    }
    declare(&mut r, &BasicDeclares).expect("the record declares");
    let sealed = seal(r).expect("the record seals");
    with alloc = alloc { encoded_record(&sealed) }
}

/// The store: one record.
struct One {
    id: RecordId,
    bytes: Guarded<'static, cap::Vec<u8>>,
}

impl RecordSource for One {
    fn bytes(&self, id: RecordId) -> Result<&[u8], RunModeError> {
        match id == self.id {
            true => Ok(self.bytes.get().0.as_slice()),
            false => Err(RunModeError::Missing { record: id, errno: 2 }),
        }
    }
}

/// The memory a reader sees: per slot whether its stub is written, its word names the body,
/// and its unwind entry is registered; and each step in order.
struct Sim {
    next: u64,
    stubbed: Guarded<'static, cap::Vec<bool>>,
    stored: Guarded<'static, cap::Vec<bool>>,
    registered: Guarded<'static, cap::Vec<bool>>,
    log: Guarded<'static, cap::Vec<(SlotId, Step)>>,
    /// The points at which a thread loading the word would reach a body the unwinder cannot
    /// walk (the oracle's count; 0 is right).
    unwalkable: u32,
}

impl Sim {
    fn new(alloc: Alloc<'static>) -> Sim {
        Sim {
            next: AREA,
            stubbed: guard(cap::Vec::new(), alloc),
            stored: guard(cap::Vec::new(), alloc),
            registered: guard(cap::Vec::new(), alloc),
            log: guard(cap::Vec::new(), alloc),
            unwalkable: 0,
        }
    }

    fn grow(&mut self, slot: SlotId) {
        if self.stubbed.get().0.len() <= slot.index() {
            let alloc = self.stubbed.get().1;
            with alloc = alloc {
                self.stubbed.get_mut().0.resize(slot.index() + 1, false);
                self.stored.get_mut().0.resize(slot.index() + 1, false);
                self.registered.get_mut().0.resize(slot.index() + 1, false);
            }
        }
    }
}

impl Memory for Sim {
    fn stub(&mut self, slot: SlotId) -> Result<(), RunModeError> {
        self.grow(slot);
        self.stubbed.get_mut().0[slot.index()] = true;
        Ok(())
    }

    fn word(&self, slot: SlotId) -> u64 {
        WORDS + 8 * u64::from(slot.0)
    }

    fn address_word(&self, slot: SlotId) -> u64 {
        ADDRESS_WORDS + 8 * u64::from(slot.0)
    }

    fn thunk(&self, slot: SlotId) -> u64 {
        THUNKS + 16 * u64::from(slot.0)
    }

    fn outside(&mut self, record: RecordId, symbol: Symbol, name: &str, _weak: bool) -> Result<Outside, RunModeError> {
        Err(RunModeError::Outside { record, symbol, name: super::CName::new(name), why: "the simulation binds no C names" })
    }

    fn reserve(&mut self, len: usize, align: usize) -> Result<u64, RunModeError> {
        let at = self.next.next_multiple_of(crate::wide(align));
        self.next = at + crate::wide(len);
        Ok(at)
    }

    /// The model has one range: hot code is laid out after the rest, as it comes.
    fn reserve_hot(&mut self, len: usize, align: usize) -> Result<u64, RunModeError> {
        self.reserve(len, align)
    }

    fn carry(&mut self, step: Step, placing: &Placing<'_>) -> Result<(), RunModeError> {
        let slot = placing.slot;
        self.grow(slot);
        let (log, alloc) = self.log.get_mut();
        with alloc = *alloc { log.push((slot, step)); }
        match step {
            Step::Copy | Step::Flush => {}
            Step::Register => self.registered.get_mut().0[slot.index()] = true,
            Step::Store => {
                // From here a thread loads the body; a panic in it walks its frame.
                if placing.entry.is_some() && !self.registered.get().0[slot.index()] {
                    self.unwalkable += 1;
                }
                self.stored.get_mut().0[slot.index()] = true;
            }
        }
        Ok(())
    }

    fn static_word(&self, index: u32) -> u64 {
        WORDS - 8 * (u64::from(index) + 1)
    }

    fn reserve_data(&mut self, _len: usize, _align: usize) -> Result<u64, RunModeError> {
        Err(RunModeError::NotBuilt { what: "this scenario places no static" })
    }

    fn publish_static(&mut self, _index: u32, _at: u64, _bytes: &[u8], _room: super::Room) -> Result<(), RunModeError> {
        Err(RunModeError::NotBuilt { what: "this scenario places no static" })
    }

    fn thread_key(&mut self, _ender: u64) -> Result<ThreadKey, RunModeError> {
        Err(RunModeError::NotBuilt { what: "this scenario makes no thread-local key" })
    }

    fn write(&mut self, _at: u64, _bytes: &[u8]) -> Result<(), RunModeError> {
        Err(RunModeError::NotBuilt { what: "this scenario writes no thread-local row" })
    }
}

/// What one run of the scenario shows.
struct Seen {
    needs: Guarded<'static, cap::Vec<(Needed, Thread)>>,
    copies: usize,
    /// Each wake: the thread, its slot, and whether the word named the body then.
    woken: Guarded<'static, cap::Vec<(Thread, SlotId, bool)>>,
    g_stubbed: bool,
    unwalkable: u32,
}

/// The driver's part, as the native one does it: a work list of acts.
fn carry(
    mode: &mut RunMode<'static>,
    acts: &mut Guarded<'static, cap::Vec<Act>>,
    source: &One,
    memory: &mut Sim,
    plant: Plant,
    woken: &mut Guarded<'static, cap::Vec<(Thread, SlotId, bool)>>,
) {
    let mut next = 0;
    while next < acts.as_slice().len() {
        let act = acts.as_slice()[next];
        next += 1;
        match act {
            Act::Stub { slot } => memory.stub(slot).expect("a stub"),
            Act::Place { slot, record } => mode.place(slot, record, source, memory, plant, acts).expect("the record places"),
            Act::Promote { slot, record } => mode.promote(slot, record, source, memory, plant).expect("the record promotes"),
            Act::InstallOsr { slot, header, record } => {
                mode.install_osr(slot, header, record, source, memory).expect("the OSR record installs")
            }
            Act::Wake { thread, slot } => {
                let (woken, alloc) = woken.get_mut();
                with alloc = *alloc { woken.push((thread, slot, memory.stored.get().0.get(slot.index()).copied().unwrap_or(false))); }
            }
            Act::Stop(stop) => panic!("the run stopped: {stop:?}"),
            Act::Native { record } => panic!("this simulation's parent sends no native library: {record:?}"),
            Act::Statics => panic!("this simulation's parent sends no static"),
            Act::ThreadLocals => panic!("this simulation's parent sends no thread-local"),
            Act::Hook { slot, kind } => mode.hook(slot, kind, memory).expect("hook"),
            Act::HotPatch => mode.apply_hot_patch(source, memory, plant).expect("hot patch"),
            Act::UpdateBlob => mode.apply_update_blob(memory).expect("update blob"),
        }
    }
    acts.get_mut().0.clear();
}

/// Two threads fire `f`'s stub; the fake parent declares `f` as its slot 7 and publishes the
/// record, its bytes split across two reads.
fn scenario(plant: Plant) -> Seen {
    let alloc = blaze_own::testing::heap().alloc();
    let bytes = record(alloc);
    let source = One {
        id: RecordId(blaze_blake3::hash(bytes.as_slice())),
        bytes,
    };
    let mut memory = Sim::new(alloc);
    let mut mode = RunMode::new(alloc);
    let mut acts = guard(cap::Vec::new(), alloc);
    let mut woken = guard(cap::Vec::new(), alloc);

    let entry = mode.start(F, &mut acts).expect("the entry is numbered");
    assert_eq!(entry, SlotId(0), "the entry is slot 0");
    carry(&mut mode, &mut acts, &source, &mut memory, plant, &mut woken);
    mode.on(Event::Tick(Nanos(1)), &mut acts).expect("a tick");
    for thread in [Thread(1), Thread(2)] {
        mode.on(Event::Fired { thread, slot: entry }, &mut acts).expect("a stub fires");
        carry(&mut mode, &mut acts, &source, &mut memory, plant, &mut woken);
    }

    let mut needs = guard(cap::Vec::new(), alloc);
    let mut up = mode.outbox();
    while let Some((item, took)) = split(up).expect("a frame") {
        let (_, Up::Need { need, thread }) = Up::decode(item).expect("a run-wire message") else { panic!("the outbox holds a fault report, and nothing crashed") };
        with alloc = alloc { needs.get_mut().0.push((need, thread)); }
        up = &up[took..];
    }
    assert!(up.is_empty(), "the outbox holds whole frames");
    mode.sent();

    let mut down = guard(cap::Vec::new(), alloc);
    let pairs = [Declared { symbol: WireSymbol(F.0), slot: Slot(7) }];
    Down::Declare { pairs: List::of(&pairs) }.encode(1, &mut (&mut down.get_mut().0, alloc)).expect("Declare encodes");
    Down::Publish { slot: Slot(7), tier: Tier::Zero, record: source.id }.encode(2, &mut (&mut down.get_mut().0, alloc)).expect("Publish encodes");
    let half = down.as_slice().len() / 2;
    mode.on(Event::Frame(&down.as_slice()[..half]), &mut acts).expect("the first half");
    mode.on(Event::Frame(&down.as_slice()[half..]), &mut acts).expect("the second half");
    carry(&mut mode, &mut acts, &source, &mut memory, plant, &mut woken);

    let copies = memory.log.get().0.iter().filter(|&&(slot, step)| slot == entry && step == Step::Copy).count();
    let g_stubbed = memory.stubbed.get().0.get(1).copied().unwrap_or(false);
    Seen { needs, copies, woken, g_stubbed, unwalkable: memory.unwalkable }
}

/// One need however many threads fire one stub, one placement, both threads woken once and
/// only after the word names the body; the callee `g` got its slot and stub while `f` was
/// placed; and the planted bug (the word stored before the unwind entry is registered) is
/// caught by the oracle. Prints "run_mode: one need, one placement; plant StoreBeforeRegister
/// caught".
#[test]
fn one_need_one_placement_and_the_order_holds() {
    let seen = scenario(Plant::None);
    assert_eq!(seen.needs.get().0.len(), 1, "one need for two threads: {:?}", seen.needs.get().0.as_slice());
    assert_eq!(seen.needs.get().0[0], (Needed::Symbol(WireSymbol(F.0)), Thread(1)), "the need names the symbol before the parent declared it");
    assert_eq!(seen.copies, 1, "one placement");
    assert_eq!(seen.woken.get().0.as_slice(), &[(Thread(1), SlotId(0), true), (Thread(2), SlotId(0), true)], "both woken once, after the store");
    assert!(seen.g_stubbed, "the callee's stub is written before the caller's word is stored");
    assert_eq!(seen.unwalkable, 0, "the entry is registered before the word at every point");

    let planted = scenario(Plant::StoreBeforeRegister);
    assert_eq!(planted.unwalkable, 1, "the plant is caught");
    println!("run_mode: one need, one placement; plant StoreBeforeRegister caught");
}

/// End-to-end `RunMode` placement of a `bzcode10` x86-64 record exercising every JIT relocation
/// kind (`GotPc32` call `FF 15`, `GotPc32` load `48 8B 05`, `Pc32` RIP-relative `OWN_RELRO` `lea`,
use blaze_code::image::ImageError;
use blaze_code::place::PlaceError;

struct CaptureMem {
    next: u64,
    code: Guarded<'static, cap::Vec<u8>>,
    code_at: u64,
    relro: Guarded<'static, cap::Vec<u8>>,
    relro_at: u64,
    eh: Guarded<'static, cap::Vec<u8>>,
}

impl core::fmt::Debug for CaptureMem {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("CaptureMem")
            .field("next", &self.next)
            .field("code", &self.code.get().0.as_slice())
            .field("code_at", &self.code_at)
            .field("relro", &self.relro.get().0.as_slice())
            .field("relro_at", &self.relro_at)
            .field("eh", &self.eh.get().0.as_slice())
            .finish()
    }
}

impl CaptureMem {
    fn new(base: u64) -> Self {
        let alloc = blaze_own::testing::heap().alloc();
        Self { next: base, code: guard(cap::Vec::new(), alloc), code_at: 0, relro: guard(cap::Vec::new(), alloc), relro_at: 0, eh: guard(cap::Vec::new(), alloc) }
    }
}

impl Memory for CaptureMem {
    fn stub(&mut self, _: SlotId) -> Result<(), RunModeError> { Ok(()) }
    fn word(&self, slot: SlotId) -> u64 { WORDS + u64::from(slot.0) * 8 }
    fn address_word(&self, slot: SlotId) -> u64 { ADDRESS_WORDS + u64::from(slot.0) * 8 }
    fn thunk(&self, slot: SlotId) -> u64 { THUNKS + u64::from(slot.0) * 16 }
    fn outside(&mut self, _: RecordId, _: Symbol, _: &str, _: bool) -> Result<Outside, RunModeError> { unreachable!() }
    fn reserve(&mut self, len: usize, align: usize) -> Result<u64, RunModeError> {
        let at = self.next.next_multiple_of(crate::wide(align));
        self.next = at + crate::wide(len);
        Ok(at)
    }
    fn reserve_hot(&mut self, len: usize, align: usize) -> Result<u64, RunModeError> { self.reserve(len, align) }
    fn carry(&mut self, step: Step, placing: &Placing<'_>) -> Result<(), RunModeError> {
        if step == Step::Copy {
            let alloc = self.code.get().1;
            self.code = guard(with alloc = alloc { cap::Vec::from_slice(placing.code) }, alloc);
            self.code_at = placing.code_at;
            self.relro = guard(with alloc = alloc { cap::Vec::from_slice(placing.relro) }, alloc);
            self.relro_at = placing.relro_at;
            if let Some((_, bytes, _)) = placing.entry {
                self.eh = guard(with alloc = alloc { cap::Vec::from_slice(bytes) }, alloc);
            }
        }
        Ok(())
    }
    fn reserve_data(&mut self, _: usize, _: usize) -> Result<u64, RunModeError> { unreachable!() }
    fn static_word(&self, _: u32) -> u64 { unreachable!() }
    fn publish_static(&mut self, _: u32, _: u64, _: &[u8], _: super::Room) -> Result<(), RunModeError> { unreachable!() }
    fn thread_key(&mut self, _: u64) -> Result<ThreadKey, RunModeError> { unreachable!() }
    fn write(&mut self, _: u64, _: &[u8]) -> Result<(), RunModeError> { unreachable!() }
}

/// `Abs64` relro pointer, and System V AMD64 `eh_frame` entry generation) plus loud `OutOfReach`
/// refusal when the code area exceeds ±2 GiB from the slot word table.
#[test]
fn x86_64_bzcode10_run_mode_relocates_gotpc32_pc32_abs64_and_eh_and_refuses_overflow() {
    let alloc = blaze_own::testing::heap().alloc();
    // x86-64 function body:
    //   0: 55                      push rbp
    //   1: 48 89 E5                mov rbp, rsp
    //   4: FF 15 00 00 00 00       call [rip + G_slot_word]     (GotPc32 @ 6, addend -4)
    //  10: 48 8B 05 00 00 00 00    mov rax, [rip + G_addr_word] (GotPc32 @ 13, addend -4)
    //  17: 48 8D 0D 00 00 00 00    lea rcx, [rip + OWN_RELRO]   (Pc32 @ 20, addend -4)
    //  24: 5D                      pop rbp
    //  25: C3                      ret
    // relro (8 bytes): Abs64 pointing to G's entry thunk.
    let mut e = Emitted::new_in(alloc);
    e.is_x86_64 = true;
    with alloc = alloc {
        e.code.extend_from_slice(&[
            0x55, 0x48, 0x89, 0xE5,
            0xFF, 0x15, 0, 0, 0, 0,
            0x48, 0x8B, 0x05, 0, 0, 0, 0,
            0x48, 0x8D, 0x0D, 0, 0, 0, 0,
            0x5D, 0xC3,
        ]);
        e.relro.resize(8, 0);
        let g = e.target(Target { space: Space::Func, symbol: G });
        e.relocs.push(Reloc { at: 6, in_relro: false, kind: RelocKind::GotPc32, target: g, addend: -4 });
        e.relocs.push(Reloc { at: 13, in_relro: false, kind: RelocKind::GotPc32, target: g, addend: -4 });
        e.relocs.push(Reloc { at: 20, in_relro: false, kind: RelocKind::Pc32, target: OWN_RELRO, addend: -4 });
        e.words.push(Word { at: 0, target: g, addend: 0 });
        e.unwind_frame = Some(Frame::PLAIN);
    }
    declare(&mut e, &BasicDeclares).expect("declare x86_64 record");
    let bytes = with alloc = alloc { encoded_record(&seal(e).expect("seal x86_64 record")) };
    let id = RecordId(blaze_blake3::hash(bytes.as_slice()));
    let source = One {
        id,
        bytes,
    };

    let place_at = |base: u64| -> Result<CaptureMem, RunModeError> {
        let mut mode = RunMode::new(alloc);
        let mut acts = guard(cap::Vec::new(), alloc);
        let mut mem = CaptureMem::new(base);
        let entry = mode.start(F, &mut acts)?;
        for &act in acts.as_slice() {
            if let Act::Stub { slot } = act { mem.stub(slot)?; }
        }
        acts.get_mut().0.clear();
        mode.on(Event::Fired { thread: Thread(1), slot: entry }, &mut acts)?;
        acts.get_mut().0.clear();
        let mut down = guard(cap::Vec::new(), alloc);
        let pairs = [Declared { symbol: WireSymbol(F.0), slot: Slot(7) }];
        Down::Declare { pairs: List::of(&pairs) }.encode(1, &mut (&mut down.get_mut().0, alloc)).expect("Declare");
        Down::Publish { slot: Slot(7), tier: Tier::Zero, record: id }.encode(2, &mut (&mut down.get_mut().0, alloc)).expect("Publish");
        mode.on(Event::Frame(down.as_slice()), &mut acts)?;
        let mut next = 0;
        while next < acts.as_slice().len() {
            let act = acts.as_slice()[next];
            next += 1;
            if let Act::Place { slot, record } = act {
                mode.place(slot, record, &source, &mut mem, Plant::None, &mut acts)?;
            }
        }
        Ok(mem)
    };

    // 1. In-range placement (AREA = WORDS + 1 GiB): every relocation patches exact target.
    let mem = place_at(AREA).expect("in-range x86-64 placement succeeds");
    let g_slot = SlotId(1);
    let disp_at = |off: usize| i32::from_le_bytes(mem.code.get().0[off..off + 4].try_into().unwrap());
    let call_target = (mem.code_at + 10).wrapping_add_signed(i64::from(disp_at(6)));
    let load_target = (mem.code_at + 17).wrapping_add_signed(i64::from(disp_at(13)));
    let relro_target = (mem.code_at + 24).wrapping_add_signed(i64::from(disp_at(20)));
    assert_eq!(call_target, mem.word(g_slot), "GotPc32 FF 15 call must target G's slot word");
    assert_eq!(load_target, mem.address_word(g_slot), "GotPc32 48 8B 05 load must target G's address word");
    assert_eq!(relro_target, mem.relro_at, "Pc32 OWN_RELRO lea must target relro base");
    let relro_word = u64::from_le_bytes(mem.relro.get().0[0..8].try_into().unwrap());
    assert_eq!(relro_word, mem.thunk(g_slot), "relro word must hold G's entry thunk");
    assert!(!mem.eh.get().0.is_empty(), "System V AMD64 eh_frame entry must be emitted");
    // CIE layout: 0..4 id (0), 4 version (1), 5..8 "zR\0", 8 code_align (1), 9 data_align (-8), 10 ret_reg (RIP=16).
    let cie_len = blaze_own::blaze_int::idx(u32::from_le_bytes(mem.eh.as_slice()[0..4].try_into().unwrap()));
    let cie = &mem.eh.get().0[4..4 + cie_len];
    assert_eq!(cie[10], 16, "x86-64 CIE return-address register must be DWARF RIP (16)");

    // 2. Out-of-range placement (code > 2 GiB past WORDS): refused loudly with OutOfReach!
    let far = place_at(WORDS + 0x1_0000_0000);
    assert!(
        matches!(far, Err(RunModeError::Place { why: PlaceError::Site(ImageError::OutOfReach { .. }), .. })),
        "x86-64 displacement > 2 GiB must be refused loudly with OutOfReach, got {far:?}"
    );
}
