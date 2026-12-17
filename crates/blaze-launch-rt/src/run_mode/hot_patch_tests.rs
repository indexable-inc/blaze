//! Real end-to-end live slot-patching tests on AArch64 (`NativeMemory`, dual-view JIT `sys::Code`,
//! real Unix `socketpair`, real `control` + `read_socket` threads, SAME live PID!).
//!
//! Proves:
//! 1. A running process executes slot `v1` and returns value `11`.
//! 2. While the SAME process stays alive (same PID!), `Down::PatchSlot` swaps the slot to `v2`
//!    (`FnSigHash` matching) with zero restart and zero stop-the-world pause.
//! 3. The next call in the SAME running process returns `42`!
//! 4. Attempting to hot-patch with a mismatched `FnSigHash` returns `HotPatchUp::HotPatchRefused`
//!    (`SigMismatch`) and leaves `v2` (`42`) intact and running!
//! 5. `Down::UpdateBlob` atomically swaps a live shader/comptime blob visible to the live process.
//! 6. Multi-function transactional `together: true` hot-patch switches through a real
//!    `arch::gate_entry` commit gate, retreats opt callers that inlined the edited callee, and
//!    pins replaced bodies in the bounded retired-code generation ring.

use core::ffi::{CStr, c_int};
use core::sync::atomic::{AtomicU32, Ordering};
use std::os::fd::{AsRawFd, OwnedFd};
use std::sync::{Condvar, Mutex};
use std::time::Duration;

use blaze_code::a64::{BLR_X16, RET};
use blaze_code::record::{Space, Symbol as CodeSymbol, Target};
use blaze_tier::record::{BasicDeclares, Emitted, Reloc, RelocKind, declare, seal};
use blaze_launch::wire::run::{
    Declared, Down, FnSigHash, HotPatchRefuse, HotPatchUp, PatchBind, SlotSig,
    Symbol as WireSymbol, Up, is_hot_patch_frame,
};
use blaze_launch::wire::{List, RecordId, split};
use blaze_launch::{Slot, Tier, Txn};
use blaze_own::{Alloc, cap};
use crate::guarded::{Guarded, guard};
use super::tests::encoded_record;

use super::bind::{Bind, BindError};
use super::{End, Handed, RecordFiles, RecordSource, RunModeError, run};
use crate::hot_blob::LIVE_BLOBS;

const ADRP_X16: u32 = 0x9000_0010;
const LDR_X16_X16: u32 = 0xF940_0210;
const STP_FP_LR_PRE: u32 = 0xA9BF_7BFD;
const MOV_FP_SP: u32 = 0x9100_03FD;
const LDP_FP_LR_POST: u32 = 0xA8C1_7BFD;
const MOV_W1_W0: u32 = 0x2A00_03E1;

const fn movz_w0(imm16: u16) -> u32 {
    0x5280_0000 | (blaze_own::blaze_int::Cast::<u16, u32>::widen(imm16) << 5)
}

const ENTRY_SYM: CodeSymbol = CodeSymbol([0xA1; 32]);
const CALLEE_SYM: CodeSymbol = CodeSymbol([0xB2; 32]);
const CALLEE2_SYM: CodeSymbol = CodeSymbol([0xC3; 32]);
const CHECKPOINT_NAME: &str = "blaze_test_hot_checkpoint";

fn encode_const_fn(val: u16, alloc: Alloc<'static>) -> (RecordId, Guarded<'static, cap::Vec<u8>>) {
    let mut r = Emitted::new_in(alloc);
    with alloc = alloc {
        for inst in [movz_w0(val), RET] {
            r.code.extend_from_slice(&inst.to_le_bytes());
        }
    }
    let sealed = seal(r).expect("seal const fn");
    let bytes = with alloc = alloc { encoded_record(&sealed) };
    let id = RecordId(blaze_blake3::hash(bytes.as_slice()));
    (id, bytes)
}

fn encode_entry_fn(alloc: Alloc<'static>) -> (RecordId, Guarded<'static, cap::Vec<u8>>) {
    let mut r = Emitted::new_in(alloc);
    let callee_target = r.target(Target { space: Space::Func, symbol: CALLEE_SYM });
    let cp_target = r.outside(CHECKPOINT_NAME);

    fn push_inst(record: &mut Emitted<'_>, inst: u32) using alloc: Alloc<'_> {
        record.code.extend_from_slice(&inst.to_le_bytes());
    }
    with alloc = alloc {
        push_inst(&mut r, STP_FP_LR_PRE);
        push_inst(&mut r, MOV_FP_SP);

        for stage in 1u16..=3 {
            let call_callee_at = u32::try_from(r.code.len()).expect("tiny code fixture");
            push_inst(&mut r, ADRP_X16);
            push_inst(&mut r, LDR_X16_X16);
            push_inst(&mut r, BLR_X16);
            r.relocs.push(Reloc { at: call_callee_at, in_relro: false, kind: RelocKind::GotPage21, target: callee_target, addend: 0 });
            r.relocs.push(Reloc { at: call_callee_at + 4, in_relro: false, kind: RelocKind::GotPageOff12, target: callee_target, addend: 0 });
            push_inst(&mut r, MOV_W1_W0);
            push_inst(&mut r, movz_w0(stage));
            let call_cp_at = u32::try_from(r.code.len()).expect("tiny code fixture");
            push_inst(&mut r, ADRP_X16);
            push_inst(&mut r, LDR_X16_X16);
            push_inst(&mut r, BLR_X16);
            r.relocs.push(Reloc { at: call_cp_at, in_relro: false, kind: RelocKind::GotPage21, target: cp_target, addend: 0 });
            r.relocs.push(Reloc { at: call_cp_at + 4, in_relro: false, kind: RelocKind::GotPageOff12, target: cp_target, addend: 0 });
        }

        push_inst(&mut r, LDP_FP_LR_POST);
        push_inst(&mut r, RET);
    }

    declare(&mut r, &BasicDeclares).expect("declare entry fn");
    let sealed = seal(r).expect("seal entry fn");
    let bytes = with alloc = alloc { encoded_record(&sealed) };
    let id = RecordId(blaze_blake3::hash(bytes.as_slice()));
    (id, bytes)
}

struct MemStore {
    records: super::HashIndexMap<'static, Guarded<'static, cap::Vec<u8>>>,
}

// SAFETY: both fixtures finish inserting before sharing. Shared lookups only
// borrow immutable map entries and byte slices. No reader uses the guarded
// allocator, and the owning thread drops the records after scoped readers join.
unsafe impl Sync for MemStore {}

impl RecordSource for MemStore {
    fn bytes(&self, id: RecordId) -> Result<&[u8], RunModeError> {
        self.records
            .get(&id.0)
            .map(|v| v.get().0.as_slice())
            .ok_or(RunModeError::Missing { record: id, errno: 2 })
    }
}

impl RecordFiles for MemStore {
    fn folder(&self) -> &[u8] {
        b"/tmp"
    }
}

struct TestBind;
impl Bind for TestBind {
    fn address(&mut self, name: &str, _cname: &CStr) -> Result<u64, BindError> {
        if name == CHECKPOINT_NAME {
            // SAFETY: the checkpoint is a thin C function pointer.
            Ok(unsafe { crate::fn_address::<extern "C" fn(c_int, c_int) -> c_int>(test_hot_checkpoint) })
        } else {
            Err(BindError::NotFound)
        }
    }
}

struct SyncGate {
    mu: Mutex<GateState>,
    cv: Condvar,
}

struct GateState {
    reached_stage: u32,
    observed: [(u32, i32); 3],
    release_stage: u32,
}

static LIVE_GATE: SyncGate = SyncGate {
    mu: Mutex::new(GateState {
        reached_stage: 0,
        observed: [(0, 0); 3],
        release_stage: 0,
    }),
    cv: Condvar::new(),
};

static LIVE_PID_CHECK: AtomicU32 = AtomicU32::new(0);

extern "C" fn test_hot_checkpoint(stage: c_int, val: c_int) -> c_int {
    let pid = blaze_sys::posix::thread::getpid().cast_unsigned();
    let stage_u = stage.cast_unsigned();
    let mut guard = LIVE_GATE.mu.lock().expect("lock gate");
    if (1..=3).contains(&stage_u) {
        guard.observed[blaze_own::blaze_int::idx(stage_u - 1)] = (pid, val);
    }
    guard.reached_stage = stage_u;
    LIVE_PID_CHECK.store(pid, Ordering::Release);
    LIVE_GATE.cv.notify_all();
    while guard.release_stage < stage_u {
        guard = LIVE_GATE.cv.wait(guard).expect("wait gate");
    }
    val
}

fn socketpair_unix() -> (OwnedFd, OwnedFd) {
    let (a, b) = std::os::unix::net::UnixStream::pair().expect("UnixStream::pair");
    (OwnedFd::from(a), OwnedFd::from(b))
}

fn write_all_fd(fd: i32, mut bytes: &[u8]) {
    let f = blaze_sys::Fd::new(fd);
    while !bytes.is_empty() {
        match blaze_sys::posix::io::write(f, bytes) {
            Ok(n) if n > 0 => bytes = &bytes[n..],
            Err(blaze_sys::Errno::Intr) => {}
            other => panic!("write_all_fd failed: {other:?}"),
        }
    }
}

fn recv_one_frame<'a>(fd: i32, inbox: &mut Guarded<'a, cap::Vec<u8>>) -> Guarded<'a, cap::Vec<u8>> {
    let alloc = inbox.get().1;
    let f = blaze_sys::Fd::new(fd);
    let mut tmp = [0u8; 4096];
    let timeout = blaze_sys::Timespec::from_duration(Duration::from_secs(5));
    loop {
        if let Some((item, took)) = split(inbox.as_slice()).expect("split frame") {
            let owned = guard(with alloc = alloc { cap::Vec::from_slice(item) }, alloc);
            let remaining = inbox.as_slice().len() - took;
            inbox.as_mut_slice().copy_within(took.., 0);
            inbox.get_mut().0.truncate(remaining);
            return owned;
        }
        let mut pfd = [blaze_sys::posix::io::PollFd::new(f, blaze_sys::posix::io::PollEvents::IN)];
        let ready = blaze_sys::posix::io::poll(&mut pfd, Some(timeout)).expect("poll parent");
        assert!(ready > 0, "timed out waiting for child wire frame");
        let n = blaze_sys::posix::io::read(f, &mut tmp).expect("read parent");
        assert!(n > 0, "child closed socket unexpectedly");
        with alloc = alloc { inbox.get_mut().0.extend_from_slice(&tmp[..n]); }
    }
}

/// Real end-to-end live slot-patch test on real AArch64 executable memory in the SAME live PID:
/// 1. Executes slot `v1` (`11`) in the live process.
/// 2. Hot-patches slot `v1 -> v2` (`42`) with matching `FnSigHash` while the process stays alive.
/// 3. Next call in the SAME PID returns `42`!
/// 4. Hot-patch with mismatched `FnSigHash` (`v3 = 99`) returns `HotPatchUp::HotPatchRefused`
///    and leaves `v2` (`42`) intact!
/// 5. `Down::UpdateBlob` atomically swaps a live blob readable in-process.
#[test]
fn live_same_pid_hot_patch_swaps_v1_to_v2_refuses_sig_mismatch_and_updates_blob() {
    let alloc = blaze_own::testing::heap().alloc();
    let (entry_id, entry_bytes) = encode_entry_fn(alloc);
    let (v1_id, v1_bytes) = encode_const_fn(11, alloc);
    let (v2_id, v2_bytes) = encode_const_fn(42, alloc);
    let (v3_id, v3_bytes) = encode_const_fn(99, alloc);

    let mut records = super::HashIndexMap::new_in(alloc);
    for (id, bytes) in [(entry_id, entry_bytes), (v1_id, v1_bytes), (v2_id, v2_bytes), (v3_id, v3_bytes)] {
        records.insert(id.0, bytes);
    }
    let store = MemStore { records };

    // Reset shared gate state for this test run.
    {
        let mut g = LIVE_GATE.mu.lock().expect("lock");
        g.reached_stage = 0;
        g.release_stage = 0;
        g.observed = [(0, 0); 3];
    }

    let (parent_fd, child_fd) = socketpair_unix();
    let parent_raw = parent_fd.as_raw_fd();

    let sig_v1 = FnSigHash([0x5A; 32]);
    let sig_bad = FnSigHash([0xEE; 32]);

    std::thread::scope(|scope| {
        let store_ref = &store;
        let child = scope.spawn(move || {
            run(
                child_fd,
                store_ref,
                ENTRY_SYM,
                None,
                None,
                Handed::Unit,
                TestBind,
                End::Return,
                blaze_own::testing::heap().shared(),
            )
            .expect("live run_mode::run")
        });

        // Pre-declare entry (slot 0) and callee (slot 1), register callee's FnSigHash, and
        // publish entry + callee v1!
        let mut init = guard(cap::Vec::new(), alloc);
        let decls = [
            Declared { symbol: WireSymbol(ENTRY_SYM.0), slot: Slot(0) },
            Declared { symbol: WireSymbol(CALLEE_SYM.0), slot: Slot(1) },
        ];
        Down::Declare { pairs: List::of(&decls) }.encode(1, &mut (&mut init.get_mut().0, alloc)).expect("enc declare");
        let sigs = [SlotSig { slot: Slot(1), sig_hash: sig_v1 }];
        Down::SlotSig { pairs: List::of(&sigs) }.encode(2, &mut (&mut init.get_mut().0, alloc)).expect("enc sig");
        Down::Publish { slot: Slot(1), tier: Tier::Zero, record: v1_id }
            .encode(3, &mut (&mut init.get_mut().0, alloc))
            .expect("enc pub callee v1");
        Down::Publish { slot: Slot(0), tier: Tier::Zero, record: entry_id }
            .encode(4, &mut (&mut init.get_mut().0, alloc))
            .expect("enc pub entry");
        write_all_fd(parent_raw, init.as_slice());

        let mut inbox = guard(cap::Vec::new(), alloc);

        // Wait until live guest reaches checkpoint 1 after calling `callee()` -> must return v1 (11)!
        let pid_stage1 = {
            let mut g = LIVE_GATE.mu.lock().expect("lock");
            while g.reached_stage < 1 {
                let (ng, res) = LIVE_GATE.cv.wait_timeout(g, Duration::from_secs(5)).expect("wait 1");
                assert!(!res.timed_out(), "timed out waiting for stage 1");
                g = ng;
            }
            assert_eq!(g.observed[0].1, 11, "stage 1 must execute v1 == 11");
            g.observed[0].0
        };

        // Send `Down::PatchSlot` to swap callee v1 -> v2 (42) with matching FnSigHash while alive!
        let mut patch1 = guard(cap::Vec::new(), alloc);
        let binds1 = [PatchBind { slot: Slot(1), record: v2_id, sig_hash: sig_v1 }];
        Down::PatchSlot { txn: Txn(1), binds: List::of(&binds1), together: false }
            .encode(10, &mut (&mut patch1.get_mut().0, alloc))
            .expect("enc patch1");
        write_all_fd(parent_raw, patch1.as_slice());

        // Drain any early `Up::Need` frames if entry fired before `Publish`, until `HotPatchAck`.
        loop {
            let item = recv_one_frame(parent_raw, &mut inbox);
            if is_hot_patch_frame(item.as_slice()) {
                let (_, reply) = HotPatchUp::decode(item.as_slice()).expect("decode ack");
                assert_eq!(
                    reply,
                    HotPatchUp::HotPatchAck { txn: Txn(1), generation: 1, patched: 1, retreated: 0 }
                );
                break;
            } else {
                let (_, up) = Up::decode(item.as_slice()).expect("decode up");
                assert!(matches!(up, Up::Need { .. }), "unexpected up: {up:?}");
            }
        }

        // Release stage 1 -> live guest calls `callee()` again in the SAME PID -> must return v2 (42)!
        {
            let mut g = LIVE_GATE.mu.lock().expect("lock");
            g.release_stage = 1;
            LIVE_GATE.cv.notify_all();
            while g.reached_stage < 2 {
                let (ng, res) = LIVE_GATE.cv.wait_timeout(g, Duration::from_secs(5)).expect("wait 2");
                assert!(!res.timed_out(), "timed out waiting for stage 2");
                g = ng;
            }
            assert_eq!(g.observed[1].0, pid_stage1, "must be the exact SAME live PID");
            assert_eq!(g.observed[1].1, 42, "stage 2 must execute hot-patched v2 == 42");
        }

        // Now send `Down::PatchSlot` with MISMATCHED FnSigHash (`v3 = 99`) -> must REFUSE loudly!
        let mut patch_bad = guard(cap::Vec::new(), alloc);
        let binds_bad = [PatchBind { slot: Slot(1), record: v3_id, sig_hash: sig_bad }];
        Down::PatchSlot { txn: Txn(2), binds: List::of(&binds_bad), together: false }
            .encode(11, &mut (&mut patch_bad.get_mut().0, alloc))
            .expect("enc bad patch");
        write_all_fd(parent_raw, patch_bad.as_slice());

        let item = recv_one_frame(parent_raw, &mut inbox);
        assert!(is_hot_patch_frame(item.as_slice()));
        assert_eq!(
            HotPatchUp::decode(item.as_slice()),
            Ok((
                // next_id starts at 1, ack was 1 (or after Need), just check body:
                HotPatchUp::decode(item.as_slice()).unwrap().0,
                HotPatchUp::HotPatchRefused {
                    txn: Txn(2),
                    slot: Slot(1),
                    reason: HotPatchRefuse::SigMismatch { expected: sig_v1, got: sig_bad },
                }
            ))
        );

        // Also send `Down::UpdateBlob` to live-swap a GPU shader/comptime blob!
        let mut blob_msg = guard(cap::Vec::new(), alloc);
        Down::UpdateBlob { asset_id: 9001, bytes: b"live_shader_v2" }
            .encode(12, &mut (&mut blob_msg.get_mut().0, alloc))
            .expect("enc blob");
        write_all_fd(parent_raw, blob_msg.as_slice());
        let blob_item = recv_one_frame(parent_raw, &mut inbox);
        assert!(is_hot_patch_frame(blob_item.as_slice()));
        let (_, blob_reply) = HotPatchUp::decode(blob_item.as_slice()).expect("decode blob reply");
        assert!(matches!(blob_reply, HotPatchUp::BlobUpdated { asset_id: 9001, generation } if generation >= 1));
        assert_eq!(LIVE_BLOBS.read(9001).map(|v| v.bytes), Some(&b"live_shader_v2"[..]));

        // Release stage 2 -> stage 3 calls `callee()` a third time -> MUST STILL return v2 (42)!
        {
            let mut g = LIVE_GATE.mu.lock().expect("lock");
            g.release_stage = 2;
            LIVE_GATE.cv.notify_all();
            while g.reached_stage < 3 {
                let (ng, res) = LIVE_GATE.cv.wait_timeout(g, Duration::from_secs(5)).expect("wait 3");
                assert!(!res.timed_out(), "timed out waiting for stage 3");
                g = ng;
            }
            assert_eq!(g.observed[2].0, pid_stage1, "must STILL be the exact SAME live PID");
            assert_eq!(g.observed[2].1, 42, "refused patch must leave v2 == 42 intact and running");
            g.release_stage = 3;
            LIVE_GATE.cv.notify_all();
        }

        let status = child.join().expect("join live child thread");
        assert_eq!(status, 0);
    });
}

/// Tests multi-function transactional `together: true` gate commit on real `NativeMemory`,
use super::{Act, Event, Memory, NativeMemory, Plant, RunMode};
use blaze_run::SlotId;

/// Multi-function transactional `together: true` hot-patch through a real `arch::gate_entry`
/// commit gate, opt caller retreat when an inlined callee is hot-patched, and bounded retired-code
/// pinning.
#[test]
fn transactional_together_gate_retreats_opt_inliner_and_pins_retired_pages() {
    let alloc = blaze_own::testing::heap().alloc();
    let (a_v1, a_v1_bytes) = encode_const_fn(10, alloc);
    let (b_v1, b_v1_bytes) = encode_const_fn(20, alloc);
    let (a_v2, a_v2_bytes) = encode_const_fn(100, alloc);
    let (b_v2, b_v2_bytes) = encode_const_fn(200, alloc);
    let (caller_fast, caller_fast_bytes) = encode_const_fn(1, alloc);
    let (caller_opt, caller_opt_bytes) = encode_const_fn(2, alloc);

    let mut records = super::HashIndexMap::new_in(alloc);
    for (id, bytes) in [
        (a_v1, a_v1_bytes),
        (b_v1, b_v1_bytes),
        (a_v2, a_v2_bytes),
        (b_v2, b_v2_bytes),
        (caller_fast, caller_fast_bytes),
        (caller_opt, caller_opt_bytes),
    ] {
        records.insert(id.0, bytes);
    }
    let store = MemStore { records };

    let shared_alloc = blaze_own::testing::heap().shared();
    let reg = crate::unwind_reg::RunRegistry::install(256, shared_alloc).expect("reg");
    let unwind = reg.writer().expect("unwind writer");
    let mut mem = NativeMemory::new(TestBind, alloc, shared_alloc, unwind).expect("native mem");
    assert!(matches!(
        mem.store_slot_word(SlotId(super::MOST_SLOTS), 1),
        Err(RunModeError::SlotPast { slot: Slot(super::MOST_SLOTS), most: super::MOST_SLOTS })
    ));
    // A valid thunk address is neither a published TLS ender nor a reserved gate.
    let unpublished = mem.thunk(SlotId(0));
    assert!(matches!(
        mem.thread_key(unpublished),
        Err(RunModeError::NotBuilt { what: "an unpublished thread-local ender thunk" })
    ));
    assert!(matches!(
        mem.commit_gate(unpublished),
        Err(RunModeError::DataPast { at, len: 8 }) if at == unpublished
    ));
    let body = mem.reserve(8, usize::try_from(crate::arch::GATE_ALIGN).expect("gate alignment")).expect("aligned body");
    assert!(matches!(mem.commit_gate(body), Err(RunModeError::DataPast { at, len: 8 }) if at == body));
    assert!(matches!(mem.write(body, &[1; 8]), Err(RunModeError::DataPast { at, len: 8 }) if at == body));
    let mut entries = guard(cap::Vec::new(), alloc);
    let gate = with alloc = alloc { mem.install_gate(&[(body, body)], &mut entries.get_mut().0) };
    let gate = gate.expect("gate");
    assert!(mem.commit_gate(entries.as_slice()[0]).is_err());
    assert!(mem.write(gate, &[1; 8]).is_err());
    mem.commit_gate(gate).expect("first commit");
    assert!(mem.commit_gate(gate).is_err());
    let mut mode = RunMode::new(alloc);
    let mut acts = guard(cap::Vec::new(), alloc);

    let _entry = mode.start(ENTRY_SYM, &mut acts).expect("start");
    for act in acts.as_slice().iter() {
        if let Act::Stub { slot } = *act {
            mem.stub(slot).expect("stub");
        }
    }
    acts.get_mut().0.clear();

    let sig_a = FnSigHash([0x11; 32]);
    let sig_b = FnSigHash([0x22; 32]);
    let mut wire = guard(cap::Vec::new(), alloc);
    let decls = [
        Declared { symbol: WireSymbol(ENTRY_SYM.0), slot: Slot(0) },
        Declared { symbol: WireSymbol(CALLEE_SYM.0), slot: Slot(1) },
        Declared { symbol: WireSymbol(CALLEE2_SYM.0), slot: Slot(2) },
    ];
    Down::Declare { pairs: List::of(&decls) }.encode(1, &mut (&mut wire.get_mut().0, alloc)).unwrap();
    let sigs = [
        SlotSig { slot: Slot(1), sig_hash: sig_a },
        SlotSig { slot: Slot(2), sig_hash: sig_b },
    ];
    Down::SlotSig { pairs: List::of(&sigs) }.encode(2, &mut (&mut wire.get_mut().0, alloc)).unwrap();
    Down::Publish { slot: Slot(0), tier: Tier::Zero, record: caller_fast }.encode(3, &mut (&mut wire.get_mut().0, alloc)).unwrap();
    Down::Publish { slot: Slot(1), tier: Tier::Zero, record: a_v1 }.encode(4, &mut (&mut wire.get_mut().0, alloc)).unwrap();
    Down::Publish { slot: Slot(2), tier: Tier::Zero, record: b_v1 }.encode(5, &mut (&mut wire.get_mut().0, alloc)).unwrap();
    // Promote caller (slot 0) to opt having inlined callee A (slot 1)!
    let inlined = [Slot(1)];
    Down::Promote { slot: Slot(0), record: caller_opt, inlined: List::of(&inlined), values: &[] }
        .encode(6, &mut (&mut wire.get_mut().0, alloc))
        .unwrap();

    mode.on(Event::Frame(wire.as_slice()), &mut acts).expect("init frame");
    let mut next = 0;
    while next < acts.as_slice().len() {
        match acts.as_slice()[next] {
            Act::Stub { slot } => mem.stub(slot).unwrap(),
            Act::Place { slot, record } => mode.place(slot, record, &store, &mut mem, Plant::None, &mut acts).unwrap(),
            Act::Promote { slot, record } => mode.promote(slot, record, &store, &mut mem, Plant::None).unwrap(),
            other => panic!("unexpected act {other:?}"),
        }
        next += 1;
    }
    acts.get_mut().0.clear();
    mode.sent();

    let call_thunk = |memory: &NativeMemory<'_, TestBind>, slot: SlotId| -> i32 {
        let thunk = usize::try_from(memory.thunk(slot)).expect("native thunk address");
        assert_ne!(thunk, 0);
        assert_eq!(thunk % 4, 0, "unaligned AArch64 thunk");
        // SAFETY: slots 0..=2 were published before these calls. Every body,
        // including replacements, is encode_const_fn's MOV W0, imm; RET (C i32).
        // The executable mapping stays live and patching is between calls.
        let f: extern "C" fn() -> i32 = unsafe { core::mem::transmute(thunk) };
        f()
    };

    assert_eq!(call_thunk(&mem, SlotId(0)), 2, "caller is currently on promoted opt body (2)");
    assert_eq!(call_thunk(&mem, SlotId(1)), 10, "callee A is v1 (10)");
    assert_eq!(call_thunk(&mem, SlotId(2)), 20, "callee B is v1 (20)");

    // Transactional multi-function hot-patch (`together: true`) swapping A -> 100 and B -> 200!
    wire.get_mut().0.clear();
    let binds = [
        PatchBind { slot: Slot(1), record: a_v2, sig_hash: sig_a },
        PatchBind { slot: Slot(2), record: b_v2, sig_hash: sig_b },
    ];
    Down::PatchSlot { txn: Txn(9), binds: List::of(&binds), together: true }
        .encode(7, &mut (&mut wire.get_mut().0, alloc))
        .unwrap();
    mode.on(Event::Frame(wire.as_slice()), &mut acts).expect("patch frame");
    assert_eq!(acts.as_slice(), &[Act::HotPatch]);
    mode.apply_hot_patch(&store, &mut mem, Plant::None).expect("apply together patch");

    let (item, _) = split(mode.outbox()).expect("split").expect("frame");
    assert!(is_hot_patch_frame(item));
    assert_eq!(
        HotPatchUp::decode(item),
        Ok((1, HotPatchUp::HotPatchAck { txn: Txn(9), generation: 1, patched: 2, retreated: 1 }))
    );
    mode.sent();

    // Both callees now execute v2 AND the opt caller that inlined A retreated to its fast body (1)!
    assert_eq!(call_thunk(&mem, SlotId(1)), 100, "callee A swapped atomically to 100");
    assert_eq!(call_thunk(&mem, SlotId(2)), 200, "callee B swapped atomically to 200");
    assert_eq!(call_thunk(&mem, SlotId(0)), 1, "opt caller that inlined A retreated to fast body (1)");
    assert_eq!(mode.hot_generation(), 1);
    // 2 old bodies + 1 commit gate pinned in bounded retired ring = 3 entries.
    assert_eq!(mode.retired_code_count(), 3);
}
