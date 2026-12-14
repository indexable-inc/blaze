//! Native Windows ARM64 slot publication without a launcher process or a Unix socket.
//! Exercise a prepublished leaf across promotion and a first call through the lazy resolver.
#![cfg(all(windows, target_arch = "aarch64"))]

use core::ffi::CStr;

use blaze_code::a64::RET;
use blaze_code::record::Symbol;
use blaze_launch::wire::run::{Declared, Down, Symbol as WireSymbol};
use blaze_launch::wire::{List, RecordId};
use blaze_launch::{Slot, Tier};
use blaze_launch_rt::run_mode::{
    Act, Bind, BindError, Event, Memory, NativeMemory, Plant, RecordSource, RunMode, RunModeError,
};
use blaze_launch_rt::unwind_reg::Registry;
use blaze_own::{Box, Vec};
use blaze_tier::record::{Emitted, encode, seal};

struct InlineOnly;

impl Bind for InlineOnly {
    fn address(&mut self, _name: &str, _cname: &CStr) -> Result<u64, BindError> {
        panic!("a leaf slot must not bind imports")
    }
}

impl RecordSource for InlineOnly {
    fn bytes(&self, _id: RecordId) -> Result<&[u8], RunModeError> {
        panic!("the test sends every record inline")
    }
}

#[test]
fn arm64_promotes_the_live_entry_thunk() {
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let shared = heap.shared();
    let registry = Box::leak_static(Box::new_in(Registry::new_in(4, shared).expect("registry"), shared));
    let writer = registry.writer().expect("unwind writer");
    let mut memory = NativeMemory::new(InlineOnly, alloc, shared, writer).expect("dual-view code");
    let mut mode = RunMode::new(alloc);
    let mut acts = Vec::new_in(alloc);
    let symbol = Symbol::of_name("arm64_slot_entry");
    let entry = mode.start(symbol, &mut acts).expect("entry slot");
    assert_eq!(acts.as_slice(), &[Act::Stub { slot: entry }]);
    memory.stub(entry).expect("write and flush thunk");
    let thunk = memory.thunk(entry);
    let slot = Slot(7); // The wire number deliberately differs from the local slot.
    let pairs = [Declared { symbol: WireSymbol(symbol.0), slot }];
    let mut wire = Vec::new_in(alloc);
    Down::Declare { pairs: List::of(&pairs) }.encode(1, &mut wire).expect("declare");

    for (id, value) in [(2u64, 42u32), (4, 43)] {
        let mut body = Emitted::new_in(alloc);
        body.code.extend_from_slice(&(0x5280_0000u32 | (value << 5)).to_le_bytes()); // movz w0, #value
        body.code.extend_from_slice(&RET.to_le_bytes());
        let mut bytes = Vec::new_in(alloc);
        encode(&seal(body).expect("seal leaf"), &mut bytes);
        let record = RecordId(blaze_blake3::hash(&bytes));
        let total = u64::try_from(bytes.len()).expect("record length");
        Down::Bytes { record, at: 0, total, part: &bytes }.encode(id, &mut wire).expect("inline");
        let (message, action) = if id == 2 {
            (Down::Publish { slot, tier: Tier::Zero, record }, Act::Place { slot: entry, record })
        } else {
            (
                Down::Promote { slot, record, inlined: List::of(&[]), values: &[] },
                Act::Promote { slot: entry, record },
            )
        };
        message.encode(id + 1, &mut wire).expect("publication");
        acts.clear();
        mode.on(Event::Frame(&wire), &mut acts).expect("read frames");
        wire.clear();
        assert_eq!(acts.as_slice(), &[action]);
        if id == 2 {
            mode.place(entry, record, &InlineOnly, &mut memory, Plant::None, &mut acts).expect("place");
        } else {
            mode.promote(entry, record, &InlineOnly, &mut memory, Plant::None).expect("promote");
        }
        assert_eq!(memory.thunk(entry), thunk);
        // SAFETY: publication above installed a Windows ARM64 C leaf returning
        // a u32 in w0. Its code and the original thunk remain mapped across promotion.
        let call: extern "C" fn() -> u32 = unsafe { core::mem::transmute(thunk as usize) };
        assert_eq!(call(), value);
    }
    assert_eq!(mode.promoted_count(), 1);
}

// Delay publication until the first call reaches the resolver. A prepublished
// body could satisfy the entry thunk without exercising the lazy stub at all.
#[test]
fn windows_arm64_lazy_c_main() {
    use std::sync::Arc;
    use std::time::{Duration, Instant};

    use blaze_launch::wire::run::{Needed, Up};
    use blaze_launch::wire::split;
    use blaze_launch_rt::run_mode::{
        Dlsym, Folder, InProcessBridge, InProcessHanded, InProcessRecv, LauncherOwn, run_in_process,
    };
    use blaze_launch_rt::stub_wait::STUB_BOUND;

    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let entry = Symbol::of_name("windows_arm64_lazy_c_main");
    let symbol = WireSymbol(entry.0);
    // The local entry slot is 0. Use a distinct wire slot to check translation.
    let slot = Slot(7);
    let pairs = [Declared { symbol, slot }];
    let mut body = Emitted::new_in(alloc);
    // int main(int argc, char **argv) { return argc + 40; }
    // The resolver must preserve w0 across its call back into the runtime.
    body.code.extend_from_slice(&0x1100_a000u32.to_le_bytes()); // add w0, w0, #40
    body.code.extend_from_slice(&RET.to_le_bytes());
    let mut bytes = Vec::new_in(alloc);
    encode(&seal(body).expect("seal ARM64 entry"), &mut bytes);
    let record = RecordId(blaze_blake3::hash(&bytes));
    let total = u64::try_from(bytes.len()).expect("record length");
    let mut reply = Vec::new_in(alloc);
    Down::Bytes { record, at: 0, total, part: &bytes }.encode(1, &mut reply).expect("inline code");
    Down::Declare { pairs: List::of(&pairs) }.encode(2, &mut reply).expect("declare entry");
    Down::Publish { slot, tier: Tier::Zero, record }.encode(3, &mut reply).expect("publish entry");

    let bridge = InProcessBridge::new().expect("create in-process bridge");
    let guest = Arc::clone(&bridge);
    // Keep ownership of the join handle outside a thread scope. On a broken
    // startup the parent can report the failure without waiting in scope teardown.
    let runner = std::thread::spawn(move || {
        type NoHost = fn() -> Result<((), ()), &'static str>;
        run_in_process::<_, _, NoHost, (), ()>(
            &guest, &Folder::new(b"."), entry, None, None, &["jit-smoke", "arg"],
            InProcessHanded::CMain, LauncherOwn::new(Dlsym), heap.shared(),
        ).map_err(|why| why.to_string())
    });

    let mut inbox = Vec::new_in(alloc);
    let mut answered = false;
    let mut progress = Instant::now();
    loop {
        match bridge.recv_into(&mut inbox, Duration::from_secs(1)) {
            InProcessRecv::Bytes(_) => {
                progress = Instant::now();
                let Some((frame, used)) = split(&inbox).expect("valid run frame") else { continue };
                assert_eq!(used, inbox.len(), "unexpected second frame");
                let (_, up) = Up::decode(frame).expect("decode first call");
                assert!(matches!(up, Up::Need { need: Needed::Symbol(name), .. } if name == symbol));
                assert!(!answered, "entry requested twice");
                assert!(bridge.send_to_guest(&reply), "guest closed before publication");
                answered = true;
                inbox.clear();
            }
            InProcessRecv::Closed => break,
            InProcessRecv::TimedOut => {
                if runner.is_finished() {
                    break;
                }
                // Follow the launcher's own idle bound, measured from the
                // last wire progress. A slow start has no separate deadline.
                if progress.elapsed() >= STUB_BOUND {
                    bridge.request_stop();
                    panic!("no JIT progress, answered={answered}, error={:?}", bridge.take_runtime_error());
                }
            }
        }
    }
    let status = runner.join().expect("JIT runner panicked").expect("JIT startup or execution failed");
    assert_eq!(bridge.take_runtime_error(), None);
    assert!(answered, "first call never asked for its entry");
    assert!(inbox.is_empty(), "incomplete frame at shutdown");
    assert_eq!(status, 42, "ARM64 C main must receive both arguments");
}
