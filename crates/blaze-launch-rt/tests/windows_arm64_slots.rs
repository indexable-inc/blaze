//! Native Windows ARM64 slot publication without a launcher process or a Unix socket.
//! Exercise a prepublished leaf across promotion and a first call through the lazy resolver.
#![cfg(all(windows, target_arch = "aarch64"))]

use core::ffi::CStr;

use blaze_code::a64::RET;
use blaze_code::record::Symbol;
use blaze_launch::wire::run::{Declared, Down, Symbol as WireSymbol, WindowsTestOutcome};
use blaze_launch::wire::{List, RecordId};
use blaze_launch::{Slot, Tier};
use blaze_launch_rt::run_mode::{
    Act, Bind, BindError, Event, Memory, NativeMemory, Plant, RecordSource, RunMode, RunModeError,
};
use blaze_launch_rt::unwind_reg::Registry;
use blaze_own::{Box, Vec};
use blaze_tier::record::{Emitted, encoded, seal};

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
fn windows_arm64_binds_and_runs_wide_builtins() {
    use blaze_launch_rt::run_mode::{Dlsym, LauncherOwn};

    let heap = blaze_own::testing::heap();
    let shared = heap.shared();
    let registry = Box::leak_static(Box::new_in(Registry::new_in(4, shared).expect("registry"), shared));
    let writer = registry.writer().expect("unwind writer");
    let bind = LauncherOwn::new(Dlsym);
    let mut memory = NativeMemory::new(bind, heap.alloc(), shared, writer).expect("dual-view code");
    let record = RecordId([0x12; 32]);
    memory.begin_code_batch();
    for name in [
        "__udivti3", "__umodti3", "__divti3", "__modti3",
        "__floatuntisf", "__floatuntidf", "__floattisf", "__floattidf",
        "__fixunssfti", "__fixunsdfti", "__fixsfti", "__fixdfti",
    ] {
        let symbol = Symbol::of_name(name);
        let at = memory.reserve(0, 4).expect("next run address");
        let bound = memory.outside(record, symbol, name, false).expect("bind compiler leaf");
        assert_eq!(bound.value, at);
        assert_eq!(memory.outside(record, symbol, name, true).expect("cached word"), bound);
        if name == "__umodti3" {
            // SAFETY: the published leaf accepts x1:x0 and x3:x2, returns x1:x0,
            // and stays executable throughout this call. Only read the low word.
            let rem: extern "C" fn(u64, u64, u64, u64) -> u64 = unsafe { core::mem::transmute(bound.value) };
            assert_eq!(rem(9, 1, 10, 0), 5); // (2^64 + 9) % 10
        }
    }
    memory.finish_code_batch().expect("finish batch");
}

#[test]
fn windows_arm64_ucrt_calls_and_registered_frames() {
    use blaze_launch_rt::run_mode::{Dlsym, LauncherOwn};
    use blaze_sys::windows::diagnostics::{
        CONTEXT, RtlLookupFunctionEntry, RtlVirtualUnwind, UNW_FLAG_NHANDLER,
    };

    let heap = blaze_own::testing::heap();
    let shared = heap.shared();
    let registry = Box::leak_static(Box::new_in(Registry::new_in(6, shared).expect("registry"), shared));
    let writer = registry.writer().expect("unwind writer");
    let mut memory = NativeMemory::new(LauncherOwn::new(Dlsym), heap.alloc(), shared, writer).expect("code");
    let record = RecordId([0x35; 32]);
    memory.begin_code_batch();
    for (name, frame_size) in [
        ("snprintf", 80), ("printf", 80), ("fprintf", 80),
        ("vsnprintf", 16), ("ldexpf", 16), ("frexpf", 16),
    ] {
        let expected = memory.reserve(0, 4).expect("next code address");
        let symbol = Symbol::of_name(name);
        let body = memory.outside(record, symbol, name, false).expect("SDK wrapper").value;
        assert_eq!(body, expected);
        assert_eq!(memory.outside(record, symbol, name, true).expect("cached wrapper").value, body);
        let mut base = 0;
        let pc = body as usize + 8;
        // SAFETY: base is writable and the table is retained for this run.
        let table = unsafe { RtlLookupFunctionEntry(pc, &mut base, core::ptr::null_mut()) };
        assert!(!table.is_null());
        assert_eq!(table as u64, registry.lookup(body).expect("registered wrapper").eh_at);

        #[repr(C, align(16))]
        struct Saved([u64; 10]);
        let saved = Saved([0, body + 4, 0, 0, 0, 0, 0, 0, 0, 0]);
        let sp = saved.0.as_ptr() as u64;
        // SAFETY: integer-only Windows ARM64 context. At +8 FP points to
        // the saved FP/LR, followed by argument homes on variadic wrappers.
        unsafe {
            let mut context: CONTEXT = core::mem::zeroed();
            context.Sp = sp;
            context.Pc = pc as u64;
            context.Anonymous.X[29] = sp;
            let mut data = core::ptr::null_mut();
            let mut establisher = 0;
            let handler = RtlVirtualUnwind(UNW_FLAG_NHANDLER, base, pc, table, &mut context,
                &mut data, &mut establisher, core::ptr::null_mut());
            assert!(handler.is_none());
            assert_eq!(context.Sp, sp + frame_size);
            assert_eq!(context.Pc, body + 4);
        }
        // SAFETY: the published wrappers implement these exact C signatures.
        // snprintf receives five register varargs and two stacked arguments.
        unsafe {
            if name == "snprintf" {
                let snprintf: unsafe extern "C" fn(*mut u8, usize, *const u8, ...) -> i32 =
                    core::mem::transmute(body);
                let mut buf = [0u8; 10];
                let written = snprintf(buf.as_mut_ptr(), buf.len(), b"%d%d%d%d%d%d%.1f\0".as_ptr(),
                    1, 2, 3, 4, 5, 6, 7.5f64);
                assert_eq!(written, 9);
                assert_eq!(buf, *b"1234567.5\0");
            } else if name == "vsnprintf" {
                let vsnprintf: unsafe extern "C" fn(*mut u8, usize, *const u8, *const u64) -> i32 =
                    core::mem::transmute(body);
                let args = [12345u64];
                let mut buf = [b'!'; 5];
                assert_eq!(vsnprintf(buf.as_mut_ptr(), 4, b"%d\0".as_ptr(), args.as_ptr()), 5);
                assert_eq!(buf, *b"123\0!");
            } else if name == "printf" {
                let printf: unsafe extern "C" fn(*const u8, ...) -> i32 = core::mem::transmute(body);
                assert_eq!(printf(b"%s\0".as_ptr(), b"\0".as_ptr()), 0);
            } else if name == "fprintf" {
                let stream = Dlsym.address("ucrtbase.dll!__acrt_iob_func", c"ucrtbase.dll!__acrt_iob_func").expect("iob");
                let iob: unsafe extern "C" fn(u32) -> *mut u8 = core::mem::transmute(stream);
                let stdout = iob(1);
                assert!(!stdout.is_null());
                let fprintf: unsafe extern "C" fn(*mut u8, *const u8, ...) -> i32 = core::mem::transmute(body);
                assert_eq!(fprintf(stdout, b"%s\0".as_ptr(), b"\0".as_ptr()), 0);
            } else if name == "ldexpf" {
                let ldexpf: unsafe extern "C" fn(f32, i32) -> f32 = core::mem::transmute(body);
                assert_eq!(ldexpf(0.75, 4), 12.0);
            } else if name == "frexpf" {
                let frexpf: unsafe extern "C" fn(f32, *mut i32) -> f32 = core::mem::transmute(body);
                let mut exponent = 0;
                assert_eq!(frexpf(12.0, &mut exponent), 0.75);
                assert_eq!(exponent, 4);
            }
        }
    }
    let explicit = "ucrtbase.dll!snprintf";
    let missing = memory.outside(record, Symbol::of_name(explicit), explicit, true).expect("weak import");
    let direct = Dlsym.address(explicit, c"ucrtbase.dll!snprintf").unwrap_or(0);
    assert_eq!(missing.value, direct, "a qualified import cannot select an SDK inline wrapper");
    memory.finish_code_batch().expect("finish batch");

    struct RefuseStream;
    impl Bind for RefuseStream {
        fn arm64_runtime(&self) -> bool { true }
        fn address(&mut self, name: &str, _: &CStr) -> Result<u64, BindError> {
            assert_eq!(name, "ucrtbase.dll!__acrt_iob_func");
            Err(BindError::NotInTable)
        }
    }
    drop(memory);
    let writer = registry.writer().expect("release prior writer");
    let mut denied = NativeMemory::new(RefuseStream, heap.alloc(), shared, writer).expect("code");
    let result = denied.outside(record, Symbol::of_name("printf"), "printf", true);
    assert!(matches!(result, Err(RunModeError::Outside { why, .. }) if why == BindError::NotInTable.reason()));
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
        with alloc = alloc {
            body.code.extend_from_slice(&(0x5280_0000u32 | (value << 5)).to_le_bytes()); // movz w0, #value
            body.code.extend_from_slice(&RET.to_le_bytes());
        }
        let bytes = encoded(&seal(body).expect("seal leaf"), alloc);
        let bytes = bytes.as_slice();
        let record = RecordId(blaze_blake3::hash(bytes));
        let total = u64::try_from(bytes.len()).expect("record length");
        Down::Bytes { record, at: 0, total, part: bytes }.encode(id, &mut wire).expect("inline");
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

#[test]
fn windows_arm64_lazy_c_main() {
    let mut body = Emitted::new_in(blaze_own::testing::heap().alloc());
    // int main(int argc, char **argv) { return argc + 40; }
    // The resolver must preserve w0 across its call back into the runtime.
    with alloc = body.allocator() {
        body.code.extend_from_slice(&0x1100_a000u32.to_le_bytes()); // add w0, w0, #40
        body.code.extend_from_slice(&RET.to_le_bytes());
    }
    let status = run_lazy_c_main("windows_arm64_lazy_c_main", body, &[], None);
    assert_eq!(status, 42, "ARM64 C main must receive both arguments");
}

#[test]
fn windows_arm64_lazy_tls() {
    use blaze_code::a64::{ADRP, BLR_X16, LDP_FP_LR, LDR64, MOV_FP_SP, STP_FP_LR};
    use blaze_code::record::{Space, Target};
    use blaze_code::tls::{DESC_ROOT, windows_hosted_descriptor};
    use blaze_code::unwind::Frame;
    use blaze_tier::record::{DeclaredKind, DeclaredRow, Reloc, RelocKind};

    let mut body = Emitted::new_in(blaze_own::testing::heap().alloc());
    let descriptor = windows_hosted_descriptor();
    let a = Symbol::of_name("guest_a");
    let b = Symbol::of_name("guest_b");
    let desc = body.target(Target { space: Space::Static, symbol: descriptor });
    let first = body.target(Target { space: Space::Tls, symbol: a });
    let second = body.target(Target { space: Space::Tls, symbol: b });
    with alloc = body.allocator() {
        body.declared.push(DeclaredRow { symbol: descriptor, kind: DeclaredKind::TlsDescriptor, item: 0, at: 0, len: 0 });
        for (symbol, item) in [(a, 1), (b, 2)] {
            body.declared.push(DeclaredRow { symbol, kind: DeclaredKind::ThreadLocal, item, at: 0, len: 0 });
        }

        // A += 2, B += 3, return A. Reacquire A via the getter so reinitializing
        // it returns 40 and aliasing both indexes returns 45 instead of 42.
        body.unwind_frame = Some(Frame::PLAIN);
        body.code.extend_from_slice(&STP_FP_LR.to_le_bytes());
        body.code.extend_from_slice(&MOV_FP_SP.to_le_bytes());
        assert_eq!(DESC_ROOT, 8);
        for (index, add) in [(first, 2u32), (second, 3), (first, 0)] {
            for (reg, target) in [(0u32, desc), (1, index)] {
                let at = u32::try_from(body.code.len()).expect("GOT load offset");
                body.code.extend_from_slice(&(ADRP.1 | reg).to_le_bytes());
                body.code.extend_from_slice(&(LDR64.1 | (reg << 5) | reg).to_le_bytes());
                body.relocs.push(Reloc { at, in_relro: false, kind: RelocKind::GotPage21, target, addend: 0 });
                body.relocs.push(Reloc { at: at + 4, in_relro: false, kind: RelocKind::GotPageOff12, target, addend: 0 });
            }
            body.code.extend_from_slice(&0xf940_0410u32.to_le_bytes()); // ldr x16, [x0, #8]
            body.code.extend_from_slice(&BLR_X16.to_le_bytes()); // get(descriptor, index)
            if add != 0 {
                body.code.extend_from_slice(&0xb940_0001u32.to_le_bytes()); // ldr w1, [x0]
                body.code.extend_from_slice(&(0x1100_0021u32 | (add << 10)).to_le_bytes()); // add w1, w1, #add
                body.code.extend_from_slice(&0xb900_0001u32.to_le_bytes()); // str w1, [x0]
            }
        }
        body.code.extend_from_slice(&0xb940_0000u32.to_le_bytes()); // ldr w0, [x0]
        body.code.extend_from_slice(&LDP_FP_LR.to_le_bytes());
        body.code.extend_from_slice(&RET.to_le_bytes());
    }
    let status = run_lazy_c_main("windows_arm64_lazy_tls", body, &[(a, 40), (b, 7)], None);
    assert_eq!(status, 42, "TLS must preserve the mutated copy across getter calls");
}

#[test]
fn windows_arm64_lazy_child_destructor() {
    use std::sync::atomic::{AtomicU32, Ordering};
    use blaze_code::a64::{self, Reg};
    use blaze_code::record::{Space, Target};
    use blaze_code::unwind::Frame;
    use blaze_tier::record::{BasicDeclares, Reloc, RelocKind, declare};

    static RESULT: AtomicU32 = AtomicU32::new(0);
    struct OnExit(unsafe extern "C" fn() -> u32);
    impl Drop for OnExit {
        fn drop(&mut self) {
            // SAFETY: the run keeps both the lazy thunk and its eventual
            // body alive until Windows finishes this thread's destructors.
            RESULT.store(unsafe { (self.0)() }, Ordering::Release);
        }
    }
    std::thread_local! {
        static END: std::cell::OnceCell<OnExit> = const { std::cell::OnceCell::new() };
    }
    unsafe extern "system" fn worker(arg: *mut core::ffi::c_void) -> u32 {
        // SAFETY: the guest passes the declared thunk for a no-argument leaf.
        let thunk = unsafe { core::mem::transmute::<*mut core::ffi::c_void, unsafe extern "C" fn() -> u32>(arg) };
        END.with(|slot| { let _ = slot.set(OnExit(thunk)); });
        0
    }

    let mut body = Emitted::new_in(blaze_own::testing::heap().alloc());
    let cold = Symbol::of_name("first_called_at_child_exit");
    let thunk = body.target(Target { space: Space::Func, symbol: cold });
    let create = body.outside("kernel32.dll!CreateThread");
    let close = body.outside("kernel32.dll!CloseHandle");
    let start = worker as *const () as u64;
    body.unwind_frame = Some(Frame::PLAIN);
    // CloseHandle(CreateThread(NULL, 0, worker, thunk, 0, NULL)). Return
    // immediately, leaving the host's private handle as the only join.
    for instruction in [
        a64::STP_FP_LR,
        a64::MOV_FP_SP,
        a64::movz(Reg::new(0), 0, 0),
        a64::movz(Reg::new(1), 0, 0),
        a64::movz(Reg::new(2), start as u16, 0),
        a64::movk(Reg::new(2), (start >> 16) as u16, 1),
        a64::movk(Reg::new(2), (start >> 32) as u16, 2),
        a64::movk(Reg::new(2), (start >> 48) as u16, 3),
        0x9000_0003, // adrp x3, thunk@GOT
        0xf940_0063, // ldr x3, [x3, thunk@GOTLO12]
        a64::movz(Reg::new(4), 0, 0),
        a64::movz(Reg::new(5), 0, 0),
        0x9000_0010, // adrp x16, CreateThread@GOT
        0xf940_0210, // ldr x16, [x16, CreateThread@GOTLO12]
        a64::BLR_X16,
        0x9000_0010, // adrp x16, CloseHandle@GOT
        0xf940_0210, // ldr x16, [x16, CloseHandle@GOTLO12]
        a64::BLR_X16,
        a64::LDP_FP_LR,
        a64::RET,
    ] {
        with alloc = body.allocator() { body.code.extend_from_slice(&instruction.to_le_bytes()); }
    }
    for (at, target) in [(32, thunk), (48, create), (60, close)] {
        with alloc = body.allocator() {
            body.relocs.push(Reloc { at, in_relro: false, kind: RelocKind::GotPage21, target, addend: 0 });
            body.relocs.push(Reloc { at: at + 4, in_relro: false, kind: RelocKind::GotPageOff12, target, addend: 0 });
        }
    }
    declare(&mut body, &BasicDeclares).expect("declare destructor thunk");
    let status = run_lazy_c_main("windows_arm64_lazy_child_destructor", body, &[], Some(Extra::Child(cold)));
    assert_ne!(status, 0, "guest must receive a closeable handle");
    assert_eq!(RESULT.load(Ordering::Acquire), 42);
}

fn raising_test(guest: Symbol, catches: bool) -> Emitted<'static> {
    use blaze_code::a64::{self, Reg};
    use blaze_code::record::{Space, Target};
    use blaze_code::unwind::{Action, Frame, Row};
    use blaze_tier::record::{BasicDeclares, Reloc, RelocKind, declare};

    let mut body = Emitted::new_in(blaze_own::testing::heap().alloc());
    let cookie = body.target(Target { space: Space::Func, symbol: guest });
    let raise = body.outside("kernel32.dll!RaiseException");
    body.unwind_frame = Some(Frame::PLAIN);
    // The local catch may read the live stack value. The outer test wrapper
    // must discard the opaque payload without touching the unwound stack.
    for instruction in [
        a64::STP_FP_LR,
        a64::MOV_FP_SP,
        0xd100_83ff, // sub sp, sp, #32
        0x9000_0004, // adrp x4, guest@GOT
        0xf940_0084, // ldr x4, [x4, guest@GOTLO12]
        0x9100_43e5, // add x5, sp, #16
        a64::movz_w(Reg::new(6), 42, 0),
        0xb900_00a6, // str w6, [x5]
        0xa900_17e4, // stp x4, x5, [sp]
        a64::movz_w(Reg::new(0), 0x4c5a, 0),
        a64::movk_w(Reg::new(0), 0xe042, 1),
        a64::movz_w(Reg::new(1), 1, 0),
        a64::movz_w(Reg::new(2), 2, 0),
        a64::mov_sp(Reg::new(3), Reg::SP),
        0x9000_0010, // adrp x16, RaiseException@GOT
        0xf940_0210, // ldr x16, [x16, RaiseException@GOTLO12]
        a64::BLR_X16,
        a64::brk(0), // a noncontinuable exception must not return
        0xb940_0000, // catch: ldr w0, [x0]
        a64::mov_sp(Reg::SP, Reg::FP),
        a64::LDP_FP_LR,
        a64::RET,
    ] {
        with alloc = body.allocator() { body.code.extend_from_slice(&instruction.to_le_bytes()); }
    }
    for (at, target) in [(12, cookie), (56, raise)] {
        with alloc = body.allocator() {
            body.relocs.push(Reloc { at, in_relro: false, kind: RelocKind::GotPage21, target, addend: 0 });
            body.relocs.push(Reloc { at: at + 4, in_relro: false, kind: RelocKind::GotPageOff12, target, addend: 0 });
        }
    }
    if catches {
        let row = Row { start: 64, len: 4, landing: 72, action: Action::Catch };
        with alloc = body.allocator() {
            body.unwind.push(row);
            body.pads.push(row.pad());
        }
    }
    declare(&mut body, &BasicDeclares).expect("declare guest personality");
    body
}

#[test]
fn windows_arm64_lazy_seh_catch() {
    let guest = Symbol::of_name("guest_rust_eh_personality");
    let body = raising_test(guest, true);
    // Its thunk is a cookie only. A call to it would cause a second Need
    // and fail the lazy entry protocol assertion below.
    let status = run_lazy_c_main("windows_arm64_lazy_seh_catch", body, &[], Some(Extra::Personality(guest)));
    assert_eq!(status, 42, "SEH catch must receive its guest payload in x0");
}

#[test]
fn windows_arm64_test_entry_distinguishes_return_from_uncaught_panic() {
    use blaze_code::a64::{self, Reg};
    use WindowsTestOutcome::{Panicked, Returned};

    let guest = Symbol::of_name("guest_rust_eh_personality");
    let run = |body, unit| run_lazy("hosted_test", body, &[], Some(Extra::Personality(guest)), Some(unit));
    assert_eq!(run(raising_test(guest, false), true), Panicked);
    assert_eq!(run(raising_test(guest, true), false), Returned(42));
    for (unit, status) in [(true, 0), (false, 101)] {
        let mut body = Emitted::new_in(blaze_own::testing::heap().alloc());
        // Even a high word left over by the guest cannot set the wrapper tag.
        for word in [a64::movz(Reg::new(0), 101, 0), a64::movk(Reg::new(0), 1, 2), RET] {
            with alloc = body.allocator() { body.code.extend_from_slice(&word.to_le_bytes()); }
        }
        assert_eq!(run(body, unit), Returned(status));
    }
}

#[test]
fn windows_arm64_lazy_seh_cleanup_resume() {
    use blaze_code::a64::{self, Reg};
    use blaze_code::record::{Space, Target};
    use blaze_code::unwind::{Action, Frame, Row};
    use blaze_tier::record::{BasicDeclares, Reloc, RelocKind, declare};

    let name = "windows_arm64_lazy_seh_cleanup_resume";
    let mut body = Emitted::new_in(blaze_own::testing::heap().alloc());
    let guest = Symbol::of_name("guest_rust_eh_personality");
    let cookie = body.target(Target { space: Space::Func, symbol: guest });
    let raise = body.outside("kernel32.dll!RaiseException");
    body.unwind_frame = Some(Frame::PLAIN);
    // Recurse once. The outer frame owns [cookie, self, value] through
    // both raises. The inner frame has a cleanup followed by Resume.
    for instruction in [
        a64::STP_FP_LR,
        a64::MOV_FP_SP,
        0xd100_83ff, // sub sp, sp, #32
        a64::cbz(Reg::new(0), 12, 52).expect("inner frame"),
        0x9000_0004, // adrp x4, guest@GOT
        0xf940_0084, // ldr x4, [x4, guest@GOTLO12]
        a64::mov_sp(Reg::new(1), Reg::SP),
        0xa900_07e4, // stp x4, x1, [sp]
        a64::movz_w(Reg::new(6), 40, 0),
        0xb900_1026, // str w6, [x1, #16]
        a64::movz_w(Reg::new(0), 0, 0),
        a64::bl(44, 0, Symbol::of_name(name)).expect("recursive call"),
        a64::brk(0),
        a64::mov(Reg::new(3), Reg::new(1)), // inner frame, x3 = payload
    ] {
        with alloc = body.allocator() { body.code.extend_from_slice(&instruction.to_le_bytes()); }
    }
    for resume in [false, true] {
        if resume {
            // The first landing receives the payload in x0. Running the
            // cleanup twice, or skipping it altogether, changes the result.
            for instruction in [
                0xb940_1006, // ldr w6, [x0, #16]
                0x1100_08c6, // add w6, w6, #2
                0xb900_1006, // str w6, [x0, #16]
                a64::mov(Reg::new(3), Reg::new(0)),
            ] {
                with alloc = body.allocator() { body.code.extend_from_slice(&instruction.to_le_bytes()); }
            }
        }
        for instruction in [
            a64::movz_w(Reg::new(0), 0x4c5a, 0),
            a64::movk_w(Reg::new(0), 0xe042, 1),
            a64::movz_w(Reg::new(1), 1, 0),
            a64::movz_w(Reg::new(2), 2, 0),
            0x9000_0010, // adrp x16, RaiseException@GOT
            0xf940_0210, // ldr x16, [x16, RaiseException@GOTLO12]
            a64::BLR_X16,
            a64::brk(0),
        ] {
            with alloc = body.allocator() { body.code.extend_from_slice(&instruction.to_le_bytes()); }
        }
    }
    for instruction in [
        0xb940_1000, // outer catch: ldr w0, [x0, #16]
        a64::mov_sp(Reg::SP, Reg::FP),
        a64::LDP_FP_LR,
        a64::RET,
    ] {
        with alloc = body.allocator() { body.code.extend_from_slice(&instruction.to_le_bytes()); }
    }
    for (at, target) in [(16, cookie), (72, raise), (120, raise)] {
        with alloc = body.allocator() {
            body.relocs.push(Reloc { at, in_relro: false, kind: RelocKind::GotPage21, target, addend: 0 });
            body.relocs.push(Reloc { at: at + 4, in_relro: false, kind: RelocKind::GotPageOff12, target, addend: 0 });
        }
    }
    for row in [
        Row { start: 44, len: 4, landing: 136, action: Action::Catch },
        Row { start: 80, len: 4, landing: 88, action: Action::Cleanup },
        Row { start: 128, len: 4, landing: 0, action: Action::Continue },
    ] {
        with alloc = body.allocator() {
            body.unwind.push(row);
            body.pads.push(row.pad());
        }
    }
    declare(&mut body, &BasicDeclares).expect("declare guest personality");
    let status = run_lazy_c_main(name, body, &[], Some(Extra::Personality(guest)));
    assert_eq!(status, 42, "outer catch must see exactly one inner cleanup");
}

enum Extra {
    Personality(Symbol),
    Child(Symbol),
}

// Delay publication until the first call reaches the resolver. A prepublished
// body could satisfy the entry thunk without exercising the lazy stub at all.
fn run_lazy_c_main(name: &str, body: Emitted<'_>, templates: &[(Symbol, u32)], extra: Option<Extra>) -> i32 {
    let WindowsTestOutcome::Returned(status) = run_lazy(name, body, templates, extra, None) else {
        panic!("ordinary guest unwound");
    };
    status
}

fn run_lazy(
    name: &str, body: Emitted<'_>, templates: &[(Symbol, u32)], extra: Option<Extra>, test_unit: Option<bool>,
) -> WindowsTestOutcome {
    use std::sync::Arc;
    use std::time::{Duration, Instant};

    use blaze_code::datum::{Datum, Place};
    use blaze_launch::wire::data::Datum as Told;
    use blaze_launch::wire::run::{Needed, Up};
    use blaze_launch::wire::split;
    use blaze_launch_rt::run_mode::{
        Dlsym, Folder, InProcessBridge, InProcessHanded, InProcessRecv, LauncherOwn, run_in_process,
    };
    use blaze_launch_rt::stub_wait::STUB_BOUND;

    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let entry = Symbol::of_name(name);
    let symbol = WireSymbol(entry.0);
    // The local entry slot is 0. Use a distinct wire slot to check translation.
    let slot = Slot(7);
    let pairs = [Declared { symbol, slot }];
    let bytes = encoded(&seal(body).expect("seal ARM64 entry"), alloc);
    let bytes = bytes.as_slice();
    let record = RecordId(blaze_blake3::hash(bytes));
    let total = u64::try_from(bytes.len()).expect("record length");
    let mut reply = Vec::new_in(alloc);
    Down::Bytes { record, at: 0, total, part: bytes }.encode(1, &mut reply).expect("inline code");
    Down::Declare { pairs: List::of(&pairs) }.encode(2, &mut reply).expect("declare entry");
    let mut id = 3;
    let mut child_reply = Vec::new_in(alloc);
    let mut ahead = Vec::new_in(alloc);
    let mut handed = InProcessHanded::CMain;
    if let Some(Extra::Personality(personality)) = extra {
        let slot = Slot(11);
        let routine = [Declared { symbol: WireSymbol(personality.0), slot }];
        let out = if let Some(unit) = test_unit {
            handed = InProcessHanded::WindowsTest { personality, unit };
            &mut ahead
        } else {
            &mut reply
        };
        Down::Declare { pairs: List::of(&routine) }.encode(id, out).expect("declare personality");
        Down::RustArm64SehV1 { slot }.encode(id + 1, out).expect("pin Rust SEH ABI");
        id += 2;
    } else if let Some(Extra::Child(symbol)) = extra {
        let slot = Slot(12);
        let routine = [Declared { symbol: WireSymbol(symbol.0), slot }];
        Down::Declare { pairs: List::of(&routine) }.encode(id, &mut reply).expect("declare child leaf");
        id += 1;
        let mut leaf = Emitted::new_in(alloc);
        with alloc = alloc {
            leaf.code.extend_from_slice(&0x5280_0540u32.to_le_bytes()); // mov w0, #42
            leaf.code.extend_from_slice(&RET.to_le_bytes());
        }
        let bytes = encoded(&seal(leaf).expect("seal leaf"), alloc);
        let bytes = bytes.as_slice();
        let record = RecordId(blaze_blake3::hash(bytes));
        let total = u64::try_from(bytes.len()).expect("leaf length");
        Down::Bytes { record, at: 0, total, part: bytes }.encode(id + 1, &mut child_reply).expect("inline leaf");
        Down::Publish { slot, tier: Tier::Zero, record }.encode(id + 2, &mut child_reply).expect("publish leaf");
    }
    if !templates.is_empty() {
        let mut data = Vec::new_in(alloc);
        for &(variable, initial) in templates {
            let mut datum = Datum::new_in(Place::ReadOnly, 2, alloc);
            with alloc = alloc { datum.bytes.extend_from_slice(&initial.to_le_bytes()); }
            let mut bytes = Vec::new_in(alloc);
            datum.seal().expect("seal template").encode(&mut bytes);
            let record = RecordId(blaze_blake3::hash(&bytes));
            let total = u64::try_from(bytes.len()).expect("template length");
            Down::Bytes { record, at: 0, total, part: &bytes }.encode(id, &mut reply).expect("inline template");
            id += 1;
            data.push(Told { symbol: WireSymbol(variable.0), record });
        }
        Down::Data { data: List::of(data.as_slice()) }.encode(id, &mut reply).expect("TLS templates");
        let descriptor = WireSymbol(blaze_code::tls::windows_hosted_descriptor().0);
        let ender = WireSymbol(Symbol::of_name("unused_hosted_ender").0);
        Down::ThreadLocals { descriptor, ender }.encode(id + 1, &mut reply).expect("TLS descriptor");
        id += 2;
    }
    Down::Publish { slot, tier: Tier::Zero, record }.encode(id, &mut reply).expect("publish entry");

    let bridge = InProcessBridge::new().expect("create in-process bridge");
    assert!(bridge.send_to_guest(&ahead));
    let guest = Arc::clone(&bridge);
    // Keep ownership of the join handle outside a thread scope. On a broken
    // startup the parent can report the failure without waiting in scope teardown.
    let runner = std::thread::spawn(move || {
        type NoHost = fn() -> Result<((), ()), &'static str>;
        match run_in_process::<_, _, NoHost, (), ()>(
            &guest, &Folder::new(b"."), entry, None, None, &["jit-smoke", "arg"],
            handed, LauncherOwn::new(Dlsym), heap.shared(),
        ) {
            Ok(code) => Ok(WindowsTestOutcome::Returned(code)),
            Err(RunModeError::Unwound) => Ok(WindowsTestOutcome::Panicked),
            Err(why) => Err(why.to_string()),
        }
    });

    let mut inbox = Vec::new_in(alloc);
    let mut entry_thread = None;
    let mut answered_child = false;
    let mut progress = Instant::now();
    loop {
        match bridge.recv_into(&mut inbox, Duration::from_secs(1)) {
            InProcessRecv::Bytes(_) => {
                progress = Instant::now();
                let Some((frame, used)) = split(&inbox).expect("valid run frame") else { continue };
                assert_eq!(used, inbox.len(), "unexpected second frame");
                let (_, up) = Up::decode(frame).expect("decode first call");
                match up {
                    Up::Need { need: Needed::Symbol(name), thread } if name == symbol => {
                        assert!(entry_thread.replace(thread).is_none(), "entry requested twice");
                        assert!(bridge.send_to_guest(&reply), "guest closed before publication");
                    }
                    Up::Need { need: Needed::Slot(Slot(12)), thread } if !child_reply.is_empty() => {
                        assert_ne!(thread, entry_thread.expect("entry must be first"));
                        assert_ne!(thread.0, 0, "worker must remain registered through TLS cleanup");
                        assert!(!answered_child, "child requested twice");
                        assert!(bridge.send_to_guest(&child_reply), "guest closed during child cleanup");
                        answered_child = true;
                    }
                    _ => panic!("unexpected request: {up:?}"),
                }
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
                    panic!("no JIT progress, entry={entry_thread:?}, error={:?}", bridge.take_runtime_error());
                }
            }
        }
    }
    let status = runner.join().expect("JIT runner panicked").expect("JIT startup or execution failed");
    assert_eq!(bridge.take_runtime_error(), None);
    assert!(entry_thread.is_some(), "first call never asked for its entry");
    assert_eq!(answered_child, !child_reply.is_empty(), "expected first call in worker destructor");
    assert!(inbox.is_empty(), "incomplete frame at shutdown");
    status
}
