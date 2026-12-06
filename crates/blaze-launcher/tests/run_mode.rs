//! The launcher's run mode as a process (docs/plan/design/run.md, piece 5): a fake parent on
//! a socket pair serves a folder of code records, and the program prints.
//!
//! Ignored until the folder exists: `BLAZE_RUN_MODE_RECORDS` names a folder written for the
//! hello-world rung (pieces 3 and 7 write code records; nothing writes this folder yet), with:
//!
//! - `entry`: one line, what the parent sets as `BLAZE_LAUNCH_ENTRY` (`unit:<symbol hex>` or
//!   `c-main:<symbol hex>`);
//! - `index`: one line a function, `<symbol hex> <record hex>`;
//! - each record, named by its id's 64 hex digits (the BLAKE3 of its bytes).
//!
//! TO VERIFY BY A TEST (this one): the two-view code area runs under the launcher's current
//! signature (run.md, "Executable memory": ad hoc signed it runs; the hardened runtime kills it).

#![cfg(any(
    all(target_os = "macos", target_arch = "aarch64"),
    all(target_os = "linux", target_arch = "aarch64"),
))]

use std::collections::BTreeMap;
use std::io::{Read, Write};
use std::net::Shutdown;
use std::os::fd::AsRawFd;
use std::os::unix::net::UnixStream;
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::time::Duration;

use blaze_launch::wire::run::{Declared, Down, Failure, Needed, Symbol, Up};
use blaze_launch::wire::{List, RecordId, split};
use blaze_launch::{Slot, Tier};

/// Temporary record store directory cleaned automatically on drop.
struct TestStore(PathBuf);

impl TestStore {
    fn new(tag: &str) -> Self {
        let dir = std::env::temp_dir().join(format!("blaze-launcher-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("tmp dir");
        Self(dir)
    }

    fn path(&self) -> &Path {
        &self.0
    }

    fn write_record(&self, id: &[u8; 32], bytes: &[u8]) {
        std::fs::write(self.0.join(hex_of(id)), bytes).expect("write record");
    }
}

impl Drop for TestStore {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn hex_of(id: &[u8; 32]) -> String {
    blaze_hex::Hex(id).to_string()
}

/// Spawns `blaze-launcher` with its run-mode socket on fd 3 and `store` / `entry` configured.
fn spawn_launcher(
    store: &Path,
    entry: &str,
    read_timeout: Duration,
    extra_env: &[(&str, &std::ffi::OsStr)],
) -> (Child, UnixStream) {
    let (ours, theirs) = UnixStream::pair().expect("socket pair");
    ours.set_read_timeout(Some(read_timeout)).expect("read timeout");
    let theirs_fd = theirs.as_raw_fd();
    let mut command = Command::new(env!("CARGO_BIN_EXE_blaze-launcher"));
    command
        .env("BLAZE_LAUNCH_FD", "3")
        .env("BLAZE_LAUNCH_STORE", store)
        .env("BLAZE_LAUNCH_ENTRY", entry)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    for &(k, v) in extra_env {
        command.env(k, v);
    }
    // SAFETY: between fork and exec only `dup2`, which is async-signal-safe.
    unsafe {
        command.pre_exec(move || {
            blaze_sys::posix::io::dup2(blaze_sys::Fd::new(theirs_fd), blaze_sys::Fd::new(3))
                .map(|_| ())
                .map_err(|errno| std::io::Error::from_raw_os_error(i32::from(errno.raw())))
        });
    }
    let child = command.spawn().expect("spawn blaze-launcher");
    drop(theirs);
    (child, ours)
}

#[cfg(all(target_os = "linux", target_arch = "aarch64"))]
fn pause_micros(us: u64) {
    let ts = blaze_sys::Timespec::from_duration(Duration::from_micros(us));
    let _ = blaze_sys::posix::io::poll(&mut [], Some(ts));
}

/// The parent's side: answers each need from the index, numbering slots as symbols first come.
struct Parent {
    records: BTreeMap<[u8; 32], [u8; 32]>,
    slots: BTreeMap<[u8; 32], u32>,
    by_slot: BTreeMap<u32, [u8; 32]>,
    next_id: u64,
}

impl Parent {
    fn new(entries: &[([u8; 32], [u8; 32])]) -> Self {
        let mut records = BTreeMap::new();
        for &(sym, id) in entries {
            records.insert(sym, id);
        }
        Self { records, slots: BTreeMap::new(), by_slot: BTreeMap::new(), next_id: 1 }
    }

    fn answer<O: blaze_launch::sink::Bytes>(&mut self, need: Needed, out: &mut O) {
        let symbol = match need {
            Needed::Symbol(symbol) => symbol.0,
            Needed::Slot(slot) => *self.by_slot.get(&slot.0).expect("a need of a slot this parent declared"),
        };
        let Some(&record) = self.records.get(&symbol) else {
            Down::Failed { need, why: Failure::Unresolved }.encode(self.next_id, out).expect("Failed encodes");
            self.next_id += 1;
            return;
        };
        let next = self.slots.len() as u32;
        let slot = *self.slots.entry(symbol).or_insert(next);
        self.by_slot.insert(slot, symbol);
        let pairs = [Declared { symbol: Symbol(symbol), slot: Slot(slot) }];
        Down::Declare { pairs: List::of(&pairs) }.encode(self.next_id, out).expect("Declare encodes");
        Down::Publish { slot: Slot(slot), tier: Tier::Zero, record: RecordId(record) }
            .encode(self.next_id + 1, out)
            .expect("Publish encodes");
        self.next_id += 2;
    }
}

/// The hello-world rung under the launcher's run mode, served on first call, prints. Prints
/// "run_mode process: Hello, world! from first calls".
#[test]
#[ignore = "needs BLAZE_RUN_MODE_RECORDS, a folder of the hello-world rung's code records (pieces 3 and 7)"]
fn hello_world_runs_from_first_calls() {
    let folder = PathBuf::from(std::env::var_os("BLAZE_RUN_MODE_RECORDS").expect("BLAZE_RUN_MODE_RECORDS names the records folder"));
    let entry = std::fs::read_to_string(folder.join("entry")).expect("the folder's `entry`");
    let index = std::fs::read_to_string(folder.join("index")).expect("the folder's `index`");
    let mut parent = Parent::new(&[]);
    for line in index.lines().filter(|line| !line.is_empty()) {
        let (symbol, record) = line.split_once(' ').expect("`<symbol hex> <record hex>`");
        let hex32 = |text: &str| blaze_hex::decode_array::<32>(text.as_bytes()).unwrap_or_else(|e| panic!("`{text}`: {e}"));
        parent.records.insert(hex32(symbol), hex32(record));
    }

    let (child, mut ours) = spawn_launcher(&folder, entry.trim(), Duration::from_secs(60), &[]);

    let mut bytes = Vec::new();
    let mut buffer = [0u8; 1 << 16];
    loop {
        let got = match ours.read(&mut buffer) {
            Ok(got) => got,
            Err(why) => panic!("the launcher said nothing within the deadline, or the read failed: {why}"),
        };
        if got == 0 {
            break;
        }
        bytes.extend_from_slice(&buffer[..got]);
        let mut used = 0;
        let mut answer = Vec::new();
        while let Some((item, took)) = split(&bytes[used..]).expect("a frame of the launcher's") {
            let (_, up) = Up::decode(item).expect("a run-wire message");
            // A fault's report is no ask: the program dies after it, and its end is the test's.
            let Up::Need { need, .. } = up else {
                used += took;
                continue;
            };
            parent.answer(need, &mut answer);
            used += took;
        }
        bytes.drain(..used);
        ours.write_all(&answer).expect("the answers are written");
    }
    let output = child.wait_with_output().expect("the launcher ends");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "the launcher ended {:?}; it said: {stderr}", output.status);
    assert_eq!(String::from_utf8_lossy(&output.stdout), "Hello, world!\n", "its stderr: {stderr}");
    println!("run_mode process: Hello, world! from first calls");
}

/// Real end-to-end zero-touch telemetry proof across the actual `blaze-launcher` child process:
/// - Places two plain AArch64 code records (`main` and `work`) with ZERO instrumentation in
///   their machine code.
/// - `main` calls `work()` twice and calls `malloc(256)` + `free(ptr)` via `Space::Outside`.
/// - The parent pre-publishes `work` and sends `Down::Hooks { slot: work, kind: HookKind::Span }`
///   over fd 3, while passing `BLAZE_LAUNCH_TELEMETRY=<shared ring file>`.
/// - After the child exits 0, the parent drains the shared-memory ring and verifies:
///   1. 2 `SpanEnter` + 2 `SpanExit` events for `work` (matching `SpanId`s, durations)
///   2. 1 `Alloc` (`Malloc`, 256 bytes, non-null ptr, non-zero caller frame) + 1 matching `Free`
#[cfg(target_arch = "aarch64")]
#[test]
fn real_launcher_emits_zero_touch_spans_and_alloc_telemetry_over_shared_memory() {
    use blaze_code::record::{Space, Symbol as CodeSymbol, Target};
    use blaze_code::unwind::Frame;
    use blaze_launch::wire::run::HookKind;
    use blaze_launch_rt::telemetry::{AllocOp, EventKind, MappedRing};
    use blaze_tier::record::{BasicDeclares, Emitted, Reloc, RelocKind, declare, encode, seal};

    const ADRP_X16: u32 = 0x9000_0010;
    const LDR_X16: u32 = 0xF940_0210;
    const BLR_X16: u32 = 0xD63F_0200;
    const RET: u32 = 0xD65F_03C0;
    const STP_FP_LR_PRE32: u32 = 0xA9BE_7BFD;
    const MOV_FP_SP: u32 = 0x9100_03FD;
    const LDP_FP_LR_POST32: u32 = 0xA8C2_7BFD;
    const MOVZ_W0_42: u32 = 0x5280_0540;
    const MOVZ_X0_256: u32 = 0xD280_2000;

    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let main_sym = CodeSymbol([0x11; 32]);
    let work_sym = CodeSymbol([0x22; 32]);
    let malloc_sym = CodeSymbol::of_name("malloc");
    let free_sym = CodeSymbol::of_name("free");

    // `work`: `mov w0, #42; ret`
    let mut work_rec = Emitted::new_in(alloc);
    for inst in [MOVZ_W0_42, RET] {
        work_rec.code.extend_from_slice(&inst.to_le_bytes());
    }
    work_rec.unwind_frame = Some(Frame::PLAIN);
    let mut work_bytes = blaze_own::Vec::new_in(alloc);
    encode(&seal(work_rec).expect("work seals"), &mut work_bytes);
    let work_id = blaze_blake3::hash(&work_bytes);

    // `main`: calls `work()` twice, then `malloc(256)` and `free(ptr)`
    let mut main_rec = Emitted::new_in(alloc);
    let insts: [u32; 17] = [
        STP_FP_LR_PRE32, // 0
        MOV_FP_SP,       // 4
        ADRP_X16,        // 8  (call work #1)
        LDR_X16,         // 12
        BLR_X16,         // 16
        ADRP_X16,        // 20 (call work #2)
        LDR_X16,         // 24
        BLR_X16,         // 28
        MOVZ_X0_256,     // 32
        ADRP_X16,        // 36 (call malloc(256))
        LDR_X16,         // 40
        BLR_X16,         // 44
        ADRP_X16,        // 48 (call free(x0))
        LDR_X16,         // 52
        BLR_X16,         // 56
        LDP_FP_LR_POST32,// 60
        RET,             // 64
    ];
    for inst in insts {
        main_rec.code.extend_from_slice(&inst.to_le_bytes());
    }
    let t_work = main_rec.target(Target { space: Space::Func, symbol: work_sym });
    let t_malloc = main_rec.outside("malloc");
    let t_free = main_rec.outside("free");
    assert_eq!(malloc_sym, CodeSymbol::of_name("malloc"));
    assert_eq!(free_sym, CodeSymbol::of_name("free"));
    for (at, target) in [(8u32, t_work), (20, t_work), (36, t_malloc), (48, t_free)] {
        main_rec.relocs.push(Reloc { at, in_relro: false, kind: RelocKind::GotPage21, target, addend: 0 });
        main_rec.relocs.push(Reloc { at: at + 4, in_relro: false, kind: RelocKind::GotPageOff12, target, addend: 0 });
    }
    main_rec.unwind_frame = Some(Frame::PLAIN);
    declare(&mut main_rec, &BasicDeclares).expect("main declares");
    let mut main_bytes = blaze_own::Vec::new_in(alloc);
    encode(&seal(main_rec).expect("main seals"), &mut main_bytes);
    let main_id = blaze_blake3::hash(&main_bytes);

    let store = TestStore::new("telem");
    store.write_record(&work_id, &work_bytes);
    store.write_record(&main_id, &main_bytes);

    let ring_path = store.path().join("telemetry.ring");
    let ring_cpath = std::ffi::CString::new(ring_path.to_str().expect("utf8")).expect("cstr");
    let ring = MappedRing::create(&ring_cpath, 256).expect("create telemetry ring");

    let entry_line = format!("unit:{}", hex_of(&main_sym.0));
    let (child, mut ours) = spawn_launcher(
        store.path(),
        &entry_line,
        Duration::from_secs(15),
        &[
            (blaze_launch::telemetry::VAR, ring_path.as_os_str()),
            ("BLAZE_ALLOC_SAMPLE_BYTES", std::ffi::OsStr::new("0")),
        ],
    );

    // Pre-declare main (slot 0) and work (slot 1), publish work, and attach HookKind::Span to
    // work BEFORE main runs!
    let mut ahead = Vec::new();
    let pairs = [
        Declared { symbol: Symbol(main_sym.0), slot: Slot(0) },
        Declared { symbol: Symbol(work_sym.0), slot: Slot(1) },
    ];
    Down::Declare { pairs: List::of(&pairs) }.encode(1, &mut ahead).expect("Declare");
    Down::Publish { slot: Slot(1), tier: Tier::Zero, record: RecordId(work_id) }
        .encode(2, &mut ahead)
        .expect("Publish work");
    Down::Hooks { slot: Slot(1), kind: HookKind::Span }
        .encode(3, &mut ahead)
        .expect("Hooks work");
    Down::Publish { slot: Slot(0), tier: Tier::Zero, record: RecordId(main_id) }
        .encode(4, &mut ahead)
        .expect("Publish main");
    ours.write_all(&ahead).expect("write ahead frames");

    // Drain any fallback needs (if main fired before ahead arrived) until child exits.
    let mut buf = [0u8; 4096];
    loop {
        match ours.read(&mut buf) {
            Ok(0) => break,
            Ok(_) => {}
            Err(_) => break,
        }
    }

    let output = child.wait_with_output().expect("child exit");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "launcher failed: {:?}; stderr: {stderr}", output.status);

    let mut events = Vec::new();
    ring.ring().drain(256, |e| events.push(e));

    let span_enters: Vec<_> = events.iter().filter(|e| e.event_kind() == Some(EventKind::SpanEnter)).collect();
    let span_exits: Vec<_> = events.iter().filter(|e| e.event_kind() == Some(EventKind::SpanExit)).collect();
    let allocs: Vec<_> = events
        .iter()
        .filter(|e| e.event_kind() == Some(EventKind::Alloc) && e.slot_or_op == AllocOp::Malloc as u32 && e.b == 256)
        .collect();
    let frees: Vec<_> = events.iter().filter(|e| e.event_kind() == Some(EventKind::Free)).collect();

    assert_eq!(span_enters.len(), 2, "work() called twice must emit 2 SpanEnter events; got {events:?}");
    assert_eq!(span_exits.len(), 2, "work() called twice must emit 2 SpanExit events; got {events:?}");
    assert_eq!(span_enters[0].b, span_exits[0].b, "matching SpanId for call 1");
    assert_eq!(span_enters[1].b, span_exits[1].b, "matching SpanId for call 2");
    assert_eq!(allocs.len(), 1, "malloc(256) must emit 1 Alloc(Malloc, 256) event; got {events:?}");
    assert_ne!(allocs[0].a, 0, "malloc returned non-null ptr");
    assert_ne!(allocs[0].c, 0, "malloc captured caller return address for YourKit-style attribution");
    assert!(
        frees.iter().any(|f| f.a == allocs[0].a),
        "free(ptr) must emit Free matching malloc ptr {:#x}; got {frees:?}",
        allocs[0].a
    );

    drop(ring);
    println!("real launcher e2e: 2 zero-touch SpanEnter/SpanExit + 1 Malloc(256)+Free over shared memory");
}

/// On Linux, `blaze-launcher` must carry `DT_NEEDED libm.so.6` so `dlsym(RTLD_DEFAULT, ...)`
/// resolves IEEE-754 math intrinsics (`log2`, `log2f`, `sin`, `cos`, `pow`, `exp`, `fmod`, `cbrt`,
/// `fma`, `hypot`, `atan2`) cleanly when JIT code calls them via `Space::Outside`.
#[cfg(all(target_os = "linux", target_arch = "aarch64"))]
#[test]
fn real_launcher_resolves_linux_libm_math_symbols() {
    use blaze_code::record::Symbol as CodeSymbol;
    use blaze_code::unwind::Frame;
    use blaze_tier::record::{Emitted, Reloc, RelocKind, encode, seal};

    // 1. Verify the built `blaze-launcher` ELF binary itself has `DT_NEEDED libm.so.6`.
    let launcher_bytes = std::fs::read(env!("CARGO_BIN_EXE_blaze-launcher")).expect("read blaze-launcher binary");
    let u16_at = |at: usize| u16::from_le_bytes(launcher_bytes[at..at + 2].try_into().expect("u16"));
    let u32_at = |at: usize| u32::from_le_bytes(launcher_bytes[at..at + 4].try_into().expect("u32"));
    let u64_at = |at: usize| u64::from_le_bytes(launcher_bytes[at..at + 8].try_into().expect("u64"));
    let phoff = usize::try_from(u64_at(32)).expect("phoff");
    let phnum = usize::from(u16_at(56));
    let mut loads = Vec::new();
    let mut dyn_ph = None;
    for k in 0..phnum {
        let p = phoff + 56 * k;
        let kind = u32_at(p);
        let off = u64_at(p + 8);
        let va = u64_at(p + 16);
        let filesz = u64_at(p + 32);
        match kind {
            1 => loads.push((off, va, filesz)),
            2 => dyn_ph = Some((usize::try_from(off).expect("dyn off"), usize::try_from(filesz).expect("dyn len"))),
            _ => {}
        }
    }
    let (dyn_off, dyn_len) = dyn_ph.expect("PT_DYNAMIC in blaze-launcher");
    let mut strtab_va = None;
    let mut needed_offs = Vec::new();
    let mut off = 0usize;
    while off + 16 <= dyn_len {
        let tag = u64_at(dyn_off + off);
        let val = u64_at(dyn_off + off + 8);
        match tag {
            0 => break,
            1 => needed_offs.push(usize::try_from(val).expect("DT_NEEDED offset")),
            5 => strtab_va = Some(val),
            _ => {}
        }
        off += 16;
    }
    let strtab_va = strtab_va.expect("DT_STRTAB in blaze-launcher");
    let strtab_off = loads
        .iter()
        .find_map(|&(p_off, p_va, p_filesz)| {
            (strtab_va >= p_va && strtab_va < p_va + p_filesz)
                .then(|| usize::try_from(p_off + (strtab_va - p_va)).expect("strtab file offset"))
        })
        .expect("DT_STRTAB inside PT_LOAD");
    let needed: Vec<&[u8]> = needed_offs
        .iter()
        .map(|&name_off| {
            let start = strtab_off + name_off;
            let len = launcher_bytes[start..].iter().position(|&b| b == 0).expect("NUL");
            &launcher_bytes[start..start + len]
        })
        .collect();
    assert!(
        needed.contains(&&b"libm.so.6"[..]),
        "blaze-launcher must declare DT_NEEDED libm.so.6; got {:?}",
        needed.iter().map(|s| String::from_utf8_lossy(s)).collect::<Vec<_>>()
    );

    // 2. Execute a real AArch64 code record inside `blaze-launcher` calling 11 `libm` functions
    //    via `Space::Outside` and verifying every exact IEEE-754 bit result.
    const STP_FP_LR_PRE16: u32 = 0xA9BF_7BFD;
    const MOV_FP_SP: u32 = 0x9100_03FD;
    const LDP_FP_LR_POST16: u32 = 0xA8C1_7BFD;
    const RET: u32 = 0xD65F_03C0;
    const ADRP_X16: u32 = 0x9000_0010;
    const LDR_X16: u32 = 0xF940_0210;
    const BLR_X16: u32 = 0xD63F_0200;
    const CMP_X0_X1: u32 = 0xEB01_001F;
    const CMP_W0_W1: u32 = 0x6B01_001F;
    const B_EQ_PLUS16: u32 = 0x5400_0080;

    let emit = |rec: &mut Emitted<'_>, inst: u32| {
        rec.code.extend_from_slice(&inst.to_le_bytes());
    };
    let emit_u64 = |rec: &mut Emitted<'_>, reg: u32, bits: u64| {
        let imm0 = u32::try_from(bits & 0xFFFF).expect("u16");
        let imm1 = u32::try_from((bits >> 16) & 0xFFFF).expect("u16");
        let imm2 = u32::try_from((bits >> 32) & 0xFFFF).expect("u16");
        let imm3 = u32::try_from((bits >> 48) & 0xFFFF).expect("u16");
        emit(rec, 0xD280_0000 | (imm0 << 5) | reg);
        emit(rec, 0xF2A0_0000 | (imm1 << 5) | reg);
        emit(rec, 0xF2C0_0000 | (imm2 << 5) | reg);
        emit(rec, 0xF2E0_0000 | (imm3 << 5) | reg);
    };
    let emit_f64_arg = |rec: &mut Emitted<'_>, reg: u32, val: f64| {
        emit_u64(rec, reg, val.to_bits());
        // FMOV D<reg>, X<reg>
        emit(rec, 0x9E67_0000 | (reg << 5) | reg);
    };
    let emit_check_f64 = |rec: &mut Emitted<'_>, name: &str, args: &[f64], want: f64, fail_code: u32| {
        for (i, &arg) in args.iter().enumerate() {
            let reg = u32::try_from(i).expect("arg reg");
            emit_f64_arg(rec, reg, arg);
        }
        let call_at = u32::try_from(rec.code.len()).expect("site offset");
        let target = rec.outside(name);
        emit(rec, ADRP_X16);
        emit(rec, LDR_X16);
        emit(rec, BLR_X16);
        rec.relocs.push(Reloc { at: call_at, in_relro: false, kind: RelocKind::GotPage21, target, addend: 0 });
        rec.relocs.push(Reloc { at: call_at + 4, in_relro: false, kind: RelocKind::GotPageOff12, target, addend: 0 });
        // FMOV X0, D0; load want into X1; CMP X0, X1; B.EQ +16; MOVZ W0, #fail_code; LDP; RET
        emit(rec, 0x9E66_0000);
        emit_u64(rec, 1, want.to_bits());
        emit(rec, CMP_X0_X1);
        emit(rec, B_EQ_PLUS16);
        emit(rec, 0x5280_0000 | (fail_code << 5));
        emit(rec, LDP_FP_LR_POST16);
        emit(rec, RET);
    };

    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let main_sym = CodeSymbol([0x44; 32]);
    let mut main_rec = Emitted::new_in(alloc);
    emit(&mut main_rec, STP_FP_LR_PRE16);
    emit(&mut main_rec, MOV_FP_SP);

    emit_check_f64(&mut main_rec, "log2", &[8.0], 3.0, 1);
    emit_check_f64(&mut main_rec, "sin", &[0.0], 0.0, 2);
    emit_check_f64(&mut main_rec, "cos", &[0.0], 1.0, 3);
    emit_check_f64(&mut main_rec, "pow", &[2.0, 10.0], 1024.0, 4);
    emit_check_f64(&mut main_rec, "exp", &[0.0], 1.0, 5);
    emit_check_f64(&mut main_rec, "fmod", &[7.5, 2.0], 1.5, 6);
    emit_check_f64(&mut main_rec, "cbrt", &[8.0], 2.0, 7);
    emit_check_f64(&mut main_rec, "fma", &[2.0, 3.0, 4.0], 10.0, 8);
    emit_check_f64(&mut main_rec, "hypot", &[3.0, 4.0], 5.0, 9);
    emit_check_f64(&mut main_rec, "atan2", &[0.0, 1.0], 0.0, 10);

    // Also verify `log2f(8.0f32) == 3.0f32`.
    let arg_bits = u64::from(8.0f32.to_bits());
    emit_u64(&mut main_rec, 0, arg_bits);
    emit(&mut main_rec, 0x1E27_0000); // FMOV S0, W0
    let call_at = u32::try_from(main_rec.code.len()).expect("site offset");
    let t_log2f = main_rec.outside("log2f");
    emit(&mut main_rec, ADRP_X16);
    emit(&mut main_rec, LDR_X16);
    emit(&mut main_rec, BLR_X16);
    main_rec.relocs.push(Reloc { at: call_at, in_relro: false, kind: RelocKind::GotPage21, target: t_log2f, addend: 0 });
    main_rec.relocs.push(Reloc { at: call_at + 4, in_relro: false, kind: RelocKind::GotPageOff12, target: t_log2f, addend: 0 });
    emit(&mut main_rec, 0x1E26_0000); // FMOV W0, S0
    emit_u64(&mut main_rec, 1, u64::from(3.0f32.to_bits()));
    emit(&mut main_rec, CMP_W0_W1);
    emit(&mut main_rec, B_EQ_PLUS16);
    emit(&mut main_rec, 0x5280_0000 | (11u32 << 5));
    emit(&mut main_rec, LDP_FP_LR_POST16);
    emit(&mut main_rec, RET);

    // All 11 math checks matched exact IEEE-754 bits: return 0.
    emit(&mut main_rec, 0x5280_0000); // MOVZ W0, #0
    emit(&mut main_rec, LDP_FP_LR_POST16);
    emit(&mut main_rec, RET);

    main_rec.unwind_frame = Some(Frame::PLAIN);
    let mut main_bytes = blaze_own::Vec::new_in(alloc);
    encode(&seal(main_rec).expect("main seals"), &mut main_bytes);
    let main_id = blaze_blake3::hash(&main_bytes);

    let store = TestStore::new("libm");
    store.write_record(&main_id, &main_bytes);
    let entry_line = format!("c-main:{}", hex_of(&main_sym.0));
    let (child, mut ours) = spawn_launcher(store.path(), &entry_line, Duration::from_secs(15), &[]);

    let mut ahead = blaze_own::Vec::new_in(alloc);
    let pairs = [Declared { symbol: Symbol(main_sym.0), slot: Slot(0) }];
    Down::Declare { pairs: List::of(&pairs) }.encode(1, &mut ahead).expect("Declare");
    Down::Publish { slot: Slot(0), tier: Tier::Zero, record: RecordId(main_id) }
        .encode(2, &mut ahead)
        .expect("Publish");
    ours.write_all(&ahead).expect("write ahead frames");

    let mut buf = [0u8; 4096];
    loop {
        match ours.read(&mut buf) {
            Ok(0) | Err(_) => break,
            Ok(_) => {}
        }
    }

    let output = child.wait_with_output().expect("child exit");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        output.status.success(),
        "launcher libm test exited {:?}; stderr: {stderr}",
        output.status
    );
}

/// Regression test for the Linux glibc teardown heap-corruption race (`SIGABRT` / exit 134,
/// `corrupted double-linked list`):
///
/// While the guest's `main` returns and enters `exit(0)`, the parent may still be streaming
/// speculative `Down::Publish` / `TierUpDown::Ready` frames on fd 3. On Linux, `blaze-run-control`
/// processes those frames and calls libgcc's `__register_frame`, which mutates libgcc's
/// `registered_frames` / `registered_objects` btrees. Concurrently, glibc's `exit(0)` runs
/// `_dl_fini()` -> `libgcc_s.so.1::release_registered_frames()` -> `btree_destroy()`, which
/// frees the exact same btree nodes without synchronization, causing double-free / use-after-free
/// heap corruption (`corrupted double-linked list`, SIGABRT).
#[cfg(all(target_os = "linux", target_arch = "aarch64"))]
#[test]
fn linux_teardown_with_concurrent_publishes_never_corrupts_heap() {
    use blaze_code::record::Symbol as CodeSymbol;
    use blaze_code::unwind::Frame;
    use blaze_tier::record::{Emitted, encode, seal};

    const MOVZ_W0_0: u32 = 0x5280_0000;
    const RET: u32 = 0xD65F_03C0;
    const SEED_SLOTS: u32 = 1000;
    const SLOTS: u32 = 2500;
    const ITERS: usize = 40;

    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let sym_of = |idx: u32| -> CodeSymbol {
        let mut bytes = [0u8; 32];
        bytes[0..4].copy_from_slice(&idx.to_le_bytes());
        bytes[4] = 0xAB;
        CodeSymbol(bytes)
    };

    // One tiny valid function with a DWARF `.eh_frame` entry (`Frame::PLAIN`), shared across
    // `main` and all speculative slots so every `Down::Publish` calls `__register_frame`.
    let mut rec = Emitted::new_in(alloc);
    rec.code.extend_from_slice(&MOVZ_W0_0.to_le_bytes());
    rec.code.extend_from_slice(&RET.to_le_bytes());
    rec.unwind_frame = Some(Frame::PLAIN);
    let mut rec_bytes = blaze_own::Vec::new_in(alloc);
    encode(&seal(rec).expect("rec seals"), &mut rec_bytes);
    let rec_id = blaze_blake3::hash(&rec_bytes);

    let store = TestStore::new("teardown-race");
    store.write_record(&rec_id, &rec_bytes);

    let mut pairs = blaze_own::Vec::with_capacity_in((SLOTS + 1) as usize, alloc);
    for idx in 0..=SLOTS {
        pairs.push(Declared { symbol: Symbol(sym_of(idx).0), slot: Slot(idx) });
    }
    let mut first_batch = blaze_own::Vec::new_in(alloc);
    let mut msg_id = 1u64;
    Down::Declare { pairs: List::of(&pairs) }.encode(msg_id, &mut first_batch).expect("Declare");
    msg_id += 1;
    for idx in 1..=SEED_SLOTS {
        Down::Publish { slot: Slot(idx), tier: Tier::Zero, record: RecordId(rec_id) }
            .encode(msg_id, &mut first_batch)
            .expect("Publish seed");
        msg_id += 1;
    }
    Down::Publish { slot: Slot(0), tier: Tier::Zero, record: RecordId(rec_id) }
        .encode(msg_id, &mut first_batch)
        .expect("Publish main");
    msg_id += 1;

    let mut stream_batches = blaze_own::Vec::new_in(alloc);
    let mut cur = blaze_own::Vec::new_in(alloc);
    for idx in (SEED_SLOTS + 1)..=SLOTS {
        Down::Publish { slot: Slot(idx), tier: Tier::Zero, record: RecordId(rec_id) }
            .encode(msg_id, &mut cur)
            .expect("Publish stream");
        msg_id += 1;
        if idx % 16 == 0 || idx == SLOTS {
            stream_batches.push(core::mem::replace(&mut cur, blaze_own::Vec::new_in(alloc)));
        }
    }

    let entry_line = format!("c-main:{}", hex_of(&sym_of(0).0));
    for iter in 0..ITERS {
        let (child, mut ours) = spawn_launcher(store.path(), &entry_line, Duration::from_secs(15), &[]);

        let mut need_buf = [0u8; 512];
        let _ = ours.read(&mut need_buf);
        let _ = ours.write_all(&first_batch);
        // Sweep different microsecond delays before streaming so batches land right on top of
        // `exit(0)` -> `_dl_fini()` -> `release_registered_frames()` -> `btree_destroy()`.
        let delay_us = (iter as u64 % 10) * 150;
        if delay_us > 0 {
            pause_micros(delay_us);
        }
        for batch in &stream_batches {
            if ours.write_all(batch).is_err() {
                break;
            }
            pause_micros(20);
        }
        let _ = ours.shutdown(Shutdown::Write);
        let mut buf = [0u8; 4096];
        while let Ok(n) = ours.read(&mut buf) {
            if n == 0 {
                break;
            }
        }

        let output = child.wait_with_output().expect("child exit");
        let stderr = core::str::from_utf8(&output.stderr).unwrap_or("<non-utf8>");
        assert!(
            output.status.success(),
            "iteration {iter}/{ITERS}: launcher exited {:?} under concurrent publish teardown; stderr: {stderr}",
            output.status
        );
    }
}

/// Verifies that the Linux `atexit` teardown barrier preserves lazy JIT resolution inside guest
/// `atexit` handlers (because our barrier is registered BEFORE the guest runs, so glibc's LIFO
/// `__exit_funcs` stack executes guest `atexit` handlers first while `blaze-run-control` is still
/// alive, and then quiesces `blaze-run-control` strictly before `_dl_fini()` destroys `libgcc_s`'s
/// unwind btrees).
#[cfg(all(target_os = "linux", target_arch = "aarch64"))]
#[test]
fn linux_guest_atexit_resolves_lazy_jit_slot_before_quiesce() {
    use blaze_code::record::{Space, Symbol as CodeSymbol, Target};
    use blaze_code::unwind::Frame;
    use blaze_tier::record::{BasicDeclares, Emitted, Reloc, RelocKind, declare, encode, seal};

    const STP_FP_LR_PRE32: u32 = 0xA9BE_7BFD;
    const MOV_FP_SP: u32 = 0x9100_03FD;
    const LDP_FP_LR_POST32: u32 = 0xA8C2_7BFD;
    const ADRP_X0: u32 = 0x9000_0000;
    const LDR_X0_X0: u32 = 0xF940_0000;
    const ADRP_X16: u32 = 0x9000_0010;
    const LDR_X16: u32 = 0xF940_0210;
    const BLR_X16: u32 = 0xD63F_0200;
    const MOVZ_W0_0: u32 = 0x5280_0000;
    const RET: u32 = 0xD65F_03C0;

    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let main_sym = CodeSymbol([0x71; 32]);
    let cb_sym = CodeSymbol([0x72; 32]);

    // `cb` (stays stubbed until `exit(0)` invokes it as a guest `atexit` handler!):
    // writes `"atexit-ok\n"` (10 bytes) to stdout (`fd = 1`) via `write` and returns.
    let mut cb_rec = Emitted::new_in(alloc);
    let emit = |rec: &mut Emitted<'_>, inst: u32| {
        rec.code.extend_from_slice(&inst.to_le_bytes());
    };
    let emit_u64 = |rec: &mut Emitted<'_>, reg: u32, bits: u64| {
        let imm0 = u32::try_from(bits & 0xFFFF).expect("u16");
        let imm1 = u32::try_from((bits >> 16) & 0xFFFF).expect("u16");
        let imm2 = u32::try_from((bits >> 32) & 0xFFFF).expect("u16");
        let imm3 = u32::try_from((bits >> 48) & 0xFFFF).expect("u16");
        emit(rec, 0xD280_0000 | (imm0 << 5) | reg);
        emit(rec, 0xF2A0_0000 | (imm1 << 5) | reg);
        emit(rec, 0xF2C0_0000 | (imm2 << 5) | reg);
        emit(rec, 0xF2E0_0000 | (imm3 << 5) | reg);
    };
    emit(&mut cb_rec, STP_FP_LR_PRE32);
    emit(&mut cb_rec, MOV_FP_SP);
    emit_u64(&mut cb_rec, 9, u64::from_le_bytes(*b"atexit-o"));
    emit_u64(&mut cb_rec, 10, u64::from_le_bytes(*b"k\n\0\0\0\0\0\0"));
    emit(&mut cb_rec, 0xA901_2BE9); // stp x9, x10, [sp, #16]
    emit(&mut cb_rec, 0xD280_0020); // mov x0, #1 (stdout)
    emit(&mut cb_rec, 0x9100_43E1); // add x1, sp, #16
    emit(&mut cb_rec, 0xD280_0142); // mov x2, #10
    let write_call_at = u32::try_from(cb_rec.code.len()).expect("site offset");
    let t_write = cb_rec.outside("write");
    emit(&mut cb_rec, ADRP_X16);
    emit(&mut cb_rec, LDR_X16);
    emit(&mut cb_rec, BLR_X16);
    cb_rec.relocs.push(Reloc { at: write_call_at, in_relro: false, kind: RelocKind::GotPage21, target: t_write, addend: 0 });
    cb_rec.relocs.push(Reloc { at: write_call_at + 4, in_relro: false, kind: RelocKind::GotPageOff12, target: t_write, addend: 0 });
    emit(&mut cb_rec, LDP_FP_LR_POST32);
    emit(&mut cb_rec, RET);
    cb_rec.unwind_frame = Some(Frame::PLAIN);
    let mut cb_bytes = blaze_own::Vec::new_in(alloc);
    encode(&seal(cb_rec).expect("cb seals"), &mut cb_bytes);
    let cb_id = blaze_blake3::hash(&cb_bytes);

    // `main`: loads `cb`'s entry thunk address from `address_word` into `x0`, calls `atexit(x0)`,
    // and returns 0. `cb` is NOT published before `main` returns, so its lazy stub MUST fire
    // during `exit(0)` and be answered by `blaze-run-control` before our quiesce hook stops it.
    let mut main_rec = Emitted::new_in(alloc);
    emit(&mut main_rec, STP_FP_LR_PRE32);
    emit(&mut main_rec, MOV_FP_SP);
    let cb_addr_at = u32::try_from(main_rec.code.len()).expect("site offset");
    let t_cb = main_rec.target(Target { space: Space::Func, symbol: cb_sym });
    emit(&mut main_rec, ADRP_X0);
    emit(&mut main_rec, LDR_X0_X0);
    main_rec.relocs.push(Reloc { at: cb_addr_at, in_relro: false, kind: RelocKind::GotPage21, target: t_cb, addend: 0 });
    main_rec.relocs.push(Reloc { at: cb_addr_at + 4, in_relro: false, kind: RelocKind::GotPageOff12, target: t_cb, addend: 0 });
    let atexit_at = u32::try_from(main_rec.code.len()).expect("site offset");
    let t_atexit = main_rec.outside("atexit");
    emit(&mut main_rec, ADRP_X16);
    emit(&mut main_rec, LDR_X16);
    emit(&mut main_rec, BLR_X16);
    main_rec.relocs.push(Reloc { at: atexit_at, in_relro: false, kind: RelocKind::GotPage21, target: t_atexit, addend: 0 });
    main_rec.relocs.push(Reloc { at: atexit_at + 4, in_relro: false, kind: RelocKind::GotPageOff12, target: t_atexit, addend: 0 });
    emit(&mut main_rec, MOVZ_W0_0);
    emit(&mut main_rec, LDP_FP_LR_POST32);
    emit(&mut main_rec, RET);
    main_rec.unwind_frame = Some(Frame::PLAIN);
    declare(&mut main_rec, &BasicDeclares).expect("main declares");
    let mut main_bytes = blaze_own::Vec::new_in(alloc);
    encode(&seal(main_rec).expect("main seals"), &mut main_bytes);
    let main_id = blaze_blake3::hash(&main_bytes);

    let store = TestStore::new("atexit-lazy");
    store.write_record(&cb_id, &cb_bytes);
    store.write_record(&main_id, &main_bytes);

    let entry_line = format!("c-main:{}", hex_of(&main_sym.0));
    let (child, mut ours) = spawn_launcher(store.path(), &entry_line, Duration::from_secs(15), &[]);

    let mut parent = Parent::new(&[(main_sym.0, main_id), (cb_sym.0, cb_id)]);
    let mut bytes = blaze_own::Vec::new_in(alloc);
    let mut buffer = [0u8; 4096];
    let mut needs_answered = 0usize;
    loop {
        let got = ours.read(&mut buffer).expect("read from launcher");
        if got == 0 {
            break;
        }
        bytes.extend_from_slice(&buffer[..got]);
        let mut used = 0;
        let mut answer = blaze_own::Vec::new_in(alloc);
        while let Some((item, took)) = split(&bytes[used..]).expect("split up frame") {
            let (_, up) = Up::decode(item).expect("decode up frame");
            if let Up::Need { need, .. } = up {
                parent.answer(need, &mut answer);
                needs_answered += 1;
            }
            used += took;
        }
        bytes.drain(..used);
        if !answer.is_empty() {
            ours.write_all(&answer).expect("write answer");
        }
    }

    let output = child.wait_with_output().expect("child exit");
    let stderr = core::str::from_utf8(&output.stderr).unwrap_or("<non-utf8>");
    let stdout = core::str::from_utf8(&output.stdout).unwrap_or("<non-utf8>");
    assert!(
        output.status.success(),
        "launcher exited {:?}; stdout={stdout:?}; stderr={stderr:?}",
        output.status
    );
    bstd::test::assert_eq!(stdout, "atexit-ok\n");
    bstd::test::assert_eq!(needs_answered, 2);
}
