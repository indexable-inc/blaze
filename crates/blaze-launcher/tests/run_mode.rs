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
#[cfg(target_os = "linux")]
use std::net::Shutdown;
use std::os::fd::AsRawFd;
use std::os::unix::net::UnixStream;
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Duration;

use blaze_launch::wire::run::{Declared, Down, Failure, Needed, Symbol, Up};
use blaze_launch::wire::{List, RecordId, split};
use blaze_launch::{Slot, Tier};

/// Temporary record store directory cleaned automatically on drop.
struct TestStore(PathBuf);

impl TestStore {
    fn new(tag: &str) -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let parent = std::env::temp_dir();
        std::fs::create_dir_all(&parent).unwrap_or_else(|error| panic!("making {}: {error}", parent.display()));
        loop {
            let id = NEXT.fetch_add(1, Ordering::Relaxed);
            let dir = parent.join(format!("blaze-launcher-{tag}-{}-{id}", std::process::id()));
            match std::fs::create_dir(&dir) {
                Ok(()) => return Self(dir),
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => {}
                Err(error) => panic!("making {}: {error}", dir.display()),
            }
        }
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
    // Keep the source clear of stdio setup and fd 3. If a concurrent close lets
    // the socket take fd 3, dup2(3, 3) would leave it close-on-exec.
    let source = blaze_sys::Fd::new(theirs.as_raw_fd());
    let spare = (source.raw() <= 3).then(|| {
        blaze_sys::posix::io::dup_at_least(source, 4, true).expect("duplicate launch socket above fd 3")
    });
    let theirs_fd = spare.as_ref().map_or(source, |fd| fd.fd());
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
            blaze_sys::posix::io::dup2(theirs_fd, blaze_sys::Fd::new(3))
                .map(|_| ())
                .map_err(|errno| std::io::Error::from_raw_os_error(i32::from(errno.raw())))
        });
    }
    let child = command.spawn().expect("spawn blaze-launcher");
    drop(spare);
    drop(theirs);
    (child, ours)
}

/// Remote runs start with deny-all. Neither the fd-3 protocol nor the code records
/// need an environment or filesystem grant from the user.
#[test]
fn restricted_launcher_runs_the_parent_entry_without_a_sidecar() {
    use blaze_code::unwind::Frame;
    use blaze_tier::record::{Emitted, encode, seal};

    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let mut main = Emitted::new_in(alloc);
    // AArch64: mov w0, #0; ret
    for instruction in [0x5280_0000u32, 0xD65F_03C0] {
        with alloc = alloc { main.code.extend_from_slice(&instruction.to_le_bytes()); }
    }
    main.unwind_frame = Some(Frame::PLAIN);
    let mut record = blaze_own::Vec::new_in(alloc);
    encode(&seal(main).expect("seal entry"), &mut record);
    let id = blaze_blake3::hash(&record);
    let store = TestStore::new("restricted");
    store.write_record(&id, &record);
    let symbol = [0x23; 32];
    let entry = format!("c-main:{}", hex_of(&symbol));
    let (child, mut socket) = spawn_launcher(
        store.path(),
        &entry,
        Duration::from_secs(15),
        &[("__BLAZE_GRANTS", std::ffi::OsStr::new("1:"))],
    );
    let mut frames = blaze_own::Vec::new_in(alloc);
    let pairs = [Declared { symbol: Symbol(symbol), slot: Slot(0) }];
    Down::Declare { pairs: List::of(&pairs) }.encode(1, &mut frames).expect("declare");
    Down::Publish { slot: Slot(0), tier: Tier::Zero, record: RecordId(id) }
        .encode(2, &mut frames)
        .expect("publish");
    socket.write_all(&frames).expect("serve entry");
    let output = child.wait_with_output().expect("child exit");
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    assert!(output.stdout.is_empty() && output.stderr.is_empty());
}

#[test]
fn restricted_launcher_rejects_a_non_socket_before_reading_launch_settings() {
    let mut command = Command::new(env!("CARGO_BIN_EXE_blaze-launcher"));
    command
        .env_clear()
        .env("__BLAZE_GRANTS", "1:")
        .env("BLAZE_LAUNCH_FD", "3")
        .stdin(Stdio::null());
    // SAFETY: only async-signal-safe dup2 runs between fork and exec.
    unsafe {
        command.pre_exec(|| {
            blaze_sys::posix::io::dup2(blaze_sys::Fd::new(0), blaze_sys::Fd::new(3))
                .map(|_| ())
                .map_err(|errno| std::io::Error::from_raw_os_error(i32::from(errno.raw())))
        });
    }
    let output = command.output().expect("run launcher with invalid descriptor");
    let error = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(127));
    assert!(error.starts_with("error: invalid connection to Blaze"), "{error}");
}

#[test]
fn restricted_launcher_reads_only_its_adjacent_configuration() {
    let store = TestStore::new("restricted-config");
    let exe = store.path().join("helper");
    std::fs::copy(env!("CARGO_BIN_EXE_blaze-launcher"), &exe).expect("copy launcher");
    let config = store.path().join("helper.blaze-program");
    std::fs::write(&config, "mode=run\n").expect("write incomplete configuration");
    let output = Command::new(&exe)
        .env_clear()
        .env("__BLAZE_GRANTS", "1:")
        .output()
        .expect("run copied launcher");
    let error = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(127));
    assert!(error.starts_with("error: missing `socket`"), "{error}");
    assert!(!error.contains("--grant") && !error.contains("sidecar") && !error.contains('\x1b'));

    std::fs::write(&config, vec![b' '; blaze_launch::STUB_SLOT_SIZE + 1]).expect("write oversized configuration");
    let output = Command::new(exe)
        .env_clear()
        .env("__BLAZE_GRANTS", "1:")
        .output()
        .expect("run copied launcher");
    let error = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(127));
    assert!(error.starts_with("error: could not read the program configuration"), "{error}");
}

#[test]
fn restricted_launcher_reads_but_rejects_an_invalid_cached_image() {
    let store = TestStore::new("restricted-image");
    let image = store.path().join("cached-image");
    std::fs::write(&image, b"truncated").expect("write short image");
    let digest = hex_of(&[0; 32]);
    let (child, _socket) = spawn_launcher(
        store.path(),
        &format!("c-main:{}", hex_of(&[0x23; 32])),
        Duration::from_secs(15),
        &[
            ("__BLAZE_GRANTS", std::ffi::OsStr::new("1:")),
            (blaze_launch::WARM_BOOT_IMAGE_ENV, image.as_os_str()),
            (blaze_launch::WARM_BOOT_IMAGE_DIGEST_ENV, std::ffi::OsStr::new(&digest)),
        ],
    );
    let output = child.wait_with_output().expect("child exit");
    let error = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success());
    assert!(error.starts_with("error: ") && error.contains("image file size"), "{error}");
    assert!(!error.contains("--grant") && !error.contains("sidecar") && !error.contains('\x1b'));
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
        with alloc = alloc { work_rec.code.extend_from_slice(&inst.to_le_bytes()); }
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
        with alloc = alloc { main_rec.code.extend_from_slice(&inst.to_le_bytes()); }
    }
    let t_work = main_rec.target(Target { space: Space::Func, symbol: work_sym });
    let t_malloc = main_rec.outside("malloc");
    let t_free = main_rec.outside("free");
    assert_eq!(malloc_sym, CodeSymbol::of_name("malloc"));
    assert_eq!(free_sym, CodeSymbol::of_name("free"));
    for (at, target) in [(8u32, t_work), (20, t_work), (36, t_malloc), (48, t_free)] {
        with alloc = alloc {
            main_rec.relocs.push(Reloc { at, in_relro: false, kind: RelocKind::GotPage21, target, addend: 0 });
            main_rec.relocs.push(Reloc { at: at + 4, in_relro: false, kind: RelocKind::GotPageOff12, target, addend: 0 });
        }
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

    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let emit = |rec: &mut Emitted<'_>, inst: u32| {
        with alloc = alloc { rec.code.extend_from_slice(&inst.to_le_bytes()); }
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
        with alloc = alloc {
            rec.relocs.push(Reloc { at: call_at, in_relro: false, kind: RelocKind::GotPage21, target, addend: 0 });
            rec.relocs.push(Reloc { at: call_at + 4, in_relro: false, kind: RelocKind::GotPageOff12, target, addend: 0 });
        }
        // FMOV X0, D0; load want into X1; CMP X0, X1; B.EQ +16; MOVZ W0, #fail_code; LDP; RET
        emit(rec, 0x9E66_0000);
        emit_u64(rec, 1, want.to_bits());
        emit(rec, CMP_X0_X1);
        emit(rec, B_EQ_PLUS16);
        emit(rec, 0x5280_0000 | (fail_code << 5));
        emit(rec, LDP_FP_LR_POST16);
        emit(rec, RET);
    };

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
    with alloc = alloc {
        main_rec.relocs.push(Reloc { at: call_at, in_relro: false, kind: RelocKind::GotPage21, target: t_log2f, addend: 0 });
        main_rec.relocs.push(Reloc { at: call_at + 4, in_relro: false, kind: RelocKind::GotPageOff12, target: t_log2f, addend: 0 });
    }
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
    with alloc = alloc {
        rec.code.extend_from_slice(&MOVZ_W0_0.to_le_bytes());
        rec.code.extend_from_slice(&RET.to_le_bytes());
    }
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
        with alloc = alloc { rec.code.extend_from_slice(&inst.to_le_bytes()); }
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
    with alloc = alloc {
        cb_rec.relocs.push(Reloc { at: write_call_at, in_relro: false, kind: RelocKind::GotPage21, target: t_write, addend: 0 });
        cb_rec.relocs.push(Reloc { at: write_call_at + 4, in_relro: false, kind: RelocKind::GotPageOff12, target: t_write, addend: 0 });
    }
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
    with alloc = alloc {
        main_rec.relocs.push(Reloc { at: cb_addr_at, in_relro: false, kind: RelocKind::GotPage21, target: t_cb, addend: 0 });
        main_rec.relocs.push(Reloc { at: cb_addr_at + 4, in_relro: false, kind: RelocKind::GotPageOff12, target: t_cb, addend: 0 });
    }
    let atexit_at = u32::try_from(main_rec.code.len()).expect("site offset");
    let t_atexit = main_rec.outside("atexit");
    emit(&mut main_rec, ADRP_X16);
    emit(&mut main_rec, LDR_X16);
    emit(&mut main_rec, BLR_X16);
    with alloc = alloc {
        main_rec.relocs.push(Reloc { at: atexit_at, in_relro: false, kind: RelocKind::GotPage21, target: t_atexit, addend: 0 });
        main_rec.relocs.push(Reloc { at: atexit_at + 4, in_relro: false, kind: RelocKind::GotPageOff12, target: t_atexit, addend: 0 });
    }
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

/// End-to-end regression test for GitHub issue #3161 (`blaze test` on any `thread_local!` exiting
/// 125 with `thread-local root ... bit 63`):
///
/// Exercises the real `blaze-launcher` child process with `Down::ThreadLocals`, a `Space::Tls`
/// template (`0x1122_3344_5566_7788`), and the exact AArch64 `tls_addr_indexed` access sequence
/// (`and x10, x10, #0x7fff_ffff_ffff_ffff; mrs x11, tpidr_el0; add x11, x11, x10; ...`):
/// 1. Main thread touches the thread-local (slow-path miss -> `getter` allocates table + copy from
///    template and writes table into `*root_at`), verifies initial value, mutates it to
///    `0xDEAD_BEEF_CAFE_BABE`, and re-reads via the inline fast path.
/// 2. Spawns a worker pthread (`pthread_create` + `pthread_join`) that runs the exact same
///    `tls_addr_indexed` sequence, observes the fresh template value `0x1122_3344_5566_7788`
///    (proving true per-thread isolation via `tpidr_el0 + offset`), mutates its own copy to
///    `0x9999`, and exits (invoking `ender` to clear its own `*root_at` and free its table).
/// 3. Main thread re-reads its copy on the fast path and asserts it is still `0xDEAD_BEEF_CAFE_BABE`.
#[cfg(all(target_os = "linux", target_arch = "aarch64"))]
#[test]
fn linux_aarch64_hosted_thread_local_runs_across_threads_without_exit_125() {
    use blaze_code::datum::{Datum, Place};
    use blaze_code::record::{Space, Symbol as CodeSymbol, Target};
    use blaze_code::unwind::Frame;
    use blaze_launch::wire::data::Datum as WireDatum;
    use blaze_tier::record::{BasicDeclares, Emitted, Reloc, RelocKind, declare, encode, seal};

    const STP_FP_LR_PRE64: u32 = 0xA9BC_7BFD;
    const LDP_FP_LR_POST64: u32 = 0xA8C4_7BFD;
    const MOV_FP_SP: u32 = 0x9100_03FD;
    const STP_X19_X20_16: u32 = 0xA901_53F3;
    const LDP_X19_X20_16: u32 = 0xA941_53F3;
    const STP_X21_X22_32: u32 = 0xA902_5BF5;
    const LDP_X21_X22_32: u32 = 0xA942_5BF5;
    const STP_X23_X24_48: u32 = 0xA903_63F7;
    const LDP_X23_X24_48: u32 = 0xA943_63F7;
    const BLR_X16: u32 = 0xD63F_0200;
    const RET: u32 = 0xD65F_03C0;
    const INIT_VAL: u64 = 0x1122_3344_5566_7788;
    const MAIN_VAL: u64 = 0xDEAD_BEEF_CAFE_BABE;
    const WORKER_VAL: u64 = 0x0000_0000_0000_9999;

    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let emit = |rec: &mut Emitted<'_>, inst: u32| {
        with alloc = alloc { rec.code.extend_from_slice(&inst.to_le_bytes()); }
    };
    let mov_rr = |rd: u32, rm: u32| -> u32 { 0xAA00_03E0 | (rm << 16) | rd };
    let ldr_off = |rd: u32, rn: u32, off: u32| -> u32 { 0xF940_0000 | ((off / 8) << 10) | (rn << 5) | rd };
    let str_off = |rd: u32, rn: u32, off: u32| -> u32 { 0xF900_0000 | ((off / 8) << 10) | (rn << 5) | rd };
    let cmp_rr = |rn: u32, rm: u32| -> u32 { 0xEB00_001F | (rm << 16) | (rn << 5) };
    let cbz = |rt: u32, words: u32| -> u32 { 0xB400_0000 | (words << 5) | rt };
    let cbnz = |rt: u32, words: u32| -> u32 { 0xB500_0000 | (words << 5) | rt };
    let b_eq = |words: u32| -> u32 { 0x5400_0000 | (words << 5) };
    let b_hs = |words: u32| -> u32 { 0x5400_0002 | (words << 5) };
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
    let emit_got_load = |rec: &mut Emitted<'_>, reg: u32, target: u32| {
        let at = u32::try_from(rec.code.len()).expect("site offset");
        emit(rec, 0x9000_0000 | reg);
        emit(rec, 0xF940_0000 | (reg << 5) | reg);
        with alloc = alloc {
            rec.relocs.push(Reloc { at, in_relro: false, kind: RelocKind::GotPage21, target, addend: 0 });
            rec.relocs.push(Reloc { at: at + 4, in_relro: false, kind: RelocKind::GotPageOff12, target, addend: 0 });
        }
    };

    let main_sym = CodeSymbol([0x81; 32]);
    let worker_sym = CodeSymbol([0x82; 32]);
    let access_sym = CodeSymbol([0x83; 32]);
    let getter_sym = CodeSymbol([0x84; 32]);
    let ender_sym = CodeSymbol([0x85; 32]);
    let desc_sym = CodeSymbol([0x86; 32]);
    let tls_sym = CodeSymbol([0x87; 32]);

    // 1. TLS template datum (`Space::Tls`): 8 bytes holding `INIT_VAL`.
    let mut tls_datum = Datum::new_in(Place::ReadOnly, 3, alloc);
    with alloc = alloc { tls_datum.bytes.extend_from_slice(&INIT_VAL.to_le_bytes()); }
    let mut tls_datum_bytes = blaze_own::Vec::new_in(alloc);
    tls_datum.seal().expect("tls datum seals").encode(&mut tls_datum_bytes);
    let tls_datum_id = blaze_blake3::hash(&tls_datum_bytes);

    // 2. `tls_ender(x0 = table)`: clears `*table.root_at`, frees `table.slots[0]` and `table`.
    let mut ender_rec = Emitted::new_in(alloc);
    let t_free = ender_rec.outside("free");
    emit(&mut ender_rec, STP_FP_LR_PRE64);
    emit(&mut ender_rec, MOV_FP_SP);
    emit(&mut ender_rec, STP_X19_X20_16);
    emit(&mut ender_rec, mov_rr(19, 0)); // x19 = table
    emit(&mut ender_rec, ldr_off(20, 19, 24)); // x20 = table.root_at
    emit(&mut ender_rec, str_off(31, 20, 0)); // *root_at = null
    emit(&mut ender_rec, ldr_off(0, 19, 32)); // x0 = table.slots[0]
    emit_got_load(&mut ender_rec, 16, t_free);
    emit(&mut ender_rec, BLR_X16);
    emit(&mut ender_rec, mov_rr(0, 19)); // x0 = table
    emit_got_load(&mut ender_rec, 16, t_free);
    emit(&mut ender_rec, BLR_X16);
    emit(&mut ender_rec, LDP_X19_X20_16);
    emit(&mut ender_rec, LDP_FP_LR_POST64);
    emit(&mut ender_rec, RET);
    ender_rec.unwind_frame = Some(Frame::PLAIN);
    let mut ender_bytes = blaze_own::Vec::new_in(alloc);
    encode(&seal(ender_rec).expect("ender seals"), &mut ender_bytes);
    let ender_id = blaze_blake3::hash(&ender_bytes);

    // 3. `tls_getter(x0 = desc, x1 = index, x2 = root_at) -> x0 = copy`:
    //    verifies `desc.root & ROOT_OWN != 0`, allocates table (40B) + copy (8B), copies template
    //    word from `desc.vars[0].init`, publishes `*root_at = table`, arms pthread key, returns copy.
    let mut getter_rec = Emitted::new_in(alloc);
    let t_calloc = getter_rec.outside("calloc");
    let t_setspec = getter_rec.outside("pthread_setspecific");
    emit(&mut getter_rec, STP_FP_LR_PRE64);
    emit(&mut getter_rec, MOV_FP_SP);
    emit(&mut getter_rec, STP_X19_X20_16);
    emit(&mut getter_rec, STP_X21_X22_32);
    emit(&mut getter_rec, STP_X23_X24_48);
    emit(&mut getter_rec, mov_rr(19, 0)); // x19 = desc
    emit(&mut getter_rec, mov_rr(20, 1)); // x20 = index (0)
    emit(&mut getter_rec, mov_rr(21, 2)); // x21 = root_at
    // Verify `desc.root` has `ROOT_OWN` (bit 63) set: `tbz x9, #63, fail`.
    emit(&mut getter_rec, ldr_off(9, 19, 8));
    emit(&mut getter_rec, 0xB6F8_0000 | (2u32 << 5) | 9); // tbz x9, #63, +2 (fail)
    emit(&mut getter_rec, 0x1400_0007); // b +7 (skip 6-inst fail epilogue)
    emit(&mut getter_rec, 0xD280_0000); // mov x0, #0
    emit(&mut getter_rec, LDP_X23_X24_48);
    emit(&mut getter_rec, LDP_X21_X22_32);
    emit(&mut getter_rec, LDP_X19_X20_16);
    emit(&mut getter_rec, LDP_FP_LR_POST64);
    emit(&mut getter_rec, RET);
    // table = calloc(1, 40)
    emit(&mut getter_rec, 0xD280_0020); // mov x0, #1
    emit(&mut getter_rec, 0xD280_0501); // mov x1, #40
    emit_got_load(&mut getter_rec, 16, t_calloc);
    emit(&mut getter_rec, BLR_X16);
    emit(&mut getter_rec, mov_rr(22, 0)); // x22 = table
    emit(&mut getter_rec, 0xD280_0029); // mov x9, #1
    emit(&mut getter_rec, str_off(9, 22, 0)); // table.len = 1
    emit(&mut getter_rec, str_off(19, 22, 16)); // table.desc = desc
    emit(&mut getter_rec, str_off(21, 22, 24)); // table.root_at = root_at
    // copy = calloc(1, 8)
    emit(&mut getter_rec, 0xD280_0020); // mov x0, #1
    emit(&mut getter_rec, 0xD280_0101); // mov x1, #8
    emit_got_load(&mut getter_rec, 16, t_calloc);
    emit(&mut getter_rec, BLR_X16);
    emit(&mut getter_rec, mov_rr(23, 0)); // x23 = copy
    // *copy = *(desc.vars[0].init)
    emit(&mut getter_rec, ldr_off(9, 19, 32)); // x9 = desc.vars
    emit(&mut getter_rec, ldr_off(10, 9, 16)); // x10 = row[0].init
    emit(&mut getter_rec, ldr_off(11, 10, 0)); // x11 = *init
    emit(&mut getter_rec, str_off(11, 23, 0)); // *copy = x11
    emit(&mut getter_rec, str_off(23, 22, 32)); // table.slots[0] = copy
    emit(&mut getter_rec, str_off(22, 21, 0)); // *root_at = table
    // pthread_setspecific(desc.key, table)
    emit(&mut getter_rec, ldr_off(0, 19, 0)); // x0 = desc.key
    emit(&mut getter_rec, mov_rr(1, 22)); // x1 = table
    emit_got_load(&mut getter_rec, 16, t_setspec);
    emit(&mut getter_rec, BLR_X16);
    emit(&mut getter_rec, mov_rr(0, 23)); // return copy
    emit(&mut getter_rec, LDP_X23_X24_48);
    emit(&mut getter_rec, LDP_X21_X22_32);
    emit(&mut getter_rec, LDP_X19_X20_16);
    emit(&mut getter_rec, LDP_FP_LR_POST64);
    emit(&mut getter_rec, RET);
    getter_rec.unwind_frame = Some(Frame::PLAIN);
    let mut getter_bytes = blaze_own::Vec::new_in(alloc);
    encode(&seal(getter_rec).expect("getter seals"), &mut getter_bytes);
    let getter_id = blaze_blake3::hash(&getter_bytes);

    // 4. `tls_access() -> *mut u64`: the EXACT `blaze-emit` `tls_addr_indexed` sequence on Linux AArch64.
    let mut access_rec = Emitted::new_in(alloc);
    let t_desc = access_rec.target(Target { space: Space::Static, symbol: desc_sym });
    let t_tls = access_rec.target(Target { space: Space::Tls, symbol: tls_sym });
    let t_getter = access_rec.target(Target { space: Space::Func, symbol: getter_sym });
    emit(&mut access_rec, STP_FP_LR_PRE64);
    emit(&mut access_rec, MOV_FP_SP);
    emit_got_load(&mut access_rec, 9, t_desc); // x9 = desc
    emit(&mut access_rec, ldr_off(10, 9, 8)); // x10 = desc.root
    emit(&mut access_rec, 0x9240_F94A); // and x10, x10, #0x7fffffffffffffff
    emit(&mut access_rec, 0xD53B_D04B); // mrs x11, tpidr_el0
    emit(&mut access_rec, 0x8B0A_016B); // add x11, x11, x10
    emit(&mut access_rec, ldr_off(12, 11, 0)); // x12 = *root_at (table)
    emit_got_load(&mut access_rec, 13, t_tls); // x13 = index (0)
    emit(&mut access_rec, cbz(12, 7)); // cbz x12, slow (+7)
    emit(&mut access_rec, ldr_off(14, 12, 0)); // x14 = table.len
    emit(&mut access_rec, cmp_rr(13, 14)); // cmp x13, x14
    emit(&mut access_rec, b_hs(4)); // b.hs slow (+4)
    emit(&mut access_rec, 0x9100_818E); // add x14, x12, #32
    emit(&mut access_rec, 0xF86D_79C0); // ldr x0, [x14, x13, lsl #3]
    emit(&mut access_rec, cbnz(0, 7)); // cbnz x0, done (+7)
    // slow:
    emit(&mut access_rec, mov_rr(0, 9));
    emit(&mut access_rec, mov_rr(1, 13));
    emit(&mut access_rec, mov_rr(2, 11));
    emit_got_load(&mut access_rec, 16, t_getter);
    emit(&mut access_rec, BLR_X16);
    // done:
    emit(&mut access_rec, LDP_FP_LR_POST64);
    emit(&mut access_rec, RET);
    access_rec.unwind_frame = Some(Frame::PLAIN);
    declare(&mut access_rec, &BasicDeclares).expect("access declares");
    let mut access_bytes = blaze_own::Vec::new_in(alloc);
    encode(&seal(access_rec).expect("access seals"), &mut access_bytes);
    let access_id = blaze_blake3::hash(&access_bytes);

    // 5. `worker(_arg) -> *mut c_void`: verifies fresh `INIT_VAL`, mutates to `WORKER_VAL`,
    //    verifies fast-path returns same pointer & `WORKER_VAL`, returns 0 on success.
    let mut worker_rec = Emitted::new_in(alloc);
    let t_access_w = worker_rec.target(Target { space: Space::Func, symbol: access_sym });
    emit(&mut worker_rec, STP_FP_LR_PRE64);
    emit(&mut worker_rec, MOV_FP_SP);
    emit(&mut worker_rec, STP_X19_X20_16);
    emit_got_load(&mut worker_rec, 16, t_access_w);
    emit(&mut worker_rec, BLR_X16);
    emit(&mut worker_rec, mov_rr(19, 0));
    emit(&mut worker_rec, ldr_off(9, 19, 0));
    emit_u64(&mut worker_rec, 10, INIT_VAL);
    emit(&mut worker_rec, cmp_rr(9, 10));
    emit(&mut worker_rec, b_eq(5));
    emit(&mut worker_rec, 0xD280_0020); // mov x0, #1
    emit(&mut worker_rec, LDP_X19_X20_16);
    emit(&mut worker_rec, LDP_FP_LR_POST64);
    emit(&mut worker_rec, RET);
    emit_u64(&mut worker_rec, 10, WORKER_VAL);
    emit(&mut worker_rec, str_off(10, 19, 0));
    emit_got_load(&mut worker_rec, 16, t_access_w);
    emit(&mut worker_rec, BLR_X16);
    emit(&mut worker_rec, cmp_rr(0, 19));
    emit(&mut worker_rec, b_eq(5));
    emit(&mut worker_rec, 0xD280_0040); // mov x0, #2
    emit(&mut worker_rec, LDP_X19_X20_16);
    emit(&mut worker_rec, LDP_FP_LR_POST64);
    emit(&mut worker_rec, RET);
    emit(&mut worker_rec, ldr_off(9, 0, 0));
    emit_u64(&mut worker_rec, 10, WORKER_VAL);
    emit(&mut worker_rec, cmp_rr(9, 10));
    emit(&mut worker_rec, b_eq(5));
    emit(&mut worker_rec, 0xD280_0060); // mov x0, #3
    emit(&mut worker_rec, LDP_X19_X20_16);
    emit(&mut worker_rec, LDP_FP_LR_POST64);
    emit(&mut worker_rec, RET);
    emit(&mut worker_rec, 0xD280_0000); // mov x0, #0
    emit(&mut worker_rec, LDP_X19_X20_16);
    emit(&mut worker_rec, LDP_FP_LR_POST64);
    emit(&mut worker_rec, RET);
    worker_rec.unwind_frame = Some(Frame::PLAIN);
    declare(&mut worker_rec, &BasicDeclares).expect("worker declares");
    let mut worker_bytes = blaze_own::Vec::new_in(alloc);
    encode(&seal(worker_rec).expect("worker seals"), &mut worker_bytes);
    let worker_id = blaze_blake3::hash(&worker_bytes);

    // 6. `main() -> i32`:
    //    - touches TLS (sees `INIT_VAL`, writes `MAIN_VAL`, verifies fast-path)
    //    - spawns `worker` via `pthread_create` and joins via `pthread_join`
    //    - verifies main's TLS slot still holds `MAIN_VAL` after worker ran & tore down its table
    let mut main_rec = Emitted::new_in(alloc);
    let t_access_m = main_rec.target(Target { space: Space::Func, symbol: access_sym });
    let t_worker_m = main_rec.target(Target { space: Space::Func, symbol: worker_sym });
    let t_pcreate = main_rec.outside("pthread_create");
    let t_pjoin = main_rec.outside("pthread_join");
    emit(&mut main_rec, STP_FP_LR_PRE64);
    emit(&mut main_rec, MOV_FP_SP);
    emit(&mut main_rec, STP_X19_X20_16);
    // First touch on main thread: expect `INIT_VAL`.
    emit_got_load(&mut main_rec, 16, t_access_m);
    emit(&mut main_rec, BLR_X16);
    emit(&mut main_rec, mov_rr(19, 0));
    emit(&mut main_rec, ldr_off(9, 19, 0));
    emit_u64(&mut main_rec, 10, INIT_VAL);
    emit(&mut main_rec, cmp_rr(9, 10));
    emit(&mut main_rec, b_eq(5));
    emit(&mut main_rec, 0x5280_0140); // mov w0, #10
    emit(&mut main_rec, LDP_X19_X20_16);
    emit(&mut main_rec, LDP_FP_LR_POST64);
    emit(&mut main_rec, RET);
    // Write `MAIN_VAL` and verify fast-path returns same ptr + `MAIN_VAL`.
    emit_u64(&mut main_rec, 10, MAIN_VAL);
    emit(&mut main_rec, str_off(10, 19, 0));
    emit_got_load(&mut main_rec, 16, t_access_m);
    emit(&mut main_rec, BLR_X16);
    emit(&mut main_rec, cmp_rr(0, 19));
    emit(&mut main_rec, b_eq(5));
    emit(&mut main_rec, 0x5280_0160); // mov w0, #11
    emit(&mut main_rec, LDP_X19_X20_16);
    emit(&mut main_rec, LDP_FP_LR_POST64);
    emit(&mut main_rec, RET);
    // pthread_create(&[sp + 32], NULL, worker, NULL)
    emit(&mut main_rec, 0x9100_83E0); // add x0, sp, #32
    emit(&mut main_rec, 0xD280_0001); // mov x1, #0
    emit_got_load(&mut main_rec, 2, t_worker_m); // x2 = worker entry thunk
    emit(&mut main_rec, 0xD280_0003); // mov x3, #0
    emit_got_load(&mut main_rec, 16, t_pcreate);
    emit(&mut main_rec, BLR_X16);
    emit(&mut main_rec, cbz(0, 5));
    emit(&mut main_rec, 0x5280_0180); // mov w0, #12
    emit(&mut main_rec, LDP_X19_X20_16);
    emit(&mut main_rec, LDP_FP_LR_POST64);
    emit(&mut main_rec, RET);
    // pthread_join([sp + 32], &[sp + 40])
    emit(&mut main_rec, ldr_off(0, 31, 32)); // x0 = tid
    emit(&mut main_rec, 0x9100_A3E1); // add x1, sp, #40
    emit_got_load(&mut main_rec, 16, t_pjoin);
    emit(&mut main_rec, BLR_X16);
    emit(&mut main_rec, cbz(0, 5));
    emit(&mut main_rec, 0x5280_01A0); // mov w0, #13
    emit(&mut main_rec, LDP_X19_X20_16);
    emit(&mut main_rec, LDP_FP_LR_POST64);
    emit(&mut main_rec, RET);
    // Check worker return value == 0.
    emit(&mut main_rec, ldr_off(9, 31, 40));
    emit(&mut main_rec, cbz(9, 5));
    emit(&mut main_rec, 0x5280_01C0); // mov w0, #14
    emit(&mut main_rec, LDP_X19_X20_16);
    emit(&mut main_rec, LDP_FP_LR_POST64);
    emit(&mut main_rec, RET);
    // Re-read main's TLS slot on fast path: must still equal `MAIN_VAL`.
    emit_got_load(&mut main_rec, 16, t_access_m);
    emit(&mut main_rec, BLR_X16);
    emit(&mut main_rec, ldr_off(9, 0, 0));
    emit_u64(&mut main_rec, 10, MAIN_VAL);
    emit(&mut main_rec, cmp_rr(9, 10));
    emit(&mut main_rec, b_eq(5));
    emit(&mut main_rec, 0x5280_01E0); // mov w0, #15
    emit(&mut main_rec, LDP_X19_X20_16);
    emit(&mut main_rec, LDP_FP_LR_POST64);
    emit(&mut main_rec, RET);
    // All checks passed: exit 0!
    emit(&mut main_rec, 0x5280_0000); // mov w0, #0
    emit(&mut main_rec, LDP_X19_X20_16);
    emit(&mut main_rec, LDP_FP_LR_POST64);
    emit(&mut main_rec, RET);
    main_rec.unwind_frame = Some(Frame::PLAIN);
    declare(&mut main_rec, &BasicDeclares).expect("main declares");
    let mut main_bytes = blaze_own::Vec::new_in(alloc);
    encode(&seal(main_rec).expect("main seals"), &mut main_bytes);
    let main_id = blaze_blake3::hash(&main_bytes);

    let store = TestStore::new("tls-3161");
    store.write_record(&tls_datum_id, &tls_datum_bytes);
    store.write_record(&ender_id, &ender_bytes);
    store.write_record(&getter_id, &getter_bytes);
    store.write_record(&access_id, &access_bytes);
    store.write_record(&worker_id, &worker_bytes);
    store.write_record(&main_id, &main_bytes);

    let entry_line = format!("c-main:{}", hex_of(&main_sym.0));
    let (child, mut ours) = spawn_launcher(store.path(), &entry_line, Duration::from_secs(15), &[]);

    let mut ahead = blaze_own::Vec::new_in(alloc);
    let pairs = [
        Declared { symbol: Symbol(main_sym.0), slot: Slot(0) },
        Declared { symbol: Symbol(worker_sym.0), slot: Slot(1) },
        Declared { symbol: Symbol(access_sym.0), slot: Slot(2) },
        Declared { symbol: Symbol(getter_sym.0), slot: Slot(3) },
        Declared { symbol: Symbol(ender_sym.0), slot: Slot(4) },
    ];
    let data_list = [WireDatum { symbol: Symbol(tls_sym.0), record: RecordId(tls_datum_id) }];
    Down::Declare { pairs: List::of(&pairs) }.encode(1, &mut ahead).expect("Declare");
    Down::Data { data: List::of(&data_list) }.encode(2, &mut ahead).expect("Data");
    Down::ThreadLocals { descriptor: Symbol(desc_sym.0), ender: Symbol(ender_sym.0) }
        .encode(3, &mut ahead)
        .expect("ThreadLocals");
    Down::Publish { slot: Slot(4), tier: Tier::Zero, record: RecordId(ender_id) }.encode(4, &mut ahead).expect("Publish ender");
    Down::Publish { slot: Slot(3), tier: Tier::Zero, record: RecordId(getter_id) }.encode(5, &mut ahead).expect("Publish getter");
    Down::Publish { slot: Slot(2), tier: Tier::Zero, record: RecordId(access_id) }.encode(6, &mut ahead).expect("Publish access");
    Down::Publish { slot: Slot(1), tier: Tier::Zero, record: RecordId(worker_id) }.encode(7, &mut ahead).expect("Publish worker");
    Down::Publish { slot: Slot(0), tier: Tier::Zero, record: RecordId(main_id) }.encode(8, &mut ahead).expect("Publish main");
    ours.write_all(&ahead).expect("write ahead frames");

    let mut buf = [0u8; 4096];
    loop {
        match ours.read(&mut buf) {
            Ok(0) | Err(_) => break,
            Ok(_) => {}
        }
    }

    let output = child.wait_with_output().expect("child exit");
    let stderr = core::str::from_utf8(&output.stderr).unwrap_or("<non-utf8>");
    assert!(
        output.status.success(),
        "launcher TLS #3161 e2e test exited {:?} (expected 0, never 125); stderr: {stderr}",
        output.status
    );
}
