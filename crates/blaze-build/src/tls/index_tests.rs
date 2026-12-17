//! Thread-locals by index (tls/index.rs, THREADS.md D2) run for real on the host: the getter and
//! the ender built here, emitted by blaze-emit with the indexed access sequence
//! (blaze-emit `pass/tls_index.rs`), placed and called on threads.
//!
//! The rule they keep (LIB library/std/src/thread/local.rs:83, "a "best effort" is made to
//! ensure that destructors for types stored in thread local storage are run"; LIB
//! library/std/src/sys/thread_local/native/mod.rs: each `thread_local!` is one
//! `#[thread_local] static`): every thread sees its own copy of each thread-local, made from
//! the thread-local's initial bytes, at one address for the thread's life, even when the
//! thread-local is placed after the thread touched others (a lazily placed record); and a
//! thread's copies outlive the destructor rounds in which the program's own thread-local
//! destructors run.
//!
//! Without the piece there is no index form: the old block (tls.rs `template`) is laid out
//! before the first instruction and has no room for a thread-local placed later, so
//! `a_thread_local_first_touched_after_another_was_placed` cannot pass.

#![cfg(all(target_arch = "aarch64", any(target_os = "macos", target_os = "linux")))]

use alloc::alloc::Global;
use core::mem::ManuallyDrop;
use core::ptr::{from_ref, with_exposed_provenance, with_exposed_provenance_mut};
use core::sync::atomic::{AtomicU64, Ordering};

use blaze_emit::{Code, Isa, Os, RelocTo, Via, emit};
use blaze_launch_rt::exec::Executable;
use blaze_lir::builder::{MemAttrs, Param, Variadic};
use blaze_lir::func::{BlockKind, Conv, Func, RefKind};
use blaze_lir::{Block, Builder, Flags, Full, Op, Ty, Value};
use blaze_own::blaze_int::{Cast, idx};
use blaze_sim::{Broke, Config, Tape};

use crate::tests::host_address;

use super::index::{
    DESC_BYTES, DESC_CAP, DESC_COUNT, DESC_KEY, DESC_ROOT, DESC_VARS, ENDER_IMPORTS, GETTER_IMPORTS, ROOT_OWN,
    ROUNDS, ROW_BYTES, ender, getter, var_row,
};

/// This host's: every Apple M-series core has FEAT_LSE; the Linux arm64 hosts blaze runs on too.
#[cfg(target_os = "macos")]
const ISA: Isa = Isa { arch: blaze_emit::Arch::Arm64, lse: true, os: Os::MacOs };
#[cfg(target_os = "linux")]
const ISA: Isa = Isa { arch: blaze_emit::Arch::Arm64, lse: true, os: Os::Linux };

/// `_SC_THREAD_DESTRUCTOR_ITERATIONS`: macOS `<unistd.h>` 85, glibc `<bits/confname.h>` 73.
#[cfg(target_os = "macos")]
const SC_THREAD_DESTRUCTOR_ITERATIONS: i32 = 85;
#[cfg(target_os = "linux")]
const SC_THREAD_DESTRUCTOR_ITERATIONS: i32 = 73;

type Destructor = unsafe extern "C" fn(*mut u8);

#[cfg(target_os = "macos")]
type PthreadKey = core::ffi::c_ulong;
#[cfg(target_os = "linux")]
type PthreadKey = core::ffi::c_uint;

#[expect(unsafe_code, reason = "declare the host thread and allocation APIs used by emitted TLS code")]
unsafe extern "C" {
    fn pthread_key_create(key: *mut PthreadKey, destructor: Option<Destructor>) -> i32;
    fn pthread_getspecific(key: PthreadKey) -> *mut u8;
    fn pthread_setspecific(key: PthreadKey, value: *const u8) -> i32;
    fn realloc(p: *mut u8, size: usize) -> *mut u8;
    fn calloc(count: usize, size: usize) -> *mut u8;
    fn aligned_alloc(align: usize, size: usize) -> *mut u8;
    fn memcpy(dst: *mut u8, src: *const u8, n: usize) -> *mut u8;
    fn memset(dst: *mut u8, value: i32, n: usize) -> *mut u8;
    fn free(p: *mut u8);
    fn sysconf(name: i32) -> i64;
}

fn libc_symbol(name: &str) -> u64 {
    match name {
        "pthread_getspecific" => host_address::<unsafe extern "C" fn(PthreadKey) -> *mut u8>(pthread_getspecific),
        "pthread_setspecific" => host_address::<unsafe extern "C" fn(PthreadKey, *const u8) -> i32>(pthread_setspecific),
        "realloc" => host_address::<unsafe extern "C" fn(*mut u8, usize) -> *mut u8>(realloc),
        "aligned_alloc" => host_address::<unsafe extern "C" fn(usize, usize) -> *mut u8>(aligned_alloc),
        "memcpy" => host_address::<unsafe extern "C" fn(*mut u8, *const u8, usize) -> *mut u8>(memcpy),
        "memset" => host_address::<unsafe extern "C" fn(*mut u8, i32, usize) -> *mut u8>(memset),
        "free" => host_address::<unsafe extern "C" fn(*mut u8)>(free),
        other => panic!("no symbol {other}"),
    }
}

/// The ender's re-arming calls and frees, counted by the wrapped symbols of the first test.
static ENDER_SETS: AtomicU64 = AtomicU64::new(0);
static FREES: AtomicU64 = AtomicU64::new(0);
/// `ENDER_SETS` when the first free came (`u64::MAX` until then).
static SETS_AT_FIRST_FREE: AtomicU64 = AtomicU64::new(u64::MAX);

#[expect(unsafe_code, reason = "forward the destructor key and table to pthreads")]
extern "C" fn counting_set(key: PthreadKey, value: *const u8) -> i32 {
    ENDER_SETS.fetch_add(1, Ordering::SeqCst);
    // SAFETY: forwarded unchanged from the ender, which passes its key and table.
    unsafe { pthread_setspecific(key, value) }
}

#[expect(unsafe_code, reason = "release the allocation passed by the TLS destructor")]
extern "C" fn counting_free(p: *mut u8) {
    let sets = ENDER_SETS.load(Ordering::SeqCst);
    let _ = SETS_AT_FIRST_FREE.compare_exchange(u64::MAX, sets, Ordering::SeqCst, Ordering::SeqCst);
    FREES.fetch_add(1, Ordering::SeqCst);
    // SAFETY: forwarded unchanged from the ender: a copy from `aligned_alloc` or the table from
    // `realloc`, each freed once.
    unsafe { free(p) }
}

/// `code` placed: each fixup (a called import, by place) filled by `import`, each relocation by
/// `reloc`, plus its addend. Keep the mapping alive for process lifetime because a key's destructor may name it.
fn place(code: &Code<Global>, import: impl Fn(u32) -> u64, reloc: impl Fn(RelocTo) -> u64) -> u64 {
    let exec = match Executable::written(code.bytes.len(), 0, |out, _| {
        let base = Cast::<usize, u64>::widen(out.as_ptr().expose_provenance());
        out.copy_from_slice(&code.bytes);
        for f in code.fixups.iter() {
            let at = idx(f.at);
            out[at..at + 8].copy_from_slice(&import(f.place).to_le_bytes());
        }
        for r in code.relocs.iter() {
            let to = match r.to {
                RelocTo::Code(off) => base + u64::from(off),
                RelocTo::Func(p) => import(p),
                other => reloc(other),
            };
            let at = idx(r.at);
            out[at..at + 8].copy_from_slice(&to.wrapping_add_signed(r.addend).to_le_bytes());
        }
    }) {
        Ok(exec) => exec,
        Err(err) => panic!("the code maps: {err:?}"),
    };
    ManuallyDrop::new(exec).code_address()
}

/// The getter emitted and placed against libc; its address.
fn placed_getter() -> u64 {
    let get = match getter(Global) {
        Ok(get) => get,
        Err(err) => panic!("the getter builds: {err:?}"),
    };
    let mut code = Code::new_in(Global);
    if let Err(err) = emit(get.verified(), &[Via::Address; 6], ISA, &mut code) {
        panic!("the getter emits: {err:?}");
    }
    place(&code, |p| libc_symbol(GETTER_IMPORTS[idx(p)]), |o| panic!("the getter names {o:?}"))
}

/// The ender emitted and placed, its three imports filled by `import`; its address.
fn placed_ender(import: impl Fn(u32) -> u64) -> u64 {
    let end = match ender(Global) {
        Ok(end) => end,
        Err(err) => panic!("the ender builds: {err:?}"),
    };
    let mut code = Code::new_in(Global);
    if let Err(err) = emit(end.verified(), &[Via::Address; 3], ISA, &mut code) {
        panic!("the ender emits: {err:?}");
    }
    place(&code, import, |o| panic!("the ender names {o:?}"))
}

/// A function of `i: i64` that switches over `places` thread-locals: case `k` takes `tls_addr`
/// of thread-local place `k` and gives `then(b, p)`.
fn by_index(places: u32, ret: Ty, then: impl Fn(&mut Builder<Global, Full>, Value) -> Value) -> Func<Global> {
    let mut b = Builder::<Global, Full>::new_in(64, Global);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(ret)]);
    b.set_signature(sig);
    let refs: Vec<_> = (0..places).map(|k| b.reference(RefKind::Tls, k)).collect();
    let entry = b.create_block(BlockKind::Normal);
    let refused = b.create_block(BlockKind::Cold);
    let blocks: Vec<_> = (0..places).map(|_| b.create_block(BlockKind::Normal)).collect();
    b.begin(entry);
    let i = b.param(Ty::I64);
    let cases: Vec<(u128, (Block, &[Value]))> =
        blocks.iter().enumerate().map(|(k, &blk)| (Cast::<usize, u128>::widen(k), (blk, &[][..]))).collect();
    b.switch(i, (refused, &[]), &cases);
    b.begin(refused);
    b.trap(0xfe10);
    for (k, &blk) in blocks.iter().enumerate() {
        b.begin(blk);
        let p = b.tls_addr(refs[k]);
        let v = then(&mut b, p);
        b.ret(&[v]);
    }
    match b.finish_checked() {
        Ok(func) => func,
        Err(err) => panic!("the switch over thread-locals builds: {err:?}"),
    }
}

/// `func` emitted and placed with the descriptor at `desc` and the getter at `getter_at`;
/// thread-local place `k` has index `k`. Its address.
fn placed_access(func: &Func<Global>, desc: u64, getter_at: u64) -> usize {
    let mut code = Code::new_in(Global);
    let verified = match blaze_lir::verify(func.view()) {
        Ok(verified) => verified,
        Err(err) => panic!("the access is LIR: {err:?}"),
    };
    if let Err(err) = emit(verified, &[], ISA, &mut code) {
        panic!("the access emits: {err:?}");
    }
    let address = place(&code, |p| panic!("the access names fixup {p}"), |o| match o {
        RelocTo::TlsDesc => desc,
        RelocTo::TlsGetter => getter_at,
        RelocTo::TlsIndex(k) => u64::from(k),
        other => panic!("the access names {other:?}"),
    });
    let Ok(address) = usize::try_from(address) else { panic!("invalid address") };
    address
}

/// A leaked descriptor of `cap` rows, its key made with `ender_at` as the destructor and its
/// root in this host's form. Its address (the rows follow the 40-byte descriptor).
#[expect(unsafe_code, reason = "register the mapped TLS destructor with pthreads")]
fn descriptor(cap: u64, ender_at: u64) -> u64 {
    let Ok(capacity) = usize::try_from(cap) else { panic!("invalid capacity") };
    let words = (DESC_BYTES + ROW_BYTES * capacity) / 8;
    let mem: &'static mut [u64] = Box::leak(vec![0u64; words].into_boxed_slice());
    let at = Cast::<usize, u64>::widen(mem.as_mut_ptr().expose_provenance());
    let mut key: PthreadKey = 0;
    // SAFETY: the ender was emitted from `ender`, a C function of one pointer parameter, placed
    // and leaked: it lives as long as the process, so the key's destructor stays callable.
    let destructor = unsafe { core::mem::transmute::<u64, Destructor>(ender_at) };
    // SAFETY: `key` is a live out-parameter.
    assert_eq!(unsafe { pthread_key_create(&mut key, Some(destructor)) }, 0);
    let key = u64::from(key);
    write(at, DESC_KEY, key);
    write(at, DESC_ROOT, root(key));
    write(at, DESC_COUNT, 0);
    write(at, DESC_CAP, cap);
    write(at, DESC_VARS, at + Cast::<usize, u64>::widen(DESC_BYTES));
    at
}

/// macOS: the key's slot, `key * 8` from `tpidrro_el0 & !7` (rule 45).
#[cfg(target_os = "macos")]
fn root(key: u64) -> u64 {
    key * 8
}

#[cfg(target_os = "linux")]
std::thread_local! {
    static ROOT: core::cell::Cell<*mut u8> = const { core::cell::Cell::new(core::ptr::null_mut()) };
}

/// Linux: this executable's own thread-local `ROOT`, at one offset from `tpidr_el0` on every
/// thread (the test binary is the executable, as the launcher is), with the flag set.
#[cfg(target_os = "linux")]
#[expect(unsafe_code, reason = "read the AArch64 thread pointer")]
fn root(_key: u64) -> u64 {
    let tp: u64;
    // SAFETY: reading `tpidr_el0` has no effect; user code may read it.
    unsafe { core::arch::asm!("mrs {}, tpidr_el0", out(reg) tp) };
    let at = ROOT.with(|c| Cast::<usize, u64>::widen(c.as_ptr().expose_provenance()));
    (at - tp) | ROOT_OWN
}

/// The 8-byte word at `desc + off`.
#[expect(unsafe_code, reason = "write a word into the allocated TLS descriptor")]
fn write(desc: u64, off: i32, value: u64) {
    let Ok(base) = usize::try_from(desc) else { panic!("invalid base") };
    let Ok(offset) = usize::try_from(off) else { panic!("invalid offset") };
    let at = base + offset;
    // SAFETY: `desc` is a leaked, 8-aligned descriptor with its rows; `off` is inside it.
    // Written by the thread that is the control thread for the test, before any access that
    // reads the word (the spawn or program order orders them).
    unsafe { with_exposed_provenance_mut::<u64>(at).write(value) }
}

/// Row `index` of the descriptor at `desc`, then `count = index + 1` (as a later placement
/// does: the row before the count).
#[expect(unsafe_code, reason = "copy the fixture row into the descriptor table")]
fn place_row(desc: u64, index: u64, row: [u8; 32]) {
    let Ok(base) = usize::try_from(desc) else { panic!("invalid base") };
    let Ok(slot) = usize::try_from(index) else { panic!("invalid slot") };
    let at = base + DESC_BYTES + slot * ROW_BYTES;
    // SAFETY: row `index` < cap is inside the leaked descriptor.
    unsafe { core::ptr::copy_nonoverlapping(row.as_ptr(), with_exposed_provenance_mut(at), ROW_BYTES) };
    write(desc, DESC_COUNT, index + 1);
}

/// `#[thread_local] static mut A: u64 = 40;` (index 0) and `static mut B: u64 = 7;` (index 1,
/// placed only after thread A touched A), `bump(i)` adding one to thread-local `i`.
///
/// Prints, among its lines:
/// "index 1 placed after thread A's first touch: A reads 7"
/// "the ender frees on round 4"
#[test]
#[expect(unsafe_code, reason = "query the host destructor limit and invoke mapped TLS code")]
fn a_thread_local_first_touched_after_another_was_placed() {
    // SAFETY: `sysconf` reads a constant of the system.
    let rounds = unsafe { sysconf(SC_THREAD_DESTRUCTOR_ITERATIONS) };
    let Ok(required) = i64::try_from(ROUNDS) else { panic!("invalid destructor round count") };
    assert!(rounds >= required, "PTHREAD_DESTRUCTOR_ITERATIONS is {rounds}, the ender frees in round {ROUNDS}");
    static INIT_A: u64 = 40;
    static INIT_B: u64 = 7;
    let getter_at = placed_getter();
    let ender_at = placed_ender(|p| match ENDER_IMPORTS[idx(p)] {
        "pthread_setspecific" => host_address::<extern "C" fn(PthreadKey, *const u8) -> i32>(counting_set),
        "free" => host_address::<extern "C" fn(*mut u8)>(counting_free),
        other => panic!("the ender names {other}"),
    });
    let desc = descriptor(2, ender_at);
    place_row(desc, 0, var_row(8, 8, Cast::<usize, u64>::widen(from_ref(&INIT_A).expose_provenance()), 8));
    let bump = by_index(2, Ty::I64, |b, p| {
        let v = b.load(Ty::I64, Flags::NONE, p, 0, MemAttrs::aligned(3));
        let one = b.iconst(Ty::I64, 1);
        let v = b.binary(Op::Add, Flags::NONE, v, one);
        b.store(Flags::NONE, v, p, 0, MemAttrs::aligned(3));
        v
    });
    let bump_at = placed_access(&bump, desc, getter_at);
    // SAFETY: `bump` is an emitted C function of one integer returning an integer; its words
    // hold the getter's and the descriptor's addresses, both leaked.
    let f = unsafe { core::mem::transmute::<usize, extern "C" fn(u64) -> u64>(bump_at) };

    let Ok(a) = std::thread::spawn(move || {
        let first = f(0);
        // A later placement: row 1 and `count = 2`, while thread A's table holds index 0 only.
        place_row(desc, 1, var_row(8, 8, Cast::<usize, u64>::widen(from_ref(&INIT_B).expose_provenance()), 8));
        let b_first = f(1);
        println!("index 1 placed after thread A's first touch: A reads {}", b_first - 1);
        (first, b_first, f(0), f(1))
    })
    .join() else { panic!("thread A") };
    assert_eq!(a, (41, 8, 42, 9), "A counts each thread-local from its own copy, B from 7");
    let Ok(b) = std::thread::spawn(move || (f(0), f(1))).join() else { panic!("thread B") };
    assert_eq!(b, (41, 8), "thread B: its own copies, from 40 and 7");
    assert_eq!((INIT_A, INIT_B), (40, 7), "the initial bytes are never written");

    // Thread C alone: its exit runs the ender through four rounds.
    ENDER_SETS.store(0, Ordering::SeqCst);
    FREES.store(0, Ordering::SeqCst);
    SETS_AT_FIRST_FREE.store(u64::MAX, Ordering::SeqCst);
    let Ok(c) = std::thread::spawn(move || (f(0), f(1))).join() else { panic!("thread C") };
    assert_eq!(c, (41, 8));
    let sets = SETS_AT_FIRST_FREE.load(Ordering::SeqCst);
    assert_eq!(sets, ROUNDS - 1, "re-armed in rounds 1 to 3, nothing freed before round 4");
    assert_eq!(FREES.load(Ordering::SeqCst), 3, "round 4 frees both copies and the table");
    assert_eq!(ENDER_SETS.load(Ordering::SeqCst), ROUNDS - 1, "no re-arming in round 4");
    println!("the ender frees on round {}", sets + 1);
}

/// One step of a case: a thread-local placed (its row written and the count raised, as a lazily
/// placed record does), or thread-local `index` touched.
#[derive(Clone, Copy, Debug)]
enum Step {
    Place { size: u64, align: u64, init_len: u64 },
    Touch(u64),
}

const PROPERTY_CAP: u64 = 64;

/// The steps of one case, drawn from the tape: at most 64 placements (four tables' growth: 16,
/// 32, 64 slots), touches of placed indices only.
fn steps(tape: &Tape) -> Vec<Step> {
    let mut count = 0u64;
    let mut out = Vec::new();
    for _ in 0..tape.below(96, "steps") {
        let place = count == 0 || (count < PROPERTY_CAP && tape.bool("place"));
        if place {
            let size = tape.int_in(1u64..=48, "size");
            let align = 1u64 << tape.below(7, "align log2");
            let init_len = tape.below(size + 1, "init_len");
            out.push(Step::Place { size, align, init_len });
            count += 1;
        } else {
            out.push(Step::Touch(tape.below(count, "touch")));
        }
    }
    out
}

/// The initial byte `j` of thread-local `index`, and the mark a touch writes.
fn init_byte(index: u64, j: u64) -> u8 {
    Cast::<u64, u8>::truncate(index * 31 + j * 7 + 1)
}
fn mark_byte(index: u64) -> u8 {
    let Ok(index) = u8::try_from(index) else { panic!("invalid index") };
    0xa5 ^ index
}

/// Runs `steps` on a fresh thread through `touch` (the emitted switch giving each index's copy)
/// and checks the oracle: a first touch gives an aligned copy holding the row's initial bytes
/// then zeros, disjoint from every other copy; a later touch gives the same address, holding
/// what the thread wrote.
#[expect(unsafe_code, reason = "inspect the live thread-local storage returned by the fixture")]
fn run_case(steps: &[Step], desc: u64, touch: extern "C" fn(u64) -> u64) -> Result<(), Broke> {
    write(desc, DESC_COUNT, 0);
    let steps = steps.to_vec();
    std::thread::spawn(move || {
        // Per index: (address, size) once touched; the rows' sizes.
        let mut seen: Vec<Option<(u64, u64)>> = Vec::new();
        let mut rows: Vec<(u64, u64, u64)> = Vec::new();
        for step in steps {
            match step {
                Step::Place { size, align, init_len } => {
                    let index = Cast::<usize, u64>::widen(rows.len());
                    let init: Vec<u8> = (0..init_len).map(|j| init_byte(index, j)).collect();
                    let init = Box::leak(init.into_boxed_slice());
                    let init_at = Cast::<usize, u64>::widen(init.as_ptr().expose_provenance());
                    place_row(desc, index, var_row(size, align, init_at, init_len));
                    rows.push((size, align, init_len));
                    seen.push(None);
                }
                Step::Touch(index) => {
                    let Ok(slot) = usize::try_from(index) else { panic!("invalid slot") };
                    let (size, align, init_len) = rows[slot];
                    let p = touch(index);
                    let Ok(address) = usize::try_from(p) else { panic!("invalid address") };
                    let ptr = with_exposed_provenance_mut::<u8>(address);
                    let Ok(len) = usize::try_from(size) else { panic!("invalid copy length") };
                    // SAFETY: the getter's copy is at least `size` bytes, alive until the
                    // thread's ender frees it in round 4.
                    let bytes = unsafe { core::slice::from_raw_parts_mut(ptr, len) };
                    match seen[slot] {
                        None => {
                            if p % align != 0 {
                                return Err(Broke::Oracle(format!("index {index}: copy {p:#x} not {align}-aligned")));
                            }
                            for (j, &byte) in bytes.iter().enumerate() {
                                let j = Cast::<usize, u64>::widen(j);
                                let want = if j < init_len { init_byte(index, j) } else { 0 };
                                if byte != want {
                                    return Err(Broke::Oracle(format!(
                                        "index {index}: first touch byte {j} is {byte}, the row gives {want}"
                                    )));
                                }
                            }
                            for (other, s) in seen.iter().enumerate() {
                                if let Some((q, qs)) = *s {
                                    if p < q + qs && q < p + size {
                                        return Err(Broke::Oracle(format!("index {index}'s copy overlaps index {other}'s")));
                                    }
                                }
                            }
                            bytes.fill(mark_byte(index));
                            seen[slot] = Some((p, size));
                        }
                        Some((q, _)) => {
                            if p != q {
                                return Err(Broke::Oracle(format!(
                                    "index {index}: the copy moved from {q:#x} to {p:#x} (a write would be lost)"
                                )));
                            }
                            if let Some(j) = bytes.iter().position(|&b| b != mark_byte(index)) {
                                return Err(Broke::Oracle(format!("index {index}: byte {j} lost the thread's write")));
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    })
    .join()
    .map_err(|_| Broke::Harness("the case's thread panicked".to_owned()))?
}

/// The planted bug: D2's getter, but growth makes a NEW zeroed table without the old slots, so a
/// thread's earlier copies are forgotten once an index past the table is touched.
#[expect(unsafe_code, reason = "exercise the planted TLS getter with raw descriptor and pthread storage")]
extern "C" fn planted_getter(desc: *const u8, index: u64, root_at: *mut *mut u8) -> *mut u8 {
    let desc = Cast::<usize, u64>::widen(desc.expose_provenance());
    // SAFETY (each read below): `desc` is the test's leaked descriptor, its words and rows set
    // by the case before the touch.
    let word = |at: u64| {
        let Ok(at) = usize::try_from(at) else { panic!("invalid word address") };
        unsafe { with_exposed_provenance::<u64>(at).read() }
    };
    let field = |offset: i32| {
        let Ok(offset) = u64::try_from(offset) else { panic!("invalid offset") };
        word(desc + offset)
    };
    let Ok(key) = PthreadKey::try_from(field(DESC_KEY)) else { panic!("invalid key") };
    // SAFETY: the key was created by the test.
    let mut t = unsafe { pthread_getspecific(key) };
    let len = if t.is_null() { 0 } else { word(Cast::<usize, u64>::widen(t.expose_provenance())) };
    if index >= len {
        let n = (index + 1).max(2 * len).max(16);
        let Ok(slots) = usize::try_from(n) else { panic!("invalid slot count") };
        // SAFETY: a plain zeroed allocation of the header and `n` slots.
        t = unsafe { calloc(1, 32 + 8 * slots) };
        assert!(!t.is_null());
        // SAFETY: the header's four words are inside the allocation.
        unsafe {
            let h = t.cast::<u64>();
            h.write(n);
            h.add(2).write(desc);
            h.add(3).write(Cast::<usize, u64>::widen(root_at.expose_provenance()));
        }
        // SAFETY: as above.
        assert_eq!(unsafe { pthread_setspecific(key, t) }, 0);
        if field(DESC_ROOT) & ROOT_OWN != 0 {
            // SAFETY: the Linux root, this thread's `ROOT`.
            unsafe { root_at.write(t) };
        }
    }
    let Ok(slot_index) = usize::try_from(index) else { panic!("invalid slot index") };
    // SAFETY: slot `index` < `len` is inside the table.
    let slot = unsafe { t.add(32).cast::<*mut u8>().add(slot_index) };
    // SAFETY: as above.
    let mut p = unsafe { slot.read() };
    if p.is_null() {
        let row = field(DESC_VARS) + index * Cast::<usize, u64>::widen(ROW_BYTES);
        let (size, align, init, init_len) = (word(row), word(row + 8).max(16), word(row + 16), word(row + 24));
        let rounded = (size.max(1) + align - 1) & !(align - 1);
        let Ok(init) = usize::try_from(init) else { panic!("invalid initializer address") };
        let init = with_exposed_provenance::<u8>(init);
        let Ok(init_len) = usize::try_from(init_len) else { panic!("invalid initializer length") };
        let Ok(size) = usize::try_from(size) else { panic!("invalid size") };
        let Ok(align) = usize::try_from(align) else { panic!("invalid alignment") };
        let Ok(rounded) = usize::try_from(rounded) else { panic!("invalid rounded size") };
        // SAFETY: `align` is a power of two at least 16, `rounded` a multiple of it; the row's
        // initial bytes are `init_len` long and `init_len <= size`.
        unsafe {
            p = aligned_alloc(align, rounded);
            assert!(!p.is_null());
            memcpy(p, init, init_len);
            memset(p.add(init_len), 0, size - init_len);
            slot.write(p);
        }
    }
    p
}

/// The search's world: one descriptor and one `touch` placed against `getter_at`.
#[expect(unsafe_code, reason = "convert the mapped entry to the fixture ABI")]
fn world(getter_at: u64) -> (u64, extern "C" fn(u64) -> u64) {
    let ender_at = placed_ender(|p| libc_symbol(ENDER_IMPORTS[idx(p)]));
    let desc = descriptor(PROPERTY_CAP, ender_at);
    let Ok(cap) = u32::try_from(PROPERTY_CAP) else { panic!("invalid property capacity") };
    let touch = by_index(cap, Ty::PTR, |_, p| p);
    let at = placed_access(&touch, desc, getter_at);
    // SAFETY: `touch` is an emitted C function of one integer returning a pointer (as an
    // integer); its words hold the getter's and the descriptor's addresses, both leaked.
    (desc, unsafe { core::mem::transmute::<usize, extern "C" fn(u64) -> u64>(at) })
}

/// Placements and touches in any order on one thread: every copy starts from its row, stays at
/// one address and keeps the thread's writes across the table's growth (16, 32, 64 slots). The
/// same search over the planted getter (growth forgets the old slots) must fail: the oracle has
/// teeth.
///
/// Prints nothing; passes as `test tls::index_tests::copies_stay_put_across_growth ... ok`.
#[test]
fn copies_stay_put_across_growth() {
    let (desc, touch) = world(placed_getter());
    blaze_sim::check(Config::cases(200), |tape| run_case(&steps(tape), desc, touch));

    let (desc, touch) = world(host_address::<extern "C" fn(*const u8, u64, *mut *mut u8) -> *mut u8>(planted_getter));
    let verdict = blaze_sim::search(Config::cases(400), |tape| run_case(&steps(tape), desc, touch));
    assert!(
        matches!(&verdict, blaze_sim::Verdict::Failed(failed) if failed.failure.origin == blaze_sim::Origin::Oracle),
        "the planted getter (growth forgets the old slots) was not caught"
    );
}
