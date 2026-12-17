//! 10-Second Escalating Pre-Flight Runtime Miscompile Gate (`canary_ladder`).
//!
//! Compiles and **executes** a strictly escalating ladder of small Rust programs in-process via
//! `blaze-ladder` (zero `blaze-cli` rebuild or 45-minute link) so runtime miscompiles fail in
//! seconds before any heavy self-host build:
//!
//! - **Rung 0 — Primitives, Heap & Statics (< 1s):** checked/wrapping/saturating arithmetic,
//!   wide pointers (`&[u8]`, `&str`, `&dyn Trait` vtables/size/align/ptr_eq), `Box`/`Vec`/`String`,
//!   `Def::Static` interior mutability (`AtomicUsize`/`Mutex`/`RwLock` borrowed directly without
//!   stack-temp copies — Wave K catch), `OnceLock`, `thread_local!`, and `Drop` order (including
//!   `[NonCopy; 0]`, `DropStep::Untouched` conditional init, and partial struct moves).
//! - **Rung 1 — Closures, Iterators, `pin!` (`super let`) & Control Flow (< 2s):**
//!   match-ergonomics closures & `fn` pointers over `&&(Tracked, usize)` (Wave M double-free catch),
//!   extending and non-extending `core::pin::pin!` / `super let` under heavy stack clobbering
//!   (Wave O catch), `core::array::IntoIterator` + `ExactSizeIterator::len` + `struct_expr` behind
//!   `Self::IntoIter` type alias (Wave K/O catches), >64-variant flat `Pat::Or` with guards and
//!   `Pat::Wild`, `std::panic::catch_unwind` (normal + unwind-boundary), and `std::thread::spawn`
//!   + `join`.
//! - **Rung 2 — `std::process::Command`, `env::var`, Generic `build.rs` Patterns & File I/O (< 3s):**
//!   generic `K: AsRef<OsStr>` callee over `&str` / `OsString` / `&Path` (Wave N catch), real OS
//!   `std::process::Command` spawn via `pin!` / `posix_spawn_file_actions` (Wave O `SIGABRT` catch),
//!   temp-file `std::fs` read/write/remove, `HashMap` + `BTreeMap`, `Result` + `?` propagation,
//!   compound `AssignOp` RHS-before-LHS evaluation order, and 200k-depth `become` `TailCall`.
//! - **Rung 3 — Blaze 2040 Edition Runtime Canaries (< 3s):** `edition = "blaze-2026.11"` with
//!   zero `#![blaze::...]` boilerplate: inferred `.{ host: "ix.dev" }` + inline field defaults,
//!   `.Variant` inferred enum construction & matching, `A | B` -> `A | B | C` structural union
//!   injection/widening/matching, `#[repr(packed)]` `u4`/`i5`/`u3` bit-packed struct round-trip,
//!   and compile-time DFA `re".*\.tar\.gz"` vs `re".*\.gz"` matching.
//!
//! Run: `blaze test -p blaze-ladder --test canary_ladder`
//! (Use `-- --test-threads=1` to enforce strict Rung 0 -> 1 -> 2 -> 3 execution order.)

#![cfg(all(target_arch = "aarch64", any(target_os = "macos", target_os = "linux")))]

#[path = "support/assertions.rs"]
pub mod assertions;
use assertions::must_ok;

use std::sync::{Mutex, OnceLock, mpsc};

use blaze_ladder::crates::library::Library;
use blaze_ladder::crates::{DirShelf, Inputs, Toolchain, UserCrate};
use blaze_ladder::program_texts::ProgramTexts;
use blaze_ladder::refusal::SourceFile;
use blaze_ladder::run::{NewFront, OverflowChecks, Panic, RunError, build_over, run, run_built};

/// Outcome of compiling and executing a `std` canary program on the shared in-process JIT worker.
#[derive(Debug)]
enum StdOutcome {
    Status(u8),
    UnwindRaised(String),
    Err(String),
}

struct StdJob {
    source: &'static str,
    overflow: OverflowChecks,
    reply: mpsc::Sender<StdOutcome>,
}

fn kept<T: 'static>(value: T) -> &'static T {
    Box::leak(Box::new(value))
}

/// Opens the installed toolchain and solves `core`/`alloc`/`std` names ONCE for edition 2024.
fn solve_std_library() -> Result<&'static Library<'static>, String> {
    let shelf = match std::env::var(blaze_paths::env_vars::BLAZE_HOME) {
        Ok(blaze_home) if !blaze_home.is_empty() => {
            format!("{blaze_home}/{}", blaze_paths::home::names::TOOLCHAIN)
        }
        Ok(_) | Err(_) => {
            let home = std::env::var(blaze_paths::env_vars::HOME)
                .map_err(|e| format!("HOME is not set: {e}"))?;
            format!("{home}/{}", blaze_paths::home::TOOLCHAIN)
        }
    };
    let tc: &'static Toolchain = kept(
        Toolchain::open(&mut DirShelf::new(shelf.clone()))
            .map_err(|e| format!("opening toolchain at {shelf}: {e}"))?,
    );
    let stand_in = [SourceFile { path: "src/main.rs", text: "fn main() {}\n" }];
    let new = NewFront {
        package: "canary",
        edition: "2024",
        shelf: None,
        overflow: OverflowChecks::On,
    };
    let texts: &'static ProgramTexts = kept(
        ProgramTexts::new(&stand_in, "src/main.rs", new, tc, Panic::Unwind)
            .map_err(|e| format!("stand-in program texts: {e}"))?,
    );
    let user: &'static UserCrate<'static> = kept(texts.user());
    let inputs: &'static Inputs<'static> = kept(
        Inputs::new(user, tc).map_err(|e| format!("toolchain inputs: {e}"))?,
    );
    let crates = kept(inputs.crates());
    let frame: &'static blaze_mem::Frame = kept(
        blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer)
            .map_err(|e| format!("library frame: {e}"))?,
    );
    let bump = frame.alloc(blaze_own::Erased::new(frame)).bump();
    let library = Library::solve(inputs, crates, bump)
        .map_err(|e| format!("solving std library: {e}"))?;
    Ok(kept(library))
}

/// Compiles crate 0 over the pre-solved `std` library and runs its exported C `main` in-process.
fn run_over_std(
    library: &'static Library<'static>,
    source: &'static str,
    overflow: OverflowChecks,
) -> StdOutcome {
    let files = [SourceFile { path: "src/main.rs", text: source }];
    let new = NewFront {
        package: "canary",
        edition: "2024",
        shelf: None,
        overflow,
    };
    let texts = match ProgramTexts::new(&files, "src/main.rs", new, library.toolchain(), Panic::Unwind) {
        Ok(t) => kept(t),
        Err(e) => return StdOutcome::Err(format!("program texts: {e}")),
    };
    let user: &'static UserCrate<'static> = kept(texts.user());
    let inputs: &'static Inputs<'static> = kept(library.inputs_for(user));
    let crates = inputs.crates();
    let names = match library.names(inputs, &crates) {
        Ok(n) => n,
        Err(e) => return StdOutcome::Err(format!("names: {e}")),
    };
    let built = match build_over(&names, &files, texts, blaze_own::Alloc::global()) {
        Ok(b) => b,
        Err(e) => return StdOutcome::Err(format!("build: {e}")),
    };
    match run_built(built, None, blaze_own::testing::heap().shared()) {
        Ok(status) => StdOutcome::Status(status),
        Err(RunError::UnwindRaised { function }) => StdOutcome::UnwindRaised(format!("{function}")),
        Err(e) => StdOutcome::Err(format!("run: {e}")),
    }
}

/// Runs a `std` canary (`#![no_main]` with exported `extern "C" fn main() -> i32`) on a single
/// dedicated worker thread so `std` name resolution runs once and `trap::Watch` never races.
fn run_std(overflow: OverflowChecks, source: &'static str) -> StdOutcome {
    static SENDER: OnceLock<Mutex<mpsc::Sender<StdJob>>> = OnceLock::new();
    let tx = SENDER.get_or_init(|| {
        let (tx, rx) = mpsc::channel::<StdJob>();
        must_ok(std::thread::Builder::new()
            .name("canary-ladder-std".to_owned())
            .stack_size(16 * 1024 * 1024)
            .spawn(move || {
                let library = solve_std_library();
                while let Ok(job) = rx.recv() {
                    let outcome = match &library {
                        Ok(lib) => run_over_std(*lib, job.source, job.overflow),
                        Err(err) => StdOutcome::Err(err.clone()),
                    };
                    drop(job.reply.send(outcome));
                }
            }), "spawn canary-ladder std worker thread");
        Mutex::new(tx)
    });
    let (reply_tx, reply_rx) = mpsc::channel();
    let sender = must_ok(tx.lock(), "canary-ladder std worker mutex");
    must_ok(sender.send(StdJob { source, overflow, reply: reply_tx }), "send job to canary-ladder std worker");
    drop(sender);
    must_ok(reply_rx.recv(), "receive verdict from canary-ladder std worker")
}

fn assert_std_pass(rung: &str, source: &'static str) {
    match run_std(OverflowChecks::On, source) {
        StdOutcome::Status(0) => {}
        StdOutcome::Status(code) => {
            panic!("{rung} failed runtime assertion #{code} (expected exit status 0)");
        }
        StdOutcome::UnwindRaised(fn_name) => {
            panic!("{rung} unexpectedly raised panic/unwind in `{fn_name}`");
        }
        StdOutcome::Err(err) => {
            panic!("{rung} failed to build or run: {err}");
        }
    }
}

/// Compiles and executes a `#![no_core]` canary in-process with zero toolchain load (< 200ms).
fn run_no_core(edition: &str, overflow: OverflowChecks, head: &str, body: &str) -> Result<u8, String> {
    let text = [head, body].concat();
    let files = [SourceFile { path: "src/main.rs", text: &text }];
    let new = NewFront { package: "canary", edition, shelf: None, overflow };
    run(&files, "src/main.rs", None, new, blaze_own::testing::heap().shared())
        .map_err(|e| format!("{e}").replace('\n', " "))
}

// =============================================================================
// Rung 0 — Primitives, Heap & Statics (< 1s)
// =============================================================================

const RUNG_0_SRC: &str = r#"#![no_main]

use std::cell::{Cell, RefCell};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Mutex, OnceLock, RwLock};

trait Score {
    fn score(&self) -> u64;
}

struct Small(u8);
impl Score for Small {
    fn score(&self) -> u64 {
        u64::from(self.0) * 3
    }
}

struct Big {
    a: u64,
    b: u64,
}
impl Score for Big {
    fn score(&self) -> u64 {
        self.a + self.b
    }
}

static BOX_DROPS: AtomicUsize = AtomicUsize::new(0);

struct CountedScore(u64);
impl Score for CountedScore {
    fn score(&self) -> u64 {
        self.0
    }
}
impl Drop for CountedScore {
    fn drop(&mut self) {
        BOX_DROPS.fetch_add(1, Ordering::SeqCst);
    }
}

#[inline(never)]
fn sum_dyn(items: &[&dyn Score]) -> u64 {
    let mut total = 0u64;
    for item in items {
        total += item.score();
    }
    total
}

// Wave K catch: Def::Static interior mutability MUST borrow the static place directly via
// `data_addr`, NEVER copy the static to a stack temporary.
static STATIC_COUNTER: AtomicUsize = AtomicUsize::new(10);
static STATIC_MUTEX: Mutex<u32> = Mutex::new(100);
static STATIC_RW: RwLock<u32> = RwLock::new(7);
static ONCE_STR: OnceLock<String> = OnceLock::new();

#[inline(never)]
fn read_static_counter() -> (usize, usize) {
    (
        STATIC_COUNTER.load(Ordering::SeqCst),
        (&STATIC_COUNTER as *const AtomicUsize) as usize,
    )
}

#[inline(never)]
fn read_static_mutex() -> u32 {
    *STATIC_MUTEX.lock().unwrap()
}

thread_local! {
    static TLS_NUM: Cell<u32> = const { Cell::new(3) };
    static TLS_VEC: RefCell<Vec<u32>> = RefCell::new(Vec::new());
}

#[inline(never)]
fn bump_tls(v: u32) -> u32 {
    TLS_NUM.with(|c| {
        let next = c.get() + v;
        c.set(next);
        next
    })
}

static DROP_LOG: AtomicUsize = AtomicUsize::new(0);

struct DropOrder(usize);
impl Drop for DropOrder {
    fn drop(&mut self) {
        let prev = DROP_LOG.load(Ordering::SeqCst);
        DROP_LOG.store(prev * 10 + self.0, Ordering::SeqCst);
    }
}

struct Pair {
    a: DropOrder,
    b: DropOrder,
}

// SAFETY: exported C entry point for this isolated in-process JIT canary.
#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    // 1. Checked, wrapping, saturating, and overflowing arithmetic.
    if u32::MAX.checked_add(1).is_some() {
        return 1;
    }
    if 0u32.checked_sub(1).is_some() {
        return 2;
    }
    if 100u32.checked_mul(200) != Some(20_000) {
        return 3;
    }
    if i32::MIN.wrapping_neg() != i32::MIN {
        return 4;
    }
    if 200u8.saturating_add(100) != 255 {
        return 5;
    }
    if 250u8.overflowing_add(10) != (4, true) {
        return 6;
    }

    // 2. Wide pointers: &[u8], &str, and &dyn Trait vtables / size / align / ptr_eq.
    let bytes = [1u8, 2, 3, 4, 5];
    let slice: &[u8] = &bytes[1..4];
    if slice.len() != 3 || slice != &[2u8, 3, 4] {
        return 7;
    }
    let text = "hello blaze!";
    let sub: &str = &text[6..11];
    if sub.len() != 5 || sub != "blaze" || sub.as_bytes()[0] != b'b' {
        return 8;
    }
    let small = Small(7);
    let big = Big { a: 100, b: 23 };
    let r_small: &dyn Score = &small;
    let r_big: &dyn Score = &big;
    if sum_dyn(&[r_small, r_big]) != 144 {
        return 9;
    }
    if std::mem::size_of_val(r_small) != 1 || std::mem::size_of_val(r_big) != 16 {
        return 10;
    }
    if std::mem::align_of_val(r_small) != 1 || std::mem::align_of_val(r_big) != 8 {
        return 11;
    }
    if !std::ptr::eq(r_small, r_small)
        || !std::ptr::addr_eq(r_small, &small)
        || std::ptr::addr_eq(r_small, r_big)
    {
        return 12;
    }

    // 3. Heap types: Box<T>, Box<dyn Trait>, Vec<T>, String.
    let mut boxed = Box::new(40u64);
    *boxed += 2;
    if *boxed != 42 {
        return 13;
    }
    {
        let dyn_box: Box<dyn Score> = Box::new(CountedScore(77));
        if dyn_box.score() != 77 || BOX_DROPS.load(Ordering::SeqCst) != 0 {
            return 14;
        }
    }
    if BOX_DROPS.load(Ordering::SeqCst) != 1 {
        return 15;
    }
    let mut vec = Vec::with_capacity(2);
    for x in [50i32, 10, 40, 20, 30] {
        vec.push(x);
    }
    vec.sort();
    let drained: Vec<i32> = vec.drain(1..3).collect();
    if drained != [20, 30] || vec.as_slice() != [10, 40, 50] {
        return 16;
    }
    let mut s = String::from("blaze");
    s.push('-');
    s.push_str("2040");
    let formatted = format!("{s}:{}", vec.len());
    if formatted.as_str() != "blaze-2040:3" {
        return 17;
    }

    // 4. Wave K catch: Def::Static interior mutability via direct static place borrow.
    let prev = STATIC_COUNTER.fetch_add(5, Ordering::SeqCst);
    let (loaded, remote_addr) = read_static_counter();
    let local_addr = (&STATIC_COUNTER as *const AtomicUsize) as usize;
    if prev != 10 || loaded != 15 || local_addr != remote_addr {
        return 18;
    }
    {
        let mut g = STATIC_MUTEX.lock().unwrap();
        *g += 23;
    }
    if read_static_mutex() != 123 {
        return 19;
    }
    {
        let r1 = STATIC_RW.read().unwrap();
        let r2 = STATIC_RW.read().unwrap();
        if *r1 != 7 || *r2 != 7 {
            return 20;
        }
    }
    *STATIC_RW.write().unwrap() = 49;
    if *STATIC_RW.read().unwrap() != 49 {
        return 21;
    }

    // 5. OnceLock & thread_local!.
    if ONCE_STR.get().is_some() {
        return 22;
    }
    let mut init_calls = 0usize;
    let first = ONCE_STR.get_or_init(|| {
        init_calls += 1;
        String::from("blaze-once")
    });
    let second = ONCE_STR.get_or_init(|| {
        init_calls += 1;
        String::from("never")
    });
    if first != "blaze-once" || second != "blaze-once" || init_calls != 1 {
        return 23;
    }
    if bump_tls(4) != 7 || bump_tls(5) != 12 {
        return 24;
    }
    TLS_VEC.with_borrow_mut(|v| {
        v.push(11);
        v.push(22);
    });
    if !TLS_VEC.with_borrow(|v| v.as_slice() == [11, 22]) {
        return 25;
    }

    // 6. Drop order, [NonCopy; 0], DropStep::Untouched, and partial struct moves.
    {
        let _a = DropOrder(1);
        let _b = DropOrder(2);
        let _c = DropOrder(3);
    }
    if DROP_LOG.load(Ordering::SeqCst) != 321 {
        return 26;
    }
    let empty: [DropOrder; 0] = [];
    drop(empty);
    if DROP_LOG.load(Ordering::SeqCst) != 321 {
        return 27;
    }
    {
        let untouched: DropOrder;
        if std::hint::black_box(false) {
            untouched = DropOrder(9);
            std::hint::black_box(&untouched);
        }
    }
    if DROP_LOG.load(Ordering::SeqCst) != 321 {
        return 28;
    }
    {
        let touched: DropOrder;
        if std::hint::black_box(true) {
            touched = DropOrder(8);
            std::hint::black_box(&touched);
        }
    }
    if DROP_LOG.load(Ordering::SeqCst) != 3218 {
        return 29;
    }
    {
        let p = Pair { a: DropOrder(4), b: DropOrder(5) };
        let moved_a = p.a;
        drop(moved_a);
        if DROP_LOG.load(Ordering::SeqCst) != 32184 {
            return 30;
        }
    }
    if DROP_LOG.load(Ordering::SeqCst) != 321845 {
        return 31;
    }

    0
}
"#;

#[test]
fn rung_0_primitives_heap_and_statics() {
    assert_std_pass("Rung 0 (primitives, heap & statics)", RUNG_0_SRC);
}

// =============================================================================
// Rung 1 — Closures, Iterators, `pin!` (`super let`) & Control Flow (< 2s)
// =============================================================================

const RUNG_1_SRC: &str = r#"#![no_main]

use std::pin::Pin;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;

// Wave M catch: match-ergonomics closure & fn pointer over `&&(TrackedStr, usize)` must NEVER
// drop the borrowed element on closure return (zero double-free!).
static WAVE_M_DROPS: AtomicUsize = AtomicUsize::new(0);

struct TrackedStr(String);
impl Drop for TrackedStr {
    fn drop(&mut self) {
        WAVE_M_DROPS.fetch_add(1, Ordering::SeqCst);
    }
}

#[inline(never)]
fn apply_pair_fn(f: fn(&(TrackedStr, usize)) -> usize, items: &[(TrackedStr, usize)]) -> usize {
    let mut acc = 0usize;
    for pair in items {
        acc += f(pair);
    }
    acc
}

// Wave O catch: `super let` / `pin!` lifetime extension under heavy stack-frame clobbering,
// plus non-extending `consume_pin(pin!(...))` dropping cleanly at `;`.
static PIN_DROPS: AtomicUsize = AtomicUsize::new(0);

struct PinnedState {
    magic: u64,
    tag: u64,
    words: [u64; 4],
}

impl Drop for PinnedState {
    fn drop(&mut self) {
        PIN_DROPS.fetch_add(1, Ordering::SeqCst);
    }
}

#[inline(never)]
fn clobber_stack(seed: u64) -> u64 {
    let mut trash = [0xDEAD_BEEF_DEAD_BEEFu64; 64];
    let mut acc = seed;
    for slot in trash.iter_mut() {
        *slot ^= acc;
        acc = acc.wrapping_mul(6364136223846793005).wrapping_add(1);
    }
    trash[0] ^ trash[63]
}

#[inline(never)]
fn consume_pin(p: Pin<&mut PinnedState>) -> u64 {
    p.magic ^ p.tag ^ p.words[3]
}

// Wave K/O catches: `core::array::IntoIterator` + `ExactSizeIterator::len` + `struct_expr`
// behind an unnormalized `Self::IntoIter` type alias.
static ARR_DROPS: AtomicUsize = AtomicUsize::new(0);

struct Elem(u32);
impl Drop for Elem {
    fn drop(&mut self) {
        ARR_DROPS.fetch_add(1, Ordering::SeqCst);
    }
}

struct RangeBox {
    start: u32,
    end: u32,
}

struct RangeBoxIter {
    cur: u32,
    end: u32,
}

impl Iterator for RangeBoxIter {
    type Item = u32;
    fn next(&mut self) -> Option<u32> {
        if self.cur < self.end {
            let v = self.cur;
            self.cur += 1;
            Some(v)
        } else {
            None
        }
    }
}

impl IntoIterator for RangeBox {
    type Item = u32;
    type IntoIter = RangeBoxIter;
    fn into_iter(self) -> Self::IntoIter {
        Self::IntoIter { cur: self.start, end: self.end }
    }
}

// Wave K catch: >64-variant flat `Pat::Or`, guards, and `Pat::Wild`.
#[inline(never)]
fn classify_70(x: u32, allow: bool) -> u32 {
    match x {
        0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9
        | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19
        | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29
        | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39
        | 40 | 41 | 42 | 43 | 44 | 45 | 46 | 47 | 48 | 49
        | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57 | 58 | 59
        | 60 | 61 | 62 | 63 | 64 | 65 | 66 | 67 | 68 | 69
            if allow =>
        {
            x + 100
        }
        69 => 200,
        _ => 300,
    }
}

static THREAD_ACC: AtomicUsize = AtomicUsize::new(0);

// SAFETY: exported C entry point for this isolated in-process JIT canary.
#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    // 1. Wave M catch: match-ergonomics closure over `&&(TrackedStr, usize)` + `fn` coercion.
    let pairs = vec![
        (TrackedStr(String::from("alpha")), 10usize),
        (TrackedStr(String::from("beta")), 20usize),
        (TrackedStr(String::from("gamma")), 30usize),
    ];
    let long_hits = pairs.iter().filter(|(s, n)| s.0.len() >= 5 && *n >= 10).count();
    let starts_a = pairs.iter().filter(|(s, _)| s.0.as_bytes()[0] == b'a').count();
    let pair_fn: fn(&(TrackedStr, usize)) -> usize = |(s, n)| s.0.len() + *n;
    let fn_total = apply_pair_fn(pair_fn, &pairs);
    if long_hits != 2 || starts_a != 1 || fn_total != 74 {
        return 1;
    }
    if WAVE_M_DROPS.load(Ordering::SeqCst) != 0 {
        return 2;
    }
    drop(pairs);
    if WAVE_M_DROPS.load(Ordering::SeqCst) != 3 {
        return 3;
    }

    // 2. Wave O catch: extending `pin!` (`super let`) survives stack clobbering, and drops once.
    {
        let mut p = std::pin::pin!(PinnedState {
            magic: 0x1122_3344_5566_7788,
            tag: 42,
            words: [1, 2, 3, 4],
        });
        if PIN_DROPS.load(Ordering::SeqCst) != 0 {
            return 4;
        }
        let _ = std::hint::black_box(clobber_stack(0xCAFE));
        let mut local_trash = [0xDEAD_BEEF_DEAD_BEEFu64; 64];
        std::hint::black_box(&mut local_trash);
        if p.magic != 0x1122_3344_5566_7788 || p.tag != 42 || p.words != [1, 2, 3, 4] {
            return 5;
        }
        p.as_mut().get_mut().tag = 99;
        let _ = std::hint::black_box(clobber_stack(0xBEEF));
        if p.tag != 99 || PIN_DROPS.load(Ordering::SeqCst) != 0 {
            return 6;
        }
    }
    if PIN_DROPS.load(Ordering::SeqCst) != 1 {
        return 7;
    }

    // Non-extending `consume_pin(pin!(...))` MUST drop cleanly at `;`.
    let before = PIN_DROPS.load(Ordering::SeqCst);
    let pin_val = consume_pin(std::pin::pin!(PinnedState {
        magic: 0xABCD,
        tag: 0x00FF,
        words: [9, 8, 7, 6],
    }));
    let after = PIN_DROPS.load(Ordering::SeqCst);
    if pin_val != (0xABCD ^ 0x00FF ^ 6) {
        return 8;
    }
    if after != before + 1 {
        return 9;
    }

    // 3. Wave K/O catches: `core::array::IntoIterator` + `ExactSizeIterator::len` + `Self::IntoIter`.
    let mut it = [Elem(10), Elem(20), Elem(30), Elem(40)].into_iter();
    if it.len() != 4 {
        return 10;
    }
    let mut order = Vec::new();
    let mut expected_len = 4usize;
    while let Some(el) = it.next() {
        expected_len -= 1;
        if it.len() != expected_len {
            return 11;
        }
        order.push(el.0);
    }
    if order.as_slice() != [10, 20, 30, 40] || ARR_DROPS.load(Ordering::SeqCst) != 4 {
        return 12;
    }
    {
        let mut partial = [Elem(1), Elem(2), Elem(3), Elem(4)].into_iter();
        let first = partial.next().unwrap();
        if first.0 != 1 || partial.len() != 3 {
            return 13;
        }
    }
    if ARR_DROPS.load(Ordering::SeqCst) != 8 {
        return 14;
    }
    let alias_sum: u32 = RangeBox { start: 1, end: 6 }.into_iter().sum();
    if alias_sum != 15 {
        return 15;
    }

    // 4. Multi-arm match (>64-variant flat Pat::Or, guards, Pat::Wild).
    if classify_70(69, true) != 169
        || classify_70(69, false) != 200
        || classify_70(0, true) != 100
        || classify_70(70, true) != 300
    {
        return 16;
    }

    // 5. `std::panic::catch_unwind` (non-panicking path) + `std::thread::spawn` + `join`.
    match std::panic::catch_unwind(|| 21u32 + 21u32) {
        Ok(42) => {}
        _ => return 17,
    }
    let h1 = thread::spawn(|| {
        THREAD_ACC.fetch_add(10, Ordering::SeqCst);
        11u32
    });
    let h2 = thread::spawn(|| {
        THREAD_ACC.fetch_add(20, Ordering::SeqCst);
        31u32
    });
    let sum = h1.join().unwrap() + h2.join().unwrap();
    if sum != 42 || THREAD_ACC.load(Ordering::SeqCst) != 30 {
        return 18;
    }

    0
}
"#;

#[test]
fn rung_1_closures_pin_iterators_control_flow() {
    assert_std_pass("Rung 1 (closures, pin!, iterators & control flow)", RUNG_1_SRC);
}

/// Verifies that a panicking closure inside `std::panic::catch_unwind` compiles and cleanly
/// reaches the in-process D91 unwind stub (`UnwindRaised`) or catches cleanly without crashing.
#[test]
fn rung_1_catch_unwind_panic_reaches_unwind_boundary() {
    const SRC: &str = r#"#![no_main]

// SAFETY: exported C entry point for this isolated in-process JIT canary.
#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    let caught = std::panic::catch_unwind(|| {
        panic!("canary unwind boundary");
    });
    if caught.is_err() { 0 } else { 1 }
}
"#;
    match run_std(OverflowChecks::On, SRC) {
        StdOutcome::UnwindRaised(_) | StdOutcome::Status(0) => {}
        other => panic!("Rung 1 catch_unwind boundary failed: {other:?}"),
    }
}

// =============================================================================
// Rung 2 — `std::process::Command`, `env::var`, Generic `build.rs` Patterns & File I/O (< 3s)
// =============================================================================

const RUNG_2_SRC: &str = r#"#![no_main]

use std::collections::{BTreeMap, HashMap};
use std::ffi::{OsStr, OsString};
use std::fs::OpenOptions;
use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};
use std::time::{SystemTime, UNIX_EPOCH};

// Wave N catch: generic `AsRef<OsStr>` callee + `std::env::var`.
#[inline(never)]
fn my_var<K: AsRef<OsStr>>(k: K) -> Result<String, std::env::VarError> {
    std::env::var(k.as_ref())
}

#[inline(never)]
fn os_len<K: AsRef<OsStr>>(k: K) -> usize {
    k.as_ref().len()
}

#[derive(Debug, PartialEq, Eq)]
enum RawErr {
    Negative(i32),
}

#[derive(Debug, PartialEq, Eq)]
enum PipeErr {
    FromRaw(RawErr),
    TooBig,
}

impl From<RawErr> for PipeErr {
    fn from(e: RawErr) -> Self {
        PipeErr::FromRaw(e)
    }
}

fn check_non_neg(v: i32) -> Result<i32, RawErr> {
    if v < 0 {
        Err(RawErr::Negative(v))
    } else {
        Ok(v)
    }
}

fn run_pipeline(v: i32) -> Result<i32, PipeErr> {
    let n = check_non_neg(v)?;
    let doubled = n.checked_mul(2).ok_or(PipeErr::TooBig)?;
    if doubled > 100 {
        return Err(PipeErr::TooBig);
    }
    Ok(doubled)
}

// SAFETY: exported C entry point for this isolated in-process JIT canary.
#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    // 1. Wave N catch: generic `K: AsRef<OsStr>` called with `&str`, `OsString`, and `&Path`.
    let from_str = match my_var("PATH") {
        Ok(v) if !v.is_empty() => v,
        _ => return 1,
    };
    let from_os = match my_var(OsString::from("PATH")) {
        Ok(v) => v,
        Err(_) => return 2,
    };
    let from_path = match my_var(Path::new("PATH")) {
        Ok(v) => v,
        Err(_) => return 3,
    };
    if from_str != from_os || from_str != from_path {
        return 4;
    }
    if my_var("BLAZE_CANARY_LADDER_UNSET_99999").is_ok() {
        return 5;
    }
    if os_len("PATH") != 4 || os_len(OsString::from("hello")) != 5 {
        return 6;
    }

    // 2. Wave O catch: `std::process::Command` real OS spawn (`pin!` + `posix_spawn_file_actions`).
    let out = match Command::new("/bin/echo").arg("blaze-canary").output() {
        Ok(out) => out,
        Err(_) => return 7,
    };
    if !out.status.success() || out.stdout.as_slice() != b"blaze-canary\n" {
        return 8;
    }
    let status = match Command::new("/bin/echo")
        .arg("quiet")
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
    {
        Ok(st) => st,
        Err(_) => return 9,
    };
    if !status.success() {
        return 10;
    }

    // 3. File I/O round-trip in temp dir (exclusive create + verified cleanup).
    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0u128, |d| d.as_nanos());
    let path = std::env::temp_dir().join(format!(
        "blaze_canary_r2_{}_{}.txt",
        std::process::id(),
        nonce
    ));
    let mut file = match OpenOptions::new().write(true).create_new(true).open(&path) {
        Ok(f) => f,
        Err(_) => return 11,
    };
    if file.write_all(b"blaze-rung-2-ok\n").is_err() {
        drop(file);
        let _ = std::fs::remove_file(&path);
        return 11;
    }
    drop(file);
    let read_back = match std::fs::read_to_string(&path) {
        Ok(s) => s,
        Err(_) => {
            let _ = std::fs::remove_file(&path);
            return 12;
        }
    };
    if std::fs::remove_file(&path).is_err() {
        return 13;
    }
    if read_back != "blaze-rung-2-ok\n" {
        return 13;
    }

    // 4. HashMap & BTreeMap.
    let mut map: HashMap<String, u32> = HashMap::new();
    for i in 0u32..12 {
        map.insert(format!("k{i}"), i * 10);
    }
    *map.entry(String::from("k5")).or_insert(0) += 7;
    let removed = map.remove("k0");
    let sum: u32 = map.values().copied().sum();
    // 10*(1+..+11) + 7 = 660 + 7 = 667
    if removed != Some(0) || map.len() != 11 || sum != 667 {
        return 14;
    }
    let mut tree: BTreeMap<u32, &'static str> = BTreeMap::new();
    tree.insert(30, "thirty");
    tree.insert(10, "ten");
    tree.insert(40, "forty");
    tree.insert(20, "twenty");
    let keys: Vec<u32> = tree.keys().copied().collect();
    if keys.as_slice() != [10, 20, 30, 40] || tree.get(&20) != Some(&"twenty") {
        return 15;
    }

    // 5. Result + `?` propagation + `AssignOp` RHS-before-LHS evaluation order.
    if run_pipeline(42) != Ok(84) {
        return 16;
    }
    if run_pipeline(-5) != Err(PipeErr::FromRaw(RawErr::Negative(-5))) {
        return 17;
    }
    if run_pipeline(60) != Err(PipeErr::TooBig) {
        return 18;
    }
    let mut slots = [10i32, 20, 30];
    let mut idx = 0usize;
    slots[idx] += {
        idx += 1;
        5
    };
    if slots != [10, 25, 30] || idx != 1 {
        return 19;
    }

    0
}
"#;

#[test]
fn rung_2_command_env_maps_io_and_assign_op() {
    assert_std_pass("Rung 2 (Command, env::var, maps, I/O & AssignOp)", RUNG_2_SRC);
}

/// Rung 2 tail-call canary: 200,000 mutual `become` tail calls with 256-byte local stack pads
/// (~51 MB naive stack > 8 MB OS limit) proving O(1)-stack `TailCall` emission.
#[test]
fn rung_2_tail_call_become_constant_stack() {
    const HEAD: &str = r#"#![feature(no_core, lang_items)]
#![no_core]
#![no_main]

#[lang = "sized"]
trait Sized {}

#[lang = "copy"]
trait Copy {}
impl Copy for u32 {}

#[lang = "panic_bounds_check"]
fn panic_bounds_check(_index: usize, _len: usize) -> ! {
    loop {}
}
"#;
    const BODY: &str = r#"
fn step_a(n: u32, acc: u32) -> u32 {
    let mut pad: [u32; 64] = [0; 64];
    pad[0] = n;
    pad[63] = acc;
    if pad[0] == 0 {
        return pad[63];
    }
    become step_b(pad[0] - 1, pad[63] + 1);
}

fn step_b(n: u32, acc: u32) -> u32 {
    let mut pad: [u32; 64] = [0; 64];
    pad[0] = n;
    pad[63] = acc;
    if pad[0] == 0 {
        return pad[63];
    }
    become step_a(pad[0] - 1, pad[63] + 2);
}

// SAFETY: exported C entry point for this isolated in-process JIT canary.
#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    let res = step_a(200_000, 0);
    if res == 300_000 { 42 } else { 1 }
}
"#;
    let got = run_no_core("2024", OverflowChecks::Off, HEAD, BODY);
    assert_eq!(got, Ok(42), "Rung 2 become TailCall canary failed: {got:?}");
}

// =============================================================================
// Rung 3 — Blaze 2040 Edition Runtime Canaries (`edition = "blaze-2026.11"`, < 3s)
// =============================================================================

/// Minimal `#![no_core]` prelude with ZERO `#![blaze::...]` attributes — verifying that
/// `edition = "blaze-2026.11"` turns on every Blaze 2040 feature by default.
const BLAZE_2040_HEAD: &str = r#"#![feature(no_core, lang_items)]
#![no_core]
#![no_main]

#[lang = "sized"]
trait Sized {}

#[lang = "panic_bounds_check"]
fn panic_bounds_check(_index: usize, _len: usize) -> ! {
    loop {}
}

#[lang = "copy"]
trait Copy {}

impl Copy for usize {}
impl Copy for u32 {}
impl Copy for i32 {}
impl Copy for u16 {}
impl Copy for u8 {}
impl Copy for bool {}

#[repr(C)]
struct Words {
    data: usize,
    len: usize,
}

impl Copy for Words {}

union Wide {
    s: &'static str,
    words: Words,
}

fn str_len(s: &'static str) -> u32 {
    // SAFETY: `&str` is a two-word `(data, len)` wide pointer matching `Words`.
    unsafe { Wide { s }.words.len as u32 }
}
"#;

#[test]
fn rung_3_blaze_2040_inferred_record_and_inline_defaults() {
    const BODY: &str = r#"
pub struct ConnectOpts {
    pub host: &'static str,
    pub port: u16 = 443,
    pub tls: bool = true,
}

fn connect(o: ConnectOpts) -> u32 {
    str_len(o.host) + o.port as u32 + o.tls as u32
}

// SAFETY: exported C entry point for this isolated in-process JIT canary.
#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    let a = connect(.{ host: "ix.dev" });
    let b = connect(ConnectOpts { host: "ix.dev" });
    let c = connect(ConnectOpts { host: "ix.dev", port: 8443 });
    if a == 450 && b == 450 && c == 8450 { 42 } else { 1 }
}
"#;
    let got = run_no_core("blaze-2026.11", OverflowChecks::Off, BLAZE_2040_HEAD, BODY);
    assert_eq!(got, Ok(42), "Rung 3 inferred record + defaults canary failed: {got:?}");
}

#[test]
fn rung_3_blaze_2040_inferred_enum_variants() {
    const BODY: &str = r#"
enum EmitMode {
    Jit,
    Bundle(u32),
    Standalone { strip: bool, level: u32 },
}

fn score(mode: EmitMode) -> u32 {
    match mode {
        .Jit => 1,
        .Bundle(n) => n + 3,
        .Standalone { strip, level } => if strip { level * 10 } else { level },
    }
}

// SAFETY: exported C entry point for this isolated in-process JIT canary.
#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    let a = score(.Jit);
    let b = score(.Bundle(17));
    let c = score(.Standalone { strip: true, level: 3 });
    let d: EmitMode = .Standalone { strip: false, level: 4 };
    (a + b + c + score(d)) as i32
}
"#;
    // 1 + 20 + 30 + 4 = 55
    let got = run_no_core("blaze-2026.11", OverflowChecks::Off, BLAZE_2040_HEAD, BODY);
    assert_eq!(got, Ok(55), "Rung 3 inferred `.Variant` enum canary failed: {got:?}");
}

#[test]
fn rung_3_blaze_2040_structural_union_inject_widen_and_match() {
    const BODY: &str = r#"
struct ErrA(u32);
struct ErrB(u32);
struct ErrC(u32);

fn make_ab(which: u32) -> ErrA | ErrB {
    if which == 0 {
        ErrA(11)
    } else {
        ErrB(22)
    }
}

fn widen_abc(which: u32) -> ErrA | ErrB | ErrC {
    if which == 2 {
        ErrC(33)
    } else {
        make_ab(which)
    }
}

fn handle(x: ErrA | ErrB | ErrC) -> u32 {
    match x {
        a: ErrA => a.0 + 1,
        rest => match rest {
            b: ErrB => b.0 + 2,
            c => c.0 + 3,
        },
    }
}

// SAFETY: exported C entry point for this isolated in-process JIT canary.
#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    let total = handle(widen_abc(0)) + handle(widen_abc(1)) + handle(widen_abc(2));
    // 12 + 24 + 36 = 72
    total as i32
}
"#;
    let got = run_no_core("blaze-2026.11", OverflowChecks::Off, BLAZE_2040_HEAD, BODY);
    assert_eq!(got, Ok(72), "Rung 3 structural union canary failed: {got:?}");
}

#[test]
fn rung_3_blaze_2040_bit_packed_u4_i5_round_trip() {
    const BODY: &str = r#"
impl Copy for u4 {}
impl Copy for i5 {}
impl Copy for u3 {}

#[repr(packed)]
struct Packet {
    ver: u4,
    flags: u4,
    delta: i5,
    tag: u3,
}

impl Copy for Packet {}

fn check_packet(p: Packet) -> i32 {
    (p.ver as i32) * 10 + (p.flags as i32) + (p.delta as i32) + (p.tag as i32)
}

// SAFETY: exported C entry point for this isolated in-process JIT canary.
#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    let mut pkt = Packet { ver: 13u4, flags: 5u4, delta: -7i5, tag: 6u3 };
    let first = check_packet(pkt);
    // 130 + 5 - 7 + 6 = 134
    pkt.delta = -3i5;
    pkt.flags = 2u4;
    let second = check_packet(pkt);
    // 130 + 2 - 3 + 6 = 135
    if first == 134 && second == 135 { 42 } else { 1 }
}
"#;
    let got = run_no_core("blaze-2026.11", OverflowChecks::Off, BLAZE_2040_HEAD, BODY);
    assert_eq!(got, Ok(42), "Rung 3 bit-packed u4/i5 canary failed: {got:?}");
}

#[test]
fn rung_3_blaze_2040_regex_match_specificity() {
    const BODY: &str = r#"
fn route(path: &'static str) -> u32 {
    match path {
        re".*\.tar\.gz" => 10,
        re".*\.gz" => 20,
        _ => 30,
    }
}

// SAFETY: exported C entry point for this isolated in-process JIT canary.
#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    let a = route("release.tar.gz");
    let b = route("notes.gz");
    let c = route("README.md");
    let d = route("release.tar.gz.sha256");
    if a == 10 && b == 20 && c == 30 && d == 30 { 90 } else { 1 }
}
"#;
    let got = run_no_core("blaze-2026.11", OverflowChecks::Off, BLAZE_2040_HEAD, BODY);
    assert_eq!(got, Ok(90), "Rung 3 compile-time DFA regex match canary failed: {got:?}");
}
