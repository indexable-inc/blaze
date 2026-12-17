//! A real project's names: `names <workspace dir> <fetch store folder> [--threads 1,18]
//! [--roots a,b] [--examples N] [--crates]`.
//!
//! Reads the workspace's `Cargo.lock` and its members' manifests from the checkout, every other
//! package's manifest and files from its record in blaze-fetch's store folder
//! (`records/<key>`), the toolchain from the shelf (`$HOME/.blaze/toolchain`, the pinned id);
//! makes the unit graph, then [`blaze_world::world`], then resolves every crate's names with
//! `resolve_crates` once per thread count. `--roots` keeps only the named packages' libraries
//! and what they depend on (a subset closed under dependencies).
//!
//! Prints, per crate (`--crates`) and in total: modules, imports, unresolved imports, macro
//! paths, unresolved macro paths, and its time (from its first file read to the next crate's:
//! crates are resolved one after another); the unresolved by cause with a count and one place
//! each; the time of each stage; the lines read; the peak footprint.

#[cfg(not(all(target_pointer_width = "64", any(target_os = "macos", target_os = "linux"))))]
fn main() -> Result<(), &'static str> {
    Err("names requires 64-bit macOS or Linux for proc macros and footprint measurements")
}

#[cfg(all(target_pointer_width = "64", any(target_os = "macos", target_os = "linux")))]
fn main() -> blaze_proc_macro::bstd::entry::Exit {
    host::run()
}

#[cfg(all(target_pointer_width = "64", any(target_os = "macos", target_os = "linux")))]
mod host {
use std::collections::BTreeMap;
use std::path::{Path as FsPath, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};

/// `--d116-decide`: each crate's cells decided again on demand and compared (D116).
static D116_DECIDE: AtomicBool = AtomicBool::new(false);
use std::time::{Duration, Instant};

use blaze_build_script::guarded::GuardedVec;
use blaze_fetch::{PackView, SourceId};
use blaze_manifest::layout::{Entry, Layout, Need, Pass as LayoutPass};
use blaze_manifest::lock::{Lock, LockId, LockSource};
use blaze_own::blaze_int::idx;
use blaze_own::{Alloc, Bump};
use blaze_scope::resolve::{CrateInput, CrateNames, SourceTexts};
use blaze_scope::task::Loc;
use blaze_surface::{BuiltinDerive, CallShape, Path, PathKind, ScopeError};
use blaze_toolchain::Shelf;
use blaze_unit_graph::{Ask, CfgAtom, Package, Pass, Records, Resolution, Resolver, Scratch, StoreSources, TargetDesc, UnitGraph, UnitId, UnitKind};
use blaze_world::{Checkout, Fetched, Script, World};

type N = &'static str;

#[track_caller]
fn must_ok<T, E: std::fmt::Debug>(result: Result<T, E>, context: &str) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("{context}: {error:?}"),
    }
}

#[track_caller]
fn must_some<T>(value: Option<T>, context: &str) -> T {
    match value {
        Some(value) => value,
        None => panic!("{context}"),
    }
}

fn count64(value: usize) -> u64 {
    must_ok(u64::try_from(value), "counter exceeds u64")
}

fn nanos(elapsed: Duration) -> u64 {
    must_ok(u64::try_from(elapsed.as_nanos()), "elapsed time exceeds u64 nanoseconds")
}

/// Round once for display by converting each 32-bit half exactly.
fn metric(value: u64) -> f64 {
    let [a, b, c, d, e, f, g, h] = value.to_le_bytes();
    let lo = u32::from_le_bytes([a, b, c, d]);
    let hi = u32::from_le_bytes([e, f, g, h]);
    f64::from(hi) * 4_294_967_296.0 + f64::from(lo)
}

fn slot<T: Eq>(all: &[T], value: T) -> usize {
    must_some(all.iter().position(|item| *item == value), "missing profiling counter")
}

/// The one allocator of the run: the global heap's, named at the program's top.
fn g() -> Alloc<'static> {
    Alloc::global()
}

// ---------------------------------------------------------------------------------------------
// `--owners`: the heap's bytes by owner. Each owner allocates from its own malloc zone (macOS's
// `malloc_create_zone`, a public libmalloc call), chosen by the worker thread's current owner;
// free finds the block's zone. Reallocation charges the new block to the current owner. The
// zones' `size_in_use` and `max_size_in_use` are exact, with no header or counter per block.
// Without `--owners` no zone is made and every block comes from the system's default zone.

mod owners {
    #[cfg(target_os = "macos")]
    use std::alloc::{GlobalAlloc, Layout};
    use std::cell::Cell;
    #[cfg(target_os = "macos")]
    use std::ffi::c_void;
    #[cfg(target_os = "macos")]
    use std::sync::atomic::{AtomicPtr, Ordering};

    /// Why `--owners` stops on other hosts: the zones are libmalloc's.
    #[cfg(not(target_os = "macos"))]
    const NEEDS_MACOS: &str = "--owners needs macOS: it counts the heap by libmalloc zone (malloc_create_zone)";

    /// The owners, by index: 0 is everything not tagged (the world, the graph, the counting).
    pub const NAMES: [&str; 5] = ["untagged (world, graph, counts, results' shells)", "a crate's own solve (its tables, expansions, its records)", "decoded dependency scopes (shared for the run)", "proc-macro runs (the runtime, produced tokens)", "source texts read to the heap"];
    pub const SOLVE: u8 = 1;
    pub const DECODED: u8 = 2;
    pub const PROC: u8 = 3;
    pub const SOURCE: u8 = 4;

    #[repr(C)]
    #[derive(Default)]
    #[cfg_attr(not(target_os = "macos"), expect(dead_code, reason = "made only by libmalloc's malloc_zone_statistics, on macOS"))]
    pub struct Stats {
        pub blocks_in_use: u32,
        pub size_in_use: usize,
        pub max_size_in_use: usize,
        pub size_allocated: usize,
    }

    #[cfg(target_os = "macos")]
    // SAFETY: Darwin malloc_zone_t is opaque. Stats has malloc_statistics_t field order and widths.
    unsafe extern "C" {
        fn malloc_create_zone(start_size: usize, flags: u32) -> *mut c_void;
        fn malloc_zone_malloc(zone: *mut c_void, size: usize) -> *mut c_void;
        fn malloc_zone_memalign(zone: *mut c_void, alignment: usize, size: usize) -> *mut c_void;
        fn free(ptr: *mut c_void);
        fn malloc_zone_statistics(zone: *mut c_void, stats: *mut Stats);
        fn malloc_default_zone() -> *mut c_void;
    }

    #[cfg(target_os = "macos")]
    static ZONES: [AtomicPtr<c_void>; 5] = [const { AtomicPtr::new(std::ptr::null_mut()) }; 5];

    thread_local! {
        static OWNER: Cell<u8> = const { Cell::new(0) };
    }

    /// Makes the zones (owner 0 keeps the default zone): before any owner is set.
    #[cfg(target_os = "macos")]
    pub fn enable() {
        for zone in &ZONES[1..] {
            // SAFETY: `malloc_create_zone` takes a size hint and flags (0, 0) and returns a new zone.
            let created = unsafe { malloc_create_zone(0, 0) };
            assert!(!created.is_null(), "libmalloc could not create an owner zone");
            zone.store(created, Ordering::Release);
        }
    }

    #[cfg(not(target_os = "macos"))]
    pub fn enable() {
        panic!("{NEEDS_MACOS}")
    }

    /// Sets this thread's owner, giving back the one before.
    pub fn set(owner: u8) -> u8 {
        assert!(usize::from(owner) < NAMES.len(), "invalid heap owner");
        OWNER.with(|o| o.replace(owner))
    }

    /// This thread's owner: what a thread it spawns for the same work takes.
    pub fn get() -> u8 {
        OWNER.with(Cell::get)
    }

    /// Each owner's statistics: `None` for one without its zone.
    #[cfg(not(target_os = "macos"))]
    pub fn stats() -> [Option<Stats>; 5] {
        panic!("{NEEDS_MACOS}")
    }

    /// Each owner's statistics: `None` for one without its zone.
    #[cfg(target_os = "macos")]
    pub fn stats() -> [Option<Stats>; 5] {
        let mut out = [None, None, None, None, None];
        for (at, zone) in ZONES.iter().enumerate() {
            // Owner 0's zone is the default one, read only once the others exist.
            let z = match at {
                // SAFETY: `malloc_default_zone` takes nothing and returns the process's zone.
                0 if !ZONES[1].load(Ordering::Acquire).is_null() => unsafe { malloc_default_zone() },
                _ => zone.load(Ordering::Acquire),
            };
            if !z.is_null() {
                let mut s = Stats::default();
                // SAFETY: `z` is the live default zone or one we never destroy; `s` is a `malloc_statistics_t`.
                unsafe { malloc_zone_statistics(z, &mut s) };
                out[at] = Some(s);
            }
        }
        out
    }

    #[cfg(target_os = "macos")]
    pub struct ByOwner;

    #[cfg(target_os = "macos")]
    // SAFETY: all zones live until exit. Darwin free dispatches by pointer.
    // GlobalAlloc's default realloc preserves over-alignment on growth and shrink.
    unsafe impl GlobalAlloc for ByOwner {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            let owner = OWNER.try_with(Cell::get).unwrap_or(0);
            let mut zone = ZONES[usize::from(owner)].load(Ordering::Acquire);
            if zone.is_null() {
                // SAFETY: no arguments. The default zone lives for the process.
                zone = unsafe { malloc_default_zone() };
            }
            if zone.is_null() {
                return std::ptr::null_mut();
            }
            // SAFETY: the zone is live, the layout nonempty. Darwin malloc gives
            // 16-byte alignment. Larger layout alignments are powers of two.
            unsafe {
                if layout.align() <= 16 {
                    malloc_zone_malloc(zone, layout.size()).cast()
                } else {
                    malloc_zone_memalign(zone, layout.align(), layout.size()).cast()
                }
            }
        }

        unsafe fn dealloc(&self, ptr: *mut u8, _layout: Layout) {
            // SAFETY: the caller returns a live block from a registered zone above.
            unsafe { free(ptr.cast()) }
        }
    }
}

#[cfg(target_os = "macos")]
#[global_allocator]
static BY_OWNER: owners::ByOwner = owners::ByOwner;

const MAC_CFG: &[(&str, Option<&str>)] = &[
    ("panic", Some("unwind")),
    ("target_abi", Some("")),
    ("target_arch", Some("aarch64")),
    ("target_endian", Some("little")),
    ("target_env", Some("")),
    ("target_family", Some("unix")),
    ("target_feature", Some("aes")),
    ("target_feature", Some("crc")),
    ("target_feature", Some("dit")),
    ("target_feature", Some("dotprod")),
    ("target_feature", Some("dpb")),
    ("target_feature", Some("dpb2")),
    ("target_feature", Some("fcma")),
    ("target_feature", Some("fhm")),
    ("target_feature", Some("flagm")),
    ("target_feature", Some("fp16")),
    ("target_feature", Some("frintts")),
    ("target_feature", Some("jsconv")),
    ("target_feature", Some("lor")),
    ("target_feature", Some("lse")),
    ("target_feature", Some("neon")),
    ("target_feature", Some("paca")),
    ("target_feature", Some("pacg")),
    ("target_feature", Some("pan")),
    ("target_feature", Some("pmuv3")),
    ("target_feature", Some("ras")),
    ("target_feature", Some("rcpc")),
    ("target_feature", Some("rcpc2")),
    ("target_feature", Some("rdm")),
    ("target_feature", Some("sb")),
    ("target_feature", Some("sha2")),
    ("target_feature", Some("sha3")),
    ("target_feature", Some("ssbs")),
    ("target_feature", Some("vh")),
    ("target_has_atomic", Some("128")),
    ("target_has_atomic", Some("16")),
    ("target_has_atomic", Some("32")),
    ("target_has_atomic", Some("64")),
    ("target_has_atomic", Some("8")),
    ("target_has_atomic", Some("ptr")),
    ("target_os", Some("macos")),
    ("target_pointer_width", Some("64")),
    ("target_vendor", Some("apple")),
    ("unix", None),
];

fn mac() -> TargetDesc<'static> {
    let cfg = MAC_CFG.iter().map(|(name, value)| match value {
        Some(v) => CfgAtom::pair(name, v, g()),
        None => CfgAtom::flag(name, g()),
    });
    TargetDesc::new("aarch64-apple-darwin", cfg, g())
}

fn layout(anchor: &FsPath) -> blaze_manifest::layout::Units<'static> {
    let mut reader = Layout::new("", g()).unwrap_or_else(|e| panic!("{e}"));
    for _ in 0..64 {
        let needs = match reader.pass() {
            Ok(LayoutPass::Done(units)) => return units,
            Ok(LayoutPass::Need(needs)) => needs,
            Err(e) => panic!("workspace layout: {e}"),
        };
        for need in needs.iter() {
            match need {
                Need::Manifest(path) => {
                    let text = match std::fs::read_to_string(anchor.join(path.as_str())) {
                        Ok(text) => Some(text),
                        Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
                        Err(e) => panic!("reading manifest {}: {e}", path.as_str()),
                    };
                    reader.manifest(path, text.as_deref()).unwrap_or_else(|e| panic!("{}: {e}", path.as_str()));
                }
                Need::Listing(dir) => {
                    let listed = match std::fs::read_dir(anchor.join(dir.as_str())) {
                        Ok(listed) => {
                            let mut entries = Vec::new();
                            for entry in listed {
                                let entry = entry.unwrap_or_else(|e| panic!("listing {}: {e}", dir.as_str()));
                                let kind = entry.file_type().unwrap_or_else(|e| panic!("stat {}: {e}", entry.path().display()));
                                entries.push((entry.file_name().to_string_lossy().into_owned(), kind.is_dir()));
                            }
                            entries.sort();
                            Some(entries)
                        }
                        Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
                        Err(e) => panic!("listing {}: {e}", dir.as_str()),
                    };
                    let entries: Option<Vec<Entry<'_>>> = listed.as_ref().map(|l| l.iter().map(|(name, is_dir)| Entry { name, is_dir: *is_dir }).collect());
                    reader.listing(dir, entries.as_deref());
                }
            }
        }
    }
    panic!("no layout after 64 passes")
}

/// Keep an immutable snapshot even if another process overwrites the file in place.
fn snapshot(path: &FsPath) -> std::io::Result<&'static [u8]> {
    let bytes = std::fs::read(path)?;
    Ok(blaze_scope::resolve::aligned_ref(Vec::leak(bytes), blaze_own::testing::bump()))
}

/// The process's `rusage_info_v4` (libproc's `proc_pid_rusage`, flavor 4) as 64-bit words.
#[cfg(target_os = "macos")]
fn rusage_info() -> [u64; 40] {
    // SAFETY: Darwin passes pid and flavor as ints and the output buffer by address.
    unsafe extern "C" {
        fn proc_pid_rusage(pid: i32, flavor: i32, buffer: *mut *mut std::ffi::c_void) -> i32;
    }
    let mut info = [0u64; 40];
    let pid = must_ok(i32::try_from(std::process::id()), "Darwin pid_t fits i32");
    // SAFETY: flavor 4 writes one rusage_info_v4 into this larger, u64-aligned buffer.
    let ok = unsafe { proc_pid_rusage(pid, 4, info.as_mut_ptr().cast()) };
    if ok != 0 {
        panic!("proc_pid_rusage of this process: {}", std::io::Error::last_os_error());
    }
    info
}

/// The lifetime peak `phys_footprint` (`rusage_info_v4`'s `ri_lifetime_max_phys_footprint`).
#[cfg(target_os = "macos")]
fn max_footprint() -> u64 {
    rusage_info()[2 + 28]
}

/// The footprint now (`rusage_info_v4`'s `ri_phys_footprint`, the eighth field after the uuid).
#[cfg(target_os = "macos")]
fn now_footprint() -> u64 {
    rusage_info()[2 + 7]
}

/// The lifetime peak resident set, in bytes: `getrusage(RUSAGE_SELF)`'s `ru_maxrss`, which
/// Linux counts in kibibytes (as `blaze_core::process` reads a child's).
#[cfg(target_os = "linux")]
fn max_footprint() -> u64 {
    /// `struct rusage` on 64-bit Linux: two 16-byte `timeval`s, then fourteen `long`s,
    /// `ru_maxrss` first.
    #[repr(C)]
    struct Rusage {
        _times: [i64; 4],
        maxrss: i64,
        _rest: [i64; 13],
    }
    // SAFETY: Linux LP64 uses int for who and the repr(C) layout above for the output.
    unsafe extern "C" {
        fn getrusage(who: i32, usage: *mut Rusage) -> i32;
    }
    let mut usage = Rusage { _times: [0; 4], maxrss: 0, _rest: [0; 13] };
    // SAFETY: `Rusage` has `struct rusage`'s layout; `RUSAGE_SELF` is 0. The call writes it
    // and does not keep it.
    if unsafe { getrusage(0, &mut usage) } != 0 {
        panic!("getrusage of this process: {}", std::io::Error::last_os_error());
    }
    let kib = must_ok(u64::try_from(usage.maxrss), "negative maximum RSS");
    must_some(kib.checked_mul(1024), "maximum RSS exceeds u64 bytes")
}

/// The resident set now, in bytes: `/proc/self/status`'s `VmRSS`, in kibibytes.
#[cfg(target_os = "linux")]
fn now_footprint() -> u64 {
    let status = std::fs::read_to_string("/proc/self/status").unwrap_or_else(|e| panic!("/proc/self/status: {e}"));
    let line = status.lines().find_map(|l| l.strip_prefix("VmRSS:")).unwrap_or_else(|| panic!("/proc/self/status has no VmRSS line"));
    let amount = line.trim().strip_suffix("kB").unwrap_or_else(|| panic!("VmRSS missing kB unit: {line:?}"));
    let kib = amount.trim().parse::<u64>().unwrap_or_else(|e| panic!("invalid VmRSS {line:?}: {e}"));
    must_some(kib.checked_mul(1024), "RSS exceeds u64 bytes")
}

/// blaze-fetch's store folder: one file a record, `records/<hex of the key>`.
struct Folder {
    records: PathBuf,
}

impl Records<'static> for Folder {
    fn record(&mut self, source: &SourceId<'_>) -> Option<&'static [u8]> {
        let path = self.records.join(blaze_hex::Hex(&source.key().0).to_string());
        match snapshot(&path) {
            Ok(bytes) => Some(bytes),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
            Err(e) => panic!("{}: {e}", path.display()),
        }
    }
}

/// The installed toolchain's files.
struct DirShelf(String);

impl Shelf for DirShelf {
    type Error = std::io::Error;
    type Bytes = &'static [u8];
    fn at(&self) -> blaze_toolchain::shelf::ShelfAt {
        blaze_toolchain::shelf::ShelfAt::Home
    }
    fn size(&mut self, name: &str) -> Result<Option<u64>, std::io::Error> {
        match std::fs::metadata(format!("{}/{name}", self.0)) {
            Ok(m) => Ok(Some(m.len())),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
            Err(e) => Err(e),
        }
    }
    fn read(&mut self, name: &str, size: u64) -> Result<&'static [u8], std::io::Error> {
        use std::io::Read;
        let mut bytes = Vec::new();
        std::fs::File::open(format!("{}/{name}", self.0))?.take(size).read_to_end(&mut bytes)?;
        Ok(blaze_scope::resolve::aligned_ref(Vec::leak(bytes), blaze_own::testing::bump()))
    }
}

// ---------------------------------------------------------------------------------------------
// Threads.

fn par_map<T: Send>(threads: usize, n: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
    let next = AtomicUsize::new(0);
    let (f, next) = (&f, &next);
    // `--owners`: the spawned threads do the caller's work, so they allocate as its owner.
    let owner = owners::get();
    let parts: Vec<Vec<(usize, T)>> = std::thread::scope(|scope| {
        let handles: Vec<_> = (0..threads.min(n.max(1)))
            .map(|_| {
                scope.spawn(move || {
                    owners::set(owner);
                    let mut mine = Vec::new();
                    loop {
                        let at = next.fetch_add(1, Ordering::Relaxed);
                        if at >= n {
                            break;
                        }
                        mine.push((at, f(at)));
                    }
                    mine
                })
            })
            .collect();
        handles.into_iter().map(|it| match it.join() {
            Ok(part) => part,
            Err(payload) => std::panic::resume_unwind(payload),
        }).collect()
    });
    let mut all: Vec<Option<T>> = (0..n).map(|_| None).collect();
    for part in parts {
        for (at, value) in part {
            all[at] = Some(value);
        }
    }
    all.into_iter().map(|it| must_some(it, "every index is taken once")).collect()
}

struct Threads(usize);

/// The stages of the solves, timed (`Par::stage`): each thread's time since its last mark goes
/// to the stage that mark named. The time of a try that ended in a `Need` (a `Try` mark after
/// a `Try` with no `Done` between) is also summed apart: that solve was thrown away. The
/// footprint's growth between marks goes to the stage too (a fill with its expansions is one
/// stretch): it says where bytes went only when one thread solves.
mod stages {
    use super::{metric, must_ok, nanos, slot};
    use std::cell::Cell;
    use std::sync::atomic::{AtomicI64, AtomicU64, Ordering};
    use std::time::Instant;

    use blaze_scope::task::Stage;

    const N: usize = Stage::ALL.len();
    pub static NS: [AtomicU64; N] = [const { AtomicU64::new(0) }; N];
    pub static BYTES: [AtomicI64; N] = [const { AtomicI64::new(0) }; N];
    pub static MARKS: [AtomicU64; N] = [const { AtomicU64::new(0) }; N];
    pub static THROWN_NS: AtomicU64 = AtomicU64::new(0);
    pub static THROWN_TRIES: AtomicU64 = AtomicU64::new(0);

    thread_local! {
        /// The stage this thread is in and since when; the footprint at its last sample; the
        /// ns of the try in progress (`None`: no try is open).
        static AT: Cell<Option<(Stage, Instant)>> = const { Cell::new(None) };
        static FOOT: Cell<u64> = const { Cell::new(0) };
        static TRY: Cell<Option<u64>> = const { Cell::new(None) };
    }

    pub fn mark(stage: Stage) {
        let now = Instant::now();
        let before = AT.replace(Some((stage, now)));
        MARKS[slot(&Stage::ALL, stage)].fetch_add(1, Ordering::Relaxed);
        let mut spent = 0;
        if let Some((prev, since)) = before.filter(|(stage, _)| *stage != Stage::Done) {
            spent = nanos(now.duration_since(since));
            let at = slot(&Stage::ALL, prev);
            NS[at].fetch_add(spent, Ordering::Relaxed);
            let in_fill = stage == Stage::Expand || (stage == Stage::Solve && prev == Stage::Expand);
            if !in_fill {
                let foot = super::now_footprint();
                BYTES[at].fetch_add(must_ok(i64::try_from(foot), "footprint exceeds i64") - must_ok(i64::try_from(FOOT.get()), "footprint exceeds i64"), Ordering::Relaxed);
                FOOT.set(foot);
            }
        } else {
            FOOT.set(super::now_footprint());
        }
        match stage {
            Stage::Try => {
                if let Some(thrown) = TRY.replace(Some(0)) {
                    THROWN_NS.fetch_add(thrown + spent, Ordering::Relaxed);
                    THROWN_TRIES.fetch_add(1, Ordering::Relaxed);
                }
            }
            Stage::Done => TRY.set(None),
            Stage::Files | Stage::Lower | Stage::Decls | Stage::Solve | Stage::Expand | Stage::Publish
            | Stage::Write | Stage::ReadList | Stage::NamesRecord | Stage::ItemsRecord | Stage::ExpansionsRecord | Stage::Decode => {
                if let Some(t) = TRY.get() {
                    TRY.set(Some(t + spent));
                }
            }
        }
    }

    /// The rows, then every counter back to zero for the next thread count.
    pub fn print(threads: usize) {
        let total: u64 = NS.iter().map(|n| n.load(Ordering::Relaxed)).sum();
        for (at, s) in Stage::ALL.into_iter().enumerate() {
            let (ns, bytes, marks) = (NS[at].swap(0, Ordering::Relaxed), BYTES[at].swap(0, Ordering::Relaxed), MARKS[at].swap(0, Ordering::Relaxed));
            if s != Stage::Done {
                println!(
                    "threads {threads}: stage {:<12} {:>10.1} ms {:>5.1}%  footprint {:>+9.1} MB  entered {marks}",
                    format!("{s:?}"),
                    metric(ns) / 1e6,
                    100.0 * metric(ns) / metric(total.max(1)),
                    (if bytes < 0 { -1.0 } else { 1.0 }) * metric(bytes.unsigned_abs()) / 1e6
                );
            }
        }
        println!(
            "threads {threads}: stages in all {:.1} ms; of it thrown away by {} tries that ended in a Need: {:.1} ms",
            metric(total) / 1e6,
            THROWN_TRIES.swap(0, Ordering::Relaxed),
            metric(THROWN_NS.swap(0, Ordering::Relaxed)) / 1e6
        );
    }
}

/// The parts of the macro expansions, timed (`Par::expand_part`): each thread's time since its
/// last part mark goes to the part that mark named and to the macro the call named (by name
/// and kind of run), with the part's size (bytes or tokens). `End` closes a call.
mod parts {
    use super::{count64, metric, nanos, slot};
    use std::cell::{Cell, RefCell};
    use std::collections::HashMap;
    use std::sync::Mutex;
    use std::sync::atomic::{AtomicU64, Ordering};
    use std::time::Instant;

    use blaze_scope::task::ExpandPart;

    const N: usize = ExpandPart::ALL.len();
    pub static NS: [AtomicU64; N] = [const { AtomicU64::new(0) }; N];
    pub static SIZE: [AtomicU64; N] = [const { AtomicU64::new(0) }; N];
    pub static MARKS: [AtomicU64; N] = [const { AtomicU64::new(0) }; N];
    /// By macro name and run kind: calls, ns, output bytes (the rendered text), and how many
    /// calls repeated an input text already seen for that macro in this process.
    pub static MACROS: Mutex<Option<HashMap<(String, &'static str), Row>>> = Mutex::new(None);

    #[derive(Default, Clone, Copy)]
    pub struct Row {
        calls: u64,
        ns: u64,
        run_ns: u64,
        out_bytes: u64,
    }

    thread_local! {
        static AT: Cell<Option<(ExpandPart, Instant)>> = const { Cell::new(None) };
        /// The open call: its macro's name, the kind of its run, its ns so far, its run's ns,
        /// its rendered bytes.
        static CALL: RefCell<(String, &'static str, u64, u64, u64)> = const { RefCell::new((String::new(), "none", 0, 0, 0)) };
    }

    fn run_kind(part: ExpandPart) -> Option<&'static str> {
        match part {
            ExpandPart::RunRules => Some("rules"),
            ExpandPart::RunBuiltin => Some("builtin"),
            ExpandPart::RunDerive => Some("derive"),
            ExpandPart::RunProc => Some("proc"),
            ExpandPart::Find | ExpandPart::Kept | ExpandPart::Define | ExpandPart::LexInput | ExpandPart::Shape
            | ExpandPart::Keep | ExpandPart::Render | ExpandPart::Outline | ExpandPart::Lower | ExpandPart::Modules
            | ExpandPart::Tables | ExpandPart::Blocks | ExpandPart::Store | ExpandPart::End => None,
        }
    }

    pub fn mark(part: ExpandPart, macro_name: &str, size: usize) {
        let now = Instant::now();
        let before = AT.replace((part != ExpandPart::End).then_some((part, now)));
        let at = slot(&ExpandPart::ALL, part);
        let size = count64(size);
        MARKS[at].fetch_add(1, Ordering::Relaxed);
        SIZE[at].fetch_add(size, Ordering::Relaxed);
        CALL.with_borrow_mut(|call| {
            if let Some((prev, since)) = before {
                let spent = nanos(now.duration_since(since));
                NS[slot(&ExpandPart::ALL, prev)].fetch_add(spent, Ordering::Relaxed);
                call.2 += spent;
                if run_kind(prev).is_some() {
                    call.3 += spent;
                }
            }
            if !macro_name.is_empty() && call.0 != macro_name {
                call.0.clear();
                call.0.push_str(macro_name);
            }
            if let Some(kind) = run_kind(part) {
                call.1 = kind;
            }
            if part == ExpandPart::Outline {
                call.4 = size;
            }
            if part == ExpandPart::End {
                let mut macros = MACROS.lock().unwrap_or_else(|p| panic!("the macro rows' lock was poisoned: {p}"));
                let row = macros.get_or_insert_with(HashMap::new).entry((core::mem::take(&mut call.0), call.1)).or_default();
                row.calls += 1;
                row.ns += call.2;
                row.run_ns += call.3;
                row.out_bytes += call.4;
                *call = (String::new(), "none", 0, 0, 0);
            }
        });
    }

    /// By (definition, digest of the input text): the calls seen and the input's bytes.
    static SEEN: Mutex<Option<HashMap<(blaze_id::ItemKey, [u8; 32]), (u64, u64)>>> = Mutex::new(None);

    pub fn seen(def: blaze_id::ItemKey, input: &str) {
        let start = Instant::now();
        let digest = blaze_id::ContentId::of("names example macro input", input.as_bytes()).0;
        let mut seen = SEEN.lock().unwrap_or_else(|p| panic!("the seen calls' lock was poisoned: {p}"));
        let row = seen.get_or_insert_with(HashMap::new).entry((def, digest)).or_insert((0, count64(input.len())));
        row.0 += 1;
        drop(seen);
        // The count's own time is no part's: the open part started that much later.
        let own = start.elapsed();
        AT.set(AT.get().map(|(part, since)| (part, since + own)));
    }

    /// The rows, then every counter back to zero for the next thread count.
    pub fn print(threads: usize) {
        let seen = SEEN.lock().unwrap_or_else(|p| panic!("the seen calls' lock was poisoned: {p}")).take().unwrap_or_default();
        let (all, bytes): (u64, u64) = seen.values().fold((0, 0), |a, r| (a.0 + r.0, a.1 + r.0 * r.1));
        let distinct_bytes: u64 = seen.values().map(|r| r.1).sum();
        let once = seen.values().filter(|r| r.0 == 1).count();
        let repeats = all - count64(seen.len());
        println!(
            "threads {threads}: expand calls with a definition {all} ({bytes} input bytes): distinct (definition, input text) {} ({distinct_bytes} input bytes), of them called once {once}; calls that repeat an earlier one {} ({:.1}%)",
            seen.len(),
            repeats,
            100.0 * metric(repeats) / metric(all.max(1))
        );
        let total: u64 = NS.iter().map(|n| n.load(Ordering::Relaxed)).sum();
        let calls = MARKS[slot(&ExpandPart::ALL, ExpandPart::End)].load(Ordering::Relaxed).max(1);
        for (at, p) in ExpandPart::ALL.into_iter().enumerate() {
            let (ns, size, marks) = (NS[at].swap(0, Ordering::Relaxed), SIZE[at].swap(0, Ordering::Relaxed), MARKS[at].swap(0, Ordering::Relaxed));
            if p != ExpandPart::End {
                println!(
                    "threads {threads}: expand part {:<10} {:>9.1} ms {:>5.1}%  {:>6.2} us/call over all calls  entered {marks:>7} ({:>7.2} us each)  size {size} ({:.1} ns/unit)",
                    format!("{p:?}"),
                    metric(ns) / 1e6,
                    100.0 * metric(ns) / metric(total.max(1)),
                    metric(ns) / 1e3 / metric(calls),
                    metric(ns) / 1e3 / metric(marks.max(1)),
                    metric(ns) / metric(size.max(1))
                );
            }
        }
        println!("threads {threads}: expand parts in all {:.1} ms over {calls} calls ({:.1} us a call)", metric(total) / 1e6, metric(total) / 1e3 / metric(calls));
        let macros = MACROS.lock().unwrap_or_else(|p| panic!("the macro rows' lock was poisoned: {p}")).take().unwrap_or_default();
        let mut rows: Vec<(&(String, &'static str), &Row)> = macros.iter().collect();
        let row = |what: &str, ((name, kind), r): &(&(String, &'static str), &Row)| {
            println!(
                "threads {threads}: expand macro by {what}: {name}! ({kind}): {} calls, {:.1} ms ({:.1}% of expand), {:.1} us a call (run {:.1} us), {} output bytes ({:.0} a call)",
                r.calls,
                metric(r.ns) / 1e6,
                100.0 * metric(r.ns) / metric(total.max(1)),
                metric(r.ns) / 1e3 / metric(r.calls.max(1)),
                metric(r.run_ns) / 1e3 / metric(r.calls.max(1)),
                r.out_bytes,
                metric(r.out_bytes) / metric(r.calls.max(1))
            );
        };
        rows.sort_by(|a, b| b.1.ns.cmp(&a.1.ns).then_with(|| a.0.cmp(b.0)));
        rows.iter().take(10).for_each(|r| row("time", r));
        rows.sort_by(|a, b| b.1.calls.cmp(&a.1.calls).then_with(|| a.0.cmp(b.0)));
        rows.iter().take(10).for_each(|r| row("calls", r));
        let mut kinds: std::collections::BTreeMap<&'static str, Row> = std::collections::BTreeMap::new();
        for ((_, kind), r) in macros.iter() {
            let k = kinds.entry(*kind).or_default();
            k.calls += r.calls;
            k.ns += r.ns;
            k.run_ns += r.run_ns;
            k.out_bytes += r.out_bytes;
        }
        for (kind, r) in kinds {
            println!(
                "threads {threads}: expand kind {kind}: {} macros' {} calls, {:.1} ms, {:.1} us a call (run {:.1} us), {} output bytes",
                macros.keys().filter(|k| k.1 == kind).count(),
                r.calls,
                metric(r.ns) / 1e6,
                metric(r.ns) / 1e3 / metric(r.calls.max(1)),
                metric(r.run_ns) / 1e3 / metric(r.calls.max(1)),
                r.out_bytes
            );
        }
    }
}

/// `--crates`: each crate's start and end on the ready queue, in ns since `start`.
struct Clock {
    start: Instant,
    spans: Vec<(AtomicU64, AtomicU64)>,
    /// By crate index: how many times its exports record was decoded.
    decodes: Vec<AtomicU64>,
    /// The bytes of every record decoded, summed over decodes.
    decoded_bytes: AtomicU64,
    /// By crate index: how many times its record was given to a crate being resolved (each
    /// was a decode before records were decoded once a call).
    handed: Vec<AtomicU64>,
}

impl blaze_scope::crate_scope::ReadyHooks for Clock {
    fn began(&self, krate: usize, _worker: usize) {
        owners::set(owners::SOLVE);
        self.spans[krate].0.store(nanos(self.start.elapsed()), Ordering::Relaxed);
    }

    fn ended(&self, krate: usize, _worker: usize) {
        self.spans[krate].1.store(nanos(self.start.elapsed()), Ordering::Relaxed);
        owners::set(0);
    }

    fn decoding(&self, _krate: usize) {
        owners::set(owners::DECODED);
    }

    fn decoded(&self, krate: usize, bytes: usize) {
        self.decodes[krate].fetch_add(1, Ordering::Relaxed);
        self.decoded_bytes.fetch_add(count64(bytes), Ordering::Relaxed);
    }

    fn handed(&self, krate: usize) {
        self.handed[krate].fetch_add(1, Ordering::Relaxed);
    }
}

impl blaze_scope::task::Par for Threads {
    fn stage(&self, stage: blaze_scope::task::Stage) {
        stages::mark(stage);
    }

    fn expand_part(&self, part: blaze_scope::task::ExpandPart, macro_name: &str, size: usize) {
        parts::mark(part, macro_name, size);
    }

    fn expand_call(&self, def: blaze_id::ItemKey, input: &str) {
        parts::seen(def, input);
    }

    fn decide_check(&self) -> Option<&dyn Fn() -> u64> {
        if D116_DECIDE.load(Ordering::Relaxed) { Some(&proc_clock as &dyn Fn() -> u64) } else { None }
    }

    fn decided(&self, krate: &str, check: &blaze_scope::DecideCheck<'_, &str>) {
        println!("d116 decide {krate}: {check}");
    }

    // Par gives neither Sync for the closure nor Send for its result.
    fn map<T, F: Fn(usize) -> T>(&self, n: usize, f: F, out: &mut blaze_scope::GuardedVec<'_, T>) {
        blaze_scope::task::Par::map(&blaze_scope::task::Serial, n, f, out);
    }

    fn outline_files<'a>(
        &self,
        krate: &'a str,
        files: &[(&'a str, &'a str)],
        edition: blaze_surface::Edition,
        defaults: blaze_zir::Extensions,
        alloc: Alloc<'a>,
        out: &mut blaze_scope::GuardedVec<'a, blaze_zir::file_items::Outline<'a>>,
    ) -> Result<(), blaze_scope::resolve::NamesError<'a>> {
        if self.0 <= 1 || files.len() <= 1 {
            return blaze_scope::task::Par::outline_files(&blaze_scope::task::Serial, krate, files, edition, defaults, alloc, out);
        }
        let parsed = par_map(self.0, files.len(), |i| {
            let (path, text) = files[i];
            let extensions = edition::default_extensions_for_path(path, defaults);
            blaze_scope::resolve::SharedOutline::parse_with_defaults(text, edition, extensions, blaze_own::SharedAlloc::global())
        });
        for file in parsed {
            out.push(file.into_frame(alloc));
        }
        Ok(())
    }
}

// ---------------------------------------------------------------------------------------------
// The texts, timed: each crate's first read, and the lines and bytes read.

/// `--procs`: blaze-proc-macro's hook over a module store, and per crate the key its macro
/// crate is registered under (proc-macro crates), its edition and its package for the sandbox.
struct Procs {
    procs: blaze_proc_macro::hook::ProcMacros<'static>,
    keys: Vec<Option<blaze_id::CrateItemKey>>,
    editions: Vec<blaze_surface::Edition>,
    packages: Vec<std::sync::Arc<blaze_proc_macro::sandbox::Package>>,
    /// Per crate, its module's declared macros; `None` for a crate with no module.
    exports: Vec<Option<&'static [blaze_scope::task::ProcExport<'static>]>>,
}

#[derive(Clone, Default)]
struct CheckoutReads {
    sources: Vec<&'static str>,
    // A file may be both a Rust source and an include_bytes! input.
    data: BTreeMap<String, Option<[u8; 32]>>,
}

fn data_digest(bytes: &[u8]) -> [u8; 32] {
    blaze_id::ContentId::of("names example included data", bytes).0
}

struct Timed<'w> {
    inner: &'w blaze_world::Texts<'static>,
    procs: Option<&'w Procs>,
    start: Instant,
    first: Vec<AtomicU64>,
    lines: AtomicU64,
    bytes: AtomicU64,
    files: AtomicU64,
    /// `--records`: by crate, each checkout file (tree 0) its solve read.
    /// A fetched or toolchain file is under the crate's key, so it is not listed.
    read: Vec<std::sync::Mutex<CheckoutReads>>,
}

/// `--records <folder>`: each crate's two records kept between runs, one file a crate
/// (`<hex of its key>`), with its read list: each checkout file its solve read and that file's
/// surface (`blaze_zir::Outline::surface`; an absent file: zeros), each data input's presence
/// and raw byte digest, then the key and exports digest of each dependency it read.
/// A crate is found when every
/// surface and every digest is the same today: a body edit moves no surface, a private item
/// moves its own crate's surface only, and its dependents see its exports digest unchanged.
struct KeptDir<'w> {
    dir: PathBuf,
    /// The checkout's root (paths `/0/<inner>`), and whether a file's stamp may stand for it.
    root: PathBuf,
    stamps: bool,
    texts: &'w blaze_world::Texts<'static>,
    read: &'w [std::sync::Mutex<CheckoutReads>],
    inputs: &'w [CrateInput<'static>],
    found: AtomicUsize,
    /// Time inside `find`, summed over workers, and the checkout files it outlined there.
    find_ns: AtomicU64,
    /// Bytes of the read lists written this run (blaze-scope's question-grain record).
    read_bytes: AtomicU64,
    /// Bytes of the full-names records written this run ([`blaze_scope::names_record`]).
    names_bytes: AtomicU64,
    /// Digests of the records written this run, each the wrapping sum over crates of the
    /// first eight bytes of the content id of (the crate's key, the record's bytes): the same
    /// in any order of solving. The exports with the inner record, the read lists, the names.
    made_digest: AtomicU64,
    read_digest: AtomicU64,
    names_digest: AtomicU64,
    keeps_names: bool,
    /// `--expansions`: each crate's expansions set kept (`<hex>.x`); the bytes written this run
    /// and their digest, summed as the other records' are.
    keeps_expansions: bool,
    /// Every producer's id (D105): an example is an entry, its build identity its own bytes.
    producers: blaze_ids::producer::Producers,
    x_bytes: AtomicU64,
    x_digest: AtomicU64,
    /// `--solve-again`: no crate is found, so every crate is solved again (with `--expansions`
    /// and an earlier run's folder: a re-solve of every crate that finds its expansions).
    solve_again: bool,
    outlined: AtomicU64,
    /// By crate: why it was not found (`None`: found, or not asked).
    missed: Vec<std::sync::Mutex<Option<String>>>,
}

const KEPT_MAGIC: &[u8; 8] = b"BZKEPT4\0";

impl KeptDir<'_> {
    /// One record's part of a run digest: the content id of `parts` (each with its length
    /// before it) mixed with the crate's key, as a number the run sums.
    fn record_digest(&self, krate: usize, parts: &[&[u8]]) -> u64 {
        let key = self.inputs[krate].key.0.0;
        let mut mixed = u64::from_le_bytes([key[0], key[1], key[2], key[3], key[4], key[5], key[6], key[7]]);
        for part in parts {
            let id = blaze_id::ContentId::of("names example record digest", part).0;
            let id = u64::from_le_bytes([id[0], id[1], id[2], id[3], id[4], id[5], id[6], id[7]]);
            mixed = (mixed.rotate_left(17) ^ id ^ count64(part.len())).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        }
        mixed
    }

    fn path(&self, krate: usize) -> PathBuf {
        let key = self.inputs[krate].key.0.0;
        self.dir.join(blaze_hex::Hex(&key).to_string())
    }

    /// A checkout file's stamp: its length, change time and inode (`stat`, one call, no read);
    /// all zeros when absent. Equal stamps: the file is taken as unchanged, its surface not
    /// computed again (step 3's fixed cost; `--no-stamps` turns this off to measure it).
    fn stamp(&self, path: &str) -> [u8; 24] {
        use std::os::unix::fs::MetadataExt as _;
        let inner = path.strip_prefix("/0/").unwrap_or_else(|| panic!("kept record: `{path}` is not a checkout path"));
        let mut out = [0u8; 24];
        match std::fs::metadata(self.root.join(inner)) {
            Ok(m) => {
                out[..8].copy_from_slice(&m.len().to_le_bytes());
                out[8..16].copy_from_slice(&(m.ctime() ^ (m.ctime_nsec() << 34)).to_le_bytes());
                out[16..].copy_from_slice(&m.ino().to_le_bytes());
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => panic!("kept record: stat of checkout file {inner}: {e}"),
        }
        out
    }

    /// A checkout file's surface today: zeros when absent.
    fn surface(&self, krate: usize, path: &str) -> [u8; 32] {
        self.outlined.fetch_add(1, Ordering::Relaxed);
        assert!(path.starts_with("/0/"), "invalid kept checkout path: {path}");
        let text = self.texts.source(krate, path).known().unwrap_or_else(|e| panic!("checkout {path}: {e}"));
        match text {
            Some(text) => {
                let alloc = g();
                let edition = blaze_zir::parser_edition(self.inputs[krate].edition);
                let file = blaze_zir::outline_auto_extensions(text, edition, blaze_zir::Bodies::Skipped, alloc)
                    .unwrap_or_else(|error| panic!("checkout file outline {path}: {error:?}"));
                let surface = file.view().outline().surface();
                blaze_zir::DropWith::drop_with(file, alloc);
                must_some(surface, "source file surface").0
            }
            None => [0; 32],
        }
    }

    fn miss(&self, krate: usize, why: String) -> Option<(&[u8], &[u8], &[u8])> {
        *self.missed[krate].lock().unwrap_or_else(|p| panic!("crate {krate}'s miss lock was poisoned: {p}")) = Some(why);
        None
    }
}

/// A cursor over a kept file: each read names the file and the field it was after.
struct KeptRead<'b> {
    bytes: &'b [u8],
    at: usize,
    file: &'b FsPath,
}

impl<'b> KeptRead<'b> {
    fn take(&mut self, n: usize, what: &str) -> &'b [u8] {
        let Some(part) = self.bytes.get(self.at..).and_then(|rest| rest.get(..n)) else {
            panic!("kept record {}: cut short at byte {} reading {what} ({n} bytes)", self.file.display(), self.at);
        };
        self.at += n;
        part
    }

    fn u32(&mut self, what: &str) -> usize {
        idx(u32::from_le_bytes(must_ok(self.take(4, what).try_into(), "four bytes")))
    }

    fn u64(&mut self, what: &str) -> usize {
        let len = u64::from_le_bytes(must_ok(self.take(8, what).try_into(), "eight bytes"));
        usize::try_from(len).unwrap_or_else(|_| panic!("kept record {}: {what} exceeds address space", self.file.display()))
    }

    fn id(&mut self, what: &str) -> [u8; 32] {
        must_ok(self.take(32, what).try_into(), "32 bytes")
    }
}

impl blaze_scope::crate_scope::Kept for KeptDir<'_> {
    fn find(&self, krate: usize) -> Option<(&[u8], &[u8], &[u8])> {
        if self.solve_again {
            return self.miss(krate, "--solve-again".into());
        }
        let start = Instant::now();
        let file = self.path(krate);
        let bytes: &'static [u8] = match std::fs::read(&file) {
            Ok(bytes) => Vec::leak(bytes),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return self.miss(krate, "no kept record".into()),
            Err(e) => panic!("kept record {}: {e}", file.display()),
        };
        let file: &'static FsPath = Box::leak(file.into_boxed_path());
        let mut r = KeptRead { bytes, at: 0, file };
        let magic = r.take(8, "the magic");
        if magic == b"BZKEPT3\0" {
            return self.miss(krate, "old record lacks data dependencies".into());
        }
        assert!(magic == KEPT_MAGIC, "kept record {}: not a kept record (its magic)", file.display());
        let mut why = None;
        for _ in 0..r.u32("the file count") {
            let len = r.u32("a path's length");
            let path = std::str::from_utf8(r.take(len, "a path")).unwrap_or_else(|e| panic!("kept record {}: a path not UTF-8: {e}", file.display()));
            let stamp = r.take(24, "a stamp");
            let was = r.id("a surface");
            if why.is_none() && !(self.stamps && self.stamp(path) == stamp) && self.surface(krate, path) != was {
                why = Some(format!("the surface of {path} moved"));
            }
        }
        for _ in 0..r.u32("the data file count") {
            let len = r.u32("a data path's length");
            let path = std::str::from_utf8(r.take(len, "a data path"))
                .unwrap_or_else(|e| panic!("kept record {}: a data path not UTF-8: {e}", file.display()));
            assert!(path.starts_with("/0/"), "invalid kept data path: {path}");
            let was = match r.take(1, "data presence")[0] {
                0 => None,
                1 => Some(r.id("a data digest")),
                tag => panic!("kept record {}: invalid data presence {tag}", file.display()),
            };
            if why.is_none() {
                // The world resolves the full tree path independently of the including file.
                let data = self.texts.source_data(krate, "", path).known()
                    .unwrap_or_else(|e| panic!("reading {path}: {e}"));
                if data.map(data_digest) != was {
                    why = Some(format!("the data at {path} changed"));
                }
            }
        }
        let len = r.u64("the read list length");
        let read = r.take(len, "the read list");
        let len = r.u64("the exports length");
        let record = r.take(len, "the exports record");
        let len = r.u64("the inner length");
        let inner = r.take(len, "the inner record");
        self.find_ns.fetch_add(nanos(start.elapsed()), Ordering::Relaxed);
        if let Some(why) = why {
            return self.miss(krate, why);
        }
        self.found.fetch_add(1, Ordering::Relaxed);
        Some((record, inner, read))
    }

    fn stale(&self, krate: usize, why: &blaze_scope::asked::Stale<'_>) {
        use blaze_scope::asked::Stale;
        self.found.fetch_sub(1, Ordering::Relaxed);
        let why = match why {
            Stale::NotInGraph(_) => "a crate it read is not in the graph".to_string(),
            Stale::NotWritten(key) => format!("{key:?}'s exports not written yet"),
            Stale::Answer { krate: g, kind, name, .. } => {
                let dep = self.inputs.get(*g).map_or("?", |c| c.name);
                format!("`{dep}`'s answer to a {kind:?} question changed (`{name}`)")
            }
        };
        let _ = self.miss(krate, why);
    }

    fn made(&self, krate: usize, record: &[u8], inner: &[u8], read: &[u8]) {
        let files = self.read[krate].lock().unwrap_or_else(|p| panic!("crate {krate}'s read list lock was poisoned: {p}")).clone();
        let mut out = Vec::with_capacity(record.len());
        out.extend_from_slice(KEPT_MAGIC);
        out.extend_from_slice(&must_ok(u32::try_from(files.sources.len()), "too many files for a kept record").to_le_bytes());
        for path in &files.sources {
            out.extend_from_slice(&must_ok(u32::try_from(path.len()), "path too long for a kept record").to_le_bytes());
            out.extend_from_slice(path.as_bytes());
            // The stamp before the text is read: a write between the two leaves an old stamp,
            // so the next run outlines the file again rather than trust it.
            out.extend_from_slice(&self.stamp(path));
            out.extend_from_slice(&self.surface(krate, path));
        }
        out.extend_from_slice(&must_ok(u32::try_from(files.data.len()), "too many data files for a kept record").to_le_bytes());
        for (path, digest) in &files.data {
            out.extend_from_slice(&must_ok(u32::try_from(path.len()), "data path too long for a kept record").to_le_bytes());
            out.extend_from_slice(path.as_bytes());
            out.push(u8::from(digest.is_some()));
            if let Some(id) = digest {
                out.extend_from_slice(id);
            }
        }
        out.extend_from_slice(&count64(read.len()).to_le_bytes());
        out.extend_from_slice(read);
        self.read_bytes.fetch_add(count64(read.len()), Ordering::Relaxed);
        self.read_digest.fetch_add(self.record_digest(krate, &[read]), Ordering::Relaxed);
        self.made_digest.fetch_add(self.record_digest(krate, &[record, inner]), Ordering::Relaxed);
        // One line per crate, for a table of which crates' records two runs differ in.
        eprintln!(
            "crate digest: {krate} {} exports {:016x} inner {:016x} read {:016x}",
            self.inputs[krate].name,
            self.record_digest(krate, &[record]),
            self.record_digest(krate, &[inner]),
            self.record_digest(krate, &[read])
        );
        out.extend_from_slice(&count64(record.len()).to_le_bytes());
        out.extend_from_slice(record);
        out.extend_from_slice(&count64(inner.len()).to_le_bytes());
        out.extend_from_slice(inner);
        let path = self.path(krate);
        let part = path.with_extension("part");
        std::fs::write(&part, &out).unwrap_or_else(|e| panic!("kept record {}: {e}", part.display()));
        std::fs::rename(&part, &path).unwrap_or_else(|e| panic!("kept record {}: {e}", path.display()));
    }

    /// `--no-names`: no full-names record written (to measure what writing them costs).
    fn keeps_names(&self) -> bool {
        self.keeps_names
    }

    /// `<hex>.names`, beside the crate's kept file: found when the crate is.
    fn names(&self, krate: usize, names: &[u8]) {
        let path = self.path(krate).with_extension("names");
        let part = self.path(krate).with_extension("names-part");
        std::fs::write(&part, names).unwrap_or_else(|e| panic!("names record {}: {e}", part.display()));
        std::fs::rename(&part, &path).unwrap_or_else(|e| panic!("names record {}: {e}", path.display()));
        self.names_bytes.fetch_add(count64(names.len()), Ordering::Relaxed);
        self.names_digest.fetch_add(self.record_digest(krate, &[names]), Ordering::Relaxed);
        eprintln!("crate digest: {krate} {} names {:016x}", self.inputs[krate].name, self.record_digest(krate, &[names]));
    }

    /// `--expansions`: each crate's expansions kept as one set, `<hex>.x` beside its kept file.
    fn keeps_expansions(&self) -> Option<blaze_ids::producer::ProducerId<blaze_ids::producer::Expander>> {
        self.keeps_expansions.then(|| self.producers.get::<blaze_ids::producer::Expander>())
    }

    /// The crate's last set, whether or not its files changed (a copy aligned as the set asks:
    /// this example reads files whole; the command maps them).
    fn expansions(&self, krate: usize) -> Option<&[u8]> {
        let file = self.path(krate).with_extension("x");
        match std::fs::read(&file) {
            Ok(bytes) => Some(blaze_scope::resolve::aligned(&bytes, blaze_own::testing::bump())),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
            Err(e) => panic!("expansions set {}: {e}", file.display()),
        }
    }

    fn expansions_made(&self, krate: usize, set: &[u8]) {
        let path = self.path(krate).with_extension("x");
        let part = self.path(krate).with_extension("x-part");
        std::fs::write(&part, set).unwrap_or_else(|e| panic!("expansions set {}: {e}", part.display()));
        std::fs::rename(&part, &path).unwrap_or_else(|e| panic!("expansions set {}: {e}", path.display()));
        self.x_bytes.fetch_add(count64(set.len()), Ordering::Relaxed);
        self.x_digest.fetch_add(self.record_digest(krate, &[set]), Ordering::Relaxed);
    }
}

impl SourceTexts<'static> for Timed<'_> {
    fn dir_modules(&self, krate: usize, root: &str) -> Result<Option<&'static [&'static str]>, blaze_scope::resolve::Unread<'static>> {
        let before = owners::set(owners::SOURCE);
        let paths = self.inner.dir_modules(krate, root);
        owners::set(before);
        paths
    }

    fn read_data(&self, krate: usize, from: &str, path: &str) -> Option<&'static [u8]> {
        let before = owners::set(owners::SOURCE);
        let data = self.inner.source_data(krate, from, path);
        owners::set(before);
        let data = data.known().unwrap_or_else(|e| panic!("reading {path}: {e}"));
        if path.starts_with("/0/") {
            let digest = data.map(data_digest);
            let mut read = self.read[krate].lock().unwrap_or_else(|p| panic!("crate {krate}'s read list lock was poisoned: {p}"));
            if let Some(previous) = read.data.insert(path.to_owned(), digest) {
                assert_eq!(previous, digest, "checkout data changed during solve: {path}");
            }
        }
        data
    }

    fn read(&self, krate: usize, path: &str) -> Option<&'static str> {
        let ns = nanos(self.start.elapsed()).max(1);
        let _ = self.first[krate].compare_exchange(0, ns, Ordering::Relaxed, Ordering::Relaxed);
        if path.starts_with("/0/") {
            let mut read = self.read[krate].lock().unwrap_or_else(|p| panic!("crate {krate}'s read list lock was poisoned: {p}"));
            if !read.sources.iter().any(|p| *p == path) {
                read.sources.push(Box::leak(path.to_owned().into_boxed_str()));
            }
        }
        let before = owners::set(owners::SOURCE);
        let text = self.inner.source(krate, path).known().unwrap_or_else(|e| panic!("reading {path}: {e}"));
        owners::set(before);
        let text = text?;
        self.files.fetch_add(1, Ordering::Relaxed);
        self.bytes.fetch_add(count64(text.len()), Ordering::Relaxed);
        self.lines.fetch_add(count64(text.bytes().filter(|b| *b == b'\n').count()), Ordering::Relaxed);
        Some(text)
    }

    fn proc_macro_key(&self, krate: usize) -> Option<blaze_id::CrateItemKey> {
        self.procs?.keys[krate]
    }

    fn proc_exports(&self, krate: usize) -> Result<Option<&'static [blaze_scope::task::ProcExport<'static>]>, &'static str> {
        Ok(self.procs.and_then(|p| p.exports.get(krate).copied().flatten()))
    }

    fn run_proc_macro<'b>(
        &self,
        krate: usize,
        def: &blaze_expand::MacroDefinition<'_>,
        call: blaze_expand::ProcCall<'_>,
        alloc: Alloc<'b>,
    ) -> Result<blaze_expand::Produced<'b>, blaze_expand::HostError> {
        let refused = blaze_expand::HostError { ask: blaze_expand::HostAsk::ProcMacro, why: blaze_expand::HostWhy::Refused };
        let Some(p) = self.procs else { return Err(refused) };
        let before = owners::set(owners::PROC);
        let produced = p.procs.run(def, &call, p.editions[krate], &p.packages[krate], alloc);
        owners::set(before);
        produced
    }
}

/// The profile's clock for blaze-proc-macro's parts: nanoseconds since its first call.
fn proc_clock() -> u64 {
    static START: std::sync::OnceLock<Instant> = std::sync::OnceLock::new();
    nanos(START.get_or_init(Instant::now).elapsed())
}

/// Each crate's proc-macro results written as its one table (the rows this run ran), then the
/// proc macros' own rows (blaze-proc-macro's parts): the sums since the start.
fn print_procs(t: usize, p: &Procs) {
    let keep_start = Instant::now();
    match p.procs.keep_all() {
        Ok(kept) => println!("threads {t}: proc results kept: {} tables, {} rows, {} bytes in {:.1} ms", kept.tables, kept.rows, kept.bytes, keep_start.elapsed().as_secs_f64() * 1e3),
        Err(e) => println!("threads {t}: proc results NOT kept: {e}"),
    }
    for row in p.procs.parts().rows() {
        let each = if row.entered == 0 { 0.0 } else { metric(row.nanos) / 1e3 / metric(row.entered) };
        println!("threads {t}: proc part {:<12} {:>9.1} ms  entered {:>8} ({each:>8.2} us each)", row.part.name(), metric(row.nanos) / 1e6, row.entered);
    }
}

/// The hook over the module store `store`, writing compiled modules and records under `out`:
/// each proc-macro crate registered by its lock identity (registry checksum, a path package's
/// files, a git commit and folder: the folder from the store's module identities, as the lock
/// does not say it).
fn procs_of<P: blaze_world::Packages<'static>>(store: &FsPath, out: &FsPath, root: &FsPath, world: &World<'static>, graph: &UnitGraph<'static>, lock: &Lock<'static>, paths: &[blaze_world::CheckoutPath<'static>], places: &mut P, heap: &'static blaze_own::Heap, fs_root: &blaze_proc_macro::bstd::fs::Dir<blaze_proc_macro::bstd::fs::ReadWrite>) -> Result<Procs, blaze_proc_macro::bstd::fs::HomeError> {
    use blaze_proc_macro::hook::ProcMacros;
    let runtime: &'static blaze_proc_macro::host::Runtime = Box::leak(Box::new(blaze_proc_macro::host::Runtime::timed(proc_clock, heap).unwrap_or_else(|e| panic!("the proc-macro runtime: {e}"))));
    let records: &'static blaze_proc_macro::record::DirStore = Box::leak(Box::new(blaze_proc_macro::record::DirStore::expansions_under(fs_root, must_some(out.to_str(), "--procs-out came from a UTF-8 argument"))?));
    let mut procs = ProcMacros::new(blaze_proc_macro::hook::ProcMacrosOpts {
        runtime,
        store: records,
        limits: blaze_proc_macro::host::Limits::STANDARD,
        comptime_patch: blaze_proc_macro::hook::ComptimePatch::On,
    });
    let mut keys = vec![None; world.crates.len()];
    let mut packages = Vec::with_capacity(world.crates.len());
    let mut macro_units = Vec::new();
    // Each crate's macros see its own package's files and nothing else, at the sandbox's one
    // virtual root that `CARGO_MANIFEST_DIR` names: the rule's one home is
    // `blaze_world::procs::files` (shared with blaze-real's `names_load`).
    use blaze_world::procs::files::{PackageAt, sandbox_files};
    for (i, c) in world.crates.iter().enumerate() {
        let mut env = vec![
            ("CARGO_PKG_NAME".to_string(), c.package.to_string()),
            ("CARGO_PKG_VERSION".to_string(), c.version.to_string()),
            ("CARGO_CRATE_NAME".to_string(), c.input.name.to_string()),
        ];
        let files = match c.origin {
            blaze_world::Origin::Unit(uid) => {
                let files = match places.place(graph.units[uid.index()].package).unwrap_or_else(|e| panic!("{} {}: {e}", c.package, c.version)) {
                    // A member (D96 (3)): its workspace, the member at its dir in it.
                    blaze_world::Place::Checkout { dir } => blaze_proc_macro::sandbox::Files::Member {
                        workspace: root.to_path_buf(),
                        root: blaze_proc_macro::script_sandbox::ScriptRoot::member(dir).unwrap_or_else(|e| panic!("{}: {e}", c.package)),
                    },
                    blaze_world::Place::Path { dir } => blaze_proc_macro::sandbox::Files::Folder(root.join(dir)),
                    blaze_world::Place::Pack { view, dir } => {
                        sandbox_files(PackageAt::Pack { view, dir, alloc: heap.shared() }).unwrap_or_else(|e| panic!("{} {}: {e}", c.package, c.version))
                    }
                };
                env.push(("CARGO_MANIFEST_DIR".to_string(), files.seen().to_string()));
                files
            }
            blaze_world::Origin::Toolchain(_) => sandbox_files(PackageAt::Toolchain).unwrap_or_else(|e| panic!("{} {}: {e}", c.package, c.version)),
        };
        // Every name cargo always sets that this example does not give is unknown (refused by
        // name if a macro reads it), never unset (macro-env-unknown, rule 3).
        let unknown: Vec<String> = blaze_scope::crate_env::CARGO_ALWAYS.iter().filter(|name| !env.iter().any(|(set, _)| set == *name)).map(|name| (*name).to_string()).collect();
        let env = blaze_proc_macro::package_env::PackageEnv::new(env, unknown, Vec::new()).unwrap_or_else(|e| panic!("{} {}: {e}", c.package, c.version));
        let package = blaze_proc_macro::sandbox::Package::new(files, env).unwrap_or_else(|e| panic!("{} {}: {e}", c.package, c.version));
        packages.push(std::sync::Arc::new(package));
        let blaze_world::Origin::Unit(uid) = c.origin else { continue };
        if c.proc_macro {
            macro_units.push((i, &graph.units[uid.index()]));
        }
    }
    let path_dir = |id: LockId| paths.iter().find(|p| p.id == id).map(|p| root.join(p.dir));
    let made = blaze_world::procs::register_macro_crates(&mut procs, store, lock, graph, macro_units, "", path_dir, heap.alloc()).unwrap_or_else(|e| panic!("{e}"));
    for (i, why) in &made.unregistered {
        println!("procs         {} {}: not registered: {why:?}", world.crates[*i].package, world.crates[*i].version);
    }
    for (i, key) in &made.keys {
        keys[*i] = Some(*key);
    }
    let registered = made.keys.len();
    let with_module = procs.crates().filter(|c| c.2).count();
    println!("procs         {registered} macro crates registered, {with_module} with a module, store {}", store.display());
    let editions = world.crates.iter().map(|c| c.input.edition).collect();
    // What each macro crate's module declares to the host: its exports, in place of its text's
    // attributes (a derive declared through `synstructure::decl_derive!` has none written).
    // Copied out once (the hook owns the records) and leaked with the rest of `--procs`.
    let exports = keys
        .iter()
        .map(|key| {
            let key = (*key)?;
            let list: Vec<blaze_scope::task::ProcExport<'static>> = procs
                .exports(key)
                .unwrap_or_else(|e| panic!("proc macro exports {key:?}: {e:?}"))?
                .iter()
                .map(|e| blaze_scope::task::ProcExport { kind: e.kind, name: String::leak(e.name.clone()), helpers: String::leak(e.helpers.join(", ")) })
                .collect();
            Some(&*Vec::leak(list))
        })
        .collect();
    Ok(Procs { procs, keys, editions, packages, exports })
}

// ---------------------------------------------------------------------------------------------
// Counting.

#[derive(Default, Clone)]
struct Counts {
    modules: usize,
    imports: usize,
    unresolved: usize,
    macro_paths: usize,
    macro_unresolved: usize,
}

/// Cause -> (count, one place).
type Causes = BTreeMap<String, (usize, String)>;

fn add(map: &mut Causes, cause: String, place: impl FnOnce() -> String) {
    let e = map.entry(cause).or_insert_with(|| (0, place()));
    e.0 += 1;
}

fn show_path(path: &Path<N>) -> String {
    let start = match path.kind {
        PathKind::Plain => String::new(),
        PathKind::Crate => "crate::".to_string(),
        PathKind::SelfMod => "self::".to_string(),
        PathKind::Super(n) => "super::".repeat(usize::from(n)),
        PathKind::Abs => "::".to_string(),
        PathKind::DollarCrate(_) => "$crate::".to_string(),
    };
    format!("{start}{}", path.segments.iter().copied().collect::<Vec<_>>().join("::"))
}

fn at(c: &CrateNames<'static>, loc: Loc) -> String {
    c.line_of(loc).map_or_else(|| format!("{}: file {}", c.name, loc.file), |(file, line)| format!("{}:{line}", file.shown))
}

/// Facts of a crate the causes are told by.
struct Facts {
    proc_macro: bool,
    script_missing: bool,
    /// An `include!` of an `OUT_DIR` file is called in it.
    out_dir: bool,
    /// `cfg_if!` is called in it.
    cfg_if: bool,
    /// Its extern names, whether each names a proc-macro crate, and that crate.
    deps: Vec<(N, bool, usize)>,
}

/// How a name is written in a crate's text (a heuristic over its files' lines, for the causes
/// only): defined by an item with a non-builtin attribute before it, derives or not (an attribute
/// proc macro's input, which the names library does not see until it is expanded), defined
/// plainly, or not written as an item at all (made by a macro or a build script).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Def {
    UnderProcAttr,
    Plain,
    NotWritten,
}

/// Attributes that are not a proc macro's.
const INERT: &[&str] = &[
    "derive", "cfg", "cfg_attr", "doc", "allow", "warn", "deny", "expect", "forbid", "inline", "must_use", "repr", "non_exhaustive", "deprecated", "test", "path",
    "macro_export", "macro_use", "track_caller", "cold", "automatically_derived", "rustfmt", "clippy", "no_mangle", "export_name", "link", "link_name", "used",
    "target_feature", "doc_cfg", "rustc_diagnostic_item", "diagnostic", "stable", "unstable", "rustc_const_stable", "rustc_const_unstable", "ignore", "should_panic",
    "serde", "error", "from", "source", "backtrace", "default", "arg", "command", "clap", "value", "rlp", "builder", "strum", "display", "with", "transparent",
];

const ITEM_WORDS: &[&str] = &["struct", "enum", "trait", "fn", "type", "const", "static", "union", "mod", "macro_rules"];

/// Each crate's defined names, made on first ask.
#[derive(Default)]
struct Defs(std::collections::HashMap<usize, std::collections::HashMap<&'static str, Def>>);

impl Defs {
    fn of(&mut self, names: &blaze_scope::resolve::Names<'static>, krate: usize, name: &str) -> Def {
        let map = self.0.entry(krate).or_insert_with(|| {
            let mut map = std::collections::HashMap::new();
            let Some(c) = names.try_krate(krate) else { panic!("missing names for crate {krate} defining `{name}`") };
            for file in c.files.iter() {
                let text: &'static str = file.text;
                let mut proc_attr = false;
                for line in text.lines() {
                    let line = line.trim_start();
                    if line.is_empty() || line.starts_with("//") {
                        continue;
                    }
                    if let Some(rest) = line.strip_prefix("#[") {
                        let attr: String = rest.chars().take_while(|c| c.is_alphanumeric() || *c == '_' || *c == ':').collect();
                        let last = attr.rsplit("::").next().unwrap_or("");
                        if last == "derive" {
                        } else if !INERT.contains(&last) {
                            proc_attr = true;
                        }
                        continue;
                    }
                    let words: Vec<&'static str> = text_words(line);
                    for w in 0..words.len().saturating_sub(1) {
                        if ITEM_WORDS.contains(&words[w]) {
                            // An attribute macro takes the item whatever derives sit beside it, and one
                            // sighting under an attribute macro is enough to name the cause: a plain twin
                            // (another cfg's copy) does not make the miss "written plainly".
                            let def = if proc_attr { Def::UnderProcAttr } else { Def::Plain };
                            let e = map.entry(words[w + 1]).or_insert(def);
                            if def == Def::UnderProcAttr {
                                *e = Def::UnderProcAttr;
                            }
                            break;
                        }
                    }
                    proc_attr = false;
                }
            }
            map
        });
        map.get(name).copied().unwrap_or(Def::NotWritten)
    }
}

/// The identifier words of a line of a `'static` text.
fn text_words(line: &'static str) -> Vec<&'static str> {
    line.split(|c: char| !(c.is_alphanumeric() || c == '_')).filter(|w| !w.is_empty()).take(8).collect()
}

fn def_cause(def: Def) -> &'static str {
    match def {
        Def::UnderProcAttr => "the item is under an attribute proc macro (not expanded yet)",
        Def::NotWritten => "not written as an item in that crate's text (a macro's or a build script's output)",
        Def::Plain => "REAL MISS? written plainly",
    }
}

/// One unresolved import, for the list and the table of roots.
struct Miss {
    krate: usize,
    module: String,
    place: String,
    path: String,
    /// The path's segments up to and including the failing one.
    prefix: String,
    /// The failing segment.
    seg: &'static str,
    /// The name the import would bind (its last segment; `*` for a glob).
    binds: &'static str,
    /// The crate the failing segment was looked up in.
    owner: usize,
    why: String,
    cause: String,
}

/// Each miss's root: the first unresolved name it depends on, followed through the misses of
/// the crate it was looked up in (an import there that would have bound the name, else a failed
/// glob import there), iteratively, at most `misses.len()` steps.
fn roots_of(misses: &[Miss]) -> Vec<usize> {
    let mut binds: BTreeMap<(usize, &str), usize> = BTreeMap::new();
    let mut globs: BTreeMap<usize, usize> = BTreeMap::new();
    for (i, m) in misses.iter().enumerate() {
        if m.binds == "*" {
            globs.entry(m.krate).or_insert(i);
        } else {
            binds.entry((m.krate, m.binds)).or_insert(i);
        }
    }
    let next = |i: usize| -> Option<usize> {
        let m = &misses[i];
        let by_name = binds.get(&(m.owner, m.seg)).copied().filter(|&j| j != i);
        by_name.or_else(|| globs.get(&m.owner).copied().filter(|&j| j != i && m.owner != m.krate))
    };
    (0..misses.len())
        .map(|i| {
            let mut at = i;
            for _ in 0..misses.len() {
                match next(at) {
                    Some(j) if j != i => at = j,
                    Some(_) | None => break,
                }
            }
            at
        })
        .collect()
}

#[expect(clippy::too_many_arguments, reason = "the counting's inputs and its three outputs")]
fn count(names: &blaze_scope::resolve::Names<'static>, inners: Option<&[blaze_scope::crate_scope::CrateScope<'static>]>, here: usize, defs: &mut Defs, f: &Facts, pkg: &str, causes: &mut Causes, misses: &mut Vec<Miss>) -> Counts {
    let Some(c) = names.try_krate(here) else { panic!("missing names for `{pkg}` at {here}") };
    let mut n = Counts { modules: c.tree.modules.len() + c.made.len(), ..Counts::default() };
    for (_, d) in c.decls.values() {
        n.imports += d.uses.len();
        n.macro_paths += d.calls.len();
    }
    for e in c.expansions.values() {
        if let Some(d) = e.decls() {
            n.imports += d.uses.len();
            n.macro_paths += d.calls.len();
        }
    }
    for m in c.made.values() {
        n.imports += m.decls.uses.len();
        n.macro_paths += m.decls.calls.len();
    }
    let use_loc = |fragment, index: u32| c.tables.use_locs.get(&fragment).and_then(|locs| locs.get(idx(index)).copied());
    for r in c.done.values() {
        let mpath = c.path_of(r.scope.module).unwrap_or_default().to_string();
        for error in r.scope.errors.iter() {
            match error {
                ScopeError::Import { site, path, segment, why } => {
                    n.unresolved += 1;
                    let fragment = site.expansion.unwrap_or(r.scope.module);
                    let place = use_loc(fragment, site.index).map_or_else(|| mpath.clone(), |loc| at(c, loc));
                    let segment_index = idx(*segment);
                    let seg = path.segments.get(segment_index).copied().unwrap_or("");
                    // The crate the missing name is looked for in: the crate of what the path
                    // before it names, followed through every alias (`extern crate
                    // librocksdb_sys as ffi`: `ffi::x` is looked for in librocksdb-sys); a first
                    // segment is looked for here.
                    let before = &path.segments[..segment_index.min(path.segments.len())];
                    let at_owner = match before.is_empty() {
                        true => None,
                        false => match names.item_at(r.scope.module, blaze_surface::Namespace::Types, blaze_scope::names::Written { kind: path.kind, segments: before }, g()) {
                            Ok(item) => Some(item),
                            Err(e) => {
                                eprintln!("{place}: cannot identify the owner of {}: {e}", show_path(path));
                                None
                            }
                        },
                    };
                    let owner = at_owner.as_ref().map_or(here, |it| it.krate);
                    // Only now, the lookup having failed: another crate's inner record says
                    // whether the name is there and private.
                    let why = match inners.zip(at_owner.as_ref()).filter(|_| owner != here) {
                        Some((inners, it)) => blaze_scope::crate_scope::why_reported(*why, &inners[owner].inner, it.def.key, seg, g())
                            .unwrap_or_else(|e| panic!("crate {owner}'s inner record (asked for `{seg}` of `{}`): {e:?}", show_path(path))),
                        None => *why,
                    };
                    let cause = if f.proc_macro {
                        format!("in a proc-macro crate (its host-side dependencies are not held): import {why:?}")
                    } else if f.out_dir && f.script_missing && owner == here {
                        format!("crate includes an OUT_DIR file its build script writes (not run): import `{seg}` {why:?}")
                    } else if f.cfg_if && *segment == 0 && owner == here {
                        format!("crate calls cfg_if!: first segment `{seg}` {why:?}")
                    } else {
                        let def = defs.of(names, owner, seg);
                        let whose = if owner == here { "this crate" } else { "a dependency" };
                        format!("{} [{whose}]: `{seg}` of `{}` ({why:?})", def_cause(def), show_path(path))
                    };
                    if !f.proc_macro {
                        let end = segment_index.saturating_add(1).min(path.segments.len());
                        misses.push(Miss {
                            krate: here,
                            module: mpath.clone(),
                            place: place.clone(),
                            path: show_path(path),
                            prefix: path.segments[..end].join("::"),
                            seg,
                            binds: path.segments.last().copied().unwrap_or(""),
                            owner,
                            why: format!("{why:?}"),
                            cause: cause.clone(),
                        });
                    }
                    add(causes, format!("[{pkg}] {cause}"), || format!("{place}: use {}", show_path(path)));
                }
                ScopeError::Macro { call, path, why, .. } => {
                    n.macro_unresolved += 1;
                    let src = c.tables.calls.get(call);
                    let place = src.map_or_else(|| mpath.clone(), |src| at(c, src.loc));
                    let last = path.segments.last().copied().unwrap_or("");
                    let first = path.segments.first().copied().unwrap_or("");
                    let shape = src.map(|it| it.kind);
                    let from_proc = f.deps.iter().any(|(name, pm, _)| *pm && *name == first);
                    let cause = if f.proc_macro {
                        format!("in a proc-macro crate (its host-side dependencies are not held): macro {why:?}")
                    } else if from_proc || (matches!(shape, Some(CallShape::Derive | CallShape::Attr)) && !BuiltinDerive::ALL.into_iter().any(|it| it.name() == last)) {
                        format!("a proc macro's (not expanded yet): {} `{last}`", match shape {
                            Some(CallShape::Derive) => "derive",
                            Some(CallShape::Attr) => "attribute",
                            Some(CallShape::FnLike) | None => "macro",
                        })
                    } else if last == "cfg_if" && f.cfg_if {
                        "cfg_if! itself not in scope where it is called".to_string()
                    } else if path.segments.len() > 1 && f.deps.iter().any(|(name, _, _)| *name == first) {
                        format!("names a dependency's macro not found there: `{last}` in `{first}::..` ({why:?})")
                    } else {
                        format!("REAL MISS? macro {why:?}: `{last}`")
                    };
                    add(causes, format!("[{pkg}] {cause}"), || match shape {
                        Some(CallShape::Attr) => format!("{place}: #[{}]", show_path(path)),
                        Some(CallShape::Derive) => format!("{place}: #[derive({})]", show_path(path)),
                        Some(CallShape::FnLike) | None => format!("{place}: {}!", show_path(path)),
                    });
                }
                ScopeError::ExternCrate { name } => {
                    let cause = if f.cfg_if { "extern crate written in a crate that calls cfg_if!".to_string() } else { format!("REAL MISS? extern crate `{name}` not found") };
                    add(causes, format!("[{pkg}] {cause}"), || format!("{mpath}: extern crate {name}"));
                }
                ScopeError::RestrictedNotAncestor { .. } | ScopeError::Duplicate { .. } | ScopeError::WiderReexport { .. }
                | ScopeError::Ambiguous { .. } | ScopeError::Inconsistent { .. } | ScopeError::RecursionLimit { .. }
                | ScopeError::Refused { .. } => {}
            }
        }
    }
    n
}

/// Strip `[pkg] ` to the cause's kind, for the totals.
fn kind_of(cause: &str) -> &str {
    let rest = cause.split_once("] ").map_or(cause, |(_, r)| r);
    let rest = rest.split_once(": `").map_or(rest, |(k, _)| k);
    rest.split_once(" `").map_or(rest, |(k, _)| k)
}

// ---------------------------------------------------------------------------------------------
// The subset.

/// The graph's units in the closure of `roots`' library units, by held edges; ids remapped.
fn subset(graph: &UnitGraph<'static>, roots: &[String]) -> &'static UnitGraph<'static> {
    let units = &graph.units;
    let mut keep = vec![false; units.len()];
    let mut todo: Vec<usize> = units.iter().enumerate().filter(|(_, u)| u.kind == UnitKind::Lib && !u.for_host && roots.iter().any(|r| r == u.name.as_str())).map(|(i, _)| i).collect();
    while let Some(u) = todo.pop() {
        if keep[u] {
            continue;
        }
        keep[u] = true;
        todo.extend(units[u].deps.iter().map(|d| d.unit.index()));
        todo.extend(units[u].build_script.map(UnitId::index));
    }
    let mut at = vec![None; units.len()];
    let mut kept = with alloc = g() { Scratch::from_iter([]) };
    for (i, u) in units.iter().enumerate().filter(|(i, _)| keep[*i]) {
        at[i] = Some(UnitId(must_ok(u32::try_from(kept.len()), "too many retained units")));
        kept.push(u.clone());
    }
    let remap = |id: UnitId| must_some(at[id.index()], "dependency closure includes every referenced unit");
    for u in kept.iter_mut() {
        for d in u.deps.iter_mut() {
            d.unit = remap(d.unit);
        }
        u.build_script = u.build_script.map(remap);
    }
    let packages: std::collections::HashSet<LockId> = kept.iter().map(|unit| unit.package).collect();
    with alloc = g() {
        let meta = Scratch::from_iter(graph.meta.iter().filter(|(id, _)| packages.contains(id)).cloned());
        Box::leak(Box::new(UnitGraph { units: kept, resolver: graph.resolver, meta, left_out: Scratch::from_iter([]) }))
    }
}

/// `--owners`: each owner's heap bytes now and at its own peak; the default zone's are the
/// footprint's rest (with mapped pages written and the runtime's own mappings).
fn print_owners() {
    println!("  heap by owner (MB in use now / at the owner's peak / blocks now):");
    for (at, s) in owners::stats().iter().enumerate() {
        if let Some(s) = s {
            println!("    {:>9.1} / {:>9.1} / {:>10}  {}", metric(count64(s.size_in_use)) / 1e6, metric(count64(s.max_size_in_use)) / 1e6, s.blocks_in_use, owners::NAMES[at]);
        }
    }
    println!("    footprint now {:.1} MB (the rest: the default zone's untagged blocks, written mappings, the macro runtime's mappings)", metric(now_footprint()) / 1e6);
}

fn ms(d: Duration) -> f64 {
    d.as_secs_f64() * 1e3
}

pub(super) fn run() -> blaze_proc_macro::bstd::entry::Exit {
    let heap = blaze_own::Heap::process();
    blaze_proc_macro::bstd::entry::run_with(blaze_proc_macro::bstd::entry::Os::process(), |cx, io| run_names(cx, io, heap))
}

fn run_names(cx: &blaze_proc_macro::bstd::cx::Cx, io: blaze_proc_macro::bstd::io::Io, heap: &'static blaze_own::Heap) -> Result<(), blaze_proc_macro::bstd::fs::HomeError> {
    let args: Vec<String> = std::env::args().collect();
    // The example's build identity (D105), even when invoked via PATH.
    let executable = must_ok(std::env::current_exe(), "locate names executable");
    let own_bytes = std::fs::read(&executable).unwrap_or_else(|e| panic!("{}: {e}", executable.display()));
    let (Some(root), Some(store)) = (args.get(1).map(PathBuf::from), args.get(2).map(PathBuf::from)) else {
        eprintln!("usage: names <workspace dir> <blaze-fetch store folder> [--threads 1,18] [--roots a,b] [--crates] [--tests: each member's library also as a test unit, `test` on, dev-dependencies in scope]");
        std::process::exit(2);
    };
    let flag = |name: &str| args.iter().position(|a| a == name).and_then(|i| args.get(i + 1)).cloned();
    if args.iter().any(|a| a == "--d116-decide") {
        D116_DECIDE.store(true, Ordering::Relaxed);
    }
    let threads: Vec<usize> = flag("--threads").unwrap_or_else(|| "1,18".into()).split(',').map(|t| {
        t.parse::<std::num::NonZeroUsize>().unwrap_or_else(|e| {
            eprintln!("--threads needs positive counts, got {t:?}: {e}");
            std::process::exit(2)
        }).get()
    }).collect();
    let roots: Option<Vec<String>> = flag("--roots").map(|r| r.split(',').map(str::to_string).collect());
    let per_crate = args.iter().any(|a| a == "--crates");
    let by_owner = args.iter().any(|a| a == "--owners");
    if by_owner {
        owners::enable();
    }

    eprintln!("--threads controls file outlining and proc loading. The crate queue runs serially.");
    // The graph.
    let t0 = Instant::now();
    let lock_bytes: &'static [u8] = Box::leak(must_ok(std::fs::read(root.join("Cargo.lock")), "Cargo.lock").into_boxed_slice());
    let lock: &'static Lock<'static> = Box::leak(Box::new(Lock::read(lock_bytes, g()).unwrap_or_else(|e| panic!("Cargo.lock: {e}"))));
    let ws = layout(&root);
    let written = ws.resolver.as_ref().map(|(r, _)| r.as_str());
    let resolver = Resolver::of(written, ws.root_edition).unwrap_or_else(|_| panic!("unknown resolver {written:?}"));
    let mut roots_ids = with alloc = g() { Scratch::from_iter([]) };
    let mut members = Vec::new();
    let mut paths: Vec<blaze_world::CheckoutPath<'static>> = Vec::new();
    for m in ws.members.iter() {
        let Some(id) = lock.named(&m.name).find(|id| matches!(lock.package(*id).source, LockSource::Path)) else {
            println!("member {} is not in Cargo.lock as a path package", m.name.as_str());
            continue;
        };
        roots_ids.push(id);
        members.push((id, Package::from_member(m, g())));
        paths.push(blaze_world::CheckoutPath { id, dir: Box::leak(m.dir.as_str().to_string().into_boxed_str()), kind: blaze_world::PathKind::Member });
    }
    let ask: &'static Ask<'static> = with alloc = g() {
        Box::leak(Box::new(Ask { roots: roots_ids, features: Scratch::from_iter([]), all_features: false, no_default_features: false, tests: args.iter().any(|a| a == "--tests") }))
    };
    let target: &'static TargetDesc<'static> = Box::leak(Box::new(mac()));
    let mut res = Resolution::new(lock, target, target, ask, resolver, g());
    for (id, p) in members {
        res.member(id, p).unwrap_or_else(|e| panic!("{e}"));
    }
    let sources: &'static mut StoreSources<'static, 'static, 'static, Folder> =
        Box::leak(Box::new(StoreSources::new(lock, Folder { records: store.join("records") }, PackView::open_source_put, g()).unwrap_or_else(|e| panic!("{e}"))));
    let whole: &'static UnitGraph<'static> = Box::leak(Box::new(loop {
        match res.pass().unwrap_or_else(|e| panic!("{e}")) {
            Pass::Done(graph) => break graph,
            Pass::Partial(partial) => panic!("no unit graph: the manifests of {:?} are missing", partial.missing()),
            Pass::Need(needs) => {
                for id in needs.iter() {
                    let facts = sources.package(*id).unwrap_or_else(|e| panic!("{e}"));
                    res.package(*id, Some(facts)).unwrap_or_else(|e| panic!("{e}"));
                }
            }
        }
    }));
    let graph_time = t0.elapsed();
    let graph = match &roots {
        Some(r) => subset(whole, r),
        None => whole,
    };

    // The toolchain and the world.
    let t1 = Instant::now();
    let home = must_ok(std::env::var("HOME"), "HOME");
    let bump: Bump<'static> = blaze_own::testing::bump();
    let checkout: &'static Checkout = Box::leak(Box::new(Checkout::new(root.clone())));
    let mut packages = Fetched { store: sources, paths: &paths, lock, alloc: bump };
    // The crate list (blaze-scope's units list) and the toolchain crates it needs.
    let listed: &'static blaze_world::Listed<'static, &'static [u8]> = blaze_own::Box::leak_static(blaze_own::Box::new_in(
        blaze_world::open_list(&mut DirShelf(format!("{home}/{}", blaze_paths::home::TOOLCHAIN)), blaze_toolchain::PINNED, "aarch64-apple-darwin", graph, lock, &mut packages, bump)
            .unwrap_or_else(|e| panic!("{e}")),
        g(),
    ));
    for refused in listed.list.refused.iter() {
        println!("refused       crate {} ({}): {}", listed.list.crates[refused.krate].name, refused.krate, refused.why);
    }
    let tc_time = t1.elapsed();
    let t2 = Instant::now();
    // `--scripts <dir>`: the build scripts' outputs records blaze-proc-macro's `tempo_scripts
    // export` wrote, `<name>@<version>@<host|target>.outputs`, each by the unit it serves.
    let records: Option<blaze_world::ScriptRecords<'static>> = flag("--scripts").map(|dir| {
        let mut given: Vec<(UnitId, &'static [u8])> = Vec::new();
        for (at, unit) in graph.units.iter().enumerate() {
            if unit.build_script.is_none() || !matches!(unit.kind, UnitKind::Lib | UnitKind::ProcMacro) {
                continue;
            }
            let side = if unit.for_host { "host" } else { "target" };
            let path = PathBuf::from(&dir).join(format!("{}@{}@{side}.outputs", unit.name.as_str(), unit.version.as_str()));
            match std::fs::read(&path) {
                Ok(bytes) => given.push((UnitId(must_ok(u32::try_from(at), "unit index exceeds u32")), Box::leak(bytes.into_boxed_slice()))),
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
                Err(e) => panic!("{}: {e}", path.display()),
            }
        }
        let records = blaze_world::ScriptRecords::new(given, g()).unwrap_or_else(|e| panic!("{e}"));
        // A native script's stored files, beside the records in `<dir>/files/<sha256 hex>`.
        let files = PathBuf::from(&dir).join("files");
        let area: &'static blaze_world::StoredFiles = Box::leak(Box::new(blaze_world::StoredFiles::new(files.is_dir().then_some(files), records.stored_digests())));
        let records = records.with_area(area);
        println!("scripts       {} units given their build script's outputs from {dir}", records.len());
        records
    });
    let world = blaze_world::world(graph, lock, listed, &mut packages, checkout, bump).unwrap_or_else(|e| panic!("{e}"));
    if world.crates.is_empty() {
        eprintln!("no crates to resolve for the selected roots");
        std::process::exit(2);
    }
    // The record a crate's task would join (D115 (B)): its unit's, from `--scripts`.
    let given = |c: &blaze_world::Crate<'static>| match (c.script, c.origin) {
        (Script::Read { .. }, blaze_world::Origin::Unit(unit)) => records.as_ref().and_then(|r| r.outputs(unit)),
        (Script::None, _) | (Script::Read { .. }, blaze_world::Origin::Toolchain(_)) => None,
    };
    let world_time = t2.elapsed();
    for used in world.corrections.iter() {
        println!("{used}");
    }
    // `--procs <module store> --procs-out <dir>`: proc macros run through blaze-proc-macro's hook.
    let procs: Option<&'static Procs> = match flag("--procs") {
        Some(store) => {
            let out = flag("--procs-out").unwrap_or_else(|| panic!("--procs needs --procs-out <dir>"));
            let fs_root = blaze_proc_macro::record::open_fs_root_from_io(cx, &io, "/")?;
            let built = procs_of(FsPath::new(&store), FsPath::new(&out), &root, &world, graph, lock, &paths, &mut packages, heap, &fs_root)?;
            let procs: &'static Procs = Box::leak(Box::new(built));
        // Every module compiled or loaded from its compiled record before resolution starts:
        // no worker waits on a compile. With `--records` a module is loaded by the first call
        // a solved crate makes ([`Runtime::load`]): a found crate calls nothing, so a repeat
        // with nothing changed loads none (r19-b: 697.8 ms of a 1069.7 ms run, 0 crates solved).
        if flag("--records").is_none() {
            let workers = threads.iter().copied().max().unwrap_or(1);
            let started = std::time::Instant::now();
            let compiled = procs.procs.load_all(workers).unwrap_or_else(|e| panic!("the proc-macro modules: {e}"));
            println!("procs         {} modules ready on {workers} workers in {:.1} ms, {compiled} compiled", procs.procs.crates().filter(|c| c.2).count(), started.elapsed().as_secs_f64() * 1e3);
        }
        Some(procs)
        }
        None => None,
    };
    let mut bytes = GuardedVec::new_in(g());
    world.write(&mut bytes);
    let digest = blaze_id::ContentId::of("blaze world example inputs", &bytes);
    let held_units = world.crate_of_unit.iter().filter(|c| c.is_some()).count();
    let missing = world.crates.iter().filter(|c| matches!(c.script, Script::Read { .. }) && given(c).is_none()).count();
    let pms = world.crates.iter().filter(|c| c.proc_macro).count();
    println!("workspace     {}", root.display());
    println!("graph         {} units ({} of them crates of the names set), {:.1} ms", graph.units.len(), held_units, ms(graph_time));
    println!(
        "world         {} crates ({} toolchain, {} proc macros, {} resolved without their build script's outputs), toolchain {:.1} ms, inputs {:.1} ms, inputs digest {}",
        world.crates.len(),
        world.toolchain_crates,
        pms,
        missing,
        ms(tc_time),
        ms(world_time),
        blaze_hex::Hex(&digest.0[..4])
    );
    if records.is_some() {
        for c in world.crates.iter().filter(|c| matches!(c.script, Script::Read { .. }) && given(c).is_none()) {
            println!("  without     {} {} ({})", c.package, c.version, c.input.name);
        }
    }

    let shuffle = args.iter().any(|a| a == "--shuffle");
    let kept_dir: Option<PathBuf> = flag("--records").map(PathBuf::from);
    if let Some(dir) = &kept_dir {
        std::fs::create_dir_all(dir).unwrap_or_else(|e| panic!("--records {}: {e}", dir.display()));
    }
    let mut first_records: Option<Vec<(Vec<u8>, Vec<u8>)>> = None;
    for (run, &t) in threads.iter().enumerate() {
        let texts = Timed {
            inner: &world.texts,
            procs,
            start: Instant::now(),
            first: (0..world.crates.len()).map(|_| AtomicU64::new(0)).collect(),
            lines: AtomicU64::new(0),
            bytes: AtomicU64::new(0),
            files: AtomicU64::new(0),
            read: (0..world.crates.len()).map(|_| std::sync::Mutex::new(CheckoutReads::default())).collect(),
        };
        let texts = &texts;
        // Each crate's input with its script's record joined, as its task would (D115 (B)).
        // The crate environments (`OUT_DIR`, `rustc-env` pairs) are not joined here: an
        // `env!`/`include!` of them is refused by name in this example (CrateEnv::joined is
        // the command's, names/scope.rs).
        let mut inputs = world.inputs(g());
        for (input, krate) in inputs.iter_mut().zip(world.crates.iter()) {
            if let Some(outputs) = given(krate) {
                *input = blaze_world::joined(input, outputs, bump);
            }
        }
        let inputs = inputs.as_slice();
        if by_owner {
            println!("threads {t}: before the resolve: footprint {:.1} MB, its peak so far {:.1} MB", metric(now_footprint()) / 1e6, metric(max_footprint()) / 1e6);
            print_owners();
        }
        let start = Instant::now();
        // `--crates`: crate by crate through records on the ready queue, each
        // crate's time from its start to its end.
        let clock = Clock {
            start,
            spans: (0..world.crates.len()).map(|_| (AtomicU64::new(0), AtomicU64::new(0))).collect(),
            decodes: (0..world.crates.len()).map(|_| AtomicU64::new(0)).collect(),
            decoded_bytes: AtomicU64::new(0),
            handed: (0..world.crates.len()).map(|_| AtomicU64::new(0)).collect(),
        };
        let mut by_records = None;
        // `--shuffle`: after the first thread count, ready crates are taken in a shuffled order
        // (a fixed permutation per run): the records must not change.
        let rank: Option<Vec<u32>> = (shuffle && run > 0).then(|| {
            let mut r: Vec<u32> = (0..must_ok(u32::try_from(world.crates.len()), "too many crates to shuffle")).collect();
            let mut s = 0x9e37_79b9_7f4a_7c15u64 ^ count64(run);
            for i in (1..r.len()).rev() {
                s ^= s << 13;
                s ^= s >> 7;
                s ^= s << 17;
                r.swap(i, must_ok(usize::try_from(s % (count64(i) + 1)), "shuffle index exceeds usize"));
            }
            r
        });
        // `--records <folder>`: found or solved, crate by crate; the counts below need every
        // crate's tables, so this run prints what was found and solved and the times only.
        if let Some(dir) = kept_dir.as_ref() {
            let kept = KeptDir {
                dir: dir.clone(),
                root: root.clone(),
                stamps: !args.iter().any(|a| a == "--no-stamps"),
                texts: texts.inner,
                read: &texts.read,
                inputs,
                found: AtomicUsize::new(0),
                find_ns: AtomicU64::new(0),
                read_bytes: AtomicU64::new(0),
                names_bytes: AtomicU64::new(0),
                made_digest: AtomicU64::new(0),
                read_digest: AtomicU64::new(0),
                names_digest: AtomicU64::new(0),
                keeps_names: !args.iter().any(|a| a == "--no-names"),
                keeps_expansions: args.iter().any(|a| a == "--expansions"),
                producers: blaze_ids::producer::Producers::of_build(&own_bytes),
                x_bytes: AtomicU64::new(0),
                x_digest: AtomicU64::new(0),
                solve_again: args.iter().any(|a| a == "--solve-again"),
                outlined: AtomicU64::new(0),
                missed: (0..inputs.len()).map(|_| std::sync::Mutex::new(None)).collect(),
            };
            let ready = blaze_scope::crate_scope::Ready { workers: 1, rank: rank.as_deref(), wait: Duration::from_secs(1200), hooks: &clock };
            let all = blaze_scope::crate_scope::resolve_kept(inputs, world.sysroot, texts, &Threads(t), &ready, &kept, bump);
            let elapsed = start.elapsed();
            let (all, needs) = match all {
                Ok(all) => all,
                Err((at, e)) => {
                    println!("threads {t}: no names after {:.1} ms: crate `{}`: {e:?}", ms(elapsed), inputs[at].name);
                    continue;
                }
            };
            let solved: Vec<usize> = (0..all.len()).filter(|&i| matches!(all[i], blaze_scope::crate_scope::Solved::Solved(_))).collect();
            let work: u64 = clock.spans.iter().map(|(b, e)| e.load(Ordering::Relaxed).saturating_sub(b.load(Ordering::Relaxed))).sum();
            let solve_work: u64 = solved.iter().map(|&i| clock.spans[i].1.load(Ordering::Relaxed).saturating_sub(clock.spans[i].0.load(Ordering::Relaxed))).sum();
            println!(
                "\nthreads {t}: records {}: {} crates in {:.1} ms: found {}, solved {}; work {:.1} ms (solving {:.1} ms; finding {:.1} ms, {} checkout files outlined); files read by solves {}; Need re-entries {needs}; peak footprint so far {:.1} MB",
                dir.display(),
                all.len(),
                ms(elapsed),
                kept.found.load(Ordering::Relaxed),
                solved.len(),
                metric(work) / 1e6,
                metric(solve_work) / 1e6,
                metric(kept.find_ns.load(Ordering::Relaxed)) / 1e6,
                kept.outlined.load(Ordering::Relaxed),
                texts.files.load(Ordering::Relaxed),
                metric(max_footprint()) / 1e6
            );
            println!("threads {t}: read lists written this run: {} bytes", kept.read_bytes.load(Ordering::Relaxed));
            println!("threads {t}: names records written this run: {} bytes", kept.names_bytes.load(Ordering::Relaxed));
            println!(
                "threads {t}: records digest: exports and inner {:016x}, read lists {:016x}, names {:016x}",
                kept.made_digest.load(Ordering::Relaxed),
                kept.read_digest.load(Ordering::Relaxed),
                kept.names_digest.load(Ordering::Relaxed)
            );
            if kept.keeps_expansions {
                println!(
                    "threads {t}: expansions sets written this run: {} bytes, digest {:016x}",
                    kept.x_bytes.load(Ordering::Relaxed),
                    kept.x_digest.load(Ordering::Relaxed)
                );
            }
            parts::print(t);
            if let Some(p) = procs {
                print_procs(t, p);
            }
            stages::print(t);
            let mut slowest: Vec<(u64, usize)> =
                solved.iter().map(|&i| (clock.spans[i].1.load(Ordering::Relaxed).saturating_sub(clock.spans[i].0.load(Ordering::Relaxed)), i)).collect();
            slowest.sort_by(|a, b| b.0.cmp(&a.0).then(a.1.cmp(&b.1)));
            for (ns, i) in slowest.iter().take(10) {
                println!("threads {t}: crate {:<28} {:>9.1} ms ({:.1}% of solving)", inputs[*i].name, metric(*ns) / 1e6, 100.0 * metric(*ns) / metric(solve_work.max(1)));
            }
            // `--question`: ten crates, evenly spaced by index; each solved this run prints its
            // solve's span; then one path in each is resolved through its names record alone,
            // read on that first ask: the time and the bytes decoded per crate.
            if args.iter().any(|a| a == "--question") {
                let samples = inputs.len().min(10);
                let ten: Vec<usize> = (0..samples).map(|i| i * inputs.len() / samples).collect();
                for &i in &ten {
                    if matches!(all[i], blaze_scope::crate_scope::Solved::Solved(_)) {
                        let span = clock.spans[i].1.load(Ordering::Relaxed).saturating_sub(clock.spans[i].0.load(Ordering::Relaxed));
                        println!("question: `{}` solved from scratch in {:.3} ms", inputs[i].name, metric(span) / 1e6);
                    }
                }
                struct Snapshot<'k>(&'k KeptDir<'k>);
                impl blaze_scope::names_record::LoadNames<'static> for Snapshot<'_> {
                    fn load(&self, krate: usize) -> Option<&'static [u8]> {
                        let path = self.0.path(krate).with_extension("names");
                        Some(snapshot(&path).unwrap_or_else(|e| panic!("names record {}: {e}", path.display())))
                    }
                }
                let keys: Vec<blaze_id::CrateItemKey> = inputs.iter().map(|c| c.key).collect();
                let world = blaze_scope::names_record::RecordNames::new(&keys, Snapshot(&kept), g());
                for &i in &ten {
                    let Some(input) = inputs.get(i) else { panic!("missing sample crate {i}") };
                    let before = world.decoded();
                    let start = Instant::now();
                    let record = match world.try_record(i) {
                        Ok(Some(record)) => record,
                        Ok(None) => panic!("no names record for `{}`", input.name),
                        Err(e) => panic!("cannot read names record for `{}`: {e:?}", input.name),
                    };
                    let root = record.root_module();
                    let first = record.scope(root).and_then(|s| s.bindings().next());
                    let name: &str = first.map_or("main", |b| b.name);
                    let segments = [name];
                    let written = blaze_scope::names::Written { kind: blaze_surface::PathKind::Plain, segments: &segments };
                    let answer = blaze_scope::names::path(&world, root, blaze_surface::Namespace::Types, written, g());
                    let took = start.elapsed();
                    let after = world.decoded();
                    println!(
                        "question: `{}` `{name}` -> {:?} in {:.3} ms: record {} bytes read",
                        input.name,
                        answer.map(|r| r.consumed),
                        ms(took),
                        after.bytes - before.bytes
                    );
                }
            }
            let mut whys: BTreeMap<String, Vec<&str>> = BTreeMap::new();
            for &i in &solved {
                let why = kept.missed[i].lock().unwrap_or_else(|p| panic!("miss lock poisoned: {p}")).clone().unwrap_or_else(|| "not asked".into());
                let kind = why.split('`').next().unwrap_or("").trim().to_string();
                whys.entry(if kind.is_empty() { why } else { kind }).or_default().push(inputs[i].name);
            }
            for (why, crates) in &whys {
                println!("  solved because {why}: {} (e.g. {})", crates.len(), crates.iter().take(12).copied().collect::<Vec<_>>().join(", "));
            }
            continue;
        }
        let names = if per_crate {
            let ready = blaze_scope::crate_scope::Ready { workers: 1, rank: rank.as_deref(), wait: Duration::from_secs(1200), hooks: &clock };
            match blaze_scope::crate_scope::resolve_by_records(inputs, world.sysroot, texts, &Threads(t), &ready, bump) {
                Ok((all, needs)) => {
                    let each: Vec<&'static CrateNames<'static>> = all.iter().map(|c| c.names).collect();
                    let names = blaze_scope::resolve::Names::of_crates(inputs, world.sysroot, &each, g()).map_err(|e| e.to_string());
                    by_records = Some((all, needs));
                    names
                }
                Err((at, e)) => Err(format!("crate `{}`: {e:?}", inputs[at].name)),
            }
        } else {
            blaze_scope::resolve::resolve_crates(inputs, world.sysroot, texts, &Threads(t), bump).map_err(|e| e.to_string())
        };
        let elapsed = start.elapsed();
        let names = match names {
            Ok(names) => names,
            Err(e) => {
                println!("threads {t}: no names after {:.1} ms: {e}", ms(elapsed));
                continue;
            }
        };
        // `--ask a,b`: each plain name in the type namespace at the LAST crate's root (the
        // program's), through the names library: what a check of `main`'s head asks first.
        if let Some(asked) = flag("--ask") {
            let asked: &'static str = Box::leak(asked.into_boxed_str());
            let Some(last) = world.crates.len().checked_sub(1) else { panic!("--ask requires a crate") };
            let Some(root) = names.try_root(last) else { panic!("missing root for crate {last}") };
            for name in asked.split(',') {
                let segments = [name];
                let written = blaze_scope::names::Written { kind: blaze_surface::PathKind::Plain, segments: &segments[..] };
                println!("ask `{name}` at the root of `{}`: {:?}", world.crates[last].package, names.path(root, blaze_surface::Namespace::Types, written, g()));
            }
            // The same through each crate's names record read back (`RecordNames`, what the
            // check's front end reads), with `--crates` (the solve that keeps each crate's names).
            if let Some((all, _)) = by_records.as_ref() {
                struct Loaded(Vec<&'static [u8]>);
                impl blaze_scope::names_record::LoadNames<'static> for Loaded {
                    fn load(&self, krate: usize) -> Option<&'static [u8]> {
                        self.0.get(krate).copied()
                    }
                }
                let bytes: Vec<&'static [u8]> = all
                    .iter()
                    .map(|c| blaze_scope::resolve::aligned(&blaze_scope::names_record::encode(blaze_own::testing::arena(), c.names).unwrap_or_else(|e| panic!("encode: {e:?}")), bump))
                    .collect();
                let keys: Vec<blaze_id::CrateItemKey> = all.iter().map(|c| c.names.key).collect();
                let read = blaze_scope::names_record::RecordNames::new(&keys, Loaded(bytes), g());
                for name in asked.split(',') {
                    let segments = [name];
                    let written = blaze_scope::names::Written { kind: blaze_surface::PathKind::Plain, segments: &segments[..] };
                    println!("ask `{name}` through the records: {:?}", blaze_scope::names::path(&read, root, blaze_surface::Namespace::Types, written, g()));
                }
            }
        }
        if let Some(p) = procs {
            print_procs(t, p);
            let findings = p.procs.take_findings();
            let mut by_kind: BTreeMap<String, (usize, String)> = BTreeMap::new();
            for f in &findings {
                let kind = format!("{f:?}").split([' ', '{', '(']).next().unwrap_or("").to_string();
                by_kind.entry(kind).or_insert_with(|| (0, f.to_string())).0 += 1;
            }
            println!("proc findings {} in all", findings.len());
            for (kind, (n, first)) in &by_kind {
                println!("  {n:>6}  {kind}: e.g. {}", first.chars().take(200).collect::<String>());
            }
        }
        {
            // The library's notes, by kind (an expansion's by its note's kind): what was refused.
            let mut by_kind: BTreeMap<String, (usize, String)> = BTreeMap::new();
            for (i, c) in world.crates.iter().enumerate() {
                for note in names.notes(i) {
                    let text = format!("{note:?}");
                    let kind = match text.find("note: ") {
                        Some(at) => format!("Expand {}", text[at + 6..].split([' ', '{', '(']).next().unwrap_or("")),
                        None => text.split([' ', '{', '(']).next().unwrap_or("").to_string(),
                    };
                    by_kind.entry(kind).or_insert_with(|| (0, format!("[{}] {}", c.package, text.chars().take(300).collect::<String>()))).0 += 1;
                }
            }
            println!("notes by kind:");
            for (kind, (n, first)) in &by_kind {
                println!("  {n:>6}  {kind}: e.g. {first}");
            }
            // `--notes-of a,b`: every note of these packages, whole.
            if let Some(of) = flag("--notes-of") {
                for (i, c) in world.crates.iter().enumerate() {
                    if of.split(',').any(|p| p == c.package) {
                        for note in names.notes(i) {
                            println!("  note [{}] {note:?}", c.package);
                        }
                    }
                }
            }
        }
        let end_ns = nanos(texts.start.elapsed());
        // Each crate's time: from its first read to the next first read after it.
        let mut firsts: Vec<(u64, usize)> = texts.first.iter().enumerate().map(|(i, f)| (f.load(Ordering::Relaxed), i)).filter(|(f, _)| *f != 0).collect();
        firsts.sort();
        let mut took = vec![0u64; world.crates.len()];
        for w in 0..firsts.len() {
            let next = firsts.get(w + 1).map_or(end_ns, |it| it.0);
            took[firsts[w].1] = next.saturating_sub(firsts[w].0);
        }
        if by_records.is_some() {
            for (i, (b, e)) in clock.spans.iter().enumerate() {
                took[i] = e.load(Ordering::Relaxed).saturating_sub(b.load(Ordering::Relaxed));
            }
        }
        let mut total = Counts::default();
        // Inside proc-macro crates: not asked (their host-side dependencies are not held: the
        // bootstrap tool compiles them today), so not counted as unresolved.
        let mut in_macro_crates = Counts::default();
        let mut causes = Causes::new();
        let mut misses: Vec<Miss> = Vec::new();
        let mut defs = Defs::default();
        let mut rows = Vec::new();
        // Each crate: whether it includes an `OUT_DIR` file its build script cannot write yet.
        let mut waits: Vec<bool> = Vec::with_capacity(world.crates.len());
        for (i, c) in world.crates.iter().enumerate() {
            let Some(cn) = names.try_krate(i) else { panic!("missing names for `{}` at {i}", c.package) };
            let mut facts = Facts { proc_macro: c.proc_macro, script_missing: matches!(c.script, Script::Read { .. }) && given(c).is_none(), out_dir: false, cfg_if: false, deps: Vec::new() };
            for call in cn.tables.calls.values() {
                facts.out_dir |= call.name == "include" && call.input.contains("OUT_DIR");
                facts.cfg_if |= call.name == "cfg_if";
            }
            facts.deps = c.input.deps.iter().map(|(n, d)| (*n, world.crates[*d].proc_macro, *d)).collect();
            let tag = if i < idx(world.toolchain_crates) { format!("toolchain {}", c.package) } else { c.package.to_string() };
            waits.push(facts.out_dir && facts.script_missing);
            let n = count(&names, by_records.as_ref().map(|(all, _)| &all[..]), i, &mut defs, &facts, &tag, &mut causes, &mut misses);
            let into = if c.proc_macro { &mut in_macro_crates } else { &mut total };
            into.modules += n.modules;
            into.imports += n.imports;
            into.unresolved += n.unresolved;
            into.macro_paths += n.macro_paths;
            into.macro_unresolved += n.macro_unresolved;
            rows.push((took[i], c.package, c.version, n));
        }
        println!("\nthreads {t}: {} crates resolved in {:.1} ms; files read {}, {} lines, {:.1} MB; peak footprint so far {:.1} MB", world.crates.len(), ms(elapsed), texts.files.load(Ordering::Relaxed), texts.lines.load(Ordering::Relaxed), metric(texts.bytes.load(Ordering::Relaxed)) / 1e6, metric(max_footprint()) / 1e6);
        if by_owner {
            print_owners();
        }
        println!("  total: modules {}, imports {}, unresolved imports {}, macro paths {}, unresolved macro paths {}", total.modules, total.imports, total.unresolved, total.macro_paths, total.macro_unresolved);
        println!(
            "  not asked: inside macro crates: modules {}, imports {} ({} not found), macro paths {} ({} not found)",
            in_macro_crates.modules, in_macro_crates.imports, in_macro_crates.unresolved, in_macro_crates.macro_paths, in_macro_crates.macro_unresolved
        );
        if let Some((all, needs)) = &by_records {
            // The work, and the floor of the wall time at any worker count: the longest chain
            // of crates each waiting on the one before (its dependencies and the sysroot crates
            // before it in the graph's order, as the ready queue has it).
            let order = names.graph().order();
            let mut pos = vec![0usize; order.len()];
            for (p, id) in order.iter().enumerate() {
                pos[id.index()] = p;
            }
            let sys: Vec<usize> = world.sysroot.all().into_iter().flatten().map(|s| s.index()).collect();
            let mut path = vec![0u64; order.len()];
            let mut via = vec![usize::MAX; order.len()];
            for id in order {
                let at = id.index();
                let waits = inputs[at].deps.iter().map(|&(_, d)| d).chain(sys.iter().copied().filter(|&s| s != at && pos[s] < pos[at]));
                let best = waits.max_by_key(|&d| (path[d], usize::MAX - d));
                path[at] = took[at] + best.map_or(0, |d| path[d]);
                via[at] = best.unwrap_or(usize::MAX);
            }
            let sum: u64 = took.iter().sum();
            let end = (0..order.len()).max_by_key(|&i| path[i]).unwrap_or(0);
            let mut chain = Vec::new();
            let mut at = end;
            while at != usize::MAX {
                chain.push(format!("{} {:.0}", world.crates[at].package, metric(took[at]) / 1e6));
                at = via[at];
            }
            chain.reverse();
            println!("  ready queue (1 worker, up to {t} outline threads): wall {:.1} ms; work (sum of per-crate times) {:.1} ms; critical path {:.1} ms over {} crates; Need re-entries {needs}", ms(elapsed), metric(sum) / 1e6, metric(path[end]) / 1e6, chain.len());
            println!("  critical path (crate ms): {}", chain.join(" > "));
            let decodes: u64 = clock.decodes.iter().map(|d| d.load(Ordering::Relaxed)).sum();
            let core = world.sysroot.core.map_or(0, |c| clock.decodes[c.index()].load(Ordering::Relaxed));
            let most = (0..clock.decodes.len()).max_by_key(|&i| clock.decodes[i].load(Ordering::Relaxed)).unwrap_or(0);
            let handed: u64 = clock.handed.iter().map(|d| d.load(Ordering::Relaxed)).sum();
            let core_handed = world.sysroot.core.map_or(0, |c| clock.handed[c.index()].load(Ordering::Relaxed));
            println!(
                "  record decodes: {decodes} over {} records, {:.1} MB decoded; core's {core}; most: {} {}; records handed to readers {handed} (core's {core_handed})",
                clock.decodes.len(),
                metric(clock.decoded_bytes.load(Ordering::Relaxed)) / 1e6,
                world.crates[most].package,
                clock.decodes[most].load(Ordering::Relaxed)
            );
            let (exports, inner): (usize, usize) = all.iter().fold((0, 0), |(e, i), c| (e + c.record.len(), i + c.inner.len()));
            println!("  records: exports {exports} bytes, inner {inner} bytes");
            let mut sizes: Vec<(usize, usize, usize)> = all.iter().enumerate().map(|(i, c)| (c.record.len() + c.inner.len(), c.record.len(), i)).collect();
            sizes.sort_by(|a, b| b.cmp(a));
            println!("  ten largest (exports + inner): {}", sizes.iter().take(10).map(|(_, e, i)| format!("{} {}+{}", world.crates[*i].package, e, all[*i].inner.len())).collect::<Vec<_>>().join(", "));
            // Busy workers over time: the mean of in-flight crates (work / wall).
            println!("  mean busy queue workers {:.2} of 1", metric(sum) / metric(nanos(elapsed).max(1)));
            let bytes: Vec<(Vec<u8>, Vec<u8>)> = all.iter().map(|c| (c.record.to_vec(), c.inner.to_vec())).collect();
            match &first_records {
                None => first_records = Some(bytes),
                Some(before) => {
                    let unequal: Vec<String> = before
                        .iter()
                        .zip(bytes.iter())
                        .enumerate()
                        .filter(|(_, (a, b))| a != b)
                        .map(|(i, (a, b))| format!("{} (exports {}, inner {})", world.crates[i].package, if a.0 == b.0 { "equal" } else { "DIFFER" }, if a.1 == b.1 { "equal" } else { "DIFFER" }))
                        .collect();
                    println!("  records unequal to the first run's ({} workers{}): {} of {} {:?}", t, if rank.is_some() { ", shuffled" } else { "" }, unequal.len(), bytes.len(), unequal);
                }
            }
        }
        let mut by_time = rows.clone();
        by_time.sort_by(|a, b| b.0.cmp(&a.0));
        println!("  slowest crates:");
        for (ns, pkg, ver, n) in by_time.iter().take(15) {
            println!("    {:>9.1} ms  {pkg} {ver}: modules {}, imports {}, unresolved {}, macro paths {}, unresolved {}", metric(*ns) / 1e6, n.modules, n.imports, n.unresolved, n.macro_paths, n.macro_unresolved);
        }
        if per_crate {
            println!("  per crate:");
            for (ns, pkg, ver, n) in &rows {
                println!("    {pkg} {ver}: {:.1} ms, modules {}, imports {}, unresolved {}, macro paths {}, unresolved {}", metric(*ns) / 1e6, n.modules, n.imports, n.unresolved, n.macro_paths, n.macro_unresolved);
            }
        }
        let mut kinds: BTreeMap<String, (usize, String)> = BTreeMap::new();
        for (cause, (n, place)) in &causes {
            let side = if cause.starts_with("[toolchain ") { "toolchain crates: " } else { "project's crates: " };
            let e = kinds.entry(format!("{side}{}", kind_of(cause))).or_insert_with(|| (0, format!("{cause}: {place}")));
            e.0 += n;
        }
        let mut kinds: Vec<_> = kinds.into_iter().collect();
        kinds.sort_by(|a, b| b.1.0.cmp(&a.1.0));
        println!("  unresolved by cause:");
        for (kind, (n, example)) in &kinds {
            println!("    {n:>7}  {kind}\n             e.g. {example}");
        }
        let mut detail: Vec<_> = causes.iter().filter(|(c, _)| c.contains("REAL MISS")).collect();
        detail.sort_by(|a, b| b.1.0.cmp(&a.1.0));
        println!("  possible real misses, largest first:");
        for (cause, (n, place)) in detail.iter().take(40) {
            println!("    {n:>7}  {cause}\n             at {place}");
        }
        // Every unresolved import (outside proc-macro crates), with its root: the first
        // unresolved name it depends on, followed through the crates it was looked up in.
        let roots = roots_of(&misses);
        let pkg = |k: usize| world.crates[k].package;
        println!("  unresolved imports ({}), crate | module | path | failing segment | reason | root:", misses.len());
        for (m, &r) in misses.iter().zip(&roots) {
            let root = &misses[r];
            println!(
                "    miss {} | {} | {} | {} | {} | {}  root: {} `{}` ({})  at {}",
                pkg(m.krate),
                m.module,
                m.path,
                m.seg,
                m.why,
                m.cause,
                pkg(root.owner),
                root.prefix,
                pkg(root.krate),
                m.place
            );
        }
        // Roots by (crate looked in, path up to the failing segment's module).
        let mut by_root: BTreeMap<(String, String), (usize, String)> = BTreeMap::new();
        for &r in &roots {
            let root = &misses[r];
            // A first segment that failed is its own root (`addr2line`), else its module.
            let module = root.prefix.rsplit_once("::").map_or(root.prefix.as_str(), |(m, _)| m).to_string();
            let e = by_root.entry((pkg(root.owner).to_string(), module)).or_insert_with(|| (0, format!("{} in {}: {}", root.path, pkg(root.krate), root.cause)));
            e.0 += 1;
        }
        // Two columns, from the root's cause: a miss waits on a build script when its root is
        // looked up in (or written in) a crate that includes an `OUT_DIR` file its script cannot
        // write yet; the crate looked in is the one the path names, aliases followed (`count`).
        let waiting_root = |r: usize| {
            let root = &misses[r];
            waits[root.owner] || waits[root.krate]
        };
        let waiting = roots.iter().filter(|&&r| waiting_root(r)).count();
        let mut named: Vec<&str> = (0..world.crates.len()).filter(|&i| waits[i]).map(|i| world.crates[i].package).collect();
        named.sort_unstable();
        named.dedup();
        println!(
            "  unresolved imports in two columns: ours to fix {} | waiting on a build script that cannot run yet {} (named: {})",
            misses.len() - waiting,
            waiting,
            named.join(", ")
        );
        let mut by_root: Vec<_> = by_root.into_iter().collect();
        by_root.sort_by(|a, b| b.1.0.cmp(&a.1.0).then_with(|| a.0.cmp(&b.0)));
        println!("  roots ({}), by imports taken down:", by_root.len());
        for ((owner, module), (n, example)) in &by_root {
            println!("    root {n:>5}  {owner} `{module}`  e.g. {example}");
        }
    }
    let (files, bytes) = checkout.read_so_far();
    println!("\ncheckout read {files} files, {:.1} MB; peak footprint {:.1} MB; total {:.1} ms", metric(count64(bytes)) / 1e6, metric(max_footprint()) / 1e6, ms(t0.elapsed()));
    Ok(())
}
}
