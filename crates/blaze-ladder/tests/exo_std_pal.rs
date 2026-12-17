//! End-to-end verification of the Exokernel `std` PAL (`target_os = "exo"`) and the
//! host-side `std::os::exo::attach_exo_env` + `HostHooks` stdio bridge.
//!
//! Overlays the repository's `library/std` directly on top of the installed toolchain shelf so
//! changes to `library/std` are resolved, type-checked, borrow-checked, and JIT-executed
//! without needing to recut or publish a toolchain shelf.

#[path = "support/assertions.rs"]
pub mod assertions;
use assertions::{must_ok, must_some};

use std::collections::BTreeMap;
use std::path::Path;

use blaze_ladder::argv::Argv;
use blaze_ladder::crates::{DirShelf, Inputs, Texts, Toolchain, UserCrate};
use blaze_ladder::front2::program::Front2Program;
use blaze_ladder::front2::project::{BodyRef, ProjectWorld};
use blaze_ladder::front2::project_records::{Listing, list_crate_with};
use blaze_ladder::refusal::SourceFile;
use blaze_ladder::run::{Given, build_with, ran_built_given};
use blaze_own::Alloc;
use blaze_scope::graph::{CrateId, Sysroot};
use blaze_scope::resolve::{CrateInput, Names, SourceTexts, resolve_crates};
use blaze_scope::task::Serial;

fn walk_std_files(root: &Path, dir: &Path, out: &mut BTreeMap<String, String>) {
    let mut entries: Vec<_> = std::fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("read_dir {}: {e}", dir.display()))
        .map(|e| must_ok(e, "dir entry"))
        .collect();
    entries.sort_by_key(|e| e.file_name());
    for entry in entries {
        let path = entry.path();
        if path.is_dir() {
            walk_std_files(root, &path, out);
        } else if path.extension().is_some_and(|ext| ext == "rs") {
            let rel = must_ok(path.strip_prefix(root), "strip prefix");
            let key = format!("std/{}", rel.to_string_lossy().replace('\\', "/"));
            let text = std::fs::read_to_string(&path)
                .unwrap_or_else(|e| panic!("read {}: {e}", path.display()));
            out.insert(key, text);
        }
    }
}

/// Recursively loads every `.rs` file under `library/std` keyed by its pack path (`std/...`).
fn load_disk_std_files() -> BTreeMap<String, String> {
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let std_dir = manifest_dir.join("../../library/std");
    assert!(std_dir.is_dir(), "expected library/std at {}", std_dir.display());
    let mut out = BTreeMap::new();
    walk_std_files(&std_dir, &std_dir, &mut out);
    out
}

struct WithDiskStd<'t> {
    base: &'t Texts<'t>,
    std_krate: usize,
    std_files: &'t BTreeMap<String, String>,
}

impl<'t> SourceTexts<'t> for WithDiskStd<'t> {
    fn read(&self, krate: usize, path: &str) -> Option<&'t str> {
        if krate == self.std_krate {
            let inner = path.strip_prefix("/toolchain/").and_then(|rest| rest.split_once('/'));
            if let Some(text) = inner.and_then(|(_, path)| self.std_files.get(path)) {
                return Some(text.as_str());
            }
        }
        self.base.read(krate, path)
    }
}

/// Type-checks and borrow-checks every body (free fn, impl/trait method, const/static
/// initializer) in `std` whose module path matches `module_filter`.
fn check_std_modules(
    names: &Names<'_>,
    std_krate: usize,
    sources: &[SourceFile<'_>],
    module_filter: impl Fn(&str) -> bool,
) -> usize {
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let frame = must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "infer frame");
    let mut world = ProjectWorld::new(names, &frame, sources, alloc)
        .unwrap_or_else(|e| panic!("ProjectWorld::new: {e}"));

    let listed = list_crate_with(names, std_krate, Listing::FnsAndInitializers, alloc);
    let k = names.krate(std_krate);
    let mut checked = 0usize;
    let mut failures = Vec::new();

    for entry in listed.iter() {
        let key = match entry.body {
            BodyRef::Free(k) => k,
            BodyRef::Member { container, .. } => container,
        };
        let Some(module) = names.module_of(key) else {
            continue;
        };
        let Some(mod_path) = k.path_of(module) else {
            continue;
        };
        if !module_filter(mod_path) {
            continue;
        }
        let label = match entry.body {
            BodyRef::Free(k) => {
                let n = names.item_text(k).and_then(|t| t.name).unwrap_or("<const/anon>");
                format!("{mod_path}::{n}")
            }
            BodyRef::Member { name, .. } => format!("{mod_path}::{name}"),
        };
        let (types, borrows) = world.check_borrows(entry.body, alloc);
        if !types.is_clean() {
            failures.push(format!("{label}: typeck not clean: {types:?}"));
        } else if !borrows.is_clean() {
            failures.push(format!("{label}: borrowck not clean: {borrows:?}"));
        } else {
            checked += 1;
        }
    }

    assert!(
        failures.is_empty(),
        "std module check failures ({}):\n{}",
        failures.len(),
        failures.join("\n")
    );
    assert!(checked > 0, "expected at least one matching std body to be checked");
    checked
}

const HOST_BRIDGE_PROGRAM: &str = r#"
use std::collections::HashMap;
use std::hash::{BuildHasher, RandomState};
use std::io::{self, Write};
use std::os::exo::{
    EXO_ABI_VERSION, EXO_MEM_ALLOC, EXO_MEM_CACHE, EXO_MEM_CAS, EXO_MEM_CLONE_COW, EXO_MEM_FREE,
    EXO_MEM_FREEZE, EXO_MEM_MAP_CAS, EXO_MEM_RESIZE, EXO_MEM_STATE, ExoAttachError, ExoCqe, ExoEnv,
    ExoHostTable, ExoSqe, attach_exo_env,
};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

fn zeroed_env() -> ExoEnv {
    ExoEnv {
        host_ctx: core::ptr::null_mut(),
        now_ms: 1_700_000_000_250,
        fencing_epoch: 7,
        fuel_remaining: 1_000_000,
        self_cap: 42,
        parent_cap: 1,
        cpu_pressure_bps: 0,
        mem_pressure_bps: 0,
        mem_reclaim_req: 0,
        cache_bytes_granted: 0,
        price_fuel_per_m: 0,
        price_mem_gb_sec: 0,
        price_net_gb: 0,
        price_interruptible_bps: 0,
        sq_entries: core::ptr::null_mut(),
        cq_entries: core::ptr::null(),
        sq_head: 0,
        sq_tail: 0,
        sq_mask: 0,
        cq_head: 0,
        cq_tail: 0,
        cq_mask: 0,
        last_mem_ptr: 0,
        last_mem_len: 0,
        last_mem_cap: 0,
        reserved0: 0,
        last_cas_hash: [0u8; 32],
        inbox_ptr: core::ptr::null_mut(),
        inbox_cap: 0,
        reserved1: 0,
        user_state_ptr: 0,
        user_state_cap: 0,
        reserved2: 0,
        rng_seed: [
            0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07,
            0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f,
            0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17,
            0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e, 0x1f,
        ],
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn main(_argc: i32, _argv: *const *const u8) -> i32 {
    // 1. Exact ABI layout & constants.
    if EXO_ABI_VERSION != 1 { return 1; }
    if core::mem::size_of::<ExoSqe>() != 64 { return 2; }
    if core::mem::size_of::<ExoCqe>() != 32 { return 3; }
    if core::mem::size_of::<ExoHostTable>() != 24 { return 4; }
    if core::mem::size_of::<ExoEnv>() != 256 { return 5; }
    if EXO_MEM_ALLOC != 0 || EXO_MEM_RESIZE != 1 || EXO_MEM_FREE != 2 || EXO_MEM_CLONE_COW != 6 {
        return 6;
    }
    if EXO_MEM_STATE != 0 || EXO_MEM_CACHE != 1 || EXO_MEM_CAS != 2 {
        return 7;
    }
    if EXO_MEM_FREEZE != 4 || EXO_MEM_MAP_CAS != 5 {
        return 8;
    }

    // 2. Null env rejected cleanly.
    if attach_exo_env(core::ptr::null(), false).unwrap_err() != ExoAttachError::NullEnv {
        return 10;
    }

    // 3. Attach real ExoEnv and verify deterministic clocks, env, fs, proc, net, stdio, rng.
    let mut env = zeroed_env();
    let env_ptr: *mut ExoEnv = &raw mut env;

    let rand_a: u64 = {
        let guard = match attach_exo_env(env_ptr, false) {
            Ok(g) => g,
            Err(_) => return 11,
        };

        // Wall clock & monotonic clock reflect env.now_ms with zero syscalls.
        let wall0 = match SystemTime::now().duration_since(UNIX_EPOCH) {
            Ok(d) => d,
            Err(_) => return 12,
        };
        if wall0 != Duration::from_millis(1_700_000_000_250) {
            return 13;
        }
        let mono0 = Instant::now();
        unsafe { (*env_ptr).now_ms = 1_700_000_001_500; }
        let mono1 = Instant::now();
        if mono1.duration_since(mono0) != Duration::from_millis(1_250) {
            return 14;
        }
        let wall1 = match SystemTime::now().duration_since(UNIX_EPOCH) {
            Ok(d) => d,
            Err(_) => return 15,
        };
        if wall1 != Duration::from_millis(1_700_000_001_500) {
            return 16;
        }

        // Isolated environment: starts empty (no host env leaks), supports set/get/unset.
        if std::env::vars_os().count() != 0 {
            return 17;
        }
        unsafe { std::env::set_var("EXO_TENANT", "alpha"); }
        if std::env::var("EXO_TENANT").ok().as_deref() != Some("alpha") {
            return 18;
        }
        if std::env::vars_os().count() != 1 {
            return 19;
        }
        unsafe { std::env::remove_var("EXO_TENANT"); }
        if std::env::var("EXO_TENANT").is_ok() {
            return 20;
        }

        // Host filesystem, process spawn, and network denied with PermissionDenied.
        match std::fs::read("/etc/hosts") {
            Err(e) if e.kind() == io::ErrorKind::PermissionDenied => {}
            _ => return 21,
        }
        match std::process::Command::new("/bin/echo").arg("hi").spawn() {
            Err(e) if e.kind() == io::ErrorKind::PermissionDenied => {}
            _ => return 22,
        }
        match std::net::TcpStream::connect("1.1.1.1:80") {
            Err(e) if e.kind() == io::ErrorKind::PermissionDenied => {}
            _ => return 23,
        }

        // Stdout & stderr captured without OS write syscalls.
        let _ = write!(io::stdout(), "hello-exo\n");
        let _ = io::stdout().flush();
        let _ = write!(io::stderr(), "warn-exo\n");
        let _ = io::stderr().flush();
        if guard.take_stdout() != b"hello-exo\n" {
            return 24;
        }
        if guard.take_stderr() != b"warn-exo\n" {
            return 25;
        }
        if !guard.take_stdout().is_empty() || !guard.take_stderr().is_empty() {
            return 26;
        }

        // Deterministic HashMap / RandomState seeded from (self_cap, fencing_epoch, now_ms).
        let rs = RandomState::new();
        let mut map: HashMap<u32, u32> = HashMap::new();
        map.insert(1, 100);
        if map.get(&1).copied() != Some(100) {
            return 27;
        }
        rs.hash_one(0x1234_5678u64)
    };

    // Re-attaching with identical initial (self_cap, fencing_epoch, now_ms) yields identical hash.
    unsafe { (*env_ptr).now_ms = 1_700_000_000_250; }
    let rand_b: u64 = {
        let _guard = match attach_exo_env(env_ptr, false) {
            Ok(g) => g,
            Err(_) => return 28,
        };
        let rs = RandomState::new();
        rs.hash_one(0x1234_5678u64)
    };
    if rand_a != rand_b {
        return 29;
    }

    0
}
"#;

#[test]
fn exo_std_host_bridge_typechecks_and_runs() {
    let home = must_ok(std::env::var("HOME"), "HOME is set");
    let shelf = format!("{home}/{}", blaze_paths::home::TOOLCHAIN);
    let tc = Toolchain::open(&mut DirShelf::new(shelf.clone()))
        .unwrap_or_else(|e| panic!("open toolchain at {shelf}: {e}"));

    let std_files = load_disk_std_files();
    let user_files = [("/exo_app/src/main.rs".to_string(), HOST_BRIDGE_PROGRAM.to_string())];
    let edition = must_ok(edition::PackageEdition::of_manifest("2024"), "edition 2024");
    let user = UserCrate {
        name: "exo_app",
        dir: "/exo_app/",
        root: "/exo_app/src/main.rs",
        files: &user_files,
        edition,
        panic: blaze_build::Panic::Unwind,
    };
    let inputs = Inputs::new(&user, &tc).unwrap_or_else(|e| panic!("Inputs::new: {e}"));
    let crates: Vec<CrateInput<'_>> = inputs.crates();
    let at = |name: &str| crates.iter().position(|c| c.name == name).map(|i| CrateId(must_ok(u32::try_from(i), "crate index")));
    let std_idx = must_some(crates.iter().position(|c| c.name == "std"), "std crate");
    let sysroot = Sysroot {
        core: at("core"),
        alloc: at("alloc"),
        std: at("std"),
        proc_macro: at("proc_macro"),
        bstd: at("bstd"),
    };
    let texts = WithDiskStd { base: inputs.texts(), std_krate: std_idx, std_files: &std_files };
    let names = resolve_crates(&crates, sysroot, &texts, &Serial, blaze_own::testing::bump())
        .unwrap_or_else(|e| panic!("resolve_crates (host): {e}"));

    let sources = [SourceFile { path: "src/main.rs", text: HOST_BRIDGE_PROGRAM }];
    let checked = check_std_modules(&names, std_idx, &sources, |m| {
        m.contains("os::exo")
            || m.contains("exo_abi")
            || m.ends_with("sys::stdio::unix")
            || m.ends_with("sys::provider::caps")
    });
    println!("host std exo+caps+stdio items typeck+borrowck clean: {checked} bodies");

    // Compile and JIT-execute HOST_BRIDGE_PROGRAM against the overlaid `library/std`.
    let frame = must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "program frame");
    let mut left_out = Vec::new();
    let mut program = Front2Program::survey(&names, &frame, &sources, &mut left_out, Alloc::global())
        .unwrap_or_else(|e| panic!("Front2Program::survey: {e}"));
    assert!(
        program.own_left_out().is_none(),
        "user program item left out: {:?}",
        program.own_left_out()
    );
    let built = build_with(&mut program, blaze_build::OverflowChecks::On, Alloc::global())
        .unwrap_or_else(|e| panic!("build_with: {e}"));
    let heap = blaze_own::testing::heap();
    let argv = must_ok(Argv::new_in("exo_app", &[], heap.alloc()), "argv");
    let ran = ran_built_given(built, Given { host: None, args: Some(argv.c()) }, heap.shared())
        .unwrap_or_else(|e| panic!("ran_built_given: {e}"));
    drop(argv);
    assert_eq!(
        ran.status, 0,
        "HOST_BRIDGE_PROGRAM failed assertion step {}",
        ran.status
    );
    println!("HOST_BRIDGE_PROGRAM JIT execution passed (exit 0)");
}

#[test]
fn exo_target_os_pal_resolves_and_typechecks() {
    let home = must_ok(std::env::var("HOME"), "HOME is set");
    let shelf = format!("{home}/{}", blaze_paths::home::TOOLCHAIN);
    let tc = Toolchain::open(&mut DirShelf::new(shelf.clone()))
        .unwrap_or_else(|e| panic!("open toolchain at {shelf}: {e}"));

    let std_files = load_disk_std_files();
    let user_src = "fn main() {}\n";
    let user_files = [("/exo_guest/src/main.rs".to_string(), user_src.to_string())];
    let edition = must_ok(edition::PackageEdition::of_manifest("2024"), "edition 2024");
    let user = UserCrate {
        name: "exo_guest",
        dir: "/exo_guest/",
        root: "/exo_guest/src/main.rs",
        files: &user_files,
        edition,
        panic: blaze_build::Panic::Abort,
    };
    let inputs = Inputs::new(&user, &tc).unwrap_or_else(|e| panic!("Inputs::new: {e}"));
    let mut crates: Vec<CrateInput<'_>> = inputs.crates();
    let at = |name: &str| crates.iter().position(|c| c.name == name).map(|i| CrateId(must_ok(u32::try_from(i), "crate index")));
    let std_idx = must_some(crates.iter().position(|c| c.name == "std"), "std crate");
    let sysroot = Sysroot {
        core: at("core"),
        alloc: at("alloc"),
        std: at("std"),
        proc_macro: at("proc_macro"),
        bstd: at("bstd"),
    };

    // Build a `target_os = "exo"` cfg slice for `std` (removing unix/apple/macos atoms).
    let exo_cfg: Vec<(&'static str, Option<&'static str>)> = crates[std_idx]
        .cfg
        .iter()
        .copied()
        .filter(|&(k, _)| {
            !matches!(
                k,
                "unix"
                    | "target_family"
                    | "target_os"
                    | "target_vendor"
                    | "target_thread_local"
                    | "target_has_threads"
            )
        })
        .map(|(k, v)| {
            let ks: &'static str = Box::leak(k.to_owned().into_boxed_str());
            let vs: Option<&'static str> = v.map(|s| &*Box::leak(s.to_owned().into_boxed_str()));
            (ks, vs)
        })
        .chain([("target_os", Some("exo")), ("target_vendor", Some("unknown"))])
        .collect();
    let exo_cfg: &'static [(&'static str, Option<&'static str>)] =
        Box::leak(exo_cfg.into_boxed_slice());
    crates[std_idx].cfg = exo_cfg;

    let texts = WithDiskStd { base: inputs.texts(), std_krate: std_idx, std_files: &std_files };
    let names = resolve_crates(&crates, sysroot, &texts, &Serial, blaze_own::testing::bump())
        .unwrap_or_else(|e| panic!("resolve_crates (target_os = \"exo\"): {e}"));

    let sources = [SourceFile { path: "src/main.rs", text: user_src }];
    let checked = check_std_modules(&names, std_idx, &sources, |m| {
        m.contains("::exo") || m.contains("exo_abi") || m.ends_with("sys::exit")
    });
    println!("target_os=\"exo\" std PAL items typeck+borrowck clean: {checked} bodies");
    assert!(checked >= 25, "expected >=25 target_os=exo PAL bodies checked, got {checked}");
}
