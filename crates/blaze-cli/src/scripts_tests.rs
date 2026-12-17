//! A macro-side build-script run is answered from its own side's rows and made with its own
//! side's cfg (decision D115, ruling (2)).

use blaze_build_script::guarded::GuardedVec;
use blaze_build_script::pinned::TEMPO;
use blaze_build_script::probe::Table;
use blaze_build_script::probe_ask::{Ask, By, Verdict, answer, classify};
use blaze_manifest::lock::LockId;
use blaze_own::Alloc;
use blaze_unit_graph::{Resolver, Text, Unit, UnitDep, UnitGraph, UnitId, UnitKind};
use blaze_world::Side;
use edition::PackageEdition;

use super::{MACRO_TARGET, links_closure, side_atoms};

/// A side's pinned rows and ships facts as the shared setup makes them (blaze-world
/// `script_setting::pinned_table`, which `probe_table` sorts with the feature listings), sorted.
fn pinned_table<'a, 's>(side: Side, shipped: impl Iterator<Item = &'s str> + Clone, alloc: Alloc<'a>) -> GuardedVec<'a, blaze_build_script::probe::Row> {
    let triple = match side {
        Side::Target => crate::graph::TRIPLE,
        Side::Macro => MACRO_TARGET,
    };
    let mut rows = blaze_world::script_setting::pinned_table(triple, shipped, alloc);
    rows.sort_by(|a, b| a.key.cmp(&b.key));
    rows
}

fn t(s: &str) -> Text<'static> {
    Text::from_str_in(s, blaze_own::testing::heap().alloc())
}

/// One unit of package `name` (its own lock entry `package`), with `deps` by unit index.
fn unit(package: u32, name: &str, kind: UnitKind<'static>, deps: &[u32], build_script: Option<u32>, links: Option<&str>) -> Unit<'static> {
    let alloc = blaze_own::testing::heap().alloc();
    let d = with alloc = alloc {
        blaze_unit_graph::Scratch::from_iter(deps.iter().map(|&u| UnitDep { name: t("dep"), unit: UnitId(u) }))
    };
    Unit {
        package: LockId(package),
        name: t(name),
        version: t("1.0.0"),
        kind,
        for_host: false,
        feature_side: blaze_unit_graph::HostFeatureSide::Target,
        edition: PackageEdition::of_manifest("2021").expect("an edition"),
        crate_name: t(name),
        root: t("src/lib.rs"),
        features: blaze_unit_graph::scratch(alloc),
        cfg: blaze_unit_graph::scratch(alloc),
        deps: d,
        build_script: build_script.map(UnitId),
        links: links.map(t),
    }
}

/// A links graph: `a`'s script (0) is given `b`'s metadata (`links = "b"`, script 2); `b` depends
/// on `c` (`links = "c"`, script 1), so `c`'s run is upstream of `b`'s (a forwarded path, brief
/// S1b); `e` has a script (7) but no `links`, so it is no producer. With `a_reaches_c`, `a`
/// depends on `c` directly as well. Script ids are chosen so the upstream path to `c` is walked
/// BEFORE the direct one (the work list pops the highest unit first).
fn links_graph(a_reaches_c: bool) -> UnitGraph<'static> {
    let alloc = blaze_own::testing::heap().alloc();
    let mut units = blaze_unit_graph::scratch(alloc);
    let a_deps: &[u32] = if a_reaches_c { &[4, 5, 6] } else { &[4, 6] };
    units.push(unit(0, "a", UnitKind::BuildScript, &[], None, None)); // 0
    units.push(unit(2, "c", UnitKind::BuildScript, &[], None, None)); // 1
    units.push(unit(1, "b", UnitKind::BuildScript, &[], None, None)); // 2
    units.push(unit(0, "a", UnitKind::Lib, a_deps, Some(0), None)); // 3
    units.push(unit(1, "b", UnitKind::Lib, &[5], Some(2), Some("b"))); // 4
    units.push(unit(2, "c", UnitKind::Lib, &[], Some(1), Some("c"))); // 5
    units.push(unit(3, "e", UnitKind::Lib, &[5], Some(7), None)); // 6
    units.push(unit(3, "e", UnitKind::BuildScript, &[], None, None)); // 7
    UnitGraph { units, resolver: Resolver::V3, meta: blaze_unit_graph::scratch(alloc), left_out: blaze_unit_graph::scratch(alloc) }
}

/// D115 piece 3: the `Script` records a run Needs are its `links` closure: each direct `links`
/// input (its `DEP_<LINKS>_*`) and each producer upstream of those (brief S1b serves a
/// forwarded path from its files), sorted by unit, each once; a producer reached both directly
/// and upstream is direct (its metadata IS given). A script with no `links` is no producer.
/// Prints "ok". Control: in `links_closure`, replace `seen.2 |= direct` by nothing and it fails
/// with "a producer reached directly and upstream is not direct".
#[test]
fn scripts_a_runs_links_closure_holds_its_inputs_and_whats_upstream_of_them() {
    let upstream_only = links_graph(false);
    let found = links_closure(&upstream_only, UnitId(0));
    let found: std::vec::Vec<(u32, &str, bool)> = found.iter().map(|(unit, links, direct)| (unit.0, *links, *direct)).collect();
    assert_eq!(found, [(1, "c", false), (2, "b", true)], "the closure of a's script: b direct, c upstream of b, e's script none");

    let both = links_graph(true);
    let found = links_closure(&both, UnitId(0));
    let found: std::vec::Vec<(u32, &str, bool)> = found.iter().map(|(unit, links, direct)| (unit.0, *links, *direct)).collect();
    assert_eq!(found[0], (1, "c", true), "a producer reached directly and upstream is not direct: {found:?}");
    assert_eq!(found, [(1, "c", true), (2, "b", true)], "each producer once: {found:?}");

    // A producer's own closure: b's script is given c's metadata; c's script is given none.
    let of_b: std::vec::Vec<u32> = links_closure(&both, UnitId(2)).iter().map(|(unit, _, _)| unit.0).collect();
    assert_eq!(of_b, [1], "b's script reads c's run");
    assert!(links_closure(&both, UnitId(1)).is_empty(), "c's script reads no run");
}

/// The runtime keys a try-compile by its `--target` (blaze-proc-macro script_sandbox.rs,
/// `probe_ask::answer`), and a macro-side run's cargo passes `--target wasm32-wasip1`:
/// proc-macro2's `proc_macro_span` probe (a macro-side crate of every proc macro that uses
/// syn), with the exact line tempo's `blaze check` printed, is answered by the macro side's
/// table, and NOT by the target side's, whose rows are keyed for the host triple. A row whose
/// `needs` a side's sysroot lacks is not made for it.
/// Prints "ok". Control: in `pinned_table`, key the macro side's rows by `crate::graph::TRIPLE`
/// and it fails with "the macro side's table does not answer a wasm32-wasip1 probe".
#[test]
fn scripts_the_macro_sides_table_answers_its_probes_for_wasm32_wasip1() {
    let row = TEMPO.iter().find(|known| known.probe.starts_with("proc-macro2") && known.probe.contains("proc_macro_span (")).expect("pinned.rs holds proc-macro2's proc_macro_span probe");
    let line = [
        "--cfg=procmacro2_build_probe",
        "--edition=2021",
        "--crate-name=proc_macro2",
        "--crate-type=lib",
        "--cap-lints=allow",
        "--emit=dep-info,metadata",
        "--out-dir",
        "/target/debug/build/proc-macro2-0f3c/out/probe",
        "src/probe/proc_macro_span.rs",
        "--target",
        MACRO_TARGET,
    ];
    // The test's one frame, made at its top (its memory the OS's), handed down as a handle.
    let frame = bstd::mem::Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("the test's frame");
    let erased = blaze_own::Erased::new(&frame);
    let Ok(Ask::Compile(compile)) = classify(&line, erased.handle()) else { panic!("proc-macro2's line is not a try-compile") };
    let sysroot = ["alloc", "core", "proc_macro", "std"];
    let macro_rows = pinned_table(Side::Macro, sysroot.iter().copied(), erased.handle());
    let target_rows = pinned_table(Side::Target, sysroot.iter().copied(), erased.handle());
    let on = |rows: &[blaze_build_script::probe::Row]| answer(&compile, crate::graph::TRIPLE, row.snippet.as_bytes(), &Table { rows }).verdict;
    assert_eq!(on(&macro_rows), Verdict::Accepted(By::Table), "the macro side's table does not answer a wasm32-wasip1 probe");
    assert!(matches!(on(&target_rows), Verdict::Unanswered(_)), "the target side's table answers a wasm32-wasip1 probe: a row of another triple answered it");
    assert_eq!(macro_rows.len(), TEMPO.len() + sysroot.len(), "one row a known probe and one a shipped crate");
    // A sysroot of core alone (no std, no proc_macro) gets only the rows that rest on core.
    let core_only = pinned_table(Side::Macro, ["core"].iter().copied(), erased.handle());
    let resting_on_core = TEMPO.iter().filter(|known| known.needs == ["core"]).count();
    assert_eq!(core_only.len(), resting_on_core + 1, "a row was made for a sysroot that lacks what it needs");
    assert!(matches!(on(&core_only), Verdict::Unanswered(_)), "proc_macro_span answered where proc_macro is not shipped");
}

/// A world row's cfg becomes the script's atoms in the same order, each value kept: the
/// environment's `CARGO_CFG_<NAME>` joins a name's values (blaze-build-script env.rs), so a
/// lost value would turn `target_arch="wasm32"` into an empty `CARGO_CFG_TARGET_ARCH`.
/// Prints "ok". Control: build every atom with `CfgAtom::flag` and it fails with "a valued atom
/// lost its value".
#[test]
fn scripts_a_side_cfg_atom_list_keeps_the_rows_order_and_values() {
    let row: [(&str, Option<&str>); 4] = [("debug_assertions", None), ("feature", Some("std")), ("target_arch", Some("wasm32")), ("target_os", Some("wasi"))];
    // The test's one frame, made at its top (its memory the OS's), handed down as a handle.
    let frame = bstd::mem::Frame::with_reserve(1 << 16, bstd::mem::Tag::Other).expect("the test's frame");
    let erased = blaze_own::Erased::new(&frame);
    let atoms = side_atoms(&row, erased.handle());
    assert_eq!(atoms.len(), row.len(), "one atom a row atom");
    for ((name, value), atom) in row.iter().zip(atoms.iter()) {
        assert_eq!(atom.name.as_str(), *name, "the atoms are not in the row's order");
        assert_eq!(atom.value.as_ref().map(|v| v.as_str()), *value, "a valued atom lost its value");
    }
}

/// A native run's key holds the macOS SDK's identity (its version) and never its folder: two
/// SDKs of one version in two folders key one run, two versions key two. Prints "sdk keyed by
/// version". Control: drop `sdk_bytes` from `parts` and the second assertion fails with "two SDK
/// versions keyed one native run"; hash the folder in and the first fails.
#[test]
fn scripts_a_native_runs_key_holds_the_sdks_version_not_its_folder() {
    use blaze_apple_sdk::{Sdk, Unread, XcrunFailed, resolve};
    use blaze_ids::ContentId;

    use super::{NativeSysrootId, RanAs, parts, payload_parts, run_is_public};

    let sdk = |folder: &'static str, settings: &'static str, build: &'static str| -> Sdk<'static> {
        resolve(
            Some(folder),
            || -> Result<&'static str, XcrunFailed<'static>> { panic!("SDKROOT is set") },
            |_| -> Result<&'static str, Unread<'static>> { Ok(settings) },
            |_| -> Result<&'static str, Unread<'static>> { Ok(build) },
        )
        .expect("an SDK")
    };
    let b118 = "<key>ProductBuildVersion</key><string>26B118</string>";
    let xcode = sdk("/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk", r#"{"Version":"27.2"}"#, b118);
    let tools = sdk("/Library/Developer/CommandLineTools/SDKs/MacOSX.sdk", r#"{"Version":"27.2"}"#, b118);
    let older = sdk("/Library/Developer/CommandLineTools/SDKs/MacOSX26.5.sdk", r#"{"Version":"26.5"}"#, "<key>ProductBuildVersion</key><string>25F70</string>");
    let beta = sdk("/Library/Developer/CommandLineTools/SDKs/MacOSX27.2.sdk", r#"{"Version":"27.2"}"#, "<key>ProductBuildVersion</key><string>26B5044k</string>");
    let key = |ran_as: RanAs, sdk: Option<&Sdk<'_>>| {
        parts([(ContentId([1; 32]), ContentId([2; 32]), ran_as)].into_iter(), sdk.map(|sdk| NativeSysrootId::Macos(sdk.identity())))[0].1
    };

    assert_eq!(key(RanAs::Native, Some(&xcode)), key(RanAs::Native, Some(&tools)), "one SDK version in two folders keyed two native runs");
    assert_ne!(key(RanAs::Native, Some(&xcode)), key(RanAs::Native, Some(&older)), "two SDK versions keyed one native run");
    assert_ne!(key(RanAs::Native, Some(&xcode)), key(RanAs::Native, Some(&beta)), "two builds of one SDK version keyed one native run");
    assert_ne!(key(RanAs::Native, Some(&xcode)), key(RanAs::Native, None), "a native run with no SDK keyed as one with an SDK");
    assert_eq!(payload_parts(&[2, b'o', b'k']), Some((RanAs::Native, &b"ok"[..])));
    assert_eq!(payload_parts(&[1, b'o', b'k']), None, "legacy wasm tag byte 1 must return None so stale records recompute");
    assert!(!run_is_public(true, RanAs::Native), "native script records stay local");
    assert!(!run_is_public(false, RanAs::Native), "native script records stay local");
    println!("sdk keyed by version");
}

#[test]
fn script_sources_change_with_the_darwin_tree_for_the_same_sdk_build() {
    use blaze_ids::ContentId;
    use super::{RanAs, darwin_parts};

    let (_, id) = blaze_apple_sdk::identity_of(
        r#"{"Version":"27.2"}"#,
        "<key>ProductBuildVersion</key><string>26B118</string>",
    ).expect("SDK metadata");
    let keys = [
        (ContentId([1; 32]), ContentId([2; 32]), RanAs::Native),
        (ContentId([3; 32]), ContentId([4; 32]), RanAs::Native),
    ];
    let before = darwin_parts(keys.into_iter(), id, &"05".repeat(32));
    let after = darwin_parts(keys.into_iter(), id, &"06".repeat(32));
    assert_eq!(before.len(), keys.len());
    assert_eq!(after.len(), keys.len());
    for ((name, source), (next_name, next_source)) in before.iter().zip(after.iter()) {
        assert_eq!(name, next_name);
        assert_ne!(source, next_source);
    }
}

/// Linux `NativeSysrootId::LinuxHost` keys native `Script` tasks by the 32-byte sysroot content
/// digest (Rule 21), moves when `sdk_version` changes, distinguishes missing Linux sysroot
/// (`None`) cleanly, ignores macOS `SDKROOT` on Linux hosts, and refuses deferred `Ok(None)`
/// without touching `/usr/include`.
#[test]
fn scripts_linux_native_sysroot_id_moves_key_and_handles_missing_sysroot() {
    use blaze_ids::ContentId;
    use bstd::io::{Io, Limits, SimWorld};

    use super::{NativeSysrootId, RanAs, parts, sdk_identity_for_host};
    use crate::fetch::FetchEnv;
    use crate::sdk::{LinuxHostSysroot, ResolvedLinuxHost};

    let linux_a = NativeSysrootId::LinuxHost([0x11; 32]);
    let linux_b = NativeSysrootId::LinuxHost([0x22; 32]);
    let key = |ran_as: RanAs, sdk: Option<NativeSysrootId>| {
        parts([(ContentId([1; 32]), ContentId([2; 32]), ran_as)].into_iter(), sdk)[0].1
    };

    assert_ne!(key(RanAs::Native, Some(linux_a)), key(RanAs::Native, Some(linux_b)), "changing Linux sdk_version must move the native Script key");
    assert_ne!(key(RanAs::Native, Some(linux_a)), key(RanAs::Native, None), "missing Linux sysroot must key distinctly from a resolved Linux sysroot");

    let io = Io::simulated(SimWorld::new(7, Limits::USUAL));
    let mut env = FetchEnv {
        clock: io.need_clock().expect("sim clock"),
        checkout: "",
        served: crate::engine_script_reads::Served::Simulated,
        cert_file: None,
        cert_dir: None,
        rustflags: blaze_manifest::rustflags::RustflagsEnv::default(),
        home: Some("/h"),
        blaze_home: None,
        cargo_home: None,
        start: None,
        toolchain: blaze_toolchain::PINNED,
        fs: io.need_fs().expect("sim fs"),
        sdk: crate::sdk::NONE_IN_TESTS,
        linux_sysroot: Ok(None),
        linux_sysroot_env: crate::sdk::LinuxSysrootEnv::default(),
        exe_dir: Err(crate::fetch::ExeDirWhy::NotRead),
        lan_peer: crate::fetch::LanPeerConfig::DISABLED,
        shelf_mode: blaze_proc_macro::clang_shelf::ShelfMode::Offline,
        target: crate::graph::TargetTriple::host().unwrap_or(crate::graph::TargetTriple::Aarch64AppleDarwin),
        target_given: false,
        target_sysroot_env: None,
        heap: blaze_own::testing::heap(),
    };
    const LINUX_HOST: &str = "aarch64-unknown-linux-gnu";
    const MACOS_HOST: &str = "aarch64-apple-darwin";
    assert!(sdk_identity_for_host(&env, LINUX_HOST).is_none(), "cleanly absent Linux sysroot yields None");
    env.linux_sysroot = Err("broken nix-support/libc-cflags");
    assert!(sdk_identity_for_host(&env, LINUX_HOST).is_none(), "failed Linux sysroot probe yields None");
    env.linux_sysroot = Ok(Some(ResolvedLinuxHost {
        sysroot: LinuxHostSysroot {
            dir: "/nix/store/abc-glibc-dev",
            lib_dir: Some("/nix/store/def-glibc/lib"),
            dynamic_linker: Some("/nix/store/def-glibc/lib/ld-linux-aarch64.so.1"),
            rpaths: &[],
        },
        canonical_sdk: "/nix/store/abc-glibc-dev",
        sdk_extra: None,
        sdk_lib: Some("/nix/store/def-glibc/lib"),
        sdk_gcc_lib: None,
        sdk_dynamic_linker: Some("/nix/store/def-glibc/lib/ld-linux-aarch64.so.1"),
        sdk_rpaths: &[],
        sdk_extra_reads: &[],
        sdk_version: "1111111111111111111111111111111111111111111111111111111111111111",
        id: [0x11; 32],
    }));
    assert!(sdk_identity_for_host(&env, LINUX_HOST) == Some(linux_a), "resolved Linux host sysroot yields NativeSysrootId::LinuxHost");

    // Even when `SDKROOT` happens to resolve a valid macOS SDK alongside `linux_sysroot`,
    // `sdk_identity_for_host` selects strictly by `host_sysroot(host)`: LinuxHost uses
    // `linux_sysroot` and MacosSdk uses `env.sdk` (matching `open_shared`, Rule 21).
    let mac_sdk = blaze_apple_sdk::resolve(
        Some("/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX15.0.sdk"),
        || Err(blaze_apple_sdk::XcrunFailed::NotMacos),
        |_| Ok(r#"{"Version":"15.0"}"#),
        |_| Ok(r#"<plist><dict><key>ProductBuildVersion</key><string>24A335</string></dict></plist>"#),
    )
    .expect("valid macOS SDK");
    env.sdk = Ok(mac_sdk);
    assert!(
        sdk_identity_for_host(&env, LINUX_HOST) == Some(linux_a),
        "Linux host must key by LinuxHost sysroot even when env.sdk is populated"
    );
    assert!(
        sdk_identity_for_host(&env, MACOS_HOST) == Some(NativeSysrootId::Macos(mac_sdk.identity())),
        "macOS host must key by MacosSdk even when env.linux_sysroot is populated"
    );
    assert!(
        sdk_identity_for_host(&env, "riscv64gc-unknown-linux-gnu").is_none(),
        "unpinned host yields None"
    );
    // Cross-target builds (`target != host`) must NEVER fall back to the host's `/usr` sysroot.
    assert!(
        super::sdk_identity_for(&env, LINUX_HOST, "x86_64-unknown-linux-gnu").is_none(),
        "cross-target without pinned sysroot must yield None, never host LinuxHost"
    );
    let cross_root = std::env::temp_dir().join(std::format!(
        "blaze-cross-sysroot-test-{}-{}",
        std::process::id(),
        0u32
    ));
    use std::fs;
    let _ = fs::remove_dir_all(&cross_root);
    fs::create_dir_all(cross_root.join("include")).expect("create cross include dir");
    fs::write(cross_root.join("include/features.h"), b"#define __GLIBC__ 2\n").expect("write features.h");
    let cross_root_str = cross_root.to_str().expect("utf8 cross_root");
    env.target_sysroot_env = Some(cross_root_str);
    assert!(
        matches!(
            super::sdk_identity_for(&env, LINUX_HOST, "x86_64-unknown-linux-gnu"),
            Some(NativeSysrootId::Pinned(_))
        ),
        "cross-target with BLAZE_SYSROOT_X86_64_UNKNOWN_LINUX_GNU must key by NativeSysrootId::Pinned"
    );
    drop(env);
    let _ = fs::remove_dir_all(&cross_root);

    // Commands that did not resolve a Linux host sysroot leave `env.linux_sysroot = Ok(None)`:
    // `linux_native_setting_for_env` MUST refuse immediately without touching `/usr/include`.
    let frame = bstd::mem::Frame::new(bstd::mem::Tag::Other).expect("frame");
    let deferred_err = super::linux_native_setting_for_env(
        Some("/nonexistent-shelf"),
        "/nonexistent-work",
        Ok(None),
        LINUX_HOST,
        blaze_own::testing::heap().alloc(),
        &frame,
    )
    .expect_err("deferred Ok(None) linux_sysroot must skip native setting construction");
    assert!(
        deferred_err.contains("Linux host sysroot was not resolved"),
        "unexpected deferred error: {deferred_err}"
    );
}

/// Wave 26A causal regression (Rule 23, Rule 30):
/// 1. `CommandProbes::c_probes` and `CommandProbes::native_run_for_script` honor `BLAZE_HOME`
///    even when `HOME` is unset or points elsewhere (fixing the `BLAZE_HOME` vs `HOME/.blaze`
///    split-brain that caused 1.83 GiB redundant clang downloads).
/// 2. `native_run_for_script(can_skip_clang_shelf = true)` opens a lightweight clang-free
///    `safe_native_run` (`shelf == ""`) in Offline mode without touching or downloading any
///    clang archive when no shelf is unpacked, leaving `native_run_initialized() == false`.
#[cfg(target_os = "linux")]
#[test]
fn scripts_native_run_honors_blaze_home_and_skips_clang_shelf_for_verified_safe() {

    let tmp = blaze_core::temp::TempDir::for_test("blaze-w26a-safe-native-");
    let bhome = tmp.path().join("custom-bhome");
    let fake_sdk = tmp.path().join("fake-sysroot");
    let fake_exe = tmp.path().join("bin");
    std::fs::create_dir_all(&bhome).expect("bhome");
    std::fs::create_dir_all(fake_sdk.join("include")).expect("fake-sdk/include");
    std::fs::write(fake_sdk.join("include/features.h"), b"#define __GLIBC__ 2\n").expect("features.h");
    std::fs::create_dir_all(&fake_exe).expect("fake-exe");
    std::fs::write(fake_exe.join(blaze_build_script::fact_shim::SHIM_NAME), b"#!/bin/sh\n").expect("shim");

    let frame = bstd::mem::Frame::with_reserve(2 << 20, bstd::mem::Tag::Other).expect("frame");
    let heap = blaze_own::testing::heap();
    let io = bstd::io::Io::native(bstd::io::NativeWorld {
        root: tmp.path(),
        threads: 1,
        env: bstd::env::Vars::given(Default::default()),
        args: bstd::args::ArgList::given(Default::default()),
        host_name: Default::default(),
        seed: Some(26),
        above: 0,
        limits: bstd::io::Limits::USUAL,
    })
    .expect("native io");
    let cx = io.cx(bstd::test::BUDGET, 2 << 20).expect("cx");
    let bhome_str = bhome.to_str().expect("utf8 bhome");
    let exe_str = fake_exe.to_str().expect("utf8 exe");
    let sdk_str = fake_sdk.to_str().expect("utf8 sdk");

    let resolved_linux = crate::sdk::linux_host_with_id(
        Ok(Some(crate::sdk::LinuxHostSysroot {
            dir: sdk_str,
            lib_dir: None,
            dynamic_linker: None,
            rpaths: &[],
        })),
        heap.alloc(),
        &frame,
    )
    .expect("resolve fake linux sysroot");

    let env = crate::fetch::FetchEnv {
        clock: io.need_clock().expect("clock"),
        checkout: "",
        served: crate::engine_script_reads::Served::Simulated,
        cert_file: None,
        cert_dir: None,
        rustflags: blaze_manifest::rustflags::RustflagsEnv::default(),
        home: None,
        blaze_home: Some(bhome_str),
        cargo_home: None,
        start: None,
        toolchain: blaze_toolchain::PINNED,
        fs: io.need_fs().expect("fs"),
        sdk: crate::sdk::NONE_IN_TESTS,
        linux_sysroot: Ok(resolved_linux),
        linux_sysroot_env: crate::sdk::LinuxSysrootEnv::default(),
        exe_dir: Ok(exe_str),
        lan_peer: crate::fetch::LanPeerConfig::DISABLED,
        shelf_mode: blaze_proc_macro::clang_shelf::ShelfMode::Offline,
        target: crate::graph::TargetTriple::host().unwrap_or(crate::graph::TargetTriple::Aarch64UnknownLinuxGnu),
        target_given: false,
        target_sysroot_env: None,
        heap,
    };

    let holder = super::SharedCommandProbes::new();
    let probes = holder.with_env(&env);

    // 1. `c_probes` honors `BLAZE_HOME` even when `HOME` is `None`.
    let cp = probes.c_probes(&cx).expect("c_probes succeeds");
    assert!(cp.is_some(), "c_probes must resolve via BLAZE_HOME when HOME is None");

    // 2. Pure-Rust `VerifiedSafe` script (`can_skip_clang_shelf = true`) opens `safe_native_run`
    //    with `shelf == ""` and ZERO clang shelf present under `bhome` in Offline mode.
    let safe = probes
        .native_run_for_script(&cx, 2, true)
        .expect("VerifiedSafe script must open clang-free native runner in Offline mode");
    let setting = safe.setting();
    bstd::test::assert_eq!(setting.shelf, "");
    assert!(
        setting.work.starts_with(bhome_str),
        "native work folder `{}` must live under BLAZE_HOME `{bhome_str}`",
        setting.work
    );
    assert!(holder.safe_native_run_initialized());
    assert!(
        !holder.native_run_initialized(),
        "full clang-shelf native_run must remain uninitialized when only VerifiedSafe scripts ran"
    );

    // 3. Control: requesting a full C-toolchain script (`can_skip_clang_shelf = false`) in
    //    Offline mode without an unpacked clang shelf MUST fail loudly (Rule 3).
    let full_err = probes
        .native_run_for_script(&cx, 2, false)
        .err()
        .expect("non-safe script without clang shelf must fail loudly in Offline mode");
    assert!(
        full_err.detail.as_str().contains(bhome_str) || full_err.detail.as_str().contains("offline") || full_err.detail.as_str().contains("Offline"),
        "full native_run error should reference BLAZE_HOME or offline mode: {}",
        full_err.detail.as_str()
    );
}

/// The refusal a native script fails with when the command has no SDK is the resolution's own
/// words: what was tried and how to set `SDKROOT`, never "SDKROOT is not set" alone (the old
/// refusal, which stopped tempo's check on a plain shell). Prints "refusal names both".
#[test]
fn scripts_no_sdk_refusal_names_both_attempts() {
    use blaze_apple_sdk::{SdkRefused, XcrunFailed};
    let refused = SdkRefused::Neither { xcrun: XcrunFailed::Exited { status: 1, said: "xcrun: error: invalid active developer path" } };
    let words = format!("{refused}");
    assert!(words.contains("SDKROOT is not set, and `xcrun --sdk macosx --show-sdk-path` exited with status 1"), "{words}");
    assert!(words.contains("export SDKROOT="), "{words}");
    println!("refusal names both");
}
