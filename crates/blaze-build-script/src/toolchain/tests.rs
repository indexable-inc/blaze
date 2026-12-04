use blaze_own::{AString, AVec, Vec};
use blaze_pins::CLANG_JSON as PIN;
use blaze_unit_graph::UnitId;

use super::{
    CInputs, ClangPin, DETERMINISTIC_SCRIPT_ENV, Mode, NATIVE_EVERY_MODE, PinError, SHELF_MEMBERS_LINUX, Shelf, Sysroot, c_env, clang_major, clang_pin, depfile_reads,
    for_each_nix_lib_candidate, for_each_nix_rpath_in_flags, for_each_nix_sysroot_candidate, headers_digest, nix_dynamic_linker_in_flags,
    placement, shelf_missing_for, sysroot,
};
use crate::native::Runner;

fn hex(bytes: &[u8; 32]) -> std::string::String {
    format!("{}", blaze_hex::Hex(bytes))
}

/// Both rows of the checked-in table, as D69 pins them.
#[test]
fn the_pin_table_holds_both_archives() {
    let mac = clang_pin(PIN, "aarch64-apple-darwin").expect("the macOS row");
    let linux = clang_pin(PIN, "aarch64-unknown-linux-gnu").expect("the Linux row");
    assert_eq!(
        (mac.name, mac.size, hex(&mac.sha256).as_str()),
        ("LLVM-23.1.4-macOS-ARM64.tar.xz", 1_570_051_292, "5d3179db39adeca5b17a34d82708fe976bc60e055b05fe557878fb3fb64d39ef")
    );
    assert_eq!(
        (linux.name, linux.size, hex(&linux.sha256).as_str()),
        ("LLVM-23.1.4-Linux-ARM64.tar.xz", 1_829_686_400, "9b27cf263d711aa6ebfd4045ab241d947bd09b3cd19ffa5728f48a80c9eb3a91")
    );
    assert_eq!(mac.release, "https://github.com/llvm/llvm-project/releases/download/llvmorg-23.1.4");
    let _: ClangPin<'_> = mac;
    assert_eq!(clang_pin(PIN, "x86_64-pc-windows-msvc"), Err(PinError::NoRow { target: "x86_64-pc-windows-msvc" }));
}

/// macOS takes the machine's SDK, Linux ARM64 and x86_64 use the host `/usr` sysroot, and
/// unknown targets remain unpinned (a typed refusal).
#[test]
fn linux_has_no_sysroot_pinned_yet() {
    assert_eq!(sysroot(PIN, "aarch64-apple-darwin"), Ok(Sysroot::MacosSdk));
    assert_eq!(sysroot(PIN, "aarch64-unknown-linux-gnu"), Ok(Sysroot::LinuxHost));
    assert_eq!(sysroot(PIN, "x86_64-unknown-linux-gnu"), Ok(Sysroot::LinuxHost));
    let refused = sysroot(PIN, "riscv64-unknown-linux-gnu").expect_err("no sysroot is pinned for riscv64");
    assert_eq!(refused, PinError::NoSysroot { target: "riscv64-unknown-linux-gnu" });
    assert!(refused.to_string().contains("no sysroot pinned for riscv64-unknown-linux-gnu"), "{refused}");
}

/// Linux shelves require `lib/libclang.so` (for `bindgen`/`clang-sys`) and do not require
/// macOS-only `bin/ld64.lld` or `lib/libclang.dylib`.
#[test]
fn linux_shelf_members_do_not_require_macos_only_files() {
    assert!(SHELF_MEMBERS_LINUX.is_sorted());
    assert_eq!(shelf_missing_for(Sysroot::LinuxHost, |m| m != "lib/libclang.dylib" && m != "bin/ld64.lld"), None);
    assert_eq!(shelf_missing_for(Sysroot::LinuxHost, |m| m != "lib/libclang.so"), Some("lib/libclang.so"));
    assert_eq!(shelf_missing_for(Sysroot::LinuxHost, |m| m != "bin/clang-23"), Some("bin/clang-23"));
    assert_eq!(shelf_missing_for(Sysroot::MacosSdk, |m| m != "lib/libclang.dylib"), Some("lib/libclang.dylib"));
}

#[test]
fn format_linux_clang_cfg_gates_runtime_linker_paths() {
    let alloc = blaze_own::testing::heap().alloc();
    let shelf = Shelf { dir: "/h/shelf", clang_major: "23" };
    let rpaths = ["/nix/store/extra/lib"];
    let base_link = super::LinuxClangLink {
        lib_dir: Some("/nix/store/glibc/lib"),
        gcc_lib_dir: None,
        dynamic_linker: Some("/nix/store/glibc/lib/ld-linux-aarch64.so.1"),
        rpaths: &rpaths,
        ld_lld: Some("/h/shelf/bin/ld.lld"),
        embed_runtime_paths: false,
    };
    let clean = super::format_linux_clang_cfg("/nix/store/glibc-dev", base_link, &[], shelf, alloc);
    assert!(clean.as_str().contains("\"-B/nix/store/glibc/lib\"\n"));
    assert!(clean.as_str().contains("\"-L/nix/store/glibc/lib\"\n"));
    assert!(clean.as_str().contains("-rtlib=compiler-rt\n"));
    assert!(!clean.as_str().contains("-Wl,-rpath,"), "default clang.cfg must not embed host rpath: {clean}");
    assert!(!clean.as_str().contains("-Wl,--dynamic-linker="), "default clang.cfg must not embed host PT_INTERP: {clean}");

    let probe = super::format_linux_clang_cfg(
        "/nix/store/glibc-dev",
        super::LinuxClangLink { embed_runtime_paths: true, ..base_link },
        &[],
        shelf,
        alloc,
    );
    assert!(probe.as_str().contains("\"-Wl,-rpath,/nix/store/glibc/lib\"\n"));
    assert!(probe.as_str().contains("\"-Wl,-rpath,/nix/store/extra/lib\"\n"));
    assert!(probe.as_str().contains("\"-Wl,--dynamic-linker=/nix/store/glibc/lib/ld-linux-aarch64.so.1\"\n"));

    let fhs_with_ld = super::format_linux_clang_cfg(
        "/usr",
        super::LinuxClangLink {
            lib_dir: Some("/usr/lib/aarch64-linux-gnu"),
            gcc_lib_dir: Some("/usr/lib/gcc/aarch64-linux-gnu/13"),
            ld_lld: Some("/h/shelf/bin/ld.lld"),
            ..super::LinuxClangLink::default()
        },
        &[],
        shelf,
        alloc,
    );
    assert!(fhs_with_ld.as_str().contains("\"--sysroot=/\"\n"));
    assert!(fhs_with_ld.as_str().contains("\"--gcc-install-dir=/usr/lib/gcc/aarch64-linux-gnu/13\"\n"));
    assert!(fhs_with_ld.as_str().contains("\"-B/usr/lib/gcc/aarch64-linux-gnu/13\"\n"));
    assert!(fhs_with_ld.as_str().contains("\"-L/usr/lib/gcc/aarch64-linux-gnu/13\"\n"));
    assert!(fhs_with_ld.as_str().contains("\"-fuse-ld=/h/shelf/bin/ld.lld\"\n"));
    assert!(!fhs_with_ld.as_str().contains("-rtlib=compiler-rt"), "FHS with gcc_lib_dir should use host libgcc/libstdc++: {fhs_with_ld}");
}

#[test]
fn a_depfile_lists_what_the_compile_read() {
    let alloc = blaze_own::testing::heap().alloc();
    let text = "out/a.o: /pkg/a.c /SDK/usr/include/stdio.h \\\n  /SDK/usr/include/a\\ b.h\n";
    let mut reads: AVec<'_, AString<'_>> = Vec::new_in(alloc);
    depfile_reads(text, &mut reads, alloc);
    let mut actual: AVec<'_, &str> = Vec::new_in(alloc);
    for r in &reads {
        actual.push(r.as_str());
    }
    assert_eq!(actual.as_slice(), ["/pkg/a.c", "/SDK/usr/include/stdio.h", "/SDK/usr/include/a b.h"]);
}

/// The digest is of the set read, not of the order the compiles finished in.
#[test]
fn the_headers_digest_is_of_the_set() {
    let mut one = [("usr/include/stdio.h", [1; 32]), ("usr/include/stdlib.h", [2; 32])];
    let mut two = [("usr/include/stdlib.h", [2; 32]), ("usr/include/stdio.h", [1; 32]), ("usr/include/stdio.h", [1; 32])];
    let mut changed = [("usr/include/stdio.h", [1; 32]), ("usr/include/stdlib.h", [3; 32])];
    assert_eq!(headers_digest(&mut one), headers_digest(&mut two));
    assert_ne!(headers_digest(&mut one), headers_digest(&mut changed));
}

/// D112 N5: bindgen's libclang is told the shelf's resource dir by the pin's major (reth-mdbx-sys:
/// "'stdarg.h' file not found" without it); a table without a numeric `version` is refused.
/// Prints "test toolchain::tests::bindgen_is_told_the_shelf_resource_dir ... ok".
#[test]
fn bindgen_is_told_the_shelf_resource_dir() {
    let alloc = blaze_own::testing::heap().alloc();
    let major = clang_major(PIN).expect("the pin's version");
    assert_eq!(major, "23");
    let shelf = std::format!("/h/{}/clang/5d3179db", blaze_paths::home::TOOLCHAIN);
    let c = CInputs {
        shelf: Shelf { dir: &shelf, clang_major: major },
        sysroot_kind: Sysroot::MacosSdk,
        sysroot: "/sdk",
        sysroot_extra_reads: &[],
        linux_clang_cfg: None,
        out_dir: "/o",
        package: "/p",
        seen: blaze_expand::seen::SeenRoot::Package,
        macos_min: "11.0",
    };
    let env = c_env(&c, alloc);
    let args = env.iter().find(|(k, _)| k.as_str() == "BINDGEN_EXTRA_CLANG_ARGS").map(|(_, v)| v.as_str());
    let want_args = std::format!("-isysroot /sdk -resource-dir {shelf}/lib/clang/23");
    assert_eq!(args, Some(want_args.as_str()));
    assert_eq!(clang_major("{\"version\": \"x.1\"}"), Err(PinError::NoVersion));
    assert_eq!(clang_major("{\"version\": \"23\"}"), Err(PinError::NoVersion));
    assert_eq!(clang_major("{}"), Err(PinError::NoVersion));
}

#[test]
fn c_env_linux_omits_macos_flags_and_sets_ccc_override_options() {
    let alloc = blaze_own::testing::heap().alloc();
    let shelf = std::format!("/h/{}/clang/9b27cf26", blaze_paths::home::TOOLCHAIN);
    let cfg = std::format!("/h/{}/blaze/cfg/k/clang.cfg", blaze_paths::home::NATIVE_WORK);
    let c = CInputs {
        shelf: Shelf { dir: &shelf, clang_major: "23" },
        sysroot_kind: Sysroot::LinuxHost,
        sysroot: "/nix/store/abc-glibc-dev",
        sysroot_extra_reads: &["/nix/store/def-linux-headers"],
        linux_clang_cfg: Some(&cfg),
        out_dir: "/h/work/out/k",
        package: "/h/work/pkg/k",
        seen: blaze_expand::seen::SeenRoot::Package,
        macos_min: "11.0",
    };
    let env = c_env(&c, alloc);
    let keys: std::vec::Vec<&str> = env.iter().map(|(k, _)| k.as_str()).collect();
    assert!(keys.is_sorted(), "c_env must remain sorted: {keys:?}");
    let get = |name: &str| env.iter().find(|(k, _)| k.as_str() == name).map(|(_, v)| v.as_str());
    assert_eq!(get("SDKROOT"), None, "Linux c_env must not emit macOS SDKROOT");
    assert_eq!(get("MACOSX_DEPLOYMENT_TARGET"), None, "Linux c_env must not emit MACOSX_DEPLOYMENT_TARGET");
    let expected_override = std::format!(
        "#^--config={cfg} s/^-isysroot$/--sysroot/ s/^-isysroot(.+)/--sysroot=\\1/"
    );
    assert_eq!(get("CCC_OVERRIDE_OPTIONS"), Some(expected_override.as_str()));
    let expected_bindgen = std::format!(
        "--sysroot=/nix/store/abc-glibc-dev -resource-dir {shelf}/lib/clang/23"
    );
    assert_eq!(get("BINDGEN_EXTRA_CLANG_ARGS"), Some(expected_bindgen.as_str()));
    let cflags = get("CFLAGS").expect("CFLAGS");
    assert!(!cflags.contains("-isysroot"), "Linux CFLAGS must not contain -isysroot: {cflags}");
    assert!(!cflags.contains("/nix/store"), "Linux CFLAGS must be host-path-free: {cflags}");
    assert!(!cflags.contains("/h/work"), "Linux CFLAGS must be host-path-free: {cflags}");
    assert_eq!(cflags, get("CXXFLAGS").expect("CXXFLAGS"));

    // FHS `/usr` sysroot strips `/usr` -> `--sysroot=/` and omits `CCC_OVERRIDE_OPTIONS` when no cfg staged.
    let fhs = CInputs { sysroot: "/usr", linux_clang_cfg: None, ..c };
    let fhs_env = c_env(&fhs, alloc);
    let fhs_get = |name: &str| fhs_env.iter().find(|(k, _)| k.as_str() == name).map(|(_, v)| v.as_str());
    assert_eq!(fhs_get("CCC_OVERRIDE_OPTIONS"), None);
    let expected_fhs_bindgen = std::format!("--sysroot=/ -resource-dir {shelf}/lib/clang/23");
    assert_eq!(fhs_get("BINDGEN_EXTRA_CLANG_ARGS"), Some(expected_fhs_bindgen.as_str()));

    // Control: `Sysroot::MacosSdk` preserves macOS flags and `SDKROOT`/`MACOSX_DEPLOYMENT_TARGET`.
    let mac = CInputs { sysroot_kind: Sysroot::MacosSdk, sysroot: "/sdk", linux_clang_cfg: None, ..c };
    let mac_env = c_env(&mac, alloc);
    let mac_get = |name: &str| mac_env.iter().find(|(k, _)| k.as_str() == name).map(|(_, v)| v.as_str());
    assert_eq!(mac_get("SDKROOT"), Some("/sdk"));
    assert_eq!(mac_get("MACOSX_DEPLOYMENT_TARGET"), Some("11.0"));
    assert_eq!(mac_get("CCC_OVERRIDE_OPTIONS"), None);
    assert!(mac_get("CFLAGS").expect("CFLAGS").contains("-isysroot /sdk"));
}

/// Step-A build-script determinism (Issue #2988, Rule 25): `DETERMINISTIC_SCRIPT_ENV` and
/// `c_env` stay strictly sorted and always provide `LANG=C`, `LC_ALL=C`, `SOURCE_DATE_EPOCH=0`,
/// `TZ=UTC0`, and `ZERO_AR_DATE=1` alongside the pinned clang `CC`/`CXX`/`AR` toolchain.
#[test]
fn c_env_includes_step_a_determinism_vars_sorted() {
    let alloc = blaze_own::testing::heap().alloc();
    assert!(
        DETERMINISTIC_SCRIPT_ENV.windows(2).all(|w| w[0].0 < w[1].0),
        "DETERMINISTIC_SCRIPT_ENV must be strictly sorted by name"
    );
    assert_eq!(
        DETERMINISTIC_SCRIPT_ENV,
        [
            ("LANG", "C"),
            ("LC_ALL", "C"),
            ("SOURCE_DATE_EPOCH", "0"),
            ("TZ", "UTC0"),
            ("ZERO_AR_DATE", "1"),
        ]
    );
    let shelf = std::format!("/h/{}/clang/5d3179db", blaze_paths::home::TOOLCHAIN);
    let c = CInputs {
        shelf: Shelf { dir: &shelf, clang_major: "23" },
        sysroot_kind: Sysroot::MacosSdk,
        sysroot: "/sdk",
        sysroot_extra_reads: &[],
        linux_clang_cfg: None,
        out_dir: "/o",
        package: "/p",
        seen: blaze_expand::seen::SeenRoot::Package,
        macos_min: "11.0",
    };
    let env = c_env(&c, alloc);
    assert!(
        env.windows(2).all(|w| w[0].0.as_str() < w[1].0.as_str()),
        "c_env must be strictly sorted with unique keys"
    );
    let get = |k: &str| env.iter().find(|(name, _)| name.as_str() == k).map(|(_, v)| v.as_str());
    let expected_cc = std::format!("{shelf}/bin/clang");
    let expected_cxx = std::format!("{shelf}/bin/clang++");
    let expected_ar = std::format!("{shelf}/bin/llvm-ar");
    assert_eq!(get("CC"), Some(expected_cc.as_str()));
    assert_eq!(get("CXX"), Some(expected_cxx.as_str()));
    assert_eq!(get("AR"), Some(expected_ar.as_str()));
    for (k, v) in DETERMINISTIC_SCRIPT_ENV {
        assert_eq!(get(k), Some(v), "c_env missing deterministic var {k}={v}");
    }
    assert_eq!(crate::c_tasks_tree::FIXED_ENV, DETERMINISTIC_SCRIPT_ENV);
}

/// Every build script is placed natively across `Check`, `Build`, and `Run`, preserving its
/// closure's `because` unit.
#[test]
fn the_mode_decides_the_runner() {
    let native = Runner::Native { because: UnitId(3) };
    let pure_script = Runner::Native { because: UnitId(7) };
    let pure = crate::native::Closure { runner: pure_script, no_wasm: None };
    let spawns = crate::native::Closure { runner: native, no_wasm: None };
    let no_wasm = crate::native::Closure { runner: native, no_wasm: Some(UnitId(3)) };
    assert!(NATIVE_EVERY_MODE.is_sorted());
    assert!(crate::native::NO_WASM_CLASS.is_sorted());
    assert!(crate::native::TOOLCHAIN_CLASS.is_sorted());
    for mode in [Mode::Check, Mode::Build, Mode::Run] {
        assert_eq!(placement(pure, mode, "sha3-asm"), pure_script);
        assert_eq!(placement(spawns, mode, "sha3-asm"), native);
        assert_eq!(placement(no_wasm, mode, "pg_query"), native);
        assert_eq!(placement(spawns, mode, "zstd-sys"), native);
        assert_eq!(placement(spawns, mode, "pg_query"), native);
        assert_eq!(placement(spawns, mode, "libusb1-sys"), native);
    }
}

#[test]
fn nix_sysroot_candidates_parses_isystem_and_idirafter_flags() {
    let alloc = blaze_own::testing::heap().alloc();
    let collect = |flags: &'static str| -> AVec<'static, &'static str> {
        let mut out = Vec::new_in(alloc);
        for_each_nix_sysroot_candidate(flags, |dir| out.push(dir));
        out
    };

    // Real NixOS `nix-support/libc-cflags` shape (trailing space + -fmacro-prefix-map ignored).
    let libc_cflags = "-idirafter /nix/store/2gh2-glibc-2.44-57-dev/include -fmacro-prefix-map=/nix/store/2gh2-glibc-2.44-57-dev/include=/nix/store/eeee-glibc-2.44-57-dev/include ";
    assert_eq!(collect(libc_cflags).as_slice(), ["/nix/store/2gh2-glibc-2.44-57-dev"]);

    // Joined, quoted, trailing-slash, and multiple flags in `NIX_CFLAGS_COMPILE`.
    let nix_cflags = r#"-O2 -isystem/nix/store/aaa-foo-dev/include -isystem "/nix/store/bbb-glibc-dev/include/" -idirafter '/nix/store/ccc-bar-dev/include' -idirafter/nix/store/ddd-baz-dev/include"#;
    assert_eq!(
        collect(nix_cflags).as_slice(),
        [
            "/nix/store/aaa-foo-dev",
            "/nix/store/bbb-glibc-dev",
            "/nix/store/ccc-bar-dev",
            "/nix/store/ddd-baz-dev",
        ]
    );

    // Negative controls: non-matching flags, relative paths, non-`/include` dirs, bare `/include`, dangling flag.
    let non_matching = "-I/nix/store/xxx/include -isystem relative/include -isystem /nix/store/xxx/not-include -isystem /nix/store/xxx/myinclude -idirafter /include -isystem";
    assert!(collect(non_matching).is_empty(), "non-matching flags must yield no candidates");
}

#[test]
fn nix_lib_candidates_parses_crt_and_library_flags() {
    let alloc = blaze_own::testing::heap().alloc();
    let collect = |flags: &'static str| -> AVec<'static, &'static str> {
        let mut out = Vec::new_in(alloc);
        for_each_nix_lib_candidate(flags, |dir| out.push(dir));
        out
    };

    assert_eq!(
        collect("-B/nix/store/nhph-glibc-2.44-57/lib/ ").as_slice(),
        ["/nix/store/nhph-glibc-2.44-57/lib"]
    );
    assert_eq!(
        collect(r#"-rpath /nix/store/x/lib -L /nix/store/a-glibc/lib/ -L"/nix/store/b-glibc/lib" -B '/nix/store/c-glibc/lib/'"#).as_slice(),
        ["/nix/store/a-glibc/lib", "/nix/store/b-glibc/lib", "/nix/store/c-glibc/lib"]
    );
    // Negative controls: relative paths, bare `/`, unrelated flags, dangling `-L`.
    assert!(collect("-I/nix/store/x/include -L relative/lib -B / -Wl,-rpath=/nix/store/x/lib -L").is_empty());
}

#[test]
fn nix_dynamic_linker_and_rpath_flags_parse_raw_ld_and_wl_forms() {
    let alloc = blaze_own::testing::heap().alloc();
    let rpaths = |flags: &'static str| -> AVec<'static, &'static str> {
        let mut out = Vec::new_in(alloc);
        for_each_nix_rpath_in_flags(flags, |dir| out.push(dir));
        out
    };

    assert_eq!(
        nix_dynamic_linker_in_flags("-dynamic-linker /nix/store/g-glibc/lib/ld-linux-aarch64.so.1 -rpath /nix/store/g-glibc/lib"),
        Some("/nix/store/g-glibc/lib/ld-linux-aarch64.so.1")
    );
    assert_eq!(
        nix_dynamic_linker_in_flags("-Wl,--dynamic-linker=/nix/store/g-glibc/lib/ld-linux-x86-64.so.2"),
        Some("/nix/store/g-glibc/lib/ld-linux-x86-64.so.2")
    );
    assert_eq!(
        nix_dynamic_linker_in_flags("-Wl,-dynamic-linker,/nix/store/g-glibc/lib/ld-linux-aarch64.so.1"),
        Some("/nix/store/g-glibc/lib/ld-linux-aarch64.so.1")
    );
    assert_eq!(nix_dynamic_linker_in_flags("-dynamic-linker relative/ld.so -L/nix/store/g/lib"), None);

    assert_eq!(
        rpaths("-rpath /nix/store/a/lib/ -Wl,-rpath,/nix/store/b/lib:/nix/store/c/lib -R/nix/store/d/lib --rpath=/nix/store/e/lib").as_slice(),
        ["/nix/store/a/lib", "/nix/store/b/lib", "/nix/store/c/lib", "/nix/store/d/lib", "/nix/store/e/lib"]
    );
    assert!(rpaths("-rpath relative/lib -Wl,-rpath,/ -L/nix/store/a/lib").is_empty());
}
