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

/// macOS takes the machine's SDK, Linux ARM64 uses the host `/usr` sysroot, and Linux x86_64
/// remains unpinned (`null`: a typed refusal).
#[test]
fn linux_has_no_sysroot_pinned_yet() {
    assert_eq!(sysroot(PIN, "aarch64-apple-darwin"), Ok(Sysroot::MacosSdk));
    assert_eq!(sysroot(PIN, "aarch64-unknown-linux-gnu"), Ok(Sysroot::LinuxHost));
    let refused = sysroot(PIN, "x86_64-unknown-linux-gnu").expect_err("no sysroot is pinned for x86_64");
    assert_eq!(refused, PinError::NoSysroot { target: "x86_64-unknown-linux-gnu" });
    assert!(refused.to_string().contains("no sysroot pinned for x86_64-unknown-linux-gnu"), "{refused}");
}

/// Linux shelves do not ship macOS-only `bin/ld64.lld` or `lib/libclang.dylib`.
#[test]
fn linux_shelf_members_do_not_require_macos_only_files() {
    assert!(SHELF_MEMBERS_LINUX.is_sorted());
    assert_eq!(shelf_missing_for(Sysroot::LinuxHost, |m| m != "lib/libclang.dylib" && m != "bin/ld64.lld"), None);
    assert_eq!(shelf_missing_for(Sysroot::LinuxHost, |m| m != "bin/clang-23"), Some("bin/clang-23"));
    assert_eq!(shelf_missing_for(Sysroot::MacosSdk, |m| m != "lib/libclang.dylib"), Some("lib/libclang.dylib"));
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
        sysroot: "/sdk",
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
    let c = CInputs {
        shelf: Shelf { dir: "/h/.blaze/toolchain/clang/5d3179db", clang_major: "23" },
        sysroot: "/sdk",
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
    assert_eq!(get("CC"), Some("/h/.blaze/toolchain/clang/5d3179db/bin/clang"));
    assert_eq!(get("CXX"), Some("/h/.blaze/toolchain/clang/5d3179db/bin/clang++"));
    assert_eq!(get("AR"), Some("/h/.blaze/toolchain/clang/5d3179db/bin/llvm-ar"));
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
