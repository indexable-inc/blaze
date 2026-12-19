//! The native setting's producer (D112, brief N1) and what it reaches on the real path.
//!
//! What is right: a command with the pinned toolchain unpacked on its shelf and an SDK whose
//! `SDKSettings.json` gives a `Version` has a native setting, and a script placed native
//! ([`crate::native_unit::placed`]) then gets as far as looking for its host binary
//! (`script_unit::module_of_native`): with none in the store, the refusal is `NoModule`, not
//! `NoNativeSetting`. A missing shelf is refused naming the shelf's path. Nothing here runs a
//! script, clang or the sandbox: the fake home holds empty folders and one settings file.
//!
//! Expected from `lanecheck.sh blaze-proc-macro test native_setting`:
//! `test blaze-proc-macro: exit 0; 3 passed, 0 failed`; the last test prints
//! "native: with a setting NoModule for zstd-sys 1.0.0, without NoNativeSetting".

use std::{
    env,
    fs,
    path::{Path, PathBuf},
    process,
};
#[cfg(unix)]
use std::{ffi::CString, os::unix::fs::symlink};

use blaze_build_script::{key::CMode, toolchain::Mode};
use blaze_build_script::toolchain::{PinnedSysrootSource, SHELF_MEMBERS_LINUX, Sysroot, verify_pinned_sysroot};
use blaze_own::Alloc;
use blaze_unit_graph::{Resolver, UnitId, UnitKind};

use crate::TestValue;
use crate::native_unit::tests::{unit, unit_graph};

use crate::native_c::push_pinned_sysroot_flags;
use crate::native_setting::{
    LinuxLinkInputs, command_native_setting_for_pinned, native_setting_with_link_in,
    resolve_verified_pinned_sysroot,
};

use crate::{
    guarded::Scratch,
    native_setting::{NATIVE_RUN_DEADLINE, NATIVE_WORK_DIR, NativeSettingError, OwnedNativeSetting, SHELF_DIR, command_native_setting},
    native_unit::{NativeSetting, NativeUnitError},
    script::ScriptRuntime,
    script_sandbox::{ScriptRoot, Tree},
    script_unit::{Setting, UnitScriptError, outputs},
    spawn_route::SpawnSetting,
};

const HOST: &str = "aarch64-apple-darwin";
/// The aarch64-apple-darwin row's sha256 in pins/clang.json.
const PIN_HEX: &str = "5d3179db39adeca5b17a34d82708fe976bc60e055b05fe557878fb3fb64d39ef";

/// A fresh folder under the system's temporary one, by this process and `name`.
fn folder(name: &str) -> PathBuf {
    let dir = env::temp_dir().join(format!("blaze-native-setting-test-{}-{name}", process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).required("a fresh test folder");
    dir
}

/// A home with the pin's shelf (when `shelf`) and an SDK folder giving `Version` 15.2.
fn fake_home(name: &str, shelf: bool) -> (PathBuf, PathBuf) {
    let home = folder(name);
    if shelf {
        // nm-row: every member the setting looks for (toolchain::SHELF_MEMBERS), empty.
        let dir = home.join(SHELF_DIR).join(PIN_HEX);
        for member in blaze_build_script::toolchain::SHELF_MEMBERS {
            let path = dir.join(member);
            if member == "lib/clang" {
                fs::create_dir_all(&path).required("the resource folder");
            } else {
                fs::create_dir_all(path.parent().required("bin/ or lib/")).required("the shelf folder");
                fs::write(&path, b"").required("a shelf member");
            }
        }
    }
    let sdk = home.join("MacOSX.sdk");
    fs::create_dir_all(&sdk).required("the SDK folder");
    fs::write(sdk.join("SDKSettings.json"), r#"{"CanonicalName":"macosx15.2","Version":"15.2"}"#).required("SDKSettings.json");
    (home, sdk)
}

fn produce<'a>(home: &Path, sdk: &Path) -> Result<OwnedNativeSetting<'a>, NativeSettingError<'a>> using alloc: Alloc<'a> {
    command_native_setting(
        home.to_str().required("a UTF-8 home"),
        sdk.to_str().required("a UTF-8 SDK folder"),
        "test",
        HOST,
        alloc,
    )
}

/// The command's jobserver under the setting's work folder, two workers.
fn jobserver(owned: &OwnedNativeSetting<'_>) -> crate::jobserver::Jobserver {
    let opts = crate::jobserver::JobserverOpts { work: owned.work.as_str(), workers: core::num::NonZeroU32::new(2).required("2"), id: process::id() };
    crate::jobserver::Jobserver::new(opts).unwrap_or_else(|e| panic!("{e}"))
}

/// The producer names the pin's shelf, the SDK's version and the command's own work folder.
/// A producer that ignored the pin table (any other folder name) or the SDK's settings fails.
#[test]
fn the_native_setting_names_the_pins_shelf_the_sdks_version_and_the_commands_work_folder() {
    let alloc = blaze_own::testing::heap().alloc();
    let (home, sdk) = fake_home("produced", true);
    let owned = with alloc = alloc { produce(&home, &sdk) }.unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(owned.shelf.as_str().rsplit('/').next(), Some(PIN_HEX));
    assert_eq!(owned.sdk_version.as_str(), "15.2");
    assert!(owned.sdk.as_str().ends_with("/MacOSX.sdk"), "{}", owned.sdk.as_str());
    assert!(owned.work.as_str().ends_with(&format!("{NATIVE_WORK_DIR}/test")), "{}", owned.work.as_str());
    assert!(fs::metadata(owned.work.as_str()).map(|m| m.is_dir()).unwrap_or(false), "the work folder is made");
    let jobs = jobserver(&owned);
    let sim_io = bstd::io::Io::sim(1);
    let sim_root = sim_io.need_fs().required("sim fs").root();
    let setting: NativeSetting<'_> = owned.setting(&jobs, &sim_root);
    assert_eq!(setting.deadline, NATIVE_RUN_DEADLINE);
    assert!(setting.jobs.fifo().starts_with(owned.work.as_str()), "the fifo is the command's own: {}", setting.jobs.fifo());
    jobs.end().unwrap_or_else(|e| panic!("{e}"));
    let _ = fs::remove_dir_all(&home);
}

/// No shelf: refused naming the shelf's path, never another toolchain (rule 3).
#[test]
fn a_missing_shelf_is_refused_naming_its_path() {
    let alloc = blaze_own::testing::heap().alloc();
    let (home, sdk) = fake_home("no-shelf", false);
    let result = with alloc = alloc { produce(&home, &sdk) };
    match result {
        Err(NativeSettingError::NoShelf { path, .. }) => {
            assert_eq!(path.as_str(), format!("{}/{SHELF_DIR}/{PIN_HEX}", home.display()));
        }
        Err(other) => panic!("not the missing shelf: {other}"),
        Ok(owned) => panic!("a setting with no shelf: {}", owned.shelf.as_str()),
    }
    let _ = fs::remove_dir_all(&home);
}

/// A `build` command's setting over `store` with `native` (no spawns, no try-compile answers).
fn setting<'s>(store: &'s Path, native: Option<NativeSetting<'s>>) -> Setting<'s> {
    Setting {
        store,
        target: HOST,
        host: HOST,
        table: Default::default(),
        probes: None,
        c_probes: None,
        c_mode: CMode::Built,
        mode: Mode::Build,
        native,
        spawn_setting: SpawnSetting::off().into(),
        files_digest: None,
        deps_digest: None,
        producer: None,
    }
}

/// zstd-sys's script (its closure holds `cc`) is placed native for `build`; with the
/// producer's setting the real path (`script_unit::outputs`) reaches the host binary's lookup
/// and, the store holding none, refuses with `NoModule`; with no setting, `NoNativeSetting`. A
/// setting that never reached the native path (left `None` by the command) fails the first
/// match.
#[test]
fn a_native_placed_script_with_a_setting_reaches_its_binary_lookup() {
    let alloc = blaze_own::testing::heap().alloc();
    let (home, sdk) = fake_home("reaches", true);
    let owned = with alloc = alloc { produce(&home, &sdk) }.unwrap_or_else(|e| panic!("{e}"));

    let graph = unit_graph(Resolver::V3, [
        unit("zstd-sys", UnitKind::BuildScript, &[1], None), // 0
        unit("cc", UnitKind::Lib, &[], None), // 1
        unit("zstd-sys", UnitKind::Lib, &[], Some(0)), // 2
    ]);

    let store = folder("reaches-store");
    let sim_io = bstd::io::Io::sim(2);
    let sim_root = sim_io.need_fs().required("sim fs").root();
    let runtime = ScriptRuntime::new(&store, blaze_own::Share::share(&sim_root)).unwrap_or_else(|e| panic!("{e}"));
    let setting_with = |native| setting(&store, native);
    let run = |setting: &Setting<'_>| {
        let tree = Tree::Mem { files: Default::default(), submodules: [].into(), git: None };
        outputs(&runtime, setting, &graph, UnitId(0), tree, ScriptRoot::package(), &[], alloc)
    };

    let jobs = jobserver(&owned);
    let with = match run(&setting_with(Some(owned.setting(&jobs, &sim_root)))) {
        Err(UnitScriptError::Native(NativeUnitError::NoModule { package, .. })) => package,
        Err(other) => panic!("with a native setting, not the binary's lookup: {other}"),
        Ok(_) => panic!("a run with no host binary in the store"),
    };
    assert_eq!(with, "zstd-sys 1.0.0");
    match run(&setting_with(None)) {
        Err(UnitScriptError::Native(NativeUnitError::NoNativeSetting { .. })) => {}
        Err(other) => panic!("with no native setting, not NoNativeSetting: {other}"),
        Ok(_) => panic!("a native run with no setting"),
    }
    println!("native: with a setting NoModule for {with}, without NoNativeSetting");
    jobs.end().unwrap_or_else(|e| panic!("{e}"));
    let _ = fs::remove_dir_all(&home);
    let _ = fs::remove_dir_all(&store);
}

/// Linux ARM64 uses `Sysroot::LinuxHost`: accepts a Linux shelf (no `lib/libclang.dylib` or
/// `bin/ld64.lld`) and keys the sysroot by `<sdk>/include/features.h`, refusing when absent.
#[test]
fn linux_host_native_setting_accepts_linux_shelf_and_features_h() {
    use blaze_build_script::toolchain::{LINUX_HOST_SYSROOT_MARKER, SHELF_MEMBERS_LINUX, Sysroot};
    const LINUX_HOST: &str = "aarch64-unknown-linux-gnu";
    const LINUX_PIN_HEX: &str = "9b27cf263d711aa6ebfd4045ab241d947bd09b3cd19ffa5728f48a80c9eb3a91";
    let alloc = blaze_own::testing::heap().alloc();
    let home = folder("linux-host");
    let shelf = home.join(SHELF_DIR).join(LINUX_PIN_HEX);
    for member in SHELF_MEMBERS_LINUX {
        let path = shelf.join(member);
        if member == "lib/clang" {
            fs::create_dir_all(&path).required("resource dir");
        } else {
            fs::create_dir_all(path.parent().required("parent")).required("bin");
            fs::write(&path, b"").required("member");
        }
    }
    let sdk = home.join("usr");
    fs::create_dir_all(sdk.join("include")).required("include");
    let home_s = home.to_str().required("utf8");
    let sdk_s = sdk.to_str().required("utf8");

    // Missing `include/features.h` is refused as `NoSdk`.
    let missing = command_native_setting(home_s, sdk_s, "test", LINUX_HOST, alloc).expect_err("missing features.h");
    assert!(matches!(missing, NativeSettingError::NoSdk { .. }), "{missing}");

    // With `include/features.h`, setting succeeds with `Sysroot::LinuxHost` and a 64-hex digest.
    fs::write(sdk.join(LINUX_HOST_SYSROOT_MARKER), b"#define __GLIBC__ 2\n").required("features.h");
    let owned = command_native_setting(home_s, sdk_s, "test", LINUX_HOST, alloc).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(owned.sysroot, Sysroot::LinuxHost);
    assert_eq!(owned.sdk_extra, None);
    assert_eq!(owned.shelf.as_str().rsplit('/').next(), Some(LINUX_PIN_HEX));
    assert_eq!(owned.sdk_version.len(), 64);

    // FHS `/usr` sysroots MUST hash every granted header under `<sdk>/include`, not just
    // `include/features.h`: adding or modifying another header moves `sdk_version`, while two
    // content-identical FHS trees at different paths produce the same path-independent digest.
    fs::create_dir_all(sdk.join("include/sys")).required("include/sys");
    fs::write(sdk.join("include/sys/types.h"), b"typedef long off_t;\n").required("types.h v1");
    let fhs_v1 = command_native_setting(home_s, sdk_s, "test", LINUX_HOST, alloc).unwrap_or_else(|e| panic!("{e}"));
    assert_ne!(fhs_v1.sdk_version.as_str(), owned.sdk_version.as_str(), "adding FHS header outside features.h must move sdk_version");
    fs::write(sdk.join("include/sys/types.h"), b"typedef long long off_t;\n").required("types.h v2");
    let fhs_v2 = command_native_setting(home_s, sdk_s, "test", LINUX_HOST, alloc).unwrap_or_else(|e| panic!("{e}"));
    assert_ne!(fhs_v1.sdk_version.as_str(), fhs_v2.sdk_version.as_str(), "editing FHS header outside features.h must move sdk_version");

    let fhs_mirror = home.join("mirror/usr");
    fs::create_dir_all(fhs_mirror.join("include/sys")).required("mirror sys");
    fs::write(fhs_mirror.join(LINUX_HOST_SYSROOT_MARKER), b"#define __GLIBC__ 2\n").required("mirror features.h");
    fs::write(fhs_mirror.join("include/sys/types.h"), b"typedef long long off_t;\n").required("mirror types.h");
    let fhs_mirror_owned = command_native_setting(home_s, fhs_mirror.to_str().required("utf8"), "test", LINUX_HOST, alloc)
        .unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(fhs_v2.sdk_version.as_str(), fhs_mirror_owned.sdk_version.as_str(), "identical FHS trees at different paths must share sdk_version");

    // Reusing an already-resolved `ResolvedLinuxSysroot` via `command_native_setting_from_resolved_linux`
    // avoids re-hashing and preserves the exact planned snapshot even if a mutable FHS header
    // changes afterwards (eliminating double hashing and key-vs-execution TOCTOU drift).
    let resolved_once = crate::native_setting::resolve_linux_sysroot(
        fhs_mirror.to_str().required("utf8"),
        crate::native_setting::LinuxLinkInputs::default(),
        LINUX_HOST,
        alloc,
    )
    .unwrap_or_else(|e| panic!("{e}"));
    fs::write(fhs_mirror.join("include/sys/types.h"), b"typedef int off_t;\n").required("mutate mirror after resolve");
    let reused = crate::native_setting::command_native_setting_from_resolved_linux(
        home_s,
        crate::native_setting::ResolvedLinuxSetting {
            sdk: resolved_once.sdk.as_str(),
            sdk_extra: resolved_once.sdk_extra.as_deref(),
            sdk_lib: resolved_once.sdk_lib.as_deref(),
            sdk_gcc_lib: resolved_once.sdk_gcc_lib.as_deref(),
            sdk_dynamic_linker: resolved_once.sdk_dynamic_linker.as_deref(),
            sdk_rpaths: &[],
            sdk_extra_reads: &[],
            sdk_version: resolved_once.sdk_version.as_str(),
        },
        "test",
        LINUX_HOST,
        alloc,
    )
    .unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(reused.sdk_version.as_str(), resolved_once.sdk_version.as_str());
    assert_eq!(reused.sdk.as_str(), resolved_once.sdk.as_str());

    // Restore `sdk/include` to `features.h` alone before the split-headers test below.
    fs::remove_dir_all(sdk.join("include/sys")).required("cleanup include/sys");

    // Negative control: a Linux shelf missing `lib/libclang.so` is rejected up front as
    // `ShelfIncomplete` naming `lib/libclang.so` (required for `bindgen`/`clang-sys`).
    fs::remove_file(shelf.join("lib/libclang.so")).required("rm libclang.so");
    let no_libclang = command_native_setting(home_s, sdk_s, "test", LINUX_HOST, alloc).expect_err("missing libclang.so");
    assert!(
        matches!(no_libclang, NativeSettingError::ShelfIncomplete { member: "lib/libclang.so", .. }),
        "expected ShelfIncomplete(lib/libclang.so), got {no_libclang}"
    );
    fs::write(shelf.join("lib/libclang.so"), b"").required("restore libclang.so");

    // NixOS split kernel headers: `<sdk>/include/linux` symlinks to a separate store root.
    // `sdk_extra` records that root for Landlock, and `sdk_version` commits to every header file
    // byte under both `<sdk>/include` and `<sdk_extra>/include` (e.g. changing `asm/errno.h`
    // while keeping `features.h` and `linux/version.h` identical must move `sdk_version`), while
    // remaining path-independent across two identical copies at different directories.
    #[cfg(unix)]
    {
        let headers = home.join("linux-headers-7.2");
        fs::create_dir_all(headers.join("include/linux")).required("linux headers dir");
        fs::create_dir_all(headers.join("include/asm")).required("asm headers dir");
        fs::write(headers.join("include/linux/version.h"), b"#define LINUX_VERSION_CODE 1\n").required("version.h");
        fs::write(headers.join("include/asm/errno.h"), b"#define EINVAL 22\n").required("asm/errno.h");
        symlink(headers.join("include/linux"), sdk.join("include/linux")).required("symlink linux");
        symlink(headers.join("include/asm"), sdk.join("include/asm")).required("symlink asm");

        let split_a = command_native_setting(home_s, sdk_s, "test", LINUX_HOST, alloc).unwrap_or_else(|e| panic!("{e}"));
        let expected_extra = fs::canonicalize(&headers).required("canon headers");
        assert_eq!(split_a.sdk_extra.as_ref().map(|s| s.as_str()), expected_extra.to_str());
        assert_eq!(split_a.sdk_version.len(), 64);
        assert_ne!(split_a.sdk_version.as_str(), owned.sdk_version.as_str());

        // Identical header bytes in a different directory produce the exact same path-independent `sdk_version`.
        let sdk_copy = home.join("glibc-copy");
        let headers_copy = home.join("linux-headers-copy");
        fs::create_dir_all(sdk_copy.join("include")).required("copy inc");
        fs::create_dir_all(headers_copy.join("include/linux")).required("copy linux");
        fs::create_dir_all(headers_copy.join("include/asm")).required("copy asm");
        fs::write(sdk_copy.join(LINUX_HOST_SYSROOT_MARKER), b"#define __GLIBC__ 2\n").required("copy features.h");
        fs::write(headers_copy.join("include/linux/version.h"), b"#define LINUX_VERSION_CODE 1\n").required("copy version.h");
        fs::write(headers_copy.join("include/asm/errno.h"), b"#define EINVAL 22\n").required("copy asm/errno.h");
        symlink(headers_copy.join("include/linux"), sdk_copy.join("include/linux")).required("copy symlink linux");
        symlink(headers_copy.join("include/asm"), sdk_copy.join("include/asm")).required("copy symlink asm");
        let split_copy = command_native_setting(home_s, sdk_copy.to_str().required("utf8"), "test", LINUX_HOST, alloc)
            .unwrap_or_else(|e| panic!("{e}"));
        assert_eq!(split_a.sdk_version.as_str(), split_copy.sdk_version.as_str());

        // Changing an arbitrary header (`asm/errno.h`) while keeping `features.h` and `linux/version.h`
        // unchanged MUST invalidate `sdk_version`.
        fs::write(headers.join("include/asm/errno.h"), b"#define EINVAL 22\n#define EAGAIN 11\n").required("asm/errno.h v2");
        let split_b = command_native_setting(home_s, sdk_s, "test", LINUX_HOST, alloc).unwrap_or_else(|e| panic!("{e}"));
        assert_ne!(split_a.sdk_version.as_str(), split_b.sdk_version.as_str());

        // Retargeting a directory symlink (`include/asm` from `arch-a` to `arch-b` while BOTH
        // target trees remain present on disk) MUST move `sdk_version`.
        let retarget_sdk = home.join("glibc-retarget");
        fs::create_dir_all(retarget_sdk.join("include/arch-a")).required("arch-a");
        fs::create_dir_all(retarget_sdk.join("include/arch-b")).required("arch-b");
        fs::write(retarget_sdk.join(LINUX_HOST_SYSROOT_MARKER), b"#define __GLIBC__ 2\n").required("retarget features.h");
        fs::write(retarget_sdk.join("include/arch-a/errno.h"), b"#define EINVAL 22\n").required("arch-a errno.h");
        fs::write(retarget_sdk.join("include/arch-b/errno.h"), b"#define EINVAL 99\n").required("arch-b errno.h");
        symlink(retarget_sdk.join("include/arch-a"), retarget_sdk.join("include/asm")).required("asm -> arch-a");
        let retarget_a = command_native_setting(home_s, retarget_sdk.to_str().required("utf8"), "test", LINUX_HOST, alloc)
            .unwrap_or_else(|e| panic!("{e}"));
        fs::remove_file(retarget_sdk.join("include/asm")).required("rm asm link");
        symlink(retarget_sdk.join("include/arch-b"), retarget_sdk.join("include/asm")).required("asm -> arch-b");
        let retarget_b = command_native_setting(home_s, retarget_sdk.to_str().required("utf8"), "test", LINUX_HOST, alloc)
            .unwrap_or_else(|e| panic!("{e}"));
        assert_ne!(
            retarget_a.sdk_version.as_str(),
            retarget_b.sdk_version.as_str(),
            "retargeting directory symlink include/asm must move sdk_version even when both target dirs stay on disk"
        );

        // Split libc runtime `sdk_lib` is canonicalized, stored, and hashed into `sdk_version`:
        // changing any link input (e.g. `crt1.o`) invalidates `sdk_version`.
        let libc_lib = home.join("glibc-2.44/lib");
        fs::create_dir_all(&libc_lib).required("glibc lib");
        fs::write(libc_lib.join("crt1.o"), b"crt-v1").required("crt1.o");
        fs::write(libc_lib.join("libc.so"), b"GROUP ( libc.so.6 )\n").required("libc.so");
        let libc_lib_s = libc_lib.to_str().required("utf8");
        let with_lib_a = crate::native_setting::command_native_setting_with_lib(
            home_s,
            sdk_s,
            Some(libc_lib_s),
            "test",
            LINUX_HOST,
            alloc,
        )
        .unwrap_or_else(|e| panic!("{e}"));
        let expected_lib = fs::canonicalize(&libc_lib).required("canon lib");
        assert_eq!(with_lib_a.sdk_lib.as_ref().map(|s| s.as_str()), expected_lib.to_str());
        assert_ne!(with_lib_a.sdk_version.as_str(), split_b.sdk_version.as_str());

        fs::write(libc_lib.join("crt1.o"), b"crt-v2").required("crt1.o v2");
        let with_lib_b = crate::native_setting::command_native_setting_with_lib(
            home_s,
            sdk_s,
            Some(libc_lib_s),
            "test",
            LINUX_HOST,
            alloc,
        )
        .unwrap_or_else(|e| panic!("{e}"));
        assert_ne!(with_lib_a.sdk_version.as_str(), with_lib_b.sdk_version.as_str());

        // Codex #4730283381: retargeting a symlink between two files with IDENTICAL contents
        // MUST move `sdk_version` (native code can observe `readlink`), while two content-identical
        // symlinked trees at different root paths keep the same path-independent `sdk_version`.
        let sym_a = home.join("sym-ident-a/usr");
        let sym_b = home.join("sym-ident-b/usr");
        for root_dir in [&sym_a, &sym_b] {
            fs::create_dir_all(root_dir.join("include")).required("sym inc");
            fs::write(root_dir.join(LINUX_HOST_SYSROOT_MARKER), b"#define __GLIBC__ 2\n").required("sym features.h");
            fs::write(root_dir.join("include/target_one.h"), b"int identical;\n").required("target_one.h");
            fs::write(root_dir.join("include/target_two.h"), b"int identical;\n").required("target_two.h");
            symlink("target_one.h", root_dir.join("include/alias.h")).required("alias -> target_one.h");
        }
        let sym_a_v1 = command_native_setting(home_s, sym_a.to_str().required("utf8"), "test", LINUX_HOST, alloc)
            .unwrap_or_else(|e| panic!("{e}"));
        let sym_b_v1 = command_native_setting(home_s, sym_b.to_str().required("utf8"), "test", LINUX_HOST, alloc)
            .unwrap_or_else(|e| panic!("{e}"));
        assert_eq!(
            sym_a_v1.sdk_version.as_str(),
            sym_b_v1.sdk_version.as_str(),
            "identical relative symlinks at different root paths must produce equal sdk_version"
        );
        // Retarget `alias.h` to `target_two.h` (identical byte content!): digest MUST change.
        fs::remove_file(sym_a.join("include/alias.h")).required("rm alias.h");
        symlink("target_two.h", sym_a.join("include/alias.h")).required("alias -> target_two.h");
        let sym_a_v2 = command_native_setting(home_s, sym_a.to_str().required("utf8"), "test", LINUX_HOST, alloc)
            .unwrap_or_else(|e| panic!("{e}"));
        assert_ne!(
            sym_a_v1.sdk_version.as_str(),
            sym_a_v2.sdk_version.as_str(),
            "retargeting a symlink between two identical-content files must move sdk_version (Codex #4730283381)"
        );

        // `OwnedNativeSetting::setting` and `NativeRun::setting` must preserve ALL Linux/NixOS
        // fields (`sdk_extra`, `sdk_lib`, `sdk_dynamic_linker`, `sdk_rpaths`, `sdk_version`,
        // `sysroot`) rather than dropping them when lending `NativeSetting`.
        let dyn_loader = libc_lib.join("ld-linux-aarch64.so.1");
        fs::write(&dyn_loader, b"ldso").required("ldso");
        let extra_rpath = home.join("extra-rt/lib");
        fs::create_dir_all(&extra_rpath).required("extra rpath");
        fs::write(extra_rpath.join("libfoo.so"), b"foo").required("libfoo.so");
        let extra_rpaths = [extra_rpath.to_str().required("utf8 rpath")];
        let full_owned = crate::native_setting::command_native_setting_with_link(
            home_s,
            sdk_s,
            crate::native_setting::LinuxLinkInputs {
                lib_dir: Some(libc_lib_s),
                dynamic_linker: Some(dyn_loader.to_str().required("utf8 dyn")),
                rpaths: &extra_rpaths,
            },
            "test",
            LINUX_HOST,
            alloc,
        )
        .unwrap_or_else(|e| panic!("{e}"));
        let jobs = jobserver(&full_owned);
        let sim_io = bstd::io::Io::sim(3);
        let sim_root = sim_io.need_fs().required("sim fs").root();
        let lent = full_owned.setting(&jobs, &sim_root);
        assert_eq!(lent.sysroot, Sysroot::LinuxHost);
        assert_eq!(lent.sdk_version, full_owned.sdk_version.as_str());
        assert_eq!(lent.sdk_extra, expected_extra.to_str());
        assert_eq!(lent.sdk_lib, expected_lib.to_str());
        let expected_dyn = fs::canonicalize(&dyn_loader).required("canon dyn");
        assert_eq!(lent.sdk_dynamic_linker, expected_dyn.to_str());
        let expected_rpath = fs::canonicalize(&extra_rpath).required("canon rpath");
        let lent_rpaths: std::vec::Vec<&str> = lent.sdk_rpaths.iter().collect();
        assert_eq!(lent_rpaths, [expected_rpath.to_str().required("utf8")]);
        jobs.end().unwrap_or_else(|e| panic!("{e}"));

        // Streaming sysroot hashing allows large shared libraries (>64 MiB, e.g. `libLLVM.so` in
        // an ambient Nix `NIX_LDFLAGS` rpath) in O(1) memory without failing sysroot resolution.
        let large_rpath = home.join("large-rpath/lib");
        fs::create_dir_all(&large_rpath).required("large rpath");
        let large_so = large_rpath.join("libLLVM-23.so");
        let f = fs::File::create(&large_so).required("create large so");
        f.set_len(65 * 1024 * 1024).required("set_len 65 MiB sparse file");
        drop(f);
        let large_rpaths = [large_rpath.to_str().required("utf8 large rpath")];
        let with_large = crate::native_setting::command_native_setting_with_link(
            home_s,
            sdk_s,
            crate::native_setting::LinuxLinkInputs {
                lib_dir: Some(libc_lib_s),
                dynamic_linker: Some(dyn_loader.to_str().required("utf8 dyn")),
                rpaths: &large_rpaths,
            },
            "test",
            LINUX_HOST,
            alloc,
        )
        .unwrap_or_else(|e| panic!("large (>64 MiB) library in rpath must stream-hash cleanly: {e}"));
        assert_eq!(with_large.sdk_version.len(), 64);
        assert_ne!(with_large.sdk_version.as_str(), full_owned.sdk_version.as_str());

        // FHS Linux: external header symlinks, FHS libc/CRT files, AND host-arch C++/GCC runtime
        // (`libstdc++.so*`, `libgcc_s.so*`, `lib/gcc/<triple>/<ver>/crtbeginS.o` + `libgcc.a` +
        // `libstdc++.so`) are all hashed into `sdk_version` AND exported in `sdk_extra_reads` for
        // Landlock, while unrelated sibling `.so` files in `/usr/lib/<multiarch>` and foreign-arch
        // cross-libc directories are neither hashed nor granted.
        let fhs_full = home.join("fhs-full/usr");
        let fhs_inc_clang = fhs_full.join("include/clang/19");
        let ext_clang_inc = home.join("ext-llvm-19/lib/clang/19/include");
        let ext_file_dir = home.join("ext-file-header");
        let fhs_lib_arm = fhs_full.join("lib/aarch64-linux-gnu");
        let fhs_lib_x86 = fhs_full.join("lib/x86_64-linux-gnu");
        let fhs_gcc_arm_12 = fhs_full.join("lib/gcc/aarch64-linux-gnu/12");
        let fhs_gcc_arm_14 = fhs_full.join("lib/gcc/aarch64-linux-gnu/14");
        let fhs_gcc_arm_15_no_pie = fhs_full.join("lib/gcc/aarch64-linux-gnu/15");
        let fhs_gcc_arm_16_no_cxx = fhs_full.join("lib/gcc/aarch64-linux-gnu/16");
        let fhs_gcc_x86_14 = fhs_full.join("lib/gcc/x86_64-linux-gnu/14");
        for dir in [
            &fhs_inc_clang,
            &ext_clang_inc,
            &ext_file_dir,
            &fhs_lib_arm,
            &fhs_lib_x86,
            &fhs_gcc_arm_12,
            &fhs_gcc_arm_14,
            &fhs_gcc_arm_15_no_pie,
            &fhs_gcc_arm_16_no_cxx,
            &fhs_gcc_x86_14,
        ] {
            fs::create_dir_all(dir).required("fhs dir");
        }
        fs::write(fhs_full.join(LINUX_HOST_SYSROOT_MARKER), b"#define __GLIBC__ 2\n").required("fhs features.h");
        fs::write(ext_clang_inc.join("stddef.h"), b"typedef unsigned long size_t;\n").required("ext stddef.h");
        fs::write(ext_file_dir.join("real.h"), b"#define EXT_VER 1\n").required("ext real.h");
        std::os::unix::fs::symlink(&ext_clang_inc, fhs_inc_clang.join("include")).required("symlink clang inc");
        std::os::unix::fs::symlink(ext_file_dir.join("real.h"), fhs_full.join("include/ext.h")).required("symlink ext.h");
        fs::write(fhs_lib_arm.join("crt1.o"), b"fhs-arm-crt1-v1").required("fhs arm crt1.o");
        fs::write(fhs_lib_arm.join("libc.so"), b"GROUP ( libc.so.6 )\n").required("fhs arm libc.so");
        fs::write(fhs_lib_arm.join("libc.so.6"), b"fhs-arm-libc6-v1").required("fhs arm libc.so.6");
        fs::write(fhs_lib_arm.join("libstdc++.so.6.0.33"), b"fhs-arm-libstdcxx-v1").required("fhs arm libstdc++");
        std::os::unix::fs::symlink(fhs_lib_arm.join("libstdc++.so.6.0.33"), fhs_lib_arm.join("libstdc++.so.6")).required("symlink arm libstdc++.so.6");
        fs::write(fhs_lib_arm.join("libgcc_s.so.1"), b"fhs-arm-libgcc_s-v1").required("fhs arm libgcc_s");
        fs::write(fhs_lib_arm.join("ld-linux-aarch64.so.1"), b"fhs-arm-ldso-v1").required("fhs arm ldso");
        fs::write(fhs_lib_arm.join("libunrelated-desktop.so"), b"desktop-blob").required("unrelated so");
        fs::write(fhs_gcc_arm_12.join("crtbegin.o"), b"gcc12-crtbegin").required("gcc12 crtbegin");
        fs::write(fhs_gcc_arm_12.join("crtbeginS.o"), b"gcc12-crtbeginS").required("gcc12 crtbeginS");
        fs::write(fhs_gcc_arm_12.join("crtend.o"), b"gcc12-crtend").required("gcc12 crtend");
        fs::write(fhs_gcc_arm_12.join("crtendS.o"), b"gcc12-crtendS").required("gcc12 crtendS");
        fs::write(fhs_gcc_arm_12.join("libgcc.a"), b"gcc12-libgcc").required("gcc12 libgcc");
        fs::write(fhs_gcc_arm_12.join("libgcc_s.so"), b"gcc12-libgcc_s").required("gcc12 libgcc_s");
        fs::write(fhs_gcc_arm_12.join("libstdc++.so"), b"gcc12-libstdcxx").required("gcc12 libstdcxx");
        fs::write(fhs_gcc_arm_14.join("crtbegin.o"), b"gcc14-crtbegin-v1").required("gcc14 crtbegin");
        fs::write(fhs_gcc_arm_14.join("crtbeginS.o"), b"gcc14-crtbeginS-v1").required("gcc14 crtbeginS");
        fs::write(fhs_gcc_arm_14.join("crtend.o"), b"gcc14-crtend-v1").required("gcc14 crtend");
        fs::write(fhs_gcc_arm_14.join("crtendS.o"), b"gcc14-crtendS-v1").required("gcc14 crtendS");
        fs::write(fhs_gcc_arm_14.join("libgcc.a"), b"gcc14-libgcc-v1").required("gcc14 libgcc");
        fs::write(fhs_gcc_arm_14.join("libgcc_s.so"), b"gcc14-libgcc_s-v1").required("gcc14 libgcc_s");
        std::os::unix::fs::symlink(fhs_lib_arm.join("libstdc++.so.6.0.33"), fhs_gcc_arm_14.join("libstdc++.so")).required("symlink gcc14 libstdc++.so");
        // Incomplete newer GCC 15 (has non-PIE crtbegin/crtend + libgcc + libstdc++ but lacks PIE
        // crtbeginS.o/crtendS.o) and GCC 16 (has PIE + non-PIE + libgcc but lacks libstdc++.so):
        // both must be skipped in favor of complete GCC 14.
        fs::write(fhs_gcc_arm_15_no_pie.join("crtbegin.o"), b"gcc15-crtbegin").required("gcc15 crtbegin");
        fs::write(fhs_gcc_arm_15_no_pie.join("crtend.o"), b"gcc15-crtend").required("gcc15 crtend");
        fs::write(fhs_gcc_arm_15_no_pie.join("libgcc.a"), b"gcc15-libgcc").required("gcc15 libgcc");
        fs::write(fhs_gcc_arm_15_no_pie.join("libgcc_s.so"), b"gcc15-libgcc_s").required("gcc15 libgcc_s");
        fs::write(fhs_gcc_arm_15_no_pie.join("libstdc++.so"), b"gcc15-libstdcxx").required("gcc15 libstdcxx");
        fs::write(fhs_gcc_arm_16_no_cxx.join("crtbegin.o"), b"gcc16-crtbegin").required("gcc16 crtbegin");
        fs::write(fhs_gcc_arm_16_no_cxx.join("crtbeginS.o"), b"gcc16-crtbeginS").required("gcc16 crtbeginS");
        fs::write(fhs_gcc_arm_16_no_cxx.join("crtend.o"), b"gcc16-crtend").required("gcc16 crtend");
        fs::write(fhs_gcc_arm_16_no_cxx.join("crtendS.o"), b"gcc16-crtendS").required("gcc16 crtendS");
        fs::write(fhs_gcc_arm_16_no_cxx.join("libgcc.a"), b"gcc16-libgcc").required("gcc16 libgcc");
        fs::write(fhs_gcc_arm_16_no_cxx.join("libgcc_s.so"), b"gcc16-libgcc_s").required("gcc16 libgcc_s");

        // Foreign cross-libc (x86_64) present beside aarch64: each host triple must pick ONLY its own arch.
        fs::write(fhs_lib_x86.join("crt1.o"), b"fhs-x86-crt1").required("fhs x86 crt1.o");
        fs::write(fhs_lib_x86.join("libc.so"), b"GROUP ( libc.so.6 )\n").required("fhs x86 libc.so");
        fs::write(fhs_lib_x86.join("libc.so.6"), b"fhs-x86-libc6").required("fhs x86 libc.so.6");
        fs::write(fhs_lib_x86.join("ld-linux-x86-64.so.2"), b"fhs-x86-ldso").required("fhs x86 ldso");
        fs::write(fhs_gcc_x86_14.join("crtbegin.o"), b"x86-gcc14-crtbegin").required("x86 gcc14 crtbegin");
        fs::write(fhs_gcc_x86_14.join("crtbeginS.o"), b"x86-gcc14-crtbeginS").required("x86 gcc14 crtbeginS");
        fs::write(fhs_gcc_x86_14.join("crtend.o"), b"x86-gcc14-crtend").required("x86 gcc14 crtend");
        fs::write(fhs_gcc_x86_14.join("crtendS.o"), b"x86-gcc14-crtendS").required("x86 gcc14 crtendS");
        fs::write(fhs_gcc_x86_14.join("libgcc.a"), b"x86-gcc14-libgcc").required("x86 gcc14 libgcc");
        fs::write(fhs_gcc_x86_14.join("libgcc_s.so"), b"x86-gcc14-libgcc_s").required("x86 gcc14 libgcc_s");
        fs::write(fhs_gcc_x86_14.join("libstdc++.so"), b"x86-gcc14-libstdcxx").required("x86 gcc14 libstdc++");

        let fhs_s = fhs_full.to_str().required("utf8 fhs");
        let fhs_owned_v1 = command_native_setting(home_s, fhs_s, "test", LINUX_HOST, alloc)
            .unwrap_or_else(|e| panic!("FHS full setting failed: {e}"));
        let canon_ext_dir = fs::canonicalize(&ext_clang_inc).required("canon ext dir");
        let canon_ext_file = fs::canonicalize(ext_file_dir.join("real.h")).required("canon ext file");
        let canon_fhs_lib = fs::canonicalize(&fhs_lib_arm).required("canon fhs lib");
        let canon_fhs_x86_lib = fs::canonicalize(&fhs_lib_x86).required("canon fhs x86 lib");
        let canon_gcc_arm_14 = fs::canonicalize(&fhs_gcc_arm_14).required("canon gcc14 arm");
        let canon_gcc_x86_14 = fs::canonicalize(&fhs_gcc_x86_14).required("canon gcc14 x86");
        let canon_crt1 = fs::canonicalize(fhs_lib_arm.join("crt1.o")).required("canon crt1");
        let canon_libc6 = fs::canonicalize(fhs_lib_arm.join("libc.so.6")).required("canon libc6");
        let canon_libstdcxx = fs::canonicalize(fhs_lib_arm.join("libstdc++.so.6.0.33")).required("canon libstdc++");
        let canon_libgcc_s = fs::canonicalize(fhs_lib_arm.join("libgcc_s.so.1")).required("canon libgcc_s");
        let canon_ldso = fs::canonicalize(fhs_lib_arm.join("ld-linux-aarch64.so.1")).required("canon ldso");
        let canon_x86_ldso = fs::canonicalize(fhs_lib_x86.join("ld-linux-x86-64.so.2")).required("canon x86 ldso");
        let canon_unrelated = fs::canonicalize(fhs_lib_arm.join("libunrelated-desktop.so")).required("canon unrelated");

        assert_eq!(fhs_owned_v1.sdk_lib.as_deref(), canon_fhs_lib.to_str());
        assert_eq!(fhs_owned_v1.sdk_gcc_lib.as_deref(), canon_gcc_arm_14.to_str(), "must pick highest host GCC version dir");
        assert_eq!(fhs_owned_v1.sdk_dynamic_linker.as_deref(), canon_ldso.to_str());
        let fhs_jobs = jobserver(&fhs_owned_v1);
        let fhs_lent = fhs_owned_v1.setting(&fhs_jobs, &sim_root);
        assert_eq!(fhs_lent.sdk_gcc_lib, canon_gcc_arm_14.to_str());
        let extra_reads: std::vec::Vec<&str> = fhs_lent.sdk_extra_reads.iter().collect();
        assert!(extra_reads.contains(&canon_ext_dir.to_str().required("utf8")), "external header dir symlink target must be granted: {extra_reads:?}");
        assert!(extra_reads.contains(&canon_ext_file.to_str().required("utf8")), "external header file symlink target must be granted: {extra_reads:?}");
        assert!(extra_reads.contains(&canon_crt1.to_str().required("utf8")), "FHS crt1.o must be granted: {extra_reads:?}");
        assert!(extra_reads.contains(&canon_libc6.to_str().required("utf8")), "FHS libc.so.6 must be granted: {extra_reads:?}");
        assert!(extra_reads.contains(&canon_libstdcxx.to_str().required("utf8")), "FHS libstdc++ must be granted: {extra_reads:?}");
        assert!(extra_reads.contains(&canon_libgcc_s.to_str().required("utf8")), "FHS libgcc_s must be granted: {extra_reads:?}");
        assert!(extra_reads.contains(&canon_gcc_arm_14.to_str().required("utf8")), "hashed FHS GCC runtime dir must be granted 1:1: {extra_reads:?}");
        assert!(extra_reads.contains(&canon_ldso.to_str().required("utf8")), "FHS ld-linux must be granted: {extra_reads:?}");
        assert!(!extra_reads.contains(&canon_fhs_lib.to_str().required("utf8")), "FHS must grant hashed libc files, not blanket /usr/lib/<arch>: {extra_reads:?}");
        assert!(!extra_reads.contains(&canon_unrelated.to_str().required("utf8")), "unrelated /usr/lib .so must not be granted: {extra_reads:?}");
        fhs_jobs.end().unwrap_or_else(|e| panic!("{e}"));

        // Multiarch host selection: `x86_64-unknown-linux-gnu` MUST select `x86_64-linux-gnu` +
        // `ld-linux-x86-64.so.2` + `lib/gcc/x86_64-linux-gnu/14`, NEVER `aarch64-linux-gnu`!
        let fhs_x86_resolved = crate::native_setting::resolve_linux_sysroot(
            fhs_s,
            crate::native_setting::LinuxLinkInputs::default(),
            "x86_64-unknown-linux-gnu",
            alloc,
        )
        .unwrap_or_else(|e| panic!("x86_64 FHS resolve failed: {e}"));
        assert_eq!(fhs_x86_resolved.sdk_lib.as_deref(), canon_fhs_x86_lib.to_str());
        assert_eq!(fhs_x86_resolved.sdk_gcc_lib.as_deref(), canon_gcc_x86_14.to_str());
        assert_eq!(fhs_x86_resolved.sdk_dynamic_linker.as_deref(), canon_x86_ldso.to_str());
        assert!(!fhs_x86_resolved.sdk_extra_reads.iter().any(|p| p.as_str().contains("aarch64")), "x86_64 resolve must never pull in aarch64 libs");

        // Editing a hashed FHS libc file, C++ runtime file, GCC CRT file, any unlisted file in the
        // granted GCC runtime dir (e.g. `libgomp.a`), OR external symlink target MUST move `sdk_version`.
        fs::write(fhs_lib_arm.join("libc.so.6"), b"fhs-arm-libc6-v2").required("fhs libc.so.6 v2");
        let fhs_owned_v2 = command_native_setting(home_s, fhs_s, "test", LINUX_HOST, alloc)
            .unwrap_or_else(|e| panic!("{e}"));
        assert_ne!(fhs_owned_v1.sdk_version.as_str(), fhs_owned_v2.sdk_version.as_str(), "updating FHS libc.so.6 must invalidate sdk_version");

        fs::write(fhs_lib_arm.join("libstdc++.so.6.0.33"), b"fhs-arm-libstdcxx-v2").required("fhs libstdc++ v2");
        let fhs_owned_v2b = command_native_setting(home_s, fhs_s, "test", LINUX_HOST, alloc)
            .unwrap_or_else(|e| panic!("{e}"));
        assert_ne!(fhs_owned_v2.sdk_version.as_str(), fhs_owned_v2b.sdk_version.as_str(), "updating FHS libstdc++ must invalidate sdk_version");

        fs::write(fhs_gcc_arm_14.join("crtbeginS.o"), b"gcc14-crtbeginS-v2").required("fhs crtbeginS v2");
        let fhs_owned_v2c = command_native_setting(home_s, fhs_s, "test", LINUX_HOST, alloc)
            .unwrap_or_else(|e| panic!("{e}"));
        assert_ne!(fhs_owned_v2b.sdk_version.as_str(), fhs_owned_v2c.sdk_version.as_str(), "updating FHS GCC crtbeginS.o must invalidate sdk_version");

        fs::write(fhs_gcc_arm_14.join("libgomp.a"), b"gcc14-libgomp-v1").required("fhs libgomp.a v1");
        let fhs_owned_v2d = command_native_setting(home_s, fhs_s, "test", LINUX_HOST, alloc)
            .unwrap_or_else(|e| panic!("{e}"));
        assert_ne!(fhs_owned_v2c.sdk_version.as_str(), fhs_owned_v2d.sdk_version.as_str(), "adding any file (libgomp.a) in granted GCC runtime dir must invalidate sdk_version");

        fs::write(fhs_gcc_arm_14.join("libgomp.a"), b"gcc14-libgomp-v2").required("fhs libgomp.a v2");
        let fhs_owned_v2e = command_native_setting(home_s, fhs_s, "test", LINUX_HOST, alloc)
            .unwrap_or_else(|e| panic!("{e}"));
        assert_ne!(fhs_owned_v2d.sdk_version.as_str(), fhs_owned_v2e.sdk_version.as_str(), "modifying libgomp.a in granted GCC runtime dir must invalidate sdk_version");

        fs::write(ext_clang_inc.join("stddef.h"), b"typedef unsigned long long size_t;\n").required("ext stddef.h v2");
        let fhs_owned_v3 = command_native_setting(home_s, fhs_s, "test", LINUX_HOST, alloc)
            .unwrap_or_else(|e| panic!("{e}"));
        assert_ne!(fhs_owned_v2e.sdk_version.as_str(), fhs_owned_v3.sdk_version.as_str(), "updating external symlinked header must invalidate sdk_version");

        // Unfiltered sysroot traversal: empty directories AND `target/`/`.git`/`.blaze` subtrees
        // inside granted sysroot directories must ALL change `sdk_digest` (Rule 21).
        fs::create_dir_all(fhs_full.join("include/empty_dir")).required("empty_dir");
        let fhs_owned_v3_empty = command_native_setting(home_s, fhs_s, "test", LINUX_HOST, alloc)
            .unwrap_or_else(|e| panic!("{e}"));
        assert_ne!(
            fhs_owned_v3.sdk_version.as_str(),
            fhs_owned_v3_empty.sdk_version.as_str(),
            "adding an empty directory under granted <sdk>/include must invalidate sdk_version"
        );

        fs::create_dir_all(fhs_full.join("include/target")).required("include/target");
        fs::write(fhs_full.join("include/target/probe.h"), b"#define TARGET_PROBE 1\n").required("target/probe.h");
        let fhs_owned_v3_target = command_native_setting(home_s, fhs_s, "test", LINUX_HOST, alloc)
            .unwrap_or_else(|e| panic!("{e}"));
        assert_ne!(
            fhs_owned_v3_empty.sdk_version.as_str(),
            fhs_owned_v3_target.sdk_version.as_str(),
            "adding a file under granted <sdk>/include/target/ must invalidate sdk_version"
        );

        fs::create_dir_all(fhs_full.join("include/.git")).required("include/.git");
        fs::write(fhs_full.join("include/.git/HEAD"), b"ref: refs/heads/main\n").required(".git/HEAD");
        let fhs_owned_v3_git = command_native_setting(home_s, fhs_s, "test", LINUX_HOST, alloc)
            .unwrap_or_else(|e| panic!("{e}"));
        assert_ne!(
            fhs_owned_v3_target.sdk_version.as_str(),
            fhs_owned_v3_git.sdk_version.as_str(),
            "adding a file under granted <sdk>/include/.git/ must invalidate sdk_version"
        );

        // Pre-commit revalidation (`verify_linux_sysroot_unchanged`): passes when sysroot is
        // unchanged, and refuses loudly if the sysroot mutates between resolution and commit.
        let resolved_before = crate::native_setting::resolve_linux_sysroot(
            fhs_s,
            crate::native_setting::LinuxLinkInputs::default(),
            LINUX_HOST,
            alloc,
        )
        .required("resolve before");
        crate::native_setting::verify_linux_sysroot_unchanged(
            fhs_s,
            crate::native_setting::LinuxLinkInputs::default(),
            LINUX_HOST,
            resolved_before.sdk_digest,
            alloc,
        )
        .required("unchanged sysroot must pass pre-commit revalidation");
        fs::write(fhs_full.join("include/target/probe.h"), b"#define TARGET_PROBE 2\n").required("mutate target/probe.h");
        let changed_err = crate::native_setting::verify_linux_sysroot_unchanged(
            fhs_s,
            crate::native_setting::LinuxLinkInputs::default(),
            LINUX_HOST,
            resolved_before.sdk_digest,
            alloc,
        )
        .expect_err("mutated sysroot must be refused before commit");
        let msg = changed_err.to_string();
        assert!(
            matches!(&changed_err, NativeSettingError::SysrootChanged { .. })
                && msg.contains("changed during execution")
                && msg.contains("refusing to commit outputs"),
            "unexpected sysroot mutation error: {msg}"
        );

        // Negative control: a symlink loop on `<sdk>/include/linux` propagates `NoSdk` naming
        // `include/linux` instead of silently dropping `sdk_extra`.
        let broken_sdk = home.join("glibc-broken");
        fs::create_dir_all(broken_sdk.join("include")).required("broken inc");
        fs::write(broken_sdk.join(LINUX_HOST_SYSROOT_MARKER), b"#define __GLIBC__ 2\n").required("broken features.h");
        symlink(broken_sdk.join("include/linux"), broken_sdk.join("include/linux")).required("loop symlink");
        let loop_err = command_native_setting(home_s, broken_sdk.to_str().required("utf8"), "test", LINUX_HOST, alloc)
            .expect_err("symlink loop on include/linux must fail with NoSdk");
        match loop_err {
            NativeSettingError::NoSdk { path, .. } => {
                assert!(path.as_str().ends_with("/include/linux"), "expected include/linux path, got {}", path.as_str());
            }
            other => panic!("expected NoSdk, got {other}"),
        }

        // Negative control: symlinks to non-regular targets (`/dev/zero`, `/dev/null`, and a real
        // Unix FIFO) inside a non-FHS sysroot must be rejected immediately as `NoSdk` without
        // opening or blocking.
        let fifo_dir = home.join("fifo-target");
        fs::create_dir_all(&fifo_dir).required("fifo dir");
        let fifo_path = fifo_dir.join("hang.fifo");
        let fifo_c = CString::new(fifo_path.to_str().required("utf8 fifo")).required("cstr");
        blaze_sys::posix::proc::make_fifo(blaze_sys::Path::new(&fifo_c), 0o600).required("mkfifo failed");

        for (tag, target) in [
            ("dev-null", Path::new("/dev/null")),
            ("dev-zero", Path::new("/dev/zero")),
            ("fifo", fifo_path.as_path()),
        ] {
            let hostile_sdk = home.join(format!("glibc-hostile-{tag}"));
            fs::create_dir_all(hostile_sdk.join("include")).required("hostile inc");
            fs::write(hostile_sdk.join(LINUX_HOST_SYSROOT_MARKER), b"#define __GLIBC__ 2\n").required("hostile features.h");
            symlink(target, hostile_sdk.join("include/hostile.h")).required("hostile symlink");
            let err = command_native_setting(home_s, hostile_sdk.to_str().required("utf8"), "test", LINUX_HOST, alloc)
                .expect_err("non-regular symlink target must be refused immediately");
            match err {
                NativeSettingError::NoSdk { path, .. } => {
                    assert!(path.as_str().ends_with("/include/hostile.h"), "expected hostile.h path for {tag}, got {}", path.as_str());
                }
                other => panic!("expected NoSdk for {tag}, got {other}"),
            }
        }
    }
    let _ = fs::remove_dir_all(&home);
}

#[test]
fn pinned_sysroot_is_accepted_and_threads_target_sysroot_and_darwin_min_into_clang_args() {
    let alloc = blaze_own::testing::heap().alloc();
    let home = folder("pinned-sysroot");
    let linux_host = "x86_64-unknown-linux-gnu";
    let linux_pin = blaze_build_script::toolchain::clang_pin(blaze_pins::CLANG_JSON, linux_host).required("x86_64 linux clang pin");
    let linux_pin_hex = blaze_hex::encode_in(&linux_pin.sha256, alloc);
    let shelf = home.join(SHELF_DIR).join(linux_pin_hex.as_str());
    for member in SHELF_MEMBERS_LINUX {
        let path = shelf.join(member);
        if member == "lib/clang" {
            fs::create_dir_all(&path).required("resource dir");
        } else {
            fs::create_dir_all(path.parent().required("linux shelf parent")).required("linux shelf dir");
            fs::write(&path, b"").required("linux shelf member");
        }
    }

    // 1. Pinned Darwin sysroot with `SDKSettings.json` + `SystemVersion.plist`.
    let darwin_sdk = home.join("sysroots/MacOSX15.sdk");
    fs::create_dir_all(darwin_sdk.join("System/Library/CoreServices")).required("darwin sdk dirs");
    fs::write(darwin_sdk.join("SDKSettings.json"), br#"{"Version": "15.2"}"#).required("SDKSettings.json");
    fs::write(
        darwin_sdk.join("System/Library/CoreServices/SystemVersion.plist"),
        b"<plist><dict><key>ProductBuildVersion</key><string>24C101</string></dict></plist>",
    )
    .required("SystemVersion.plist");

    let home_s = home.to_str().required("utf8 home");
    let sysroots_root = home.join(".blaze/sysroots");
    let sysroots_s = sysroots_root.to_str().required("utf8 sysroots root");
    let darwin_s = darwin_sdk.to_str().required("utf8 darwin sdk");

    let (real_path, digest, source) =
        resolve_verified_pinned_sysroot("aarch64-apple-darwin", Some(darwin_s), Some(sysroots_s), alloc)
            .required("resolve pinned darwin sysroot via env override");
    assert!(source == PinnedSysrootSource::EnvVar);
    let Ok(verified) = verify_pinned_sysroot("aarch64-apple-darwin", real_path.as_str(), source, digest, |_| Some(digest)) else {
        panic!("verified proof token");
    };

    let owned = command_native_setting_for_pinned(home_s, &verified, "cross-darwin", linux_host, alloc)
        .required("command_native_setting_for_pinned must accept VerifiedPinnedSysroot");
    bstd::test::assert_eq!(owned.sysroot, Sysroot::Pinned { sha256: digest });
    bstd::test::assert_eq!(owned.sdk.as_str(), real_path.as_str());
    let digest_hex = blaze_hex::encode_in(&digest, alloc);
    bstd::test::assert_eq!(owned.sdk_version.as_str(), digest_hex.as_str());

    // 2. Pin table specifying a 64-hex pinned sysroot directly is accepted by `native_setting_with_link_in` (never refused with `PinnedSysroot`).
    let custom_table = format!(
        r#"{{"release": "https://example.invalid/llvm", "targets": {{"{linux_host}": {{"name": "LLVM-23.1.4-Linux-X64.tar.xz", "size": 1, "sha256": "{}"}}}}, "sysroots": {{"{linux_host}": "{}"}}}}"#,
        linux_pin_hex.as_str(),
        digest_hex.as_str(),
    );
    let work = home.join("work-pinned");
    let from_table = native_setting_with_link_in(
        custom_table.as_str(),
        shelf.to_str().required("utf8 shelf"),
        darwin_s,
        LinuxLinkInputs::default(),
        work.to_str().required("utf8 work"),
        linux_host,
        alloc,
    )
    .required("Sysroot::Pinned in clang table must be accepted");
    bstd::test::assert_eq!(from_table.sysroot, Sysroot::Pinned { sha256: digest });
    bstd::test::assert_eq!(from_table.sdk_version.as_str(), digest_hex.as_str());
    fs::write(darwin_sdk.join("changed.h"), b"#define VERSION 2\n").required("add cross header");
    let (_, updated, _) = resolve_verified_pinned_sysroot("aarch64-apple-darwin", Some(darwin_s), Some(sysroots_s), alloc)
        .required("resolve changed sysroot");
    assert_ne!(updated, digest, "a cross header changes the key even when SDK settings are unchanged");

    // 3. Missing pinned sysroot fails loudly naming `BLAZE_SYSROOT_<TRIPLE>` and `~/.blaze/sysroots/<triple>`.
    let Err(missing_err) = resolve_verified_pinned_sysroot(
        "aarch64-apple-darwin",
        Some(home.join("does-not-exist").to_str().required("utf8")),
        Some(sysroots_s),
        alloc,
    ) else {
        panic!("missing pinned sysroot must fail loudly");
    };
    let missing_msg = missing_err.to_string();
    assert!(missing_msg.contains("BLAZE_SYSROOT_AARCH64_APPLE_DARWIN"), "{missing_msg}");
    assert!(missing_msg.contains("~/.blaze/sysroots/aarch64-apple-darwin"), "{missing_msg}");

    // 4. `push_pinned_sysroot_flags` emits `--target=<triple>`, `--sysroot <root>`, and `-mmacosx-version-min=13.0` for Darwin.
    let darwin_flags = with alloc = alloc {
        let mut flags = Scratch::new();
        push_pinned_sysroot_flags("aarch64-apple-darwin", real_path.as_str(), &["-O2"], &mut flags);
        flags
    };
    bstd::test::assert_eq!(darwin_flags.len(), 4);
    let darwin_strs: [&str; 4] = core::array::from_fn(|i| darwin_flags[i].0.as_str());
    bstd::test::assert_eq!(
        darwin_strs,
        [
            "--target=aarch64-apple-darwin",
            "--sysroot",
            real_path.as_str(),
            "-mmacosx-version-min=13.0",
        ]
    );

    // 5. Linux cross target emits `--target`, `--sysroot <root>`, and `-idirafter <root>/include` WITHOUT `-mmacosx-version-min`.
    let linux_flags = with alloc = alloc {
        let mut flags = Scratch::new();
        push_pinned_sysroot_flags("aarch64-unknown-linux-gnu", "/opt/sysroots/linux-arm64", &["-O2"], &mut flags);
        flags
    };
    bstd::test::assert_eq!(linux_flags.len(), 5);
    let linux_strs: [&str; 5] = core::array::from_fn(|i| linux_flags[i].0.as_str());
    bstd::test::assert_eq!(
        linux_strs,
        [
            "--target=aarch64-unknown-linux-gnu",
            "--sysroot",
            "/opt/sysroots/linux-arm64",
            "-idirafter",
            "/opt/sysroots/linux-arm64/include",
        ]
    );

    let _ = fs::remove_dir_all(&home);
}

#[test]
fn custom_env_sysroot_under_sysroots_dir_without_stamps_is_not_treated_as_managed() {
    use crate::clang_shelf::{SYSROOT_ARCHIVE_STAMP, SYSROOT_TREE_STAMP, resolve_cross_sysroot_paths_at_root};
    use crate::native_setting::{installed_digest, pinned_digest};

    let alloc = blaze_own::testing::heap().alloc();
    let root = folder("custom-vs-managed-sysroots");
    let target = "aarch64-apple-darwin";

    let custom_sysroots = root.join("custom/sysroots");
    let custom_dir = custom_sysroots.join(target);
    fs::create_dir_all(&custom_dir).required("custom sysroot dir");
    let pin = blaze_build_script::toolchain::cross_sysroot_pin(blaze_pins::CLANG_JSON, target)
        .required("darwin cross pin");
    fs::write(custom_dir.join(pin.marker), br#"{"Version": "15.2"}"#).required("custom marker");
    fs::write(custom_dir.join("alt-marker.txt"), b"alt").required("alt marker");
    if let Some(archive) = pin.sha256 {
        let receipt_name = format!(".{}.tree.sha256", blaze_hex::Hex(&archive));
        fs::write(custom_sysroots.join(receipt_name), format!("{}\n", "0".repeat(64)))
            .required("unrelated sibling receipt");
    }

    let managed_sysroots = root.join("blaze-home/sysroots");
    fs::create_dir_all(&managed_sysroots).required("managed sysroots root");
    let custom_s = custom_dir.to_str().required("utf8 custom");
    let managed_root_s = managed_sysroots.to_str().required("utf8 managed root");

    let (custom_real, custom_digest, custom_src) =
        resolve_verified_pinned_sysroot(target, Some(custom_s), Some(managed_root_s), alloc)
            .required("custom env path under .../sysroots/<triple> must not be rejected as managed");
    assert!(custom_src == PinnedSysrootSource::EnvVar);
    assert_eq!(
        custom_digest,
        pinned_digest(custom_real.as_str(), pin.marker, alloc).required("live pinned_digest for custom dir"),
    );
    assert!(
        pinned_digest(custom_real.as_str(), "alt-marker.txt", alloc).is_ok(),
        "unmanaged path under .../sysroots/<triple> must not fail with wrong managed sysroot marker",
    );

    let paths = resolve_cross_sysroot_paths_at_root(managed_root_s, target).required("managed paths");
    let managed_dir = std::path::Path::new(&paths.dir);
    fs::create_dir_all(managed_dir).required("managed dir");
    fs::write(managed_dir.join(paths.marker), br#"{"Version": "15.2"}"#).required("managed marker");
    fs::write(managed_dir.join(SYSROOT_ARCHIVE_STAMP), format!("{}\n", paths.digest)).required("archive stamp");
    assert!(
        resolve_verified_pinned_sysroot(target, None, Some(managed_root_s), alloc).is_err(),
        "genuine BLAZE_HOME sysroot with partial managed stamps must fail closed",
    );
    let expected = installed_digest(&paths.dir, paths.marker).required("installed digest");
    let hex = format!("{}", blaze_hex::Hex(&expected));
    fs::write(managed_dir.join(SYSROOT_TREE_STAMP), &hex).required("tree stamp");
    fs::write(managed_dir.with_file_name(format!(".{}.tree.sha256", paths.digest)), &hex).required("receipt");

    let (managed_real, managed_digest, managed_src) =
        resolve_verified_pinned_sysroot(target, None, Some(managed_root_s), alloc)
            .required("genuine managed BLAZE_HOME sysroot");
    assert!(managed_src == PinnedSysrootSource::HomeDefault);
    assert_eq!(managed_digest, expected);
    assert_eq!(
        managed_digest,
        pinned_digest(managed_real.as_str(), paths.marker, alloc).required("managed pinned_digest"),
    );
    assert!(
        pinned_digest(managed_real.as_str(), "alt-marker.txt", alloc).is_err(),
        "managed dir with stamps must still reject wrong marker",
    );

    let _ = fs::remove_dir_all(&root);
}
