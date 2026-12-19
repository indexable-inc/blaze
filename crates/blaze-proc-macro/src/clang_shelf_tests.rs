//! Unit tests for [`crate::clang_shelf`]: shelf path resolution, SHA-256 mismatch rejection
//! (archive & per-member, leaving zero partial directories), idempotent hit, offline error
//! message, real `.tar.xz` unpack, and concurrent publish race safety.

use core::sync::atomic::{AtomicU64, Ordering};
use std::fs;
use std::path::{Path, PathBuf};

use blaze_build_script::toolchain::{SHELF_MEMBERS, SHELF_MEMBERS_LINUX, Sysroot};

use crate::TestValue;
use crate::clang_shelf::{
    ArchiveFetcher, ArchiveUnpacker, ClangShelfError, EnsureOutcome, MACOS_CLANG_CFG, ShelfMode,
    TarXzUnpacker, ensure_shelf_with, resolve_shelf_paths, resolve_shelf_paths_in_table,
    shelf_complete,
};
use crate::native_setting::SHELF_DIR;

static TEST_DIR_SEQ: AtomicU64 = AtomicU64::new(0);

fn fresh_temp_dir(label: &str) -> PathBuf {
    let seq = TEST_DIR_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(std::format!(
        "blaze-clang-shelf-test-{}-{}-{label}",
        std::process::id(),
        seq
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).required("create temp dir");
    dir
}

struct BytesFetcher {
    bytes: std::vec::Vec<u8>,
    chunk_size: usize,
    calls: usize,
}

impl BytesFetcher {
    fn new(bytes: std::vec::Vec<u8>, chunk_size: usize) -> Self {
        Self { bytes, chunk_size: chunk_size.max(1), calls: 0 }
    }
}

impl ArchiveFetcher for BytesFetcher {
    fn fetch(
        &mut self,
        _url: &str,
        _expected_size: u64,
        sink: &mut dyn FnMut(&[u8]) -> Result<(), std::string::String>,
    ) -> Result<(), std::string::String> {
        self.calls += 1;
        for chunk in self.bytes.chunks(self.chunk_size) {
            sink(chunk)?;
        }
        Ok(())
    }
}

struct CountingUnpacker {
    calls: usize,
    on_unpack: std::boxed::Box<dyn FnMut(&Path, &Path, &[std::string::String]) -> Result<(), std::string::String>>,
}

impl CountingUnpacker {
    fn new<F>(f: F) -> Self
    where
        F: FnMut(&Path, &Path, &[std::string::String]) -> Result<(), std::string::String> + 'static,
    {
        Self { calls: 0, on_unpack: std::boxed::Box::new(f) }
    }
}

impl ArchiveUnpacker for CountingUnpacker {
    fn unpack(
        &mut self,
        archive_path: &Path,
        stage_dir: &Path,
        members: &[std::string::String],
    ) -> Result<(), std::string::String> {
        self.calls += 1;
        (self.on_unpack)(archive_path, stage_dir, members)
    }
}

fn populate_fake_macos_shelf(dir: &Path, clang_bytes: &[u8]) {
    for member in SHELF_MEMBERS {
        let p = dir.join(member);
        if member == "lib/clang" {
            fs::create_dir_all(p.join("23/include")).required("create lib/clang/23/include");
            fs::write(p.join("23/include/stddef.h"), b"/* stddef */\n").required("write stddef.h");
        } else {
            fs::create_dir_all(p.parent().required("parent")).required("create parent");
            if matches!(member, "bin/clang-23" | "bin/clang" | "bin/clang++") {
                fs::write(&p, clang_bytes).required("write clang program");
            } else if member == "bin/ld64.lld" {
                fs::write(&p, b"bin/lld").required("write lld alias");
            } else {
                fs::write(&p, member.as_bytes()).required("write member");
            }
        }
    }
}

fn build_synthetic_macos_pin_table(
    archive_bytes: &[u8],
    clang23_bytes: &[u8],
    libclang_bytes: &[u8],
    lld_bytes: &[u8],
    ar_bytes: &[u8],
    nm_bytes: &[u8],
) -> std::string::String {
    let archive_sha = std::format!("{}", blaze_hex::Hex(&blaze_sha256::digest(archive_bytes)));
    let clang_sha = std::format!("{}", blaze_hex::Hex(&blaze_sha256::digest(clang23_bytes)));
    let libclang_sha = std::format!("{}", blaze_hex::Hex(&blaze_sha256::digest(libclang_bytes)));
    let lld_sha = std::format!("{}", blaze_hex::Hex(&blaze_sha256::digest(lld_bytes)));
    let ar_sha = std::format!("{}", blaze_hex::Hex(&blaze_sha256::digest(ar_bytes)));
    let nm_sha = std::format!("{}", blaze_hex::Hex(&blaze_sha256::digest(nm_bytes)));
    let size = archive_bytes.len();
    std::format!(
        r#"{{
  "version": "23.1.4",
  "release": "https://example.invalid/llvmorg-23.1.4",
  "targets": {{
    "aarch64-apple-darwin": {{
      "name": "LLVM-23.1.4-macOS-ARM64.tar.xz",
      "size": {size},
      "sha256": "{archive_sha}"
    }}
  }},
  "sysroots": {{
    "aarch64-apple-darwin": "macos-sdk"
  }},
  "shelf_programs": {{
    "aarch64-apple-darwin": {{
      "clang-23": {{
        "member": "LLVM-23.1.4-macOS-ARM64/bin/clang-23",
        "sha256": "{clang_sha}"
      }},
      "libclang.dylib": {{
        "member": "LLVM-23.1.4-macOS-ARM64/lib/libclang.dylib",
        "sha256": "{libclang_sha}"
      }},
      "lld": {{
        "member": "LLVM-23.1.4-macOS-ARM64/bin/lld",
        "sha256": "{lld_sha}"
      }},
      "llvm-ar": {{
        "member": "LLVM-23.1.4-macOS-ARM64/bin/llvm-ar",
        "sha256": "{ar_sha}"
      }},
      "llvm-nm": {{
        "member": "LLVM-23.1.4-macOS-ARM64/bin/llvm-nm",
        "sha256": "{nm_sha}"
      }},
      "names": "clang-23 libclang.dylib lld llvm-ar llvm-nm"
    }}
  }}
}}"#
    )
}

fn assert_no_leftover_temps(shelf_root: &Path) {
    if let Ok(entries) = fs::read_dir(shelf_root) {
        for entry in entries.flatten() {
            let name = entry.file_name();
            let name = name.to_string_lossy();
            assert!(!name.starts_with(".stage-"), "leftover staging dir: {name}");
        }
    }
    let incoming = shelf_root.join("incoming");
    if let Ok(entries) = fs::read_dir(&incoming) {
        for entry in entries.flatten() {
            let name = entry.file_name();
            let name = name.to_string_lossy();
            assert!(!name.ends_with(".part"), "leftover .part file: {name}");
        }
    }
}

#[test]
fn shelf_path_resolution_matches_pins_clang_json() {
    let mac = resolve_shelf_paths("/Users/dev/", "aarch64-apple-darwin").required("macOS pin");
    assert_eq!(mac.root, std::format!("/Users/dev/{SHELF_DIR}"));
    assert_eq!(
        mac.digest,
        "5d3179db39adeca5b17a34d82708fe976bc60e055b05fe557878fb3fb64d39ef"
    );
    assert_eq!(
        mac.dir,
        std::format!(
            "/Users/dev/{SHELF_DIR}/5d3179db39adeca5b17a34d82708fe976bc60e055b05fe557878fb3fb64d39ef"
        )
    );
    assert_eq!(
        mac.url,
        "https://github.com/llvm/llvm-project/releases/download/llvmorg-23.1.4/LLVM-23.1.4-macOS-ARM64.tar.xz"
    );
    assert_eq!(mac.archive_top, "LLVM-23.1.4-macOS-ARM64");
    assert_eq!(mac.sysroot, Sysroot::MacosSdk);

    let linux = resolve_shelf_paths("/home/ci", "aarch64-unknown-linux-gnu").required("Linux ARM64 pin");
    assert_eq!(
        linux.digest,
        "9b27cf263d711aa6ebfd4045ab241d947bd09b3cd19ffa5728f48a80c9eb3a91"
    );
    assert_eq!(linux.archive_top, "LLVM-23.1.4-Linux-ARM64");
    assert_eq!(linux.sysroot, Sysroot::LinuxHost);

    let missing = resolve_shelf_paths("/home/ci", "riscv64-unknown-linux-gnu").expect_err("unknown host");
    assert!(matches!(missing, ClangShelfError::Pin { .. }), "{missing}");
}

#[test]
fn sha256_mismatch_rejects_before_unpack_and_leaves_no_partial_dir() {
    let home = fresh_temp_dir("sha-mismatch");
    let home_s = home.to_str().required("utf8");
    let expected_archive = b"expected-archive-payload-bytes";
    let table = build_synthetic_macos_pin_table(
        expected_archive,
        b"clang-23",
        b"lib/libclang.dylib",
        b"bin/lld",
        b"bin/llvm-ar",
        b"bin/llvm-nm",
    );
    let paths = resolve_shelf_paths_in_table(&table, home_s, "aarch64-apple-darwin").required("paths");

    // 1. Same size, wrong bytes (SHA-256 mismatch).
    let tampered = b"TAMPERED-archive-payload-bytes";
    assert_eq!(tampered.len(), expected_archive.len());
    let mut fetcher = BytesFetcher::new(tampered.to_vec(), 7);
    let mut unpacker = CountingUnpacker::new(|_, _, _| panic!("unpacker must never run on SHA-256 mismatch"));

    let err = ensure_shelf_with(
        &table,
        &paths,
        ShelfMode::Online,
        &mut fetcher,
        &mut unpacker,
        blaze_own::testing::heap(),
    )
    .expect_err("SHA-256 mismatch must fail");

    assert!(
        matches!(
            err,
            ClangShelfError::SizeOrDigestMismatch {
                expected_size,
                got_size,
                ..
            } if expected_size == u64::try_from(expected_archive.len()).required("archive length") && got_size == u64::try_from(tampered.len()).required("archive length")
        ),
        "unexpected error: {err}"
    );
    let msg = err.to_string();
    assert!(msg.contains("REFUSED"), "{msg}");
    assert!(msg.contains(&paths.digest), "{msg}");
    assert_eq!(unpacker.calls, 0, "unpacker must not be invoked on digest mismatch");
    assert!(!Path::new(&paths.dir).exists(), "partial shelf dir must not exist");
    assert_no_leftover_temps(Path::new(&paths.root));

    // 2. Oversized stream rejected immediately before finishing.
    let oversized = std::vec![b'X'; expected_archive.len() + 64];
    let mut over_fetcher = BytesFetcher::new(oversized, 16);
    let err2 = ensure_shelf_with(
        &table,
        &paths,
        ShelfMode::Online,
        &mut over_fetcher,
        &mut unpacker,
        blaze_own::testing::heap(),
    )
    .expect_err("oversized payload must fail");
    assert!(matches!(err2, ClangShelfError::SizeOrDigestMismatch { .. }), "{err2}");
    assert_eq!(unpacker.calls, 0);
    assert!(!Path::new(&paths.dir).exists());
    assert_no_leftover_temps(Path::new(&paths.root));

    let _ = fs::remove_dir_all(&home);
}

#[test]
fn member_pin_mismatch_rejects_and_leaves_no_partial_dir() {
    let home = fresh_temp_dir("member-mismatch");
    let home_s = home.to_str().required("utf8");
    let archive_bytes = b"valid-archive-bytes-for-member-test";
    let table = build_synthetic_macos_pin_table(
        archive_bytes,
        b"EXPECTED-clang-23-binary",
        b"lib/libclang.dylib",
        b"bin/lld",
        b"bin/llvm-ar",
        b"bin/llvm-nm",
    );
    let paths = resolve_shelf_paths_in_table(&table, home_s, "aarch64-apple-darwin").required("paths");

    let mut fetcher = BytesFetcher::new(archive_bytes.to_vec(), 16);
    let mut unpacker = CountingUnpacker::new(|_archive, stage, _members| {
        // Unpack tampered clang-23 bytes that disagree with shelf_programs!
        populate_fake_macos_shelf(stage, b"TAMPERED-clang-23-binary");
        Ok(())
    });

    let err = ensure_shelf_with(
        &table,
        &paths,
        ShelfMode::Online,
        &mut fetcher,
        &mut unpacker,
        blaze_own::testing::heap(),
    )
    .expect_err("member SHA-256 mismatch must fail");

    assert!(matches!(err, ClangShelfError::MemberPin { ref member, .. } if member.ends_with("bin/clang-23")), "{err}");
    assert_eq!(unpacker.calls, 1);
    assert!(!Path::new(&paths.dir).exists(), "partial shelf dir must not exist");
    assert_no_leftover_temps(Path::new(&paths.root));

    let _ = fs::remove_dir_all(&home);
}

#[test]
fn idempotent_hit_when_shelf_already_exists_skips_fetch_and_unpack() {
    let home = fresh_temp_dir("idempotent-hit");
    let home_s = home.to_str().required("utf8");
    let table = build_synthetic_macos_pin_table(
        b"archive", b"clang-23", b"lib/libclang.dylib", b"bin/lld", b"bin/llvm-ar", b"bin/llvm-nm",
    );
    let paths = resolve_shelf_paths_in_table(&table, home_s, "aarch64-apple-darwin").required("paths");
    populate_fake_macos_shelf(Path::new(&paths.dir), b"clang-23");

    for mode in [ShelfMode::Online, ShelfMode::Offline] {
        let mut fetcher = BytesFetcher::new(std::vec::Vec::new(), 1);
        let mut unpacker = CountingUnpacker::new(|_, _, _| panic!("must not unpack on hit"));
        let outcome = ensure_shelf_with(
            &table,
            &paths,
            mode,
            &mut fetcher,
            &mut unpacker,
            blaze_own::testing::heap(),
        )
        .required("idempotent hit must succeed");
        assert_eq!(outcome, EnsureOutcome::Hit { shelf_dir: paths.dir.clone() });
        assert_eq!(fetcher.calls, 0, "fetcher must not be called on hit ({mode:?})");
        assert_eq!(unpacker.calls, 0, "unpacker must not be called on hit ({mode:?})");
    }

    let mut fetcher = BytesFetcher::new(std::vec::Vec::new(), 1);
    let mut unpacker = CountingUnpacker::new(|_, _, _| panic!("must not unpack on corruption"));
    for alias in ["bin/clang", "bin/clang++", "bin/ld64.lld", "bin/ld.lld"] {
        let path = Path::new(&paths.dir).join(alias);
        fs::write(&path, b"clang-24").required("mutate only a regular-file alias");
        let error = ensure_shelf_with(
            &table, &paths, ShelfMode::Offline, &mut fetcher, &mut unpacker, blaze_own::testing::heap(),
        ).expect_err("the pinned program must not vouch for different alias bytes");
        assert!(matches!(error, ClangShelfError::MemberPin { ref member, .. } if member == alias), "{error}");
        fs::remove_file(path).required("remove corrupt alias");
        populate_fake_macos_shelf(Path::new(&paths.dir), b"clang-23");
    }
    fs::write(Path::new(&paths.dir).join("bin/clang-23"), b"clang-24").required("same-size mutation");
    let error = ensure_shelf_with(&table, &paths, ShelfMode::Offline, &mut fetcher, &mut unpacker, blaze_own::testing::heap())
        .expect_err("cached programs must still match their pins");
    assert!(matches!(error, ClangShelfError::MemberPin { .. }), "{error}");

    let _ = fs::remove_dir_all(&home);
}

#[test]
fn incomplete_existing_shelf_refuses_loudly_naming_missing_member() {
    let home = fresh_temp_dir("incomplete-shelf");
    let home_s = home.to_str().required("utf8");
    let paths = resolve_shelf_paths(home_s, "aarch64-apple-darwin").required("paths");
    populate_fake_macos_shelf(Path::new(&paths.dir), b"clang-23");
    fs::remove_file(Path::new(&paths.dir).join("bin/llvm-nm")).required("remove llvm-nm");

    let mut fetcher = BytesFetcher::new(std::vec::Vec::new(), 1);
    let mut unpacker = CountingUnpacker::new(|_, _, _| panic!("must not unpack over incomplete dir"));

    let err = ensure_shelf_with(
        blaze_pins::CLANG_JSON,
        &paths,
        ShelfMode::Online,
        &mut fetcher,
        &mut unpacker,
        blaze_own::testing::heap(),
    )
    .expect_err("incomplete shelf must refuse");
    assert!(matches!(err, ClangShelfError::Incomplete { member: "bin/llvm-nm", .. }), "{err}");
    assert!(err.to_string().contains("bin/llvm-nm"), "{err}");
    assert_eq!(fetcher.calls, 0);
    assert_eq!(unpacker.calls, 0);

    let _ = fs::remove_dir_all(&home);
}

#[test]
fn offline_mode_returns_actionable_error_naming_warm_toolchain_and_shelf_path() {
    let home = fresh_temp_dir("offline-error");
    let home_s = home.to_str().required("utf8");
    let paths = resolve_shelf_paths(home_s, "aarch64-apple-darwin").required("paths");

    let mut fetcher = BytesFetcher::new(std::vec::Vec::new(), 1);
    let mut unpacker = CountingUnpacker::new(|_, _, _| panic!("must not unpack offline"));

    let err = ensure_shelf_with(
        blaze_pins::CLANG_JSON,
        &paths,
        ShelfMode::Offline,
        &mut fetcher,
        &mut unpacker,
        blaze_own::testing::heap(),
    )
    .expect_err("offline missing shelf must fail");

    assert!(
        matches!(
            err,
            ClangShelfError::Offline { ref shelf_dir, ref host, ref digest }
                if shelf_dir == &paths.dir && host == "aarch64-apple-darwin" && digest == &paths.digest
        ),
        "unexpected error: {err}"
    );
    let msg = err.to_string();
    assert!(msg.contains("--offline"), "must mention --offline: {msg}");
    assert!(msg.contains("blaze warm-toolchain"), "must name `blaze warm-toolchain`: {msg}");
    assert!(msg.contains(&paths.dir), "must name exact shelf path `{}`: {msg}", paths.dir);
    assert_eq!(fetcher.calls, 0);
    assert_eq!(unpacker.calls, 0);
    assert!(!Path::new(&paths.root).exists(), "offline error must not create shelf dirs");

    let _ = fs::remove_dir_all(&home);
}

#[test]
fn real_tar_xz_fetch_verify_atomic_unpack_and_idempotent_second_call() {
    let work = fresh_temp_dir("real-tar-xz");
    let src_root = work.join("src");
    let top = src_root.join("LLVM-23.1.4-macOS-ARM64");
    let clang_bytes = b"#!/bin/sh\necho fake-clang-23\n";
    let libclang_bytes = b"fake-libclang-dylib";
    let lld_bytes = b"fake-lld";
    let ar_bytes = b"fake-llvm-ar";
    let nm_bytes = b"fake-llvm-nm";

    fs::create_dir_all(top.join("bin")).required("bin");
    fs::create_dir_all(top.join("lib/clang/23/include")).required("lib/clang/23/include");
    fs::write(top.join("bin/clang-23"), clang_bytes).required("clang-23");
    fs::write(top.join("bin/lld"), lld_bytes).required("lld");
    fs::write(top.join("bin/llvm-ar"), ar_bytes).required("llvm-ar");
    fs::write(top.join("bin/llvm-nm"), nm_bytes).required("llvm-nm");
    fs::write(top.join("lib/libclang.dylib"), libclang_bytes).required("libclang");
    fs::write(top.join("lib/clang/23/include/stdarg.h"), b"/* stdarg */\n").required("stdarg");
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink("clang-23", top.join("bin/clang")).required("symlink clang");
        std::os::unix::fs::symlink("clang", top.join("bin/clang++")).required("symlink clang++");
        std::os::unix::fs::symlink("lld", top.join("bin/ld64.lld")).required("symlink ld64.lld");
    }

    let archive_path = work.join("LLVM-23.1.4-macOS-ARM64.tar.xz");
    pack_tar_xz(&src_root, &archive_path, "LLVM-23.1.4-macOS-ARM64");

    let archive_bytes = fs::read(&archive_path).required("read synthetic .tar.xz");
    let table = build_synthetic_macos_pin_table(
        &archive_bytes,
        clang_bytes,
        libclang_bytes,
        lld_bytes,
        ar_bytes,
        nm_bytes,
    );

    let home = work.join("home");
    fs::create_dir_all(&home).required("home");
    let home_s = home.to_str().required("utf8");
    let paths = resolve_shelf_paths_in_table(&table, home_s, "aarch64-apple-darwin").required("paths");

    let mut fetcher = BytesFetcher::new(archive_bytes.clone(), 128);
    let mut unpacker = TarXzUnpacker;
    let outcome = ensure_shelf_with(
        &table,
        &paths,
        ShelfMode::Online,
        &mut fetcher,
        &mut unpacker,
        blaze_own::testing::heap(),
    )
    .required("real tar.xz unpack must succeed");

    assert_eq!(
        outcome,
        EnsureOutcome::Fetched { shelf_dir: paths.dir.clone(), bytes: u64::try_from(archive_bytes.len()).required("archive length") }
    );
    assert_eq!(fetcher.calls, 1);
    assert_eq!(shelf_complete(Path::new(&paths.dir), Sysroot::MacosSdk), Ok(()));
    assert_eq!(
        fs::read_to_string(Path::new(&paths.dir).join("bin/clang.cfg")).required("clang.cfg"),
        MACOS_CLANG_CFG
    );
    assert_eq!(
        fs::read_to_string(Path::new(&paths.dir).join("bin/clang++.cfg")).required("clang++.cfg"),
        MACOS_CLANG_CFG
    );
    assert_no_leftover_temps(Path::new(&paths.root));

    // Second call is an idempotent hit with zero fetch/unpack work.
    let mut fetcher2 = BytesFetcher::new(std::vec::Vec::new(), 1);
    let mut unpacker2 = CountingUnpacker::new(|_, _, _| panic!("must not unpack on second call"));
    let second = ensure_shelf_with(
        &table,
        &paths,
        ShelfMode::Online,
        &mut fetcher2,
        &mut unpacker2,
        blaze_own::testing::heap(),
    )
    .required("second call hit");
    assert_eq!(second, EnsureOutcome::Hit { shelf_dir: paths.dir.clone() });
    assert_eq!(fetcher2.calls, 0);
    assert_eq!(unpacker2.calls, 0);

    let _ = fs::remove_dir_all(&work);
}

#[test]
fn warm_shelf_rebuilds_regular_aliases_before_offline_reuse() {
    let home = fresh_temp_dir("warm-aliases");
    let table = build_synthetic_macos_pin_table(
        b"archive", b"bin/clang-23", b"lib/libclang.dylib", b"bin/lld", b"bin/llvm-ar", b"bin/llvm-nm",
    );
    let paths = resolve_shelf_paths_in_table(&table, home.to_str().required("utf8"), "aarch64-apple-darwin")
        .required("paths");
    let mut fetcher = BytesFetcher::new(b"archive".to_vec(), 8);
    let mut unpacker = CountingUnpacker::new(|_, stage, _| {
        populate_fake_macos_shelf(stage, b"bin/clang-23");
        // Match the CLI warm-toolchain fixture's filename-as-contents unpacker.
        for alias in ["bin/clang", "bin/clang++", "bin/ld64.lld"] {
            fs::write(stage.join(alias), alias.as_bytes()).required("materialize alias");
        }
        Ok(())
    });
    let heap = blaze_own::testing::heap();
    let fetched = ensure_shelf_with(&table, &paths, ShelfMode::Online, &mut fetcher, &mut unpacker, heap)
        .required("warm shelf");
    assert!(matches!(fetched, EnsureOutcome::Fetched { .. }));
    let hit = ensure_shelf_with(&table, &paths, ShelfMode::Offline, &mut fetcher, &mut unpacker, heap)
        .required("reuse normalized aliases");
    assert!(matches!(hit, EnsureOutcome::Hit { .. }));
    assert_eq!((fetcher.calls, unpacker.calls), (1, 1));
    fs::remove_dir_all(home).required("remove shelf");
}

#[test]
fn concurrent_publish_race_returns_raced_and_cleans_staging_dir() {
    let home = fresh_temp_dir("concurrent-race");
    let home_s = home.to_str().required("utf8");
    let archive_bytes = b"archive-bytes-for-race";
    let clang_bytes = b"bin/clang-23";
    let table = build_synthetic_macos_pin_table(
        archive_bytes,
        clang_bytes,
        b"lib/libclang.dylib",
        b"bin/lld",
        b"bin/llvm-ar",
        b"bin/llvm-nm",
    );
    let paths = resolve_shelf_paths_in_table(&table, home_s, "aarch64-apple-darwin").required("paths");
    let final_dir = PathBuf::from(&paths.dir);

    let mut fetcher = BytesFetcher::new(archive_bytes.to_vec(), 8);
    let mut unpacker = CountingUnpacker::new(move |_archive, stage, _members| {
        // Populate our staging dir AND simulate a concurrent winner publishing `final_dir`
        // right before our atomic rename executes.
        populate_fake_macos_shelf(stage, clang_bytes);
        populate_fake_macos_shelf(&final_dir, clang_bytes);
        Ok(())
    });

    let outcome = ensure_shelf_with(
        &table,
        &paths,
        ShelfMode::Online,
        &mut fetcher,
        &mut unpacker,
        blaze_own::testing::heap(),
    )
    .required("concurrent publish race must succeed as Raced");

    assert_eq!(outcome, EnsureOutcome::Raced { shelf_dir: paths.dir.clone() });
    assert_eq!(shelf_complete(Path::new(&paths.dir), Sysroot::MacosSdk), Ok(()));
    assert_no_leftover_temps(Path::new(&paths.root));

    let _ = fs::remove_dir_all(&home);
}

#[test]
fn pre_staged_corrupt_archive_refused_before_unpack() {
    let home = fresh_temp_dir("prestaged-corrupt");
    let home_s = home.to_str().required("utf8");
    let expected = b"expected-prestaged-bytes";
    let table = build_synthetic_macos_pin_table(
        expected,
        b"bin/clang-23",
        b"lib/libclang.dylib",
        b"bin/lld",
        b"bin/llvm-ar",
        b"bin/llvm-nm",
    );
    let paths = resolve_shelf_paths_in_table(&table, home_s, "aarch64-apple-darwin").required("paths");
    fs::create_dir_all(&paths.root).required("shelf root");
    fs::write(Path::new(&paths.root).join(std::format!("{}.tar.xz", paths.digest)), b"CORRUPT")
        .required("write corrupt pre-staged");

    let mut fetcher = BytesFetcher::new(std::vec::Vec::new(), 1);
    let mut unpacker = CountingUnpacker::new(|_, _, _| panic!("must never unpack corrupt archive"));

    let err = ensure_shelf_with(
        &table,
        &paths,
        ShelfMode::Online,
        &mut fetcher,
        &mut unpacker,
        blaze_own::testing::heap(),
    )
    .expect_err("corrupt pre-staged archive must be refused");

    assert!(matches!(err, ClangShelfError::SizeOrDigestMismatch { .. }), "{err}");
    assert_eq!(fetcher.calls, 0);
    assert_eq!(unpacker.calls, 0);
    assert!(!Path::new(&paths.dir).exists());

    let _ = fs::remove_dir_all(&home);
}

#[test]
fn linux_shelf_completeness_checks_linux_members_only() {
    let dir = fresh_temp_dir("linux-members");
    for member in SHELF_MEMBERS_LINUX {
        let p = dir.join(member);
        if member == "lib/clang" {
            fs::create_dir_all(p.join("23")).required("lib/clang/23");
        } else {
            fs::create_dir_all(p.parent().required("parent")).required("parent");
            fs::write(&p, b"elf").required("write");
        }
    }
    assert_eq!(shelf_complete(&dir, Sysroot::LinuxHost), Ok(()));
    fs::remove_file(dir.join("bin/llvm-ar")).required("remove llvm-ar");
    assert_eq!(shelf_complete(&dir, Sysroot::LinuxHost), Err("bin/llvm-ar"));
    let _ = fs::remove_dir_all(&dir);
}

#[cfg(unix)]
fn build_synthetic_linux_pin_table(
    host: &str,
    archive_top: &str,
    archive_bytes: &[u8],
    clang23_bytes: &[u8],
    lld_bytes: &[u8],
    ar_bytes: &[u8],
    nm_bytes: &[u8],
) -> std::string::String {
    let archive_sha = std::format!("{}", blaze_hex::Hex(&blaze_sha256::digest(archive_bytes)));
    let clang_sha = std::format!("{}", blaze_hex::Hex(&blaze_sha256::digest(clang23_bytes)));
    let lld_sha = std::format!("{}", blaze_hex::Hex(&blaze_sha256::digest(lld_bytes)));
    let ar_sha = std::format!("{}", blaze_hex::Hex(&blaze_sha256::digest(ar_bytes)));
    let nm_sha = std::format!("{}", blaze_hex::Hex(&blaze_sha256::digest(nm_bytes)));
    let size = archive_bytes.len();
    std::format!(
        r#"{{
  "version": "23.1.4",
  "release": "https://example.invalid/llvmorg-23.1.4",
  "targets": {{
    "{host}": {{
      "name": "{archive_top}.tar.xz",
      "size": {size},
      "sha256": "{archive_sha}"
    }}
  }},
  "sysroots": {{
    "{host}": "linux-host"
  }},
  "shelf_programs": {{
    "{host}": {{
      "clang-23": {{
        "member": "{archive_top}/bin/clang-23",
        "sha256": "{clang_sha}"
      }},
      "lld": {{
        "member": "{archive_top}/bin/lld",
        "sha256": "{lld_sha}"
      }},
      "llvm-ar": {{
        "member": "{archive_top}/bin/llvm-ar",
        "sha256": "{ar_sha}"
      }},
      "llvm-nm": {{
        "member": "{archive_top}/bin/llvm-nm",
        "sha256": "{nm_sha}"
      }},
      "names": "clang-23 lld llvm-ar llvm-nm"
    }}
  }}
}}"#
    )
}

#[cfg(unix)]
fn build_synthetic_linux_llvm_tar_xz(
    work: &Path,
    archive_top: &str,
    clang_bytes: &[u8],
    libclang_bytes: &[u8],
    lld_bytes: &[u8],
    ar_bytes: &[u8],
    nm_bytes: &[u8],
) -> std::vec::Vec<u8> {
    let src_root = work.join("src");
    let top = src_root.join(archive_top);
    fs::create_dir_all(top.join("bin")).required("bin");
    fs::create_dir_all(top.join("lib/clang/23/include")).required("lib/clang/23/include");
    fs::write(top.join("bin/clang-23"), clang_bytes).required("clang-23");
    fs::write(top.join("bin/lld"), lld_bytes).required("lld");
    fs::write(top.join("bin/llvm-ar"), ar_bytes).required("llvm-ar");
    fs::write(top.join("bin/llvm-nm"), nm_bytes).required("llvm-nm");
    fs::write(top.join("lib/clang/23/include/stdarg.h"), b"/* stdarg */\n").required("stdarg");
    std::os::unix::fs::symlink("clang-23", top.join("bin/clang")).required("symlink clang");
    std::os::unix::fs::symlink("clang", top.join("bin/clang++")).required("symlink clang++");

    // Real LLVM Linux release archive layout:
    // `lib/libclang.so -> libclang.so.23.1 -> libclang.so.23.1.4`
    fs::write(top.join("lib/libclang.so.23.1.4"), libclang_bytes).required("libclang.so.23.1.4");
    std::os::unix::fs::symlink("libclang.so.23.1.4", top.join("lib/libclang.so.23.1"))
        .required("symlink libclang.so.23.1");
    std::os::unix::fs::symlink("libclang.so.23.1", top.join("lib/libclang.so"))
        .required("symlink libclang.so");

    let archive_path = work.join(std::format!("{archive_top}.tar.xz"));
    #[cfg(target_os = "macos")]
    let tar_bin = "/usr/bin/tar";
    #[cfg(not(target_os = "macos"))]
    let tar_bin = "tar";
    #[expect(clippy::disallowed_methods, reason = "test creates a tiny synthetic Linux .tar.xz with explicit current_dir")]
    let status = std::process::Command::new(tar_bin)
        .current_dir(&src_root)
        .args(["-cJf"])
        .arg(&archive_path)
        .arg(archive_top)
        .status()
        .required("run tar -cJf");
    assert!(status.success(), "tar -cJf failed: {status}");
    fs::read(&archive_path).required("read synthetic Linux .tar.xz")
}

/// Regression test for fresh Linux home `warm-toolchain` dangling symlink bug:
/// LLVM Linux tarballs ship `lib/libclang.so -> libclang.so.23.1 -> libclang.so.23.1.4`.
/// Extracting only `lib/libclang.so` left a dangling symlink and failed `shelf_complete`.
#[cfg(unix)]
#[test]
fn linux_tar_xz_extracts_versioned_libclang_symlink_chain_cleanly() {
    for (host, archive_top) in [
        ("x86_64-unknown-linux-gnu", "LLVM-23.1.4-Linux-X64"),
        ("aarch64-unknown-linux-gnu", "LLVM-23.1.4-Linux-ARM64"),
    ] {
        let work = fresh_temp_dir(&std::format!("linux-symlink-{host}"));
        let clang_bytes = b"#!/bin/sh\necho fake-linux-clang-23\n";
        let libclang_bytes = b"\x7fELF-fake-libclang-23.1.4";
        let lld_bytes = b"fake-linux-lld";
        let ar_bytes = b"fake-linux-llvm-ar";
        let nm_bytes = b"fake-linux-llvm-nm";

        let archive_bytes = build_synthetic_linux_llvm_tar_xz(
            &work,
            archive_top,
            clang_bytes,
            libclang_bytes,
            lld_bytes,
            ar_bytes,
            nm_bytes,
        );
        let table = build_synthetic_linux_pin_table(
            host,
            archive_top,
            &archive_bytes,
            clang_bytes,
            lld_bytes,
            ar_bytes,
            nm_bytes,
        );

        let home = work.join("home");
        fs::create_dir_all(&home).required("home");
        let home_s = home.to_str().required("utf8");
        let paths = resolve_shelf_paths_in_table(&table, home_s, host).required("paths");

        let mut fetcher = BytesFetcher::new(archive_bytes.clone(), 128);
        let mut unpacker = TarXzUnpacker;
        let outcome = ensure_shelf_with(
            &table,
            &paths,
            ShelfMode::Online,
            &mut fetcher,
            &mut unpacker,
            blaze_own::testing::heap(),
        )
        .unwrap_or_else(|e| panic!("Linux fresh-home unpack for {host} must succeed: {e}"));

        assert_eq!(
            outcome,
            EnsureOutcome::Fetched { shelf_dir: paths.dir.clone(), bytes: u64::try_from(archive_bytes.len()).required("archive length") }
        );
        let shelf_dir = Path::new(&paths.dir);
        assert_eq!(shelf_complete(shelf_dir, Sysroot::LinuxHost), Ok(()));
        // Reading through the `lib/libclang.so` symlink chain MUST yield the real `.so.23.1.4` bytes.
        assert_eq!(
            fs::read(shelf_dir.join("lib/libclang.so")).required("read through libclang.so symlink chain"),
            libclang_bytes
        );
        assert!(shelf_dir.join("lib/libclang.so.23.1").symlink_metadata().is_ok());
        assert!(shelf_dir.join("lib/libclang.so.23.1.4").is_file());
        // Linux shelf must also create the `bin/ld.lld -> lld` alias.
        assert!(shelf_dir.join("bin/ld.lld").is_file());
        assert_no_leftover_temps(Path::new(&paths.root));

        let _ = fs::remove_dir_all(&work);
    }
}

/// Proves the general dangling-symlink closure resolver in `ensure_shelf_with` works even when
/// `ArchiveUnpacker` extracts exact literal members (no wildcards), resolving a 2-hop chain
/// `lib/libclang.so -> libclang.so.23.1 -> libclang.so.23.1.4` cleanly from the archive.
#[cfg(unix)]
#[test]
fn literal_unpacker_resolves_multihop_libclang_symlink_chain() {
    let work = fresh_temp_dir("literal-symlink-chain");
    let host = "x86_64-unknown-linux-gnu";
    let archive_top = "LLVM-23.1.4-Linux-X64";
    let clang_bytes = b"clang-23-bin";
    let libclang_bytes = b"real-libclang-23.1.4-elf";
    let lld_bytes = b"lld-bin";
    let ar_bytes = b"ar-bin";
    let nm_bytes = b"nm-bin";

    let archive_bytes = build_synthetic_linux_llvm_tar_xz(
        &work,
        archive_top,
        clang_bytes,
        libclang_bytes,
        lld_bytes,
        ar_bytes,
        nm_bytes,
    );
    let table = build_synthetic_linux_pin_table(
        host,
        archive_top,
        &archive_bytes,
        clang_bytes,
        lld_bytes,
        ar_bytes,
        nm_bytes,
    );

    let home = work.join("home");
    fs::create_dir_all(&home).required("home");
    let paths = resolve_shelf_paths_in_table(&table, home.to_str().required("utf8"), host).required("paths");

    // Literal unpacker that invokes `tar -xJf` WITHOUT `--wildcards` (modeling BusyBox tar or
    // symlink targets whose name does not share the `.so*` prefix).
    let mut unpacker = CountingUnpacker::new(|archive_path, stage_dir, members| {
        #[cfg(target_os = "macos")]
        let tar_bin = "/usr/bin/tar";
        #[cfg(not(target_os = "macos"))]
        let tar_bin = "tar";
        #[expect(clippy::disallowed_methods, reason = "test exercises literal tar extraction without wildcards")]
        let status = std::process::Command::new(tar_bin)
            .current_dir(stage_dir)
            .args(["-xJf"])
            .arg(archive_path)
            .args(["-C"])
            .arg(stage_dir)
            .arg("--strip-components=1")
            .args(members)
            .status()
            .map_err(|e| std::format!("spawn tar: {e}"))?;
        if status.success() {
            Ok(())
        } else {
            Err(std::format!("literal tar exited with {status}"))
        }
    });
    let mut fetcher = BytesFetcher::new(archive_bytes.clone(), 256);

    let outcome = ensure_shelf_with(
        &table,
        &paths,
        ShelfMode::Online,
        &mut fetcher,
        &mut unpacker,
        blaze_own::testing::heap(),
    )
    .required("literal unpacker + symlink closure resolver must succeed");

    assert_eq!(
        outcome,
        EnsureOutcome::Fetched { shelf_dir: paths.dir.clone(), bytes: u64::try_from(archive_bytes.len()).required("archive length") }
    );
    // Initial extract + 2 symlink hops (`libclang.so.23.1`, then `libclang.so.23.1.4`).
    assert_eq!(unpacker.calls, 3, "expected 1 initial unpack + 2 symlink resolution hops");
    let shelf_dir = Path::new(&paths.dir);
    assert_eq!(shelf_complete(shelf_dir, Sysroot::LinuxHost), Ok(()));
    assert_eq!(fs::read(shelf_dir.join("lib/libclang.so")).required("read libclang.so"), libclang_bytes);
    assert_no_leftover_temps(Path::new(&paths.root));

    let _ = fs::remove_dir_all(&work);
}

/// Security & boundedness proof: symlinks escaping the staging root or forming a cycle are
/// refused loudly with `ClangShelfError::Unpack` and leave zero partial/staging directories.
#[cfg(unix)]
#[test]
fn escaping_symlink_and_symlink_cycle_are_refused_and_cleaned_up() {
    let host = "x86_64-unknown-linux-gnu";
    let archive_top = "LLVM-23.1.4-Linux-X64";
    let archive_bytes = b"synthetic-archive-for-symlink-guards";
    let clang_bytes = b"clang-23";
    let lld_bytes = b"lld";
    let ar_bytes = b"ar";
    let nm_bytes = b"nm";
    let table = build_synthetic_linux_pin_table(
        host,
        archive_top,
        archive_bytes,
        clang_bytes,
        lld_bytes,
        ar_bytes,
        nm_bytes,
    );

    // 1. Escaping relative symlink (`lib/libclang.so -> ../../etc/passwd`).
    let home_escape = fresh_temp_dir("symlink-escape");
    let paths_escape =
        resolve_shelf_paths_in_table(&table, home_escape.to_str().required("utf8"), host).required("paths");
    let mut fetcher = BytesFetcher::new(archive_bytes.to_vec(), 32);
    let mut unpacker = CountingUnpacker::new(|_, stage, _| {
        fs::create_dir_all(stage.join("lib")).required("lib");
        std::os::unix::fs::symlink("../../nonexistent-outside-root", stage.join("lib/libclang.so"))
            .required("escape symlink");
        Ok(())
    });
    let err = ensure_shelf_with(
        &table,
        &paths_escape,
        ShelfMode::Online,
        &mut fetcher,
        &mut unpacker,
        blaze_own::testing::heap(),
    )
    .expect_err("escaping symlink must be refused");
    assert!(matches!(err, ClangShelfError::Unpack { ref detail, .. } if detail.contains("escapes")), "{err}");
    assert!(!Path::new(&paths_escape.dir).exists());
    assert_no_leftover_temps(Path::new(&paths_escape.root));
    let _ = fs::remove_dir_all(&home_escape);

    // 2. Symlink cycle (`lib/libclang.so -> libclang.so.23.1` and `lib/libclang.so.23.1 -> libclang.so`).
    let home_cycle = fresh_temp_dir("symlink-cycle");
    let paths_cycle =
        resolve_shelf_paths_in_table(&table, home_cycle.to_str().required("utf8"), host).required("paths");
    let mut fetcher2 = BytesFetcher::new(archive_bytes.to_vec(), 32);
    let mut unpacker2 = CountingUnpacker::new(|_, stage, _| {
        fs::create_dir_all(stage.join("lib")).required("lib");
        std::os::unix::fs::symlink("libclang.so.23.1", stage.join("lib/libclang.so")).required("link a");
        std::os::unix::fs::symlink("libclang.so", stage.join("lib/libclang.so.23.1")).required("link b");
        Ok(())
    });
    let err2 = ensure_shelf_with(
        &table,
        &paths_cycle,
        ShelfMode::Online,
        &mut fetcher2,
        &mut unpacker2,
        blaze_own::testing::heap(),
    )
    .expect_err("symlink cycle must be refused");
    assert!(matches!(err2, ClangShelfError::Unpack { ref detail, .. } if detail.contains("cycle")), "{err2}");
    assert!(!Path::new(&paths_cycle.dir).exists());
    assert_no_leftover_temps(Path::new(&paths_cycle.root));
    let _ = fs::remove_dir_all(&home_cycle);
}

fn pack_tar_xz(src_root: &Path, archive_path: &Path, top_dir: &str) {
    #[cfg(target_os = "macos")]
    let tar_bin = "/usr/bin/tar";
    #[cfg(not(target_os = "macos"))]
    let tar_bin = "tar";
    #[expect(clippy::disallowed_methods, reason = "test creates a tiny synthetic .tar.xz with explicit current_dir")]
    let status = std::process::Command::new(tar_bin)
        .current_dir(src_root)
        .args(["-cJf"])
        .arg(archive_path)
        .arg(top_dir)
        .status()
        .required("run tar -cJf");
    assert!(status.success(), "tar -cJf failed: {status}");
}

#[test]
fn cross_sysroot_fetches_verifies_sha256_before_unpack_and_hits_fast_path() {
    use crate::clang_shelf::{
        SYSROOT_ARCHIVE_STAMP, TarXzUnpacker, ensure_cross_sysroot_with,
        resolve_cross_sysroot_paths_at_root, resolve_cross_sysroot_paths_at_root_in_table,
    };

    // 1. Live `pins/clang.json` resolves the public `aarch64-apple-darwin` sysroot URL + SHA-256.
    let live_home = fresh_temp_dir("cross-sysroot-live-pin");
    let live_sysroots = live_home.join(".blaze/sysroots");
    let live_paths = resolve_cross_sysroot_paths_at_root(
        live_sysroots.to_str().required("utf8"),
        "aarch64-apple-darwin",
    )
    .required("live aarch64-apple-darwin cross-sysroot pin");
    assert!(live_paths.url.starts_with("https://"), "{}", live_paths.url);
    assert!(live_paths.dir.ends_with("/.blaze/sysroots/aarch64-apple-darwin"), "{}", live_paths.dir);
    assert_eq!(live_paths.marker, "SDKSettings.json");
    let _ = fs::remove_dir_all(&live_home);

    // 2. Build a tiny real `.tar.xz` Darwin sysroot archive to prove the full state machine.
    let work = fresh_temp_dir("cross-sysroot-e2e");
    let src_root = work.join("src");
    let top = src_root.join("blaze-sysroot-aarch64-apple-darwin-15.0");
    fs::create_dir_all(top.join("System/Library/CoreServices")).required("coreservices");
    fs::create_dir_all(top.join("usr/lib")).required("usr/lib");
    fs::write(top.join("SDKSettings.json"), br#"{"Version":"15.0"}"#).required("settings");
    fs::write(
        top.join("System/Library/CoreServices/SystemVersion.plist"),
        b"<plist><dict><key>ProductBuildVersion</key><string>BlazePublic15</string></dict></plist>",
    )
    .required("plist");
    fs::write(
        top.join("usr/lib/libSystem.B.tbd"),
        b"--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64-macos ]\ninstall-name: '/usr/lib/libSystem.B.dylib'\n...\n",
    )
    .required("tbd");

    let archive_path = work.join("sysroot.tar.xz");
    pack_tar_xz(&src_root, &archive_path, "blaze-sysroot-aarch64-apple-darwin-15.0");
    let archive_bytes = fs::read(&archive_path).required("read archive");
    let archive_sha = blaze_sha256::digest(&archive_bytes);
    let mut hex_buf = [0u8; 64];
    let archive_hex = blaze_hex::encode_array_str::<32, 64>(&archive_sha, &mut hex_buf);
    let table = format!(
        r#"{{"cross_sysroots": {{"aarch64-apple-darwin": {{"env_var": "BLAZE_SYSROOT_AARCH64_APPLE_DARWIN", "rel_dir": ".blaze/sysroots/aarch64-apple-darwin", "format": "mach-o", "marker": "SDKSettings.json", "url": "https://example.invalid/sysroot.tar.xz", "size": {}, "sha256": "{archive_hex}"}}}}}}"#,
        archive_bytes.len()
    );

    let sysroots = work.join("home/.blaze/sysroots");
    let sysroots_s = sysroots.to_str().required("utf8");
    let paths = resolve_cross_sysroot_paths_at_root_in_table(&table, sysroots_s, "aarch64-apple-darwin").required("paths");

    // 3. Offline refusal before any network or disk mutations.
    let mut offline_fetcher = BytesFetcher::new(archive_bytes.clone(), 64);
    let mut offline_unpacker = CountingUnpacker::new(|_, _, _| panic!("must not unpack offline"));
    let err = ensure_cross_sysroot_with(&paths, ShelfMode::Offline, &mut offline_fetcher, &mut offline_unpacker)
        .expect_err("offline missing cross-sysroot must fail");
    assert!(matches!(err, ClangShelfError::Offline { .. }), "{err}");
    assert_eq!(offline_fetcher.calls, 0);
    assert!(!Path::new(&paths.dir).exists());

    // 4. Tampered archive bytes are refused BEFORE unpacking, leaving zero partial directory.
    let mut tampered = archive_bytes.clone();
    tampered[0] ^= 0xFF;
    let mut bad_fetcher = BytesFetcher::new(tampered, 64);
    let mut never_unpack = CountingUnpacker::new(|_, _, _| panic!("must NEVER unpack tampered archive"));
    let bad_err = ensure_cross_sysroot_with(&paths, ShelfMode::Online, &mut bad_fetcher, &mut never_unpack)
        .expect_err("tampered sysroot must be refused before unpacking");
    assert!(matches!(bad_err, ClangShelfError::SizeOrDigestMismatch { .. }), "{bad_err}");
    assert_eq!(never_unpack.calls, 0);
    assert!(!Path::new(&paths.dir).exists());
    assert_no_leftover_temps(Path::new(&paths.root));

    let mut good_fetcher = BytesFetcher::new(archive_bytes, 1024);
    #[cfg(unix)]
    {
        let mut linked_marker = CountingUnpacker::new(|_, stage, _| {
            fs::write(stage.join("settings"), b"{}").required("settings");
            std::os::unix::fs::symlink("settings", stage.join("SDKSettings.json")).required("marker link");
            Ok(())
        });
        assert!(matches!(
            ensure_cross_sysroot_with(&paths, ShelfMode::Online, &mut good_fetcher, &mut linked_marker),
            Err(ClangShelfError::Unpack { .. })
        ));
        assert!(!Path::new(&paths.dir).exists());
    }
    // A user can install their own tree while the archive is in flight.
    let custom = PathBuf::from(&paths.dir);
    let mut raced = CountingUnpacker::new(move |_, stage, _| {
        fs::write(stage.join("SDKSettings.json"), b"staged").required("stage marker");
        fs::create_dir(&custom).required("user directory");
        fs::write(custom.join("SDKSettings.json"), b"user").required("user marker");
        Ok(())
    });
    assert!(matches!(
        ensure_cross_sysroot_with(&paths, ShelfMode::Online, &mut good_fetcher, &mut raced),
        Ok(EnsureOutcome::Raced { .. })
    ));
    let marker = Path::new(&paths.dir).join("SDKSettings.json");
    assert_eq!(fs::read_to_string(&marker).required("preserved user marker"), "user");
    fs::remove_file(marker).required("remove user marker");
    fs::remove_dir(&paths.dir).required("remove empty user directory");

    // 5. Valid online fetch verifies SHA-256, unpacks atomically via TarXzUnpacker, and writes stamp.
    let mut real_unpacker = TarXzUnpacker;
    let outcome = ensure_cross_sysroot_with(&paths, ShelfMode::Online, &mut good_fetcher, &mut real_unpacker)
        .required("valid sysroot fetch + unpack must succeed");
    assert!(matches!(outcome, EnsureOutcome::Fetched { ref shelf_dir, .. } if shelf_dir == &paths.dir));
    assert!(Path::new(&paths.dir).join("SDKSettings.json").is_file());
    assert!(Path::new(&paths.dir).join("usr/lib/libSystem.B.tbd").is_file());
    assert_eq!(
        fs::read_to_string(Path::new(&paths.dir).join(SYSROOT_ARCHIVE_STAMP))
            .required("stamp")
            .trim(),
        archive_hex
    );
    assert_no_leftover_temps(Path::new(&paths.root));

    // 6. Second call hits fast path even under ShelfMode::Offline with 0 network/unpack calls.
    let hit = ensure_cross_sysroot_with(&paths, ShelfMode::Offline, &mut offline_fetcher, &mut offline_unpacker)
        .required("second call must hit fast path");
    assert_eq!(hit, EnsureOutcome::Hit { shelf_dir: paths.dir.clone() });
    assert_eq!(offline_fetcher.calls, 0);
    assert_eq!(offline_unpacker.calls, 0);

    let library = Path::new(&paths.dir).join("usr/lib/libSystem.B.tbd");
    let stamp = Path::new(&paths.dir).join(crate::clang_shelf::SYSROOT_TREE_STAMP);
    let original = fs::read(&stamp).required("authenticated tree stamp");
    let mut changed = fs::read(&library).required("published sysroot library");
    changed[0] ^= 1;
    fs::write(&library, &changed).required("same-length edit");
    let forged = crate::native_setting::installed_digest(&paths.dir, paths.marker).required("hash altered tree");
    fs::write(&stamp, std::format!("{}", blaze_hex::Hex(&forged))).required("forge payload stamp");
    assert!(matches!(
        ensure_cross_sysroot_with(&paths, ShelfMode::Offline, &mut offline_fetcher, &mut offline_unpacker),
        Err(ClangShelfError::Offline { .. })
    ));
    changed[0] ^= 1;
    fs::write(&library, &changed).required("restore bytes");
    fs::write(&stamp, &original).required("restore stamp");
    fs::create_dir(Path::new(&paths.dir).join("usr/.extra")).required("extra empty subtree");
    assert!(matches!(
        ensure_cross_sysroot_with(&paths, ShelfMode::Offline, &mut offline_fetcher, &mut offline_unpacker),
        Err(ClangShelfError::Offline { .. })
    ));

    fs::remove_dir(Path::new(&paths.dir).join("usr/.extra")).required("restore subtree");
    fs::remove_file(&stamp).required("remove tree stamp");
    fs::remove_file(Path::new(&paths.dir).join(SYSROOT_ARCHIVE_STAMP)).required("remove archive stamp");
    assert!(matches!(
        ensure_cross_sysroot_with(&paths, ShelfMode::Offline, &mut offline_fetcher, &mut offline_unpacker),
        Err(ClangShelfError::Offline { .. })
    ));
    let _ = fs::remove_dir_all(&work);
}

#[test]
fn default_sysroot_uses_live_contents_until_any_install_evidence_exists() {
    use crate::clang_shelf::{
        SYSROOT_ARCHIVE_STAMP, SYSROOT_TREE_STAMP, ensure_cross_sysroot_with,
        resolve_cross_sysroot_paths_at_root,
    };
    use crate::native_setting::{installed_digest, pinned_digest, resolve_verified_pinned_sysroot};

    let home = fresh_temp_dir("managed-resolution");
    let sysroots = home.join(".blaze/sysroots");
    let sysroots_str = sysroots.to_str().required("utf8 sysroots");
    let target = "aarch64-apple-darwin";
    let paths = resolve_cross_sysroot_paths_at_root(sysroots_str, target).required("archive pin");
    let dir = Path::new(&paths.dir);
    fs::create_dir_all(dir).required("managed root");
    fs::write(dir.join(paths.marker), b"{}").required("marker");
    let alloc = blaze_own::testing::heap().alloc();
    let resolve = |env: Option<&str>| resolve_verified_pinned_sysroot(target, env, Some(paths.root.as_str()), alloc);
    let (real, live, _) = resolve(None).required("user-installed SDK");
    assert_eq!(live, resolve(Some(paths.dir.as_str())).required("explicit SDK").1);
    assert_eq!(live, pinned_digest(real.as_str(), paths.marker, alloc).required("live task key"));
    let mut fetcher = BytesFetcher::new(std::vec![], 1);
    let mut unpacker = CountingUnpacker::new(|_, _, _| panic!("must preserve user SDK"));
    fs::write(dir.join("user.h"), b"custom").required("user header");
    assert!(matches!(
        ensure_cross_sysroot_with(&paths, ShelfMode::Online, &mut fetcher, &mut unpacker),
        Ok(EnsureOutcome::Hit { .. })
    ));
    assert_eq!(fetcher.calls, 0);
    let changed = resolve(None).required("updated SDK").1;
    assert_ne!(live, changed);
    assert_eq!(changed, pinned_digest(real.as_str(), paths.marker, alloc).required("updated task key"));

    fs::write(dir.join(SYSROOT_ARCHIVE_STAMP), std::format!("{}\n", paths.digest)).required("archive stamp");
    assert!(resolve(None).is_err());
    assert!(resolve(Some(paths.dir.as_str())).is_err());
    let digest = installed_digest(&paths.dir, paths.marker).required("digest");
    let stamp = dir.join(SYSROOT_TREE_STAMP);
    let receipt = dir.with_file_name(std::format!(".{}.tree.sha256", paths.digest));
    let hex = std::format!("{}", blaze_hex::Hex(&digest));
    fs::write(&stamp, &hex).required("tree stamp");
    assert!(resolve(None).is_err());
    fs::write(&receipt, &hex).required("installer receipt");
    let (real, key, _) = resolve(None).required("verified tree");
    assert_eq!(key, pinned_digest(real.as_str(), paths.marker, alloc).required("task key"));
    fs::write(dir.join(paths.marker), b"[]").required("mutate marker");
    assert!(resolve(None).is_err());
    fs::write(dir.join(paths.marker), b"{}").required("restore marker");
    fs::remove_file(&stamp).required("delete tree stamp");
    assert!(resolve(None).is_err());
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(&receipt, &stamp).required("replace stamp with link");
        assert!(resolve(None).is_err());
    }
    fs::remove_dir_all(&home).required("remove managed fixture");
}

#[test]
fn blaze_home_sysroot_without_dot_blaze_uses_managed_stamps_consistently() {
    use crate::clang_shelf::{
        SYSROOT_ARCHIVE_STAMP, SYSROOT_TREE_STAMP, resolve_cross_sysroot_paths_at_root,
    };
    use crate::native_setting::{installed_digest, pinned_digest, resolve_verified_pinned_sysroot};

    let blaze_home = fresh_temp_dir("managed-blaze-home");
    let sysroots_root = blaze_home.join("sysroots");
    let sysroots_str = sysroots_root.to_str().required("utf8 sysroots root");
    let target = "aarch64-apple-darwin";
    let paths = resolve_cross_sysroot_paths_at_root(sysroots_str, target).required("archive pin");
    assert!(!paths.dir.contains("/.blaze/"), "BLAZE_HOME path must not require `.blaze`: {}", paths.dir);
    let dir = Path::new(&paths.dir);
    fs::create_dir_all(dir).required("managed root");
    fs::write(dir.join(paths.marker), b"{}").required("marker");
    fs::write(dir.join(SYSROOT_ARCHIVE_STAMP), std::format!("{}\n", paths.digest)).required("archive stamp");
    let digest = installed_digest(&paths.dir, paths.marker).required("digest");
    let hex = std::format!("{}", blaze_hex::Hex(&digest));
    fs::write(dir.join(SYSROOT_TREE_STAMP), &hex).required("tree stamp");
    let receipt = dir.with_file_name(std::format!(".{}.tree.sha256", paths.digest));
    fs::write(&receipt, &hex).required("installer receipt");

    let alloc = blaze_own::testing::heap().alloc();
    let (real, key, _) = resolve_verified_pinned_sysroot(target, None, Some(sysroots_str), alloc)
        .required("resolve managed BLAZE_HOME sysroot");
    assert_eq!(key, digest);
    assert_eq!(
        key,
        resolve_verified_pinned_sysroot(target, Some(paths.dir.as_str()), None, alloc)
            .required("resolve via explicit env var pointing at BLAZE_HOME sysroot")
            .1,
    );
    assert_eq!(key, pinned_digest(real.as_str(), paths.marker, alloc).required("pinned_digest must match"));
    fs::remove_dir_all(&blaze_home).required("remove managed blaze_home fixture");
}
