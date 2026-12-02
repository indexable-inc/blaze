//! Unit tests for [`crate::clang_shelf`]: shelf path resolution, SHA-256 mismatch rejection
//! (archive & per-member, leaving zero partial directories), idempotent hit, offline error
//! message, real `.tar.xz` unpack, and concurrent publish race safety.

use core::sync::atomic::{AtomicU64, Ordering};
use std::fs;
use std::path::{Path, PathBuf};

use blaze_build_script::toolchain::{SHELF_MEMBERS, SHELF_MEMBERS_LINUX, Sysroot};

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
    fs::create_dir_all(&dir).expect("create temp dir");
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
            fs::create_dir_all(p.join("23/include")).expect("create lib/clang/23/include");
            fs::write(p.join("23/include/stddef.h"), b"/* stddef */\n").expect("write stddef.h");
        } else {
            fs::create_dir_all(p.parent().expect("parent")).expect("create parent");
            if member == "bin/clang-23" {
                fs::write(&p, clang_bytes).expect("write clang-23");
            } else {
                fs::write(&p, member.as_bytes()).expect("write member");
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
    let mac = resolve_shelf_paths("/Users/dev/", "aarch64-apple-darwin").expect("macOS pin");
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

    let linux = resolve_shelf_paths("/home/ci", "aarch64-unknown-linux-gnu").expect("Linux ARM64 pin");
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
    let home_s = home.to_str().expect("utf8");
    let expected_archive = b"expected-archive-payload-bytes";
    let table = build_synthetic_macos_pin_table(
        expected_archive,
        b"clang-23",
        b"lib/libclang.dylib",
        b"bin/lld",
        b"bin/llvm-ar",
        b"bin/llvm-nm",
    );
    let paths = resolve_shelf_paths_in_table(&table, home_s, "aarch64-apple-darwin").expect("paths");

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
            } if expected_size == expected_archive.len() as u64 && got_size == tampered.len() as u64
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
    let home_s = home.to_str().expect("utf8");
    let archive_bytes = b"valid-archive-bytes-for-member-test";
    let table = build_synthetic_macos_pin_table(
        archive_bytes,
        b"EXPECTED-clang-23-binary",
        b"lib/libclang.dylib",
        b"bin/lld",
        b"bin/llvm-ar",
        b"bin/llvm-nm",
    );
    let paths = resolve_shelf_paths_in_table(&table, home_s, "aarch64-apple-darwin").expect("paths");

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
    let home_s = home.to_str().expect("utf8");
    let paths = resolve_shelf_paths(home_s, "aarch64-apple-darwin").expect("paths");
    populate_fake_macos_shelf(Path::new(&paths.dir), b"clang-23");

    for mode in [ShelfMode::Online, ShelfMode::Offline] {
        let mut fetcher = BytesFetcher::new(std::vec::Vec::new(), 1);
        let mut unpacker = CountingUnpacker::new(|_, _, _| panic!("must not unpack on hit"));
        let outcome = ensure_shelf_with(
            blaze_pins::CLANG_JSON,
            &paths,
            mode,
            &mut fetcher,
            &mut unpacker,
            blaze_own::testing::heap(),
        )
        .expect("idempotent hit must succeed");
        assert_eq!(outcome, EnsureOutcome::Hit { shelf_dir: paths.dir.clone() });
        assert_eq!(fetcher.calls, 0, "fetcher must not be called on hit ({mode:?})");
        assert_eq!(unpacker.calls, 0, "unpacker must not be called on hit ({mode:?})");
    }

    let _ = fs::remove_dir_all(&home);
}

#[test]
fn incomplete_existing_shelf_refuses_loudly_naming_missing_member() {
    let home = fresh_temp_dir("incomplete-shelf");
    let home_s = home.to_str().expect("utf8");
    let paths = resolve_shelf_paths(home_s, "aarch64-apple-darwin").expect("paths");
    populate_fake_macos_shelf(Path::new(&paths.dir), b"clang-23");
    fs::remove_file(Path::new(&paths.dir).join("bin/llvm-nm")).expect("remove llvm-nm");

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
    let home_s = home.to_str().expect("utf8");
    let paths = resolve_shelf_paths(home_s, "aarch64-apple-darwin").expect("paths");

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

    fs::create_dir_all(top.join("bin")).expect("bin");
    fs::create_dir_all(top.join("lib/clang/23/include")).expect("lib/clang/23/include");
    fs::write(top.join("bin/clang-23"), clang_bytes).expect("clang-23");
    fs::write(top.join("bin/lld"), lld_bytes).expect("lld");
    fs::write(top.join("bin/llvm-ar"), ar_bytes).expect("llvm-ar");
    fs::write(top.join("bin/llvm-nm"), nm_bytes).expect("llvm-nm");
    fs::write(top.join("lib/libclang.dylib"), libclang_bytes).expect("libclang");
    fs::write(top.join("lib/clang/23/include/stdarg.h"), b"/* stdarg */\n").expect("stdarg");
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink("clang-23", top.join("bin/clang")).expect("symlink clang");
        std::os::unix::fs::symlink("clang", top.join("bin/clang++")).expect("symlink clang++");
        std::os::unix::fs::symlink("lld", top.join("bin/ld64.lld")).expect("symlink ld64.lld");
    }

    let archive_path = work.join("LLVM-23.1.4-macOS-ARM64.tar.xz");
    #[cfg(target_os = "macos")]
    let tar_bin = "/usr/bin/tar";
    #[cfg(not(target_os = "macos"))]
    let tar_bin = "tar";
    #[expect(clippy::disallowed_methods, reason = "test creates a tiny synthetic .tar.xz with explicit current_dir")]
    let status = std::process::Command::new(tar_bin)
        .current_dir(&src_root)
        .args(["-cJf"])
        .arg(&archive_path)
        .arg("LLVM-23.1.4-macOS-ARM64")
        .status()
        .expect("run tar -cJf");
    assert!(status.success(), "tar -cJf failed: {status}");

    let archive_bytes = fs::read(&archive_path).expect("read synthetic .tar.xz");
    let table = build_synthetic_macos_pin_table(
        &archive_bytes,
        clang_bytes,
        libclang_bytes,
        lld_bytes,
        ar_bytes,
        nm_bytes,
    );

    let home = work.join("home");
    fs::create_dir_all(&home).expect("home");
    let home_s = home.to_str().expect("utf8");
    let paths = resolve_shelf_paths_in_table(&table, home_s, "aarch64-apple-darwin").expect("paths");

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
    .expect("real tar.xz unpack must succeed");

    assert_eq!(
        outcome,
        EnsureOutcome::Fetched { shelf_dir: paths.dir.clone(), bytes: archive_bytes.len() as u64 }
    );
    assert_eq!(fetcher.calls, 1);
    assert_eq!(shelf_complete(Path::new(&paths.dir), Sysroot::MacosSdk), Ok(()));
    assert_eq!(
        fs::read_to_string(Path::new(&paths.dir).join("bin/clang.cfg")).expect("clang.cfg"),
        MACOS_CLANG_CFG
    );
    assert_eq!(
        fs::read_to_string(Path::new(&paths.dir).join("bin/clang++.cfg")).expect("clang++.cfg"),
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
    .expect("second call hit");
    assert_eq!(second, EnsureOutcome::Hit { shelf_dir: paths.dir.clone() });
    assert_eq!(fetcher2.calls, 0);
    assert_eq!(unpacker2.calls, 0);

    let _ = fs::remove_dir_all(&work);
}

#[test]
fn concurrent_publish_race_returns_raced_and_cleans_staging_dir() {
    let home = fresh_temp_dir("concurrent-race");
    let home_s = home.to_str().expect("utf8");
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
    let paths = resolve_shelf_paths_in_table(&table, home_s, "aarch64-apple-darwin").expect("paths");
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
    .expect("concurrent publish race must succeed as Raced");

    assert_eq!(outcome, EnsureOutcome::Raced { shelf_dir: paths.dir.clone() });
    assert_eq!(shelf_complete(Path::new(&paths.dir), Sysroot::MacosSdk), Ok(()));
    assert_no_leftover_temps(Path::new(&paths.root));

    let _ = fs::remove_dir_all(&home);
}

#[test]
fn pre_staged_corrupt_archive_refused_before_unpack() {
    let home = fresh_temp_dir("prestaged-corrupt");
    let home_s = home.to_str().expect("utf8");
    let expected = b"expected-prestaged-bytes";
    let table = build_synthetic_macos_pin_table(
        expected,
        b"bin/clang-23",
        b"lib/libclang.dylib",
        b"bin/lld",
        b"bin/llvm-ar",
        b"bin/llvm-nm",
    );
    let paths = resolve_shelf_paths_in_table(&table, home_s, "aarch64-apple-darwin").expect("paths");
    fs::create_dir_all(&paths.root).expect("shelf root");
    fs::write(Path::new(&paths.root).join(std::format!("{}.tar.xz", paths.digest)), b"CORRUPT")
        .expect("write corrupt pre-staged");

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
            fs::create_dir_all(p.join("23")).expect("lib/clang/23");
        } else {
            fs::create_dir_all(p.parent().expect("parent")).expect("parent");
            fs::write(&p, b"elf").expect("write");
        }
    }
    assert_eq!(shelf_complete(&dir, Sysroot::LinuxHost), Ok(()));
    fs::remove_file(dir.join("bin/llvm-ar")).expect("remove llvm-ar");
    assert_eq!(shelf_complete(&dir, Sysroot::LinuxHost), Err("bin/llvm-ar"));
    let _ = fs::remove_dir_all(&dir);
}
