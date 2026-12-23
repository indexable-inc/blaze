//! D69: thin CLI wrapper around [`blaze_proc_macro::clang_shelf`] (rule 30: one home).
//!
//! `clang_shelf <shelf>`: `<shelf>` is `<home>/.blaze/toolchain/clang`.
//! Fetches the host's pinned LLVM archive from `tools/pins/clang.json` over HTTPS (streamed via
//! `blaze-http`), verifies exact byte size + archive SHA-256 + per-member `shelf_programs`
//! SHA-256s, and atomically unpacks it into `<shelf>/<sha256>/`.

#![forbid(unsafe_code)]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::host_glue]

use std::process::ExitCode;

use blaze_proc_macro::clang_shelf::{EnsureOutcome, ShelfMode, TlsCertPlaces, ensure_clang_shelf_at_root};

fn main() -> ExitCode {
    let host = match (std::env::consts::OS, std::env::consts::ARCH) {
        ("macos", "aarch64") => "aarch64-apple-darwin",
        ("linux", "aarch64") => "aarch64-unknown-linux-gnu",
        ("linux", "x86_64") => "x86_64-unknown-linux-gnu",
        (os, arch) => {
            eprintln!("unsupported clang shelf host {arch}-{os}");
            return ExitCode::FAILURE;
        }
    };
    let args: Vec<_> = std::env::args_os().collect();
    let [_, shelf_root] = args.as_slice() else {
        eprintln!("usage: clang_shelf <home>/{}", blaze_proc_macro::native_setting::SHELF_DIR);
        return ExitCode::from(2);
    };
    let Some(shelf_root) = shelf_root.to_str() else {
        eprintln!("clang shelf path must be UTF-8");
        return ExitCode::FAILURE;
    };
    let heap = blaze_own::Heap::process();
    let started = std::time::Instant::now();
    let mut on_progress = |got: u64, total: u64| {
        println!("{got} of {total} bytes, {:.0?}", started.elapsed());
    };
    match ensure_clang_shelf_at_root(
        shelf_root,
        host,
        ShelfMode::Online,
        TlsCertPlaces::default(),
        heap,
        Some(&mut on_progress),
    ) {
        Ok(EnsureOutcome::Hit { shelf_dir }) => {
            println!("clang shelf already unpacked at {shelf_dir}");
            ExitCode::SUCCESS
        }
        Ok(EnsureOutcome::Fetched { shelf_dir, bytes }) => {
            println!(
                "digest ok: {bytes} bytes verified and unpacked into {shelf_dir} in {:.1?}",
                started.elapsed()
            );
            ExitCode::SUCCESS
        }
        Ok(EnsureOutcome::Raced { shelf_dir }) => {
            println!("clang shelf published concurrently at {shelf_dir}");
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}
