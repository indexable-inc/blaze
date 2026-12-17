//! blaze's launcher: the process a program runs in under `blaze run` and `blaze test`
//! (docs/plan/design/launcher.md, section 2), plus native `BZEX01`/`BZWC01` bootstrap mode.

// allocator_api: sans-IO `BootstrapUnpacker<A: Allocator>`;
// default_field_values: comptime.rs `Limits { page, .. }` (rule 83);
// register_tool/custom_inner_attributes: `#![blaze::sans_io]` on `bootstrap_stream`.
#![feature(allocator_api, default_field_values, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]

mod bootstrap;
pub(crate) mod bootstrap_stream;

#[cfg(all(windows, target_arch = "aarch64"))]
mod windows;

#[forbid(unsafe_code)]
fn write_stderr_line(prefix: &str, body: &dyn core::fmt::Display) {
    use std::io::Write as _;
    if writeln!(std::io::stderr().lock(), "{prefix}{body}").is_err() {
        // No other diagnostic channel. Preserve the caller's exit status.
    }
}

#[cfg(any(
    all(target_os = "macos", target_arch = "aarch64"),
    all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")),
))]
mod comptime;

#[cfg(any(
    all(target_os = "macos", target_arch = "aarch64"),
    all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")),
))]
mod unix;

#[cfg(any(
    all(target_os = "macos", target_arch = "aarch64"),
    all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")),
))]
#[forbid(unsafe_code)]
fn main() {
    unix::main();
}

#[cfg(not(any(
    all(target_os = "macos", target_arch = "aarch64"),
    all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")),
)))]
#[forbid(unsafe_code)]
fn main() {
    // Guest arguments belong to the guest, even one whose first argument is
    // "bootstrap". Only the private served-child environment selects this path.
    #[cfg(all(windows, target_arch = "aarch64"))]
    if windows::requested() {
        windows::run();
    }
    if std::env::args_os().nth(1).is_some_and(|arg| arg == "bootstrap") {
        bootstrap::run_from_cli(blaze_own::SharedAlloc::global());
    }
    #[cfg(all(windows, target_arch = "aarch64"))]
    write_stderr_line("error: ", &"Windows ARM64 guest execution requires a private channel from the Blaze parent");
    #[cfg(not(all(windows, target_arch = "aarch64")))]
    write_stderr_line(
        "error: ",
        &"blaze-launcher slot-based JIT execution is not yet supported on this target \
          (Windows experimental v0.2) — please track & report issues at \
          https://github.com/indexable-inc/blaze/issues/1389 or https://discord.gg/KWnzdyJpZ3",
    );
    std::process::exit(127);
}
