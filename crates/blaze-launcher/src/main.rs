//! blaze's launcher: the process a program runs in under `blaze run` and `blaze test`
//! (docs/plan/design/launcher.md, section 2).

// comptime.rs: blaze-comptime-sys's `Limits { page, .. }` (its tunables defaulted, rule 83).
#![feature(default_field_values)]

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
fn main() {
    unix::main();
}

#[cfg(not(any(
    all(target_os = "macos", target_arch = "aarch64"),
    all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")),
)))]
fn main() {
    use std::io::Write as _;
    let _ = std::io::stderr().write_all(
        b"error: blaze-launcher slot-based JIT execution is not yet supported on this target \
          (Windows experimental v0.2) \xe2\x80\x94 please track & report issues at \
          https://github.com/indexable-inc/blaze/issues/1389 or https://discord.gg/KWnzdyJpZ3\n",
    );
    std::process::exit(127);
}
