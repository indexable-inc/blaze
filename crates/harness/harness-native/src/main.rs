//! The harness-native binary: the app in src/lib.rs.
#[cfg(target_vendor = "apple")]
fn main() {
    harness_native::main()
}

/// Off Apple targets the library is empty (src/lib.rs): the binary builds, so blaze's workspace check and tests on
/// Linux pass, and running it says why it does nothing.
#[cfg(not(target_vendor = "apple"))]
fn main() {
    eprintln!("harness-native: the harness app runs on macOS and iOS only (crates/harness/README.md)");
    std::process::exit(1)
}
