//! The harness-native binary: the app in src/lib.rs, on what this `main` is granted (D104): the process's heap and its
//! environment, read once into the app's config.
#![feature(macro_attr)]
#[cfg(target_vendor = "apple")]
#[bstd::main]
fn main(cx: &bstd::Cx, heap: bstd::mem::Heap, env: bstd::env::Env) -> Result<(), harness_native::config::ConfigError> {
    let _ = cx;
    let (alloc, shared) = (heap.alloc(), heap.shared());
    let config = harness_native::config::Config::read(&env, shared)?;
    harness_native::main(harness_native::Grants { alloc, shared, config });
    Ok(())
}

/// Off Apple targets the library is empty (src/lib.rs): the binary builds, so blaze's workspace check and tests on
/// Linux pass, and running it says why it does nothing.
#[cfg(not(target_vendor = "apple"))]
fn main() {
    eprintln!("harness-native: the harness app runs on macOS and iOS only (packages/harness/README.md)");
    std::process::exit(1)
}
