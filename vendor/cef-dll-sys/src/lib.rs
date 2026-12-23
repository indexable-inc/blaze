//! cef-rs's CEF 156.0.15 bindings and macOS framework loader.
#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
#[macro_use]
mod loader;
#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
pub use loader::{cef_load_library, cef_unload_library, try_load, LoadError};

#[allow(non_snake_case, non_camel_case_types, non_upper_case_globals, dead_code, clippy::all)]
mod bindings;
pub use bindings::*;

/// The framework's binary, relative to the directory holding the framework.
pub const FRAMEWORK_PATH: &str = "Chromium Embedded Framework.framework/Chromium Embedded Framework";

/// cef-rs compatibility for tools looking up the verified distribution.
/// The application loads its bundled framework independently of this cache.
#[must_use]
pub fn get_cef_dir() -> Option<std::path::PathBuf> {
    const VERSION: &str = "156.0.15+gcf671c0+chromium-156.0.8078.80";
    const VERIFIED: &str = "sha256 a27f1d856e84047657ed2a14caf355fb04480c4fe1963f04249a8a3184af1c30";
    let root = match std::env::var_os("CEF_PATH") {
        Some(path) => std::path::PathBuf::from(path),
        None => std::path::PathBuf::from(std::env::var_os("HOME")?)
            .join("Library/Caches/inc.indexable.harness/cef"),
    };
    let dir = root.join(VERSION).join("cef_macos_aarch64");
    let marker = std::fs::read_to_string(dir.join(".verified")).ok()?;
    marker.lines().any(|line| line.trim() == VERIFIED).then_some(dir)
}
