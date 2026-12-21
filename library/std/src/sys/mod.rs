#![allow(unsafe_op_in_unsafe_fn)]

#[cfg(all(
    feature = "blaze-sys",
    target_pointer_width = "64",
    any(target_arch = "aarch64", target_arch = "x86_64"),
    any(target_os = "macos", target_os = "windows", target_os = "linux")
))]
mod blaze_sys_pal;

// Select before name resolution so unsupported targets never require blaze-sys.
#[allow(unused_macros)]
macro_rules! blaze_sys_call {
    ($native:expr, $legacy:expr $(,)?) => {{
        cfg_select! {
            all(
                feature = "blaze-sys",
                target_pointer_width = "64",
                any(target_arch = "aarch64", target_arch = "x86_64"),
                any(target_os = "macos", target_os = "windows", target_os = "linux")
            ) => { $native }
            _ => { $legacy }
        }
    }};
}

mod configure_builtins;
mod helpers;
mod pal;
mod personality;

pub mod alloc;
pub mod args;
pub mod backtrace;
pub mod cmath;
pub mod env;
pub mod env_consts;
pub mod exit;
pub mod fd;
pub mod fs;
pub mod io;
pub mod net;
pub mod os_str;
pub mod path;
pub mod paths;
pub mod pipe;
pub mod platform_version;
pub mod process;
pub mod provider;
pub mod random;
pub mod stdio;
pub mod sync;
pub mod thread;
pub mod thread_local;
pub mod time;

// FIXME(117276): remove this, move feature implementations into individual
//                submodules.
pub use pal::*;

/// A trait for viewing representations from std types.
#[cfg_attr(not(target_os = "linux"), allow(unused))]
pub(crate) trait AsInner<Inner: ?Sized> {
    fn as_inner(&self) -> &Inner;
}

/// A trait for viewing representations from std types.
#[cfg_attr(not(target_os = "linux"), allow(unused))]
pub(crate) trait AsInnerMut<Inner: ?Sized> {
    fn as_inner_mut(&mut self) -> &mut Inner;
}

/// A trait for extracting representations from std types.
pub(crate) trait IntoInner<Inner> {
    fn into_inner(self) -> Inner;
}

/// A trait for creating std types from internal representations.
pub(crate) trait FromInner<Inner> {
    fn from_inner(inner: Inner) -> Self;
}
