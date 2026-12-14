//! blaze: where a process gets its randomness and its wall clock
//! (docs/plan/design/end-state.md, D177).
//!
//! A process has one provider, chosen once as it starts:
//!
//! - the system's (the default): everything in std is as the nightly's, and a program that
//!   knows nothing of blaze never sees a difference;
//! - a given one: whoever started the process put `__BLAZE_PROVIDER=1:<seed>:<wall>` in its
//!   environment (blaze does, for the build scripts and tests it runs in its sandbox). Then
//!   the keys of `RandomState`, `fill_bytes` and, when `<wall>` is a time, `SystemTime::now`
//!   are functions of the seed and of nothing else ([`derive`]), with no system call.
//!
//! The variable is read from `environ` itself, never through `getenv`, so blaze's interposer
//! does not take it for a variable the program read; and it is read before `main` (`rt::init`),
//! so nothing the program does to its environment changes its provider. A program whose
//! `main` is not Rust's reads it at its first use instead.
//!
//! A child started through `Command` is given a seed of its own, derived from this process's
//! and the number of the spawn ([`spawning`]), so two children never share one.
//!
//! Targets with no `environ` this reads (all but Linux, Android and Apple's) always have the
//! system's provider.

#[allow(dead_code, reason = "blaze's side uses the encoder and the streams std does not")]
pub(crate) mod derive;

#[allow(dead_code, reason = "shared wire parser for __BLAZE_GRANTS")]
pub mod grants_wire;

cfg_select! {
    any(target_os = "linux", target_os = "android", target_vendor = "apple") => {
        mod given;
        pub use given::{fill, hashmap_keys, init, spawning, wall};

        #[allow(dead_code, reason = "capability gate and mockable host hooks")]
        pub mod caps;
    }
    _ => {
        /// Nothing to read: the provider is the system's.
        pub fn init() {}

        /// The system's provider fills nothing.
        #[inline]
        pub fn fill(_bytes: &mut [u8]) -> bool {
            false
        }

        /// The system's provider has no keys of its own.
        #[inline]
        pub fn hashmap_keys() -> Option<(u64, u64)> {
            None
        }

        /// The system's provider has no time of its own.
        #[inline]
        pub fn wall() -> Option<i64> {
            None
        }

        /// The system's provider gives a child nothing.
        #[inline]
        pub fn spawning() -> Option<()> {
            None
        }

        /// Zero-overhead unrestricted capability gate stubs for targets without Unix `environ`.
        #[allow(dead_code, reason = "stub module matching Unix caps API")]
        pub mod caps {
            use crate::ffi::{CStr, OsStr, OsString};
            use crate::io;
            use crate::net::SocketAddr;
            use crate::path::Path;

            #[derive(Debug)]
            pub enum HookOutcome<T> {
                Passthrough,
                Handled(T),
            }

            #[derive(Clone, Copy, Debug, PartialEq, Eq)]
            pub enum FsOp {
                Read,
                Write,
                ReadWrite,
            }

            #[derive(Clone, Copy, Debug, PartialEq, Eq)]
            pub enum NetOp {
                Connect,
                Bind,
                SendTo,
                Lookup,
            }

            #[inline(always)]
            pub fn init() {}

            #[inline(always)]
            pub fn env_get(_key: &OsStr) -> HookOutcome<Option<OsString>> {
                HookOutcome::Passthrough
            }

            #[inline(always)]
            pub fn env_list() -> HookOutcome<crate::vec::Vec<(OsString, OsString)>> {
                HookOutcome::Passthrough
            }

            #[inline(always)]
            pub fn env_set(_key: &OsStr, _val: &OsStr) -> HookOutcome<io::Result<()>> {
                HookOutcome::Passthrough
            }

            #[inline(always)]
            pub fn env_unset(_key: &OsStr) -> HookOutcome<io::Result<()>> {
                HookOutcome::Passthrough
            }

            #[inline(always)]
            pub fn check_fs(_path: &Path, _op: FsOp) -> io::Result<()> {
                Ok(())
            }

            #[inline(always)]
            pub fn check_fs_c(_path: &CStr, _op: FsOp) -> io::Result<()> {
                Ok(())
            }

            #[cfg(unix)]
            #[inline(always)]
            pub fn fs_open_c(
                _path: &CStr,
                _flags: crate::ffi::c_int,
            ) -> HookOutcome<io::Result<crate::os::fd::OwnedFd>> {
                HookOutcome::Passthrough
            }

            #[inline(always)]
            pub fn net_lookup_host(
                _host: &str,
                _port: u16,
            ) -> HookOutcome<io::Result<crate::vec::Vec<SocketAddr>>> {
                HookOutcome::Passthrough
            }

            #[inline(always)]
            pub fn note_resolved_addr(_host: &str, _port: u16, _addr: SocketAddr) {}

            #[cfg(unix)]
            #[inline(always)]
            pub fn net_connect(
                _addr: &SocketAddr,
            ) -> HookOutcome<io::Result<crate::os::fd::OwnedFd>> {
                HookOutcome::Passthrough
            }

            #[inline(always)]
            pub fn check_net(_addr: &SocketAddr, _op: NetOp) -> io::Result<()> {
                Ok(())
            }

            #[inline(always)]
            pub fn check_net_unix(_path: &Path, _op: NetOp) -> io::Result<()> {
                Ok(())
            }

            #[inline(always)]
            pub fn check_proc_spawn(_program: &OsStr) -> io::Result<()> {
                Ok(())
            }

            #[inline(always)]
            pub fn child_grants_entry() -> Option<&'static CStr> {
                None
            }

            #[inline(always)]
            pub fn wall_time() -> HookOutcome<io::Result<(i64, u32)>> {
                HookOutcome::Passthrough
            }

            #[inline(always)]
            pub fn monotonic_time() -> HookOutcome<io::Result<(i64, u32)>> {
                HookOutcome::Passthrough
            }

            #[inline(always)]
            pub fn random_fill(_buf: &mut [u8]) -> bool {
                false
            }

            #[inline(always)]
            pub fn stdout_write(_buf: &[u8]) -> HookOutcome<io::Result<usize>> {
                HookOutcome::Passthrough
            }

            #[inline(always)]
            pub fn stderr_write(_buf: &[u8]) -> HookOutcome<io::Result<usize>> {
                HookOutcome::Passthrough
            }
        }
    }
}
