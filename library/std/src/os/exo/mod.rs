//! Exokernel runtime ABI types and thread-scoped host sandbox bridge.
//!
//! This module exposes the C-compatible 3-gate Exokernel ABI ([`ExoEnv`], [`ExoHostTable`],
//! [`ExoSqe`], [`ExoCqe`]) across all targets, and on Linux/macOS provides [`attach_exo_env`]
//! to bind a thread's `std` OS boundary (time, randomness, environment, filesystem, process,
//! networking, and stdout/stderr) deterministically to an [`ExoEnv`] header with zero OS
//! syscalls on the hooked paths.

#![stable(feature = "rust1", since = "1.0.0")]
#![forbid(unsafe_op_in_unsafe_fn)]

#[stable(feature = "rust1", since = "1.0.0")]
pub use crate::sys::exo_abi::{
    EXO_ABI_VERSION, EXO_ENTER_POLL, EXO_ENTER_WAIT, EXO_ENTER_YIELD, EXO_MEM_ADVISE,
    EXO_MEM_ALLOC, EXO_MEM_CACHE, EXO_MEM_CAS, EXO_MEM_CLONE_COW, EXO_MEM_FREE, EXO_MEM_FREEZE,
    EXO_MEM_MAP_CAS, EXO_MEM_RESIZE, EXO_MEM_STATE, EXO_OP_SEND, EXO_PERSIST_NONE,
    EXO_PERSIST_STATE, ExoCqe, ExoEnv, ExoHostTable, ExoSqe,
};

#[cfg(target_os = "exo")]
#[stable(feature = "rust1", since = "1.0.0")]
pub use crate::sys::exo_abi::{
    ExoStdioSink, active_env, active_host, set_active_env, set_active_host, set_active_runtime,
    set_stdio_sink,
};

const _: () = {
    assert!(core::mem::size_of::<ExoSqe>() == 64);
    assert!(core::mem::size_of::<ExoCqe>() == 32);
    #[cfg(target_pointer_width = "64")]
    {
        assert!(core::mem::size_of::<ExoHostTable>() == 24);
        assert!(core::mem::size_of::<ExoEnv>() == 256);
    }
};

#[cfg(any(target_os = "linux", target_os = "android", target_vendor = "apple"))]
mod host_bridge {
    use crate::collections::BTreeMap;
    use crate::error::Error;
    use crate::ffi::{OsStr, OsString};
    use crate::fmt;
    use crate::io::{self, ErrorKind};
    use crate::net::{IpAddr, Ipv4Addr, SocketAddr};
    use crate::path::Path;
    use crate::sync::{Arc, Mutex, PoisonError};
    use crate::sys::exo_abi::{ChaCha20Rng, ExoEnv};
    use crate::sys::provider::caps::{
        FsOp, HookOutcome, HostHooks, HostHooksGuard, NetOp, install_thread_hooks,
    };

    /// Error returned by [`attach_exo_env`].
    #[stable(feature = "rust1", since = "1.0.0")]
    #[derive(Copy, Clone, Debug, PartialEq, Eq)]
    pub enum ExoAttachError {
        /// The supplied [`ExoEnv`] pointer was null.
        #[stable(feature = "rust1", since = "1.0.0")]
        NullEnv,
        /// Process-wide capability grants are locked, so thread-local hooks cannot be installed.
        #[stable(feature = "rust1", since = "1.0.0")]
        HooksLocked,
    }

    #[stable(feature = "rust1", since = "1.0.0")]
    impl fmt::Display for ExoAttachError {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            match self {
                ExoAttachError::NullEnv => f.write_str("cannot attach null ExoEnv pointer"),
                ExoAttachError::HooksLocked => {
                    f.write_str("cannot attach ExoEnv: process capability hooks are locked")
                }
            }
        }
    }

    #[stable(feature = "rust1", since = "1.0.0")]
    impl Error for ExoAttachError {}

    /// Thread-safe wrapper for a caller-owned `*const ExoEnv` valid for the lifetime of the guard.
    #[repr(transparent)]
    struct SyncEnvPtr(*const ExoEnv);

    // SAFETY: `ExoEnv` is read-only from the guest side and only dereferenced while the
    // `!Send`/`!Sync` `ExoThreadGuard` keeps these hooks installed on the attaching thread.
    unsafe impl Send for SyncEnvPtr {}
    // SAFETY: Same as `Send` above; reads of `now_ms` occur synchronously on the bound thread.
    unsafe impl Sync for SyncEnvPtr {}

    struct ExoHostHooks {
        env: SyncEnvPtr,
        allow_loopback_net: bool,
        rng: Mutex<ChaCha20Rng>,
        env_vars: Mutex<BTreeMap<OsString, OsString>>,
        stdout: Arc<Mutex<Vec<u8>>>,
        stderr: Arc<Mutex<Vec<u8>>>,
    }

    impl ExoHostHooks {
        #[inline]
        fn read_now_ms(&self) -> u64 {
            // SAFETY: `attach_exo_env` checked non-null and requires `env` to outlive the guard.
            unsafe { (*self.env.0).now_ms }
        }

        #[inline]
        fn now_secs_nanos(&self) -> (i64, u32) {
            let ms = self.read_now_ms();
            let secs = (ms / 1_000) as i64;
            let nanos = ((ms % 1_000) * 1_000_000) as u32;
            (secs, nanos)
        }
    }

    impl HostHooks for ExoHostHooks {
        fn env_get(&self, key: &OsStr) -> HookOutcome<Option<OsString>> {
            let map = self.env_vars.lock().unwrap_or_else(PoisonError::into_inner);
            HookOutcome::Handled(map.get(key).cloned())
        }

        fn env_list(&self) -> HookOutcome<Vec<(OsString, OsString)>> {
            let map = self.env_vars.lock().unwrap_or_else(PoisonError::into_inner);
            let list = map.iter().map(|(k, v)| (k.clone(), v.clone())).collect();
            HookOutcome::Handled(list)
        }

        fn env_set(&self, key: &OsStr, val: &OsStr) -> HookOutcome<io::Result<()>> {
            let mut map = self.env_vars.lock().unwrap_or_else(PoisonError::into_inner);
            map.insert(key.to_os_string(), val.to_os_string());
            HookOutcome::Handled(Ok(()))
        }

        fn env_unset(&self, key: &OsStr) -> HookOutcome<io::Result<()>> {
            let mut map = self.env_vars.lock().unwrap_or_else(PoisonError::into_inner);
            map.remove(key);
            HookOutcome::Handled(Ok(()))
        }

        fn check_fs(&self, _path: &Path, _op: FsOp) -> io::Result<()> {
            Err(io::Error::new(
                ErrorKind::PermissionDenied,
                "exokernel sandbox: host filesystem access is denied",
            ))
        }

        fn net_lookup_host(&self, host: &str, port: u16) -> HookOutcome<io::Result<Vec<SocketAddr>>> {
            if !self.allow_loopback_net {
                return HookOutcome::Handled(Err(io::Error::new(
                    ErrorKind::PermissionDenied,
                    "exokernel sandbox: host network lookup is denied",
                )));
            }
            if host.eq_ignore_ascii_case("localhost") {
                return HookOutcome::Handled(Ok(vec![SocketAddr::new(
                    IpAddr::V4(Ipv4Addr::LOCALHOST),
                    port,
                )]));
            }
            if let Ok(ip) = host.parse::<IpAddr>()
                && ip.is_loopback()
            {
                return HookOutcome::Handled(Ok(vec![SocketAddr::new(ip, port)]));
            }
            HookOutcome::Handled(Err(io::Error::new(
                ErrorKind::PermissionDenied,
                "exokernel sandbox: non-loopback network lookup is denied",
            )))
        }

        fn check_net(&self, addr: &SocketAddr, _op: NetOp) -> io::Result<()> {
            if self.allow_loopback_net && addr.ip().is_loopback() {
                Ok(())
            } else {
                Err(io::Error::new(
                    ErrorKind::PermissionDenied,
                    "exokernel sandbox: host network access is denied",
                ))
            }
        }

        fn check_net_unix(&self, _path: &Path, _op: NetOp) -> io::Result<()> {
            Err(io::Error::new(
                ErrorKind::PermissionDenied,
                "exokernel sandbox: unix domain socket access is denied",
            ))
        }

        fn check_proc_spawn(&self, _program: &OsStr) -> io::Result<()> {
            Err(io::Error::new(
                ErrorKind::PermissionDenied,
                "exokernel sandbox: host process spawning is denied",
            ))
        }

        fn wall_time(&self) -> HookOutcome<io::Result<(i64, u32)>> {
            HookOutcome::Handled(Ok(self.now_secs_nanos()))
        }

        fn monotonic_time(&self) -> HookOutcome<io::Result<(i64, u32)>> {
            HookOutcome::Handled(Ok(self.now_secs_nanos()))
        }

        fn random_fill(&self, buf: &mut [u8]) -> HookOutcome<()> {
            let mut rng = self.rng.lock().unwrap_or_else(PoisonError::into_inner);
            rng.fill_bytes(buf);
            HookOutcome::Handled(())
        }

        fn stdout_write(&self, buf: &[u8]) -> HookOutcome<io::Result<usize>> {
            let mut out = self.stdout.lock().unwrap_or_else(PoisonError::into_inner);
            out.extend_from_slice(buf);
            HookOutcome::Handled(Ok(buf.len()))
        }

        fn stderr_write(&self, buf: &[u8]) -> HookOutcome<io::Result<usize>> {
            let mut err = self.stderr.lock().unwrap_or_else(PoisonError::into_inner);
            err.extend_from_slice(buf);
            HookOutcome::Handled(Ok(buf.len()))
        }
    }

    /// RAII guard returned by [`attach_exo_env`].
    ///
    /// Restores the previous thread-local hooks on drop and provides access to captured
    /// stdout/stderr bytes written while attached. `!Send` and `!Sync`.
    #[stable(feature = "rust1", since = "1.0.0")]
    pub struct ExoThreadGuard {
        _guard: HostHooksGuard,
        stdout: Arc<Mutex<Vec<u8>>>,
        stderr: Arc<Mutex<Vec<u8>>>,
    }

    #[stable(feature = "rust1", since = "1.0.0")]
    impl fmt::Debug for ExoThreadGuard {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            let stdout_len = self.stdout.lock().unwrap_or_else(PoisonError::into_inner).len();
            let stderr_len = self.stderr.lock().unwrap_or_else(PoisonError::into_inner).len();
            f.debug_struct("ExoThreadGuard")
                .field("stdout_len", &stdout_len)
                .field("stderr_len", &stderr_len)
                .finish()
        }
    }

    impl ExoThreadGuard {
        /// Drains and returns all bytes written to `std::io::stdout()` while attached.
        #[stable(feature = "rust1", since = "1.0.0")]
        pub fn take_stdout(&self) -> Vec<u8> {
            let mut out = self.stdout.lock().unwrap_or_else(PoisonError::into_inner);
            core::mem::take(&mut *out)
        }

        /// Drains and returns all bytes written to `std::io::stderr()` while attached.
        #[stable(feature = "rust1", since = "1.0.0")]
        pub fn take_stderr(&self) -> Vec<u8> {
            let mut err = self.stderr.lock().unwrap_or_else(PoisonError::into_inner);
            core::mem::take(&mut *err)
        }
    }

    /// Attaches a thread-local Exokernel runtime sandbox backed by `env`.
    ///
    /// While the returned [`ExoThreadGuard`] is alive on the current thread:
    /// - `SystemTime::now()` and `Instant::now()` read `env.now_ms` deterministically.
    /// - `std` randomness (including `HashMap` seeds) uses an RFC 8439 ChaCha20 CSPRNG
    ///   keyed from `env.rng_seed` (256-bit host CSPRNG or replay seed) and nonce
    ///   `(env.self_cap, env.fencing_epoch)`.
    /// - `std::env` reads and writes an isolated per-tenant in-memory map.
    /// - Host filesystem and process spawning are denied with `PermissionDenied`.
    /// - Host networking is denied unless `allow_loopback_net` is `true` and the target is loopback.
    /// - `stdout` and `stderr` writes are captured into in-memory buffers readable via
    ///   [`ExoThreadGuard::take_stdout`] and [`ExoThreadGuard::take_stderr`].
    ///
    /// The caller must ensure `env` points to a valid [`ExoEnv`] for the entire lifetime of the
    /// returned [`ExoThreadGuard`].
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn attach_exo_env(
        env: *const ExoEnv,
        allow_loopback_net: bool,
    ) -> Result<ExoThreadGuard, ExoAttachError> {
        if env.is_null() {
            return Err(ExoAttachError::NullEnv);
        }
        // SAFETY: Caller provides a valid non-null `ExoEnv` pointer that outlives the guard.
        let (rng_seed, self_cap, fencing_epoch, now_ms) =
            unsafe { ((*env).rng_seed, (*env).self_cap, (*env).fencing_epoch, (*env).now_ms) };
        let rng = ChaCha20Rng::from_env_fields(rng_seed, self_cap, fencing_epoch, now_ms);

        let stdout = Arc::new(Mutex::new(Vec::new()));
        let stderr = Arc::new(Mutex::new(Vec::new()));
        let hooks = Arc::new(ExoHostHooks {
            env: SyncEnvPtr(env),
            allow_loopback_net,
            rng: Mutex::new(rng),
            env_vars: Mutex::new(BTreeMap::new()),
            stdout: Arc::clone(&stdout),
            stderr: Arc::clone(&stderr),
        });
        let guard = install_thread_hooks(hooks).map_err(|_| ExoAttachError::HooksLocked)?;
        Ok(ExoThreadGuard { _guard: guard, stdout, stderr })
    }
}

#[cfg(any(target_os = "linux", target_os = "android", target_vendor = "apple"))]
#[stable(feature = "rust1", since = "1.0.0")]
pub use host_bridge::{ExoAttachError, ExoThreadGuard, attach_exo_env};
