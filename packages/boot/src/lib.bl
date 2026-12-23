//! Safe single-threaded linear startup capability ([`Boot`]), `POSIX_SPAWN_SETSID` daemonization
//! planner ([`DaemonOpts`], [`DaemonPlan`], [`DaemonSpawnAction`]), single-threaded zygote
//! pre-fork planner ([`ZygoteOpts`], [`ZygotePlan`]), and deterministic sans-IO state machine
//! ([`BootMachine`]).
//!
//! # Why `Boot` Exists
//!
//! POSIX `setenv(3)`, `unsetenv(3)`, and `fork(2)` are only sound while the process has a single
//! thread: once any worker thread starts, concurrent `getenv(3)` reads race with `environ`
//! reallocation and `fork(2)` can inherit locked heap or C-library mutexes. On macOS, calling
//! `fork(2)` after Objective-C or CoreFoundation constructors have run is additionally unsafe even
//! in single-threaded code; daemonization therefore re-execs the binary with
//! `POSIX_SPAWN_SETSID` instead of double-forking.
//!
//! [`Boot`] encodes this startup boundary in the type system:
//!
//! - [`Boot`] is `#[blaze::linear]`, `#[blaze::capability]`, `!Copy`, `!Send`, and `!Sync`.
//! - It is acquired once at process entry via [`Boot::acquire_before_threads`] before any
//!   secondary thread exists.
//! - While holding `&mut Boot`, callers may safely mutate the environment, plan or execute
//!   `POSIX_SPAWN_SETSID` daemonization, and plan or execute a pre-thread `fork_zygote` with zero
//!   caller-side `unsafe`.
//! - Consuming [`Boot`] via [`Boot::into_runtime_token`] (or [`Boot::finish_boot`]) permanently
//!   ends the single-threaded startup phase and mints a [`RuntimeStarted`] proof token; no
//!   single-threaded-only boot operation can be invoked afterward.
//!
//! # OS Syscall Boundary (Rule 15)
//!
//! `bstd` never invokes raw `libc` or OS syscalls directly (`blaze-sys` owns all kernel FFI).
//! This module is `#![blaze::sans_io]` with zero stored allocators and delegates concrete OS
//! execution through [`BootDriver`], with [`SimBootDriver`] providing a zero-allocation
//! deterministic implementation for simulation and unit tests.

#![blaze::sans_io]

#![cfg_attr(not(test), no_std)]
#![deny(unsafe_code)]
#![warn(blaze::default_policy)]
#![cfg_attr(blaze, feature(blaze_comptime, blaze_const_exprs, blaze_verify, lang_items))]
#![feature(
    allocator_ext,
    atomic_internals,
    auto_traits,
    coerce_unsized,
    const_cmp,
    const_trait_impl,
    contracts,
    core_intrinsics,
    custom_inner_attributes,
    default_field_values,
    fn_static,
    freeze,
    generic_atomic,
    intrinsics,
    macro_attr,
    marker_trait_attr,
    negative_impls,
    portable_simd,
    register_tool,
    rustc_attrs,
    specialization,
    thread_local,
    type_info,
    unsize
)]
#![allow(
    internal_features,
    reason = "`core_intrinsics` for the one reflection intrinsic `own::raw` asks directly \
              (`type_id_vtable`, of an unsized type); `atomic_internals` for the bound of \
              `Atomic<T>` (`AtomicPrimitive`), which `own`'s one `Owns` impl for every atomic \
              has to name; `rustc_attrs` for `#[rustc_comptime]` on `own`'s walk, which calls \
              reflection's compile-time-only functions and so is compile-time-only itself"
)]
#![allow(
    incomplete_features,
    reason = "`contracts`: nightly's `#[core::contracts::ensures]`, the one contract form both \
              builders read"
)]
#![register_tool(blaze)]

use core::{fmt, marker::PhantomData};

use blaze_own::{FixedString, FixedVec};

use blaze_runtime::unfinished::Unfinished;

/// Default environment variable marking a child process that was already detached by
/// `POSIX_SPAWN_SETSID` daemonization.
pub const DEFAULT_DAEMONIZED_MARKER_ENV: &str = "BLAZE_DAEMONIZED";

/// Value written to [`DaemonOpts::daemonized_marker_env`] in the detached child's environment.
pub const DAEMONIZED_MARKER_VALUE: &str = "1";

/// Maximum number of environment entries tracked inline by [`SimBootDriver`] (rule 18).
pub const SIM_MAX_ENV: usize = 16;

/// Maximum byte length of an environment key or role label in [`SimBootDriver`].
pub const SIM_MAX_KEY_LEN: usize = 48;

/// Maximum byte length of an environment value or path in [`SimBootDriver`].
pub const SIM_MAX_VAL_LEN: usize = 96;

/// Maximum number of detached daemon spawns recorded inline by [`SimBootDriver`] (rule 18).
pub const SIM_MAX_SPAWNS: usize = 4;

/// Maximum number of zygote forks recorded inline by [`SimBootDriver`] (rule 18).
pub const SIM_MAX_ZYGOTES: usize = 4;

/// Standard I/O redirection policy for a detached daemon child.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum StdioMode<'a> {
    /// Redirect stdin, stdout, and stderr to `/dev/null`.
    DevNull,
    /// Inherit the parent's stdin, stdout, and stderr descriptors.
    Inherit,
    /// Redirect stdout and stderr to the file at the given path (and stdin to `/dev/null`).
    /// The path is validated to be non-empty and free of NUL bytes.
    RedirectFile(&'a str),
}

/// Named options for planning a `POSIX_SPAWN_SETSID` daemon re-exec (`#[blaze::args]`, rule 83).
#[blaze::args]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct DaemonOpts<'a> {
    /// Optional working directory for the detached daemon child (non-empty, NUL-free).
    pub chdir: Option<&'a str> = None,
    /// Standard I/O redirection mode for the detached daemon child.
    pub stdio: StdioMode<'a> = StdioMode::DevNull,
    /// Environment variable set to `"1"` in the detached child so re-exec detects it is already
    /// daemonized (defaults to [`DEFAULT_DAEMONIZED_MARKER_ENV`]).
    pub daemonized_marker_env: &'a str = DEFAULT_DAEMONIZED_MARKER_ENV,
    /// Extra command-line arguments appended after `argv0` for the detached re-exec.
    pub extra_args: &'a [&'a str] = &[],
    /// Whether the detached child is spawned in a new session (`POSIX_SPAWN_SETSID` on macOS,
    /// `setsid` on Linux).
    pub setsid: bool = true,
}

impl DaemonOpts<'static> {
    /// Standard daemonization options: no `chdir`, `/dev/null` stdio, `BLAZE_DAEMONIZED` marker,
    /// no extra arguments, and `setsid: true`.
    pub const STANDARD: DaemonOpts<'static> = DaemonOpts {
        chdir: None,
        stdio: StdioMode::DevNull,
        daemonized_marker_env: DEFAULT_DAEMONIZED_MARKER_ENV,
        extra_args: &[],
        setsid: true,
    };
}

/// Validated specification for spawning a detached daemon child via `POSIX_SPAWN_SETSID` re-exec.
///
/// Constructed only after every string input has been checked once (rule 74).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct DaemonPlan<'a> {
    /// Validated executable path (`argv[0]`, non-empty, NUL-free).
    pub argv0: &'a str,
    /// Optional validated working directory (non-empty, NUL-free).
    pub chdir: Option<&'a str>,
    /// Validated standard I/O redirection policy.
    pub stdio: StdioMode<'a>,
    /// Validated marker environment variable name.
    pub marker_env: &'a str,
    /// Marker value set in the detached child's environment ([`DAEMONIZED_MARKER_VALUE`]).
    pub marker_value: &'a str,
    /// Validated extra arguments appended after `argv0` (each NUL-free).
    pub extra_args: &'a [&'a str],
    /// Whether the spawn must pass `POSIX_SPAWN_SETSID` (macOS) / `setsid` (Linux).
    pub use_posix_spawn_setsid: bool,
}

/// Deterministic action planned by [`BootMachine::plan_daemonize_spawn`] and
/// [`Boot::plan_daemonize`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DaemonSpawnAction<'a> {
    /// The process already carries `marker_env == "1"` and should continue directly into its
    /// daemon service body without spawning another process.
    AlreadyDaemonChild,
    /// Spawn a detached re-exec child using `POSIX_SPAWN_SETSID` (macOS-safe: never calls
    /// `fork()` after Objective-C/CoreFoundation constructors and avoids multi-threaded `fork()`
    /// deadlocks).
    SpawnDetached {
        /// Validated daemon spawn specification.
        plan: DaemonPlan<'a>,
        /// Mirror of `plan.use_posix_spawn_setsid` (`true` when `setsid` is requested).
        use_posix_spawn_setsid: bool,
    },
}

/// Named options for planning a single-threaded zygote pre-fork (`#[blaze::args]`, rule 83).
#[blaze::args]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ZygoteOpts<'a> {
    /// Role label naming the zygote worker (non-empty, NUL-free).
    pub name: &'a str,
    /// Optional control-channel path (when `Some`, non-empty and NUL-free).
    pub control_path: Option<&'a str> = None,
    /// Whether the zygote detaches into a new session (`setsid`) after fork.
    pub setsid: bool = true,
}

/// Validated plan for forking a zygote process while the parent is proven single-threaded.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ZygotePlan<'a> {
    /// Validated zygote role label.
    pub name: &'a str,
    /// Optional validated control-channel path.
    pub control_path: Option<&'a str>,
    /// Whether the zygote enters a new session (`setsid`).
    pub setsid: bool,
}

/// Role returned after executing a single-threaded zygote fork.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ZygoteRole {
    /// Caller is the parent process; `child_pid` is the forked zygote's process id.
    Parent { child_pid: u32 },
    /// Caller is the newly forked zygote child process.
    Child,
}

/// Outcome of driving daemonization through [`BootMachine::daemonize_spawn`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum DaemonOutcome {
    /// Already running as the detached daemon child; continue into service initialization.
    ContinueAsChild,
    /// Detached daemon child was spawned with `child_pid`; launcher parent should exit.
    SpawnedParentShouldExit { child_pid: u32 },
}

/// Linear outcome of executing daemonization on [`Boot`].
///
/// When already running inside the detached child, `Boot` is returned intact inside
/// [`DaemonTransition::ContinueAsChild`] so the service body can finish single-threaded setup and
/// call [`Boot::into_runtime_token`]. When the launcher parent spawns the detached child, `Boot`
/// is linearly consumed inside [`DaemonTransition::SpawnedParent`], preventing the parent from
/// mutating environment state or starting worker threads after detachment.
#[blaze::capability]
#[must_use = "handle ContinueAsChild(boot) by consuming the returned Boot, or exit on SpawnedParent"]
#[derive(Debug)]
pub enum DaemonTransition {
    /// Already running in the detached child; linear `Boot` remains active.
    ContinueAsChild(Boot),
    /// Launcher parent spawned the detached child with `child_pid`; `Boot` has been consumed.
    SpawnedParent { child_pid: u32 },
}

/// Lifecycle phase of process startup tracked by [`BootMachine`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum BootPhase {
    /// Initial single-threaded phase before any secondary thread exists.
    SingleThreaded,
    /// A detached daemon child has been spawned; the launcher process must exit.
    DaemonSpawned,
    /// Multi-threaded runtime has started; all single-threaded-only operations are forbidden.
    RuntimeStarted,
}

/// Planted-bug seam for `blaze-sim` negative controls proving the DST oracle catches regressions.
///
/// Always [`BootPlant::None`] in production.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum BootPlant {
    /// No bug planted (production behavior).
    None,
    /// Planted bug: allow `set_env` / `unset_env` even after `BootPhase::RuntimeStarted`.
    AllowEnvAfterRuntime,
    /// Planted bug: drop the `POSIX_SPAWN_SETSID` flag when planning a detached daemon spawn.
    SkipSetsidFlag,
}

/// Which boot operation failed at the [`BootDriver`] boundary.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum BootOp {
    SetEnv,
    UnsetEnv,
    DaemonizeSpawn,
    ForkZygote,
}

impl BootOp {
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    const fn says(self) -> &'static str {
        match self {
            BootOp::SetEnv => "set_env",
            BootOp::UnsetEnv => "unset_env",
            BootOp::DaemonizeSpawn => "daemonize_spawn",
            BootOp::ForkZygote => "fork_zygote",
        }
    }
}

/// Typed refusal returned by [`BootMachine`], [`Boot`], and [`BootDriver`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BootError {
    /// Process already entered [`BootPhase::RuntimeStarted`]; single-threaded boot operations are
    /// permanently forbidden (zero fallback).
    AlreadyMultiThreaded,
    /// Detached daemon child was already spawned; the launcher parent must exit without further
    /// boot operations.
    DaemonAlreadySpawned,
    /// Environment variable key is empty.
    EmptyEnvKey,
    /// Environment variable key contains `=`.
    EqualsInEnvKey,
    /// Environment variable key contains an interior NUL byte (`\0`).
    NulInEnvKey,
    /// Environment variable value contains an interior NUL byte (`\0`).
    NulInEnvValue,
    /// Daemon `argv0` executable path is empty.
    EmptyArgv0,
    /// Daemon `argv0` executable path contains an interior NUL byte (`\0`).
    NulInArgv0,
    /// Daemon `chdir` path is empty.
    EmptyChdir,
    /// Daemon `chdir` path contains an interior NUL byte (`\0`).
    NulInChdir,
    /// `StdioMode::RedirectFile` path is empty.
    EmptyRedirectPath,
    /// `StdioMode::RedirectFile` path contains an interior NUL byte (`\0`).
    NulInRedirectPath,
    /// Daemon extra argument at `index` contains an interior NUL byte (`\0`).
    NulInExtraArg { index: usize },
    /// Zygote role name is empty.
    EmptyZygoteName,
    /// Zygote role name contains an interior NUL byte (`\0`).
    NulInZygoteName,
    /// Zygote control path is empty.
    EmptyZygoteControlPath,
    /// Zygote control path contains an interior NUL byte (`\0`).
    NulInZygoteControlPath,
    /// Bounded inline driver table reached its capacity cap (rule 18).
    CapacityExceeded { limit: usize },
    /// The chosen [`BootDriver`] does not implement `op`.
    Unsupported { op: BootOp },
    /// Underlying OS / [`BootDriver`] execution failed with platform error code `errno`.
    DriverFailed { op: BootOp, errno: i32 },
}

impl fmt::Display for BootError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            BootError::AlreadyMultiThreaded => f.write_str(
                "bstd::boot: operation requires single-threaded Boot phase, but runtime has already started",
            ),
            BootError::DaemonAlreadySpawned => f.write_str(
                "bstd::boot: detached daemon child was already spawned; launcher parent must exit",
            ),
            BootError::EmptyEnvKey => {
                f.write_str("bstd::boot: environment variable name must not be empty")
            }
            BootError::EqualsInEnvKey => {
                f.write_str("bstd::boot: environment variable name must not contain `=`")
            }
            BootError::NulInEnvKey => {
                f.write_str("bstd::boot: environment variable name must not contain NUL (`\\0`)")
            }
            BootError::NulInEnvValue => {
                f.write_str("bstd::boot: environment variable value must not contain NUL (`\\0`)")
            }
            BootError::EmptyArgv0 => f.write_str("bstd::boot: daemon argv0 must not be empty"),
            BootError::NulInArgv0 => {
                f.write_str("bstd::boot: daemon argv0 must not contain NUL (`\\0`)")
            }
            BootError::EmptyChdir => f.write_str("bstd::boot: daemon chdir path must not be empty"),
            BootError::NulInChdir => {
                f.write_str("bstd::boot: daemon chdir path must not contain NUL (`\\0`)")
            }
            BootError::EmptyRedirectPath => {
                f.write_str("bstd::boot: StdioMode::RedirectFile path must not be empty")
            }
            BootError::NulInRedirectPath => f.write_str(
                "bstd::boot: StdioMode::RedirectFile path must not contain NUL (`\\0`)",
            ),
            BootError::NulInExtraArg { index } => write!(
                f,
                "bstd::boot: daemon extra_args[{index}] must not contain NUL (`\\0`)"
            ),
            BootError::EmptyZygoteName => {
                f.write_str("bstd::boot: zygote role name must not be empty")
            }
            BootError::NulInZygoteName => {
                f.write_str("bstd::boot: zygote role name must not contain NUL (`\\0`)")
            }
            BootError::EmptyZygoteControlPath => {
                f.write_str("bstd::boot: zygote control path must not be empty")
            }
            BootError::NulInZygoteControlPath => {
                f.write_str("bstd::boot: zygote control path must not contain NUL (`\\0`)")
            }
            BootError::CapacityExceeded { limit } => {
                write!(f, "bstd::boot: bounded driver capacity exceeded (limit {limit})")
            }
            BootError::Unsupported { op } => {
                write!(f, "bstd::boot: driver does not support `{}`", op.says())
            }
            BootError::DriverFailed { op, errno } => {
                write!(f, "bstd::boot: driver `{}` failed with errno {errno}", op.says())
            }
        }
    }
}

impl core::error::Error for BootError {}

/// Proof token minted only when single-threaded startup permanently transitions into the
/// multi-threaded runtime phase ([`Boot::into_runtime_token`] or [`BootMachine::start_runtime`]).
///
/// `RuntimeStarted` is immutable, `Copy`, `Send`, and `Sync`, and cannot be forged outside this
/// module.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct RuntimeStarted {
    _sealed: (),
}

impl RuntimeStarted {
    /// Always [`BootPhase::RuntimeStarted`].
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn phase(self) -> BootPhase {
        BootPhase::RuntimeStarted
    }
}

/// Checks whether `text` contains an interior NUL byte (`\0`).
#[blaze::pure]
#[blaze::noalloc]
#[blaze::nonblocking]
const fn contains_nul(text: &str) -> bool {
    let bytes = text.as_bytes();
    let mut at = 0;
    while at < bytes.len() {
        if bytes[at] == 0 {
            return true;
        }
        at += 1;
    }
    false
}

/// Validates a POSIX environment variable name: non-empty, no `=`, and no `\0`.
#[blaze::pure]
#[blaze::noalloc]
#[blaze::nonblocking]
pub const fn validate_env_key(key: &str) -> Result<(), BootError> {
    let bytes = key.as_bytes();
    if bytes.is_empty() {
        return Err(BootError::EmptyEnvKey);
    }
    let mut at = 0;
    while at < bytes.len() {
        match bytes[at] {
            b'=' => return Err(BootError::EqualsInEnvKey),
            0 => return Err(BootError::NulInEnvKey),
            _ => {}
        }
        at += 1;
    }
    Ok(())
}

/// Validates a POSIX environment variable value: empty is permitted, `\0` is rejected.
#[blaze::pure]
#[blaze::noalloc]
#[blaze::nonblocking]
pub const fn validate_env_value(value: &str) -> Result<(), BootError> {
    if contains_nul(value) {
        return Err(BootError::NulInEnvValue);
    }
    Ok(())
}

/// Validates a [`StdioMode`], rejecting empty or NUL-containing `RedirectFile` paths.
#[blaze::pure]
#[blaze::noalloc]
#[blaze::nonblocking]
pub const fn validate_stdio(mode: StdioMode<'_>) -> Result<(), BootError> {
    match mode {
        StdioMode::DevNull | StdioMode::Inherit => Ok(()),
        StdioMode::RedirectFile(path) => {
            if path.is_empty() {
                return Err(BootError::EmptyRedirectPath);
            }
            if contains_nul(path) {
                return Err(BootError::NulInRedirectPath);
            }
            Ok(())
        }
    }
}

/// Explicit OS execution boundary delegated by [`Boot`] and [`BootMachine`] (rule 15).
///
/// Concrete native implementations live in a thin driver over `blaze-sys`; deterministic tests
/// supply [`SimBootDriver`].
pub trait BootDriver {
    /// Sets environment variable `key` to `val` (pre-validated by [`BootMachine`] / [`Boot`]).
    fn set_env(&mut self, key: &str, val: &str) -> Result<(), BootError>;

    /// Removes environment variable `key` (pre-validated by [`BootMachine`] / [`Boot`]).
    fn unset_env(&mut self, key: &str) -> Result<(), BootError>;

    /// Executes a validated [`DaemonSpawnAction::SpawnDetached`] plan, returning the child PID.
    fn spawn_detached(&mut self, plan: &DaemonSpawnAction<'_>) -> Result<u32, BootError>;

    /// Executes a validated single-threaded [`ZygotePlan`]. Drivers that do not support zygote
    /// pre-fork return [`BootError::Unsupported`].
    fn fork_zygote(&mut self, _plan: &ZygotePlan<'_>) -> Result<ZygoteRole, BootError> {
        Err(BootError::Unsupported { op: BootOp::ForkZygote })
    }
}

/// Pure sans-IO startup typestate tracker with zero heap allocation and a planted-bug seam
/// ([`BootPlant`]) for `blaze-sim` negative controls.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct BootMachine {
    phase: BootPhase,
    plant: BootPlant,
}

impl BootMachine {
    /// Creates a new startup state machine in [`BootPhase::SingleThreaded`] with no planted bugs.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn new() -> BootMachine {
        BootMachine { phase: BootPhase::SingleThreaded, plant: BootPlant::None }
    }

    /// Creates a startup state machine with an explicit [`BootPlant`] control seam.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn with_plant(plant: BootPlant) -> BootMachine {
        BootMachine { phase: BootPhase::SingleThreaded, plant }
    }

    /// Returns the current [`BootPhase`].
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn phase(&self) -> BootPhase {
        self.phase
    }

    /// Returns the active [`BootPlant`] seam.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn plant(&self) -> BootPlant {
        self.plant
    }

    /// Checks whether environment mutation is allowed in the current phase.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    const fn check_env_phase(&self) -> Result<(), BootError> {
        match self.phase {
            BootPhase::SingleThreaded => Ok(()),
            BootPhase::DaemonSpawned => Err(BootError::DaemonAlreadySpawned),
            BootPhase::RuntimeStarted => match self.plant {
                BootPlant::AllowEnvAfterRuntime => Ok(()),
                BootPlant::None | BootPlant::SkipSetsidFlag => {
                    Err(BootError::AlreadyMultiThreaded)
                }
            },
        }
    }

    /// Checks that the machine is strictly in [`BootPhase::SingleThreaded`].
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    const fn check_single_threaded(&self) -> Result<(), BootError> {
        match self.phase {
            BootPhase::SingleThreaded => Ok(()),
            BootPhase::DaemonSpawned => Err(BootError::DaemonAlreadySpawned),
            BootPhase::RuntimeStarted => Err(BootError::AlreadyMultiThreaded),
        }
    }

    /// Validates a `set_env(key, value)` call against the current [`BootPhase`] and POSIX rules.
    #[blaze::pure]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn validate_set_env(&self, key: &str, value: &str) -> Result<(), BootError> {
        if let Err(err) = self.check_env_phase() {
            return Err(err);
        }
        if let Err(err) = validate_env_key(key) {
            return Err(err);
        }
        validate_env_value(value)
    }

    /// Validates an `unset_env(key)` call against the current [`BootPhase`] and POSIX rules.
    #[blaze::pure]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn validate_unset_env(&self, key: &str) -> Result<(), BootError> {
        if let Err(err) = self.check_env_phase() {
            return Err(err);
        }
        validate_env_key(key)
    }

    /// Validates and executes `set_env(key, value)` through `driver`.
    pub fn set_env(
        &mut self,
        driver: &mut impl BootDriver,
        key: &str,
        value: &str,
    ) -> Result<(), BootError> {
        self.validate_set_env(key, value)?;
        driver.set_env(key, value)
    }

    /// Validates and executes `unset_env(key)` through `driver`.
    pub fn unset_env(&mut self, driver: &mut impl BootDriver, key: &str) -> Result<(), BootError> {
        self.validate_unset_env(key)?;
        driver.unset_env(key)
    }

    /// Plans a deterministic `POSIX_SPAWN_SETSID` daemon re-exec without performing IO.
    ///
    /// - Rejects any phase other than [`BootPhase::SingleThreaded`].
    /// - Validates `opts.daemonized_marker_env`.
    /// - If `already_daemonized` is `true` (caller observed `env[marker] == "1"`), short-circuits
    ///   with [`DaemonSpawnAction::AlreadyDaemonChild`].
    /// - Otherwise validates `argv0`, `opts.chdir`, `opts.stdio`, and `opts.extra_args`, and
    ///   returns [`DaemonSpawnAction::SpawnDetached`] with `use_posix_spawn_setsid` set from
    ///   `opts.setsid` (unless suppressed by [`BootPlant::SkipSetsidFlag`]).
    #[blaze::pure]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn plan_daemonize_spawn<'a>(
        &self,
        opts: &DaemonOpts<'a>,
        argv0: &'a str,
        already_daemonized: bool,
    ) -> Result<DaemonSpawnAction<'a>, BootError> {
        if let Err(err) = self.check_single_threaded() {
            return Err(err);
        }
        if let Err(err) = validate_env_key(opts.daemonized_marker_env) {
            return Err(err);
        }
        if already_daemonized {
            return Ok(DaemonSpawnAction::AlreadyDaemonChild);
        }
        if argv0.is_empty() {
            return Err(BootError::EmptyArgv0);
        }
        if contains_nul(argv0) {
            return Err(BootError::NulInArgv0);
        }
        if let Some(dir) = opts.chdir {
            if dir.is_empty() {
                return Err(BootError::EmptyChdir);
            }
            if contains_nul(dir) {
                return Err(BootError::NulInChdir);
            }
        }
        if let Err(err) = validate_stdio(opts.stdio) {
            return Err(err);
        }
        let mut idx = 0;
        while idx < opts.extra_args.len() {
            if contains_nul(opts.extra_args[idx]) {
                return Err(BootError::NulInExtraArg { index: idx });
            }
            idx += 1;
        }
        let use_posix_spawn_setsid = match self.plant {
            BootPlant::SkipSetsidFlag => false,
            BootPlant::None | BootPlant::AllowEnvAfterRuntime => opts.setsid,
        };
        let plan = DaemonPlan {
            argv0,
            chdir: opts.chdir,
            stdio: opts.stdio,
            marker_env: opts.daemonized_marker_env,
            marker_value: DAEMONIZED_MARKER_VALUE,
            extra_args: opts.extra_args,
            use_posix_spawn_setsid,
        };
        Ok(DaemonSpawnAction::SpawnDetached { plan, use_posix_spawn_setsid })
    }

    /// Plans and executes daemonization through `driver`, advancing to
    /// [`BootPhase::DaemonSpawned`] when a detached child is spawned.
    pub fn daemonize_spawn<'a>(
        &mut self,
        driver: &mut impl BootDriver,
        opts: &DaemonOpts<'a>,
        argv0: &'a str,
        already_daemonized: bool,
    ) -> Result<DaemonOutcome, BootError> {
        let action = self.plan_daemonize_spawn(opts, argv0, already_daemonized)?;
        match action {
            DaemonSpawnAction::AlreadyDaemonChild => Ok(DaemonOutcome::ContinueAsChild),
            DaemonSpawnAction::SpawnDetached { .. } => {
                let child_pid = driver.spawn_detached(&action)?;
                self.phase = BootPhase::DaemonSpawned;
                Ok(DaemonOutcome::SpawnedParentShouldExit { child_pid })
            }
        }
    }

    /// Plans a single-threaded zygote pre-fork without performing IO.
    #[blaze::pure]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn plan_fork_zygote<'a>(
        &self,
        opts: &ZygoteOpts<'a>,
    ) -> Result<ZygotePlan<'a>, BootError> {
        if let Err(err) = self.check_single_threaded() {
            return Err(err);
        }
        if opts.name.is_empty() {
            return Err(BootError::EmptyZygoteName);
        }
        if contains_nul(opts.name) {
            return Err(BootError::NulInZygoteName);
        }
        if let Some(path) = opts.control_path {
            if path.is_empty() {
                return Err(BootError::EmptyZygoteControlPath);
            }
            if contains_nul(path) {
                return Err(BootError::NulInZygoteControlPath);
            }
        }
        let setsid = match self.plant {
            BootPlant::SkipSetsidFlag => false,
            BootPlant::None | BootPlant::AllowEnvAfterRuntime => opts.setsid,
        };
        Ok(ZygotePlan { name: opts.name, control_path: opts.control_path, setsid })
    }

    /// Plans and executes a single-threaded zygote pre-fork through `driver`.
    pub fn fork_zygote(
        &mut self,
        driver: &mut impl BootDriver,
        opts: &ZygoteOpts<'_>,
    ) -> Result<ZygoteRole, BootError> {
        let plan = self.plan_fork_zygote(opts)?;
        driver.fork_zygote(&plan)
    }

    /// Records that a detached daemon child was spawned outside [`BootMachine::daemonize_spawn`],
    /// transitioning `SingleThreaded -> DaemonSpawned`.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn mark_daemon_spawned(&mut self) -> Result<(), BootError> {
        self.check_single_threaded()?;
        self.phase = BootPhase::DaemonSpawned;
        Ok(())
    }

    /// Transitions `SingleThreaded -> RuntimeStarted` and mints a [`RuntimeStarted`] proof token.
    ///
    /// After this call, all single-threaded boot operations fail with
    /// [`BootError::AlreadyMultiThreaded`].
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn start_runtime(&mut self) -> Result<RuntimeStarted, BootError> {
        self.check_single_threaded()?;
        self.phase = BootPhase::RuntimeStarted;
        Ok(RuntimeStarted { _sealed: () })
    }
}

impl Default for BootMachine {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

/// Linear single-threaded startup capability handle (`!Copy`, `!Send`, `!Sync`).
///
/// Holding a `Boot` value proves at compile time that no secondary threads have been spawned yet,
/// making [`Boot::set_env`], [`Boot::unset_env`], [`Boot::plan_daemonize`], [`Boot::daemonize`],
/// and [`Boot::fork_zygote`] 100% safe to invoke.
///
/// `Boot` is `#[blaze::linear]`: it must be consumed by [`Boot::finish_boot`],
/// [`Boot::into_runtime_token`], [`Boot::execute_daemonize`], or [`Boot::daemonize`]. Under
/// `rustc` debug builds, dropping a `Boot` unconsumed triggers the crate's [`Unfinished`] check.
#[blaze::linear]
#[blaze::capability]
#[must_use = "Boot is a linear startup capability; consume it with finish_boot(), into_runtime_token(), or daemonize()"]
pub struct Boot {
    phase: BootPhase,
    unfinished: Unfinished,
    _not_send_sync: PhantomData<*mut ()>,
}

impl Boot {
    /// Acquires the unique single-threaded [`Boot`] capability handle at process entry.
    ///
    /// # Safety
    ///
    /// The caller must uphold ALL of the following invariants:
    /// 1. The current process is strictly single-threaded: no secondary OS thread (including
    ///    runtime worker pools, signal threads, or background library constructors) has been
    ///    spawned yet.
    /// 2. This function is called at most once per process lifetime (or once in a freshly forked
    ///    single-threaded child before it spawns threads), so no two `Boot` handles ever coexist.
    /// 3. No threads are spawned until the returned `Boot` has been linearly consumed via
    ///    [`Boot::into_runtime_token`] or [`Boot::finish_boot`].
    #[track_caller]
    #[expect(
        unsafe_code,
        reason = "entry-point constructor asserting single-threaded startup before any threads are spawned; body executes zero unsafe operations"
    )]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub unsafe fn acquire_before_threads() -> Boot {
        Boot {
            phase: BootPhase::SingleThreaded,
            unfinished: Unfinished::new(
                "boot::Boot",
                "finish_boot(), into_runtime_token(), or daemonize()",
            ),
            _not_send_sync: PhantomData,
        }
    }

    /// Returns the current [`BootPhase`] (always [`BootPhase::SingleThreaded`] while `Boot` is
    /// live).
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    #[inline]
    pub const fn phase(&self) -> BootPhase {
        self.phase
    }

    /// Validates `key` (non-empty, no `=`, no `\0`) and `value` (no `\0`), then sets the
    /// environment variable via `driver` while single-threadedness is proven by `&mut self`.
    pub fn set_env(
        &mut self,
        driver: &mut impl BootDriver,
        key: &str,
        value: &str,
    ) -> Result<(), BootError> {
        let mut machine = BootMachine { phase: self.phase, plant: BootPlant::None };
        machine.set_env(driver, key, value)
    }

    /// Validates `key` (non-empty, no `=`, no `\0`), then removes the environment variable via
    /// `driver` while single-threadedness is proven by `&mut self`.
    pub fn unset_env(&mut self, driver: &mut impl BootDriver, key: &str) -> Result<(), BootError> {
        let mut machine = BootMachine { phase: self.phase, plant: BootPlant::None };
        machine.unset_env(driver, key)
    }

    /// Plans a deterministic `POSIX_SPAWN_SETSID` daemon re-exec while single-threaded.
    #[blaze::pure]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn plan_daemonize<'a>(
        &self,
        opts: &DaemonOpts<'a>,
        argv0: &'a str,
        already_daemonized: bool,
    ) -> Result<DaemonSpawnAction<'a>, BootError> {
        let machine = BootMachine { phase: self.phase, plant: BootPlant::None };
        machine.plan_daemonize_spawn(opts, argv0, already_daemonized)
    }

    /// Executes a pre-validated [`DaemonSpawnAction`] through `driver`.
    ///
    /// - On [`DaemonSpawnAction::AlreadyDaemonChild`], returns `self` inside
    ///   [`DaemonTransition::ContinueAsChild`] so the detached child can finish boot.
    /// - On [`DaemonSpawnAction::SpawnDetached`], spawns the detached child and linearly consumes
    ///   `self` into [`DaemonTransition::SpawnedParent`]. If spawning fails, `self` is returned
    ///   alongside the error so the caller can still finish or handle cleanup without leaking a
    ///   linear value.
    #[blaze::consumes]
    pub fn execute_daemonize(
        self,
        driver: &mut impl BootDriver,
        action: &DaemonSpawnAction<'_>,
    ) -> Result<DaemonTransition, (Boot, BootError)> {
        match *action {
            DaemonSpawnAction::AlreadyDaemonChild => Ok(DaemonTransition::ContinueAsChild(self)),
            DaemonSpawnAction::SpawnDetached { .. } => match driver.spawn_detached(action) {
                Ok(child_pid) => {
                    let Boot { phase: _, unfinished, _not_send_sync: _ } = self;
                    unfinished.finished();
                    Ok(DaemonTransition::SpawnedParent { child_pid })
                }
                Err(err) => Err((self, err)),
            },
        }
    }

    /// Plans and executes `POSIX_SPAWN_SETSID` daemonization in a single linear step.
    #[blaze::consumes]
    pub fn daemonize<'a>(
        self,
        driver: &mut impl BootDriver,
        opts: &DaemonOpts<'a>,
        argv0: &'a str,
        already_daemonized: bool,
    ) -> Result<DaemonTransition, (Boot, BootError)> {
        let action = match self.plan_daemonize(opts, argv0, already_daemonized) {
            Ok(action) => action,
            Err(err) => return Err((self, err)),
        };
        self.execute_daemonize(driver, &action)
    }

    /// Plans a single-threaded zygote pre-fork without performing IO.
    #[blaze::pure]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn plan_fork_zygote<'a>(
        &self,
        opts: &ZygoteOpts<'a>,
    ) -> Result<ZygotePlan<'a>, BootError> {
        let machine = BootMachine { phase: self.phase, plant: BootPlant::None };
        machine.plan_fork_zygote(opts)
    }

    /// Plans and executes a single-threaded zygote pre-fork via `driver`.
    pub fn fork_zygote(
        &mut self,
        driver: &mut impl BootDriver,
        opts: &ZygoteOpts<'_>,
    ) -> Result<ZygoteRole, BootError> {
        let mut machine = BootMachine { phase: self.phase, plant: BootPlant::None };
        machine.fork_zygote(driver, opts)
    }

    /// Linearly consumes `Boot`, permanently ending the single-threaded startup phase.
    #[blaze::consumes]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn finish_boot(self) {
        let Boot { phase: _, unfinished, _not_send_sync: _ } = self;
        unfinished.finished();
    }

    /// Linearly consumes `Boot`, permanently ending the single-threaded startup phase and minting
    /// a [`RuntimeStarted`] proof token for multi-threaded runtime initialization.
    #[blaze::consumes]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn into_runtime_token(self) -> RuntimeStarted {
        let Boot { phase: _, unfinished, _not_send_sync: _ } = self;
        unfinished.finished();
        RuntimeStarted { _sealed: () }
    }
}

impl fmt::Debug for Boot {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Boot").field("phase", &self.phase).finish()
    }
}

/// One environment entry recorded inline by [`SimBootDriver`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SimEnvEntry {
    pub key: FixedString<SIM_MAX_KEY_LEN>,
    pub value: FixedString<SIM_MAX_VAL_LEN>,
}

/// One detached daemon spawn recorded inline by [`SimBootDriver`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SimSpawnRecord {
    pub child_pid: u32,
    pub argv0: FixedString<SIM_MAX_VAL_LEN>,
    pub chdir: Option<FixedString<SIM_MAX_VAL_LEN>>,
    pub redirect_file: Option<FixedString<SIM_MAX_VAL_LEN>>,
    pub marker_env: FixedString<SIM_MAX_KEY_LEN>,
    pub extra_arg_count: usize,
    pub use_posix_spawn_setsid: bool,
}

/// One zygote fork recorded inline by [`SimBootDriver`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SimZygoteRecord {
    pub child_pid: u32,
    pub name: FixedString<SIM_MAX_KEY_LEN>,
    pub control_path: Option<FixedString<SIM_MAX_VAL_LEN>>,
    pub setsid: bool,
}

/// Copies `text` into a bounded [`FixedString`], returning [`BootError::CapacityExceeded`] on
/// overflow.
fn fixed_str<const N: usize>(text: &str) -> Result<FixedString<N>, BootError> {
    let mut buf = FixedString::<N>::new();
    match buf.try_push_str(text) {
        Ok(()) => Ok(buf),
        Err(_full) => Err(BootError::CapacityExceeded { limit: N }),
    }
}

/// Zero-allocation, `#![no_std]`, deterministic [`BootDriver`] for unit tests and `blaze-sim`
/// simulations (zero stored allocators, bounded inline tables per rule 18).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct SimBootDriver {
    env_entries: FixedVec<SimEnvEntry, SIM_MAX_ENV>,
    spawns: FixedVec<SimSpawnRecord, SIM_MAX_SPAWNS>,
    zygotes: FixedVec<SimZygoteRecord, SIM_MAX_ZYGOTES>,
    next_pid: u32,
    env_mutations: u32,
    injected_failure: Option<(BootOp, i32)>,
}

impl SimBootDriver {
    /// Creates an empty deterministic driver whose synthetic child PIDs start at `1000`.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn new() -> SimBootDriver {
        SimBootDriver {
            env_entries: FixedVec::new(),
            spawns: FixedVec::new(),
            zygotes: FixedVec::new(),
            next_pid: 1000,
            env_mutations: 0,
            injected_failure: None,
        }
    }

    /// Injects a one-shot [`BootError::DriverFailed`] for the next matching `op`.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn inject_failure(&mut self, op: BootOp, errno: i32) {
        self.injected_failure = Some((op, errno));
    }

    /// Looks up the current simulated value of environment variable `key`.
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn get_env(&self, key: &str) -> Option<&str> {
        for entry in self.env_entries.as_slice() {
            if entry.key.as_str() == key {
                return Some(entry.value.as_str());
            }
        }
        None
    }

    /// Returns the number of currently set simulated environment variables.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn env_len(&self) -> usize {
        self.env_entries.len()
    }

    /// Returns the total number of `set_env` and `unset_env` mutations observed by this driver.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn env_mutation_count(&self) -> u32 {
        self.env_mutations
    }

    /// Returns all detached daemon spawns recorded by this driver.
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn spawns(&self) -> &[SimSpawnRecord] {
        self.spawns.as_slice()
    }

    /// Returns all zygote forks recorded by this driver.
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn zygotes(&self) -> &[SimZygoteRecord] {
        self.zygotes.as_slice()
    }

    fn take_injected_failure(&mut self, op: BootOp) -> Result<(), BootError> {
        if let Some((fail_op, errno)) = self.injected_failure {
            if fail_op == op {
                self.injected_failure = None;
                return Err(BootError::DriverFailed { op, errno });
            }
        }
        Ok(())
    }

    fn alloc_pid(&mut self, op: BootOp) -> Result<u32, BootError> {
        let pid = self.next_pid;
        match self.next_pid.checked_add(1) {
            Some(next) => {
                self.next_pid = next;
                Ok(pid)
            }
            None => Err(BootError::DriverFailed { op, errno: 11 }),
        }
    }
}

impl Default for SimBootDriver {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl BootDriver for SimBootDriver {
    fn set_env(&mut self, key: &str, val: &str) -> Result<(), BootError> {
        self.take_injected_failure(BootOp::SetEnv)?;
        let value_buf = fixed_str::<SIM_MAX_VAL_LEN>(val)?;
        for entry in self.env_entries.as_mut_slice() {
            if entry.key.as_str() == key {
                entry.value = value_buf;
                self.env_mutations = self.env_mutations.saturating_add(1);
                return Ok(());
            }
        }
        let key_buf = fixed_str::<SIM_MAX_KEY_LEN>(key)?;
        match self.env_entries.push(SimEnvEntry { key: key_buf, value: value_buf }) {
            Ok(()) => {
                self.env_mutations = self.env_mutations.saturating_add(1);
                Ok(())
            }
            Err(_full) => Err(BootError::CapacityExceeded { limit: SIM_MAX_ENV }),
        }
    }

    fn unset_env(&mut self, key: &str) -> Result<(), BootError> {
        self.take_injected_failure(BootOp::UnsetEnv)?;
        if let Some(pos) =
            self.env_entries.as_slice().iter().position(|entry| entry.key.as_str() == key)
        {
            let _removed = self.env_entries.remove_shift(pos);
        }
        self.env_mutations = self.env_mutations.saturating_add(1);
        Ok(())
    }

    fn spawn_detached(&mut self, action: &DaemonSpawnAction<'_>) -> Result<u32, BootError> {
        self.take_injected_failure(BootOp::DaemonizeSpawn)?;
        let (plan, use_posix_spawn_setsid) = match *action {
            DaemonSpawnAction::AlreadyDaemonChild => {
                return Err(BootError::DriverFailed { op: BootOp::DaemonizeSpawn, errno: 22 });
            }
            DaemonSpawnAction::SpawnDetached { plan, use_posix_spawn_setsid } => {
                (plan, use_posix_spawn_setsid)
            }
        };
        let argv0 = fixed_str::<SIM_MAX_VAL_LEN>(plan.argv0)?;
        let chdir = match plan.chdir {
            Some(dir) => Some(fixed_str::<SIM_MAX_VAL_LEN>(dir)?),
            None => None,
        };
        let redirect_file = match plan.stdio {
            StdioMode::DevNull | StdioMode::Inherit => None,
            StdioMode::RedirectFile(path) => Some(fixed_str::<SIM_MAX_VAL_LEN>(path)?),
        };
        let marker_env = fixed_str::<SIM_MAX_KEY_LEN>(plan.marker_env)?;
        let child_pid = self.alloc_pid(BootOp::DaemonizeSpawn)?;
        let record = SimSpawnRecord {
            child_pid,
            argv0,
            chdir,
            redirect_file,
            marker_env,
            extra_arg_count: plan.extra_args.len(),
            use_posix_spawn_setsid,
        };
        match self.spawns.push(record) {
            Ok(()) => Ok(child_pid),
            Err(_full) => Err(BootError::CapacityExceeded { limit: SIM_MAX_SPAWNS }),
        }
    }

    fn fork_zygote(&mut self, plan: &ZygotePlan<'_>) -> Result<ZygoteRole, BootError> {
        self.take_injected_failure(BootOp::ForkZygote)?;
        let name = fixed_str::<SIM_MAX_KEY_LEN>(plan.name)?;
        let control_path = match plan.control_path {
            Some(path) => Some(fixed_str::<SIM_MAX_VAL_LEN>(path)?),
            None => None,
        };
        let child_pid = self.alloc_pid(BootOp::ForkZygote)?;
        let record = SimZygoteRecord { child_pid, name, control_path, setsid: plan.setsid };
        match self.zygotes.push(record) {
            Ok(()) => Ok(ZygoteRole::Parent { child_pid }),
            Err(_full) => Err(BootError::CapacityExceeded { limit: SIM_MAX_ZYGOTES }),
        }
    }
}

// Compile-time marker proofs: `RuntimeStarted` and `BootPhase` cross threads safely (`Send + Sync + Copy`).
const _: () = {
    const fn assert_thread_safe_copy<T: Copy + Send + Sync>() {}
    assert_thread_safe_copy::<RuntimeStarted>();
    assert_thread_safe_copy::<BootPhase>();
    assert_thread_safe_copy::<BootPlant>();
    assert_thread_safe_copy::<BootError>();
};

#[cfg(test)]
mod tests {
    use blaze_sim::{Broke, Config, Tape};

    use super::{
        Boot, BootError, BootMachine, BootOp, BootPhase, BootPlant, DAEMONIZED_MARKER_VALUE,
        DEFAULT_DAEMONIZED_MARKER_ENV, DaemonOpts, DaemonOutcome, DaemonPlan, DaemonSpawnAction,
        DaemonTransition, RuntimeStarted, SIM_MAX_ENV, SimBootDriver, StdioMode, ZygoteOpts,
        ZygoteRole,
    };

    #[expect(
        unsafe_code,
        reason = "unit tests acquire Boot for an isolated in-memory SimBootDriver that touches zero OS threads or process env"
    )]
    fn test_acquire_boot() -> Boot {
        // SAFETY: Every operation driven through the returned Boot in these unit tests uses an
        // isolated, deterministic `SimBootDriver` and performs zero OS environment mutations or
        // thread spawns.
        unsafe { Boot::acquire_before_threads() }
    }

    #[test]
    fn boot_linear_lifecycle_set_unset_plan_and_runtime_token() {
        let mut driver = SimBootDriver::new();
        let mut boot = test_acquire_boot();
        assert_eq!(boot.phase(), BootPhase::SingleThreaded);

        assert_eq!(boot.set_env(&mut driver, "BLAZE_LOG", "trace"), Ok(()));
        assert_eq!(driver.get_env("BLAZE_LOG"), Some("trace"));
        assert_eq!(boot.set_env(&mut driver, "BLAZE_LOG", "debug"), Ok(()));
        assert_eq!(driver.get_env("BLAZE_LOG"), Some("debug"));
        assert_eq!(boot.set_env(&mut driver, "EMPTY_OK", ""), Ok(()));
        assert_eq!(driver.get_env("EMPTY_OK"), Some(""));

        assert_eq!(boot.unset_env(&mut driver, "BLAZE_LOG"), Ok(()));
        assert_eq!(driver.get_env("BLAZE_LOG"), None);
        assert_eq!(driver.env_len(), 1);

        let extra = ["--daemon", "--foreground-off"];
        let opts = DaemonOpts {
            chdir: Some("/var/run/blaze"),
            stdio: StdioMode::RedirectFile("/var/log/blaze.log"),
            extra_args: &extra,
            ..DaemonOpts::STANDARD
        };
        let planned = boot.plan_daemonize(&opts, "/usr/local/bin/blaze", false);
        assert_eq!(
            planned,
            Ok(DaemonSpawnAction::SpawnDetached {
                plan: DaemonPlan {
                    argv0: "/usr/local/bin/blaze",
                    chdir: Some("/var/run/blaze"),
                    stdio: StdioMode::RedirectFile("/var/log/blaze.log"),
                    marker_env: DEFAULT_DAEMONIZED_MARKER_ENV,
                    marker_value: DAEMONIZED_MARKER_VALUE,
                    extra_args: &extra,
                    use_posix_spawn_setsid: true,
                },
                use_posix_spawn_setsid: true,
            })
        );

        let zygote_opts = ZygoteOpts {
            name: "compile-worker",
            control_path: Some("/tmp/blaze-zygote.sock"),
            setsid: true,
        };
        let forked = boot.fork_zygote(&mut driver, &zygote_opts);
        assert_eq!(forked, Ok(ZygoteRole::Parent { child_pid: 1000 }));
        assert_eq!(driver.zygotes().len(), 1);
        assert!(driver.zygotes()[0].setsid);

        let token: RuntimeStarted = boot.into_runtime_token();
        assert_eq!(token.phase(), BootPhase::RuntimeStarted);

        let second = test_acquire_boot();
        second.finish_boot();
    }

    #[test]
    fn boot_linear_daemonize_transitions_and_error_recovery() {
        let mut driver = SimBootDriver::new();

        // 1. Already-daemonized child retains its linear Boot handle.
        let child_boot = test_acquire_boot();
        let mut continued_as_child = false;
        match child_boot.daemonize(&mut driver, &DaemonOpts::STANDARD, "/bin/blaze", true) {
            Ok(DaemonTransition::ContinueAsChild(mut boot)) => {
                assert_eq!(boot.set_env(&mut driver, "CHILD_READY", "1"), Ok(()));
                let token = boot.into_runtime_token();
                assert_eq!(token.phase(), BootPhase::RuntimeStarted);
                continued_as_child = true;
            }
            Ok(DaemonTransition::SpawnedParent { .. }) => {}
            Err((boot, _err)) => {
                boot.finish_boot();
            }
        }
        assert!(continued_as_child, "already_daemonized child must retain linear Boot");
        assert_eq!(driver.spawns().len(), 0);

        // 2. Driver failure returns the linear Boot intact so nothing is leaked.
        driver.inject_failure(BootOp::DaemonizeSpawn, 12);
        let failing_boot = test_acquire_boot();
        let mut observed_err: Option<BootError> = None;
        match failing_boot.daemonize(&mut driver, &DaemonOpts::STANDARD, "/bin/blaze", false) {
            Err((boot, err)) => {
                observed_err = Some(err);
                boot.finish_boot();
            }
            Ok(DaemonTransition::ContinueAsChild(boot)) => {
                boot.finish_boot();
            }
            Ok(DaemonTransition::SpawnedParent { .. }) => {}
        }
        assert_eq!(observed_err, Some(BootError::DriverFailed { op: BootOp::DaemonizeSpawn, errno: 12 }));

        // 3. Successful parent detachment consumes Boot and records POSIX_SPAWN_SETSID.
        let parent_boot = test_acquire_boot();
        let mut spawned_pid: Option<u32> = None;
        match parent_boot.daemonize(&mut driver, &DaemonOpts::STANDARD, "/bin/blaze", false) {
            Ok(DaemonTransition::SpawnedParent { child_pid }) => {
                spawned_pid = Some(child_pid);
            }
            Ok(DaemonTransition::ContinueAsChild(boot)) => {
                boot.finish_boot();
            }
            Err((boot, _err)) => {
                boot.finish_boot();
            }
        }
        assert_eq!(spawned_pid, Some(1000));
        assert_eq!(driver.spawns().len(), 1);
        assert!(driver.spawns()[0].use_posix_spawn_setsid);
        assert_eq!(driver.spawns()[0].argv0.as_str(), "/bin/blaze");
    }

    #[test]
    fn daemon_opts_and_env_validation() {
        let mut machine = BootMachine::new();
        let mut driver = SimBootDriver::new();

        // Env key and value rejections.
        assert_eq!(machine.set_env(&mut driver, "", "v"), Err(BootError::EmptyEnvKey));
        assert_eq!(machine.set_env(&mut driver, "A=B", "v"), Err(BootError::EqualsInEnvKey));
        assert_eq!(machine.set_env(&mut driver, "BAD\0KEY", "v"), Err(BootError::NulInEnvKey));
        assert_eq!(machine.set_env(&mut driver, "GOOD", "bad\0val"), Err(BootError::NulInEnvValue));
        assert_eq!(machine.unset_env(&mut driver, ""), Err(BootError::EmptyEnvKey));
        assert_eq!(machine.unset_env(&mut driver, "A=B"), Err(BootError::EqualsInEnvKey));
        assert_eq!(machine.unset_env(&mut driver, "A\0B"), Err(BootError::NulInEnvKey));
        assert_eq!(driver.env_mutation_count(), 0);

        // DaemonOpts rejections: empty argv0, NUL in argv0, NUL/empty chdir, bad marker, bad stdio, bad extra args.
        assert_eq!(
            machine.plan_daemonize_spawn(&DaemonOpts::STANDARD, "", false),
            Err(BootError::EmptyArgv0)
        );
        assert_eq!(
            machine.plan_daemonize_spawn(&DaemonOpts::STANDARD, "/bin/bl\0aze", false),
            Err(BootError::NulInArgv0)
        );
        let empty_chdir = DaemonOpts { chdir: Some(""), ..DaemonOpts::STANDARD };
        assert_eq!(
            machine.plan_daemonize_spawn(&empty_chdir, "/bin/blaze", false),
            Err(BootError::EmptyChdir)
        );
        let nul_chdir = DaemonOpts { chdir: Some("/tmp/bad\0dir"), ..DaemonOpts::STANDARD };
        assert_eq!(
            machine.plan_daemonize_spawn(&nul_chdir, "/bin/blaze", false),
            Err(BootError::NulInChdir)
        );
        let eq_marker = DaemonOpts { daemonized_marker_env: "BAD=KEY", ..DaemonOpts::STANDARD };
        assert_eq!(
            machine.plan_daemonize_spawn(&eq_marker, "/bin/blaze", false),
            Err(BootError::EqualsInEnvKey)
        );
        let nul_marker = DaemonOpts { daemonized_marker_env: "BAD\0KEY", ..DaemonOpts::STANDARD };
        assert_eq!(
            machine.plan_daemonize_spawn(&nul_marker, "/bin/blaze", false),
            Err(BootError::NulInEnvKey)
        );
        let empty_redirect =
            DaemonOpts { stdio: StdioMode::RedirectFile(""), ..DaemonOpts::STANDARD };
        assert_eq!(
            machine.plan_daemonize_spawn(&empty_redirect, "/bin/blaze", false),
            Err(BootError::EmptyRedirectPath)
        );
        let nul_redirect =
            DaemonOpts { stdio: StdioMode::RedirectFile("/tmp/a\0.log"), ..DaemonOpts::STANDARD };
        assert_eq!(
            machine.plan_daemonize_spawn(&nul_redirect, "/bin/blaze", false),
            Err(BootError::NulInRedirectPath)
        );
        let bad_args = ["--ok", "bad\0arg"];
        let with_bad_args = DaemonOpts { extra_args: &bad_args, ..DaemonOpts::STANDARD };
        assert_eq!(
            machine.plan_daemonize_spawn(&with_bad_args, "/bin/blaze", false),
            Err(BootError::NulInExtraArg { index: 1 })
        );

        // Already-daemonized child short-circuits even without argv0.
        assert_eq!(
            machine.plan_daemonize_spawn(&DaemonOpts::STANDARD, "", true),
            Ok(DaemonSpawnAction::AlreadyDaemonChild)
        );

        // Zygote validation.
        assert_eq!(
            machine.plan_fork_zygote(&ZygoteOpts { name: "", control_path: None, setsid: true }),
            Err(BootError::EmptyZygoteName)
        );
        assert_eq!(
            machine.plan_fork_zygote(&ZygoteOpts {
                name: "z\0",
                control_path: None,
                setsid: true,
            }),
            Err(BootError::NulInZygoteName)
        );
        assert_eq!(
            machine.plan_fork_zygote(&ZygoteOpts {
                name: "z",
                control_path: Some(""),
                setsid: true,
            }),
            Err(BootError::EmptyZygoteControlPath)
        );
        assert_eq!(
            machine.plan_fork_zygote(&ZygoteOpts {
                name: "z",
                control_path: Some("/tmp/\0z"),
                setsid: true,
            }),
            Err(BootError::NulInZygoteControlPath)
        );

        // RuntimeStarted permanently rejects all single-threaded boot ops (zero fallback).
        assert_eq!(machine.start_runtime().map(RuntimeStarted::phase), Ok(BootPhase::RuntimeStarted));
        assert_eq!(
            machine.set_env(&mut driver, "AFTER", "1"),
            Err(BootError::AlreadyMultiThreaded)
        );
        assert_eq!(machine.unset_env(&mut driver, "AFTER"), Err(BootError::AlreadyMultiThreaded));
        assert_eq!(
            machine.plan_daemonize_spawn(&DaemonOpts::STANDARD, "/bin/blaze", false),
            Err(BootError::AlreadyMultiThreaded)
        );
        assert_eq!(
            machine.plan_fork_zygote(&ZygoteOpts { name: "z", control_path: None, setsid: true }),
            Err(BootError::AlreadyMultiThreaded)
        );
        assert_eq!(machine.start_runtime(), Err(BootError::AlreadyMultiThreaded));

        // DaemonSpawned permanently rejects subsequent boot ops.
        let mut daemon_machine = BootMachine::new();
        assert_eq!(
            daemon_machine.daemonize_spawn(&mut driver, &DaemonOpts::STANDARD, "/bin/blaze", false),
            Ok(DaemonOutcome::SpawnedParentShouldExit { child_pid: 1000 })
        );
        assert_eq!(daemon_machine.phase(), BootPhase::DaemonSpawned);
        assert_eq!(
            daemon_machine.set_env(&mut driver, "LATE", "1"),
            Err(BootError::DaemonAlreadySpawned)
        );
        assert_eq!(daemon_machine.start_runtime(), Err(BootError::DaemonAlreadySpawned));
    }

    #[test]
    fn sim_driver_enforces_bounded_capacity() {
        let mut machine = BootMachine::new();
        let mut driver = SimBootDriver::new();
        let keys = [
            "K00", "K01", "K02", "K03", "K04", "K05", "K06", "K07", "K08", "K09", "K10", "K11",
            "K12", "K13", "K14", "K15",
        ];
        for key in keys {
            assert_eq!(machine.set_env(&mut driver, key, "v"), Ok(()));
        }
        assert_eq!(driver.env_len(), SIM_MAX_ENV);
        assert_eq!(
            machine.set_env(&mut driver, "K16_OVER", "v"),
            Err(BootError::CapacityExceeded { limit: SIM_MAX_ENV })
        );
    }

    const SIM_VALID_KEYS: &[&str] =
        &["BLAZE_LOG", "BLAZE_HOME", "TMPDIR", "LANG", "LC_ALL", "BLAZE_THREADS"];
    const SIM_VALID_VALS: &[&str] = &["", "1", "trace", "/var/tmp/blaze", "C.UTF-8"];
    const SIM_INVALID_KEYS: &[&str] = &["", "A=B", "BAD\0KEY"];
    const SIM_ARGV0: &[&str] = &["/usr/local/bin/blaze", "/opt/blaze/bin/blazed"];
    const SIM_CHDIRS: &[Option<&str>] = &[None, Some("/"), Some("/var/run/blaze")];
    const SIM_STDIOS: &[StdioMode<'static>] =
        &[StdioMode::DevNull, StdioMode::Inherit, StdioMode::RedirectFile("/var/log/blaze.log")];

    #[derive(Clone, Copy)]
    enum SimOp {
        SetEnv,
        UnsetEnv,
        PlanDaemonize,
        DaemonizeSpawn,
        PlanForkZygote,
        StartRuntime,
    }

    const SIM_OPS: &[SimOp] = &[
        SimOp::SetEnv,
        SimOp::UnsetEnv,
        SimOp::PlanDaemonize,
        SimOp::DaemonizeSpawn,
        SimOp::PlanForkZygote,
        SimOp::StartRuntime,
    ];

    fn run_boot_machine_sim(tape: &Tape, plant: BootPlant) -> Result<(), Broke> {
        let mut machine = BootMachine::with_plant(plant);
        let mut driver = SimBootDriver::new();
        let mut expected_phase = BootPhase::SingleThreaded;
        let mut env_mutations_at_runtime: Option<u32> = None;

        let steps = tape.int_in(6usize..=24, "steps");
        for _ in 0..steps {
            let op = SIM_OPS[tape.index(SIM_OPS.len(), "op")];
            match op {
                SimOp::SetEnv => {
                    let invalid = tape.coin("invalid_key");
                    let key = if invalid {
                        SIM_INVALID_KEYS[tape.index(SIM_INVALID_KEYS.len(), "bad_key")]
                    } else {
                        SIM_VALID_KEYS[tape.index(SIM_VALID_KEYS.len(), "good_key")]
                    };
                    let val = SIM_VALID_VALS[tape.index(SIM_VALID_VALS.len(), "val")];
                    let res = machine.set_env(&mut driver, key, val);
                    match expected_phase {
                        BootPhase::SingleThreaded => {
                            if invalid {
                                if res.is_ok() {
                                    return Err(Broke::Oracle(
                                        "invalid env key was accepted in SingleThreaded".into(),
                                    ));
                                }
                            } else if res != Ok(()) {
                                return Err(Broke::Oracle(
                                    "valid set_env failed in SingleThreaded".into(),
                                ));
                            } else if driver.get_env(key) != Some(val) {
                                return Err(Broke::Oracle(
                                    "driver did not persist set_env value".into(),
                                ));
                            }
                        }
                        BootPhase::RuntimeStarted => {
                            if res != Err(BootError::AlreadyMultiThreaded) {
                                return Err(Broke::Oracle(
                                    "env mutation allowed after runtime started".into(),
                                ));
                            }
                            if let Some(frozen) = env_mutations_at_runtime {
                                if driver.env_mutation_count() != frozen {
                                    return Err(Broke::Oracle(
                                        "env mutation allowed after runtime started".into(),
                                    ));
                                }
                            }
                        }
                        BootPhase::DaemonSpawned => {
                            if res != Err(BootError::DaemonAlreadySpawned) {
                                return Err(Broke::Oracle(
                                    "set_env did not fail with DaemonAlreadySpawned".into(),
                                ));
                            }
                        }
                    }
                }
                SimOp::UnsetEnv => {
                    let key = SIM_VALID_KEYS[tape.index(SIM_VALID_KEYS.len(), "unset_key")];
                    let res = machine.unset_env(&mut driver, key);
                    match expected_phase {
                        BootPhase::SingleThreaded => {
                            if res != Ok(()) {
                                return Err(Broke::Oracle(
                                    "valid unset_env failed in SingleThreaded".into(),
                                ));
                            }
                            if driver.get_env(key).is_some() {
                                return Err(Broke::Oracle(
                                    "driver retained key after unset_env".into(),
                                ));
                            }
                        }
                        BootPhase::RuntimeStarted => {
                            if res != Err(BootError::AlreadyMultiThreaded) {
                                return Err(Broke::Oracle(
                                    "env mutation allowed after runtime started".into(),
                                ));
                            }
                            if let Some(frozen) = env_mutations_at_runtime {
                                if driver.env_mutation_count() != frozen {
                                    return Err(Broke::Oracle(
                                        "env mutation allowed after runtime started".into(),
                                    ));
                                }
                            }
                        }
                        BootPhase::DaemonSpawned => {
                            if res != Err(BootError::DaemonAlreadySpawned) {
                                return Err(Broke::Oracle(
                                    "unset_env did not fail with DaemonAlreadySpawned".into(),
                                ));
                            }
                        }
                    }
                }
                SimOp::PlanDaemonize => {
                    let already = tape.coin("already_daemonized");
                    let setsid = tape.coin("setsid");
                    let opts = DaemonOpts {
                        chdir: SIM_CHDIRS[tape.index(SIM_CHDIRS.len(), "chdir")],
                        stdio: SIM_STDIOS[tape.index(SIM_STDIOS.len(), "stdio")],
                        setsid,
                        ..DaemonOpts::STANDARD
                    };
                    let argv0 = SIM_ARGV0[tape.index(SIM_ARGV0.len(), "argv0")];
                    let res = machine.plan_daemonize_spawn(&opts, argv0, already);
                    match expected_phase {
                        BootPhase::SingleThreaded => match res {
                            Ok(DaemonSpawnAction::AlreadyDaemonChild) => {
                                if !already {
                                    return Err(Broke::Oracle(
                                        "returned AlreadyDaemonChild when already_daemonized=false"
                                            .into(),
                                    ));
                                }
                            }
                            Ok(DaemonSpawnAction::SpawnDetached {
                                plan,
                                use_posix_spawn_setsid,
                            }) => {
                                if already {
                                    return Err(Broke::Oracle(
                                        "spawned detached child when already_daemonized=true"
                                            .into(),
                                    ));
                                }
                                if setsid && (!use_posix_spawn_setsid || !plan.use_posix_spawn_setsid)
                                {
                                    return Err(Broke::Oracle(
                                        "POSIX_SPAWN_SETSID flag dropped".into(),
                                    ));
                                }
                                if !setsid
                                    && (use_posix_spawn_setsid || plan.use_posix_spawn_setsid)
                                {
                                    return Err(Broke::Oracle(
                                        "POSIX_SPAWN_SETSID unexpectedly enabled".into(),
                                    ));
                                }
                            }
                            Err(_) => {
                                return Err(Broke::Oracle(
                                    "valid plan_daemonize_spawn failed in SingleThreaded".into(),
                                ));
                            }
                        },
                        BootPhase::RuntimeStarted => {
                            if res != Err(BootError::AlreadyMultiThreaded) {
                                return Err(Broke::Oracle(
                                    "plan_daemonize_spawn allowed after RuntimeStarted".into(),
                                ));
                            }
                        }
                        BootPhase::DaemonSpawned => {
                            if res != Err(BootError::DaemonAlreadySpawned) {
                                return Err(Broke::Oracle(
                                    "plan_daemonize_spawn allowed after DaemonSpawned".into(),
                                ));
                            }
                        }
                    }
                }
                SimOp::DaemonizeSpawn => {
                    let already = tape.coin("spawn_already");
                    let opts = DaemonOpts {
                        chdir: SIM_CHDIRS[tape.index(SIM_CHDIRS.len(), "spawn_chdir")],
                        stdio: SIM_STDIOS[tape.index(SIM_STDIOS.len(), "spawn_stdio")],
                        setsid: true,
                        ..DaemonOpts::STANDARD
                    };
                    let argv0 = SIM_ARGV0[tape.index(SIM_ARGV0.len(), "spawn_argv0")];
                    let res = machine.daemonize_spawn(&mut driver, &opts, argv0, already);
                    match expected_phase {
                        BootPhase::SingleThreaded => match res {
                            Ok(DaemonOutcome::ContinueAsChild) => {
                                if !already {
                                    return Err(Broke::Oracle(
                                        "continued as child when already_daemonized=false".into(),
                                    ));
                                }
                            }
                            Ok(DaemonOutcome::SpawnedParentShouldExit { child_pid }) => {
                                if already {
                                    return Err(Broke::Oracle(
                                        "spawned child when already_daemonized=true".into(),
                                    ));
                                }
                                expected_phase = BootPhase::DaemonSpawned;
                                match driver.spawns().last() {
                                    Some(rec) => {
                                        if rec.child_pid != child_pid {
                                            return Err(Broke::Oracle(
                                                "spawn record pid mismatch".into(),
                                            ));
                                        }
                                        if !rec.use_posix_spawn_setsid {
                                            return Err(Broke::Oracle(
                                                "POSIX_SPAWN_SETSID flag dropped".into(),
                                            ));
                                        }
                                    }
                                    None => {
                                        return Err(Broke::Oracle(
                                            "driver missed daemon spawn record".into(),
                                        ));
                                    }
                                }
                            }
                            Err(_) => {
                                return Err(Broke::Oracle(
                                    "valid daemonize_spawn failed in SingleThreaded".into(),
                                ));
                            }
                        },
                        BootPhase::RuntimeStarted => {
                            if res != Err(BootError::AlreadyMultiThreaded) {
                                return Err(Broke::Oracle(
                                    "daemonize_spawn allowed after RuntimeStarted".into(),
                                ));
                            }
                        }
                        BootPhase::DaemonSpawned => {
                            if res != Err(BootError::DaemonAlreadySpawned) {
                                return Err(Broke::Oracle(
                                    "daemonize_spawn allowed twice".into(),
                                ));
                            }
                        }
                    }
                }
                SimOp::PlanForkZygote => {
                    let opts = ZygoteOpts { name: "zygote", control_path: None, setsid: true };
                    let res = machine.plan_fork_zygote(&opts);
                    match expected_phase {
                        BootPhase::SingleThreaded => match res {
                            Ok(plan) => {
                                if !plan.setsid {
                                    return Err(Broke::Oracle(
                                        "POSIX_SPAWN_SETSID flag dropped".into(),
                                    ));
                                }
                            }
                            Err(_) => {
                                return Err(Broke::Oracle(
                                    "valid plan_fork_zygote failed in SingleThreaded".into(),
                                ));
                            }
                        },
                        BootPhase::RuntimeStarted => {
                            if res != Err(BootError::AlreadyMultiThreaded) {
                                return Err(Broke::Oracle(
                                    "plan_fork_zygote allowed after RuntimeStarted".into(),
                                ));
                            }
                        }
                        BootPhase::DaemonSpawned => {
                            if res != Err(BootError::DaemonAlreadySpawned) {
                                return Err(Broke::Oracle(
                                    "plan_fork_zygote allowed after DaemonSpawned".into(),
                                ));
                            }
                        }
                    }
                }
                SimOp::StartRuntime => {
                    let res = machine.start_runtime();
                    match expected_phase {
                        BootPhase::SingleThreaded => {
                            if res.is_err() {
                                return Err(Broke::Oracle(
                                    "start_runtime failed from SingleThreaded".into(),
                                ));
                            }
                            expected_phase = BootPhase::RuntimeStarted;
                            env_mutations_at_runtime = Some(driver.env_mutation_count());
                        }
                        BootPhase::RuntimeStarted => {
                            if res != Err(BootError::AlreadyMultiThreaded) {
                                return Err(Broke::Oracle(
                                    "second start_runtime did not fail with AlreadyMultiThreaded"
                                        .into(),
                                ));
                            }
                        }
                        BootPhase::DaemonSpawned => {
                            if res != Err(BootError::DaemonAlreadySpawned) {
                                return Err(Broke::Oracle(
                                    "start_runtime allowed after DaemonSpawned".into(),
                                ));
                            }
                        }
                    }
                }
            }

            if machine.phase() != expected_phase {
                return Err(Broke::Oracle("BootMachine phase diverged from oracle".into()));
            }
        }
        Ok(())
    }

    #[test]
    fn sim_boot_machine_clean_invariants() {
        blaze_sim::check(Config::cases(256), |tape| run_boot_machine_sim(tape, BootPlant::None));
    }

    #[test]
    fn sim_boot_machine_control_catches_allow_env_after_runtime() {
        blaze_sim::control(
            Config::cases(128),
            BootPlant::None,
            BootPlant::AllowEnvAfterRuntime,
            "env mutation allowed after runtime started",
            run_boot_machine_sim,
        );
    }

    #[test]
    fn sim_boot_machine_control_catches_skip_setsid_flag() {
        blaze_sim::control(
            Config::cases(128),
            BootPlant::None,
            BootPlant::SkipSetsidFlag,
            "POSIX_SPAWN_SETSID flag dropped",
            run_boot_machine_sim,
        );
    }
}
