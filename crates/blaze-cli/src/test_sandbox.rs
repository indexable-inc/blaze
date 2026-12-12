//! Linux test sandbox planning and validation (`test.md`, piece 9): validates every path and
//! native-image identifier before starting `blaze-launcher` via `bstd::procs::Spawner::start_served_test`,
//! and emits the exact launcher environment variables consumed by `blaze-launcher` when it enters
//! `blaze_sys::linux::confine::enter_test_sandbox` (user/net/ipc/mount namespaces, read-only `/`,
//! masked `/run` + `/var/tmp` + `/dev/shm` + `/tmp`, writable short `$TMPDIR` mount, capability
//! drop, `RLIMIT_CORE = 0`, Landlock ABI >= 6 with signal & abstract Unix socket scoping, and
//! seccomp-bpf `build_test`).
//!
//! Preserves the fd-3 served code protocol (`BLAZE_LAUNCH_FD=3`), checked read tracking
//! (`BLAZE_LAUNCH_STORE`, `BLAZE_LAUNCH_WORKSPACE`), and the launcher-owned fd-4 unwind channel
//! (`BLAZE_LAUNCH_UNWOUND_FILE=fd:4` synchronized with `TestSandbox::unwound_channel`).

#![cfg_attr(
    not(any(target_os = "linux", test)),
    allow(dead_code, reason = "Linux test sandbox planner: wired in test_drive.rs on Linux and tested on all hosts")
)]

use core::alloc::Allocator;

use blaze_own::Vec;
use bstd::mem::Frame;

use super::OneError;

/// Maximum byte length of a NUL-excluded path handed to `blaze_sys::linux::confine::enter_test_sandbox`
/// (which copies paths into a 4096-byte NUL-terminated buffer).
pub(crate) const MAX_PATH_BYTES: usize = 4095;

/// Minimum Linux Landlock ABI required by `blaze_sys::linux::confine::enter_test_sandbox`
/// (ABI 6 adds `LANDLOCK_SCOPE_SIGNAL | LANDLOCK_SCOPE_ABSTRACT_UNIX_SOCKET`).
pub(crate) const LEAST_TEST_ABI: u32 = 6;

#[cfg(target_os = "linux")]
const _: () = assert!(LEAST_TEST_ABI == blaze_sys::linux::confine::LEAST_TEST_ABI);

/// Environment value telling `blaze-launcher` to report uncaught Rust panics over inherited
/// descriptor 4 (`bstd::procs::UNWOUND_FD`) instead of a filesystem marker.
pub(crate) const UNWOUND_FD_ENV: &str = "fd:4";

#[cfg(target_os = "linux")]
const _: () = assert!(bstd::procs::UNWOUND_FD == 4);

/// Environment variable naming the test's isolated writable `$TMPDIR` for `enter_test_sandbox`.
pub(crate) const VAR_SANDBOX_TEMP: &str = "BLAZE_LAUNCH_SANDBOX_TEMP";
/// Environment variable naming the per-row read-only `CARGO_BIN_EXE_*` stubs directory.
pub(crate) const VAR_BINS_DIR: &str = "BLAZE_LAUNCH_BINS_DIR";
/// Environment variable naming the `CARGO_BIN_EXE_*` host code-server socket directory.
pub(crate) const VAR_BINS_SOCK_DIR: &str = "BLAZE_LAUNCH_BINS_SOCK_DIR";
/// Read-only helper image directory, separate from the served code records.
pub(crate) const VAR_BINS_EXTENT_DIR: &str = "BLAZE_LAUNCH_BINS_EXTENT_DIR";
/// Environment variable naming the launcher unwind sink (`fd:4` on Linux for harnessed tests).
pub(crate) const VAR_UNWOUND_FILE: &str = "BLAZE_LAUNCH_UNWOUND_FILE";

/// Raw inputs handed to [`LinuxSandboxPlan::prepare`].
#[derive(Clone, Copy, Debug)]
pub(crate) struct LinuxSandboxInputs<'a> {
    pub(crate) temp: &'a str,
    pub(crate) store: &'a str,
    pub(crate) launcher: &'a str,
    pub(crate) cwd: &'a str,
    pub(crate) bins_dir: Option<&'a str>,
    pub(crate) bins_sock_dir: Option<&'a str>,
    pub(crate) bins_extent_dir: Option<&'a str>,
    pub(crate) native_hex: Option<&'a str>,
    pub(crate) harnessed: bool,
}

/// Validated proof of one Linux test launch's sandbox configuration (`verify-once`, rule 74).
///
/// Built only by [`LinuxSandboxPlan::prepare`], guaranteeing every path (`temp`, `store`,
/// `launcher`, `cwd`, optional helper stub, socket and extent directories, optional `native_hex`) satisfies
/// `enter_test_sandbox`'s absolute/NUL-free/length invariants and that
/// `BLAZE_LAUNCH_UNWOUND_FILE=fd:4` stays synchronized with `TestSandbox::unwound_channel`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct LinuxSandboxPlan<'a> {
    temp: &'a str,
    bins_dir: Option<&'a str>,
    bins_sock_dir: Option<&'a str>,
    bins_extent_dir: Option<&'a str>,
    harnessed: bool,
}

fn validate_abs_path(field: &str, value: &str, frame: &Frame) -> Result<(), OneError> {
    if !value.starts_with('/') {
        let text = bstd::mem::format_in!(frame, "Linux test sandbox `{field}` path is not absolute: `{value}`");
        return Err(OneError::Profile { why: text.as_str().into() });
    }
    if value.as_bytes().contains(&0) {
        let text = bstd::mem::format_in!(frame, "Linux test sandbox `{field}` path holds a NUL byte");
        return Err(OneError::Profile { why: text.as_str().into() });
    }
    if value.len() > MAX_PATH_BYTES {
        let text = bstd::mem::format_in!(
            frame,
            "Linux test sandbox `{field}` path is {} bytes (over {MAX_PATH_BYTES})",
            value.len()
        );
        return Err(OneError::Profile { why: text.as_str().into() });
    }
    Ok(())
}

impl<'a> LinuxSandboxPlan<'a> {
    /// Validates every path and native-image identifier for one Linux test child before spawn.
    pub(crate) fn prepare(inputs: LinuxSandboxInputs<'a>, frame: &Frame) -> Result<LinuxSandboxPlan<'a>, OneError> {
        validate_abs_path("temp", inputs.temp, frame)?;
        validate_abs_path("store", inputs.store, frame)?;
        validate_abs_path("launcher", inputs.launcher, frame)?;
        validate_abs_path("cwd", inputs.cwd, frame)?;
        if let Some(dir) = inputs.bins_dir {
            validate_abs_path("bins_dir", dir, frame)?;
        }
        if let Some(sock_dir) = inputs.bins_sock_dir {
            validate_abs_path("bins_sock_dir", sock_dir, frame)?;
        }
        if let Some(dir) = inputs.bins_extent_dir {
            validate_abs_path("bins_extent_dir", dir, frame)?;
        }
        if inputs.bins_dir.is_some() != inputs.bins_extent_dir.is_some()
            || inputs.bins_dir.is_some() != inputs.bins_sock_dir.is_some()
        {
            return Err(OneError::Profile { why: "Linux test helpers require stub, socket and extent directories together".into() });
        }
        if let Some(hex) = inputs.native_hex {
            if hex.is_empty() || !hex.bytes().all(|byte| byte.is_ascii_hexdigit()) {
                let text = bstd::mem::format_in!(
                    frame,
                    "Linux test sandbox native image name is no hex string: `{hex}`"
                );
                return Err(OneError::Profile { why: text.as_str().into() });
            }
            let image_len = inputs
                .store
                .len()
                .checked_add(1)
                .and_then(|n| n.checked_add(hex.len()))
                .unwrap_or(usize::MAX);
            if image_len > MAX_PATH_BYTES {
                let text = bstd::mem::format_in!(
                    frame,
                    "Linux test sandbox native image path is {image_len} bytes (over {MAX_PATH_BYTES})"
                );
                return Err(OneError::Profile { why: text.as_str().into() });
            }
        }
        Ok(LinuxSandboxPlan {
            temp: inputs.temp,
            bins_dir: inputs.bins_dir,
            bins_sock_dir: inputs.bins_sock_dir,
            bins_extent_dir: inputs.bins_extent_dir,
            harnessed: inputs.harnessed,
        })
    }

    /// Appends the Linux test-sandbox environment variables read by `blaze-launcher` before it
    /// enters `blaze_sys::linux::confine::enter_test_sandbox`.
    pub(crate) fn push_env<A: Allocator>(&self, out: &mut Vec<(&'a str, &'a str), A>) {
        out.push((VAR_SANDBOX_TEMP, self.temp));
        if let Some(dir) = self.bins_dir {
            out.push((VAR_BINS_DIR, dir));
        }
        if let Some(sock_dir) = self.bins_sock_dir {
            out.push((VAR_BINS_SOCK_DIR, sock_dir));
        }
        if let Some(dir) = self.bins_extent_dir {
            out.push((VAR_BINS_EXTENT_DIR, dir));
        }
        if self.harnessed {
            out.push((VAR_UNWOUND_FILE, UNWOUND_FD_ENV));
        }
    }

    /// Builds the `bstd::procs::TestSandbox` configuration paired with [`Self::push_env`] so
    /// `UNWOUND_FD` (`fd:4`) is always attached iff `BLAZE_LAUNCH_UNWOUND_FILE=fd:4` was emitted.
    #[cfg(target_os = "linux")]
    pub(crate) const fn bstd_sandbox(&self) -> bstd::procs::TestSandbox<'a> {
        bstd::procs::TestSandbox { temp: self.temp, unwound_channel: self.harnessed }
    }

    /// Number of read-only subtrees (`store`, `cwd`, optional `bins_dir`, optional
    /// `bins_sock_dir`, `bins_extent_dir`) preserved across the masked `/tmp` mount (capped at 6
    /// inside `blaze_sys::linux::confine::enter_test_sandbox`).
    #[cfg(test)]
    pub(crate) const fn keep_ro_count(&self) -> usize {
        let mut count = 2usize;
        if self.bins_dir.is_some() {
            count += 1;
        }
        if self.bins_sock_dir.is_some() {
            count += 1;
        }
        if self.bins_extent_dir.is_some() {
            count += 1;
        }
        count
    }

    /// Validated test temporary directory path.
    #[cfg(test)]
    pub(crate) const fn temp(&self) -> &'a str {
        self.temp
    }

    /// Whether the test uses blaze's harness (and therefore inherits the fd-4 unwind channel).
    #[cfg(test)]
    pub(crate) const fn harnessed(&self) -> bool {
        self.harnessed
    }
}

/// Checks whether a probed Linux Landlock ABI satisfies `enter_test_sandbox`'s floor
/// ([`LEAST_TEST_ABI`], ABI 6: signal & abstract Unix socket scoping).
#[cfg(test)]
pub(crate) fn check_landlock_abi(abi: u32, frame: &Frame) -> Result<(), OneError> {
    if abi < LEAST_TEST_ABI {
        let text = bstd::mem::format_in!(
            frame,
            "this kernel's Landlock ABI {abi} is older than ABI {LEAST_TEST_ABI} (signal and abstract Unix socket scoping required for Linux test confinement)"
        );
        return Err(OneError::Profile { why: text.as_str().into() });
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_own::String;

    const MOCK_STORE: &str = "/home/user/mock-store";

    fn base_inputs<'a>() -> LinuxSandboxInputs<'a> {
        LinuxSandboxInputs {
            temp: "/home/user/.blaze/test/tmp/suite/0",
            store: MOCK_STORE,
            launcher: "/home/user/.blaze/bin/blaze-launcher",
            cwd: "/workspace/crates/demo",
            bins_dir: None,
            bins_sock_dir: None,
            bins_extent_dir: None,
            native_hex: None,
            harnessed: true,
        }
    }

    fn expect_ok<'a>(res: Result<LinuxSandboxPlan<'a>, OneError>) -> LinuxSandboxPlan<'a> {
        match res {
            Ok(plan) => plan,
            Err(err) => panic!("expected valid Linux sandbox plan, got: {err}"),
        }
    }

    fn expect_profile_err<T: core::fmt::Debug>(res: Result<T, OneError>) -> Box<str> {
        match res {
            Ok(ok) => panic!("expected OneError::Profile, got Ok({ok:?})"),
            Err(OneError::Profile { why }) => why,
            Err(other) => panic!("expected OneError::Profile, got: {other}"),
        }
    }

    #[test]
    fn valid_plan_emits_sandbox_env_and_preserves_fd3_protocol() {
        let frame = Frame::new(bstd::mem::Tag::Other).expect("test frame");
        let plan = expect_ok(LinuxSandboxPlan::prepare(
            LinuxSandboxInputs {
                bins_dir: Some("/tmp/blaze-bins/row-0"),
                bins_sock_dir: Some("/tmp/blaze-bins/sock"),
                bins_extent_dir: Some("/tmp/home/.blaze/store/extents"),
                native_hex: Some("0123456789abcdef"),
                ..base_inputs()
            },
            &frame,
        ));

        assert_eq!(plan.temp(), "/home/user/.blaze/test/tmp/suite/0");
        assert!(plan.harnessed());
        assert_eq!(plan.keep_ro_count(), 5);

        let mut env: Vec<(&str, &str), &Frame> = Vec::new_in(&frame);
        env.push(("BLAZE_LAUNCH_FD", "3"));
        env.push(("BLAZE_LAUNCH_STORE", MOCK_STORE));
        env.push(("BLAZE_LAUNCH_WORKSPACE", "/workspace"));
        plan.push_env(&mut env);

        assert!(env.iter().any(|&(k, v)| k == "BLAZE_LAUNCH_FD" && v == "3"));
        assert!(env.iter().any(|&(k, v)| k == "BLAZE_LAUNCH_STORE" && v == MOCK_STORE));
        assert!(env.iter().any(|&(k, v)| k == "BLAZE_LAUNCH_WORKSPACE" && v == "/workspace"));
        assert!(env.iter().any(|&(k, v)| k == VAR_SANDBOX_TEMP && v == plan.temp()));
        assert!(env.iter().any(|&(k, v)| k == VAR_BINS_DIR && v == "/tmp/blaze-bins/row-0"));
        assert!(env.iter().any(|&(k, v)| k == VAR_BINS_SOCK_DIR && v == "/tmp/blaze-bins/sock"));
        assert!(env.iter().any(|&(k, v)| k == VAR_BINS_EXTENT_DIR && v == "/tmp/home/.blaze/store/extents"));
        assert!(env.iter().any(|&(k, v)| k == VAR_UNWOUND_FILE && v == UNWOUND_FD_ENV));

        // Unharnessed tests omit the fd-4 unwind env var and keep `keep_ro_count` at 2 without bins.
        let unharnessed = expect_ok(LinuxSandboxPlan::prepare(
            LinuxSandboxInputs { harnessed: false, ..base_inputs() },
            &frame,
        ));
        assert_eq!(unharnessed.keep_ro_count(), 2);
        let mut env2: Vec<(&str, &str), &Frame> = Vec::new_in(&frame);
        unharnessed.push_env(&mut env2);
        assert!(env2.iter().any(|&(k, v)| k == VAR_SANDBOX_TEMP && v == unharnessed.temp()));
        assert!(!env2.iter().any(|&(k, _)| k == VAR_UNWOUND_FILE));
        assert!(!env2.iter().any(|&(k, _)| k == VAR_BINS_DIR));
        assert!(!env2.iter().any(|&(k, _)| k == VAR_BINS_SOCK_DIR));
        assert!(!env2.iter().any(|&(k, _)| k == VAR_BINS_EXTENT_DIR));
    }

    #[test]
    fn relative_nul_and_oversized_paths_are_refused_by_name() {
        let frame = Frame::new(bstd::mem::Tag::Other).expect("test frame");

        // Relative paths refused for every path field.
        let msg = expect_profile_err(LinuxSandboxPlan::prepare(LinuxSandboxInputs { temp: "tmp/0", ..base_inputs() }, &frame));
        assert!(msg.contains("`temp`") && msg.contains("not absolute"), "{msg}");

        let msg = expect_profile_err(LinuxSandboxPlan::prepare(LinuxSandboxInputs { store: "store", ..base_inputs() }, &frame));
        assert!(msg.contains("`store`") && msg.contains("not absolute"), "{msg}");

        let msg = expect_profile_err(LinuxSandboxPlan::prepare(LinuxSandboxInputs { launcher: "blaze-launcher", ..base_inputs() }, &frame));
        assert!(msg.contains("`launcher`") && msg.contains("not absolute"), "{msg}");

        let msg = expect_profile_err(LinuxSandboxPlan::prepare(LinuxSandboxInputs { cwd: "crates/demo", ..base_inputs() }, &frame));
        assert!(msg.contains("`cwd`") && msg.contains("not absolute"), "{msg}");

        let msg = expect_profile_err(LinuxSandboxPlan::prepare(LinuxSandboxInputs { bins_dir: Some("rel/bins"), ..base_inputs() }, &frame));
        assert!(msg.contains("`bins_dir`") && msg.contains("not absolute"), "{msg}");

        let msg = expect_profile_err(LinuxSandboxPlan::prepare(LinuxSandboxInputs { bins_sock_dir: Some("rel/sock"), ..base_inputs() }, &frame));
        assert!(msg.contains("`bins_sock_dir`") && msg.contains("not absolute"), "{msg}");

        let msg = expect_profile_err(LinuxSandboxPlan::prepare(LinuxSandboxInputs { bins_extent_dir: Some("rel/extents"), ..base_inputs() }, &frame));
        assert!(msg.contains("`bins_extent_dir`") && msg.contains("not absolute"), "{msg}");

        let msg = expect_profile_err(LinuxSandboxPlan::prepare(
            LinuxSandboxInputs {
                bins_dir: Some("/tmp/blaze-bins/row-0"),
                bins_sock_dir: Some("/tmp/blaze-bins/sock"),
                ..base_inputs()
            },
            &frame,
        ));
        assert!(msg.contains("extent directories together"), "{msg}");

        // NUL bytes refused.
        let msg = expect_profile_err(LinuxSandboxPlan::prepare(LinuxSandboxInputs { temp: "/tmp/bad\0path", ..base_inputs() }, &frame));
        assert!(msg.contains("`temp`") && msg.contains("NUL"), "{msg}");

        // Paths over 4095 bytes refused.
        let mut long_path = String::with_capacity_in(MAX_PATH_BYTES + 2, &frame);
        long_path.push('/');
        for _ in 0..MAX_PATH_BYTES {
            long_path.push('a');
        }
        let msg = expect_profile_err(LinuxSandboxPlan::prepare(LinuxSandboxInputs { temp: long_path.as_str(), ..base_inputs() }, &frame));
        assert!(msg.contains("`temp`") && msg.contains("over 4095"), "{msg}");
    }

    #[test]
    fn invalid_native_hex_and_oversized_native_path_are_refused() {
        let frame = Frame::new(bstd::mem::Tag::Other).expect("test frame");

        let msg = expect_profile_err(LinuxSandboxPlan::prepare(LinuxSandboxInputs { native_hex: Some(""), ..base_inputs() }, &frame));
        assert!(msg.contains("no hex"), "{msg}");

        let msg = expect_profile_err(LinuxSandboxPlan::prepare(LinuxSandboxInputs { native_hex: Some("not hex!"), ..base_inputs() }, &frame));
        assert!(msg.contains("no hex"), "{msg}");

        let mut long_store = String::with_capacity_in(MAX_PATH_BYTES, &frame);
        long_store.push('/');
        for _ in 0..(MAX_PATH_BYTES - 10) {
            long_store.push('s');
        }
        let msg = expect_profile_err(LinuxSandboxPlan::prepare(
            LinuxSandboxInputs {
                store: long_store.as_str(),
                native_hex: Some("deadbeefcafebabe"),
                ..base_inputs()
            },
            &frame,
        ));
        assert!(msg.contains("native image path") && msg.contains("over 4095"), "{msg}");
    }

    #[test]
    fn landlock_abi_floor_requires_abi_6_for_signal_and_socket_scoping() {
        let frame = Frame::new(bstd::mem::Tag::Other).expect("test frame");
        for old_abi in 0..LEAST_TEST_ABI {
            let msg = expect_profile_err(check_landlock_abi(old_abi, &frame));
            assert!(msg.contains("older than ABI 6"), "{msg}");
        }
        if let Err(err) = check_landlock_abi(LEAST_TEST_ABI, &frame) {
            panic!("ABI {LEAST_TEST_ABI} must be accepted: {err}");
        }
        if let Err(err) = check_landlock_abi(LEAST_TEST_ABI + 1, &frame) {
            panic!("ABI {} must be accepted: {err}", LEAST_TEST_ABI + 1);
        }
    }
}
