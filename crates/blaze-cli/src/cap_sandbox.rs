//! Compiler-enforced capability sandbox configuration, `.blzcap` manifest emission, and Tier-2 OS
//! confinement synthesis for `blaze run`.
//!
//! Wires [`blaze_cap`] end-to-end into `blaze run`:
//! - Remote runs default to [`CapabilityPolicy::remote_run_default`] (deny-all: stdio + monotonic
//!   clock + deterministic RNG only; zero FS/Net/Env/Proc).
//! - Local workspace runs default to [`CapabilityPolicy::workspace_dev_default`] (Read/Write
//!   scoped to `workspace_root`; denies `~/.ssh`, `~/.aws`, `~/.gnupg`, `~/.kube`, `/etc/shadow`,
//!   `.env`, cloud metadata IPs, and secret-looking env vars; zero Net/Proc).
//! - `--allow-all` opts into [`CapabilityPolicy::allow_all`].
//! - Fine-grained CLI flags (`--allow-read`, `--allow-write`, `--allow-net`, `--allow-env`,
//!   `--allow-run`) add validated allow rules while keeping built-in sensitive denials enforced.
//! - Any inherited `BLAZE_CAP_MANIFEST` ceiling is verified once via [`decode_blzcap`] and
//!   applied via monotone [`CapabilityPolicy::attenuate`] so a child invocation can never widen
//!   beyond its parent ceiling.
//! - Encodes canonical `BLZCAP01` `.blzcap` bytes via [`encode_blzcap`] and passes its path to
//!   `blaze-launch-rt` via `BLAZE_CAP_MANIFEST`.
//! - When native C FFI is linked (`has_native_ffi == true`), synthesizes Tier-2 OS confinement
//!   profiles via [`blaze_cap::os_profile`] (macOS Seatbelt SBPL / Linux Landlock ABI v4 plan).
//!
//! Zero `core::fmt`, zero `as` casts, zero `stored_alloc_adts`, zero `unsafe`.

use core::alloc::Allocator;

use blaze_cap::{
    CapError, CapabilityPolicy, CidrV4, EnvRule, FixedHost, FixedPath, FsAccess, FsRule,
    HostPattern, LandlockPlan, ManifestError, NetKind, NetRule, PathError, PortRange, ProcRule,
    decode_blzcap, encode_blzcap, synthesize_linux_landlock, synthesize_macos_seatbelt,
    write_landlock_plan,
};
use blaze_own::fixed::FixedString;
use blaze_own::{BrandedAlloc, DropWith, LinearGuard, UnmanagedVec, with_brand};
use blaze_text::{Put, Show, Writes};
use bstd::Cx;
use bstd::fs::{Content, Dir, Durable, Fs, FsError, HomeError, ReadWrite};
use bstd::mem::{Bytes, Frame};
use bstd::path::{Path, PathError as BstdPathError};

use crate::CliError;

/// Environment variable passing the canonical `BLZCAP01` `.blzcap` manifest path to `blaze-launch-rt`.
pub(crate) const BLAZE_CAP_MANIFEST_VAR: &str = "BLAZE_CAP_MANIFEST";

/// Environment variable passing a synthesized macOS Seatbelt SBPL profile path when native C FFI is linked.
pub(crate) const BLAZE_CAP_SEATBELT_VAR: &str = "BLAZE_CAP_SEATBELT";

/// Environment variable passing a synthesized Linux Landlock ABI v4 plan path when native C FFI is linked.
pub(crate) const BLAZE_CAP_LANDLOCK_VAR: &str = "BLAZE_CAP_LANDLOCK";

/// Borrowed capability CLI flags parsed on `blaze run` (zero stored allocators).
#[derive(Clone, Copy)]
pub(crate) struct CapCliFlags<'a> {
    pub(crate) allow_read: &'a [&'a str],
    pub(crate) allow_write: &'a [&'a str],
    pub(crate) allow_net: &'a [&'a str],
    pub(crate) allow_env: &'a [&'a str],
    pub(crate) allow_run: &'a [&'a str],
    pub(crate) allow_all: bool,
}

impl CapCliFlags<'static> {
    /// Empty CLI capability flags (uses default preset for the run kind).
    pub(crate) const EMPTY: CapCliFlags<'static> = CapCliFlags {
        allow_read: &[],
        allow_write: &[],
        allow_net: &[],
        allow_env: &[],
        allow_run: &[],
        allow_all: false,
    };
}

/// Whether `blaze run` is executing an untrusted remote checkout or a local Cargo workspace.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum CapRunKind<'a> {
    /// Untrusted remote run (`github:...` / `https://github.com/...`): defaults to deny-all.
    RemoteRun,
    /// Local workspace checkout: defaults to `workspace_dev_default(workspace_root)`.
    LocalWorkspace { workspace_root: &'a str },
}

/// Which CLI flag carried a rejected value.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum CapFlagKind {
    AllowRead,
    AllowWrite,
    AllowNet,
    AllowEnv,
    AllowRun,
    WorkspaceRoot,
}

impl Show for CapFlagKind {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        let name = match *self {
            CapFlagKind::AllowRead => "--allow-read",
            CapFlagKind::AllowWrite => "--allow-write",
            CapFlagKind::AllowNet => "--allow-net",
            CapFlagKind::AllowEnv => "--allow-env",
            CapFlagKind::AllowRun => "--allow-run",
            CapFlagKind::WorkspaceRoot => "workspace root",
        };
        let _ = out.str(name);
    }
}

/// Typed refusal produced while building, attenuating, encoding, or materializing a capability sandbox.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum CapSandboxError {
    BadFlagValue { flag: CapFlagKind, value: FixedString<128>, error: PathError },
    Cap(CapError),
    Manifest(ManifestError),
    InheritedReadFailed,
    PublishFailed,
    AllocFailure,
}

impl Show for CapSandboxError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            CapSandboxError::BadFlagValue { flag, value, error } => {
                let _ = out
                    .str("capability sandbox: invalid ")
                    .show(flag)
                    .str(" value `")
                    .str(value.as_str())
                    .str("`: ")
                    .show(error);
            }
            CapSandboxError::Cap(err) => {
                let _ = out.str("capability sandbox: ").show(err);
            }
            CapSandboxError::Manifest(err) => {
                let _ = out.str("capability sandbox manifest: ").show(err);
            }
            CapSandboxError::InheritedReadFailed => {
                let _ = out.str("capability sandbox: failed to read inherited BLAZE_CAP_MANIFEST");
            }
            CapSandboxError::PublishFailed => {
                let _ = out.str("capability sandbox: failed to publish .blzcap manifest file");
            }
            CapSandboxError::AllocFailure => {
                let _ = out.str("capability sandbox: allocation failed");
            }
        }
    }
}

/// Converts [`CapSandboxError`] into [`CliError::CapSandbox`] using `blaze_text` (zero `core::fmt`).
pub(crate) fn to_cli_error(err: &CapSandboxError) -> CliError {
    let mut msg = FixedString::<256>::new();
    let _ = msg.show(err);
    CliError::CapSandbox(msg)
}

fn trunc_128(raw: &str) -> FixedString<128> {
    let mut out = FixedString::<128>::new();
    let mut kept = raw.len().min(128);
    while kept > 0 && !raw.is_char_boundary(kept) {
        kept -= 1;
    }
    if let Some(prefix) = raw.get(..kept) {
        let _ = out.try_push_str(prefix);
    }
    out
}

/// Strips trailing slashes (preserving `"/"`) and resolves relative paths against `workspace_root`
/// before validating via [`FixedPath::from_canonical`].
pub(crate) fn canonicalize_cli_path(
    raw: &str,
    workspace_root: Option<&str>,
) -> Result<FixedPath, PathError> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Err(PathError::Empty);
    }
    let normalized = if trimmed.len() > 1 { trimmed.trim_end_matches('/') } else { trimmed };
    if normalized.starts_with('/') {
        return FixedPath::from_canonical(normalized);
    }
    let Some(ws) = workspace_root else {
        return Err(PathError::NotAbsolute);
    };
    let ws_clean = if ws.len() > 1 { ws.trim_end_matches('/') } else { ws };
    if normalized == "." {
        return FixedPath::from_canonical(ws_clean);
    }
    let rel = normalized.strip_prefix("./").unwrap_or(normalized);
    let mut joined = FixedString::<256>::new();
    if ws_clean == "/" {
        joined.try_push_str("/").map_err(|_| PathError::TooLong)?;
        joined.try_push_str(rel).map_err(|_| PathError::TooLong)?;
    } else {
        joined.try_push_str(ws_clean).map_err(|_| PathError::TooLong)?;
        joined.try_push_str("/").map_err(|_| PathError::TooLong)?;
        joined.try_push_str(rel).map_err(|_| PathError::TooLong)?;
    }
    FixedPath::from_canonical(joined.as_str())
}

fn parse_port_range(raw: &str) -> Result<PortRange, PathError> {
    if let Some((start_s, end_s)) = raw.split_once('-') {
        let start = start_s.parse::<u16>().map_err(|_| PathError::InvalidHost)?;
        let end = end_s.parse::<u16>().map_err(|_| PathError::InvalidHost)?;
        PortRange::new(start, end)
    } else {
        let port = raw.parse::<u16>().map_err(|_| PathError::InvalidHost)?;
        Ok(PortRange::single(port))
    }
}

fn parse_ipv4_octets(raw: &str) -> Option<[u8; 4]> {
    let mut octets = [0u8; 4];
    let mut idx = 0usize;
    for part in raw.split('.') {
        if idx >= 4 || part.is_empty() {
            return None;
        }
        let val = part.parse::<u8>().ok()?;
        octets[idx] = val;
        idx += 1;
    }
    (idx == 4).then_some(octets)
}

/// Parses one `--allow-net` item into a validated [`NetRule`]:
/// - Optional `listen:` prefix selects [`NetKind::Listen`] (default: [`NetKind::Connect`]).
/// - `loopback` or `loopback:<port[-end]>` -> [`HostPattern::LoopbackOnly`].
/// - `*.example.com[:port[-end]]` -> [`HostPattern::SuffixDomain`].
/// - `10.0.0.0/8[:port[-end]]` -> [`HostPattern::CidrV4`].
/// - `[::1]:8080` or `api.github.com[:443]` -> [`HostPattern::ExactHost`].
pub(crate) fn parse_net_rule(raw: &str) -> Result<NetRule, PathError> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Err(PathError::Empty);
    }
    let (kind, rest) = if let Some(after) = trimmed.strip_prefix("listen:") {
        (NetKind::Listen, after)
    } else if let Some(after) = trimmed.strip_prefix("connect:") {
        (NetKind::Connect, after)
    } else {
        (NetKind::Connect, trimmed)
    };
    if rest.is_empty() {
        return Err(PathError::Empty);
    }

    // Split optional `:port` or `:start-end`, handling bracketed IPv6 `[::1]:443`.
    let (host_part, port) = if rest.starts_with('[') {
        let close = rest.find(']').ok_or(PathError::InvalidHost)?;
        let bracketed = rest.get(..=close).ok_or(PathError::InvalidHost)?;
        let after = rest.get(close + 1..).unwrap_or("");
        if after.is_empty() {
            (bracketed, PortRange::any())
        } else if let Some(port_s) = after.strip_prefix(':') {
            (bracketed, parse_port_range(port_s)?)
        } else {
            return Err(PathError::InvalidHost);
        }
    } else if let Some((h, p)) = rest.rsplit_once(':')
        && !h.contains(':')
    {
        (h, parse_port_range(p)?)
    } else {
        (rest, PortRange::any())
    };

    let pattern = if host_part.eq_ignore_ascii_case("loopback") {
        HostPattern::LoopbackOnly
    } else if let Some(suffix) = host_part.strip_prefix("*.") {
        HostPattern::SuffixDomain(FixedHost::from_suffix_domain(suffix)?)
    } else if let Some((ip_s, prefix_s)) = host_part.split_once('/') {
        let octets = parse_ipv4_octets(ip_s).ok_or(PathError::InvalidHost)?;
        let prefix = prefix_s.parse::<u8>().map_err(|_| PathError::InvalidCidrPrefix)?;
        HostPattern::CidrV4(CidrV4::new(octets, prefix)?)
    } else {
        HostPattern::ExactHost(FixedHost::from_host(host_part)?)
    };

    Ok(NetRule::new(kind, pattern, port))
}

/// Builds the active [`CapabilityPolicy`] for `run_kind` + `cli` flags, then applies monotone
/// [`CapabilityPolicy::attenuate`] against `inherited_ceiling` when present.
pub(crate) fn build_capability_policy<'id, A: Allocator>(
    run_kind: CapRunKind<'_>,
    cli: CapCliFlags<'_>,
    inherited_ceiling: Option<&CapabilityPolicy<'id>>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<CapabilityPolicy<'id>, CapSandboxError> {
    let workspace_root = match run_kind {
        CapRunKind::RemoteRun => None,
        CapRunKind::LocalWorkspace { workspace_root } => Some(workspace_root),
    };

    let initial = if cli.allow_all {
        CapabilityPolicy::allow_all()
    } else {
        match run_kind {
            CapRunKind::RemoteRun => CapabilityPolicy::remote_run_default(),
            CapRunKind::LocalWorkspace { workspace_root: ws } => {
                let canonical_ws = canonicalize_cli_path(ws, None).map_err(|error| {
                    CapSandboxError::BadFlagValue {
                        flag: CapFlagKind::WorkspaceRoot,
                        value: trunc_128(ws),
                        error,
                    }
                })?;
                CapabilityPolicy::workspace_dev_default(canonical_ws.as_str(), alloc)
                    .map_err(CapSandboxError::Cap)?
            }
        }
    };

    let mut policy = LinearGuard::new(initial, move |p: CapabilityPolicy<'id>| p.free(alloc));

    for &raw_list in cli.allow_read {
        for raw_item in raw_list.split(',') {
            let path = canonicalize_cli_path(raw_item, workspace_root).map_err(|error| {
                CapSandboxError::BadFlagValue {
                    flag: CapFlagKind::AllowRead,
                    value: trunc_128(raw_item),
                    error,
                }
            })?;
            let rule = FsRule::new(FsAccess::Read, path.as_str()).map_err(|error| {
                CapSandboxError::BadFlagValue {
                    flag: CapFlagKind::AllowRead,
                    value: trunc_128(raw_item),
                    error,
                }
            })?;
            policy.allow_fs(rule, alloc).map_err(CapSandboxError::Cap)?;
        }
    }

    for &raw_list in cli.allow_write {
        for raw_item in raw_list.split(',') {
            let path = canonicalize_cli_path(raw_item, workspace_root).map_err(|error| {
                CapSandboxError::BadFlagValue {
                    flag: CapFlagKind::AllowWrite,
                    value: trunc_128(raw_item),
                    error,
                }
            })?;
            let rule = FsRule::new(FsAccess::Write, path.as_str()).map_err(|error| {
                CapSandboxError::BadFlagValue {
                    flag: CapFlagKind::AllowWrite,
                    value: trunc_128(raw_item),
                    error,
                }
            })?;
            policy.allow_fs(rule, alloc).map_err(CapSandboxError::Cap)?;
        }
    }

    for &raw_list in cli.allow_net {
        for raw_item in raw_list.split(',') {
            let rule = parse_net_rule(raw_item).map_err(|error| CapSandboxError::BadFlagValue {
                flag: CapFlagKind::AllowNet,
                value: trunc_128(raw_item),
                error,
            })?;
            policy.allow_net(rule, alloc).map_err(CapSandboxError::Cap)?;
        }
    }

    for &raw_list in cli.allow_env {
        for raw_item in raw_list.split(',') {
            let trimmed = raw_item.trim();
            let rule = EnvRule::new(trimmed).map_err(|error| CapSandboxError::BadFlagValue {
                flag: CapFlagKind::AllowEnv,
                value: trunc_128(raw_item),
                error,
            })?;
            policy.allow_env(rule, alloc).map_err(CapSandboxError::Cap)?;
        }
    }

    for &raw_list in cli.allow_run {
        for raw_item in raw_list.split(',') {
            let trimmed = raw_item.trim();
            let rule = ProcRule::new(trimmed).map_err(|error| CapSandboxError::BadFlagValue {
                flag: CapFlagKind::AllowRun,
                value: trunc_128(raw_item),
                error,
            })?;
            policy.allow_proc(rule, alloc).map_err(CapSandboxError::Cap)?;
        }
    }

    let built = LinearGuard::dismiss(policy);
    if let Some(ceiling) = inherited_ceiling {
        let built_guard = LinearGuard::new(built, move |p: CapabilityPolicy<'id>| p.free(alloc));
        ceiling.attenuate(&built_guard, alloc).map_err(CapSandboxError::Cap)
    } else {
        Ok(built)
    }
}

/// Branded `Put` sink appending UTF-8 bytes into an [`UnmanagedVec`] (zero `core::fmt`, zero
/// stored allocators).
struct UnmanagedBytePut<'id, 'a, A: Allocator> {
    buf: UnmanagedVec<'id, u8>,
    alloc: &'a BrandedAlloc<'id, A>,
    failed: bool,
}

impl<'id, 'a, A: Allocator> Put for UnmanagedBytePut<'id, 'a, A> {
    fn put_str(&mut self, text: &str) {
        if self.failed {
            return;
        }
        if self.buf.try_extend_from_slice(self.alloc, text.as_bytes()).is_err() {
            self.failed = true;
        }
    }
}

/// Encoded canonical `.blzcap` manifest plus optional Tier-2 OS confinement profiles synthesized
/// for native C FFI runs (zero stored allocators).
#[blaze::linear]
pub(crate) struct PreparedCapBundle<'id> {
    pub(crate) manifest_bytes: UnmanagedVec<'id, u8>,
    pub(crate) manifest_digest: [u8; 32],
    pub(crate) seatbelt_sbpl: UnmanagedVec<'id, u8>,
    pub(crate) landlock_plan_text: UnmanagedVec<'id, u8>,
}

impl<'id> PreparedCapBundle<'id> {
    #[inline]
    #[blaze::consumes]
    pub(crate) fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.manifest_bytes.free(alloc);
        self.seatbelt_sbpl.free(alloc);
        self.landlock_plan_text.free(alloc);
    }
}

impl<'b, 'id, A: Allocator> DropWith<&'b BrandedAlloc<'id, A>> for PreparedCapBundle<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: &'b BrandedAlloc<'id, A>) {
        self.free(alloc);
    }
}

/// Pure sans-IO builder producing canonical `BLZCAP01` bytes + optional Tier-2 macOS Seatbelt /
/// Linux Landlock confinement profiles when `has_native_ffi` is `true`.
pub(crate) fn prepare_cap_bundle<'id, A: Allocator>(
    run_kind: CapRunKind<'_>,
    cli: CapCliFlags<'_>,
    inherited_manifest_bytes: Option<&[u8]>,
    has_native_ffi: bool,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<PreparedCapBundle<'id>, CapSandboxError> {
    let policy = match inherited_manifest_bytes {
        Some(raw) => {
            let verified = decode_blzcap(raw, alloc).map_err(CapSandboxError::Manifest)?;
            let ceiling = LinearGuard::new(verified.into_policy(), move |p: CapabilityPolicy<'id>| {
                p.free(alloc);
            });
            build_capability_policy(run_kind, cli, Some(&ceiling), alloc)?
        }
        None => build_capability_policy(run_kind, cli, None, alloc)?,
    };
    let policy_guard = LinearGuard::new(policy, move |p: CapabilityPolicy<'id>| p.free(alloc));

    let manifest_bytes = LinearGuard::new(
        encode_blzcap(&policy_guard, alloc).map_err(CapSandboxError::Manifest)?,
        move |v: UnmanagedVec<'id, u8>| v.free(alloc),
    );
    let manifest_digest = blaze_blake3::hash(manifest_bytes.as_slice());

    let mut seatbelt_sbpl = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, u8>| v.free(alloc),
    );
    let mut landlock_plan_text = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, u8>| v.free(alloc),
    );

    if has_native_ffi {
        let mut sbpl_sink = UnmanagedBytePut { buf: UnmanagedVec::new(), alloc, failed: false };
        synthesize_macos_seatbelt(&policy_guard, &mut sbpl_sink);
        if sbpl_sink.failed {
            sbpl_sink.buf.free(alloc);
            return Err(CapSandboxError::AllocFailure);
        }
        let prev_sbpl = core::mem::replace(&mut *seatbelt_sbpl, sbpl_sink.buf);
        prev_sbpl.free(alloc);

        let plan = LinearGuard::new(
            synthesize_linux_landlock(&policy_guard, alloc).map_err(CapSandboxError::Cap)?,
            move |p: LandlockPlan<'id>| p.free(alloc),
        );
        let mut ll_sink = UnmanagedBytePut { buf: UnmanagedVec::new(), alloc, failed: false };
        write_landlock_plan(&plan, &mut ll_sink);
        if ll_sink.failed {
            ll_sink.buf.free(alloc);
            return Err(CapSandboxError::AllocFailure);
        }
        let prev_ll = core::mem::replace(&mut *landlock_plan_text, ll_sink.buf);
        prev_ll.free(alloc);
    }

    Ok(PreparedCapBundle {
        manifest_bytes: LinearGuard::dismiss(manifest_bytes),
        manifest_digest,
        seatbelt_sbpl: LinearGuard::dismiss(seatbelt_sbpl),
        landlock_plan_text: LinearGuard::dismiss(landlock_plan_text),
    })
}

/// Frame-borrowed paths of materialized capability sandbox artifacts passed to the child process.
#[derive(Clone, Copy)]
pub(crate) struct MaterializedCapPaths<'f> {
    pub(crate) manifest_path: &'f str,
    pub(crate) seatbelt_path: Option<&'f str>,
    pub(crate) landlock_path: Option<&'f str>,
}

fn read_inherited_manifest<'f>(
    cx: &Cx,
    fs: &Fs,
    path_str: &str,
    frame: &'f Frame,
) -> Result<Bytes<'f>, CapSandboxError> {
    let Some((parent, file)) = blaze_paths::split_parent(path_str) else {
        return Err(CapSandboxError::InheritedReadFailed);
    };
    let Some((grand, leaf)) = blaze_paths::split_parent(parent) else {
        return Err(CapSandboxError::InheritedReadFailed);
    };
    let grand_root = if grand.is_empty() { "/" } else { grand };
    let Ok(leaf_path) = Path::new(leaf) else {
        return Err(CapSandboxError::InheritedReadFailed);
    };
    let Ok(file_path) = Path::new(file) else {
        return Err(CapSandboxError::InheritedReadFailed);
    };
    let dir = fs
        .home(cx, grand_root, &leaf_path)
        .map_err(|_: HomeError| CapSandboxError::InheritedReadFailed)?;
    let mut bytes = Bytes::new_in(frame, "inherited BLAZE_CAP_MANIFEST");
    dir.read_all(cx, &file_path, &mut bytes)
        .map_err(|_: FsError| CapSandboxError::InheritedReadFailed)?;
    Ok(bytes)
}

fn hex_filename<'f>(
    digest: &[u8; 32],
    ext: &str,
    frame: &'f Frame,
) -> &'f str {
    let mut name = FixedString::<96>::new();
    let mut hex_buf = [0u8; 64];
    let hex_str = blaze_hex::encode_array_str::<32, 64>(digest, &mut hex_buf);
    let _ = name.str(hex_str).str(ext);
    frame.alloc_str(name.as_str())
}

fn join_abs_in<'f>(dir: &str, file: &str, frame: &'f Frame) -> &'f str {
    let base = dir.trim_end_matches('/');
    let mut out = blaze_own::String::with_capacity_in(base.len() + 1 + file.len(), frame);
    out.push_str(base);
    out.push('/');
    out.push_str(file);
    frame.alloc_str(out.as_str())
}

/// Thin IO driver: reads any inherited `BLAZE_CAP_MANIFEST`, constructs & attenuates the active
/// `CapabilityPolicy`, writes canonical `<64-hex>.blzcap` (plus Seatbelt/Landlock profile when
/// `has_native_ffi` is `true`) into `records_dir`, and returns frame-borrowed paths for launch env.
#[expect(clippy::too_many_arguments, reason = "explicit capabilities and CLI inputs at launch edge (rule 75)")]
pub(crate) fn materialize_cap_launch_paths<'f>(
    cx: &Cx,
    fs: &Fs,
    records_dir: &Dir<ReadWrite>,
    records_abs_path: &str,
    inherited_manifest_path: Option<&str>,
    run_kind: CapRunKind<'_>,
    cli: CapCliFlags<'_>,
    has_native_ffi: bool,
    frame: &'f Frame,
) -> Result<MaterializedCapPaths<'f>, CapSandboxError> {
    let inherited_bytes = match inherited_manifest_path {
        Some(p) if !p.is_empty() => Some(read_inherited_manifest(cx, fs, p, frame)?),
        _ => None,
    };

    let erased = blaze_own::Erased::new(frame);
    let alloc = erased.handle();
    with_brand(move |brand| {
        let brand_alloc = BrandedAlloc::new(alloc, brand);
        let bundle = LinearGuard::new(
            prepare_cap_bundle(
                run_kind,
                cli,
                inherited_bytes.as_ref().map(|b| b.as_slice()),
                has_native_ffi,
                &brand_alloc,
            )?,
            |b: PreparedCapBundle<'_>| b.free(&brand_alloc),
        );

        let manifest_file = hex_filename(&bundle.manifest_digest, ".blzcap", frame);
        let manifest_rel =
            Path::new(manifest_file).map_err(|_: BstdPathError| CapSandboxError::PublishFailed)?;
        records_dir
            .publish(
                cx,
                &manifest_rel,
                Content::bytes(bundle.manifest_bytes.as_slice()),
                Durable::No,
            )
            .map_err(|_: FsError| CapSandboxError::PublishFailed)?;
        let manifest_path = join_abs_in(records_abs_path, manifest_file, frame);

        let mut seatbelt_path = None;
        let mut landlock_path = None;
        if has_native_ffi {
            if !bundle.seatbelt_sbpl.is_empty() {
                let sbpl_file = hex_filename(&bundle.manifest_digest, ".sbpl", frame);
                let sbpl_rel = Path::new(sbpl_file)
                    .map_err(|_: BstdPathError| CapSandboxError::PublishFailed)?;
                records_dir
                    .publish(
                        cx,
                        &sbpl_rel,
                        Content::bytes(bundle.seatbelt_sbpl.as_slice()),
                        Durable::No,
                    )
                    .map_err(|_: FsError| CapSandboxError::PublishFailed)?;
                seatbelt_path = Some(join_abs_in(records_abs_path, sbpl_file, frame));
            }
            if !bundle.landlock_plan_text.is_empty() {
                let ll_file = hex_filename(&bundle.manifest_digest, ".landlock", frame);
                let ll_rel = Path::new(ll_file)
                    .map_err(|_: BstdPathError| CapSandboxError::PublishFailed)?;
                records_dir
                    .publish(
                        cx,
                        &ll_rel,
                        Content::bytes(bundle.landlock_plan_text.as_slice()),
                        Durable::No,
                    )
                    .map_err(|_: FsError| CapSandboxError::PublishFailed)?;
                landlock_path = Some(join_abs_in(records_abs_path, ll_file, frame));
            }
        }

        Ok(MaterializedCapPaths { manifest_path, seatbelt_path, landlock_path })
    })
}

/// Injects `BLAZE_CAP_MANIFEST` (and optional Tier-2 Seatbelt/Landlock paths) into child launch
/// environment `vars`, stripping any ambient copies first so unverified env values cannot override.
pub(crate) fn apply_cap_env<'e>(
    vars: &mut blaze_own::Vec<(&'e str, &'e str), &Frame>,
    paths: MaterializedCapPaths<'e>,
) {
    vars.retain(|(k, _)| {
        *k != BLAZE_CAP_MANIFEST_VAR
            && *k != BLAZE_CAP_SEATBELT_VAR
            && *k != BLAZE_CAP_LANDLOCK_VAR
    });
    vars.push((BLAZE_CAP_MANIFEST_VAR, paths.manifest_path));
    if let Some(sbpl) = paths.seatbelt_path {
        vars.push((BLAZE_CAP_SEATBELT_VAR, sbpl));
    }
    if let Some(ll) = paths.landlock_path {
        vars.push((BLAZE_CAP_LANDLOCK_VAR, ll));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_cap::{BLZCAP_MAGIC, CapPlant};

    #[test]
    fn remote_run_defaults_to_deny_all_and_local_workspace_denies_sensitive_paths() {
        let alloc = blaze_own::testing::heap().alloc();
        with_brand(|brand| {
            let ba = BrandedAlloc::new(alloc, brand);

            // Remote run: deny-all.
            let Ok(remote_raw) =
                build_capability_policy(CapRunKind::RemoteRun, CapCliFlags::EMPTY, None, &ba)
            else {
                panic!("remote policy build");
            };
            let remote = LinearGuard::new(remote_raw, |p: CapabilityPolicy<'_>| p.free(&ba));
            assert!(!remote.allow_all);
            assert!(remote.allow_stdio);
            assert!(remote.evaluate_fs(FsAccess::Read, "/tmp/data.txt", CapPlant::None).is_err());
            assert!(remote.evaluate_net(NetKind::Connect, "example.com", 443, CapPlant::None).is_err());
            assert!(remote.evaluate_env("HOME").is_err());
            assert!(remote.evaluate_proc("git").is_err());

            // Local workspace: allows inside workspace root, denies ~/.ssh, ~/.aws, .env, IMDS, secrets.
            let Ok(local_raw) = build_capability_policy(
                CapRunKind::LocalWorkspace { workspace_root: "/work/my-app" },
                CapCliFlags::EMPTY,
                None,
                &ba,
            ) else {
                panic!("local policy build");
            };
            let local = LinearGuard::new(local_raw, |p: CapabilityPolicy<'_>| p.free(&ba));
            assert!(local.evaluate_fs(FsAccess::ReadWrite, "/work/my-app/src/main.rs", CapPlant::None).is_ok());
            assert!(local.evaluate_fs(FsAccess::Read, "/work/my-app/.env", CapPlant::None).is_err());
            assert!(local.evaluate_fs(FsAccess::Read, "/Users/dev/.ssh/id_ed25519", CapPlant::None).is_err());
            assert!(local.evaluate_fs(FsAccess::Read, "/Users/dev/.aws/credentials", CapPlant::None).is_err());
            assert!(local.evaluate_net(NetKind::Connect, "169.254.169.254", 80, CapPlant::None).is_err());
            assert!(local.evaluate_env("AWS_SECRET_ACCESS_KEY").is_err());
            assert!(local.evaluate_env("TERM").is_ok());
        });
    }

    #[test]
    fn cli_allow_flags_and_allow_all_configure_rules_and_preserve_builtin_denies() {
        let alloc = blaze_own::testing::heap().alloc();
        with_brand(|brand| {
            let ba = BrandedAlloc::new(alloc, brand);
            let cli = CapCliFlags {
                allow_read: &["/tmp/in,/var/in"],
                allow_write: &["/tmp/out"],
                allow_net: &["api.github.com:443,*.example.com:8000-8080,loopback,10.0.0.0/8:9000"],
                allow_env: &["RUST_LOG,APP_MODE"],
                allow_run: &["git,rg"],
                allow_all: false,
            };
            let Ok(policy_raw) =
                build_capability_policy(CapRunKind::RemoteRun, cli, None, &ba)
            else {
                panic!("cli policy build");
            };
            let policy = LinearGuard::new(policy_raw, |p: CapabilityPolicy<'_>| p.free(&ba));

            assert!(policy.evaluate_fs(FsAccess::Read, "/tmp/in/a.txt", CapPlant::None).is_ok());
            assert!(policy.evaluate_fs(FsAccess::Read, "/var/in/b.txt", CapPlant::None).is_ok());
            assert!(policy.evaluate_fs(FsAccess::Write, "/tmp/in/a.txt", CapPlant::None).is_err());
            assert!(policy.evaluate_fs(FsAccess::Write, "/tmp/out/c.txt", CapPlant::None).is_ok());
            assert!(policy.evaluate_fs(FsAccess::Read, "/Users/dev/.ssh/id_rsa", CapPlant::None).is_err());
            assert!(policy.evaluate_net(NetKind::Connect, "api.github.com", 443, CapPlant::None).is_ok());
            assert!(policy.evaluate_net(NetKind::Connect, "api.github.com", 80, CapPlant::None).is_err());
            assert!(policy.evaluate_net(NetKind::Connect, "sub.example.com", 8040, CapPlant::None).is_ok());
            assert!(policy.evaluate_net(NetKind::Connect, "127.0.0.1", 3000, CapPlant::None).is_ok());
            assert!(policy.evaluate_net(NetKind::Connect, "10.1.2.3", 9000, CapPlant::None).is_ok());
            assert!(policy.evaluate_net(NetKind::Connect, "169.254.169.254", 80, CapPlant::None).is_err());
            assert!(policy.evaluate_env("RUST_LOG").is_ok());
            assert!(policy.evaluate_env("APP_MODE").is_ok());
            assert!(policy.evaluate_env("GITHUB_TOKEN").is_err());
            assert!(policy.evaluate_proc("git").is_ok());
            assert!(policy.evaluate_proc("rg").is_ok());
            assert!(policy.evaluate_proc("curl").is_err());

            // `--allow-all` opts out cleanly.
            let allow_all_cli = CapCliFlags { allow_all: true, ..CapCliFlags::EMPTY };
            let Ok(all_raw) =
                build_capability_policy(CapRunKind::RemoteRun, allow_all_cli, None, &ba)
            else {
                panic!("allow-all policy");
            };
            let all = LinearGuard::new(all_raw, |p: CapabilityPolicy<'_>| p.free(&ba));
            assert!(all.allow_all);
            assert!(all.evaluate_fs(FsAccess::ReadWrite, "/tmp/anything", CapPlant::None).is_ok());
            assert!(all.evaluate_net(NetKind::Connect, "example.com", 443, CapPlant::None).is_ok());
            assert!(all.evaluate_proc("bash").is_ok());
        });
    }

    #[test]
    fn monotone_attenuation_and_blzcap_manifest_and_os_profile_synthesis() {
        let alloc = blaze_own::testing::heap().alloc();
        with_brand(|brand| {
            let ba = BrandedAlloc::new(alloc, brand);

            // Parent ceiling allows only reading `/work/app` and connecting to `api.github.com:443`.
            let parent_cli = CapCliFlags {
                allow_read: &["/work/app"],
                allow_net: &["api.github.com:443"],
                ..CapCliFlags::EMPTY
            };
            let Ok(parent_bundle_raw) = prepare_cap_bundle(
                CapRunKind::RemoteRun,
                parent_cli,
                None,
                false,
                &ba,
            ) else {
                panic!("parent bundle");
            };
            let parent_bundle =
                LinearGuard::new(parent_bundle_raw, |b: PreparedCapBundle<'_>| b.free(&ba));
            assert_eq!(parent_bundle.manifest_bytes.as_slice().get(..8), Some(&BLZCAP_MAGIC[..]));
            assert!(parent_bundle.seatbelt_sbpl.is_empty());
            assert!(parent_bundle.landlock_plan_text.is_empty());

            // Child attempts `--allow-all` with native C FFI under parent's inherited manifest:
            // monotone `attenuate` MUST prevent widening past parent!
            let child_cli = CapCliFlags { allow_all: true, ..CapCliFlags::EMPTY };
            let Ok(child_bundle_raw) = prepare_cap_bundle(
                CapRunKind::LocalWorkspace { workspace_root: "/work/app" },
                child_cli,
                Some(parent_bundle.manifest_bytes.as_slice()),
                true,
                &ba,
            ) else {
                panic!("child bundle");
            };
            let child_bundle =
                LinearGuard::new(child_bundle_raw, |b: PreparedCapBundle<'_>| b.free(&ba));

            // Decode child's emitted `.blzcap` manifest and verify it cannot escape parent ceiling.
            let Ok(verified) = decode_blzcap(child_bundle.manifest_bytes.as_slice(), &ba) else {
                panic!("decode child blzcap");
            };
            let child_pol = LinearGuard::new(verified.into_policy(), |p: CapabilityPolicy<'_>| {
                p.free(&ba);
            });
            assert!(!child_pol.allow_all);
            assert!(child_pol.evaluate_fs(FsAccess::Read, "/work/app/data.txt", CapPlant::None).is_ok());
            assert!(child_pol.evaluate_fs(FsAccess::Write, "/work/app/data.txt", CapPlant::None).is_err());
            assert!(child_pol.evaluate_fs(FsAccess::Read, "/etc/passwd", CapPlant::None).is_err());
            assert!(child_pol.evaluate_net(NetKind::Connect, "api.github.com", 443, CapPlant::None).is_ok());
            assert!(child_pol.evaluate_net(NetKind::Connect, "evil.example.com", 443, CapPlant::None).is_err());

            // Native FFI triggers Tier-2 OS Seatbelt + Landlock synthesis.
            let Ok(sbpl_str) = core::str::from_utf8(child_bundle.seatbelt_sbpl.as_slice()) else {
                panic!("sbpl utf8");
            };
            assert!(sbpl_str.contains("(version 1)"));
            assert!(sbpl_str.contains("(deny default)"));
            assert!(sbpl_str.contains("/work/app"));

            let Ok(ll_str) = core::str::from_utf8(child_bundle.landlock_plan_text.as_slice()) else {
                panic!("landlock utf8");
            };
            assert!(ll_str.contains("landlock-abi="));
            assert!(ll_str.contains("/work/app"));
        });
    }
}
