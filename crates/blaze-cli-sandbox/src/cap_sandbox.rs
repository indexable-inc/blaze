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
//! Zero `as` casts, zero `stored_alloc_adts`, zero `unsafe`.

use core::alloc::Allocator;

use blaze_cap::{
    CapError, CapabilityPolicy, CidrV4, EnvRule, FixedHost, FixedPath, FsAccess, FsRule,
    HostPattern, LandlockPlan, MAX_MANIFEST_BYTES, ManifestError, NetKind, NetRule, PathError,
    PortRange, ProcRule,
    decode_blzcap, encode_blzcap, synthesize_linux_landlock, synthesize_macos_seatbelt,
    write_landlock_plan,
};
use blaze_own::fixed::FixedString;
use blaze_own::{Alloc, BrandedAlloc, Erased, LinearGuard};
use blaze_own::cap::Vec;
use blaze_tool_rt::guarded::guard;
use blaze_text::{Put, PutDisplay, Show, Writes};
use bstd::Cx;
use bstd::fs::{Content, Dir, Durable, Fs, FsError, HomeError, ReadWrite};
use bstd::mem::{Bytes, Frame};
use bstd::path::{Path, PathError as BstdPathError};

/// Environment variable passing the canonical `BLZCAP01` `.blzcap` manifest path to `blaze-launch-rt`.
pub const BLAZE_CAP_MANIFEST_VAR: &str = "BLAZE_CAP_MANIFEST";

/// Environment variable passing a synthesized macOS Seatbelt SBPL profile path when native C FFI is linked.
const BLAZE_CAP_SEATBELT_VAR: &str = "BLAZE_CAP_SEATBELT";

/// Environment variable passing a synthesized Linux Landlock ABI v4 plan path when native C FFI is linked.
const BLAZE_CAP_LANDLOCK_VAR: &str = "BLAZE_CAP_LANDLOCK";

/// Borrowed capability CLI flags parsed on `blaze run` (zero stored allocators).
#[derive(Clone, Copy)]
pub struct CapCliFlags<'a> {
    pub allow_read: &'a [&'a str],
    pub allow_write: &'a [&'a str],
    pub allow_net: &'a [&'a str],
    pub allow_env: &'a [&'a str],
    pub allow_run: &'a [&'a str],
    pub allow_all: bool,
}

impl CapCliFlags<'static> {
    /// Empty CLI capability flags (uses default preset for the run kind).
    pub const EMPTY: CapCliFlags<'static> = CapCliFlags {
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
pub enum CapRunKind<'a> {
    /// Untrusted remote run (`github:...` / `https://github.com/...`): defaults to deny-all.
    RemoteRun,
    /// Local workspace checkout: defaults to `workspace_dev_default(workspace_root)`.
    LocalWorkspace { workspace_root: &'a str },
}

/// Which CLI flag carried a rejected value.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CapFlagKind {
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

/// The same extension identifies an artifact in its filename and any publication error.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CapArtifact {
    Manifest,
    Seatbelt,
    Landlock,
}

impl CapArtifact {
    fn extension(self) -> &'static str {
        match self {
            Self::Manifest => ".blzcap",
            Self::Seatbelt => ".sbpl",
            Self::Landlock => ".landlock",
        }
    }
}

/// Typed refusal produced while building, attenuating, encoding, or materializing a capability sandbox.
#[derive(Clone, PartialEq, Eq)]
pub enum CapSandboxError {
    BadFlagValue { flag: CapFlagKind, value: FixedString<128>, error: PathError },
    Cap(CapError),
    Manifest(ManifestError),
    InvalidInheritedLocation,
    InheritedPath(BstdPathError),
    InheritedHome(HomeError),
    InheritedRead(FsError),
    PublishPath { artifact: CapArtifact, error: BstdPathError },
    Publish { artifact: CapArtifact, error: FsError },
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
            CapSandboxError::InvalidInheritedLocation => {
                let _ = out.str("capability sandbox: invalid inherited BLAZE_CAP_MANIFEST location");
            }
            CapSandboxError::InheritedPath(error) => {
                let _ = out.str("capability sandbox: inherited BLAZE_CAP_MANIFEST path: ")
                    .put_display(error);
            }
            CapSandboxError::InheritedHome(error) => {
                let _ = out.str("capability sandbox: inherited BLAZE_CAP_MANIFEST directory: ")
                    .put_display(error);
            }
            CapSandboxError::InheritedRead(error) => {
                let _ = out.str("capability sandbox: reading inherited BLAZE_CAP_MANIFEST: ")
                    .put_display(error);
            }
            CapSandboxError::PublishPath { artifact, error } => {
                let _ = out.str("capability sandbox: invalid ")
                    .str(artifact.extension())
                    .str(" path: ")
                    .put_display(error);
            }
            CapSandboxError::Publish { artifact, error } => {
                let _ = out.str("capability sandbox: publishing ")
                    .str(artifact.extension())
                    .str(": ")
                    .put_display(error);
            }
            CapSandboxError::AllocFailure => {
                let _ = out.str("capability sandbox: allocation failed");
            }
        }
    }
}

/// Strips trailing slashes (preserving `"/"`) and resolves relative paths against `workspace_root`
/// before validating via [`FixedPath::from_canonical`].
fn canonicalize_cli_path(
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
fn parse_net_rule(raw: &str) -> Result<NetRule, PathError> {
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
    } else if let Some((h, p)) = rest.rsplit_once(':').filter(|(host, _)| !host.contains(':')) {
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
fn build_capability_policy<'id, A: Allocator>(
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
                        value: crate::grant_spec::trunc_fixed(ws),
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
                    value: crate::grant_spec::trunc_fixed(raw_item),
                    error,
                }
            })?;
            let rule = FsRule::new(FsAccess::Read, path.as_str()).map_err(|error| {
                CapSandboxError::BadFlagValue {
                    flag: CapFlagKind::AllowRead,
                    value: crate::grant_spec::trunc_fixed(raw_item),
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
                    value: crate::grant_spec::trunc_fixed(raw_item),
                    error,
                }
            })?;
            let rule = FsRule::new(FsAccess::Write, path.as_str()).map_err(|error| {
                CapSandboxError::BadFlagValue {
                    flag: CapFlagKind::AllowWrite,
                    value: crate::grant_spec::trunc_fixed(raw_item),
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
                value: crate::grant_spec::trunc_fixed(raw_item),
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
                value: crate::grant_spec::trunc_fixed(raw_item),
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
                value: crate::grant_spec::trunc_fixed(raw_item),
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

/// Appends UTF-8 bytes to a capability vector and records allocation failure.
struct BytePut<'b, 'a> {
    buf: &'b mut Vec<u8>,
    alloc: Alloc<'a>,
    failed: bool,
}

impl Put for BytePut<'_, '_> {
    fn put_str(&mut self, text: &str) {
        if self.failed {
            return;
        }
        let appended = with alloc = self.alloc { self.buf.try_extend_from_slice(text.as_bytes()) };
        if appended.is_err() {
            self.failed = true;
        }
    }
}

/// Encoded canonical `.blzcap` manifest plus optional Tier-2 OS confinement profiles synthesized
/// for native C FFI runs (zero stored allocators).
pub struct PreparedCapBundle<'a> {
    manifest_bytes: &'a [u8],
    pub manifest_digest: [u8; 32],
    seatbelt_sbpl: &'a [u8],
    landlock_plan_text: &'a [u8],
}

/// Pure sans-IO builder producing canonical `BLZCAP01` bytes + optional Tier-2 macOS Seatbelt /
/// Linux Landlock confinement profiles when `has_native_ffi` is `true`.
pub fn with_cap_bundle<'id, A: Allocator, T>(
    run_kind: CapRunKind<'_>,
    cli: CapCliFlags<'_>,
    inherited_manifest_bytes: Option<&[u8]>,
    has_native_ffi: bool,
    alloc: &BrandedAlloc<'id, A>,
    consume: impl FnOnce(PreparedCapBundle<'_>) -> Result<T, CapSandboxError>,
) -> Result<T, CapSandboxError> {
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
        move |v| v.free(alloc),
    );
    let manifest_digest = blaze_blake3::hash(manifest_bytes.as_slice());

    let erased = Erased::new(alloc.alloc());
    let profile_alloc = erased.handle();
    let mut seatbelt_sbpl = guard(Vec::new(), profile_alloc);
    let mut landlock_plan_text = guard(Vec::new(), profile_alloc);

    if has_native_ffi {
        let mut sbpl_sink = BytePut { buf: &mut seatbelt_sbpl.0, alloc: profile_alloc, failed: false };
        synthesize_macos_seatbelt(&policy_guard, &mut sbpl_sink);
        if sbpl_sink.failed {
            return Err(CapSandboxError::AllocFailure);
        }

        let plan = LinearGuard::new(
            synthesize_linux_landlock(&policy_guard, alloc).map_err(CapSandboxError::Cap)?,
            move |p: LandlockPlan<'id>| p.free(alloc),
        );
        let mut ll_sink = BytePut { buf: &mut landlock_plan_text.0, alloc: profile_alloc, failed: false };
        write_landlock_plan(&plan, &mut ll_sink);
        if ll_sink.failed {
            return Err(CapSandboxError::AllocFailure);
        }
    }

    drop(policy_guard);
    consume(PreparedCapBundle {
        manifest_bytes: manifest_bytes.as_slice(),
        manifest_digest,
        seatbelt_sbpl: seatbelt_sbpl.0.as_slice(),
        landlock_plan_text: landlock_plan_text.0.as_slice(),
    })
}

/// Frame-borrowed paths of materialized capability sandbox artifacts passed to the child process.
#[derive(Clone, Copy)]
pub struct MaterializedCapPaths<'f> {
    manifest_path: &'f str,
    seatbelt_path: Option<&'f str>,
    landlock_path: Option<&'f str>,
}

fn read_inherited_manifest<'f>(
    cx: &Cx,
    fs: &Fs,
    path_str: &str,
    frame: &'f Frame,
) -> Result<Bytes<'f>, CapSandboxError> {
    let (parent, file) = blaze_paths::split_parent(path_str)
        .ok_or(CapSandboxError::InvalidInheritedLocation)?;
    let (grand, leaf) = blaze_paths::split_parent(parent)
        .ok_or(CapSandboxError::InvalidInheritedLocation)?;
    let grand_root = if grand.is_empty() { "/" } else { grand };
    let leaf_path = Path::new(leaf).map_err(CapSandboxError::InheritedPath)?;
    let file_path = Path::new(file).map_err(CapSandboxError::InheritedPath)?;
    let dir = fs
        .home(cx, grand_root, &leaf_path)
        .map_err(CapSandboxError::InheritedHome)?;
    let file = dir.open_read(cx, &file_path).map_err(CapSandboxError::InheritedRead)?;
    let mut bytes = Bytes::new_in(frame, "inherited BLAZE_CAP_MANIFEST");
    // A short read may precede EOF. Probe one byte beyond the limit even at an exact fit.
    while bytes.len() <= MAX_MANIFEST_BYTES {
        let offset = u64::try_from(bytes.len())
            .map_err(|_| CapSandboxError::Manifest(ManifestError::TooLarge))?;
        let remaining = MAX_MANIFEST_BYTES + 1 - bytes.len();
        let count = file.read_at(cx, offset, remaining, &mut bytes)
            .map_err(CapSandboxError::InheritedRead)?;
        if count == 0 {
            return Ok(bytes);
        }
    }
    Err(CapSandboxError::Manifest(ManifestError::TooLarge))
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
pub fn materialize_cap_launch_paths<'f>(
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
        Some(_) | None => None,
    };

    let publish = |bundle: PreparedCapBundle<'_>| {
        let write = |artifact: CapArtifact, bytes: &[u8]| -> Result<&'f str, CapSandboxError> {
            let file = hex_filename(&bundle.manifest_digest, artifact.extension(), frame);
            let path = Path::new(file)
                .map_err(|error| CapSandboxError::PublishPath { artifact, error })?;
            records_dir
                .publish(cx, &path, Content::bytes(bytes), Durable::No)
                .map_err(|error| CapSandboxError::Publish { artifact, error })?;
            Ok(join_abs_in(records_abs_path, file, frame))
        };
        let manifest_path = write(CapArtifact::Manifest, bundle.manifest_bytes)?;
        let seatbelt_path = if has_native_ffi && !bundle.seatbelt_sbpl.is_empty() {
            Some(write(CapArtifact::Seatbelt, bundle.seatbelt_sbpl)?)
        } else {
            None
        };
        let landlock_path = if has_native_ffi && !bundle.landlock_plan_text.is_empty() {
            Some(write(CapArtifact::Landlock, bundle.landlock_plan_text)?)
        } else {
            None
        };

        Ok(MaterializedCapPaths { manifest_path, seatbelt_path, landlock_path })
    };
    let erased = blaze_own::Erased::new(frame);
    let alloc = erased.handle();
    BrandedAlloc::scope(alloc, move |brand_alloc| {
        with_cap_bundle(
            run_kind,
            cli,
            inherited_bytes.as_ref().map(|b| b.as_slice()),
            has_native_ffi,
            brand_alloc,
            publish,
        )
    })
}

/// Injects `BLAZE_CAP_MANIFEST` (and optional Tier-2 Seatbelt/Landlock paths) into child launch
/// environment `vars`, stripping any ambient copies first so unverified env values cannot override.
pub fn apply_cap_env<'e>(
    vars: &mut blaze_run::guarded::GuardedVec<'_, (&'e str, &'e str)>,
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
    use super::{
        CapCliFlags, CapRunKind, CapSandboxError, PreparedCapBundle, build_capability_policy,
        with_cap_bundle,
    };
    use blaze_cap::{BLZCAP_MAGIC, CapPlant, CapabilityPolicy, FsAccess, NetKind, decode_blzcap};
    use blaze_own::{Alloc, BrandedAlloc, LinearGuard};

    #[test]
    fn remote_run_defaults_to_deny_all_and_local_workspace_denies_sensitive_paths() {
        let alloc = blaze_own::testing::heap().alloc();
        BrandedAlloc::scope(alloc, |ba| {

            // Remote run: deny-all.
            let Ok(remote_raw) =
                build_capability_policy(CapRunKind::RemoteRun, CapCliFlags::EMPTY, None, ba)
            else {
                panic!("remote policy build");
            };
            let remote = LinearGuard::new(remote_raw, |p: CapabilityPolicy<'_>| p.free(ba));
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
                ba,
            ) else {
                panic!("local policy build");
            };
            let local = LinearGuard::new(local_raw, |p: CapabilityPolicy<'_>| p.free(ba));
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
        BrandedAlloc::scope(alloc, |ba| {
            let cli = CapCliFlags {
                allow_read: &["/tmp/in,/var/in"],
                allow_write: &["/tmp/out"],
                allow_net: &["api.github.com:443,*.example.com:8000-8080,loopback,10.0.0.0/8:9000"],
                allow_env: &["RUST_LOG,APP_MODE"],
                allow_run: &["git,rg"],
                allow_all: false,
            };
            let Ok(policy_raw) =
                build_capability_policy(CapRunKind::RemoteRun, cli, None, ba)
            else {
                panic!("cli policy build");
            };
            let policy = LinearGuard::new(policy_raw, |p: CapabilityPolicy<'_>| p.free(ba));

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
                build_capability_policy(CapRunKind::RemoteRun, allow_all_cli, None, ba)
            else {
                panic!("allow-all policy");
            };
            let all = LinearGuard::new(all_raw, |p: CapabilityPolicy<'_>| p.free(ba));
            assert!(all.allow_all);
            assert!(all.evaluate_fs(FsAccess::ReadWrite, "/tmp/anything", CapPlant::None).is_ok());
            assert!(all.evaluate_net(NetKind::Connect, "example.com", 443, CapPlant::None).is_ok());
            assert!(all.evaluate_proc("bash").is_ok());
        });
    }

    #[test]
    fn monotone_attenuation_and_blzcap_manifest_and_os_profile_synthesis() {
        let alloc = blaze_own::testing::heap().alloc();
        BrandedAlloc::scope(alloc, |ba| {

            // Parent ceiling allows only reading `/work/app` and connecting to `api.github.com:443`.
            let parent_cli = CapCliFlags {
                allow_read: &["/work/app"],
                allow_net: &["api.github.com:443"],
                ..CapCliFlags::EMPTY
            };
            let check_parent = |parent: PreparedCapBundle<'_>| {
                assert_eq!(parent.manifest_bytes.get(..8), Some(&BLZCAP_MAGIC[..]));
                assert!(parent.seatbelt_sbpl.is_empty());
                assert!(parent.landlock_plan_text.is_empty());

                // A child requesting all capabilities still inherits the parent ceiling.
                with_cap_bundle(
                    CapRunKind::LocalWorkspace { workspace_root: "/work/app" },
                    CapCliFlags { allow_all: true, ..CapCliFlags::EMPTY },
                    Some(parent.manifest_bytes),
                    true,
                    ba,
                    |child| check_child(child, ba),
                )
            };
            if with_cap_bundle(CapRunKind::RemoteRun, parent_cli, None, false, ba, check_parent).is_err() {
                panic!("parent or child bundle");
            }
        });

        fn check_child(
            child_bundle: PreparedCapBundle<'_>,
            ba: &BrandedAlloc<'_, Alloc<'_>>,
        ) -> Result<(), CapSandboxError> {
            // Decode child's emitted `.blzcap` manifest and verify it cannot escape parent ceiling.
            let Ok(verified) = decode_blzcap(child_bundle.manifest_bytes, ba) else {
                panic!("decode child blzcap");
            };
            let child_pol = LinearGuard::new(verified.into_policy(), |p: CapabilityPolicy<'_>| {
                p.free(ba);
            });
            assert!(!child_pol.allow_all);
            assert!(child_pol.evaluate_fs(FsAccess::Read, "/work/app/data.txt", CapPlant::None).is_ok());
            assert!(child_pol.evaluate_fs(FsAccess::Write, "/work/app/data.txt", CapPlant::None).is_err());
            assert!(child_pol.evaluate_fs(FsAccess::Read, "/etc/passwd", CapPlant::None).is_err());
            assert!(child_pol.evaluate_net(NetKind::Connect, "api.github.com", 443, CapPlant::None).is_ok());
            assert!(child_pol.evaluate_net(NetKind::Connect, "evil.example.com", 443, CapPlant::None).is_err());

            // Native FFI triggers Tier-2 OS Seatbelt + Landlock synthesis.
            let Ok(sbpl_str) = core::str::from_utf8(child_bundle.seatbelt_sbpl) else {
                panic!("sbpl utf8");
            };
            assert!(sbpl_str.contains("(version 1)"));
            assert!(sbpl_str.contains("(deny default)"));
            assert!(sbpl_str.contains("/work/app"));

            let Ok(ll_str) = core::str::from_utf8(child_bundle.landlock_plan_text) else {
                panic!("landlock utf8");
            };
            assert!(ll_str.contains("landlock abi=v"));
            assert!(ll_str.contains("/work/app"));
            Ok(())
        }
    }
}
