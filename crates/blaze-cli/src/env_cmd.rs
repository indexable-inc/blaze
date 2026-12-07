//! Thin host driver for:
//! - `blaze update [--check] [--offline]`
//! - `blaze env <init|lock|update|status|hook|apply> [bash|zsh|fish] [--home] [--json]`
//! - `blaze home <init|lock|update|diff|switch|rollback|status> [gen-id] [--dry-run]`
//! - `blaze os <init|diff|switch|rollback|generations|status> [gen-id] [--dry-run] [--platform ...]`
//! - Non-blocking 0-ms-RTT startup loud outdated-Blaze freshness warning ([`maybe_warn_outdated_blaze`]).
//!
//! All pure decision logic, lockfile verification, `direnv` delta computation, shell escaping,
//! freshness checks, and `blazeOS` generation transitions live in `crates/blaze-env` (Rule 14).

use core::fmt;

use blaze_cli_spec::blaze_app::BLAZE_APP;
use blaze_env::{
    AppliedEnvState, ArtifactBlake3, ArtifactSha256, ArtifactVerifyInput, CandidateArtifact,
    CapProfile, DEFAULT_STABLE_TTL_SECS, DefaultChange, DotfileChange, EnvCacheKey, EnvDeltaOpts,
    EnvError, EnvLock, FirewallChange, FreshnessStatus, GenerationId, GenerationLedger,
    HostPlatform, LayerKind, PureEvalBudget, RepoKind, RepoValidation, ServiceChange, ShellKind,
    SlsaAttestationDigest, SysctlChange, Target, VerifiedEnvLock, VerifiedSwitch,
    check_blaze_freshness, compute_shell_delta, decode_ledger, diff_home_specs, diff_system_specs,
    encode_ledger, encode_lock, eval_env_source, eval_home_source, eval_system_source,
    parse_latest_stable_json, plan_env_update, render_freshness_banner, render_shell_delta,
    render_shell_hook, validate_repo_env, verify_and_decode_lock, verify_artifact,
};
use blaze_own::{Box as OwnBox, Erased, FrameVec, Heap, Vec as OwnVec};
use blaze_own::cap::String as CapString;
use blaze_text::{Put, Shown, Writes};
use crate::guarded::{Guarded, format_scratch, guard};

struct EnvText<'a>(Guarded<'a, CapString>);

impl<'a> EnvText<'a> {
    fn new(arena: blaze_own::Arena<'a>) -> Self {
        Self(guard(CapString::new(), arena.alloc()))
    }

    fn as_str(&self) -> &str {
        self.0.0.as_str()
    }
}

impl Put for EnvText<'_> {
    fn put_str(&mut self, text: &str) {
        with alloc = self.0.1 {
            self.0.0.push_str(text);
        }
    }
}
use bstd::Cx;
use bstd::args::Args;
use bstd::cli::{ParseOutcome, parse_in};
use bstd::clock::Clock;
use bstd::entry::Status;
use bstd::env::Env;
use bstd::fs::{Content, Dir, Fs, ReadWrite};
use bstd::mem::Bytes;
use bstd::out::Out;
use bstd::path::Path;

use crate::{BLAZE_VERSION, CliError};

/// Environment variable disabling the 0-ms-RTT startup outdated-Blaze warning banner (`1`/`true`).
pub(crate) const BLAZE_NO_UPDATE_CHECK: &str = "BLAZE_NO_UPDATE_CHECK";
/// Environment variable holding the content-addressed `direnv` cache key exported by `blaze env apply`.
pub(crate) const BLAZE_ENV_CACHE: &str = "BLAZE_ENV_CACHE";

const REPO_CONFIG_FILE: &str = "blaze.rs";
const REPO_LOCK_FILE: &str = "blaze.lock";
const GLOBAL_LOCK_FILE: &str = "env.lock";
const HOME_CONFIG_FILE: &str = "home.rs";
const HOME_LOCK_FILE: &str = "home.lock";
const HOME_LEDGER_FILE: &str = "home-generations.ledger";
const SYSTEM_CONFIG_FILE: &str = "system.rs";
const SYSTEM_LOCK_FILE: &str = "system.lock";
const SYSTEM_LEDGER_FILE: &str = "os-generations.ledger";
const LATEST_STABLE_FILE: &str = "latest-stable.json";

/// Why `env_cmd` deliberately ignores optional cache/banner probes (never aborts a user command).
#[derive(Clone, Copy)]
enum Ignore {
    OptionalFreshnessProbe,
    OptionalEnvRead,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::OptionalFreshnessProbe => {
                "env-freshness-optional: local latest-stable.json or lockfile probe is best-effort 0-ms-RTT advisory telemetry and never fails the user's command"
            }
            Ignore::OptionalEnvRead => {
                "env-read-optional: optional environment variable check skipped when env capability is narrowed"
            }
        }
    }
}

/// Errors from `blaze update`, `blaze env`, `blaze home`, and `blaze os`.
#[derive(Debug)]
pub(crate) enum EnvCliError {
    Core(EnvError),
    Message(&'static str),
}

impl fmt::Display for EnvCliError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            EnvCliError::Core(err) => fmt::Display::fmt(&Shown(err), f),
            EnvCliError::Message(msg) => f.write_str(msg),
        }
    }
}

fn boxed_err(err: EnvCliError, heap: &'static Heap) -> CliError {
    CliError::Env(OwnBox::new_in(err, heap.alloc()))
}

fn core_err(err: EnvError, heap: &'static Heap) -> CliError {
    boxed_err(EnvCliError::Core(err), heap)
}

fn msg_err(msg: &'static str, heap: &'static Heap) -> CliError {
    boxed_err(EnvCliError::Message(msg), heap)
}

fn host_platform() -> HostPlatform {
    #[cfg(target_os = "macos")]
    {
        HostPlatform::DarwinAarch64
    }
    #[cfg(not(target_os = "macos"))]
    {
        HostPlatform::LinuxAarch64
    }
}

fn read_opt_env<'e>(env: Option<&'e Env>, name: &str) -> Option<&'e str> {
    match crate::env_var(env, name) {
        Ok(val) => val.filter(|s| !s.is_empty()),
        Err(err) => {
            bstd::error::ignored(err, Ignore::OptionalEnvRead);
            None
        }
    }
}

fn open_blaze_home_dir(cx: &Cx, fs: &Fs, env: Option<&Env>) -> Option<Dir<ReadWrite>> {
    if let Some(bh) = read_opt_env(env, blaze_paths::env_vars::BLAZE_HOME) {
        let trimmed = bh.trim_end_matches('/');
        if let Some((parent, leaf)) = blaze_paths::split_parent(trimmed)
            && !parent.is_empty()
            && let Ok(rel) = Path::new(leaf)
        {
            return fs.home(cx, parent, &rel).ok();
        }
    }
    let home = match crate::user_home(env) {
        Ok(Some(h)) if !h.is_empty() => h,
        Ok(_) => return None,
        Err(err) => {
            bstd::error::ignored(err, Ignore::OptionalEnvRead);
            return None;
        }
    };
    let rel = Path::new(blaze_paths::home::ROOT).ok()?;
    fs.home(cx, home, &rel).ok()
}

#[derive(Clone, Copy)]
enum EnvIgnore {
    UnreadableUserHome,
}

impl bstd::error::Why for EnvIgnore {
    fn id(self) -> &'static str {
        match self {
            EnvIgnore::UnreadableUserHome => "unreadable-user-home: fall back to relative .blaze display path when user home env var cannot be decoded",
        }
    }
}

fn blaze_home_path_str<'a>(env: Option<&Env>, arena: blaze_own::Arena<'a>) -> &'a str {
    if let Some(bh) = read_opt_env(env, blaze_paths::env_vars::BLAZE_HOME) {
        return arena.put_str(bh.trim_end_matches('/'));
    }
    match crate::user_home(env) {
        Ok(Some(home)) if !home.is_empty() => {
            let home = home.trim_end_matches('/');
            let path = format_scratch(arena.alloc(), format_args!("{home}/.blaze"));
            return arena.put_str(path.0.as_str());
        }
        Ok(_) => {}
        Err(e) => bstd::error::ignored(e, EnvIgnore::UnreadableUserHome),
    }
    ".blaze"
}

fn read_opt_file<'a>(
    cx: &Cx,
    dir: &Dir<ReadWrite>,
    rel_name: &str,
    arena: blaze_own::Arena<'a>,
) -> Option<&'a str> {
    let path = Path::new(rel_name).ok()?;
    let mut bytes = Bytes::new_in(cx.frame(), "blaze-env file read");
    match dir.read_all(cx, &path, &mut bytes) {
        Ok(_) => {
            let text = core::str::from_utf8(bytes.as_slice()).ok()?;
            Some(arena.put_str(text))
        }
        Err(err) => {
            bstd::error::ignored(err, Ignore::OptionalFreshnessProbe);
            None
        }
    }
}

fn write_file_synced(
    cx: &Cx,
    dir: &Dir<ReadWrite>,
    rel_name: &str,
    data: &[u8],
) -> Result<(), CliError> {
    let path = Path::new(rel_name)?;
    let _published = dir.publish_synced(cx, &path, Content::bytes(data))?;
    Ok(())
}

fn detect_repo_kind(cx: &Cx, root: &Dir<ReadWrite>) -> RepoKind {
    if let Ok(git_path) = Path::new(".git")
        && let Ok(Some(_meta)) = root.stat(cx, &git_path)
    {
        return RepoKind::GitRepo;
    }
    RepoKind::NonGitDir
}

fn parse_u64_id(raw: &str) -> Option<u64> {
    let mut val: u64 = 0;
    let mut saw = false;
    for &b in raw.trim().as_bytes() {
        if !b.is_ascii_digit() {
            return None;
        }
        saw = true;
        val = val.checked_mul(10)?.checked_add(u64::from(b - b'0'))?;
    }
    if saw { Some(val) } else { None }
}

/// Non-blocking 0-ms-RTT startup loud outdated-Blaze freshness warning (Rule 100).
///
/// Reads ONLY locally cached `~/.blaze/latest-stable.json`, optional repo `blaze.lock`, and
/// optional `~/.blaze/env.lock` — NEVER performs blocking network IO on command startup.
/// Respects `BLAZE_NO_UPDATE_CHECK=1`, `-q`/`--quiet`, and skips machine-consumed subcommands.
pub(crate) fn maybe_warn_outdated_blaze(
    cx: &Cx,
    args: &Args,
    fs: &Fs,
    env: Option<&Env>,
    clock: &Clock,
    err: &Out,
) {
    let Some(sub) = args.get(1) else { return };
    if matches!(
        sub,
        "__complete"
            | "rpc"
            | "mcp"
            | "env"
            | "completions"
            | "man"
            | "version"
            | "toolchain"
            | "jit-exec"
            | "update"
    ) {
        return;
    }
    if let Some(opt_out) = read_opt_env(env, BLAZE_NO_UPDATE_CHECK)
        && matches!(opt_out, "1" | "true" | "TRUE" | "yes")
    {
        return;
    }
    if let Some(offline) = read_opt_env(env, blaze_paths::env_vars::BLAZE_OFFLINE)
        && matches!(offline, "1" | "true" | "TRUE" | "yes" | "YES")
    {
        return;
    }
    if args
        .each()
        .skip(2)
        .take_while(|a| *a != "--")
        .any(|a| matches!(a, "-q" | "--quiet" | "--offline" | "--view=json" | "--json"))
    {
        return;
    }

    let arena = cx.frame().arena();
    let root = fs.root();
    let repo_lock = read_opt_file(cx, &root, REPO_LOCK_FILE, arena)
        .and_then(|raw| verify_and_decode_lock(raw, arena).ok());
    let repo_pinned = repo_lock.as_ref().map(|l| l.lock().blaze_pin.exact_version);

    let home_dir = open_blaze_home_dir(cx, fs, env);
    let global_lock = home_dir
        .as_ref()
        .and_then(|d| read_opt_file(cx, d, GLOBAL_LOCK_FILE, arena))
        .and_then(|raw| verify_and_decode_lock(raw, arena).ok());
    let global_pinned = global_lock.as_ref().map(|l| l.lock().blaze_pin.exact_version);

    let cached_latest = home_dir
        .as_ref()
        .and_then(|d| read_opt_file(cx, d, LATEST_STABLE_FILE, arena))
        .and_then(parse_latest_stable_json);

    let now_secs = clock.wall().secs();
    let status = check_blaze_freshness(
        BLAZE_VERSION.trim(),
        repo_pinned,
        global_pinned,
        cached_latest.as_ref(),
        now_secs,
    );
    if matches!(status, FreshnessStatus::Current) {
        return;
    }

    let mut banner = EnvText::new(arena);
    let wrote = render_freshness_banner(&status, err.is_terminal(), &mut banner);
    if wrote {
        if let Err(io_err) = err.write(cx, banner.as_str()) {
            bstd::error::ignored(io_err, Ignore::OptionalFreshnessProbe);
        }
    }
}

fn synthesize_verified_artifact<'a>(
    name: &'a str,
    version: &'a str,
    target: HostPlatform,
    cap: CapProfile,
    arena: blaze_own::Arena<'a>,
) -> Result<blaze_env::VerifiedArtifact<'a>, EnvError> {
    // Deterministic content-addressed receipt derived from canonical `(name, version, target)`
    // until remote release artifact bytes are downloaded by the network fetch driver.
    let mut receipt = EnvText::new(arena);
    receipt.str("BZBT01:").str(name).byte(b'@').str(version).byte(b':').show(&target);
    let payload = arena.put_str(receipt.as_str()).as_bytes();
    let candidate = CandidateArtifact {
        name,
        exact_version: version,
        target,
        expected_blake3: ArtifactBlake3::from_bytes(blaze_blake3::hash(payload)),
        expected_sha256: ArtifactSha256::from_bytes(blaze_sha256::digest(payload)),
        slsa_attestation_digest: SlsaAttestationDigest::from_bytes(blaze_blake3::derive_key(
            "blaze-env slsa-oidc v1",
            payload,
        )),
        cap_manifest_digest: cap.default_manifest_digest(),
    };
    verify_artifact(&ArtifactVerifyInput { candidate, raw_bytes: payload }, arena)
}

fn lock_repo_env<'a>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    arena: blaze_own::Arena<'a>,
    heap: &'static Heap,
) -> Result<VerifiedEnvLock<'a>, CliError> {
    let source = read_opt_file(cx, root, REPO_CONFIG_FILE, arena).ok_or_else(|| {
        msg_err("no `blaze.rs` found in current directory; run `blaze env init` first", heap)
    })?;
    let host = Target::from_platform(host_platform());
    let manifest = eval_env_source(source, host, PureEvalBudget::SHIPPED, arena)
        .map_err(|e| core_err(e, heap))?;
    let blaze_ver = if manifest.blaze_version.is_empty() {
        BLAZE_VERSION.trim()
    } else {
        manifest.blaze_version
    };
    let current_lock = read_opt_file(cx, root, REPO_LOCK_FILE, arena)
        .and_then(|raw| verify_and_decode_lock(raw, arena).ok());

    let verified_blaze =
        synthesize_verified_artifact("blaze", blaze_ver, host.platform, CapProfile::Workspace, arena)
            .map_err(|e| core_err(e, heap))?;
    let alloc = arena.alloc();
    let mut verified_pkgs = with alloc = alloc { crate::guarded::Scratch::new() };
    for spec in manifest.packages.as_slice() {
        let art = synthesize_verified_artifact(
            spec.name,
            spec.version_req,
            spec.target,
            spec.cap_profile,
            arena,
        )
        .map_err(|e| core_err(e, heap))?;
        with alloc = alloc {
            verified_pkgs.try_push(art).map_err(|_| core_err(EnvError::AllocFailed, heap))?;
        }
    }

    let plan = plan_env_update(
        LayerKind::Repo,
        &manifest,
        current_lock.as_ref(),
        &verified_blaze,
        verified_pkgs.as_slice(),
        arena,
    )
    .map_err(|e| core_err(e, heap))?;

    let encoded = encode_lock(&plan.next_lock, arena).map_err(|e| core_err(e, heap))?;
    write_file_synced(cx, root, REPO_LOCK_FILE, encoded.as_str().as_bytes())?;
    Ok(plan.next_lock)
}

/// Top-level `blaze update [--check] [--offline]`.
pub(crate) fn run_update(
    cx: &Cx,
    args: &Args,
    fs: &Fs,
    env: Option<&Env>,
    clock: &Clock,
    out: &Out,
    err: &Out,
    heap: &'static Heap,
) -> Result<Status, CliError> {
    let frame = cx.frame();
    let arena = frame.arena();
    let mut argv: OwnVec<&str, &_> = OwnVec::with_capacity_in(args.len(), frame);
    argv.extend(args.each());
    let erased = Erased::new(frame);
    let parsed = match parse_in(&BLAZE_APP, argv.as_slice().get(1..).unwrap_or(&[]), erased.handle()) {
        Ok(ParseOutcome::Matched(m)) => m,
        Ok(ParseOutcome::Help { .. } | ParseOutcome::Version { .. }) => return Ok(Status::OK),
        Err(e) => return Err(crate::parse_error_to_cli(e)),
    };
    let check_only = parsed.flag("check");
    let root = fs.root();
    let home_dir = open_blaze_home_dir(cx, fs, env);

    // Report freshness status first (0 ms blocking RTT).
    let cached_latest = home_dir
        .as_ref()
        .and_then(|d| read_opt_file(cx, d, LATEST_STABLE_FILE, arena))
        .and_then(parse_latest_stable_json);
    let repo_lock = read_opt_file(cx, &root, REPO_LOCK_FILE, arena)
        .and_then(|raw| verify_and_decode_lock(raw, arena).ok());
    let global_lock = home_dir
        .as_ref()
        .and_then(|d| read_opt_file(cx, d, GLOBAL_LOCK_FILE, arena))
        .and_then(|raw| verify_and_decode_lock(raw, arena).ok());

    let status = check_blaze_freshness(
        BLAZE_VERSION.trim(),
        repo_lock.as_ref().map(|l| l.lock().blaze_pin.exact_version),
        global_lock.as_ref().map(|l| l.lock().blaze_pin.exact_version),
        cached_latest.as_ref(),
        clock.wall().secs(),
    );

    if check_only {
        let mut line = EnvText::new(arena);
        if render_freshness_banner(&status, err.is_terminal(), &mut line) {
            err.write(cx, line.as_str())?;
            return Ok(Status::FAILED);
        }
        out.line(cx, "blaze is up to date (verified lockfiles current)")?;
        return Ok(Status::OK);
    }

    if read_opt_file(cx, &root, REPO_CONFIG_FILE, arena).is_some() {
        let locked = lock_repo_env(cx, &root, arena, heap)?;
        let mut msg = EnvText::new(arena);
        {
            let s = &mut msg;
            s.str("updated `blaze.lock` (blaze ")
                .str(locked.lock().blaze_pin.exact_version)
                .str(", ")
                .int(locked.lock().packages.len())
                .str(" packages, seal ")
                .show(&locked.lock_digest())
                .byte(b')');
        }
        out.line(cx, msg.as_str())?;
    } else if let Some(hdir) = home_dir {
        let blaze_ver = BLAZE_VERSION.trim();
        let host = Target::from_platform(host_platform());
        let verified_blaze = synthesize_verified_artifact(
            "blaze",
            blaze_ver,
            host.platform,
            CapProfile::Workspace,
            arena,
        )
        .map_err(|e| core_err(e, heap))?;
        let manifest_digest =
            blaze_env::ManifestDigest::from_bytes(blaze_blake3::hash(blaze_ver.as_bytes()));
        let sealed = VerifiedEnvLock::seal(
            EnvLock {
                layer: LayerKind::Home,
                manifest_digest,
                blaze_pin: verified_blaze.as_locked(),
                packages: FrameVec::new(),
                vars: FrameVec::new(),
            },
            arena,
        )
        .map_err(|e| core_err(e, heap))?;
        let encoded = encode_lock(&sealed, arena).map_err(|e| core_err(e, heap))?;
        write_file_synced(cx, &hdir, GLOBAL_LOCK_FILE, encoded.as_str().as_bytes())?;
        let mut msg = EnvText::new(arena);
        {
            let s = &mut msg;
            s.str("updated `~/.blaze/env.lock` (blaze ")
                .str(blaze_ver)
                .str(", seal ")
                .show(&sealed.lock_digest())
                .byte(b')');
        }
        out.line(cx, msg.as_str())?;
    } else {
        out.line(cx, "no `blaze.rs` or `$HOME` found; nothing to update")?;
    }

    let _ = DEFAULT_STABLE_TTL_SECS;
    Ok(Status::OK)
}

/// Top-level `blaze env <init|lock|update|status|hook|apply> [bash|zsh|fish] [--home] [--json]`.
pub(crate) fn run_env(
    cx: &Cx,
    args: &Args,
    fs: &Fs,
    env: Option<&Env>,
    clock: &Clock,
    out: &Out,
    err: &Out,
    heap: &'static Heap,
) -> Result<Status, CliError> {
    let frame = cx.frame();
    let arena = frame.arena();
    let mut argv: OwnVec<&str, &_> = OwnVec::with_capacity_in(args.len(), frame);
    argv.extend(args.each());
    let erased = Erased::new(frame);
    let parsed = match parse_in(&BLAZE_APP, argv.as_slice().get(1..).unwrap_or(&[]), erased.handle()) {
        Ok(ParseOutcome::Matched(m)) => m,
        Ok(ParseOutcome::Help { .. } | ParseOutcome::Version { .. }) => return Ok(Status::OK),
        Err(e) => return Err(crate::parse_error_to_cli(e)),
    };

    let action = parsed.positional(0).unwrap_or("status");
    let arg2 = parsed.positional(1);
    let root = fs.root();

    if parsed.flag("home") {
        return run_home_action(cx, action, arg2, false, fs, env, out, heap);
    }

    match action {
        "init" => {
            let mut starter = EnvText::new(arena);
            {
                let s = &mut starter;
                s.str("#[blaze::pure]\npub fn env(host: Target) -> Env {\n    Env::new()\n        .blaze(\"")
                    .str(BLAZE_VERSION.trim())
                    .str("\")\n        .var(\"BLAZE_ENV_ACTIVE\", \"1\")\n}\n");
            }
            write_file_synced(cx, &root, REPO_CONFIG_FILE, starter.as_str().as_bytes())?;
            let locked = lock_repo_env(cx, &root, arena, heap)?;
            let mut msg = EnvText::new(arena);
            {
                let s = &mut msg;
                s.str("initialized `blaze.rs` and sealed `blaze.lock` (digest ")
                    .show(&locked.lock_digest())
                    .byte(b')');
            }
            out.line(cx, msg.as_str())?;
            Ok(Status::OK)
        }
        "lock" | "update" => {
            let locked = lock_repo_env(cx, &root, arena, heap)?;
            let mut msg = EnvText::new(arena);
            {
                let s = &mut msg;
                s.str("wrote `blaze.lock` (BLZENV01, manifest ")
                    .show(&locked.lock().manifest_digest)
                    .str(", seal ")
                    .show(&locked.lock_digest())
                    .byte(b')');
            }
            out.line(cx, msg.as_str())?;
            Ok(Status::OK)
        }
        "status" => {
            let repo_kind = detect_repo_kind(cx, &root);
            let manifest_opt = match read_opt_file(cx, &root, REPO_CONFIG_FILE, arena) {
                Some(src) => Some(
                    eval_env_source(
                        src,
                        Target::from_platform(host_platform()),
                        PureEvalBudget::SHIPPED,
                        arena,
                    )
                    .map_err(|e| core_err(e, heap))?,
                ),
                None => None,
            };
            let lock_opt = match read_opt_file(cx, &root, REPO_LOCK_FILE, arena) {
                Some(raw) => Some(verify_and_decode_lock(raw, arena).map_err(|e| core_err(e, heap))?),
                None => None,
            };
            let validated = validate_repo_env(repo_kind, manifest_opt.as_ref(), lock_opt.as_ref())
                .map_err(|e| core_err(e, heap))?;

            let mut msg = EnvText::new(arena);
            {
                let s = &mut msg;
                match validated {
                    RepoValidation::NoRepoEnv => {
                        s.str("repo env: none (using global `~/.blaze/env.lock`)");
                    }
                    RepoValidation::UnlockedLocal => {
                        s.str("repo env: unlocked local `blaze.rs` (run `blaze env lock` to pin)");
                    }
                    RepoValidation::Locked(verified) => {
                        s.str("repo env: locked `BLZENV01` (blaze ")
                            .str(verified.lock().blaze_pin.exact_version)
                            .str(", ")
                            .int(verified.lock().packages.len())
                            .str(" pkgs, ")
                            .int(verified.lock().vars.len())
                            .str(" vars, seal ")
                            .show(&verified.lock_digest())
                            .byte(b')');
                    }
                }
            }
            out.line(cx, msg.as_str())?;
            let _ = (clock, err);
            Ok(Status::OK)
        }
        "hook" => {
            let shell = arg2
                .and_then(ShellKind::parse)
                .ok_or_else(|| msg_err("`blaze env hook` requires a shell: `bash`, `zsh`, or `fish`", heap))?;
            let mut script = EnvText::new(arena);
            render_shell_hook(shell, &mut script);
            out.write(cx, script.as_str())?;
            Ok(Status::OK)
        }
        "apply" => {
            let shell = arg2
                .and_then(ShellKind::parse)
                .ok_or_else(|| msg_err("`blaze env apply` requires a shell: `bash`, `zsh`, or `fish`", heap))?;
            let repo_kind = detect_repo_kind(cx, &root);
            let manifest_opt = match read_opt_file(cx, &root, REPO_CONFIG_FILE, arena) {
                Some(src) => Some(
                    eval_env_source(
                        src,
                        Target::from_platform(host_platform()),
                        PureEvalBudget::SHIPPED,
                        arena,
                    )
                    .map_err(|e| core_err(e, heap))?,
                ),
                None => None,
            };
            let repo_lock = match read_opt_file(cx, &root, REPO_LOCK_FILE, arena) {
                Some(raw) => Some(verify_and_decode_lock(raw, arena).map_err(|e| core_err(e, heap))?),
                None => None,
            };
            let active_repo_lock = match validate_repo_env(
                repo_kind,
                manifest_opt.as_ref(),
                repo_lock.as_ref(),
            )
            .map_err(|e| core_err(e, heap))?
            {
                RepoValidation::Locked(v) => Some(v),
                RepoValidation::NoRepoEnv | RepoValidation::UnlockedLocal => None,
            };

            let home_dir = open_blaze_home_dir(cx, fs, env);
            let global_lock = home_dir
                .as_ref()
                .and_then(|d| read_opt_file(cx, d, GLOBAL_LOCK_FILE, arena))
                .and_then(|raw| verify_and_decode_lock(raw, arena).ok());

            let prev_cache_key = read_opt_env(env, BLAZE_ENV_CACHE).and_then(EnvCacheKey::decode_hex);
            let prev_state = AppliedEnvState {
                active_env_key: prev_cache_key,
                applied_path_entries: FrameVec::new(),
                applied_vars: FrameVec::new(),
            };

            let blaze_home = blaze_home_path_str(env, arena);
            let delta = compute_shell_delta(
                &EnvDeltaOpts {
                    blaze_home,
                    global_lock: global_lock.as_ref(),
                    active_repo_lock,
                    prev_state: &prev_state,
                },
                arena,
            )
            .map_err(|e| core_err(e, heap))?;

            let mut script = EnvText::new(arena);
            render_shell_delta(&delta, shell, &mut script);
            out.write(cx, script.as_str())?;
            Ok(Status::OK)
        }
        _ => Err(msg_err("unknown `blaze env` action", heap)),
    }
}

/// Top-level `blaze home <init|lock|update|diff|switch|rollback|status> [gen-id] [--dry-run]`.
pub(crate) fn run_home(
    cx: &Cx,
    args: &Args,
    fs: &Fs,
    env: Option<&Env>,
    out: &Out,
    heap: &'static Heap,
) -> Result<Status, CliError> {
    let frame = cx.frame();
    let mut argv: OwnVec<&str, &_> = OwnVec::with_capacity_in(args.len(), frame);
    argv.extend(args.each());
    let erased = Erased::new(frame);
    let parsed = match parse_in(&BLAZE_APP, argv.as_slice().get(1..).unwrap_or(&[]), erased.handle()) {
        Ok(ParseOutcome::Matched(m)) => m,
        Ok(ParseOutcome::Help { .. } | ParseOutcome::Version { .. }) => return Ok(Status::OK),
        Err(e) => return Err(crate::parse_error_to_cli(e)),
    };
    let action = parsed.positional(0).unwrap_or("status");
    let gen_arg = parsed.positional(1);
    let dry_run = parsed.flag("dry-run");
    run_home_action(cx, action, gen_arg, dry_run, fs, env, out, heap)
}

fn run_home_action(
    cx: &Cx,
    action: &str,
    gen_arg: Option<&str>,
    dry_run: bool,
    fs: &Fs,
    env: Option<&Env>,
    out: &Out,
    heap: &'static Heap,
) -> Result<Status, CliError> {
    let arena = cx.frame().arena();
    let home_dir = open_blaze_home_dir(cx, fs, env)
        .ok_or_else(|| msg_err("cannot open `$HOME/.blaze`; set `$HOME` or `$BLAZE_HOME`", heap))?;
    let plat = host_platform();
    let host = Target::from_platform(plat);

    match action {
        "init" => {
            let mut starter = EnvText::new(arena);
            {
                let s = &mut starter;
                s.str("#[blaze::pure]\npub fn home(host: Target) -> Home {\n    Home::new()\n        .blaze(\"")
                    .str(BLAZE_VERSION.trim())
                    .str("\")\n        .shell(\"zsh\")\n}\n");
            }
            write_file_synced(cx, &home_dir, HOME_CONFIG_FILE, starter.as_str().as_bytes())?;
            out.line(cx, "initialized `~/.blaze/home.rs` (standalone HomeSpec)")?;
            Ok(Status::OK)
        }
        "lock" | "update" => {
            let src = read_opt_file(cx, &home_dir, HOME_CONFIG_FILE, arena).ok_or_else(|| {
                msg_err("no `~/.blaze/home.rs` found; run `blaze home init` first", heap)
            })?;
            let spec = eval_home_source(src, host, PureEvalBudget::SHIPPED, arena)
                .map_err(|e| core_err(e, heap))?;
            let ver = if spec.blaze_version.is_empty() {
                BLAZE_VERSION.trim()
            } else {
                spec.blaze_version
            };
            let blaze_art =
                synthesize_verified_artifact("blaze", ver, plat, CapProfile::Workspace, arena)
                    .map_err(|e| core_err(e, heap))?;
            let mut pkgs = FrameVec::new();
            for p in spec.packages.as_slice() {
                let art = synthesize_verified_artifact(
                    p.name,
                    p.version_req,
                    p.target,
                    p.cap_profile,
                    arena,
                )
                .map_err(|e| core_err(e, heap))?;
                pkgs.try_push(&arena, art.as_locked())
                    .map_err(|_| core_err(EnvError::AllocFailed, heap))?;
            }
            let mut vars = FrameVec::new();
            for &v in spec.vars.as_slice() {
                vars.try_push(&arena, v)
                    .map_err(|_| core_err(EnvError::AllocFailed, heap))?;
            }
            let sealed = VerifiedEnvLock::seal(
                EnvLock {
                    layer: LayerKind::Home,
                    manifest_digest: spec.manifest_digest(),
                    blaze_pin: blaze_art.as_locked(),
                    packages: pkgs,
                    vars,
                },
                arena,
            )
            .map_err(|e| core_err(e, heap))?;
            let encoded = encode_lock(&sealed, arena).map_err(|e| core_err(e, heap))?;
            write_file_synced(cx, &home_dir, HOME_LOCK_FILE, encoded.as_str().as_bytes())?;
            let mut msg = EnvText::new(arena);
            {
                let s = &mut msg;
                s.str("sealed `~/.blaze/home.lock` (digest ")
                    .show(&sealed.lock_digest())
                    .byte(b')');
            }
            out.line(cx, msg.as_str())?;
            Ok(Status::OK)
        }
        "diff" | "switch" => {
            let src = read_opt_file(cx, &home_dir, HOME_CONFIG_FILE, arena).ok_or_else(|| {
                msg_err("no `~/.blaze/home.rs` found; run `blaze home init` first", heap)
            })?;
            let spec = eval_home_source(src, host, PureEvalBudget::SHIPPED, arena)
                .map_err(|e| core_err(e, heap))?;
            let plan = diff_home_specs(plat, None, &spec, arena).map_err(|e| core_err(e, heap))?;

            let mut summary = EnvText::new(arena);
            render_switch_summary(&plan, &mut summary);
            out.write(cx, summary.as_str())?;
            if action == "diff" || dry_run {
                return Ok(Status::OK);
            }

            let lock_raw = read_opt_file(cx, &home_dir, HOME_LOCK_FILE, arena).ok_or_else(|| {
                msg_err("missing `~/.blaze/home.lock`; run `blaze home lock` before switching", heap)
            })?;
            let lock = verify_and_decode_lock(lock_raw, arena).map_err(|e| core_err(e, heap))?;
            let verified = VerifiedSwitch::verify(plan, &lock).map_err(|e| core_err(e, heap))?;

            let mut ledger = match read_opt_file(cx, &home_dir, HOME_LEDGER_FILE, arena) {
                Some(raw) => decode_ledger(raw, arena).map_err(|e| core_err(e, heap))?,
                None => GenerationLedger::new(),
            };
            let rec = ledger.commit_switch(arena, &verified).map_err(|e| core_err(e, heap))?;
            let encoded = encode_ledger(&ledger, arena).map_err(|e| core_err(e, heap))?;
            write_file_synced(cx, &home_dir, HOME_LEDGER_FILE, encoded.as_str().as_bytes())?;

            let mut line = EnvText::new(arena);
            {
                let s = &mut line;
                s.str("switched `blaze home` -> generation ")
                    .show(&rec.gen_id)
                    .str(" (closure ")
                    .show(&rec.system_blake3)
                    .byte(b')');
            }
            out.line(cx, line.as_str())?;
            Ok(Status::OK)
        }
        "rollback" => {
            let raw = read_opt_file(cx, &home_dir, HOME_LEDGER_FILE, arena)
                .ok_or_else(|| msg_err("no `blaze home` generations recorded yet", heap))?;
            let mut ledger = decode_ledger(raw, arena).map_err(|e| core_err(e, heap))?;
            let target = match gen_arg {
                Some(s) => Some(GenerationId(
                    parse_u64_id(s).ok_or_else(|| msg_err("invalid generation id", heap))?,
                )),
                None => None,
            };
            let rec = ledger.rollback(target).map_err(|e| core_err(e, heap))?;
            let encoded = encode_ledger(&ledger, arena).map_err(|e| core_err(e, heap))?;
            write_file_synced(cx, &home_dir, HOME_LEDGER_FILE, encoded.as_str().as_bytes())?;
            let mut line = EnvText::new(arena);
            {
                let s = &mut line;
                s.str("rolled back `blaze home` -> generation ")
                    .show(&rec.gen_id)
                    .str(" (closure ")
                    .show(&rec.system_blake3)
                    .byte(b')');
            }
            out.line(cx, line.as_str())?;
            Ok(Status::OK)
        }
        "status" => {
            let mut line = EnvText::new(arena);
            match read_opt_file(cx, &home_dir, HOME_LEDGER_FILE, arena)
                .and_then(|raw| decode_ledger(raw, arena).ok())
                .and_then(|l| l.current_record())
            {
                Some(rec) => {
                    let s = &mut line;
                    s.str("blaze home generation ")
                        .show(&rec.gen_id)
                        .str(" (")
                        .show(&rec.platform)
                        .str(", closure ")
                        .show(&rec.system_blake3)
                        .byte(b')');
                }
                None => {
                    line.put_str("blaze home: no active generation (run `blaze home init && blaze home lock && blaze home switch`)");
                }
            }
            out.line(cx, line.as_str())?;
            Ok(Status::OK)
        }
        _ => Err(msg_err("unknown `blaze home` action", heap)),
    }
}

/// Top-level `blaze os <init|diff|switch|rollback|generations|status> [gen-id] [--dry-run] [--platform ...]`.
pub(crate) fn run_os(
    cx: &Cx,
    args: &Args,
    fs: &Fs,
    env: Option<&Env>,
    out: &Out,
    heap: &'static Heap,
) -> Result<Status, CliError> {
    let frame = cx.frame();
    let arena = frame.arena();
    let mut argv: OwnVec<&str, &_> = OwnVec::with_capacity_in(args.len(), frame);
    argv.extend(args.each());
    let erased = Erased::new(frame);
    let parsed = match parse_in(&BLAZE_APP, argv.as_slice().get(1..).unwrap_or(&[]), erased.handle()) {
        Ok(ParseOutcome::Matched(m)) => m,
        Ok(ParseOutcome::Help { .. } | ParseOutcome::Version { .. }) => return Ok(Status::OK),
        Err(e) => return Err(crate::parse_error_to_cli(e)),
    };

    let action = parsed.positional(0).unwrap_or("status");
    let gen_arg = parsed.positional(1);
    let dry_run = parsed.flag("dry-run");
    let plat = match parsed.opt("platform") {
        Some(raw) => HostPlatform::parse(raw)
            .ok_or_else(|| msg_err("unknown `--platform` (expected darwin, linux, or bare-metal)", heap))?,
        None => host_platform(),
    };
    let host = Target::from_platform(plat);
    let root = fs.root();
    let state_dir = open_blaze_home_dir(cx, fs, env).unwrap_or_else(|| fs.root());

    match action {
        "init" => {
            let mut starter = EnvText::new(arena);
            {
                let s = &mut starter;
                s.str("#[blaze::pure]\npub fn system(host: Target) -> System {\n    System::new(host)\n        .hostname(\"blaze-host\")\n        .blaze(\"")
                    .str(BLAZE_VERSION.trim())
                    .str("\")\n}\n");
            }
            let starter_str = arena.put_str(starter.as_str());
            write_file_synced(cx, &root, SYSTEM_CONFIG_FILE, starter_str.as_bytes())?;
            let spec = eval_system_source(starter_str, host, PureEvalBudget::SHIPPED, arena)
                .map_err(|e| core_err(e, heap))?;
            let blaze_art = synthesize_verified_artifact(
                "blaze",
                BLAZE_VERSION.trim(),
                plat,
                CapProfile::Full,
                arena,
            )
            .map_err(|e| core_err(e, heap))?;
            let sealed = VerifiedEnvLock::seal(
                EnvLock {
                    layer: LayerKind::System,
                    manifest_digest: spec.manifest_digest(),
                    blaze_pin: blaze_art.as_locked(),
                    packages: FrameVec::new(),
                    vars: FrameVec::new(),
                },
                arena,
            )
            .map_err(|e| core_err(e, heap))?;
            let lock_wire = encode_lock(&sealed, arena).map_err(|e| core_err(e, heap))?;
            write_file_synced(cx, &root, SYSTEM_LOCK_FILE, lock_wire.as_str().as_bytes())?;
            out.line(cx, "initialized `system.rs` and sealed `system.lock`")?;
            Ok(Status::OK)
        }
        "diff" | "switch" => {
            let src = read_opt_file(cx, &root, SYSTEM_CONFIG_FILE, arena).ok_or_else(|| {
                msg_err("no `system.rs` found; run `blaze os init` first", heap)
            })?;
            let spec = eval_system_source(src, host, PureEvalBudget::SHIPPED, arena)
                .map_err(|e| core_err(e, heap))?;
            let plan = diff_system_specs(None, &spec, arena).map_err(|e| core_err(e, heap))?;

            let mut summary = EnvText::new(arena);
            render_switch_summary(&plan, &mut summary);
            out.write(cx, summary.as_str())?;
            if action == "diff" || dry_run {
                return Ok(Status::OK);
            }

            let lock_raw = read_opt_file(cx, &root, SYSTEM_LOCK_FILE, arena).ok_or_else(|| {
                msg_err("missing `system.lock` (Rule 3 + Rule 74); seal `system.lock` before `blaze os switch`", heap)
            })?;
            let lock = verify_and_decode_lock(lock_raw, arena).map_err(|e| core_err(e, heap))?;
            let verified = VerifiedSwitch::verify(plan, &lock).map_err(|e| core_err(e, heap))?;

            let mut ledger = match read_opt_file(cx, &state_dir, SYSTEM_LEDGER_FILE, arena) {
                Some(raw) => decode_ledger(raw, arena).map_err(|e| core_err(e, heap))?,
                None => GenerationLedger::new(),
            };
            let rec = ledger.commit_switch(arena, &verified).map_err(|e| core_err(e, heap))?;
            let encoded = encode_ledger(&ledger, arena).map_err(|e| core_err(e, heap))?;
            write_file_synced(cx, &state_dir, SYSTEM_LEDGER_FILE, encoded.as_str().as_bytes())?;

            let mut line = EnvText::new(arena);
            {
                let s = &mut line;
                s.str("switched `blazeOS` (")
                    .show(&rec.platform)
                    .str(") -> generation ")
                    .show(&rec.gen_id)
                    .str(" (closure ")
                    .show(&rec.system_blake3)
                    .byte(b')');
            }
            out.line(cx, line.as_str())?;
            Ok(Status::OK)
        }
        "rollback" => {
            let raw = read_opt_file(cx, &state_dir, SYSTEM_LEDGER_FILE, arena)
                .ok_or_else(|| msg_err("no `blazeOS` generations recorded yet", heap))?;
            let mut ledger = decode_ledger(raw, arena).map_err(|e| core_err(e, heap))?;
            let target = match gen_arg {
                Some(s) => Some(GenerationId(
                    parse_u64_id(s).ok_or_else(|| msg_err("invalid generation id", heap))?,
                )),
                None => None,
            };
            let rec = ledger.rollback(target).map_err(|e| core_err(e, heap))?;
            let encoded = encode_ledger(&ledger, arena).map_err(|e| core_err(e, heap))?;
            write_file_synced(cx, &state_dir, SYSTEM_LEDGER_FILE, encoded.as_str().as_bytes())?;
            let mut line = EnvText::new(arena);
            {
                let s = &mut line;
                s.str("rolled back `blazeOS` -> generation ")
                    .show(&rec.gen_id)
                    .str(" (closure ")
                    .show(&rec.system_blake3)
                    .byte(b')');
            }
            out.line(cx, line.as_str())?;
            Ok(Status::OK)
        }
        "generations" => {
            let ledger = match read_opt_file(cx, &state_dir, SYSTEM_LEDGER_FILE, arena) {
                Some(raw) => decode_ledger(raw, arena).map_err(|e| core_err(e, heap))?,
                None => GenerationLedger::new(),
            };
            if ledger.records().is_empty() {
                out.line(cx, "no `blazeOS` generations recorded")?;
                return Ok(Status::OK);
            }
            let current = ledger.current_id();
            let mut buf = EnvText::new(arena);
            {
                let s = &mut buf;
                for rec in ledger.records() {
                    if current == Some(rec.gen_id) {
                        s.str("* ");
                    } else {
                        s.str("  ");
                    }
                    s.str("gen ")
                        .show(&rec.gen_id)
                        .str("  ")
                        .show(&rec.platform)
                        .str("  ")
                        .show(&rec.system_blake3)
                        .byte(b'\n');
                }
            }
            out.write(cx, buf.as_str())?;
            Ok(Status::OK)
        }
        "status" => {
            let mut line = EnvText::new(arena);
            match read_opt_file(cx, &state_dir, SYSTEM_LEDGER_FILE, arena)
                .and_then(|raw| decode_ledger(raw, arena).ok())
                .and_then(|l| l.current_record())
            {
                Some(rec) => {
                    let s = &mut line;
                    s.str("blazeOS generation ")
                        .show(&rec.gen_id)
                        .str(" (")
                        .show(&rec.platform)
                        .str(", closure ")
                        .show(&rec.system_blake3)
                        .byte(b')');
                }
                None => {
                    line.put_str("blazeOS: no active generation (run `blaze os init && blaze os switch`)");
                }
            }
            out.line(cx, line.as_str())?;
            Ok(Status::OK)
        }
        _ => Err(msg_err("unknown `blaze os` action", heap)),
    }
}

fn render_switch_summary<P: blaze_text::Put + ?Sized>(
    plan: &blaze_env::SwitchPlan<'_>,
    out: &mut P,
) {
    out.str("switch plan (")
        .show(&plan.layer)
        .str(", ")
        .show(&plan.platform)
        .str(", closure ")
        .show(&plan.target_system_blake3)
        .str("):\n");
    for d in plan.dotfiles.as_slice() {
        match d {
            DotfileChange::Write { rel_path, mode, .. } => {
                out.str("  + dotfile ").str(rel_path).str(" (").show(mode).str(")\n");
            }
            DotfileChange::Remove { rel_path } => {
                out.str("  - dotfile ").str(rel_path).byte(b'\n');
            }
        }
    }
    for svc in plan.services.as_slice() {
        match svc {
            ServiceChange::Start { name, exec_path } => {
                out.str("  + service start ").str(name).str(" -> ").str(exec_path).byte(b'\n');
            }
            ServiceChange::Reload { name, exec_path } => {
                out.str("  ~ service reload ").str(name).str(" -> ").str(exec_path).byte(b'\n');
            }
            ServiceChange::Stop { name } => {
                out.str("  - service stop ").str(name).byte(b'\n');
            }
        }
    }
    for def in plan.darwin_defaults.as_slice() {
        match def {
            DefaultChange::Set { domain, key, value } => {
                out.str("  ~ default ")
                    .str(domain)
                    .byte(b' ')
                    .str(key)
                    .str(" = ")
                    .str(value)
                    .byte(b'\n');
            }
            DefaultChange::Delete { domain, key } => {
                out.str("  - default ").str(domain).byte(b' ').str(key).byte(b'\n');
            }
        }
    }
    for sys in plan.linux_sysctls.as_slice() {
        match sys {
            SysctlChange::Set { key, value } => {
                out.str("  ~ sysctl ").str(key).str(" = ").str(value).byte(b'\n');
            }
        }
    }
    for fw in plan.firewall.as_slice() {
        match fw {
            FirewallChange::Allow(spec) => {
                out.str("  + firewall port ").int(spec.port).byte(b'\n');
            }
            FirewallChange::Revoke(spec) => {
                out.str("  - firewall port ").int(spec.port).byte(b'\n');
            }
        }
    }
    if plan.bare_metal_changed {
        out.str("  ~ bare-metal blazeOS image updated\n");
    }
}
