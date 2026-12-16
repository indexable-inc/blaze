//! Thin host driver for:
//! - `blaze update [--check] [--offline]`
//! - `blaze env <init|lock|update|status|hook|apply> [bash|zsh|fish] [--home] [--json]`
//! - `blaze home <init|lock|update|diff|switch|rollback|status> [gen-id] [--dry-run]`
//! - `blaze os <init|diff|switch|rollback|generations|status> [gen-id] [--dry-run] [--platform ...]`
//!
//! All pure decision logic, lockfile verification, `direnv` delta computation, shell escaping,
//! freshness checks, and `blazeOS` generation transitions live in `crates/blaze-env` (Rule 14).

#![feature(allocator_api, register_tool)]
#![register_tool(blaze)]
#![forbid(unsafe_code)]

use blaze_env::{
    AppliedEnvState, ArtifactVerifyInput, CandidateArtifact,
    CapProfile, DefaultChange, DotfileChange, EnvCacheKey, EnvDeltaOpts,
    EnvError, EnvLock, FirewallChange, GenerationId, GenerationLedger,
    HostPlatform, LayerKind, PureEvalBudget, RepoKind, RepoValidation, ServiceChange, ShellKind,
    LockedPkg, PkgSpec, SysctlChange, Target, VerifiedEnvLock, VerifiedSwitch,
    check_blaze_freshness, compute_shell_delta, decode_ledger, diff_home_specs, diff_system_specs,
    encode_ledger, encode_lock, eval_env_source, eval_home_source, eval_system_source,
    parse_latest_stable_json, plan_env_update, render_freshness_banner, render_shell_delta,
    validate_repo_env, verify_and_decode_lock, verify_artifact,
};
use blaze_own::{Alloc, Erased, Heap};
use blaze_own::cap::String as CapString;
use blaze_text::{Put, Shown, Writes};
use blaze_tool_rt::BLAZE_VERSION;
use blaze_tool_rt::cli_util::{env_var, format_usage_text};
use blaze_tool_rt::home::HomeRoot;
use blaze_tool_rt::entry;
use blaze_tool_rt::env_files::{
    GLOBAL_LOCK_FILE, LATEST_STABLE_FILE, REPO_LOCK_FILE,
};
use blaze_tool_rt::guarded::{Guarded, Scratch, guard};
use blaze_tool_rt::sibling::SiblingTool;

use bstd::Cx;
use bstd::args::Args;
use bstd::cli::{Matches, ParseOutcome};
use bstd::clock::Clock;
use bstd::entry::Status;
use bstd::env::Env;
use bstd::fs::{Content, Dir, Durable, Fs, FsKind, ReadWrite};
use bstd::mem::{Bytes, Frame, Tag};
use bstd::out::Out;
use bstd::path::Path;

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

#[global_allocator]
static HEAP: blaze_mem::counted::Counted = blaze_mem::counted::Counted;

type CliError = entry::CliError<Shown<EnvError>>;

pub fn launch(tool: SiblingTool) -> bstd::entry::Exit {
    entry::main(tool, command)
}

fn command(cx: &Cx, args: &Args, io: bstd::Io, _heap: &'static Heap) -> Result<Status, CliError> {
    let out = io.need_out()?;
    let erased = Erased::new(cx.frame());
    let parsed = match blaze_tool_rt::entry::parse(args, erased.handle())? {
        ParseOutcome::Matched(m) => m,
        ParseOutcome::Help { .. } => return entry::print_help(cx, args.get(1), &out),
        ParseOutcome::Version { .. } => {
            out.line(cx, BLAZE_VERSION.trim())?;
            return Ok(Status::OK);
        }
    };
    let fs = io.need_fs()?;
    let env = io.env();
    match parsed.active_command().name {
        "env" => run_env(cx, &parsed, &fs, env.as_ref(), &out),
        "home" => run_home_action(
            cx, parsed.positional(0).unwrap_or("status"), parsed.positional(1),
            parsed.flag("dry-run"), false, &fs, env.as_ref(), &out,
        ),
        "os" => run_os(cx, &parsed, &fs, env.as_ref(), &out),
        "update" => run_update(
            cx, &parsed, &fs, env.as_ref(), &io.need_clock()?, &out, &io.need_err()?,
        ),
        _other => Err(CliError::Usage("expected an environment command")),
    }
}

/// Environment variable holding the content-addressed `direnv` cache key exported by `blaze env apply`.
const BLAZE_ENV_CACHE: &str = "BLAZE_ENV_CACHE";

const REPO_CONFIG_FILE: &str = "blaze.rs";
const HOME_CONFIG_FILE: &str = "home.rs";
const HOME_LOCK_FILE: &str = "home.lock";
const HOME_LEDGER_FILE: &str = "home-generations.ledger";
const SYSTEM_CONFIG_FILE: &str = "system.rs";
const SYSTEM_LOCK_FILE: &str = "system.lock";
const SYSTEM_LEDGER_FILE: &str = "os-generations.ledger";

fn core_err(error: EnvError) -> CliError {
    CliError::Tool(Shown(error))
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

fn open_blaze_home_dir(
    cx: &Cx, fs: &Fs, env: Option<&Env>,
) -> Result<Option<Dir<ReadWrite>>, CliError> {
    HomeRoot::from_env(env)?
        .map(|root| root.open_private(cx, fs)
            .map_err(|err| CliError::UsageText(format_usage_text(&err))))
        .transpose()
}

// Unlike advisory startup probes, commands must reject symlinks and propagate read errors.
fn read_opt_file<'a>(
    cx: &Cx, dir: &Dir<ReadWrite>, name: &str, arena: blaze_own::Arena<'a>,
) -> Result<Option<&'a str>, CliError> {
    let mut bytes = Bytes::new_in(cx.frame(), "environment state");
    match dir.read_all_confined(cx, &Path::new(name)?, &mut bytes) {
        Ok(_) => {
            let text = core::str::from_utf8(bytes.as_slice())
                .map_err(|_| CliError::UsageText(format_usage_text(&format_args!("invalid UTF-8 in {name}"))))?;
            Ok(Some(arena.try_put_str(text).map_err(|_| core_err(EnvError::AllocFailed))?))
        }
        Err(err) if err.kind == FsKind::NotFound => Ok(None),
        Err(err) => Err(CliError::Fs(err)),
    }
}

fn initialize(cx: &Cx, dir: &Dir<ReadWrite>, name: &str, data: &[u8]) -> Result<(), CliError> {
    if !dir.publish_if_absent(cx, &Path::new(name)?, Content::bytes(data), Durable::Yes)? {
        return Err(CliError::UsageText(format_usage_text(&format_args!("refusing to overwrite {name}"))));
    }
    Ok(())
}

fn detect_repo_kind(cx: &Cx, root: &Dir<ReadWrite>) -> Result<RepoKind, CliError> {
    Ok(if root.stat(cx, &Path::new(".git")?)?.is_some() {
        RepoKind::GitRepo
    } else {
        RepoKind::NonGitDir
    })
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

// The verification API ties raw artifact bytes to the resulting lock's arena.
// Reserve separately from the task frame and release the read buffer after each pin.
fn lock_frame(needed: bool) -> Result<Option<Frame>, CliError> {
    if !needed {
        return Ok(None);
    }
    Frame::with_reserve(1 << 30, Tag::Other)
        .map(Some)
        .map_err(|err| CliError::UsageText(format_usage_text(&err)))
}

fn private_pins<'a>(
    cx: &Cx, home: &Dir<ReadWrite>, arena: blaze_own::Arena<'a>,
) -> Result<VerifiedEnvLock<'a>, CliError> {
    let raw = read_opt_file(cx, home, GLOBAL_LOCK_FILE, arena)?
        .ok_or(CliError::Usage("missing private env.lock with trusted local artifact pins"))?;
    let pins = verify_and_decode_lock(raw, arena).map_err(core_err)?;
    check_shell_lock(&pins, LayerKind::Home)?;
    Ok(pins)
}

fn valid_leaf(name: &str) -> bool {
    !matches!(name, "" | "." | "..")
        && name.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'.' | b'+'))
}

fn valid_store_path(pkg: &LockedPkg<'_>) -> bool {
    let mut hex = [0; 64];
    let digest = pkg.blake3_digest.0.encode_hex_into(&mut hex);
    let Some(key) = pkg.store_rel_path.strip_prefix("store/env/").and_then(|s| s.strip_suffix("/bin")) else {
        return false;
    };
    key.len() == 16 && digest.starts_with(key)
        && pkg.name.split('/').all(valid_leaf)
}

// A seal authenticates the lock's encoding, not the downloaded binary. Use independent
// pins from the private home and check the actual store bytes before minting a proof.
fn local_artifact<'a>(
    cx: &Cx, home: &Dir<ReadWrite>, pins: &VerifiedEnvLock<'a>,
    spec: PkgSpec<'_>,
    arena: blaze_own::Arena<'a>,
) -> Result<blaze_env::VerifiedArtifact<'a>, CliError> {
    let PkgSpec { name, version_req: version, target, cap_profile: cap, bin, .. } = spec;
    let lock = pins.lock();
    let packages = lock.packages.as_slice();
    let pkg = if name == "blaze" && lock.blaze_pin.target == target
        && lock.blaze_pin.exact_version == version
        && lock.blaze_pin.cap_manifest_digest == cap.default_manifest_digest()
    {
        &lock.blaze_pin
    } else {
        let index = packages.partition_point(|p| (p.name, p.target) < (name, target));
        packages.get(index).ok_or(CliError::Usage("missing private package pin"))?
    };
    if pkg.name != name || pkg.exact_version != version || pkg.target != target
        || pkg.cap_manifest_digest != cap.default_manifest_digest() || !valid_store_path(pkg)
    {
        return Err(CliError::UsageText(format_usage_text(&format_args!("no matching trusted local pin for {name}@{version}"))));
    }
    let leaf = if bin.is_empty() { name.rsplit('/').next().unwrap_or(name) } else { bin };
    if !valid_leaf(leaf) {
        return Err(CliError::Usage("package binary must be a single file name"));
    }
    let mut file = EnvText::new(arena);
    file.str(pkg.store_rel_path).byte(b'/').str(leaf);
    let scratch = Frame::with_reserve((512 << 20) + 1, Tag::Other)
        .map_err(|err| CliError::UsageText(format_usage_text(&err)))?;
    let mut bytes = Bytes::new_in(&scratch, "local artifact");
    let count = home.read_all_confined(cx, &Path::new(file.as_str())?, &mut bytes)?;
    if count != bytes.len() || count > (512 << 20) {
        return Err(CliError::Usage("inconsistent artifact length or artifact larger than 512 MiB"));
    }
    if bytes.is_empty() {
        return Err(CliError::Usage("empty local artifact"));
    }
    let candidate = CandidateArtifact {
        name: pkg.name,
        exact_version: pkg.exact_version,
        target,
        expected_blake3: pkg.blake3_digest,
        expected_sha256: pkg.sha256_digest,
        slsa_attestation_digest: pkg.slsa_attestation_digest,
        cap_manifest_digest: pkg.cap_manifest_digest,
    };
    let raw_bytes = arena.try_put_slice(bytes.as_slice()).map_err(|_| core_err(EnvError::AllocFailed))?;
    verify_artifact(&ArtifactVerifyInput { candidate, raw_bytes }, arena).map_err(core_err)
}

fn lock_repo_env<'a>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    home: Option<&Dir<ReadWrite>>,
    starter: Option<&'a str>,
    arena: blaze_own::Arena<'a>,
) -> Result<VerifiedEnvLock<'a>, CliError> {
    let home = home.ok_or(CliError::Usage("set HOME or BLAZE_HOME to resolve local pins"))?;
    let pins = private_pins(cx, home, arena)?;
    let source = match starter {
        Some(text) => text,
        None => read_opt_file(cx, root, REPO_CONFIG_FILE, arena)?
            .ok_or(CliError::Usage("missing blaze.rs; run blaze env init"))?,
    };
    let host = Target::from_platform(host_platform());
    let manifest = eval_env_source(source, host, PureEvalBudget::SHIPPED, arena)
        .map_err(core_err)?;
    let blaze_ver = if manifest.blaze_version.is_empty() {
        BLAZE_VERSION.trim()
    } else {
        manifest.blaze_version
    };
    let current_lock = read_opt_file(cx, root, REPO_LOCK_FILE, arena)?
        .map(|raw| verify_and_decode_lock(raw, arena)).transpose().map_err(core_err)?;

    let verified_blaze = local_artifact(cx, home, &pins,
        PkgSpec::attested("blaze", blaze_ver, host.platform), arena)?;
    let alloc = arena.alloc();
    let mut verified_pkgs = with alloc = alloc { Scratch::new() };
    for spec in manifest.packages.as_slice() {
        let art = local_artifact(cx, home, &pins, *spec, arena)?;
        with alloc = alloc {
            verified_pkgs.try_push(art).map_err(|_| core_err(EnvError::AllocFailed))?;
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
    .map_err(core_err)?;

    check_shell_lock(&plan.next_lock, LayerKind::Repo)?;
    let encoded = encode_lock(&plan.next_lock, arena).map_err(core_err)?;
    if let Some(text) = starter {
        if current_lock.is_some() {
            return Err(CliError::Usage("refusing to overwrite blaze.lock"));
        }
        initialize(cx, root, REPO_CONFIG_FILE, text.as_bytes())?;
        initialize(cx, root, REPO_LOCK_FILE, encoded.as_str().as_bytes())?;
    } else {
        write_file_synced(cx, root, REPO_LOCK_FILE, encoded.as_str().as_bytes())?;
    }
    Ok(plan.next_lock)
}

/// Top-level `blaze update [--check] [--offline]`.
fn run_update(
    cx: &Cx,
    parsed: &Matches<'_, Alloc<'_>>,
    fs: &Fs,
    env: Option<&Env>,
    clock: &Clock,
    out: &Out,
    err: &Out,
) -> Result<Status, CliError> {
    let check_only = parsed.flag("check");
    let frame = lock_frame(!check_only)?;
    let arena = frame.as_ref().unwrap_or(cx.frame()).arena();
    let root = fs.root();
    let home_dir = open_blaze_home_dir(cx, fs, env)?;

    // Report freshness status first (0 ms blocking RTT).
    let cached_latest = home_dir
        .as_ref()
        .map(|d| read_opt_file(cx, d, LATEST_STABLE_FILE, arena)).transpose()?.flatten()
        .map(|raw| parse_latest_stable_json(raw).ok_or(CliError::Usage("invalid latest-stable.json"))).transpose()?;
    // Workspace input locks also use this filename. Only environment locks pin Blaze.
    let source = read_opt_file(cx, &root, REPO_CONFIG_FILE, arena)?;
    let repo_lock = read_opt_file(cx, &root, REPO_LOCK_FILE, arena)?
        .filter(|raw| source.is_some() || raw.starts_with(blaze_env::LOCK_MAGIC))
        .map(|raw| verify_and_decode_lock(raw, arena)).transpose().map_err(core_err)?;
    let global_lock = home_dir
        .as_ref()
        .map(|d| read_opt_file(cx, d, GLOBAL_LOCK_FILE, arena)).transpose()?.flatten()
        .map(|raw| verify_and_decode_lock(raw, arena)).transpose().map_err(core_err)?;

    let status = check_blaze_freshness(
        BLAZE_VERSION.trim(),
        repo_lock.as_ref().map(|l| l.lock().blaze_pin.exact_version),
        global_lock.as_ref().map(|l| l.lock().blaze_pin.exact_version),
        cached_latest.as_ref(),
        clock.wall().secs(),
    );

    if let Some(lock) = global_lock.as_ref() {
        check_shell_lock(lock, LayerKind::Home)?;
    }
    if check_only {
        if let Some(src) = source {
            let manifest = eval_env_source(src, Target::from_platform(host_platform()),
                PureEvalBudget::SHIPPED, arena).map_err(core_err)?;
            let lock = repo_lock.as_ref().ok_or(CliError::Usage("missing blaze.lock"))?;
            check_repo_lock(lock, &manifest)?;
            validate_repo_env(detect_repo_kind(cx, &root)?, Some(&manifest), Some(lock)).map_err(core_err)?;
        }
        let mut line = EnvText::new(arena);
        if render_freshness_banner(&status, err.is_terminal(), &mut line) {
            err.write(cx, line.as_str())?;
            return Ok(Status::FAILED);
        }
        out.line(cx, "blaze is up to date (verified lockfiles current)")?;
        return Ok(Status::OK);
    }

    if source.is_some() {
        let locked = lock_repo_env(cx, &root, home_dir.as_ref(), None, arena)?;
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
        if status != blaze_env::FreshnessStatus::Current {
            return Err(CliError::Usage("a newer release is required but no verified local update is available"));
        }
        let pins = global_lock.as_ref().ok_or(CliError::Usage("no local env.lock to verify"))?;
        local_artifact(cx, &hdir, pins, PkgSpec::attested("blaze", blaze_ver, host.platform), arena)?;
        out.line(cx, "verified locally pinned Blaze binary; no newer local pin available")?;
    } else {
        return Err(CliError::Usage("no `blaze.rs` or Blaze home found to update"));
    }

    Ok(Status::OK)
}

/// Top-level `blaze env <init|lock|update|status|hook|apply> [bash|zsh|fish] [--home] [--json]`.
fn run_env(
    cx: &Cx,
    parsed: &Matches<'_, Alloc<'_>>,
    fs: &Fs,
    env: Option<&Env>,
    out: &Out,
) -> Result<Status, CliError> {
    let action = parsed.positional(0).unwrap_or("status");
    let arg2 = parsed.positional(1);
    let root = fs.root();

    if parsed.flag("home") {
        return run_home_action(cx, action, arg2, false, parsed.flag("json"), fs, env, out);
    }
    let frame = lock_frame(matches!(action, "init" | "lock" | "update"))?;
    let arena = frame.as_ref().unwrap_or(cx.frame()).arena();

    match action {
        "init" => {
            let mut starter = EnvText::new(arena);
            {
                let s = &mut starter;
                s.str("#[blaze::pure]\npub fn env(host: Target) -> Env {\n    Env::new()\n        .blaze(\"")
                    .str(BLAZE_VERSION.trim())
                    .str("\")\n        .var(\"BLAZE_ENV_ACTIVE\", \"1\")\n}\n");
            }
            let text = arena.try_put_str(starter.as_str()).map_err(|_| core_err(EnvError::AllocFailed))?;
            let locked = lock_repo_env(cx, &root, open_blaze_home_dir(cx, fs, env)?.as_ref(), Some(text), arena)?;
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
            let locked = lock_repo_env(cx, &root, open_blaze_home_dir(cx, fs, env)?.as_ref(), None, arena)?;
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
            let repo_kind = detect_repo_kind(cx, &root)?;
            let manifest_opt = match read_opt_file(cx, &root, REPO_CONFIG_FILE, arena)? {
                Some(src) => Some(
                    eval_env_source(
                        src,
                        Target::from_platform(host_platform()),
                        PureEvalBudget::SHIPPED,
                        arena,
                    )
                    .map_err(core_err)?,
                ),
                None => None,
            };
            let lock_opt = match read_opt_file(cx, &root, REPO_LOCK_FILE, arena)? {
                Some(raw) if manifest_opt.is_none() && !raw.starts_with(blaze_env::LOCK_MAGIC) => None,
                Some(raw) => Some(verify_and_decode_lock(raw, arena).map_err(core_err)?),
                None => None,
            };
            if let (Some(lock), Some(manifest)) = (lock_opt.as_ref(), manifest_opt.as_ref()) {
                check_repo_lock(lock, manifest)?;
            }
            let validated = validate_repo_env(repo_kind, manifest_opt.as_ref(), lock_opt.as_ref())
                .map_err(core_err)?;

            let mut msg = EnvText::new(arena);
            {
                let s = &mut msg;
                if parsed.flag("json") {
                    match validated {
                        RepoValidation::NoRepoEnv => s.put_str("{\"status\":\"none\"}"),
                        RepoValidation::UnlockedLocal => s.put_str("{\"status\":\"unlocked\"}"),
                        RepoValidation::Locked(lock) => {
                            s.str("{\"status\":\"locked\",\"packages\":").int(lock.lock().packages.len())
                                .str(",\"vars\":").int(lock.lock().vars.len())
                                .str(",\"digest\":\"").show(&lock.lock_digest()).str("\"}");
                        }
                    }
                    out.line(cx, msg.as_str())?;
                    return Ok(Status::OK);
                }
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
            Ok(Status::OK)
        }
        "hook" => {
            let shell = arg2
                .and_then(ShellKind::parse)
                .ok_or(CliError::Usage("`blaze env hook` requires a shell: `bash`, `zsh`, or `fish`"))?;
            out.write(cx, shell_hook(shell))?;
            Ok(Status::OK)
        }
        "apply" => {
            let shell = arg2
                .and_then(ShellKind::parse)
                .ok_or(CliError::Usage("`blaze env apply` requires a shell: `bash`, `zsh`, or `fish`"))?;
            let repo_kind = detect_repo_kind(cx, &root)?;
            let manifest_opt = match read_opt_file(cx, &root, REPO_CONFIG_FILE, arena)? {
                Some(src) => Some(
                    eval_env_source(
                        src,
                        Target::from_platform(host_platform()),
                        PureEvalBudget::SHIPPED,
                        arena,
                    )
                    .map_err(core_err)?,
                ),
                None => None,
            };
            let repo_lock = match read_opt_file(cx, &root, REPO_LOCK_FILE, arena)? {
                Some(raw) if manifest_opt.is_none() && !raw.starts_with(blaze_env::LOCK_MAGIC) => None,
                Some(raw) => Some(verify_and_decode_lock(raw, arena).map_err(core_err)?),
                None => None,
            };
            let active_repo_lock = match validate_repo_env(
                repo_kind,
                manifest_opt.as_ref(),
                repo_lock.as_ref(),
            )
            .map_err(core_err)?
            {
                RepoValidation::Locked(v) => Some(v),
                RepoValidation::NoRepoEnv | RepoValidation::UnlockedLocal => None,
            };

            let home_dir = open_blaze_home_dir(cx, fs, env)?;
            let global_lock = home_dir
                .as_ref()
                .map(|d| read_opt_file(cx, d, GLOBAL_LOCK_FILE, arena)).transpose()?.flatten()
                .map(|raw| verify_and_decode_lock(raw, arena)).transpose().map_err(core_err)?;

            let prev_cache_key = env_var(env, BLAZE_ENV_CACHE)?.filter(|k| !k.is_empty())
                .map(|key| EnvCacheKey::decode_hex(key).ok_or(CliError::Usage("invalid BLAZE_ENV_CACHE"))).transpose()?;
            let prev_state = AppliedEnvState {
                active_env_key: prev_cache_key,
                ..AppliedEnvState::empty()
            };

            let home = HomeRoot::from_env(env)?
                .ok_or(CliError::Usage("set HOME or BLAZE_HOME to apply an environment"))?;
            let blaze_home = home.format_subpath("", cx.frame());
            if blaze_home.as_str().contains([':', '\0', '\n', '\r']) {
                return Err(CliError::Usage("Blaze home cannot be represented as a PATH component"));
            }
            if let (Some(lock), Some(manifest)) = (active_repo_lock, manifest_opt.as_ref()) {
                check_repo_lock(lock, manifest)?;
            }
            if let Some(lock) = global_lock.as_ref() {
                check_shell_lock(lock, LayerKind::Home)?;
            }
            let mut delta = compute_shell_delta(
                &EnvDeltaOpts {
                    blaze_home: arena.try_put_str(blaze_home.as_str()).map_err(|_| core_err(EnvError::AllocFailed))?,
                    global_lock: global_lock.as_ref(),
                    active_repo_lock,
                    prev_state: &prev_state,
                },
                arena,
            )
            .map_err(core_err)?;

            let mut script = EnvText::new(arena);
            if !delta.no_op {
                render_transition(&mut delta, shell, env, &mut script, arena)?;
            }
            out.write(cx, script.as_str())?;
            Ok(Status::OK)
        }
        _action => Err(CliError::Usage("unknown `blaze env` action")),
    }
}

// Capture the whole script before evaluating it. A failed writer may have emitted
// a syntactically valid prefix; no hook may source that prefix.
fn shell_hook(shell: ShellKind) -> &'static str {
    match shell {
        ShellKind::Bash => r#"_blaze_env_hook() {
  local _BLAZE_EXIT=$? _BLAZE_SCRIPT
  _BLAZE_SCRIPT=$(command blaze env apply bash) || return $?
  eval "$_BLAZE_SCRIPT" || return $?
  return "$_BLAZE_EXIT"
}
case ";${PROMPT_COMMAND:-};" in
  *";_blaze_env_hook;"*) ;;
  *) PROMPT_COMMAND="_blaze_env_hook${PROMPT_COMMAND:+;$PROMPT_COMMAND}" ;;
esac
"#,
        ShellKind::Zsh => r#"_blaze_env_hook() {
  local _BLAZE_SCRIPT
  _BLAZE_SCRIPT=$(command blaze env apply zsh) || return $?
  eval "$_BLAZE_SCRIPT"
}
typeset -ag chpwd_functions
if (( ${chpwd_functions[(I)_blaze_env_hook]} == 0 )); then
  chpwd_functions=(_blaze_env_hook $chpwd_functions)
fi
_blaze_env_hook
"#,
        ShellKind::Fish => r#"function _blaze_env_hook --on-variable PWD
  set -l _BLAZE_SCRIPT (command blaze env apply fish)
  or return $status
  if set -q _BLAZE_SCRIPT[1]
    string join \n -- $_BLAZE_SCRIPT | source
  end
end
_blaze_env_hook
"#,
    }
}

// Shell quoting protects a literal value, but several shell variables evaluate it again.
fn shell_key(key: &str) -> bool {
    blaze_env::is_valid_env_key(key)
        && !key.starts_with("_BLAZE_") && !key.starts_with("BASH_")
        && !key.starts_with("LD_") && !key.starts_with("DYLD_")
        && !matches!(key, "BLAZE_ENV_CACHE" | "BLAZE_HOME" | "HOME" | "ENV" | "IFS" | "CDPATH"
            | "PROMPT_COMMAND" | "PROMPT" | "RPROMPT" | "RPS1" | "PS1" | "PS2" | "PS3" | "PS4"
            | "chpwd_functions" | "precmd_functions" | "preexec_functions" | "periodic_functions"
            | "zshaddhistory_functions" | "zshexit_functions" | "zsh_directory_name_functions"
            | "RANDOM" | "SECONDS" | "LINENO" | "OPTIND" | "HISTSIZE" | "HISTFILESIZE" | "SAVEHIST"
            | "TMOUT" | "TIMEOUT" | "COLUMNS" | "LINES" | "SHLVL" | "MAILCHECK" | "KEYTIMEOUT"
            | "PERIOD" | "DIRSTACKSIZE" | "HISTCMD" | "UID" | "EUID" | "GID" | "EGID" | "PPID"
            | "ZDOTDIR" | "SHELLOPTS" | "BASHOPTS" | "path" | "fpath" | "FPATH" | "fish_user_paths")
}

// The lock seal covers its own bytes. Its manifest field alone cannot establish
// that the exported values and package rows actually describe that manifest.
fn check_repo_lock(lock: &VerifiedEnvLock<'_>, manifest: &blaze_env::RepoEnv<'_>) -> Result<(), CliError> {
    check_shell_lock(lock, LayerKind::Repo)?;
    let data = lock.lock();
    if data.blaze_pin.target != host_platform()
        || (!manifest.blaze_version.is_empty() && data.blaze_pin.exact_version != manifest.blaze_version)
        || data.vars.as_slice() != manifest.vars.as_slice()
        || data.packages.len() != manifest.packages.len()
        || data.packages.as_slice().iter().zip(manifest.packages.as_slice()).any(|(pin, spec)| {
            pin.name != spec.name || pin.target != spec.target || pin.exact_version != spec.version_req
                || pin.cap_manifest_digest != spec.cap_profile.default_manifest_digest()
        })
    {
        return Err(CliError::Usage("blaze.lock does not match blaze.rs or the current platform"));
    }
    Ok(())
}

fn check_shell_lock(lock: &VerifiedEnvLock<'_>, layer: LayerKind) -> Result<(), CliError> {
    let data = lock.lock();
    if data.layer != layer || !valid_store_path(&data.blaze_pin)
        || data.blaze_pin.name != "blaze"
        || !data.packages.as_slice().iter().all(valid_store_path)
        || data.packages.as_slice().windows(2).any(|w| matches!(w, [a, b] if (a.name, a.target) == (b.name, b.target)))
        || data.vars.as_slice().windows(2).any(|w| matches!(w, [a, b] if a.key == b.key))
        || data.vars.as_slice().iter().any(|v| !shell_key(v.key) || v.value.contains('\0'))
    {
        return Err(CliError::Usage("invalid shell variable, layer or content-addressed store path"));
    }
    Ok(())
}

fn shell_export(shell: ShellKind, key: &str, value: &str, out: &mut EnvText<'_>) {
    match shell {
        ShellKind::Bash | ShellKind::Zsh => { out.str("export ").str(key).byte(b'='); }
        ShellKind::Fish => { out.str("set -gx ").str(key).byte(b' '); }
    }
    blaze_env::write_shell_escaped(shell, value, out);
    out.byte(b'\n');
}

// The previous cache digest alone cannot identify stale exports. Carry only names and
// store paths, never executable shell fragments. Construct PATH outside pattern expansion.
fn render_transition(
    delta: &mut blaze_env::ShellDelta<'_>, shell: ShellKind, env: Option<&Env>,
    out: &mut EnvText<'_>, arena: blaze_own::Arena<'_>,
) -> Result<(), CliError> {
    let previous = env_var(env, "_BLAZE_KEYS")?.unwrap_or("");
    let exports = delta.exports.as_slice();
    for key in previous.split(':').filter(|k| !k.is_empty()) {
        if !shell_key(key) {
            return Err(CliError::Usage("invalid _BLAZE_KEYS"));
        }
        if exports.binary_search_by(|v| v.key.cmp(key)).is_err() {
            match shell {
                ShellKind::Bash | ShellKind::Zsh => { out.str("unset ").str(key).byte(b'\n'); }
                ShellKind::Fish => { out.str("set -eg ").str(key).byte(b'\n'); }
            }
        }
    }
    let mut names = EnvText::new(arena);
    for var in exports {
        names.str(var.key).byte(b':');
    }
    shell_export(shell, "_BLAZE_KEYS", names.as_str(), out);

    let prepend = core::mem::take(&mut delta.path_prepend);
    let mut prefix = EnvText::new(arena);
    for path in prepend.as_slice() {
        if !prefix.as_str().is_empty() {
            prefix.byte(b':');
        }
        prefix.str(path);
    }
    let old = env_var(env, "_BLAZE_BINS")?.unwrap_or("");
    if !old.is_empty() || !prepend.is_empty() {
        let mut remove = with alloc = arena.alloc() { Scratch::new() };
        for path in old.split(':').filter(|p| !p.is_empty()).chain(prepend.as_slice().iter().copied()) {
            with alloc = arena.alloc() {
                remove.try_push(path).map_err(|_| core_err(EnvError::AllocFailed))?;
            }
        }
        remove.as_mut_slice().sort_unstable();
        let mut next = EnvText::new(arena);
        next.put_str(prefix.as_str());
        let mut has_entry = !prepend.is_empty();
        if let Some(current) = env_var(env, "PATH")? {
            for part in current.split(':') {
                if remove.as_slice().binary_search(&part).is_err() {
                    if has_entry {
                        next.byte(b':');
                    }
                    next.put_str(part);
                    has_entry = true;
                }
            }
        }
        if has_entry {
            shell_export(shell, "PATH", next.as_str(), out);
        } else {
            out.put_str(match shell {
                ShellKind::Bash | ShellKind::Zsh => "unset PATH\n",
                ShellKind::Fish => "set -eg PATH\n",
            });
        }
    }
    shell_export(shell, "_BLAZE_BINS", prefix.as_str(), out);
    render_shell_delta(delta, shell, out);
    Ok(())
}

fn load_ledger<'a>(
    cx: &Cx, dir: &Dir<ReadWrite>, name: &str, layer: LayerKind, arena: blaze_own::Arena<'a>,
) -> Result<GenerationLedger<'a>, CliError> {
    let Some(raw) = read_opt_file(cx, dir, name, arena)? else {
        return Ok(GenerationLedger::new());
    };
    let ledger = decode_ledger(raw, arena).map_err(core_err)?;
    if ledger.current_id().is_none() != ledger.records().is_empty()
        || raw.lines().filter(|line| line.starts_with("current=")).count() != 1
    {
        return Err(CliError::Usage("invalid active generation pointer"));
    }
    // commit_switch allocates len + 1, so records must form an unbroken sequence.
    for (index, rec) in ledger.records().iter().enumerate() {
        if rec.layer != layer || usize::try_from(rec.gen_id.0) != Ok(index + 1)
            || rec.system_blake3.is_zero() || rec.lock_digest.is_zero()
            || rec.parent_gen.is_none() != (index == 0)
            || rec.parent_gen.is_some_and(|parent| parent.0 == 0 || parent.0 >= rec.gen_id.0)
        {
            return Err(CliError::Usage("invalid generation history or layer"));
        }
    }
    Ok(ledger)
}

fn change_generation<'a>(
    cx: &Cx, dir: &Dir<ReadWrite>, name: &str, layer: LayerKind, dry_run: bool,
    arena: blaze_own::Arena<'a>,
    change: impl FnOnce(&mut GenerationLedger<'a>) -> Result<blaze_env::GenerationRecord, EnvError>,
) -> Result<blaze_env::GenerationRecord, CliError> {
    // Lock a stable sibling: publication replaces the ledger inode.
    let lock = if dry_run {
        None
    } else {
        Some(dir.lock_exclusive(cx, &Path::new("generations.lock")?)?)
    };
    let result = (|| {
        let mut ledger = load_ledger(cx, dir, name, layer, arena)?;
        let rec = change(&mut ledger).map_err(core_err)?;
        let encoded = encode_ledger(&ledger, arena).map_err(core_err)?;
        if !dry_run {
            write_file_synced(cx, dir, name, encoded.as_str().as_bytes())?;
        }
        Ok(rec)
    })();
    if let Some(lock) = lock {
        lock.unlock(cx)?;
    }
    result
}

fn run_home_action(
    cx: &Cx,
    action: &str,
    gen_arg: Option<&str>,
    dry_run: bool,
    json: bool,
    fs: &Fs,
    env: Option<&Env>,
    out: &Out,
) -> Result<Status, CliError> {
    let frame = lock_frame(matches!(action, "lock" | "update"))?;
    let arena = frame.as_ref().unwrap_or(cx.frame()).arena();
    let home_dir = open_blaze_home_dir(cx, fs, env)?
        .ok_or(CliError::Usage("cannot open `$HOME/.blaze`; set `$HOME` or `$BLAZE_HOME`"))?;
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
            if dry_run {
                if home_dir.stat(cx, &Path::new(HOME_CONFIG_FILE)?)?.is_some() {
                    return Err(CliError::Usage("refusing to overwrite home.rs"));
                }
                out.line(cx, "would initialize home.rs")?;
                return Ok(Status::OK);
            }
            initialize(cx, &home_dir, HOME_CONFIG_FILE, starter.as_str().as_bytes())?;
            out.line(cx, "initialized `~/.blaze/home.rs` (standalone HomeSpec)")?;
            Ok(Status::OK)
        }
        "lock" | "update" => {
            let src = read_opt_file(cx, &home_dir, HOME_CONFIG_FILE, arena)?.ok_or_else(|| {
                CliError::Usage("no `~/.blaze/home.rs` found; run `blaze home init` first")
            })?;
            let spec = eval_home_source(src, host, PureEvalBudget::SHIPPED, arena)
                .map_err(core_err)?;
            let ver = if spec.blaze_version.is_empty() {
                BLAZE_VERSION.trim()
            } else {
                spec.blaze_version
            };
            let pins = private_pins(cx, &home_dir, arena)?;
            let blaze_art = local_artifact(cx, &home_dir, &pins,
                PkgSpec::attested("blaze", ver, plat), arena)?;
            let mut lock = EnvLock {
                layer: LayerKind::Home,
                manifest_digest: spec.manifest_digest(),
                blaze_pin: blaze_art.as_locked(),
                packages: Default::default(),
                vars: spec.vars,
            };
            lock.packages.try_reserve_exact(&arena, spec.packages.len())
                .map_err(|_| core_err(EnvError::AllocFailed))?;
            for p in spec.packages.as_slice() {
                let art = local_artifact(cx, &home_dir, &pins, *p, arena)?;
                lock.packages.try_push(&arena, art.as_locked())
                    .map_err(|_| core_err(EnvError::AllocFailed))?;
            }
            let sealed = VerifiedEnvLock::seal(lock, arena).map_err(core_err)?;
            check_shell_lock(&sealed, LayerKind::Home)?;
            let encoded = encode_lock(&sealed, arena).map_err(core_err)?;
            if dry_run {
                out.line(cx, "would seal home.lock")?;
                return Ok(Status::OK);
            }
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
            let src = read_opt_file(cx, &home_dir, HOME_CONFIG_FILE, arena)?.ok_or_else(|| {
                CliError::Usage("no `~/.blaze/home.rs` found; run `blaze home init` first")
            })?;
            let spec = eval_home_source(src, host, PureEvalBudget::SHIPPED, arena)
                .map_err(core_err)?;
            let plan = diff_home_specs(plat, None, &spec, arena).map_err(core_err)?;

            let mut summary = EnvText::new(arena);
            render_switch_summary(&plan, &mut summary);
            out.write(cx, summary.as_str())?;
            if action == "diff" || dry_run {
                return Ok(Status::OK);
            }

            let lock_raw = read_opt_file(cx, &home_dir, HOME_LOCK_FILE, arena)?.ok_or_else(|| {
                CliError::Usage("missing `~/.blaze/home.lock`; run `blaze home lock` before switching")
            })?;
            let lock = verify_and_decode_lock(lock_raw, arena).map_err(core_err)?;
            check_shell_lock(&lock, LayerKind::Home)?;
            if lock.lock().blaze_pin.target != plat {
                return Err(CliError::Usage("lock platform differs from switch target"));
            }
            let verified = VerifiedSwitch::verify(plan, &lock).map_err(core_err)?;

            let rec = change_generation(cx, &home_dir, HOME_LEDGER_FILE, LayerKind::Home, false,
                arena, |ledger| ledger.commit_switch(arena, &verified))?;

            let mut line = EnvText::new(arena);
            {
                let s = &mut line;
                s.str("switched generation ledger only: `blaze home` -> generation ")
                    .show(&rec.gen_id)
                    .str(" (closure ")
                    .show(&rec.system_blake3)
                    .byte(b')');
            }
            out.line(cx, line.as_str())?;
            Ok(Status::OK)
        }
        "rollback" => {
            let target = match gen_arg {
                Some(s) => Some(GenerationId(
                    parse_u64_id(s).ok_or(CliError::Usage("invalid generation id"))?,
                )),
                None => None,
            };
            let rec = change_generation(cx, &home_dir, HOME_LEDGER_FILE, LayerKind::Home, dry_run,
                arena, |ledger| ledger.rollback(target))?;
            let mut line = EnvText::new(arena);
            {
                let s = &mut line;
                s.str(if dry_run { "would roll back generation ledger only: " } else { "rolled back generation ledger only: " }).str("`blaze home` -> generation ")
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
            match load_ledger(cx, &home_dir, HOME_LEDGER_FILE, LayerKind::Home, arena)?.current_record()
            {
                Some(rec) if json => {
                    line.str("{\"generation\":").int(rec.gen_id.0)
                        .str(",\"platform\":\"").str(rec.platform.short_name())
                        .str("\",\"closure\":\"").show(&rec.system_blake3).str("\"}");
                }
                None if json => line.put_str("{\"generation\":null}"),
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
        _action => Err(CliError::Usage("unknown `blaze home` action")),
    }
}

/// Top-level `blaze os <init|diff|switch|rollback|generations|status> [gen-id] [--dry-run] [--platform ...]`.
fn run_os(
    cx: &Cx,
    parsed: &Matches<'_, Alloc<'_>>,
    fs: &Fs,
    env: Option<&Env>,
    out: &Out,
) -> Result<Status, CliError> {
    let action = parsed.positional(0).unwrap_or("status");
    let frame = lock_frame(action == "init")?;
    let arena = frame.as_ref().unwrap_or(cx.frame()).arena();
    let gen_arg = parsed.positional(1);
    let dry_run = parsed.flag("dry-run");
    let plat = match parsed.opt("platform") {
        Some(raw) => HostPlatform::parse(raw)
            .ok_or(CliError::Usage("unknown `--platform` (expected darwin, linux, or bare-metal)"))?,
        None => host_platform(),
    };
    let host = Target::from_platform(plat);
    let root = fs.root();
    let state_dir = || open_blaze_home_dir(cx, fs, env)?
        .ok_or(CliError::Usage("cannot open Blaze OS state directory; set HOME or BLAZE_HOME"));

    match action {
        "init" => {
            let mut starter = EnvText::new(arena);
            {
                let s = &mut starter;
                s.str("#[blaze::pure]\npub fn system(host: Target) -> System {\n    System::new(host)\n        .hostname(\"blaze-host\")\n        .blaze(\"")
                    .str(BLAZE_VERSION.trim())
                    .str("\")\n}\n");
            }
            let starter_str = arena.try_put_str(starter.as_str()).map_err(|_| core_err(EnvError::AllocFailed))?;
            let spec = eval_system_source(starter_str, host, PureEvalBudget::SHIPPED, arena)
                .map_err(core_err)?;
            let dir = state_dir()?;
            let pins = private_pins(cx, &dir, arena)?;
            let mut toolchain = PkgSpec::attested("blaze", BLAZE_VERSION.trim(), plat);
            toolchain.cap_profile = CapProfile::Full;
            let blaze_art = local_artifact(cx, &dir, &pins, toolchain, arena)?;
            let sealed = VerifiedEnvLock::seal(
                EnvLock {
                    layer: LayerKind::System,
                    manifest_digest: spec.manifest_digest(),
                    blaze_pin: blaze_art.as_locked(),
                    packages: Default::default(),
                    vars: Default::default(),
                },
                arena,
            )
            .map_err(core_err)?;
            check_shell_lock(&sealed, LayerKind::System)?;
            let lock_wire = encode_lock(&sealed, arena).map_err(core_err)?;
            if root.stat(cx, &Path::new(SYSTEM_LOCK_FILE)?)?.is_some() {
                return Err(CliError::Usage("refusing to overwrite system.lock"));
            }
            if dry_run {
                if root.stat(cx, &Path::new(SYSTEM_CONFIG_FILE)?)?.is_some() {
                    return Err(CliError::Usage("refusing to overwrite system.rs"));
                }
                out.line(cx, "would initialize system.rs and seal system.lock")?;
                return Ok(Status::OK);
            }
            initialize(cx, &root, SYSTEM_CONFIG_FILE, starter_str.as_bytes())?;
            initialize(cx, &root, SYSTEM_LOCK_FILE, lock_wire.as_str().as_bytes())?;
            out.line(cx, "initialized `system.rs` and sealed `system.lock`")?;
            Ok(Status::OK)
        }
        "diff" | "switch" => {
            let src = read_opt_file(cx, &root, SYSTEM_CONFIG_FILE, arena)?.ok_or_else(|| {
                CliError::Usage("no `system.rs` found; run `blaze os init` first")
            })?;
            let spec = eval_system_source(src, host, PureEvalBudget::SHIPPED, arena)
                .map_err(core_err)?;
            let plan = diff_system_specs(None, &spec, arena).map_err(core_err)?;

            let mut summary = EnvText::new(arena);
            render_switch_summary(&plan, &mut summary);
            out.write(cx, summary.as_str())?;
            if action == "diff" || dry_run {
                return Ok(Status::OK);
            }

            let lock_raw = read_opt_file(cx, &root, SYSTEM_LOCK_FILE, arena)?.ok_or_else(|| {
                CliError::Usage("missing `system.lock` (Rule 3 + Rule 74); seal `system.lock` before `blaze os switch`")
            })?;
            let lock = verify_and_decode_lock(lock_raw, arena).map_err(core_err)?;
            check_shell_lock(&lock, LayerKind::System)?;
            if lock.lock().blaze_pin.target != plat {
                return Err(CliError::Usage("lock platform differs from switch target"));
            }
            let verified = VerifiedSwitch::verify(plan, &lock).map_err(core_err)?;

            let state_dir = state_dir()?;
            let rec = change_generation(cx, &state_dir, SYSTEM_LEDGER_FILE, LayerKind::System, false,
                arena, |ledger| ledger.commit_switch(arena, &verified))?;

            let mut line = EnvText::new(arena);
            {
                let s = &mut line;
                s.str("switched generation ledger only: `blazeOS` (")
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
            let state_dir = state_dir()?;
            let target = match gen_arg {
                Some(s) => Some(GenerationId(
                    parse_u64_id(s).ok_or(CliError::Usage("invalid generation id"))?,
                )),
                None => None,
            };
            let rec = change_generation(cx, &state_dir, SYSTEM_LEDGER_FILE, LayerKind::System, dry_run,
                arena, |ledger| {
                    let record = ledger.rollback(target)?;
                    if parsed.opt("platform").is_some() && record.platform != plat {
                        return Err(EnvError::InvalidLedger { what: "rollback target has a different platform" });
                    }
                    Ok(record)
                })?;
            let mut line = EnvText::new(arena);
            {
                let s = &mut line;
                s.str(if dry_run { "would roll back generation ledger only: " } else { "rolled back generation ledger only: " }).str("`blazeOS` -> generation ")
                    .show(&rec.gen_id)
                    .str(" (closure ")
                    .show(&rec.system_blake3)
                    .byte(b')');
            }
            out.line(cx, line.as_str())?;
            Ok(Status::OK)
        }
        "generations" => {
            let state_dir = state_dir()?;
            let ledger = load_ledger(cx, &state_dir, SYSTEM_LEDGER_FILE, LayerKind::System, arena)?;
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
            let state_dir = state_dir()?;
            match load_ledger(cx, &state_dir, SYSTEM_LEDGER_FILE, LayerKind::System, arena)?.current_record()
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
        _action => Err(CliError::Usage("unknown `blaze os` action")),
    }
}

fn render_switch_summary<P: blaze_text::Put + ?Sized>(
    plan: &blaze_env::SwitchPlan<'_>,
    out: &mut P,
) {
    out.str("full desired configuration (no live host comparison or mutation, ")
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

#[cfg(test)]
mod tests {
    use super::{parse_u64_id, shell_hook, shell_key, valid_store_path, HostPlatform, LockedPkg, ShellKind};
    use blaze_env::{ArtifactBlake3, ArtifactSha256, CapManifestDigest, SlsaAttestationDigest};

    #[test]
    fn generation_argument_overflow_does_not_select_parent() {
        assert_eq!(parse_u64_id("18446744073709551615"), Some(u64::MAX));
        assert_eq!(parse_u64_id("18446744073709551616"), None);
        assert_eq!(parse_u64_id("1é"), None);
    }

    #[test]
    fn hooks_check_apply_status_before_evaluation() {
        for shell in [ShellKind::Bash, ShellKind::Zsh] {
            assert!(shell_hook(shell).contains(") || return $?\n  eval \"$_BLAZE_SCRIPT\""));
        }
        let fish = shell_hook(ShellKind::Fish);
        assert!(fish.contains("apply fish)\n  or return $status"));
        assert!(!fish.contains("apply fish | source"));
    }

    #[test]
    fn reject_shell_control_variables_and_invalid_names() {
        for key in ["PROMPT_COMMAND", "BASH_ENV", "PATH", "path", "_BLAZE_KEYS", "a;echo", "LD_PRELOAD",
            "chpwd_functions", "precmd_functions", "HISTSIZE", "OPTIND"] {
            assert!(!shell_key(key));
        }
        assert!(shell_key("BLAZE_ENV_ACTIVE"));
    }

    #[test]
    fn store_bin_is_bound_to_pin_and_single_leaf() {
        let mut pkg = LockedPkg {
            name: "blaze",
            exact_version: "1",
            target: HostPlatform::LinuxAarch64,
            blake3_digest: ArtifactBlake3::from_bytes([0xab; 32]),
            sha256_digest: ArtifactSha256::from_bytes([1; 32]),
            cap_manifest_digest: CapManifestDigest::from_bytes([2; 32]),
            slsa_attestation_digest: SlsaAttestationDigest::from_bytes([3; 32]),
            store_rel_path: "store/env/abababababababab/bin",
        };
        assert!(valid_store_path(&pkg));
        pkg.name = "indexable-inc/blaze";
        assert!(valid_store_path(&pkg));
        assert!(!super::valid_leaf(pkg.name));
        pkg.name = "../blaze";
        assert!(!valid_store_path(&pkg));
        pkg.name = "blaze";
        for path in ["store/env/aaaaaaaaaaaaaaaa/bin", "store/env/abababababababab/bin:/tmp", "../bin"] {
            pkg.store_rel_path = path;
            assert!(!valid_store_path(&pkg));
        }
    }
}
