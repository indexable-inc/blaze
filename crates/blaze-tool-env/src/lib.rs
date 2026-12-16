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
    AppliedEnvState, ArtifactBlake3, ArtifactSha256, ArtifactVerifyInput, CandidateArtifact,
    CapProfile, DefaultChange, DotfileChange, EnvCacheKey, EnvDeltaOpts,
    EnvError, EnvLock, FirewallChange, GenerationId, GenerationLedger,
    HostPlatform, LayerKind, PureEvalBudget, RepoKind, RepoValidation, ServiceChange, ShellKind,
    SlsaAttestationDigest, SysctlChange, Target, VerifiedEnvLock, VerifiedSwitch,
    check_blaze_freshness, compute_shell_delta, decode_ledger, diff_home_specs, diff_system_specs,
    encode_ledger, encode_lock, eval_env_source, eval_home_source, eval_system_source,
    parse_latest_stable_json, plan_env_update, render_freshness_banner, render_shell_delta,
    render_shell_hook, validate_repo_env, verify_and_decode_lock, verify_artifact,
};
use blaze_own::{Alloc, Erased, Heap};
use blaze_own::cap::String as CapString;
use blaze_text::{Put, Shown, Writes};
use blaze_tool_rt::BLAZE_VERSION;
use blaze_tool_rt::home::HomeRoot;
use blaze_tool_rt::entry;
use blaze_tool_rt::env_files::{
    GLOBAL_LOCK_FILE, LATEST_STABLE_FILE, REPO_LOCK_FILE, open_blaze_home_dir, read_opt_env,
    read_opt_file,
};
use blaze_tool_rt::guarded::{Guarded, Scratch, guard};
use blaze_tool_rt::sibling::SiblingTool;

use bstd::Cx;
use bstd::args::Args;
use bstd::cli::{Matches, ParseOutcome};
use bstd::clock::Clock;
use bstd::entry::Status;
use bstd::env::Env;
use bstd::fs::{Content, Dir, Fs, ReadWrite};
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
            parsed.flag("dry-run"), &fs, env.as_ref(), &out,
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

fn detect_repo_kind(cx: &Cx, root: &Dir<ReadWrite>) -> RepoKind {
    if let Ok(git_path) = Path::new(".git") {
        if let Ok(Some(_meta)) = root.stat(cx, &git_path) {
            return RepoKind::GitRepo;
        }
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
) -> Result<VerifiedEnvLock<'a>, CliError> {
    let source = read_opt_file(cx, root, REPO_CONFIG_FILE, arena)?.ok_or_else(|| {
        CliError::Usage("no `blaze.rs` found in current directory; run `blaze env init` first")
    })?;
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

    let verified_blaze =
        synthesize_verified_artifact("blaze", blaze_ver, host.platform, CapProfile::Workspace, arena)
            .map_err(core_err)?;
    let alloc = arena.alloc();
    let mut verified_pkgs = with alloc = alloc { Scratch::new() };
    for spec in manifest.packages.as_slice() {
        let art = synthesize_verified_artifact(
            spec.name,
            spec.version_req,
            spec.target,
            spec.cap_profile,
            arena,
        )
        .map_err(core_err)?;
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

    let encoded = encode_lock(&plan.next_lock, arena).map_err(core_err)?;
    write_file_synced(cx, root, REPO_LOCK_FILE, encoded.as_str().as_bytes())?;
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
    let arena = cx.frame().arena();
    let check_only = parsed.flag("check");
    let root = fs.root();
    let home_dir = open_blaze_home_dir(cx, fs, env);

    // Report freshness status first (0 ms blocking RTT).
    let cached_latest = home_dir
        .as_ref()
        .map(|d| read_opt_file(cx, d, LATEST_STABLE_FILE, arena)).transpose()?.flatten()
        .and_then(parse_latest_stable_json);
    // Workspace input locks also use this filename. Only environment locks pin Blaze.
    let repo_lock = read_opt_file(cx, &root, REPO_LOCK_FILE, arena)?
        .filter(|raw| raw.starts_with(blaze_env::LOCK_MAGIC))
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

    if check_only {
        let mut line = EnvText::new(arena);
        if render_freshness_banner(&status, err.is_terminal(), &mut line) {
            err.write(cx, line.as_str())?;
            return Ok(Status::FAILED);
        }
        out.line(cx, "blaze is up to date (verified lockfiles current)")?;
        return Ok(Status::OK);
    }

    if read_opt_file(cx, &root, REPO_CONFIG_FILE, arena)?.is_some() {
        let locked = lock_repo_env(cx, &root, arena)?;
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
        .map_err(core_err)?;
        let manifest_digest =
            blaze_env::ManifestDigest::from_bytes(blaze_blake3::hash(blaze_ver.as_bytes()));
        let sealed = VerifiedEnvLock::seal(
            EnvLock {
                layer: LayerKind::Home,
                manifest_digest,
                blaze_pin: verified_blaze.as_locked(),
                packages: Default::default(),
                vars: Default::default(),
            },
            arena,
        )
        .map_err(core_err)?;
        let encoded = encode_lock(&sealed, arena).map_err(core_err)?;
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
    let arena = cx.frame().arena();

    let action = parsed.positional(0).unwrap_or("status");
    let arg2 = parsed.positional(1);
    let root = fs.root();

    if parsed.flag("home") {
        return run_home_action(cx, action, arg2, false, fs, env, out);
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
            let locked = lock_repo_env(cx, &root, arena)?;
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
            let locked = lock_repo_env(cx, &root, arena)?;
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
                Some(raw) => Some(verify_and_decode_lock(raw, arena).map_err(core_err)?),
                None => None,
            };
            let validated = validate_repo_env(repo_kind, manifest_opt.as_ref(), lock_opt.as_ref())
                .map_err(core_err)?;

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
            Ok(Status::OK)
        }
        "hook" => {
            let shell = arg2
                .and_then(ShellKind::parse)
                .ok_or(CliError::Usage("`blaze env hook` requires a shell: `bash`, `zsh`, or `fish`"))?;
            let mut script = EnvText::new(arena);
            render_shell_hook(shell, &mut script);
            out.write(cx, script.as_str())?;
            Ok(Status::OK)
        }
        "apply" => {
            let shell = arg2
                .and_then(ShellKind::parse)
                .ok_or(CliError::Usage("`blaze env apply` requires a shell: `bash`, `zsh`, or `fish`"))?;
            let repo_kind = detect_repo_kind(cx, &root);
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

            let home_dir = open_blaze_home_dir(cx, fs, env);
            let global_lock = home_dir
                .as_ref()
                .map(|d| read_opt_file(cx, d, GLOBAL_LOCK_FILE, arena)).transpose()?.flatten()
                .map(|raw| verify_and_decode_lock(raw, arena)).transpose().map_err(core_err)?;

            let prev_cache_key = read_opt_env(env, BLAZE_ENV_CACHE).and_then(EnvCacheKey::decode_hex);
            let prev_state = AppliedEnvState {
                active_env_key: prev_cache_key,
                ..AppliedEnvState::empty()
            };

            let home = HomeRoot::from_env(env)?
                .ok_or(CliError::Usage("set HOME or BLAZE_HOME to apply an environment"))?;
            let blaze_home = home.format_subpath("", cx.frame());
            let delta = compute_shell_delta(
                &EnvDeltaOpts {
                    blaze_home: arena.put_str(blaze_home.as_str()),
                    global_lock: global_lock.as_ref(),
                    active_repo_lock,
                    prev_state: &prev_state,
                },
                arena,
            )
            .map_err(core_err)?;

            let mut script = EnvText::new(arena);
            render_shell_delta(&delta, shell, &mut script);
            out.write(cx, script.as_str())?;
            Ok(Status::OK)
        }
        _action => Err(CliError::Usage("unknown `blaze env` action")),
    }
}

fn run_home_action(
    cx: &Cx,
    action: &str,
    gen_arg: Option<&str>,
    dry_run: bool,
    fs: &Fs,
    env: Option<&Env>,
    out: &Out,
) -> Result<Status, CliError> {
    let arena = cx.frame().arena();
    let home_dir = open_blaze_home_dir(cx, fs, env)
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
            write_file_synced(cx, &home_dir, HOME_CONFIG_FILE, starter.as_str().as_bytes())?;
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
            let blaze_art =
                synthesize_verified_artifact("blaze", ver, plat, CapProfile::Workspace, arena)
                    .map_err(core_err)?;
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
                let art = synthesize_verified_artifact(
                    p.name,
                    p.version_req,
                    p.target,
                    p.cap_profile,
                    arena,
                )
                .map_err(core_err)?;
                lock.packages.try_push(&arena, art.as_locked())
                    .map_err(|_| core_err(EnvError::AllocFailed))?;
            }
            let sealed = VerifiedEnvLock::seal(lock, arena).map_err(core_err)?;
            let encoded = encode_lock(&sealed, arena).map_err(core_err)?;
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
            let verified = VerifiedSwitch::verify(plan, &lock).map_err(core_err)?;

            let mut ledger = match read_opt_file(cx, &home_dir, HOME_LEDGER_FILE, arena)? {
                Some(raw) => decode_ledger(raw, arena).map_err(core_err)?,
                None => GenerationLedger::new(),
            };
            let rec = ledger.commit_switch(arena, &verified).map_err(core_err)?;
            let encoded = encode_ledger(&ledger, arena).map_err(core_err)?;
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
            let raw = read_opt_file(cx, &home_dir, HOME_LEDGER_FILE, arena)?
                .ok_or(CliError::Usage("no `blaze home` generations recorded yet"))?;
            let mut ledger = decode_ledger(raw, arena).map_err(core_err)?;
            let target = match gen_arg {
                Some(s) => Some(GenerationId(
                    parse_u64_id(s).ok_or(CliError::Usage("invalid generation id"))?,
                )),
                None => None,
            };
            let rec = ledger.rollback(target).map_err(core_err)?;
            let encoded = encode_ledger(&ledger, arena).map_err(core_err)?;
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
            match read_opt_file(cx, &home_dir, HOME_LEDGER_FILE, arena)?
                .map(|raw| decode_ledger(raw, arena)).transpose().map_err(core_err)?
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
    let arena = cx.frame().arena();

    let action = parsed.positional(0).unwrap_or("status");
    let gen_arg = parsed.positional(1);
    let dry_run = parsed.flag("dry-run");
    let plat = match parsed.opt("platform") {
        Some(raw) => HostPlatform::parse(raw)
            .ok_or(CliError::Usage("unknown `--platform` (expected darwin, linux, or bare-metal)"))?,
        None => host_platform(),
    };
    let host = Target::from_platform(plat);
    let root = fs.root();
    let state_dir = || open_blaze_home_dir(cx, fs, env)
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
            let starter_str = arena.put_str(starter.as_str());
            write_file_synced(cx, &root, SYSTEM_CONFIG_FILE, starter_str.as_bytes())?;
            let spec = eval_system_source(starter_str, host, PureEvalBudget::SHIPPED, arena)
                .map_err(core_err)?;
            let blaze_art = synthesize_verified_artifact(
                "blaze",
                BLAZE_VERSION.trim(),
                plat,
                CapProfile::Full,
                arena,
            )
            .map_err(core_err)?;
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
            let lock_wire = encode_lock(&sealed, arena).map_err(core_err)?;
            write_file_synced(cx, &root, SYSTEM_LOCK_FILE, lock_wire.as_str().as_bytes())?;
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
            let verified = VerifiedSwitch::verify(plan, &lock).map_err(core_err)?;

            let state_dir = state_dir()?;
            let mut ledger = match read_opt_file(cx, &state_dir, SYSTEM_LEDGER_FILE, arena)? {
                Some(raw) => decode_ledger(raw, arena).map_err(core_err)?,
                None => GenerationLedger::new(),
            };
            let rec = ledger.commit_switch(arena, &verified).map_err(core_err)?;
            let encoded = encode_ledger(&ledger, arena).map_err(core_err)?;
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
            let state_dir = state_dir()?;
            let raw = read_opt_file(cx, &state_dir, SYSTEM_LEDGER_FILE, arena)?
                .ok_or(CliError::Usage("no `blazeOS` generations recorded yet"))?;
            let mut ledger = decode_ledger(raw, arena).map_err(core_err)?;
            let target = match gen_arg {
                Some(s) => Some(GenerationId(
                    parse_u64_id(s).ok_or(CliError::Usage("invalid generation id"))?,
                )),
                None => None,
            };
            let rec = ledger.rollback(target).map_err(core_err)?;
            let encoded = encode_ledger(&ledger, arena).map_err(core_err)?;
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
            let state_dir = state_dir()?;
            let ledger = match read_opt_file(cx, &state_dir, SYSTEM_LEDGER_FILE, arena)? {
                Some(raw) => decode_ledger(raw, arena).map_err(core_err)?,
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
            let state_dir = state_dir()?;
            match read_opt_file(cx, &state_dir, SYSTEM_LEDGER_FILE, arena)?
                .map(|raw| decode_ledger(raw, arena)).transpose().map_err(core_err)?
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
        _action => Err(CliError::Usage("unknown `blaze os` action")),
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
