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
    parse_latest_stable_json, plan_env_update, render_freshness_banner, render_shell_delta, render_shell_hook,
    validate_repo_env, verify_and_decode_lock, verify_artifact,
};
use blaze_own::{Alloc, Erased, Heap};
use blaze_own::cap::String as CapString;
use blaze_own::fixed::TextHead;
use blaze_text::{Put, Shown, Writes};
use blaze_tool_rt::BLAZE_VERSION;
use blaze_tool_rt::cli_util::{env_var, format_usage_text};
use blaze_tool_rt::home::HomeRoot;
use blaze_tool_rt::entry;
use blaze_tool_rt::env_files::{
    GLOBAL_LOCK_FILE, LATEST_STABLE_FILE, MAX_ENV_FILE_BYTES, REPO_LOCK_FILE, read_opt_file,
    replace_synced,
};
use blaze_tool_rt::guarded::{Guarded, Scratch, guard};
use blaze_tool_rt::sibling::SiblingTool;

use bstd::Cx;
use bstd::args::Args;
use bstd::cli::{Matches, ParseOutcome};
use bstd::clock::Clock;
use bstd::entry::Status;
use bstd::env::Env;
use bstd::fs::{Content, Dir, Durable, EntryKind, Fs, ReadWrite};
use bstd::mem::{Bytes, Frame, Tag};
use bstd::out::Out;
use bstd::path::Path;

struct EnvText<'a> {
    buffer: Guarded<'a, CapString>,
    status: Result<(), blaze_own::AllocFailure>,
}

impl<'a> EnvText<'a> {
    fn new(arena: blaze_own::Arena<'a>) -> Self {
        Self { buffer: guard(CapString::new(), arena.alloc()), status: Ok(()) }
    }

    fn as_str(&self) -> Result<&str, CliError> {
        self.status.map_err(alloc_err)?;
        Ok(self.buffer.as_str())
    }
}

impl Put for EnvText<'_> {
    fn put_str(&mut self, text: &str) {
        // Put cannot return errors. Keep the first failure until the caller reads the text.
        if self.status.is_ok() {
            with alloc = self.buffer.1 {
                self.status = self.buffer.0.try_push_str(text);
            }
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
const MAX_EXPORT_BYTES: usize = 128 * 1024;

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

fn alloc_err(error: blaze_own::AllocFailure) -> CliError {
    CliError::Context(format_usage_text(&error))
}

fn host_platform() -> Result<HostPlatform, CliError> {
    if cfg!(all(target_arch = "aarch64", target_os = "macos")) {
        Ok(HostPlatform::DarwinAarch64)
    } else if cfg!(all(target_arch = "aarch64", target_os = "linux", target_env = "gnu")) {
        Ok(HostPlatform::LinuxAarch64)
    } else if cfg!(all(target_arch = "aarch64", target_os = "none")) {
        Ok(HostPlatform::BlazeOsBareMetalAarch64)
    } else {
        Err(CliError::Usage("unsupported environment host platform"))
    }
}

fn open_blaze_home_dir(
    cx: &Cx, fs: &Fs, env: Option<&Env>,
) -> Result<Option<Dir<ReadWrite>>, CliError> {
    HomeRoot::from_env(env)?
        .map(|root| root.open_private(cx, fs)
            .map_err(|err| CliError::UsageText(format_usage_text(&err))))
        .transpose()
}

// Never replace readable state with a file that read_opt_file would refuse.
fn env_file_bytes(text: &str) -> Result<&[u8], CliError> {
    if text.len() > MAX_ENV_FILE_BYTES {
        return Err(CliError::Usage("encoded environment file exceeds the read limit"));
    }
    Ok(text.as_bytes())
}

fn initialize(cx: &Cx, dir: &Dir<ReadWrite>, name: &str, data: &[u8]) -> Result<(), CliError> {
    if !dir.publish_if_absent(cx, &Path::new(name)?, Content::bytes(data), Durable::Yes)? {
        return Err(CliError::UsageText(format_usage_text(&format_args!("refusing to overwrite {name}"))));
    }
    Ok(())
}

fn detect_repo_kind(cx: &Cx, root: &Dir<ReadWrite>) -> Result<RepoKind, CliError> {
    match root.look(cx, &Path::new(".git")?)?.look.kind {
        EntryKind::File | EntryKind::Dir => Ok(RepoKind::GitRepo),
        EntryKind::Gone => Ok(RepoKind::NonGitDir),
        EntryKind::Link | EntryKind::Other | EntryKind::Unknown => {
            Err(CliError::Usage("expected .git to be a readable directory or worktree file"))
        }
    }
}

fn rollback_target(action: &str, raw: Option<&str>) -> Result<Option<GenerationId>, CliError> {
    let Some(raw) = raw else { return Ok(None) };
    if action != "rollback" {
        return Err(CliError::Usage("generation id requires rollback"));
    }
    // Only an omitted argument may select the parent. Ledger IDs start at one.
    if raw.is_empty() || raw.len() > 20 || !raw.bytes().all(|b| b.is_ascii_digit()) {
        return Err(CliError::Usage("expected a decimal generation id"));
    }
    let id = raw.parse::<u64>().map_err(|error| {
        CliError::UsageText(format_usage_text(&format_args!("invalid generation id: {error}")))
    })?;
    if !matches!(usize::try_from(id), Ok(1..=blaze_env::generation::MAX_GENERATIONS)) {
        return Err(CliError::Usage("generation id outside ledger bounds"));
    }
    Ok(Some(GenerationId(id)))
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
    name.len() <= 255 && !matches!(name, "" | "." | "..")
        && name.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'.' | b'+'))
}

// A lock seal authenticates its encoding only. Resolve every requested row
// against the private pin set before reading the binary from the local store.
fn trusted_pin<'a>(
    pins: &VerifiedEnvLock<'a>, spec: PkgSpec<'_>,
) -> Result<LockedPkg<'a>, CliError> {
    let lock = pins.lock();
    let matches = |pkg: &LockedPkg<'_>| {
        pkg.name == spec.name && pkg.exact_version == spec.version_req
            && pkg.target == spec.target && match spec.cap_profile {
                CapProfile::Custom => [
                    CapProfile::ReadOnly, CapProfile::Workspace, CapProfile::Net, CapProfile::Full,
                ].iter().all(|p| pkg.cap_manifest_digest != p.default_manifest_digest()),
                CapProfile::ReadOnly | CapProfile::Workspace | CapProfile::Net | CapProfile::Full => {
                    pkg.cap_manifest_digest == spec.cap_profile.default_manifest_digest()
                }
            }
    };
    if matches(&lock.blaze_pin) {
        return Ok(lock.blaze_pin);
    }
    let packages = lock.packages.as_slice();
    let index = packages.partition_point(|p| (p.name, p.target) < (spec.name, spec.target));
    match packages.get(index) {
        Some(pkg) if matches(pkg) => Ok(*pkg),
        Some(_) | None => Err(CliError::UsageText(format_usage_text(&format_args!(
            "no matching trusted local pin for {}@{}", spec.name, spec.version_req
        )))),
    }
}

fn artifact_bytes<'a>(
    cx: &Cx, home: &Dir<ReadWrite>, path: &str, name: &str, bin: &str, scratch: &'a Frame,
) -> Result<Bytes<'a>, CliError> {
    let leaf = if bin.is_empty() { name.rsplit('/').next().unwrap_or(name) } else { bin };
    if !valid_leaf(leaf) {
        return Err(CliError::Usage("package binary must be a single file name"));
    }
    let mut file = EnvText::new(scratch.arena());
    file.str(path).byte(b'/').str(leaf);
    let mut bytes = Bytes::new_in(scratch, "local artifact");
    const LIMIT: usize = 512 << 20;
    let count = home.read_range_confined(cx, &Path::new(file.as_str()?)?, 0, LIMIT + 1, &mut bytes)?;
    if count != bytes.len() || count > LIMIT {
        return Err(CliError::Usage("inconsistent artifact length or artifact larger than 512 MiB"));
    }
    if bytes.is_empty() {
        return Err(CliError::Usage("empty local artifact"));
    }
    Ok(bytes)
}

fn verify_bytes<'a>(
    pkg: LockedPkg<'a>, raw_bytes: &'a [u8], arena: blaze_own::Arena<'a>,
) -> Result<blaze_env::VerifiedArtifact<'a>, CliError> {
    let candidate = CandidateArtifact {
        name: pkg.name,
        exact_version: pkg.exact_version,
        target: pkg.target,
        expected_blake3: pkg.blake3_digest,
        expected_sha256: pkg.sha256_digest,
        slsa_attestation_digest: pkg.slsa_attestation_digest,
        cap_manifest_digest: pkg.cap_manifest_digest,
    };
    verify_artifact(&ArtifactVerifyInput { candidate, raw_bytes }, arena).map_err(core_err)
}

fn local_artifact<'a>(
    cx: &Cx, home: &Dir<ReadWrite>, pins: &VerifiedEnvLock<'a>,
    spec: PkgSpec<'_>, arena: blaze_own::Arena<'a>,
) -> Result<blaze_env::VerifiedArtifact<'a>, CliError> {
    let pkg = trusted_pin(pins, spec)?;
    // New locks always point at the full digest. Even a legacy private pin
    // must have its bytes there before we can publish a new lock.
    let mut hex = [0; 64];
    let mut path = EnvText::new(arena);
    path.str("store/env/").str(pkg.blake3_digest.0.encode_hex_into(&mut hex)).str("/bin");
    let scratch = Frame::with_reserve(513 << 20, Tag::Other)
        .map_err(|err| CliError::UsageText(format_usage_text(&err)))?;
    let bytes = artifact_bytes(cx, home, path.as_str()?, pkg.name, spec.bin, &scratch)?;
    let raw = arena.try_put_slice(bytes.as_slice()).map_err(alloc_err)?;
    let verified = verify_bytes(pkg, raw, arena)?;
    if verified.as_locked().store_rel_path != path.as_str()? {
        return Err(CliError::Usage("verified artifact path differs from the path read"));
    }
    Ok(verified)
}

// The codec validates short legacy and full digest paths. Verify the actual
// selected path while comparing every other field to the independent pin.
fn check_artifact<'a>(
    cx: &Cx, home: &Dir<ReadWrite>, pkg: LockedPkg<'a>, pin: LockedPkg<'a>, bin: &str,
) -> Result<(), CliError> {
    if pkg != (LockedPkg { store_rel_path: pkg.store_rel_path, ..pin }) {
        return Err(CliError::Usage("artifact differs from trusted local pin"));
    }
    let scratch = Frame::with_reserve(513 << 20, Tag::Other)
        .map_err(|err| CliError::UsageText(format_usage_text(&err)))?;
    let bytes = artifact_bytes(cx, home, pkg.store_rel_path, pkg.name, bin, &scratch)?;
    verify_bytes(pin, bytes.as_slice(), scratch.arena())?;
    Ok(())
}

fn check_bound_lock(
    cx: &Cx, home: &Dir<ReadWrite>, pins: &VerifiedEnvLock<'_>, lock: &VerifiedEnvLock<'_>,
    toolchain: PkgSpec<'_>, packages: &[PkgSpec<'_>], vars: &[blaze_env::EnvVar<'_>],
) -> Result<(), CliError> {
    let data = lock.lock();
    if data.packages.len() != packages.len() || data.vars.as_slice() != vars {
        return Err(CliError::Usage("lock package count or variables differ from configuration"));
    }
    check_lock_inputs(packages, vars)?;
    check_artifact(cx, home, data.blaze_pin, trusted_pin(pins, toolchain)?, "")?;
    for (&pkg, &spec) in data.packages.as_slice().iter().zip(packages) {
        check_artifact(cx, home, pkg, trusted_pin(pins, spec)?, spec.bin)?;
    }
    Ok(())
}

// The evaluators sort packages by name and target first. Reject unsealable
// manifests before reading and retaining potentially large artifact bytes.
fn check_lock_inputs(packages: &[PkgSpec<'_>], vars: &[blaze_env::EnvVar<'_>]) -> Result<(), CliError> {
    if packages.len() > blaze_env::lock::MAX_LOCK_PACKAGES || vars.len() > blaze_env::lock::MAX_LOCK_VARS {
        return Err(CliError::Usage("manifest exceeds lock package or variable limits"));
    }
    if packages.windows(2).any(|pair| {
        matches!(pair, [a, b] if a.name == b.name && a.target == b.target)
    }) {
        return Err(CliError::Usage("duplicate package and target in manifest"));
    }
    if packages.iter().any(|pkg| !pkg.bin.is_empty() && !valid_leaf(pkg.bin)) {
        return Err(CliError::Usage("package binary must be a single file name"));
    }
    check_exports(vars)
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
    let host = Target::from_platform(host_platform()?);
    let manifest = eval_env_source(source, host, PureEvalBudget::SHIPPED, arena)
        .map_err(core_err)?;
    check_lock_inputs(manifest.packages.as_slice(), manifest.vars.as_slice())?;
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
            verified_pkgs.try_push(art).map_err(|refused| alloc_err(refused.why))?;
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

    check_repo_lock(&plan.next_lock)?;
    let encoded = encode_lock(&plan.next_lock, arena).map_err(core_err)?;
    let bytes = env_file_bytes(encoded.as_str())?;
    if let Some(text) = starter {
        if current_lock.is_some() {
            return Err(CliError::Usage("refusing to overwrite blaze.lock"));
        }
        initialize(cx, root, REPO_CONFIG_FILE, text.as_bytes())?;
        initialize(cx, root, REPO_LOCK_FILE, bytes)?;
    } else {
        replace_synced(cx, root, &Path::new(REPO_LOCK_FILE)?, bytes)?;
    }
    Ok(plan.next_lock)
}

fn check_running_pin(pin: LockedPkg<'_>) -> Result<(), CliError> {
    if pin.exact_version != BLAZE_VERSION.trim() {
        return Err(CliError::Usage("global Blaze pin does not match the running toolchain"));
    }
    Ok(())
}

fn check_global_artifacts(
    cx: &Cx, dir: &Dir<ReadWrite>, pins: &VerifiedEnvLock<'_>, platform: HostPlatform,
    checked_repo: Option<&VerifiedEnvLock<'_>>, packages: &[PkgSpec<'_>],
) -> Result<(), CliError> {
    let global = pins.lock();
    let toolchain = global.blaze_pin;
    if !checked_repo.is_some_and(|lock| lock.lock().blaze_pin == toolchain) {
        check_artifact(cx, dir, toolchain, toolchain, "")?;
    }
    for &pin in global.packages.as_slice() {
        if pin.target != platform {
            return Err(CliError::Usage("cannot put a foreign package on PATH"));
        }
        // check_bound_lock pairs each canonical spec with the row at the same index.
        // A different store path still needs verification at that spec's binary leaf.
        let key = (pin.name, pin.target, pin.exact_version);
        let at = packages.partition_point(|p| (p.name, p.target, p.version_req) < key);
        let spec = packages.get(at).filter(|p| (p.name, p.target, p.version_req) == key);
        let checked = spec.is_some() && checked_repo.is_some_and(|lock| {
            lock.lock().packages.as_slice().get(at) == Some(&pin)
        });
        if !checked {
            check_artifact(cx, dir, pin, pin, spec.map_or("", |p| p.bin))?;
        }
    }
    Ok(())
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
        check_global_toolchain(lock, host_platform()?)?;
    }
    if check_only {
        if let Some(src) = source {
            let platform = host_platform()?;
            let manifest = eval_env_source(src, Target::from_platform(platform),
                PureEvalBudget::SHIPPED, arena).map_err(core_err)?;
            let lock = repo_lock.as_ref().ok_or(CliError::Usage("missing blaze.lock"))?;
            check_repo_lock(lock)?;
            validate_repo_env(detect_repo_kind(cx, &root)?, Some(&manifest), Some(lock)).map_err(core_err)?;
            // A current lock seal alone cannot establish that the offline store is usable.
            if parsed.flag("offline") {
                let dir = home_dir.as_ref().ok_or(CliError::Usage("missing private Blaze home"))?;
                let pins = global_lock.as_ref().ok_or(CliError::Usage("missing private env.lock"))?;
                let toolchain = PkgSpec::attested("blaze", lock.lock().blaze_pin.exact_version, platform);
                check_bound_lock(cx, dir, pins, lock, toolchain,
                    manifest.packages.as_slice(), manifest.vars.as_slice())?;
                check_global_artifacts(cx, dir, pins, platform, Some(lock), manifest.packages.as_slice())?;
            }
        } else if parsed.flag("offline") {
            let dir = home_dir.as_ref().ok_or(CliError::Usage("missing private Blaze home"))?;
            let pins = global_lock.as_ref().ok_or(CliError::Usage("no local env.lock to verify"))?;
            check_running_pin(pins.lock().blaze_pin)?;
            check_global_artifacts(cx, dir, pins, host_platform()?, None, &[])?;
        }
        let mut line = EnvText::new(arena);
        if render_freshness_banner(&status, err.is_terminal(), &mut line) {
            err.write(cx, line.as_str()?)?;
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
        out.line(cx, msg.as_str()?)?;
    } else if let Some(hdir) = home_dir {
        if status != blaze_env::FreshnessStatus::Current {
            return Err(CliError::Usage("a newer release is required but no verified local update is available"));
        }
        let pins = global_lock.as_ref().ok_or(CliError::Usage("no local env.lock to verify"))?;
        // This command verifies the existing pin, including its legacy store
        // location. Only publishing a new lock requires the full digest path.
        let pin = pins.lock().blaze_pin;
        check_running_pin(pin)?;
        check_artifact(cx, &hdir, pin, pin, "")?;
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

    if arg2.is_some() && !matches!(action, "hook" | "apply") {
        return Err(CliError::Usage("a shell is only valid for hook or apply"));
    }
    if parsed.flag("json") && action != "status" {
        return Err(CliError::Usage("--json requires status"));
    }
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
            let text = arena.try_put_str(starter.as_str()?).map_err(alloc_err)?;
            let locked = lock_repo_env(cx, &root, open_blaze_home_dir(cx, fs, env)?.as_ref(), Some(text), arena)?;
            let mut msg = EnvText::new(arena);
            {
                let s = &mut msg;
                s.str("initialized `blaze.rs` and sealed `blaze.lock` (digest ")
                    .show(&locked.lock_digest())
                    .byte(b')');
            }
            out.line(cx, msg.as_str()?)?;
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
            out.line(cx, msg.as_str()?)?;
            Ok(Status::OK)
        }
        "status" => {
            let repo_kind = detect_repo_kind(cx, &root)?;
            let manifest_opt = match read_opt_file(cx, &root, REPO_CONFIG_FILE, arena)? {
                Some(src) => Some(
                    eval_env_source(
                        src,
                        Target::from_platform(host_platform()?),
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
            if let Some(lock) = lock_opt.as_ref() {
                check_repo_lock(lock)?;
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
                    out.line(cx, msg.as_str()?)?;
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
            out.line(cx, msg.as_str()?)?;
            Ok(Status::OK)
        }
        "hook" => {
            let shell = arg2
                .and_then(ShellKind::parse)
                .ok_or(CliError::Usage("`blaze env hook` requires a shell: `bash`, `zsh`, or `fish`"))?;
            let mut hook = EnvText::new(arena);
            render_shell_hook(shell, &mut hook);
            out.write(cx, hook.as_str()?)?;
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
                        Target::from_platform(host_platform()?),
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
            // A cache hit skips rendering only. The referenced files may
            // have changed independently of the lock digests.
            if let Some(pins) = global_lock.as_ref() {
                check_shell_lock(pins, LayerKind::Home)?;
                let dir = home_dir.as_ref().ok_or(CliError::Usage("missing private Blaze home"))?;
                let platform = host_platform()?;
                check_global_toolchain(pins, platform)?;
                // An unlocked local manifest cannot select which global binary we verify.
                let packages = if let (Some(lock), Some(manifest)) = (active_repo_lock, manifest_opt.as_ref()) {
                    check_repo_lock(lock)?;
                    let toolchain = PkgSpec::attested("blaze", lock.lock().blaze_pin.exact_version, platform);
                    let packages = manifest.packages.as_slice();
                    check_bound_lock(cx, dir, pins, lock, toolchain, packages, manifest.vars.as_slice())?;
                    packages
                } else {
                    &[]
                };
                check_global_artifacts(cx, dir, pins, platform, active_repo_lock, packages)?;
            } else if active_repo_lock.is_some() {
                return Err(CliError::Usage("missing private env.lock to verify repository artifacts"));
            }
            let delta = compute_shell_delta(
                &EnvDeltaOpts {
                    blaze_home: arena.try_put_str(blaze_home.as_str()).map_err(alloc_err)?,
                    global_lock: global_lock.as_ref(),
                    active_repo_lock,
                    prev_state: &prev_state,
                },
                arena,
            )
            .map_err(core_err)?;

            // Count one separator per component (the last accounts for NUL).
            let prefix_bytes = delta.path_prepend.as_slice().iter().fold("PATH=".len(), |bytes, path| {
                bytes.saturating_add(path.len()).saturating_add(1)
            });
            if prefix_bytes > MAX_EXPORT_BYTES {
                return Err(CliError::Usage("generated PATH prefix exceeds 128 KiB"));
            }
            let mut script = EnvText::new(arena);
            render_shell_delta(&delta, shell, &mut script);
            out.write(cx, script.as_str()?)?;
            Ok(Status::OK)
        }
        _action => Err(CliError::Usage("unknown `blaze env` action")),
    }
}

// Shell quoting protects a literal value, but several shell variables evaluate it again.
fn shell_key(key: &str) -> bool {
    blaze_env::is_valid_env_key(key)
        && !key.starts_with("_BLAZE_")
        && !matches!(key, "MAILPATH" | "mailpath" | "MODULE_PATH" | "module_path" | "ZLE_RPROMPT_INDENT")
}

fn check_exports(vars: &[blaze_env::EnvVar<'_>]) -> Result<(), CliError> {
    for var in vars {
        if !shell_key(var.key) || var.value.contains('\0') {
            return Err(CliError::Usage("invalid shell variable"));
        }
        // Include '=' and the terminating NUL in the per-string exec budget.
        if var.key.len().saturating_add(var.value.len()) > MAX_EXPORT_BYTES - 2 {
            return Err(CliError::Usage("shell variable exceeds 128 KiB"));
        }
    }
    Ok(())
}

fn check_global_toolchain(lock: &VerifiedEnvLock<'_>, platform: HostPlatform) -> Result<(), CliError> {
    let pin = &lock.lock().blaze_pin;
    if pin.target != platform || pin.cap_manifest_digest != CapProfile::Workspace.default_manifest_digest() {
        return Err(CliError::Usage("global Blaze pin does not match the host or workspace profile"));
    }
    Ok(())
}

// validate_repo_env owns layer, manifest, version and capability matching.
fn check_repo_lock(lock: &VerifiedEnvLock<'_>) -> Result<(), CliError> {
    check_shell_lock(lock, LayerKind::Repo)?;
    let host = host_platform()?;
    if lock.lock().blaze_pin.target != host
        || lock.lock().packages.as_slice().iter().any(|pkg| pkg.target != host)
    {
        return Err(CliError::Usage("blaze.lock does not match the current platform"));
    }
    Ok(())
}

fn check_shell_lock(lock: &VerifiedEnvLock<'_>, layer: LayerKind) -> Result<(), CliError> {
    let data = lock.lock();
    if data.layer != layer
        || data.packages.as_slice().iter().any(|pkg| !pkg.name.split('/').all(valid_leaf))
    {
        return Err(CliError::Usage("invalid layer or package name"));
    }
    check_exports(data.vars.as_slice())
}

fn load_ledger<'a>(
    cx: &Cx, dir: &Dir<ReadWrite>, name: &'static str, layer: LayerKind, arena: blaze_own::Arena<'a>,
) -> Result<GenerationLedger<'a>, CliError> {
    let Some(raw) = read_opt_file(cx, dir, name, arena)? else {
        return Ok(GenerationLedger::new());
    };
    let ledger = decode_ledger(raw, arena).map_err(core_err)?;
    // decode_ledger owns the seal, sequence, parent and active-pointer invariants.
    if ledger.records().iter().any(|rec| rec.layer != layer) {
        return Err(CliError::Usage("invalid generation layer"));
    }
    Ok(ledger)
}

fn change_generation<'a>(
    cx: &Cx, dir: &Dir<ReadWrite>, name: &'static str, layer: LayerKind, dry_run: bool,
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
        let bytes = env_file_bytes(encoded.as_str())?;
        if let Some(guard) = lock.as_ref() {
            guard.publish_synced(cx, &Path::new(name)?, bytes)?;
        }
        Ok(rec)
    })();
    let Some(lock) = lock else { return result };
    match (result, lock.unlock(cx)) {
        (result, Ok(())) => result,
        (Ok(_), Err(unlock)) => Err(CliError::Fs(unlock)),
        // Reserve space for both causes in the CLI's 160-byte diagnostic.
        (Err(change), Err(unlock)) => Err(CliError::UsageText(format_usage_text(&format_args!(
            "generation: {} / unlock: {}", TextHead::<65>::shown(&change), TextHead::<65>::shown(&unlock)
        )))),
    }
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
    let target = rollback_target(action, gen_arg)?;
    let frame = lock_frame(matches!(action, "lock" | "update"))?;
    let arena = frame.as_ref().unwrap_or(cx.frame()).arena();
    let home_dir = open_blaze_home_dir(cx, fs, env)?
        .ok_or(CliError::Usage("cannot open `$HOME/.blaze`; set `$HOME` or `$BLAZE_HOME`"))?;
    let plat = host_platform()?;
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
            let text = starter.as_str()?;
            if dry_run {
                if home_dir.look(cx, &Path::new(HOME_CONFIG_FILE)?)?.look.kind != EntryKind::Gone {
                    return Err(CliError::Usage("refusing to overwrite home.rs"));
                }
                out.line(cx, "would initialize home.rs")?;
                return Ok(Status::OK);
            }
            initialize(cx, &home_dir, HOME_CONFIG_FILE, text.as_bytes())?;
            out.line(cx, "initialized `~/.blaze/home.rs` (standalone HomeSpec)")?;
            Ok(Status::OK)
        }
        "lock" | "update" => {
            let src = read_opt_file(cx, &home_dir, HOME_CONFIG_FILE, arena)?.ok_or_else(|| {
                CliError::Usage("no `~/.blaze/home.rs` found; run `blaze home init` first")
            })?;
            let spec = eval_home_source(src, host, PureEvalBudget::SHIPPED, arena)
                .map_err(core_err)?;
            check_lock_inputs(spec.packages.as_slice(), spec.vars.as_slice())?;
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
                .map_err(core_err)?;
            for p in spec.packages.as_slice() {
                let art = local_artifact(cx, &home_dir, &pins, *p, arena)?;
                lock.packages.try_push(&arena, art.as_locked())
                    .map_err(core_err)?;
            }
            let sealed = VerifiedEnvLock::seal(lock, arena).map_err(core_err)?;
            check_shell_lock(&sealed, LayerKind::Home)?;
            let encoded = encode_lock(&sealed, arena).map_err(core_err)?;
            let bytes = env_file_bytes(encoded.as_str())?;
            if dry_run {
                out.line(cx, "would seal home.lock")?;
                return Ok(Status::OK);
            }
            replace_synced(cx, &home_dir, &Path::new(HOME_LOCK_FILE)?, bytes)?;
            let mut msg = EnvText::new(arena);
            {
                let s = &mut msg;
                s.str("sealed `~/.blaze/home.lock` (digest ")
                    .show(&sealed.lock_digest())
                    .byte(b')');
            }
            out.line(cx, msg.as_str()?)?;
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
            out.write(cx, summary.as_str()?)?;
            if action == "diff" {
                return Ok(Status::OK);
            }

            let lock_raw = read_opt_file(cx, &home_dir, HOME_LOCK_FILE, arena)?.ok_or_else(|| {
                CliError::Usage("missing `~/.blaze/home.lock`; run `blaze home lock` before switching")
            })?;
            let lock = verify_and_decode_lock(lock_raw, arena).map_err(core_err)?;
            check_shell_lock(&lock, LayerKind::Home)?;
            let verified = VerifiedSwitch::verify(plan, &lock).map_err(core_err)?;
            let pins = private_pins(cx, &home_dir, arena)?;
            let version = if spec.blaze_version.is_empty() { BLAZE_VERSION.trim() } else { spec.blaze_version };
            check_bound_lock(cx, &home_dir, &pins, &lock, PkgSpec::attested("blaze", version, plat),
                spec.packages.as_slice(), spec.vars.as_slice())?;
            let rec = change_generation(cx, &home_dir, HOME_LEDGER_FILE, LayerKind::Home, dry_run,
                arena, |ledger| ledger.commit_switch(arena, &verified))?;

            let mut line = EnvText::new(arena);
            {
                let s = &mut line;
                s.str(if dry_run { "would switch" } else { "switched" }).str(" generation ledger only: `blaze home` -> generation ")
                    .show(&rec.gen_id)
                    .str(" (closure ")
                    .show(&rec.system_blake3)
                    .byte(b')');
            }
            out.line(cx, line.as_str()?)?;
            Ok(Status::OK)
        }
        "rollback" => {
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
            out.line(cx, line.as_str()?)?;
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
            out.line(cx, line.as_str()?)?;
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
    let target = rollback_target(action, parsed.positional(1))?;
    let frame = lock_frame(action == "init")?;
    let arena = frame.as_ref().unwrap_or(cx.frame()).arena();
    let dry_run = parsed.flag("dry-run");
    let plat = match parsed.opt("platform") {
        Some(raw) => HostPlatform::parse(raw)
            .ok_or(CliError::Usage("unknown `--platform` (expected darwin, linux, or bare-metal)"))?,
        None => host_platform()?,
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
            let starter_str = arena.try_put_str(starter.as_str()?).map_err(alloc_err)?;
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
            let bytes = env_file_bytes(lock_wire.as_str())?;
            if root.look(cx, &Path::new(SYSTEM_LOCK_FILE)?)?.look.kind != EntryKind::Gone {
                return Err(CliError::Usage("refusing to overwrite system.lock"));
            }
            if dry_run {
                if root.look(cx, &Path::new(SYSTEM_CONFIG_FILE)?)?.look.kind != EntryKind::Gone {
                    return Err(CliError::Usage("refusing to overwrite system.rs"));
                }
                out.line(cx, "would initialize system.rs and seal system.lock")?;
                return Ok(Status::OK);
            }
            initialize(cx, &root, SYSTEM_CONFIG_FILE, starter_str.as_bytes())?;
            initialize(cx, &root, SYSTEM_LOCK_FILE, bytes)?;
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
            out.write(cx, summary.as_str()?)?;
            if action == "diff" {
                return Ok(Status::OK);
            }

            let lock_raw = read_opt_file(cx, &root, SYSTEM_LOCK_FILE, arena)?.ok_or_else(|| {
                CliError::Usage("missing `system.lock` (Rule 3 + Rule 74); seal `system.lock` before `blaze os switch`")
            })?;
            let lock = verify_and_decode_lock(lock_raw, arena).map_err(core_err)?;
            check_shell_lock(&lock, LayerKind::System)?;
            let verified = VerifiedSwitch::verify(plan, &lock).map_err(core_err)?;
            let state_dir = state_dir()?;
            let pins = private_pins(cx, &state_dir, arena)?;
            let version = if spec.blaze_version.is_empty() { BLAZE_VERSION.trim() } else { spec.blaze_version };
            let toolchain = PkgSpec::attested("blaze", version, plat).with_cap(CapProfile::Full);
            let embedded = spec.embedded_home.as_ref();
            if embedded.is_some_and(|h| !h.blaze_version.is_empty() && h.blaze_version != version) {
                return Err(CliError::Usage("embedded home requires a different Blaze version"));
            }
            let vars = embedded.map_or_else(Default::default, |h| h.vars.as_slice());
            let home_packages = embedded.map_or_else(Default::default, |h| h.packages.as_slice());
            let packages = with alloc = arena.alloc() {
                let mut rows = Scratch::new();
                for &pkg in spec.packages.as_slice().iter().chain(home_packages) {
                    rows.try_push(pkg).map_err(|refused| alloc_err(refused.why))?;
                }
                rows.as_mut_slice().sort_unstable_by_key(|pkg| (pkg.name, pkg.target));
                rows
            };
            check_bound_lock(cx, &state_dir, &pins, &lock, toolchain, packages.as_slice(), vars)?;
            let rec = change_generation(cx, &state_dir, SYSTEM_LEDGER_FILE, LayerKind::System, dry_run,
                arena, |ledger| ledger.commit_switch(arena, &verified))?;

            let mut line = EnvText::new(arena);
            {
                let s = &mut line;
                s.str(if dry_run { "would switch" } else { "switched" }).str(" generation ledger only: `blazeOS` (")
                    .show(&rec.platform)
                    .str(") -> generation ")
                    .show(&rec.gen_id)
                    .str(" (closure ")
                    .show(&rec.system_blake3)
                    .byte(b')');
            }
            out.line(cx, line.as_str()?)?;
            Ok(Status::OK)
        }
        "rollback" => {
            let state_dir = state_dir()?;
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
            out.line(cx, line.as_str()?)?;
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
            out.write(cx, buf.as_str()?)?;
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
            out.line(cx, line.as_str()?)?;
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
                out.str("  + dotfile ").escaped(rel_path).str(" (").show(mode).str(")\n");
            }
            DotfileChange::Remove { rel_path } => {
                out.str("  - dotfile ").escaped(rel_path).byte(b'\n');
            }
        }
    }
    for svc in plan.services.as_slice() {
        match svc {
            ServiceChange::Start { name, exec_path } => {
                out.str("  + service start ").escaped(name).str(" -> ").escaped(exec_path).byte(b'\n');
            }
            ServiceChange::Reload { name, exec_path } => {
                out.str("  ~ service reload ").escaped(name).str(" -> ").escaped(exec_path).byte(b'\n');
            }
            ServiceChange::Stop { name } => {
                out.str("  - service stop ").escaped(name).byte(b'\n');
            }
        }
    }
    for def in plan.darwin_defaults.as_slice() {
        match def {
            DefaultChange::Set { domain, key, value } => {
                out.str("  ~ default ")
                    .escaped(domain)
                    .byte(b' ')
                    .escaped(key)
                    .str(" = ")
                    .escaped(value)
                    .byte(b'\n');
            }
            DefaultChange::Delete { domain, key } => {
                out.str("  - default ").escaped(domain).byte(b' ').escaped(key).byte(b'\n');
            }
        }
    }
    for sys in plan.linux_sysctls.as_slice() {
        match sys {
            SysctlChange::Set { key, value } => {
                out.str("  ~ sysctl ").escaped(key).str(" = ").escaped(value).byte(b'\n');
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
    use super::{
        check_exports, check_lock_inputs, rollback_target, shell_key, valid_leaf,
        GenerationId, HostPlatform, LockedPkg, PkgSpec, MAX_EXPORT_BYTES,
    };
    use blaze_env::{ArtifactBlake3, ArtifactSha256, CapManifestDigest, SlsaAttestationDigest};

    #[test]
    fn only_an_omitted_generation_selects_the_parent() {
        assert!(matches!(rollback_target("rollback", None), Ok(None)));
        assert!(matches!(rollback_target("rollback", Some("1")), Ok(Some(GenerationId(1)))));
        assert!(matches!(rollback_target("rollback", Some("4096")), Ok(Some(GenerationId(4096)))));
        assert!(rollback_target("switch", Some("1")).is_err());
        for raw in ["", "0", "4097", "18446744073709551616", "000000000000000000001", "1é", "+1", " 1"] {
            assert!(rollback_target("rollback", Some(raw)).is_err());
        }
    }

    #[test]
    fn reject_unsealable_manifest_before_artifact_reads() {
        let pkg = PkgSpec::attested("tool", "1", HostPlatform::LinuxAarch64);
        assert!(check_lock_inputs(&[pkg], &[]).is_ok());
        assert!(check_lock_inputs(&[pkg, pkg], &[]).is_err());
        assert!(check_lock_inputs(&[PkgSpec { bin: "../tool", ..pkg }], &[]).is_err());
    }

    #[test]
    fn shell_variable_budget_includes_separator_and_terminator() -> Result<(), core::str::Utf8Error> {
        const VALUE: &[u8] = &[b'x'; MAX_EXPORT_BYTES - 3];
        let var = blaze_env::EnvVar { key: "X", value: core::str::from_utf8(VALUE)? };
        assert!(check_exports(&[var]).is_ok());
        assert!(check_exports(&[blaze_env::EnvVar { key: "XX", ..var }]).is_err());
        assert!(check_exports(&[blaze_env::EnvVar { value: "a\0b", ..var }]).is_err());
        Ok(())
    }

    #[test]
    fn reject_shell_control_variables_and_invalid_names() {
        for key in ["PROMPT_COMMAND", "BASH_ENV", "PATH", "path", "_BLAZE_KEYS", "a;echo", "LD_PRELOAD",
            "chpwd_functions", "precmd_functions", "HISTSIZE", "OPTIND", "MAILPATH", "module_path",
            "MODULE_PATH", "mailpath", "ZLE_RPROMPT_INDENT"] {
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
        assert!(pkg.validate().is_ok());
        pkg.store_rel_path = "store/env/abababababababababababababababababababababababababababababababab/bin";
        assert!(pkg.validate().is_ok());
        assert!(!valid_leaf("indexable-inc/blaze"));
        assert!(!valid_leaf(".."));
        assert!(!valid_leaf("bad\0leaf"));
        assert!(core::str::from_utf8(&[b'x'; 255]).is_ok_and(valid_leaf));
        assert!(core::str::from_utf8(&[b'x'; 256]).is_ok_and(|leaf| !valid_leaf(leaf)));
        assert!(valid_leaf("blaze"));
        for path in ["store/env/aaaaaaaaaaaaaaaa/bin", "store/env/abababababababab/bin:/tmp", "../bin"] {
            pkg.store_rel_path = path;
            assert!(pkg.validate().is_err());
        }
    }
}
