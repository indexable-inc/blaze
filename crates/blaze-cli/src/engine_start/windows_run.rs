//! Windows ARM64 runs pure programs in the interpreter and serves native code
//! to a single-use confined launcher. Only --allow-all permits an unrestricted
//! standalone PE or, together with --jit, an unrestricted launcher.

use blaze_ladder::code_records::{Builder, MemoryStore, PanicStrategy};
use blaze_ladder::run::special::{EntryForm, GuestPersonality, StartHead};
use blaze_screen::{Step, Watch};
use bstd::Cx;
use bstd::entry::Status;
use bstd::fs::{Dir, ReadWrite, RemoveAllOpts, TempDirError, Unsynced, WalkLimits};
use bstd::procs::{ForegroundGuard, ParentDeath, RunSpec, Started, Streams, Waited};

use super::{CliError, Ignore, Phases, Standing, StartError, program, run_package};
use crate::cap_sandbox::CapCliFlags;
use crate::fast_run::FastRunMode;
use crate::own_process::{self, OwnError};
use crate::run_parent::{self, Front, Lazy, Needs};

pub(super) const fn on_host() -> bool {
    crate::graph::TargetTriple::Aarch64PcWindowsMsvc.is_host()
}

pub(super) const REQUIRES_NATIVE: &str =
    "Windows ARM64 native execution requires an authorized local launcher";

fn scoped_caps(caps: CapCliFlags<'_>) -> bool {
    !caps.allow_read.is_empty() || !caps.allow_write.is_empty() || !caps.allow_env.is_empty()
        || !caps.allow_net.is_empty() || !caps.allow_run.is_empty()
}

fn check_options(
    caps: CapCliFlags<'_>,
    remote: bool,
    grants: bool,
    telemetry: bool,
    mode: FastRunMode,
) -> Result<(), CliError> {
    if remote {
        return Err(CliError::Usage("Windows ARM64 cannot confine a remote run"));
    }
    if grants || scoped_caps(caps) {
        return Err(CliError::Usage("Windows ARM64 cannot enforce per-capability or hosted grants"));
    }
    if telemetry {
        return Err(CliError::Usage("--open and --live are unavailable on Windows ARM64"));
    }
    if caps.allow_all && mode == FastRunMode::ForceInproc {
        return Err(CliError::Usage("Windows ARM64 --allow-all requires a separate process and conflicts with BLAZE_INPROC=1"));
    }
    Ok(())
}

const RESTRICTED: [&str; 6] = [
    crate::cap_sandbox::BLAZE_CAP_MANIFEST_VAR,
    crate::cap_sandbox::BLAZE_CAP_LANDLOCK_VAR,
    crate::cap_sandbox::BLAZE_CAP_SEATBELT_VAR,
    crate::grant_spec::VAR,
    blaze_launch::grants::VAR,
    bstd::entry::SPEC_MARK,
];

fn restricted(name: &[u8]) -> bool {
    RESTRICTED.iter().any(|key| name.eq_ignore_ascii_case(key.as_bytes()))
}

fn check_environment(env: &bstd::env::Env) -> Result<(), CliError> {
    const REFUSED: &str = "Windows ARM64 cannot enforce inherited capability or grant restrictions on a native run";
    // Missing permission to read an inherited ceiling cannot prove its absence.
    // Read names as bytes, including values outside UTF-8 and mixed-case keys.
    for key in RESTRICTED {
        let name = bstd::env::VarName::new(key).map_err(CliError::EnvName)?;
        if env.get_os(&name).map_err(CliError::EnvNotAllowed)?.is_some() {
            return Err(CliError::Usage(REFUSED));
        }
    }
    for (name, value) in env.each_os() {
        if restricted(name.as_bytes()) {
            return Err(CliError::Usage(REFUSED));
        }
        if name.as_bytes().eq_ignore_ascii_case(crate::fast_run::BLAZE_INPROC_ENV.as_bytes()) {
            let raw = value.to_str().map_err(|_| CliError::Usage("BLAZE_INPROC must be UTF-8"))?;
            let mode = FastRunMode::from_env_and_flag(Some(raw), false).map_err(|err| CliError::Usage(err.summary()))?;
            if mode == FastRunMode::ForceInproc {
                return Err(CliError::Usage("Windows ARM64 native execution conflicts with BLAZE_INPROC=1"));
            }
        }
    }
    Ok(())
}

fn checked_environment<'e>(cx: &Cx, env: Option<&'e bstd::env::Env>) -> Result<&'e bstd::env::Env, CliError> {
    if cx.is_simulated() {
        return Err(CliError::Usage("a simulated command cannot start a native Windows executable"));
    }
    let Some(env) = env else {
        return Err(CliError::Usage("Windows ARM64 requires the environment to verify inherited permissions"));
    };
    check_environment(env)?;
    Ok(env)
}

/// Windows tests always use a fresh, confined child. No option can turn a
/// test into an unrestricted run, or opt into reusing another test's process.
pub(super) fn check_tests(
    cx: &Cx,
    standing: &Standing<'_, '_>,
    launch: &program::Launch<'_>,
    args: &crate::test_args::TestArgs<'_, '_>,
) -> Result<(), CliError> {
    if !standing.target.is_host() || standing.is_remote || program::is_remote_checkout(cx, standing.checkout)? {
        return Err(CliError::Usage("Windows ARM64 tests require a local checkout and the host target"));
    }
    if launch.cap_flags.allow_all || scoped_caps(launch.cap_flags)
        || !launch.grants.is_empty() || !launch.grants_specs.is_empty() || !launch.raw_grants.is_empty()
    {
        return Err(CliError::Usage("Windows ARM64 tests cannot override the test sandbox"));
    }
    if args.process_mode == blaze_run::zygote::ProcessMode::One {
        return Err(CliError::Usage("Windows ARM64 tests require a separate process per test"));
    }
    if args.selection_mode == Some(crate::test_args::TestSelectionMode::SmartAffected) {
        return Err(CliError::Usage("Windows ARM64 tests cannot reuse previous results for --affected"));
    }
    checked_environment(cx, launch.env)?;
    Ok(())
}

/// Proof that the local command explicitly selected an unrestricted native run.
pub(super) struct Local<'e>(&'e bstd::env::Env);

pub(super) enum Run<'e> {
    Interpreter,
    Standalone(Local<'e>),
    Jit(Jit<'e>),
}

pub(super) enum Jit<'e> {
    Trusted(Local<'e>),
    Confined { home: crate::store::HomeRoot<'e>, explicit: bool },
}

impl Jit<'_> {
    pub(super) fn confined(&self) -> bool {
        matches!(self, Self::Confined { .. })
    }

    pub(super) fn explicit(&self) -> bool {
        matches!(self, Self::Trusted(_) | Self::Confined { explicit: true, .. })
    }
}

/// Check the request before resolving a package, fetching a remote, trying a
/// prebuilt or starting the checker. Recheck the resolved checkout at launch.
pub(super) fn check_jit_request(cx: &Cx, flags: &crate::Flags<'_>, env: Option<&bstd::env::Env>) -> Result<(), CliError> {
    check_jit_options(flags, env)?;
    checked_environment(cx, env)?;
    Ok(())
}

fn check_jit_options(flags: &crate::Flags<'_>, env: Option<&bstd::env::Env>) -> Result<(), CliError> {
    if super::requested_run_mode(env)? == FastRunMode::ForceInproc {
        return Err(CliError::Usage("Windows ARM64 --jit conflicts with BLAZE_INPROC=1"));
    }
    if flags.multi_target_count() != 1 || !flags.target_triple()?.is_host() {
        return Err(CliError::Usage("Windows ARM64 --jit requires a single host target"));
    }
    if flags.dir.is_some_and(|s| blaze_fetch::remote_spec::is_any_remote_spec(s)
        || super::is_store_bundle_target(s) || crate::pkg_picker::parse_tilde_query(s).is_some()
        || crate::single_file::is_script_arg(s))
    {
        return Err(CliError::Usage("Windows ARM64 --jit requires a local source checkout"));
    }
    if flags.pgo_profile.is_some() || !flags.swarm_peers.is_empty() || flags.refresh_github
        || flags.prebuilt_policy == blaze_fetch::attested::PrebuiltPolicy::RequireAttestedPrebuilt
        || crate::env_var(env, crate::prebuilt_run::BLAZE_PEERS_VAR)?.is_some()
    {
        return Err(CliError::Usage("Windows ARM64 --jit does not support PGO, refresh, peers or prebuilt artifacts"));
    }
    if flags.origin.is_some() || flags.origin_key.is_some() || flags.remote_cache.is_some()
        || crate::env_var(env, crate::store::remote_cas_client::BLAZE_REMOTE_CACHE_VAR)?.is_some()
    {
        return Err(CliError::Usage("Windows ARM64 --jit requires a local cache without a shared origin"));
    }
    check_options(
        super::capability_flags(flags),
        false,
        !flags.grants.is_empty() || !flags.grants_specs.is_empty() || !flags.raw_grants.is_empty(),
        flags.live || flags.open == blaze_run::viewer::OpenExplore::Open,
        super::requested_run_mode(env)?,
    )
}

pub(super) fn authorize_local_run<'e>(
    cx: &Cx,
    standing: &Standing<'e, '_>,
    launch: &program::Launch<'e>,
    targets: usize,
    explicit: bool,
) -> Result<Run<'e>, CliError> {
    if targets != 1 || !standing.target.is_host() {
        return Err(CliError::Usage("Windows ARM64 run requires a single host target"));
    }
    check_options(
        launch.cap_flags,
        standing.is_remote || program::is_remote_checkout(cx, standing.checkout)?,
        !launch.grants.is_empty() || !launch.grants_specs.is_empty() || !launch.raw_grants.is_empty(),
        launch.live || launch.open == blaze_run::viewer::OpenExplore::Open,
        super::requested_run_mode(launch.env)?,
    )?;
    if !explicit && super::requested_run_mode(launch.env)? == FastRunMode::ForceInproc {
        return Ok(Run::Interpreter);
    }
    let env = checked_environment(cx, launch.env)?;
    if launch.cap_flags.allow_all {
        let local = Local(env);
        return Ok(if explicit { Run::Jit(Jit::Trusted(local)) } else { Run::Standalone(local) });
    }
    let home = standing.place.home_root().ok_or_else(|| CliError::Store(crate::store::StoreFailure::NoHome))?;
    Ok(Run::Jit(Jit::Confined { home, explicit }))
}

fn child_error<#[blaze::linear] E: core::fmt::Display>(cx: &Cx, why: E) -> CliError {
    let shown = bstd::mem::format_in!(cx.frame(), "{why}").as_str().into();
    bstd::error::ignored(why, Ignore::KeptAsWords);
    CliError::Start(StartError::Child { shown })
}

/// A failed build, refused spawn or child error still finishes the private directory.
fn with_private_dir<T>(
    cx: &Cx,
    parent: &Dir<ReadWrite>,
    home: crate::store::HomeRoot<'_>,
    err: &bstd::out::Out,
    work: impl FnOnce(&str) -> Result<T, CliError>,
) -> Result<T, CliError> {
    let temp = parent.temp_dir(cx, "run", Unsynced::No).map_err(|why| match why {
        TempDirError::Fs(error) => CliError::Fs(error),
        TempDirError::Name(error) => CliError::Path(error),
        TempDirError::Stopped(error) => child_error(cx, error),
        TempDirError::Prefix { .. } => CliError::Text { what: "invalid temporary run directory prefix" },
    })?;
    let dir = home.format_subpath(temp.path().as_str(), cx.frame());
    let result = match parent.make_private(cx, temp.path()) {
        Ok(_) => work(dir.as_str()),
        Err(why) => Err(child_error(cx, why)),
    };
    let limits = WalkLimits { folders: 8, entries: 128, depth: 4 };
    if let Err(why) = temp.finish(cx, RemoveAllOpts { limits, frame: cx.frame() }) {
        let told = err.line(cx, format_args!("blaze run: private directory cleanup failed: {why}"));
        bstd::error::ignored(why, Ignore::ChildStatusWins);
        if let Err(unsaid) = told {
            bstd::error::ignored(unsaid, Ignore::ChildStatusWins);
        }
    }
    result
}

fn with_output(
    cx: &Cx,
    parent: &Dir<ReadWrite>,
    home: crate::store::HomeRoot<'_>,
    err: &bstd::out::Out,
    work: impl FnOnce(&str) -> Result<Status, CliError>,
) -> Result<Status, CliError> {
    with_private_dir(cx, parent, home, err, |dir| {
        let output = bstd::mem::format_in!(cx.frame(), "{dir}/program.exe");
        work(output.as_str())
    })
}

fn spawn_standalone(
    cx: &Cx,
    host: &bstd::host::Host,
    path: &str,
    bin: &str,
    args: &[&str],
    env: &[(&str, &str)],
) -> Result<Status, CliError> {
    let spawner = host.spawner().map_err(CliError::Missing)?;
    let spec = RunSpec {
        program: path,
        arg0: Some(bin),
        args,
        env,
        dir: ".",
        streams: Streams::INHERIT,
        own_group: false,
        parent_death: ParentDeath::STRONGEST,
    };
    let _foreground = ForegroundGuard::enter().map_err(|why| child_error(cx, why))?;
    let Started { mut child, pipes: _ } = spawner.start(cx, &spec).map_err(|why| child_error(cx, why))?;
    loop {
        match child.wait(bstd::Deadline::NEVER).map_err(|why| child_error(cx, why))? {
            Waited::Ended(exit) => return Ok(Status(crate::run_parent::status_of(exit))),
            Waited::Running(still) => child = still,
        }
    }
}

/// Never forward another launcher's instructions or channel handles. Windows
/// environment keys are case-insensitive.
fn guest_environment(env: &bstd::env::Env) -> impl Iterator<Item = (&str, &str)> {
    const LAUNCH: &[u8] = b"BLAZE_LAUNCH_";
    env.each().filter(|(name, _)| {
        !name.as_bytes().get(..LAUNCH.len()).is_some_and(|p| p.eq_ignore_ascii_case(LAUNCH))
    })
}

fn guest_form(head: StartHead, panic: PanicStrategy) -> Result<&'static str, CliError> {
    match (panic, head.personality) {
        (PanicStrategy::Abort, None) | (PanicStrategy::Unwind, Some(GuestPersonality::RustArm64SehV1(_))) => {}
        _ => return Err(CliError::Usage("Windows ARM64 --jit requires panic=abort or the Rust ARM64 SEH v1 runtime")),
    }
    match head.line.form {
        EntryForm::CMain => Ok("c"),
        // Direct no_std roots do not prove a fn() -> () ABI. Only a std
        // lang_start shim or the program's explicit C main contract is usable.
        EntryForm::Unit | EntryForm::Hosted | EntryForm::Comptime => {
            Err(CliError::Usage("Windows ARM64 --jit requires a Rust std main or an exported C main"))
        }
    }
}

/// GetModuleFileNameW can retain the verbatim prefix. Check the drive root
/// beneath it, leaving the original spelling intact for the sibling launch.
/// A root-relative, drive-relative, device or network path is not a local drive.
pub(crate) fn compiler_drive_path(exe: &str) -> bool {
    let path = match exe.strip_prefix(r"\\?\") {
        Some(path) if path.contains('/') => return false,
        Some(path) => path,
        None => exe,
    };
    if !path.as_bytes().first().is_some_and(u8::is_ascii_alphabetic) {
        return false;
    }
    let Some(rest) = blaze_paths::strip_absolute_prefix(path) else { return false };
    rest.split(['/', '\\']).all(|part| !matches!(part, "" | "." | "..") && !part.contains([':', '\0']))
}

/// CreateProcessW requires a drive-absolute directory for a confined guest.
#[cfg(any(test, all(windows, target_arch = "aarch64")))]
pub(crate) fn confined_dir<'f>(temp: &str, frame: &'f bstd::mem::Frame) -> Option<bstd::mem::String<&'f bstd::mem::Frame>> {
    let mut dir = bstd::mem::String::with_capacity_in(temp.len(), frame);
    for ch in temp.chars() {
        dir.push(if ch == '/' { '\\' } else { ch });
    }
    compiler_drive_path(dir.as_str()).then_some(dir)
}

/// Only an unrestricted local run can choose its own launcher.
fn jit_launcher<'f>(
    requested: Option<&str>,
    frame: &'f bstd::mem::Frame,
    sibling: impl FnOnce() -> Result<bstd::mem::String<&'f bstd::mem::Frame>, CliError>,
) -> Result<bstd::mem::String<&'f bstd::mem::Frame>, CliError> {
    let Some(path) = requested else { return sibling() };
    if !compiler_drive_path(path) {
        return Err(CliError::Usage("Windows ARM64 --jit requires a fully qualified local BLAZE_LAUNCHER path"));
    }
    Ok(bstd::mem::format_in!(frame, "{path}"))
}

/// Keep all records in this command. The only consumer is a fresh launcher,
/// served serially until the process exits. No start
/// list, hot updates, tier-up or reuse across guest lifetimes.
#[expect(clippy::too_many_arguments, reason = "the explicit launcher and guest argv[0] may differ")]
pub(super) fn run_jit(
    jit: Jit<'_>,
    cx: &Cx,
    launch: &program::Launch<'_>,
    bin: &str,
    requested: Option<&str>,
    front: impl Front,
    builder: Builder,
    heap: &'static blaze_own::Heap,
) -> Result<u8, CliError> {
    let alloc = heap.alloc();
    let own = |why| CliError::OwnProcess(blaze_own::Box::new_in(why, alloc));
    let mut store = MemoryStore::new_in(alloc);
    let mut lazy = Lazy::new(cx, front, crate::run_bytes::RunBytes::new(alloc), &mut store, builder, alloc);
    let mut needs = Needs::new(alloc);
    let mut kept = with alloc = alloc { crate::guarded::Scratch::new() };
    let mut ahead = run_parent::wire_out(alloc);
    let head = run_parent::ahead_of(None, &mut lazy, &mut needs, &mut kept, &mut ahead)
        .map_err(|why| own(OwnError::Parent(why)))?;
    let mode = guest_form(head, builder.settings.panic)?;
    let frame = cx.frame();
    let path = jit_launcher(if jit.confined() { None } else { requested }, frame, || {
        let exe = launch.host.exe().map_err(CliError::Missing)?;
        if !compiler_drive_path(&exe) {
            return Err(CliError::Usage("Windows ARM64 --jit requires a fully qualified local compiler path"));
        }
        own_process::launcher_beside(&exe, frame).map_err(own)
    })?;
    let entry = bstd::mem::format_in!(frame, "v1:{mode}:{}", blaze_hex::Hex(&head.line.symbol.0));
    let token = (blaze_launch::WINDOWS_ENTRY_VAR, entry.as_str());
    let spawner = launch.host.spawner().map_err(CliError::Missing)?;
    crate::check_cancelled()?;
    let ran = match jit {
        Jit::Trusted(local) => {
            let mut env = blaze_own::Vec::new_in(frame);
            env.extend(guest_environment(local.0));
            env.push(token);
            let started = crate::run_loop::Launch {
                launcher: path.as_str(), arg0: bin, args: launch.args, env: env.as_slice(), dir: ".",
            };
            crate::run_loop::run_program(cx, &spawner, &started, &mut needs, &mut lazy, &ahead, alloc)
                .map_err(|why| own(OwnError::Loop(why)))?
        }
        #[cfg(all(windows, target_arch = "aarch64"))]
        Jit::Confined { home, .. } => {
            let private = crate::store::Home::of(cx, launch.fs, Some(home))?;
            with_private_dir(cx, private.dir(), home, launch.err, |temp| {
                let dir = confined_dir(temp, frame)
                    .ok_or_else(|| CliError::Usage("Windows ARM64 confined runs require a local absolute directory"))?;
                let started = crate::run_loop::Launch {
                    launcher: path.as_str(), arg0: bin, args: launch.args, env: &[token], dir: dir.as_str(),
                };
                crate::run_loop::run_confined(
                    cx, &spawner, &started, &mut needs, &mut lazy, &ahead, alloc, [launch.out, launch.err],
                ).map_err(|why| own(OwnError::Loop(why)))
            })?
        }
        #[cfg(not(all(windows, target_arch = "aarch64")))]
        Jit::Confined { .. } => return Err(CliError::Usage("Windows guest confinement requires a Windows ARM64 host")),
    };
    if ran.status == 0 && (ran.torn.is_some() || ran.terminated || needs.fault().is_some()
        || needs.published_record(&head.line.symbol.0).is_none())
    {
        return Err(CliError::Text { what: "Windows ARM64 JIT launcher ended without a complete guest run" });
    }
    Ok(ran.status)
}

#[expect(clippy::too_many_arguments, reason = "separate command-thread and background build watches")]
pub(super) fn run_standalone<'f>(
    local: Local<'_>,
    cx: &Cx,
    standing: Standing<'f, '_>,
    picked: &run_package::Program<'f>,
    launch: &program::Launch<'_>,
    phases: &mut Phases,
    watch: &dyn Watch,
    bg: &(dyn Watch + Sync),
    status_out: &crate::run_line::RunStatusOut<'_, '_>,
) -> Result<Status, CliError> {
    let Some(home) = standing.place.home_root() else {
        return Err(CliError::Store(crate::store::StoreFailure::NoHome));
    };
    let private = crate::store::Home::of(cx, launch.fs, Some(home))?;
    with_output(cx, private.dir(), home, launch.err, |output| {
        crate::build::build_run_executable(cx, standing, picked, launch, output, phases, bg)?;
        crate::check_cancelled()?;
        let mut env = blaze_own::Vec::new_in(cx.frame());
        env.extend(guest_environment(local.0));
        status_out.set_launch(picked.package, picked.bin, launch.args);
        watch.see(Step::Started);
        spawn_standalone(cx, launch.host, output, picked.bin, launch.args, env.as_slice())
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use bstd::env::{Env, Vars};
    use bstd::fs::Content;
    use bstd::path::Path;
    use bstd::test::{assert_err, expect_ok};
    use core::time::Duration;

    #[test]
    fn jit_launcher_requires_a_local_drive_and_preserves_verbatim_paths() {
        for path in [r"D:\blaze.exe", "C:/Program Files/Blaze/blaze.exe", r"\\?\d:\bin\blaze.exe"] {
            assert!(compiler_drive_path(path));
        }
        for path in [
            "blaze.exe", "/bin/blaze.exe", r"\bin\blaze.exe", "D:blaze.exe", "D:/", "D:/../blaze.exe",
            r"\\host\share\blaze.exe", r"\\.\D:\blaze.exe", r"\\?\UNC\host\share\blaze.exe",
            r"\\?\C:blaze.exe", r"\\?\C:/bin/blaze.exe", r"\\?\C:\bin\blaze.exe:other",
        ] {
            assert!(!compiler_drive_path(path));
        }
        let frame = bstd::mem::Frame::new(bstd::mem::Tag::Other).expect("frame");
        let launcher = expect_ok(own_process::launcher_beside(r"\\?\d:\bin\blaze.exe", &frame));
        assert_eq!(launcher.as_str().strip_prefix(r"\\?\d:\bin\"), Some(own_process::LAUNCHER));
    }

    #[test]
    fn jit_uses_the_sibling_only_when_no_launcher_was_requested() {
        let frame = bstd::mem::Frame::new(bstd::mem::Tag::Other).expect("frame");
        let sibling = r"C:\bin\blaze-launcher.exe";
        let requested = r"D:\Other Build\blaze-launcher.exe";
        let fallback = || Ok(bstd::mem::format_in!(&frame, "{sibling}"));
        assert_eq!(expect_ok(jit_launcher(None, &frame, fallback)).as_str(), sibling);
        assert_eq!(expect_ok(jit_launcher(Some(requested), &frame, || unreachable!())).as_str(), requested);
        for invalid in [r".\launcher.exe", r"\\host\share\launcher.exe", r"D:\..\launcher.exe"] {
            assert_err(jit_launcher(Some(invalid), &frame, || unreachable!()));
        }
    }

    #[test]
    fn jit_requires_a_local_checkout_with_or_without_allow_all() {
        let env = Env::from_vars(Vars::given(Default::default()));
        let check = |flags: &crate::Flags<'_>| check_jit_options(flags, Some(&env));
        let mut flags = crate::Flags::empty();
        flags.jit = true;
        expect_ok(check(&flags));
        flags.cap_allow_net.push("localhost");
        assert_err(check(&flags));
        flags.cap_allow_net.clear();
        flags.cap_allow_all = true;
        expect_ok(check(&flags));
        for dir in ["github:BurntSushi/ripgrep", "~rg", "tool.bzex01", "main.rs"] {
            flags.dir = Some(dir);
            assert_err(check(&flags));
        }
        flags.dir = Some("./local");
        expect_ok(check(&flags));
        flags.live = true;
        assert_err(check(&flags));
        flags.live = false;
        flags.pgo_profile = Some("profile.blzpgo");
        assert_err(check(&flags));
        flags.pgo_profile = None;
        flags.cap_allow_net.push("localhost");
        assert_err(check(&flags));
        flags.cap_allow_net.clear();
        flags.remote_cache = Some("https://example.invalid/");
        assert_err(check(&flags));
        flags.remote_cache = None;
        flags.prebuilt_policy = blaze_fetch::attested::PrebuiltPolicy::RequireAttestedPrebuilt;
        assert_err(check(&flags));
        flags.prebuilt_policy = blaze_fetch::attested::PrebuiltPolicy::FromSource;
        let remote = Env::from_vars(Vars::given(vec![("BLAZE_REMOTE_CACHE".into(), "cache".into())]));
        assert_err(check_jit_options(&flags, Some(&remote)));
    }

    #[test]
    fn neither_windows_launcher_inherits_a_stale_control_channel() {
        let env = Env::from_vars(Vars::given(vec![
            ("blaze_launch_windows_channel".into(), "stale".into()),
            ("BLAZE_LAUNCH_WINDOWS_ENTRY".into(), "forged".into()),
            ("Blaze_Launch_Image".into(), "cache".into()),
            ("BLAZE_LAUNCHER".into(), "other".into()),
        ]));
        assert!(guest_environment(&env).eq([("BLAZE_LAUNCHER", "other")]));
    }

    #[test]
    fn jit_accepts_only_the_launcher_entry_and_unwind_contracts() {
        use blaze_code::record::Symbol;
        use blaze_ladder::run::special::EntryLine;
        let symbol = Symbol([0x42; 32]);
        let mut head = StartHead { line: EntryLine { form: EntryForm::CMain, symbol }, personality: None };
        assert_eq!(expect_ok(guest_form(head, PanicStrategy::Abort)), "c");
        assert_err(guest_form(head, PanicStrategy::Unwind));
        head.personality = Some(GuestPersonality::Routine(symbol));
        assert_err(guest_form(head, PanicStrategy::Unwind));
        head.personality = Some(GuestPersonality::RustArm64SehV1(symbol));
        assert_eq!(expect_ok(guest_form(head, PanicStrategy::Unwind)), "c");
        assert_err(guest_form(head, PanicStrategy::Abort));
        for form in [EntryForm::Unit, EntryForm::Hosted, EntryForm::Comptime] {
            head.line.form = form;
            assert_err(guest_form(head, PanicStrategy::Unwind));
        }
    }

    #[test]
    fn local_execution_requires_a_compatible_mode_and_rejects_scoped_grants() {
        let pure = CapCliFlags::EMPTY;
        let local = CapCliFlags { allow_all: true, ..pure };
        expect_ok(check_options(pure, false, false, false, FastRunMode::Auto));
        expect_ok(check_options(pure, false, false, false, FastRunMode::NativeOnly));
        expect_ok(check_options(local, false, false, false, FastRunMode::NativeOnly));
        assert_err(check_options(local, false, false, false, FastRunMode::ForceInproc));
        for caps in [pure, local] {
            assert_err(check_options(caps, true, false, false, FastRunMode::Auto));
            assert_err(check_options(caps, false, true, false, FastRunMode::Auto));
            assert_err(check_options(caps, false, false, true, FastRunMode::Auto));
            let restricted = CapCliFlags { allow_read: &["."], ..caps };
            assert_err(check_options(restricted, false, false, false, FastRunMode::Auto));
        }
    }

    #[test]
    fn inherited_restrictions_cannot_be_overridden_by_allow_all() {
        let env = Env::from_vars(Vars::given(Default::default()));
        expect_ok(check_environment(&env));
        assert_err(check_environment(&env.only(&[])));
        for key in RESTRICTED {
            let env = Env::from_vars(Vars::given(vec![(key.to_ascii_lowercase(), "".into())]));
            assert_err(check_environment(&env));
        }
        let force = Env::from_vars(Vars::given(vec![("Blaze_Inproc".into(), "true".into())]));
        assert_err(check_environment(&force));
    }

    #[test]
    fn interleaved_runs_clean_only_their_own_executable_on_error_and_success() {
        let io = bstd::io::Io::sim(41);
        let cx = expect_ok(io.cx(Duration::from_secs(30), bstd::mem::TASK_FRAME));
        let err = expect_ok(io.need_err());
        let parent = expect_ok(io.need_fs()).root();
        let home = crate::store::HomeRoot::BlazeHome("D:\\private");
        let relative = |path: &str| expect_ok(Path::new(path.strip_prefix("D:\\private/").expect("absolute home")));
        let mut first = None;
        let ran = with_output(&cx, &parent, home, &err, |path| {
            assert!(path.ends_with("/program.exe"));
            let exe = relative(path);
            parent.publish_synced(&cx, &exe, Content::bytes(b"first"))?;
            let mut second = None;
            let failed = with_output(&cx, &parent, home, &err, |other| {
                assert_ne!(other, path);
                let other_exe = relative(other);
                parent.publish_synced(&cx, &other_exe, Content::bytes(b"second"))?;
                second = Some(Path::new(other_exe.parent_str().expect("second directory"))?);
                Err(CliError::Text { what: "spawn refused" })
            });
            assert_err(failed);
            assert!(parent.stat(&cx, &second.expect("second launch"))?.is_none());
            assert!(parent.stat(&cx, &exe)?.is_some());
            first = Some(Path::new(exe.parent_str().expect("first directory"))?);
            Ok(Status(37))
        });
        assert_eq!(expect_ok(ran), Status(37));
        assert!(expect_ok(parent.stat(&cx, &first.expect("first path"))).is_none());
    }

    #[cfg(windows)]
    #[test]
    fn native_standalone_child_status_survives_windows_spawn_and_wait() {
        let temp = blaze_core::temp::TempDir::for_test("blaze-run-pe-");
        let io = expect_ok(bstd::test::native(temp.path()));
        let cx = expect_ok(io.cx(Duration::from_secs(30), bstd::mem::TASK_FRAME));
        let host = expect_ok(io.need_host());
        // Keep the checkout and PATH out of executable lookup.
        let root = std::env::var_os("SystemRoot").expect("Windows system root");
        let cmd = std::path::Path::new(&root).join("System32").join("cmd.exe");
        assert!(cmd.is_absolute());
        let status = spawn_standalone(&cx, &host, cmd.to_str().expect("UTF-8 system path"), "cmd.exe", &["/D", "/C", "exit", "/B", "37"], &[]);
        assert_eq!(expect_ok(status), Status(37));
    }
}
