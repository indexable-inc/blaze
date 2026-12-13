//! Windows ARM64 has no slot launcher. The normal route is the pure Stage B
//! interpreter, which cannot hand off to native code. Only an explicitly
//! unrestricted local run can start a standalone PE through the OS loader.

use blaze_screen::{Step, Watch};
use bstd::Cx;
use bstd::entry::Status;
use bstd::fs::{Dir, ReadWrite, RemoveAllOpts, TempDirError, Unsynced, WalkLimits};
use bstd::procs::{ForegroundGuard, ParentDeath, RunSpec, Started, Streams, Waited};

use super::{CliError, Ignore, Phases, Standing, StartError, program, run_package};
use crate::cap_sandbox::CapCliFlags;
use crate::fast_run::FastRunMode;

pub(super) const fn on_host() -> bool {
    crate::graph::TargetTriple::Aarch64PcWindowsMsvc.is_host()
}

pub(super) const REQUIRES_NATIVE: &str =
    "Windows ARM64 can interpret only small, pure programs without host I/O. A trusted local program can run as an unrestricted standalone executable with --allow-all.";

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
    if grants || !caps.allow_read.is_empty() || !caps.allow_write.is_empty()
        || !caps.allow_env.is_empty() || !caps.allow_net.is_empty() || !caps.allow_run.is_empty()
    {
        return Err(CliError::Usage("Windows ARM64 cannot enforce per-capability or hosted grants"));
    }
    if telemetry {
        return Err(CliError::Usage("--open and --live require the JIT launcher, unavailable on Windows ARM64"));
    }
    if caps.allow_all && mode == FastRunMode::ForceInproc {
        return Err(CliError::Usage("Windows ARM64 --allow-all requires a separate process and conflicts with BLAZE_INPROC=1"));
    }
    if !caps.allow_all && mode == FastRunMode::NativeOnly {
        return Err(CliError::Usage(REQUIRES_NATIVE));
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
    const REFUSED: &str = "Windows ARM64 cannot enforce inherited capability or grant restrictions on a standalone executable";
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
                return Err(CliError::Usage("Windows ARM64 --allow-all conflicts with BLAZE_INPROC=1"));
            }
        }
    }
    Ok(())
}

/// Proof that the local command explicitly selected an unrestricted native run.
pub(super) struct Local<'e>(&'e bstd::env::Env);

pub(super) fn authorize_local_run<'e>(
    cx: &Cx,
    standing: &Standing<'_, '_>,
    launch: &program::Launch<'e>,
    targets: usize,
) -> Result<Option<Local<'e>>, CliError> {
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
    if !launch.cap_flags.allow_all {
        return Ok(None);
    }
    if cx.is_simulated() {
        return Err(CliError::Usage("a simulated command cannot start a native Windows executable"));
    }
    let Some(env) = launch.env else {
        return Err(CliError::Usage("Windows ARM64 requires the environment to verify inherited permissions"));
    };
    check_environment(env)?;
    Ok(Some(Local(env)))
}

fn child_error<#[blaze::linear] E: core::fmt::Display>(cx: &Cx, why: E) -> CliError {
    let shown = bstd::mem::format_in!(cx.frame(), "{why}").as_str().into();
    bstd::error::ignored(why, Ignore::KeptAsWords);
    CliError::Start(StartError::Child { shown })
}

/// Bound the lifetime of the executable and any linker sidecars to one child.
/// A failed build, refused spawn or child error still finishes the temporary directory.
fn with_output(
    cx: &Cx,
    parent: &Dir<ReadWrite>,
    home: crate::store::HomeRoot<'_>,
    err: &bstd::out::Out,
    work: impl FnOnce(&str) -> Result<Status, CliError>,
) -> Result<Status, CliError> {
    let temp = parent.temp_dir(cx, "run", Unsynced::No).map_err(|why| match why {
        TempDirError::Fs(error) => CliError::Fs(error),
        TempDirError::Name(error) => CliError::Path(error),
        TempDirError::Stopped(error) => child_error(cx, error),
        TempDirError::Prefix { .. } => CliError::Text { what: "invalid temporary run directory prefix" },
    })?;
    let dir = home.format_subpath(temp.path().as_str(), cx.frame());
    let output = bstd::mem::format_in!(cx.frame(), "{}/program.exe", dir.as_str());
    let result = match parent.make_private(cx, temp.path()) {
        Ok(_) => work(output.as_str()),
        Err(why) => Err(child_error(cx, why)),
    };
    let limits = WalkLimits { folders: 8, entries: 128, depth: 4 };
    if let Err(why) = temp.finish(cx, RemoveAllOpts { limits, frame: cx.frame() }) {
        let told = err.line(cx, format_args!("blaze run: temporary executable cleanup failed: {why}"));
        bstd::error::ignored(why, Ignore::ChildStatusWins);
        if let Err(unsaid) = told {
            bstd::error::ignored(unsaid, Ignore::ChildStatusWins);
        }
    }
    result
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
        const LAUNCH: &[u8] = b"BLAZE_LAUNCH_";
        env.extend(local.0.each().filter(|(name, _)| {
            !name.as_bytes().get(..LAUNCH.len()).is_some_and(|p| p.eq_ignore_ascii_case(LAUNCH))
        }));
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
    fn local_execution_requires_a_compatible_mode_and_explicit_native_permission() {
        let pure = CapCliFlags::EMPTY;
        let local = CapCliFlags { allow_all: true, ..pure };
        expect_ok(check_options(pure, false, false, false, FastRunMode::Auto));
        assert_err(check_options(pure, false, false, false, FastRunMode::NativeOnly));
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
