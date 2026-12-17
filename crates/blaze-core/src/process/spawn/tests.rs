use crate::busy;

#[cfg(any(target_os = "linux", target_os = "macos"))]
mod path {
    use std::{
        ffi::{CStr, OsString},
        io::{self, Read as _},
        os::unix::{ffi::OsStringExt as _, fs::PermissionsExt as _},
        path::{Path, PathBuf},
    };

    use crate::{Command, Sandbox};

    /// The test's directory, and the guard that removes it when the test ends.
    struct Dir(PathBuf, crate::temp::TempDir);

    impl Dir {
        fn new(name: &str) -> Dir {
            let held = crate::temp::TempDir::for_test(&format!("blaze-spawn-path-{name}-"));
            Dir(held.path().to_path_buf(), held)
        }

        fn tool(&self, name: &str, says: &str) -> PathBuf {
            let path = self.0.join(name);
            crate::ok(std::fs::create_dir_all(crate::some(path.parent())));
            crate::ok(std::fs::write(&path, format!("#!/bin/sh\nprintf '%s' '{says}'\n")));
            crate::ok(std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o755)));
            path
        }
    }

    fn resolved(program: &str, env: &[(OsString, OsString)], dir: &Path) -> io::Result<PathBuf> {
        let plan = super::super::Plan::new(&super::super::Program {
            program: Path::new(program),
            args: &[],
            env,
            dir,
        })?;
        // SAFETY: the plan owns the NUL-terminated program its pointer names.
        let path = unsafe { CStr::from_ptr(plan.program) };
        Ok(OsString::from_vec(path.to_bytes().to_vec()).into())
    }

    #[test]
    fn relative_and_empty_path_entries_use_the_commands_directory() {
        let dir = Dir::new("relative");
        let nested = dir.tool("tools/blaze-path-tool", "nested");
        let local = dir.tool("blaze-path-tool", "local");
        for path in ["tools", "missing:tools", "tools:missing"] {
            let env = [("PATH".into(), path.into())];
            assert_eq!(crate::ok(resolved("blaze-path-tool", &env, &dir.0)), nested, "PATH={path}");
        }
        for path in ["", ":missing", "missing:", "missing::other"] {
            let env = [("PATH".into(), path.into())];
            assert_eq!(crate::ok(resolved("blaze-path-tool", &env, &dir.0)), local, "PATH={path}");
        }
    }

    #[test]
    fn an_unset_path_never_uses_the_daemons_environment() {
        let error = resolved("sh", &[], Path::new("/")).unwrap_err();
        assert_eq!(error.kind(), io::ErrorKind::NotFound);
        assert!(
            error.to_string().contains("PATH is not set in the command's environment"),
            "{error}"
        );
        assert_eq!(crate::ok(resolved("/bin/sh", &[], Path::new("/"))), Path::new("/bin/sh"));
    }

    #[test]
    fn successive_requests_select_their_own_tools_and_restoring_path_restores_the_tool() {
        let dir = Dir::new("requests");
        dir.tool("one/blaze-path-tool", "one");
        dir.tool("two/blaze-path-tool", "two");
        let mut relative = PathBuf::new();
        for _ in crate::ok(std::env::current_dir()).components().skip(1) {
            relative.push("..");
        }
        relative.push(crate::ok(dir.0.strip_prefix("/")));
        for cwd in [&dir.0, &relative] {
            for (path, expected) in [("one:two", "one"), ("two:one", "two"), ("one:two", "one")] {
                let command = Box::new(Command {
                    program: "blaze-path-tool".into(),
                    args: Vec::new(),
                    env: vec![("PATH".into(), path.into())],
                    dir: cwd.clone(),
                    stdin: Vec::new(),
                    sandbox: Sandbox::Off,
                    memory: None,
                });
                let started = crate::ok(crate::process::start(Path::new("/"), command, None));
                let mut stdout = Vec::new();
                crate::ok(std::fs::File::from(started.stdout).read_to_end(&mut stdout));
                let mut stderr = Vec::new();
                crate::ok(std::fs::File::from(started.stderr).read_to_end(&mut stderr));
                let exit = crate::ok(started.finish.exited(started.pid, stdout, stderr));
                assert_eq!((exit.code, exit.signal), (Some(0), None), "{exit:?}");
                assert_eq!(exit.stdout, expected.as_bytes(), "PATH={path}");
            }
        }
    }
}

/// Followed from the first try, the waits start at the first, never pass the cap, never get
/// shorter but for the last, and add up to the bound exactly in a few dozen tries.
#[test]
fn busy_waits_add_up_to_the_bound() {
    let (mut tried, mut waited) = (0, 0);
    let mut last = 0;
    while let Some(wait) = busy::next(tried, waited) {
        assert!(wait > 0 && wait <= busy::CAP_NS, "try {tried}: {wait} ns");
        if tried == 0 {
            assert_eq!(wait, busy::FIRST_NS);
        }
        if waited + wait < busy::MOST_NS {
            assert!(wait >= last, "try {tried}: {wait} ns after {last} ns");
        }
        last = wait;
        tried += 1;
        waited += wait;
        assert!(tried <= 40, "{tried} tries and {waited} ns waited");
    }
    assert_eq!(waited, busy::MOST_NS);
    assert!(tried >= 20, "{tried} tries: the cap keeps the tries close together");
}

// That the schedule is its loop, from any point (any number of tries, any time waited), is
// proved, not sampled: `busy::next_is_the_doubling_schedule` (crates/blaze-core/src/busy.rs),
// by crates/blaze-core/lean/BlazeCore/Busy.lean. The test that sampled 64,000 points of it
// stood here until 2026-11-13.

mod held {
    use std::{
        io::Read as _,
        os::unix::fs::PermissionsExt as _,
        path::{Path, PathBuf},
        time::Duration,
    };

    use crate::{Command, Sandbox};

    /// A program in a directory of the test's own, executable: a file this process wrote, as
    /// the daemon writes a program it built. On Linux a copy of the system's shell; elsewhere a
    /// script of it, since macOS kills a copy of a platform binary as it starts.
    fn written(what: &str) -> (crate::temp::TempDir, PathBuf) {
        let dir = crate::temp::TempDir::for_test(&format!("blaze-busy-{what}-"));
        let program = dir.join("sh");
        #[cfg(target_os = "linux")]
        crate::ok(std::fs::copy("/bin/sh", &program));
        #[cfg(not(target_os = "linux"))]
        crate::ok(std::fs::write(&program, "#!/bin/sh\nexit 7\n"));
        crate::ok(std::fs::set_permissions(&program, std::fs::Permissions::from_mode(0o755)));
        (dir, program)
    }

    fn command(program: &Path) -> Box<Command> {
        Box::new(Command {
            program: program.to_path_buf(),
            args: vec!["-c".into(), "exit 7".into()],
            env: Vec::new(),
            dir: "/".into(),
            stdin: Vec::new(),
            sandbox: Sandbox::Off,
            memory: None,
        })
    }

    /// `program` held open for writing by another thread for `held`, from before the spawn.
    fn holding(program: &Path, held: Duration) -> std::thread::JoinHandle<()> {
        let (opened, open) = crate::chan::bounded(0);
        let program = program.to_path_buf();
        let holder = std::thread::spawn(move || {
            let file = crate::ok(std::fs::OpenOptions::new().write(true).open(&program));
            crate::ok(opened.send(()));
            blaze_spin::busy(held);
            drop(file);
        });
        crate::ok(open.recv_timeout(Duration::from_secs(60)));
        holder
    }

    /// A program held open for writing while it is spawned runs once the writer closes it: on
    /// Linux its exec meets `ETXTBSY` (the child's own copy of the writer's descriptor too)
    /// and the spawn is made again; where exec doesn't refuse it, it simply runs.
    #[test]
    fn a_program_held_open_for_writing_runs_once_it_is_closed() {
        let (dir, program) = written("closed");
        let holder = holding(&program, Duration::from_millis(30));
        let started = crate::ok(crate::process::start(Path::new("/"), command(&program), None));
        crate::ok(holder.join());
        let mut stdout = Vec::new();
        crate::ok(std::fs::File::from(started.stdout).read_to_end(&mut stdout));
        let mut stderr = Vec::new();
        crate::ok(std::fs::File::from(started.stderr).read_to_end(&mut stderr));
        let exit = crate::ok(started.finish.exited(started.pid, stdout, stderr));
        assert_eq!((exit.code, exit.signal), (Some(7), None), "{exit:?}");
        drop(dir);
    }

    /// Held past the bound, the spawn fails naming the program and why, after about the
    /// bound, and runs nothing else in its place.
    #[cfg(target_os = "linux")]
    #[test]
    fn a_program_held_open_past_the_bound_fails_naming_it() {
        let (dir, program) = written("spent");
        let holder = holding(&program, Duration::from_millis(1500));
        let began = std::time::Instant::now();
        let error = match crate::process::start(Path::new("/"), command(&program), None) {
            Ok(_) => panic!("{} ran while open for writing", program.display()),
            Err(error) => error,
        };
        let took = began.elapsed();
        crate::ok(holder.join());
        let said = error.to_string();
        assert!(said.contains(&program.display().to_string()), "{said}");
        assert!(said.contains("still open for writing"), "{said}");
        assert_eq!(error.kind(), std::io::ErrorKind::ExecutableFileBusy, "{said}");
        let bound = Duration::from_nanos(super::busy::MOST_NS);
        assert!(took >= bound && took < bound + Duration::from_millis(400), "{took:?}");
        drop(dir);
    }
}

/// The calls of Apple's a spawn rests on resolve at run time (rule macos-private-apis;
/// docs/macos.md, "Processes"): `posix_spawn_file_actions_addchdir_np`, which starts the child
/// in its directory with no code of blaze's run in it (in libSystem from macOS 10.15; the
/// flag `POSIX_SPAWN_CLOEXEC_DEFAULT` beside it is a bit of `posix_spawnattr_setflags`, not a
/// symbol). A macOS that drops it fails here, naming it.
#[cfg(target_os = "macos")]
#[test]
fn the_np_calls_of_a_spawn_resolve() {
    for name in [c"posix_spawn_file_actions_addchdir_np"] {
        use blaze_sys::posix::thread::{RTLD_DEFAULT, symbol};
        // SAFETY: RTLD_DEFAULT is the documented handle for a lookup in every image loaded.
        let found = unsafe { symbol(RTLD_DEFAULT, name) };
        assert!(found.is_some(), "{name:?} is gone from this macOS: every spawn needs it");
    }
}
