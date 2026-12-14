//! End-to-end integration tests for `bstd::procs::Spawner` on Windows (`CreateProcessW`,
//! `CreatePipe` + `SetHandleInformation`, `JobObject(KILL_ON_JOB_CLOSE)`, `OutPipe`, `Run`,
//! `DetachedSpec`, and native or unsupported `start_served` depending on architecture).
//!
//! Kept as an integration test target (`--features testing --test windows_procs`) so Stage-0
//! `cargo +nightly test` on `windows-latest` CI exercises the real public `bstd::procs` API
//! without compiling `bstd --lib`'s reflection-only `blaze-text` unit tests.

#![no_std]

use bstd::io::{Io, Limits, SimWorld};

#[test]
fn simulated_world_refuses_host_spawner_by_name() {
    let io = Io::simulated(SimWorld::new(1, Limits::USUAL));
    let host = io.need_host().expect("simulated host");
    let missing = host.spawner().err().expect("simulation must refuse spawner");
    assert_eq!(missing.capability, "spawner");
}

#[cfg(all(target_os = "windows", feature = "testing"))]
mod native_windows {
    use core::time::Duration;

    use blaze_core::wait::{Clock as _, Deadline, Monotonic, sleep_until};
    use bstd::{
        mem::TASK_FRAME,
        procs::{
            DetachedSpec, Exit, Input, OutPipe, Output, ParentDeath, Read,
            RunSpec, Started, Streams, Waited,
        },
    };

    fn drain(pipe: &OutPipe, bound: Deadline) -> blaze_own::Vec<u8, blaze_own::Alloc<'static>> {
        let mut out = blaze_own::Vec::new_in(blaze_own::testing::heap().alloc());
        let mut buf = [0u8; 256];
        loop {
            match pipe.read(&mut buf, bound).expect("OutPipe::read") {
                Read::Bytes(n) => out.extend_from_slice(&buf[..n]),
                Read::Closed => break,
                Read::Deadline => panic!("OutPipe::read hit deadline before child closed pipe"),
            }
        }
        out
    }

    #[test]
    fn windows_spawner_runs_cmd_pipes_exit_codes_detached_and_served() {
        let io = bstd::test::native(".".as_ref()).expect("native Windows world");
        let spawner = io
            .need_host()
            .and_then(|host| host.spawner())
            .expect("Host::spawner on Windows");
        let cx = io.cx(Duration::from_secs(30), TASK_FRAME).expect("task cx");
        let bound = cx.deadline();

        // 1. stdout pipe + Exit::Exited(0)
        let hello_spec = RunSpec {
            program: "cmd.exe",
            arg0: None,
            args: &["/C", "echo", "hello"],
            env: &[],
            dir: ".",
            streams: Streams::PIPED,
            own_group: true,
            parent_death: ParentDeath::STRONGEST,
        };
        let Started { child, pipes } =
            spawner.start(&cx, &hello_spec).expect("Spawner::start hello");
        let stdout = pipes.stdout.expect("stdout OutPipe");
        let got = drain(&stdout, bound);
        let Waited::Ended(exit) = child.wait(bound).expect("Run::wait") else {
            panic!("cmd.exe still running");
        };
        assert_eq!(exit, Exit::Exited(0));
        assert_eq!(core::str::from_utf8(got.as_slice()).expect("utf8").trim(), "hello");

        // 2. stderr pipe + Exit::Exited(0)
        let err_spec = RunSpec {
            program: "cmd.exe",
            arg0: None,
            args: &["/C", "echo errpipe 1>&2"],
            env: &[],
            dir: ".",
            streams: Streams::PIPED,
            own_group: true,
            parent_death: ParentDeath::STRONGEST,
        };
        let Started { child, pipes } =
            spawner.start(&cx, &err_spec).expect("Spawner::start stderr");
        let stderr = pipes.stderr.expect("stderr OutPipe");
        let err_got = drain(&stderr, bound);
        let Waited::Ended(exit) = child.wait(bound).expect("Run::wait stderr") else {
            panic!("cmd.exe stderr still running");
        };
        assert_eq!(exit, Exit::Exited(0));
        assert_eq!(core::str::from_utf8(err_got.as_slice()).expect("utf8").trim(), "errpipe");

        // 3. non-zero exit code 7
        let exit7_spec = RunSpec {
            program: "cmd.exe",
            arg0: None,
            args: &["/C", "exit", "/B", "7"],
            env: &[],
            dir: ".",
            streams: Streams::PIPED,
            own_group: true,
            parent_death: ParentDeath::STRONGEST,
        };
        let Started { child, .. } =
            spawner.start(&cx, &exit7_spec).expect("Spawner::start exit 7");
        let Waited::Ended(exit) = child.wait(bound).expect("Run::wait exit 7") else {
            panic!("cmd.exe exit 7 still running");
        };
        assert_eq!(exit, Exit::Exited(7));

        // 4. start_detached returns a valid PID
        let detached = DetachedSpec {
            program: "cmd.exe",
            args: &["/C", "exit", "/B", "0"],
            env: &[],
            dir: ".",
        };
        let pid = spawner.start_detached(&cx, &detached).expect("Spawner::start_detached");
        assert!(pid.0 > 0, "expected positive detached PID, got {pid}");

        #[cfg(target_arch = "aarch64")]
        {
            use bstd::procs::{Message, RunChild as _};
            let Started { child, .. } = spawner.start_served(&cx, &exit7_spec).expect("start_served");
            let Waited::Ended(mut reaped) = child.wait(bound).expect("served wait") else {
                panic!("served cmd.exe still running");
            };
            assert_eq!(reaped.exit, Exit::Exited(7));
            let mut buf = blaze_own::Vec::new_in(blaze_own::testing::heap().alloc());
            assert_eq!(reaped.left.recv_message(&mut buf, 64, bound).expect("closed channel"), Message::Closed);
        }
        #[cfg(not(target_arch = "aarch64"))]
        {
            use bstd::procs::{ChannelError, RunFault};
            let error = spawner.start_served(&cx, &hello_spec).err().expect("unsupported channel");
            assert!(matches!(error.fault, RunFault::Channel(ChannelError::Unsupported { .. })));
        }
    }

    #[test]
    fn windows_spawner_kill_on_job_close_cleans_up_dropped_run() {
        let io = bstd::test::native(".".as_ref()).expect("native Windows world");
        let spawner = io
            .need_host()
            .and_then(|host| host.spawner())
            .expect("Host::spawner on Windows");
        let cx = io.cx(Duration::from_secs(30), TASK_FRAME).expect("task cx");
        // Pure `cmd.exe` built-in loop (zero external exe / `PATH` / Winsock dependencies); stays
        // alive until `drop(child)` tears down the `KILL_ON_JOB_CLOSE` Job Object.
        let spec = RunSpec {
            program: "cmd.exe",
            arg0: None,
            args: &["/C", "for", "/L", "%i", "in", "(1,0,2)", "do", "@rem"],
            env: &[],
            dir: ".",
            streams: Streams { stdin: Input::Null, stdout: Output::Null, stderr: Output::Null },
            own_group: true,
            parent_death: ParentDeath::STRONGEST,
        };
        let Started { child, .. } = spawner.start(&cx, &spec).expect("Spawner::start sleeper");
        let pid = child.id().0;
        let soon = Deadline::after(child.now(), Duration::from_millis(50));
        let child = match child.wait(soon).expect("short wait") {
            Waited::Running(child) => child,
            Waited::Ended(exit) => {
                panic!("sleeper exited unexpectedly early: {exit:?}");
            }
        };
        assert_eq!(blaze_sys::windows::threading::is_process_alive(pid), Ok(true));

        drop(child);

        let clock = Monotonic::new();
        let limit = Deadline::after(clock.now(), Duration::from_secs(5));
        let mut dead = false;
        while !limit.passed(clock.now()) {
            if blaze_sys::windows::threading::is_process_alive(pid) == Ok(false) {
                dead = true;
                break;
            }
            if let Err(err) = sleep_until(
                "poll dropped Run exit",
                Deadline::after(clock.now(), Duration::from_millis(20)),
                &clock,
            ) {
                let _ = err;
            }
        }
        assert!(dead, "dropped Run pid {pid} survived KILL_ON_JOB_CLOSE");
    }
}
