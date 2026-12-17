#![cfg(all(windows, target_arch = "aarch64"))]
#![feature(allocator_api)]

use std::alloc::Global;
use std::ffi::OsString;
use std::time::Duration;

use blaze_core::{
    Command, Sandbox,
    linked::{
        Exit, LinkOp, Waited,
        channel::{Channel, ChannelError, Message, WINDOWS_CHANNEL_VAR, Write},
        run::{ParentDeath, RunLink, Streams, start_served, start_served_test},
    },
    wait::{Clock, Deadline, Monotonic},
};

const LIMIT: u32 = 1 << 20;
const CHILD: &str = "BLAZE_TEST_SERVED_CHILD";

fn deadline(clock: &Monotonic) -> Deadline {
    Deadline::after(clock.now(), Duration::from_secs(10))
}

fn entry(which: &str) {
    let clock = Monotonic::new();
    let token = std::env::var(WINDOWS_CHANNEL_VAR).expect("inherited pipe handles");
    let mut pipe = Channel::from_inherited(&token).expect("child channel");
    assert!(Channel::from_inherited(&token).is_err());
    let mut inbox = blaze_own::Vec::new_in(Global);
    let response: &[u8] = &[0, 0, 0, 1, 42];
    match which {
        "echo" => {
            assert_eq!(pipe.recv_message(&mut inbox, LIMIT, deadline(&clock), &clock).unwrap(), Message::Whole { len: LIMIT as usize + 4 });
            pipe.send(inbox.as_slice(), deadline(&clock), &clock).expect("echo");
        }
        "torn" => {
            assert_eq!(pipe.send_some(&response[..3], deadline(&clock), &clock).unwrap(), Write::Bytes(3));
        }
        "stall" => {
            pipe.send(response, deadline(&clock), &clock).expect("ready");
            std::thread::sleep(Duration::from_secs(5));
        }
        "confined" => {
            use std::fs::{File, OpenOptions};
            use std::io::ErrorKind;
            // The parent can open the same file. Confirm access denial, not a missing path.
            assert_eq!(File::open("private").unwrap_err().kind(), ErrorKind::PermissionDenied);
            let write = OpenOptions::new().write(true).open("private");
            assert_eq!(write.unwrap_err().kind(), ErrorKind::PermissionDenied);
            let cmd = std::env::var_os("TEST_CMD").expect("absolute cmd.exe path");
            let status = std::process::Command::new(cmd).args(["/D", "/C", "exit", "0"]).status();
            // ERROR_NOT_ENOUGH_QUOTA: the job permits only its current member.
            assert_eq!(status.unwrap_err().raw_os_error(), Some(1816));
            pipe.send(response, deadline(&clock), &clock).expect("confined response");
        }
        _ => panic!("unexpected child mode"),
    }
}

#[test]
fn windows_served_test_confines_a_single_child() {
    let clock = Monotonic::new();
    let link = RunLink { own_group: true, streams: Streams::PIPED, arg0: None, parent_death: ParentDeath::Kernel };
    let dir = std::env::temp_dir().join(format!("blaze-confined-{}", std::process::id()));
    std::fs::create_dir(&dir).expect("fresh private working directory");
    let private = dir.join("private");
    std::fs::write(&private, b"private").expect("parent writes");
    let make = || {
        let mut test = command("confined");
        test.dir = dir.clone();
        let root = std::env::var_os("SystemRoot").expect("Windows system root");
        let cmd = std::path::PathBuf::from(root).join("System32").join("cmd.exe");
        test.env.push(("TEST_CMD".into(), cmd.into_os_string()));
        test
    };
    let mut relative = make();
    relative.program = "cmd.exe".into();
    assert!(start_served_test(relative, &link).is_err());
    assert!(start_served_test(command("confined"), &link).is_err());
    let mut spoof = make();
    spoof.env.push(("LocalAppData".into(), dir.clone().into_os_string()));
    assert!(start_served_test(spoof, &link).is_err());
    let inherit = RunLink { own_group: true, streams: Streams::INHERIT, arg0: None, parent_death: ParentDeath::Kernel };
    assert!(start_served_test(make(), &inherit).is_err());

    let (started, mut pipe) = start_served_test(make(), &link).expect("confined child");
    let mut inbox = blaze_own::Vec::new_in(Global);
    let msg = pipe.recv_message(&mut inbox, LIMIT, deadline(&clock), &clock);
    let end = started.child.wait_until_on(deadline(&clock), &clock);
    std::fs::remove_file(private).expect("parent removes file");
    std::fs::remove_dir(dir).expect("no guest files");
    assert!(matches!(end, Ok(Waited::Ended(Exit::Exited(0)))));
    assert_eq!(msg, Ok(Message::Whole { len: 5 }));
    assert_eq!(inbox.as_slice(), &[0, 0, 0, 1, 42]);
}

fn command(which: &str) -> Command {
    Command {
        program: std::env::current_exe().expect("test binary"),
        args: vec![OsString::from("--exact"), OsString::from("windows_served_channel_roundtrip")],
        env: vec![(OsString::from(CHILD), OsString::from(which))],
        dir: ".".into(),
        stdin: Vec::new(),
        sandbox: Sandbox::Off,
        memory: None,
    }
}

#[test]
fn windows_served_channel_roundtrip() {
    if let Ok(which) = std::env::var(CHILD) {
        return entry(&which);
    }
    let clock = Monotonic::new();
    let link = RunLink { own_group: false, streams: Streams::PIPED, arg0: None, parent_death: ParentDeath::Kernel };
    for bad in ["", "v2:4:8", "v1:4:4", "v1:0:8", "v1:4:08", "v1:-1:4", "v1:4:8:12", "v1:4:18446744073709551616"] {
        assert!(Channel::from_inherited(bad).is_err());
    }
    let mut spoof = command("echo");
    spoof.env.push((OsString::from("blaze_launch_windows_channel"), OsString::from("v1:4:8")));
    assert!(start_served(spoof, &link).is_err());
    let mut restricted = command("echo");
    restricted.sandbox = Sandbox::On {
        read: Vec::new(), write: Vec::new(), network: false, trace: false, services: Vec::new(),
    };
    assert_eq!(start_served(restricted, &link).err().expect("cannot confine").op, LinkOp::SandboxNotJoined);
    let mut limited = command("echo");
    limited.memory = Some(1 << 20);
    assert_eq!(start_served(limited, &link).err().expect("cannot limit").op, LinkOp::MemoryNotHeld);
    let mut input = command("echo");
    input.stdin.push(1);
    assert_eq!(start_served(input, &link).err().expect("cannot inject input").op, LinkOp::InputNotWritten);
    let mut bytes = vec![0x5a; LIMIT as usize + 4];
    bytes[..4].copy_from_slice(&LIMIT.to_be_bytes());
    let mut inbox = blaze_own::Vec::new_in(Global);
    let (started, mut pipe) = start_served(command("echo"), &link).expect("echo child");
    assert!(matches!(pipe.send(&bytes[..1], Deadline::PASSED, &clock), Err(ChannelError::NotWhole { .. })));
    assert_eq!(pipe.send_some(&bytes[..2], Deadline::PASSED, &clock).unwrap(), Write::Bytes(2));
    assert_eq!(pipe.recv_message(&mut inbox, LIMIT, Deadline::PASSED, &clock).unwrap(), Message::Deadline);
    let mut sent = 2;
    while sent < bytes.len() {
        let Write::Bytes(n) = pipe.send_some(&bytes[sent..], deadline(&clock), &clock).expect("send") else {
            panic!("send timed out");
        };
        assert!(n > 0);
        sent += n;
    }
    assert_eq!(pipe.recv_message(&mut inbox, LIMIT, deadline(&clock), &clock).unwrap(), Message::Whole { len: bytes.len() });
    assert_eq!(inbox.as_slice(), bytes.as_slice());
    assert!(matches!(started.child.wait_until_on(deadline(&clock), &clock), Ok(Waited::Ended(Exit::Exited(0)))));
    inbox.clear();
    assert_eq!(pipe.recv_message(&mut inbox, LIMIT, deadline(&clock), &clock).unwrap(), Message::Closed);
    assert!(matches!(pipe.send_some(&bytes, Deadline::PASSED, &clock), Err(ChannelError::Hangup)));
    let (started, mut pipe) = start_served(command("torn"), &link).expect("torn child");
    assert!(matches!(pipe.recv_message(&mut inbox, LIMIT, deadline(&clock), &clock), Err(ChannelError::Torn { have: 3, want: 4 })));
    assert!(matches!(started.child.wait_until_on(deadline(&clock), &clock), Ok(Waited::Ended(Exit::Exited(0)))));
    inbox.clear();
    let (started, mut pipe) = start_served(command("stall"), &link).expect("stalled child");
    assert!(matches!(pipe.recv_message(&mut inbox, 0, deadline(&clock), &clock), Err(ChannelError::TooLong { len: 1, most: 0 })));
    assert_eq!(inbox.len(), 4);
    let until = Deadline::after(clock.now(), Duration::from_millis(40));
    let err = pipe.send(&bytes, until, &clock).expect_err("full pipe");
    assert!(matches!(err, ChannelError::WriteDeadline { sent, of } if sent > 0 && sent < of));
    assert!(until.passed(clock.now()));
    assert_eq!(started.child.kill_now().expect("kill"), Exit::Exited(1));
}
