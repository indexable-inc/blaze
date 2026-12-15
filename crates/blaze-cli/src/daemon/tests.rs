use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use blaze_sim::{Broke, Config, Tape};

use super::protocol::{
    ClientMsg, DaemonStatus, Frame, FrameDecoder, OutputStream, PROTOCOL_VERSION, ProtocolError,
    RejectReason, ServerMsg, encode_frame, handshake,
};
use super::watch::{DirtySnapshot, DirtyWatchSet, MAX_TRACKED_DIRTY_PATHS, RescanReason, WatchEvent};

fn hello() -> ClientMsg {
    ClientMsg::Hello { protocol_version: PROTOCOL_VERSION, build_id: "build".into(), store_id: "store".into() }
}

#[test]
fn every_message_survives_split_and_coalesced_reads() {
    let frames = [
        Frame::Client(hello()),
        Frame::Client(ClientMsg::RunRequest {
            cwd: "/δ".into(),
            argv: vec!["check".into(), "--stats".into()],
            env_subset: vec![("LANG".into(), "C".into())],
            tty_cols: Some(132),
            color: true,
        }),
        Frame::Client(ClientMsg::StdinChunk { data: vec![0, 255] }),
        Frame::Client(ClientMsg::StdinChunk { data: Vec::new() }),
        Frame::Client(ClientMsg::StdinEof),
        Frame::Client(ClientMsg::Status),
        Frame::Client(ClientMsg::Shutdown),
        Frame::Server(ServerMsg::HelloAck { protocol_version: PROTOCOL_VERSION, build_id: "build".into(), pid: 91 }),
        Frame::Server(ServerMsg::HelloReject {
            reason: RejectReason::ProtocolVersion,
            daemon_build_id: "older".into(),
            daemon_protocol_version: 0,
        }),
        Frame::Server(ServerMsg::StreamChunk { stream: OutputStream::Stdout, data: vec![255, 0] }),
        Frame::Server(ServerMsg::StreamChunk { stream: OutputStream::Stderr, data: vec![128] }),
        Frame::Server(ServerMsg::StreamChunk { stream: OutputStream::Stdout, data: Vec::new() }),
        Frame::Server(ServerMsg::Exit { code: -2 }),
        Frame::Server(ServerMsg::StatusReply(DaemonStatus {
            pid: 17,
            build_id: "build".into(),
            store_id: "store".into(),
            uptime_ms: u64::MAX,
            requests_served: 5,
            watched_roots: 4,
            dirty_paths: 3,
            full_rescan_roots: 2,
            idle_timeout_ms: 600_000,
        })),
        Frame::Server(ServerMsg::ShutdownAck),
        Frame::Server(ServerMsg::Error { message: "失敗".into() }),
    ];
    let mut bytes = Vec::new();
    for frame in &frames {
        bytes.extend(encode_frame(frame).expect("valid message"));
    }
    for width in [1, 7, bytes.len()] {
        let mut decoder = FrameDecoder::default();
        let mut expected = frames.iter();
        for mut remaining in bytes.chunks(width) {
            while !remaining.is_empty() {
                let (used, frame) = decoder.feed(remaining).expect("valid stream");
                assert!((1..=remaining.len()).contains(&used));
                remaining = &remaining[used..];
                if let Some(frame) = frame {
                    assert_eq!(expected.next(), Some(&frame));
                }
            }
        }
        decoder.finish().expect("frame boundary");
        assert_eq!(expected.next(), None);
    }
}

#[test]
fn decoder_checks_lengths_before_allocating_and_rejects_corruption() {
    fn rejected(bytes: &[u8], expected: ProtocolError) {
        let mut decoder = FrameDecoder::default();
        let result = decoder.feed(bytes).and_then(|(used, _frame)| {
            assert_eq!(used, bytes.len());
            decoder.finish()
        });
        assert_eq!(result, Err(expected));
    }
    rejected(b"XXXX\x01\0\0\0\x05", ProtocolError::BadMagic);
    rejected(b"BLZD\0\0\0\0", ProtocolError::UnexpectedEof);
    rejected(b"BLZD\xff\xff\xff\xff", ProtocolError::FrameTooLarge);
    rejected(b"BLZD\x05\0\0\0\x02\xff\xff\xff\xff", ProtocolError::StringTooLong);
    rejected(b"BLZD\x01\0\0\0\xff", ProtocolError::InvalidTag(255));
    rejected(b"BLZD\x02\0\0\0\x05\0", ProtocolError::TrailingBytes);
    let mut bytes = encode_frame(&Frame::Client(hello())).expect("hello");
    for end in [1, 7, 8, bytes.len() - 1] {
        rejected(&bytes[..end], ProtocolError::UnexpectedEof);
    }
    *bytes.last_mut().expect("store id") = 255;
    rejected(&bytes, ProtocolError::InvalidUtf8);

    // RunRequest, empty cwd, then the argc and envc words. Each malicious count
    // fits in the header but has no corresponding elements on the wire.
    let mut request = encode_frame(&Frame::Client(ClientMsg::RunRequest {
        cwd: String::new(), argv: Vec::new(), env_subset: Vec::new(), tty_cols: None, color: false,
    })).expect("empty vectors");
    for start in [13, 17] {
        request[start..start + 4].fill(255);
        rejected(&request, ProtocolError::TooManyItems);
        request[start..start + 4].fill(0);
    }
    for flag in [21, 22] {
        request[flag] = 2;
        rejected(&request, ProtocolError::InvalidTag(2));
        request[flag] = 0;
    }
}

#[test]
fn handshake_requires_all_three_identities() {
    assert_eq!(handshake(&ClientMsg::Shutdown, "build", "store", 23), Err(ProtocolError::UnexpectedMessage));
    let old = ClientMsg::Hello {
        protocol_version: PROTOCOL_VERSION.wrapping_add(1),
        build_id: "build".into(),
        store_id: "store".into(),
    };
    for (request, build, store, reason) in [
        (old, "build", "store", RejectReason::ProtocolVersion),
        (hello(), "new", "store", RejectReason::BuildId),
        (hello(), "build", "other", RejectReason::StoreId),
    ] {
        let answer = handshake(&request, build, store, 23).expect("hello");
        assert_eq!(answer, ServerMsg::HelloReject {
            reason, daemon_build_id: build.into(), daemon_protocol_version: PROTOCOL_VERSION,
        });
        let rejection = Frame::Server(answer);
        let encoded = encode_frame(&rejection).expect("rejection");
        let (used, decoded) = FrameDecoder::default().feed(&encoded).expect("decode");
        assert_eq!(used, encoded.len());
        assert_eq!(decoded, Some(rejection));
    }
}

#[test]
fn interactive_and_recursive_commands_stay_local() {
    for command in ["daemon", "run", "repl", "test"] {
        assert!(!super::eligible(&[command.into()]));
    }
    for option in ["-", "@-", "--live", "--hot", "--watch=true", "--interactive", "--api", "--fix",
        "--grants=@-", "--stats", "--jit", "  {}"] {
        assert!(!super::eligible(&["check".into(), option.into()]));
    }
}

#[test]
fn request_environment_is_private_and_rejects_changed_inputs() -> std::io::Result<()> {
    use super::{DAEMONIZED_MARKER_VALUE, RESIDENT, environment, request_env};

    let resident = || environment([
        (RESIDENT.into(), DAEMONIZED_MARKER_VALUE.into()),
        ("PWD".into(), "/resident".into()),
        ("TOKEN".into(), "private".into()),
    ]);
    let mut wire = environment([
        ("TOKEN".into(), "private".into()),
        ("PWD".into(), "/request".into()),
    ])?.wire;
    assert!(!wire.iter().any(|(key, value)| key == "TOKEN" || value == "private"));
    let env = bstd::env::Env::from_vars(request_env(resident()?, &wire)?);
    assert!(env.each().any(|pair| pair == ("PWD", "/request")));
    assert!(env.each().any(|pair| pair == (RESIDENT, DAEMONIZED_MARKER_VALUE)));
    assert!(!env.each().any(|(_, value)| value == "/resident"));
    let changed = environment([("TOKEN".into(), "different".into())])?;
    assert!(request_env(changed, &wire).is_err());
    wire.insert(0, ("TOKEN".into(), "injected".into()));
    assert!(request_env(resident()?, &wire).is_err());
    wire[0] = ("PWD".into(), "/duplicate".into());
    assert!(request_env(resident()?, &wire).is_err());
    Ok(())
}

#[test]
fn ordinary_edit_during_recovery_keeps_the_root_invalid() {
    let root = Path::new("/repo");
    let mut set = DirtyWatchSet::default();
    set.register_root(root.into()).expect("root");
    set.apply_event(WatchEvent::PathCreated(root.join("file")));
    set.apply_event(WatchEvent::WatcherError { root: Some(root.into()), detail: "lost descriptor".into() });
    assert_eq!(set.counts(), (1, 0, 1));
    let DirtySnapshot::FullRescan { epoch: start, reason: RescanReason::WatcherError(detail) } = set.take_dirty(root)
    else { panic!("missing watcher error") };
    assert_eq!(detail, "lost descriptor");
    set.apply_event(WatchEvent::PathModified(root.join("file")));
    set.mark_rescan_complete(root, start);
    let DirtySnapshot::FullRescan { epoch, .. } = set.take_dirty(root)
    else { panic!("stale scan erased an ordinary edit") };
    assert!(epoch > start);
    set.mark_rescan_complete(root, epoch);
    assert_eq!(set.take_dirty(root), DirtySnapshot::Clean { epoch });
}

#[test]
fn edits_are_relative_deduplicated_and_partitioned_by_root() {
    let a = Path::new("/a");
    let b = Path::new("/b");
    let mut set = DirtyWatchSet::default();
    set.register_root(a.into()).expect("root a");
    set.register_root(b.into()).expect("root b");
    assert_eq!(set.take_dirty(a), DirtySnapshot::Clean { epoch: 0 });
    set.apply_event(WatchEvent::PathCreated(a.join("new")));
    set.apply_event(WatchEvent::PathModified(a.join("new")));
    set.apply_event(WatchEvent::PathModified(a.join("src/file")));
    set.apply_event(WatchEvent::PathRemoved(a.join("gone")));
    set.apply_event(WatchEvent::PathRenamed { from: a.join("old"), to: b.join("moved") });
    set.apply_event(WatchEvent::PathCreated("/ab/unrelated".into()));
    let DirtySnapshot::Dirty { epoch, paths } = set.take_dirty(a) else { panic!("missing edits") };
    assert!(epoch >= 5);
    assert_eq!(paths, BTreeSet::from(["new", "src/file", "gone", "old"].map(PathBuf::from)));
    assert_eq!(set.take_dirty(a), DirtySnapshot::Clean { epoch });
    let DirtySnapshot::Dirty { paths, .. } = set.take_dirty(b) else { panic!("missing rename") };
    assert_eq!(paths, BTreeSet::from([PathBuf::from("moved")]));
}

#[test]
fn dirty_cap_promotes_instead_of_truncating() {
    let mut set = DirtyWatchSet::default();
    let root = Path::new("/workspace");
    set.register_root(root.into()).expect("root");
    for index in 0..=MAX_TRACKED_DIRTY_PATHS {
        set.apply_event(WatchEvent::PathModified(root.join(format!("file-{index}"))));
    }
    assert!(matches!(set.take_dirty(root), DirtySnapshot::FullRescan { reason: RescanReason::DirtyLimitExceeded, .. }));
}

fn rescan_schedule(tape: &Tape, acknowledge_newer_epoch: bool) -> Result<(), Broke> {
    let mut set = DirtyWatchSet::default();
    let root = Path::new("/repo");
    set.register_root(root.into()).expect("root");
    set.apply_event(WatchEvent::QueueOverflow { root: None });
    let DirtySnapshot::FullRescan { epoch: started, reason: RescanReason::QueueOverflow } = set.take_dirty(root)
    else { return Err(Broke::Oracle("missed initial overflow".into())) };
    for _ in 0..tape.tiny_cap(1u64, 4, "overflows during scan") {
        if tape.bool("edit") {
            set.apply_event(WatchEvent::PathModified(root.join("file")));
        }
        set.apply_event(WatchEvent::QueueOverflow { root: tape.bool("local").then(|| root.into()) });
    }
    let DirtySnapshot::FullRescan { epoch, .. } = set.take_dirty(root)
    else { return Err(Broke::Oracle("lost overflow".into())) };
    if epoch <= started {
        return Err(Broke::Oracle("stalled epoch".into()));
    }
    set.mark_rescan_complete(root, if acknowledge_newer_epoch { epoch } else { started });
    if !matches!(set.take_dirty(root), DirtySnapshot::FullRescan { .. }) {
        return Err(Broke::Oracle("stale scan erased overflow".into()));
    }
    set.mark_rescan_complete(root, epoch);
    if set.take_dirty(root) != (DirtySnapshot::Clean { epoch }) {
        return Err(Broke::Oracle("current scan did not clear overflow".into()));
    }
    Ok(())
}

#[test]
fn stale_scans_never_acknowledge_later_overflows() {
    blaze_sim::check(Config::cases(32), |tape| rescan_schedule(tape, false));
    blaze_sim::control(Config::cases(32), false, true, "stale scan erased overflow", rescan_schedule);
}

#[cfg(any(target_os = "macos", target_os = "linux"))]
mod loopback {
    use std::fs;
    use std::io;
    use std::os::unix::fs::{DirBuilderExt, PermissionsExt, symlink};
    use std::os::unix::net::{UnixListener, UnixStream};
    use std::thread;
    use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

    use super::{ClientMsg, DirtySnapshot, DirtyWatchSet, Frame, OutputStream, Path, ProtocolError, RescanReason, ServerMsg};
    use super::super::watch::OsWatcher;
    use super::super::{Endpoint, client, receive, secure_socket, send, server, verify_socket};

    const WAIT: Duration = Duration::from_secs(5);

    fn with_socket(name: &str, exercise: impl FnOnce(&Endpoint) -> io::Result<()>) -> io::Result<()> {
        // A macOS TMPDIR can consume most of sun_path before the test name.
        // A prior killed test may have left its directory behind, even for this PID.
        let stamp = SystemTime::now().duration_since(UNIX_EPOCH).map_err(io::Error::other)?.as_nanos();
        let root = Path::new("/tmp").join(format!("blzd-{}-{name}-{stamp:x}", std::process::id()));
        fs::DirBuilder::new().mode(0o700).create(&root)?;
        let endpoint = Endpoint {
            socket: root.join("d"),
            store: root.canonicalize()?,
            build_id: "build".into(),
            store_id: "store".into(),
        };
        assert!(endpoint.socket.as_os_str().len() < 104);
        let result = exercise(&endpoint).and_then(|()| {
            if endpoint.socket.try_exists()? {
                return Err(io::Error::other("socket survived clean shutdown"));
            }
            Ok(())
        });
        fs::remove_dir_all(&root)?;
        result
    }

    fn ready(endpoint: &Endpoint) -> io::Result<UnixStream> {
        let start = Instant::now();
        loop {
            match client::connect(endpoint) {
                Err(error) if start.elapsed() < WAIT && matches!(error.kind(),
                    io::ErrorKind::NotFound | io::ErrorKind::ConnectionRefused | io::ErrorKind::PermissionDenied
                ) => thread::sleep(Duration::from_millis(5)),
                result => return result,
            }
        }
    }

    #[test]
    fn stale_socket_handshake_status_streams_and_shutdown() -> io::Result<()> {
        with_socket("run", |endpoint| {
            drop(UnixListener::bind(&endpoint.socket)?);
            // Simulate a crash between bind and chmod.
            fs::set_permissions(&endpoint.socket, fs::Permissions::from_mode(0o755))?;
            thread::scope(|scope| {
                let daemon = scope.spawn(|| server::serve(endpoint, WAIT, |_, output| {
                    output.write(OutputStream::Stdout, b"out")?;
                    output.write(OutputStream::Stderr, b"err")?;
                    Ok(37)
                }));
                let mut status = ready(endpoint)?;
                assert_eq!(fs::metadata(&endpoint.socket)?.permissions().mode() & 0o777, 0o600);
                send(&mut status, &Frame::Client(ClientMsg::Status))?;
                let Frame::Server(ServerMsg::StatusReply(info)) = receive(&mut status, WAIT)?
                else { panic!("expected daemon status") };
                assert_eq!(info.pid, std::process::id());
                assert_eq!(info.store_id, endpoint.store_id);
                assert_eq!(info.build_id, endpoint.build_id);
                assert_eq!(u128::from(info.idle_timeout_ms), WAIT.as_millis());
                assert_eq!(info.requests_served, 0);
                assert_eq!((info.watched_roots, info.dirty_paths, info.full_rescan_roots), (0, 0, 0));
                drop(status);

                let busy = server::serve(endpoint, WAIT, |_, _| panic!("second server accepted work"))
                    .expect_err("second server replaced a live listener");
                assert_eq!(busy.kind(), io::ErrorKind::AddrInUse);

                let wrong = Endpoint {
                    socket: endpoint.socket.clone(), store: endpoint.store.clone(),
                    build_id: "other".into(), store_id: endpoint.store_id.clone(),
                };
                let error = client::connect(&wrong).expect_err("mismatched build connected");
                assert_eq!(error.get_ref().and_then(|e| e.downcast_ref::<ProtocolError>()), Some(&ProtocolError::HandshakeMismatch));

                let workspace = endpoint.store.join("workspace");
                fs::create_dir(&workspace)?;
                let mut run = client::connect(endpoint)?;
                send(&mut run, &Frame::Client(ClientMsg::RunRequest {
                    cwd: workspace.to_str().expect("ASCII test root").into(),
                    argv: vec!["check".into()], env_subset: Vec::new(), tty_cols: None, color: false,
                }))?;
                for (stream, bytes) in [(OutputStream::Stdout, b"out"), (OutputStream::Stderr, b"err")] {
                    assert_eq!(receive(&mut run, WAIT)?, Frame::Server(ServerMsg::StreamChunk { stream, data: bytes.to_vec() }));
                }
                assert_eq!(receive(&mut run, WAIT)?, Frame::Server(ServerMsg::Exit { code: 37 }));
                drop(run);

                let mut after = client::connect(endpoint)?;
                send(&mut after, &Frame::Client(ClientMsg::Status))?;
                let Frame::Server(ServerMsg::StatusReply(updated)) = receive(&mut after, WAIT)?
                else { panic!("missing status after command") };
                assert_eq!(updated.watched_roots, 1);
                assert_eq!(updated.requests_served, 1);
                assert!(updated.uptime_ms >= info.uptime_ms);
                drop(after);

                let mut stop = client::connect(endpoint)?;
                send(&mut stop, &Frame::Client(ClientMsg::Shutdown))?;
                assert_eq!(receive(&mut stop, WAIT)?, Frame::Server(ServerMsg::ShutdownAck));
                daemon.join().expect("daemon thread")
            })
        })
    }

    #[test]
    fn live_listener_without_a_lock_is_never_reclaimed() -> io::Result<()> {
        with_socket("live", |endpoint| {
            let listener = UnixListener::bind(&endpoint.socket)?;
            fs::set_permissions(&endpoint.socket, fs::Permissions::from_mode(0o600))?;
            let error = server::serve(endpoint, WAIT, |_, _| panic!("unexpected dispatch"))
                .expect_err("live listener replaced");
            assert_eq!(error.kind(), io::ErrorKind::AddrInUse);
            verify_socket(&endpoint.socket)?;
            drop(listener);
            fs::remove_file(&endpoint.socket)
        })
    }

    #[test]
    fn cleanup_preserves_a_replacement_and_start_refuses_regular_files() -> io::Result<()> {
        with_socket("replace", |endpoint| {
            fs::write(&endpoint.socket, b"keep")?;
            assert!(secure_socket(&endpoint.socket).is_err());
            assert!(server::serve(endpoint, WAIT, |_, _| panic!("unexpected dispatch")).is_err());
            assert_eq!(fs::read(&endpoint.socket)?, b"keep");
            fs::remove_file(&endpoint.socket)?;
            thread::scope(|scope| {
                let daemon = scope.spawn(|| server::serve(endpoint, WAIT, |_, _| panic!("unexpected dispatch")));
                let mut stop = ready(endpoint)?;
                // The first listener remains live on the connected stream.
                fs::remove_file(&endpoint.socket)?;
                let replacement = UnixListener::bind(&endpoint.socket)?;
                fs::set_permissions(&endpoint.socket, fs::Permissions::from_mode(0o755))?;
                assert!(verify_socket(&endpoint.socket).is_err());
                secure_socket(&endpoint.socket)?;
                send(&mut stop, &Frame::Client(ClientMsg::Shutdown))?;
                assert_eq!(receive(&mut stop, WAIT)?, Frame::Server(ServerMsg::ShutdownAck));
                daemon.join().expect("daemon thread")?;
                verify_socket(&endpoint.socket)?;
                drop(replacement);
                fs::remove_file(&endpoint.socket)
            })
        })
    }

    #[test]
    fn incomplete_native_watch_requires_a_new_walk() -> io::Result<()> {
        with_socket("watch", |endpoint| {
            let workspace = endpoint.store.join("workspace");
            let root = workspace.as_path();
            fs::create_dir(root)?;
            let link = root.join("alias");
            symlink(root, &link)?;
            let mut set = DirtyWatchSet::default();
            let mut watcher = OsWatcher::new();
            watcher.register(&mut set, root)?;
            let DirtySnapshot::FullRescan { epoch, reason: RescanReason::WatcherError(_) } = set.take_dirty(root)
            else { panic!("partial walk claimed coverage") };
            fs::remove_file(link)?;
            watcher.register(&mut set, root)?;
            assert_eq!(set.take_dirty(root), DirtySnapshot::Clean { epoch });
            // Keep the old inode alive so the filesystem cannot reuse it.
            fs::rename(root, endpoint.store.join("old"))?;
            fs::create_dir(root)?;
            watcher.poll_root(&mut set, root);
            assert!(matches!(set.take_dirty(root), DirtySnapshot::FullRescan {
                reason: RescanReason::CoverageLost, ..
            }));
            Ok(())
        })
    }

    #[test]
    fn idle_server_unlinks_socket() -> io::Result<()> {
        with_socket("idle", |endpoint| {
            let idle = Duration::from_millis(75);
            let start = Instant::now();
            server::serve(endpoint, idle, |_, _| panic!("unexpected dispatch"))?;
            assert!(start.elapsed() >= idle);
            Ok(())
        })
    }
}
