use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use blaze_sim::{Broke, Config, Tape};

use super::env::{RequestEnv, wire};
use super::server::Refused;
use super::{EnvKind, Route, Target};
use super::protocol::{
    ClientMsg, DaemonStatus, Frame, Decoder, OutputStream, PROTOCOL_VERSION, ProtocolError,
    RejectReason, ServerMsg, encode_frame, handshake,
};
use super::watch::{DirtySnapshot, DirtyWatchSet, MAX_TRACKED_DIRTY_PATHS, RescanReason, WatchEvent};

fn hello() -> ClientMsg {
    ClientMsg::Hello { protocol_version: PROTOCOL_VERSION, build_id: "build".into(), store_id: "store".into() }
}

#[test]
fn request_can_reserve_a_worker_beside_the_coordinator() {
    let child = bstd::test::native("/tmp".as_ref()).expect("native request world");
    let out = child.need_out().expect("request stdout");
    let err = child.need_err().expect("request stderr");
    let code = super::run_request(child, &out, &err, &bstd::cx::CancelToken::never(), |cx, _world| {
        let scope = cx.scope();
        match scope.must_overlap("request worker", bstd::mem::TASK_FRAME, |worker| {
            Ok::<_, &'static str>(worker.worker_id().is_ok())
        }) {
            Ok(task) => assert!(task.join(cx).expect("request worker")),
            // A single-core host still has a threaded layout. An inline
            // request would fail this assertion on every host.
            Err(refused) => assert_eq!(refused.layout, bstd::task::Layout::Threads { workers: 1 }),
        }
        scope.join(cx).expect("request scope");
        Ok(bstd::entry::Status(37))
    });
    assert_eq!(code, 37);
}

#[test]
fn every_message_survives_split_and_coalesced_reads() {
    let frames = [
        Frame::Client(hello()),
        Frame::Client(ClientMsg::RunRequest {
            cwd: "/δ".into(),
            argv: vec!["blaze".into(), "check".into(), "--stats".into()],
            env_subset: vec![("LANG".into(), "C".into())],
            tty_cols: Some(132),
            color: true,
        }),
        Frame::Client(ClientMsg::StdinChunk { data: vec![0, 255] }),
        Frame::Client(ClientMsg::StdinChunk { data: Vec::new() }),
        Frame::Client(ClientMsg::StdinEof),
        Frame::Client(ClientMsg::Status),
        Frame::Client(ClientMsg::Shutdown),
        Frame::Server(ServerMsg::HelloAck { protocol_version: PROTOCOL_VERSION, build_id: "build".into(), store_id: "store".into(), pid: 91 }),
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
        let mut decoder = Decoder::default();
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
        let mut decoder = Decoder::default();
        let result = decoder.feed(bytes).and_then(|(used, _frame)| {
            assert_eq!(used, bytes.len());
            decoder.finish()
        });
        assert_eq!(result, Err(expected));
    }
    rejected(b"XXXX\x01\0\0\0\x05", ProtocolError::BadMagic);
    rejected(b"BLZD\0\0\0\0", ProtocolError::UnexpectedEof);
    rejected(b"BLZD\xff\xff\xff\xff", ProtocolError::OversizedFrame);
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
fn rights_marker_must_carry_all_three_descriptors() -> std::io::Result<()> {
    use std::io::Write;
    use std::os::unix::net::UnixStream;
    use super::protocol::{receive_stdio, send_stdio};

    let (mut client, server) = UnixStream::pair()?;
    send_stdio(&client)?;
    drop(receive_stdio(&server)?);
    client.write_all(b"S")?;
    let missing = receive_stdio(&server).expect_err("a marker alone cannot start a command");
    assert_eq!(missing.kind(), std::io::ErrorKind::InvalidData);
    Ok(())
}

#[test]
fn handshake_requires_all_three_identities() {
    assert_eq!(handshake(&ClientMsg::Shutdown, "build", "store", 23), Err(ProtocolError::UnexpectedMessage));
    let old = ClientMsg::Hello {
        protocol_version: 2,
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
        let (used, decoded) = Decoder::default().feed(&encoded).expect("decode");
        assert_eq!(used, encoded.len());
        assert_eq!(decoded, Some(rejection));
    }
}

fn route(argv: &[String]) -> Option<super::Target> {
    super::route(argv).expect("classify command").map(|selected| selected.target)
}

#[test]
fn default_transport_respects_opt_out_and_guest_arguments() {
    use super::client::enabled;

    assert!(enabled(false, None, None));
    assert!(!enabled(true, None, Some("1")));
    assert!(!enabled(false, Some("1"), None));
    assert!(!enabled(false, Some("1"), Some("1")));
    assert!(!enabled(false, None, Some("off")));
    assert!(enabled(false, Some("0"), None));
    for (command, env_kind) in [
        ("check", EnvKind::Compiler), ("build", EnvKind::Compiler),
        ("run", EnvKind::Guest), ("test", EnvKind::Guest),
    ] {
        for (argv, target) in [
            (vec![command.into()], Target::Workspace),
            (vec![command.into(), "github:a/b".into()], Target::Remote),
        ] {
            assert_eq!(super::route(&argv).expect("route"), Some(Route { target, env_kind }), "{argv:?}");
        }
        for flag in ["--no-daemon", "--help", "-h", "--version", "-V"] {
            assert!(route(&[command.into(), flag.into()]).is_none());
            assert!(route(&[flag.into(), command.into()]).is_none());
        }
    }
    for command in ["run", "test"] {
        assert!(route(&[command.into(), "--".into(), "--no-daemon".into(), "--help".into()]).is_some());
    }
}

#[test]
fn remote_routing_uses_the_checkout_positional_and_preserves_grants() {
    for spec in ["github:BurntSushi/ripgrep", "github:owner/repo@main", "https://github.com/owner/repo",
        "crate:ripgrep", "crate:ripgrep@14.1.1"] {
        let argv = ["run", "--grant", "fs-read=.", "--bin", "rg", spec, "--grant=net",
            "--", "--no-daemon", "--live", "--stats", "hello.rs"].map(String::from);
        assert_eq!(route(&argv), Some(Target::Remote), "{spec}");
        let words = argv.each_ref().map(String::as_str);
        let frame = crate::flags_frame(words.len()).expect("flags frame");
        let flags = crate::parse_command_words(&words, &frame, |_| {}).expect("remote flags");
        assert_eq!(flags.dir, Some(spec));
        assert_eq!(flags.raw_grants, ["fs-read=.", "net"]);
        assert!(!flags.stats);
        assert_eq!(flags.program, ["--no-daemon", "--live", "--stats", "hello.rs"]);
    }
    assert_eq!(route(&["run", "--refresh", "github:a/b"].map(String::from)), Some(Target::Remote));
    assert_eq!(route(&["run", "--view=json", "github:a/b"].map(String::from)), Some(Target::Remote));
    assert!(route(&["run", "--json", "github:a/b"].map(String::from)).is_none());
    for argv in [
        ["run", "--grant", "fs-read=.", "github:a/b"],
        ["run", "github:a/b", "--grant", "fs-read=."],
    ] {
        assert_eq!(route(&argv.map(String::from)), Some(Target::Remote));
    }
    for argv in [
        ["run", "--stats", "github:a/b", "--", "println", "hello.rs"],
        ["run", "github:a/b", "--stats", "--", "println", "hello.rs"],
    ] {
        assert!(route(&argv.map(String::from)).is_none());
    }
    for policy in ["@./policy.json", r#"{"net":true}"#] {
        let argv = ["run", "github:a/b", "--grants", policy].map(String::from);
        assert_eq!(route(&argv), Some(Target::Remote));
    }
    let local = ["run", "--origin", "https://github.com/a/b", "--", "github:a/b"].map(String::from);
    assert_eq!(route(&local), Some(Target::Workspace));
    assert_eq!(route(&["run", "-p", "local"].map(String::from)), Some(Target::Workspace));
    for path in ["git:a/b", "https://example.org/a/b"] {
        assert_eq!(route(&["run", path].map(String::from)), Some(Target::Workspace));
    }
    assert!(route(&["run", "~query"].map(String::from)).is_none());
    assert!(route(&["build", "github:a/b", "--emit=jit"].map(String::from)).is_none());
    assert!(route(&["run", "--bin", "--", "github:a/b", "--grants=@-"].map(String::from)).is_none());
    assert!(route(&["run", "github:a/b", "--grants", "./file"].map(String::from)).is_none());
    assert!(route(&["run", "--grant", "fs-read=.", "--", "github:a/b"].map(String::from)).is_none());
    assert!(route(&["run", "--grants=@./file", "--origin", "https://github.com/a/b"].map(String::from)).is_none());
    assert_eq!(route(&["run", "--grants=@./file", "github:a/b"].map(String::from)), Some(Target::Remote));
    for flag in ["--no-daemon", "--live", "--hot", "--open", "--watch", "--interactive", "--jit",
        "--api", "--grants=@-", "--internal-worker", "--help"] {
        assert!(route(&["run".into(), "github:a/b".into(), flag.into()]).is_none(), "{flag}");
    }
    assert!(route(&["run", "--grants", "@-", "github:a/b"].map(String::from)).is_none());
    assert!(route(&["run", "--grants= @- ", "github:a/b"].map(String::from)).is_none());
    assert!(route(&["run", "--stats", "--", "github:a/b"].map(String::from)).is_none());
}

#[test]
fn strip_only_transport_flags_before_the_guest_separator() {
    use bstd::args::{ArgList, Args};
    let alloc = blaze_own::testing::heap().shared();
    for command in ["run", "test"] {
        for words in [
            &["blaze", "--no-daemon", command, "--", "--no-daemon"][..],
            &["blaze", command, "--no-daemon", "--", "--no-daemon"][..],
            &["blaze", "--no-daemon", command, "--no-daemon", "--", "--no-daemon"][..],
        ] {
            let args = Args::from_list(ArgList::from_slices_in(words, alloc));
            let (args, local) = crate::transport_args(args, alloc);
            assert!(local);
            let (args, local) = crate::transport_args(args, alloc);
            assert!(!local);
            assert!(args.each().eq(["blaze", command, "--", "--no-daemon"]));
        }
    }
}

#[test]
fn control_and_internal_commands_stay_local() {
    for action in ["serve", "start", "stop", "status"] {
        assert!(route(&["daemon".into(), action.into()]).is_none());
    }
    for command in ["daemon", "repl", "eval", "help", "--help", "version", "--version", "__complete", "journal-helper", "jit-exec"] {
        assert!(route(&[command.into()]).is_none());
    }
    for option in ["-", "@-", "--live", "--hot", "--watch=true", "--interactive", "--api", "--fix",
        "--grants=@-", "--stats", "--jit", "--internal-worker", "--__worker", "  {}"] {
        assert!(route(&["check".into(), option.into()]).is_none());
    }
}

fn native<const N: usize>(entries: [(&str, &str); N]) -> [(std::ffi::OsString, std::ffi::OsString); N] {
    entries.map(|(key, value)| (key.into(), value.into()))
}

#[test]
fn launcher_is_selected_from_each_request_and_never_inherited() -> std::io::Result<()> {
    use crate::engine_start::{LAUNCHER_ENV, requested_launcher};

    let resident = || native([("BLAZE_HOME", "/private"), (LAUNCHER_ENV, "/resident/launcher")]);
    let mut subset = wire(EnvKind::Compiler, native([
        ("BLAZE_HOME", "/private"), (LAUNCHER_ENV, "/requested/launcher"), ("BLAZE_UI", "plain"),
    ]))?;
    let verify = |subset: &[(String, String)]| {
        RequestEnv::verify(EnvKind::Compiler, resident(), subset)
            .map(|verified| bstd::env::Env::from_vars(verified.into_vars()))
            .map_err(std::io::Error::other)
    };
    assert!(!subset.iter().any(|(name, _)| name == "BLAZE_HOME"));
    let env = verify(&subset)?;
    assert_eq!(requested_launcher(Some(&env)).expect("launcher"), Some("/requested/launcher"));
    assert!(env.each().any(|pair| pair == ("BLAZE_UI", "plain")));
    let changed = native([("BLAZE_HOME", "/other")]);
    assert!(matches!(RequestEnv::verify(EnvKind::Compiler, changed, &subset), Err(Refused)));
    subset[0].1 = "relative".into();
    let invalid = verify(&subset)?;
    let error = requested_launcher(Some(&invalid)).expect_err("relative launcher");
    assert!(matches!(&error, crate::CliError::Usage(_)));
    bstd::error::ignored(error, crate::Ignore::AssertedFailure);
    subset.remove(0);
    let unset = verify(&subset)?;
    assert_eq!(requested_launcher(Some(&unset)).expect("unset"), None);
    Ok(())
}

#[test]
fn overlays_are_exclusive_to_the_client_and_validated_in_both_modes() -> std::io::Result<()> {
    use super::{DAEMONIZED_MARKER_VALUE, RESIDENT};

    for kind in [EnvKind::Compiler, EnvKind::Guest] {
        let resident = || native([
            (RESIDENT, DAEMONIZED_MARKER_VALUE), ("PWD", "/resident"), ("GITHUB_TOKEN", "private"),
        ]);
        let subset = wire(kind, native([
            ("GITHUB_TOKEN", "private"), ("PWD", "/request"), ("BLAZE_NO_DAEMON", "0"),
        ]))?;
        assert!(!subset.iter().any(|(key, value)| key == "GITHUB_TOKEN" || value == "private"));
        let verified = RequestEnv::verify(kind, resident(), &subset).map_err(std::io::Error::other)?;
        let env = bstd::env::Env::from_vars(verified.into_vars());
        assert!(env.each().any(|pair| pair == ("PWD", "/request")));
        assert!(env.each().any(|pair| pair == ("BLAZE_NO_DAEMON", "0")));
        assert!(env.each().any(|pair| pair == (RESIDENT, DAEMONIZED_MARKER_VALUE)));
        assert!(!env.each().any(|(_, value)| value == "/resident"));
        let changed = native([("GITHUB_TOKEN", "different")]);
        assert!(matches!(RequestEnv::verify(kind, changed, &subset), Err(Refused)));
        for (key, value) in [("GITHUB_TOKEN", "injected"), ("PWD", "/duplicate"), ("TERM", "x\0term"), ("TERM\0", "x")] {
            let mut tampered = subset.clone();
            tampered.insert(0, (key.into(), value.into()));
            assert!(matches!(RequestEnv::verify(kind, resident(), &tampered), Err(Refused)));
        }
        assert!(wire(kind, native([("PWD", "a"), ("PWD", "b")])).is_err());
        assert!(wire(kind, native([("TERM", "x\0term")])).is_err());
        assert!(wire(kind, native([("TERM", &"x".repeat(super::protocol::MAX_STR_LEN + 1))])).is_err());
    }
    Ok(())
}

#[test]
fn semantic_inputs_must_match_the_resident() -> std::io::Result<()> {
    let kind = EnvKind::Compiler;
    let absent = wire(kind, [])?;
    for name in [
        "BLAZE_HOME", "BLAZE_SYSROOT_AARCH64_APPLE_DARWIN", "PATH", "HOME", "TMPDIR", "USER",
        "CC", "CXX", "AR", "LD", "RANLIB", "CFLAGS", "CXXFLAGS", "LDFLAGS", "SDKROOT",
        "DEVELOPER_DIR", "TOOLCHAINS", "MACOSX_DEPLOYMENT_TARGET", "IPHONEOS_DEPLOYMENT_TARGET",
        "RUSTFLAGS", "RUSTDOCFLAGS", "RUSTC_WRAPPER", "CARGO_HOME", "CARGO_TARGET_X_RUSTFLAGS",
        "PKG_CONFIG", "PKG_CONFIG_PATH", "OPENSSL_DIR", "XDG_CONFIG_HOME", "SSL_CERT_FILE",
        "HTTP_PROXY", "http_proxy", "Http_Proxy", "HTTPS_PROXY", "https_proxy", "hTTps_Proxy",
        "NO_PROXY", "no_proxy", "No_ProXY", "all_proxy", "REQUEST_METHOD", "TZ", "LC_ALL", "LANG",
        "DYLD_INSERT_LIBRARIES", "LD_LIBRARY_PATH", "LIBRARY_PATH", "CPATH", "C_INCLUDE_PATH",
        "CPLUS_INCLUDE_PATH", "NIX_CFLAGS_COMPILE", "NIX_LDFLAGS", "ACTIONS_ID_TOKEN_REQUEST_TOKEN",
        "__BLAZE_GRANTS", "__BLAZE_PROVIDER", "OUT_DIR", "TARGET", "HOST", "PROFILE", "OPT_LEVEL", "DEBUG",
    ] {
        let resident = native([(name, "one")]);
        let client = wire(kind, native([(name, "two")]))?;
        assert_eq!(client.len(), 1, "{name}");
        assert_ne!(client, absent, "{name}");
        assert_ne!(client, wire(kind, resident.clone())?, "{name}");
        assert!(matches!(RequestEnv::verify(kind, resident, &client), Err(Refused)), "{name}");
    }
    let upper = wire(kind, native([("HTTP_PROXY", "proxy")]))?;
    let lower = wire(kind, native([("http_proxy", "proxy")]))?;
    assert_ne!(upper, lower);
    Ok(())
}

#[test]
fn shells_share_a_compiler_digest_without_inheriting_each_others_environment() -> std::io::Result<()> {
    use std::os::unix::ffi::OsStringExt;

    let resident = native([
        ("PATH", "/bin"), ("PWD", "/old"), ("OLDPWD", "/older"), ("TERM", "dumb"),
        ("SHLVL", "1"), ("TOKEN", "private"), ("LANG", "C"),
    ]);
    let mut entries = native([("LANG", "C"), ("TERM", "xterm"), ("PWD", "/new"), ("PATH", "/bin")]).to_vec();
    entries.push(("CODEX_BYTES".into(), std::ffi::OsString::from_vec(vec![255])));
    for name in [
        "SHLVL", "TERM_SESSION_ID", "FOO_SHELL_NOISE", "WT_SESSION", "ITERM_SESSION_ID", "Apple_PubSub_Socket_Render",
        "CODEX_THREAD_ID", "RANDOM_SHELL_SETTING", "BLAZE_DAEMON_IDLE_SECS", "BLZD_ENV_DIGEST",
    ] {
        entries.push((name.into(), "2".into()));
    }
    for command in ["check", "build"] {
        let kind = super::route(&[command.into()])?.expect("compiler command").env_kind;
        let client = wire(kind, entries.clone())?;
        assert_eq!(wire(kind, resident.clone())?.last(), client.last());
        assert_eq!(client.len(), 3);
        let verified = RequestEnv::verify(kind, resident.clone(), &client).map_err(std::io::Error::other)?;
        assert!(matches!(verified, RequestEnv::Compiler(_)));
        let env = bstd::env::Env::from_vars(verified.into_vars());
        assert!(env.each().any(|pair| pair == ("TERM", "xterm")));
        assert!(env.each().any(|pair| pair == ("PWD", "/new")));
        assert!(env.each().any(|pair| pair == ("PATH", "/bin")));
        assert!(!env.each().any(|(key, _)| matches!(key, "OLDPWD" | "TOKEN" | "SHLVL" | "CODEX_THREAD_ID" | "BLAZE_DAEMON_IDLE_SECS")));
    }
    Ok(())
}

#[test]
fn guest_world_matches_the_client_without_sending_application_entries() -> std::io::Result<()> {
    use super::{DAEMONIZED_MARKER_VALUE, RESIDENT};

    let direct = [
        ("APP_MODE", "production"), ("APP_SECRET", "super-secret"), ("DATABASE_URL", "postgres://private"),
        ("SHLVL", "2"), ("BLAZE_DAEMON_IDLE_SECS", "42"), ("PWD", "/new"), ("TERM", "xterm"), ("BLAZE_UI", "plain"),
    ];
    let resident = native([
        ("TERM", "dumb"), ("PWD", "/old"), ("OLDPWD", "/older"), ("BLAZE_UI", "rich"),
        ("SHLVL", "2"), ("DATABASE_URL", "postgres://private"), ("APP_SECRET", "super-secret"),
        ("APP_MODE", "production"), (RESIDENT, "stale"), ("BLAZE_DAEMON_IDLE_SECS", "42"),
    ]);
    for command in ["run", "test"] {
        let kind = super::route(&[command.into()])?.expect("guest command").env_kind;
        let subset = wire(kind, native(direct))?;
        let (trailer, overlay) = subset.split_last().expect("guest trailer");
        assert_eq!(trailer.0, "BLZD_GUEST_ENV_DIGEST");
        assert_eq!(trailer.1.len(), 64);
        assert!(trailer.1.bytes().all(|byte| byte.is_ascii_hexdigit()));
        assert!(overlay.iter().map(|(k, v)| (k.as_str(), v.as_str())).eq(direct[5..].iter().copied()));
        let verified = RequestEnv::verify(kind, resident.clone(), &subset).map_err(std::io::Error::other)?;
        assert!(matches!(verified, RequestEnv::Guest(_)));
        let env = bstd::env::Env::from_vars(verified.into_vars());
        let expected = direct.into_iter().chain([(RESIDENT, DAEMONIZED_MARKER_VALUE)]).collect::<BTreeSet<_>>();
        assert_eq!(env.each().count(), expected.len());
        assert_eq!(env.each().collect::<BTreeSet<_>>(), expected);
    }
    Ok(())
}

#[test]
fn any_guest_input_difference_or_invalid_native_entry_refuses_residency() -> std::io::Result<()> {
    use std::ffi::OsString;
    use std::os::unix::ffi::OsStringExt;

    let kind = EnvKind::Guest;
    let app = native([("APP_MODE", "production")]);
    let subset = wire(kind, app.clone())?;
    for other in [
        vec![],
        native([("APP_MODE", "dev")]).to_vec(),
        native([("APP_MODE", "production"), ("NEW", "")]).to_vec(),
    ] {
        assert!(matches!(RequestEnv::verify(kind, other.clone(), &subset), Err(Refused)));
        assert!(matches!(RequestEnv::verify(kind, app.clone(), &wire(kind, other)?), Err(Refused)));
    }
    let empty = wire(kind, [])?;
    for invalid in [
        vec![(OsString::from_vec(vec![255]), "value".into())],
        vec![("APP_MODE".into(), OsString::from_vec(vec![255]))],
        native([("APP\0MODE", "production")]).to_vec(),
        native([("APP_MODE", "prod\0uction")]).to_vec(),
        native([("APP_MODE", "production"), ("APP_MODE", "production")]).to_vec(),
        vec![("APP_MODE".into(), "x".repeat(super::protocol::MAX_FRAME_BYTES).into())],
    ] {
        assert!(wire(kind, invalid.clone()).is_err());
        assert!(matches!(RequestEnv::verify(kind, invalid, &empty), Err(Refused)));
    }
    Ok(())
}

#[test]
fn trailer_and_digest_domain_both_bind_the_environment_kind() -> std::io::Result<()> {
    for (kind, other) in [(EnvKind::Compiler, EnvKind::Guest), (EnvKind::Guest, EnvKind::Compiler)] {
        let entries = native([("PATH", "/bin")]);
        let expected = wire(kind, entries.clone())?;
        let mut replay = wire(other, entries.clone())?;
        assert!(matches!(RequestEnv::verify(kind, entries.clone(), &[]), Err(Refused)));
        assert_ne!(expected[0].0, replay[0].0);
        assert!(matches!(RequestEnv::verify(kind, entries.clone(), &replay), Err(Refused)));
        replay[0].0.clone_from(&expected[0].0);
        assert!(matches!(RequestEnv::verify(kind, entries, &replay), Err(Refused)));
    }
    Ok(())
}

#[test]
fn wire_entry_limit_does_not_truncate_the_guest_snapshot() -> std::io::Result<()> {
    let entries = || (0..=super::protocol::MAX_ENV_ENTRIES).map(|i| (format!("APP_{i}").into(), "value".into()));
    let subset = wire(EnvKind::Guest, entries())?;
    assert_eq!(subset.len(), 1);
    let verified = RequestEnv::verify(EnvKind::Guest, entries(), &subset).map_err(std::io::Error::other)?;
    let env = bstd::env::Env::from_vars(verified.into_vars());
    assert_eq!(env.each().filter(|(key, _)| key.starts_with("APP_")).count(), super::protocol::MAX_ENV_ENTRIES + 1);
    Ok(())
}

#[test]
fn dropped_events_force_a_sweep_even_after_the_queue_is_drained() {
    let root = Path::new("/workspace");
    let mut set = DirtyWatchSet::default();
    assert!(matches!(set.take_dirty(root), DirtySnapshot::FullRescan { reason: RescanReason::UnregisteredRoot, .. }));
    set.register_root(root.into()).expect("root");
    set.apply_event(WatchEvent::PathModified(root.join("known")));
    set.apply_event(WatchEvent::QueueOverflow { root: Some(root.into()) });
    set.apply_event(WatchEvent::PathModified(root.join("later")));
    for _ in 0..2 {
        assert!(matches!(set.take_dirty(root), DirtySnapshot::FullRescan { reason: RescanReason::QueueOverflow, .. }));
    }
}

#[test]
fn dirty_batch_needs_the_persisted_answers_exact_starting_cursor() {
    use crate::journal_sweep::{Stored, Where};
    use bstd::fs::Cursor;
    let frame = bstd::mem::Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("cursor frame");
    let cursor = |event| Cursor::FsEvents { event, volume: [8; 16] };
    let mut bytes = blaze_own::Vec::new_in(&frame);
    Stored::encode_units(core::iter::once((Where::Checkout.byte(), "", cursor(10))), None, &mut bytes);
    let stored = Stored::of(bytes.as_slice()).expect("stored place");
    let mut batch = super::watch::Batch {
        root: "/workspace".into(),
        dirty: DirtySnapshot::Dirty { epoch: 2, paths: BTreeSet::from([PathBuf::from("src/lib.rs")]) },
        cursors: (cursor(10), cursor(12)),
    };
    assert!(batch.covers(stored));
    assert!(!batch.covers(Stored::NONE));
    let mut duplicate = blaze_own::Vec::new_in(&frame);
    Stored::encode_units([9, 10].into_iter().map(|event| (Where::Checkout.byte(), "", cursor(event))), None, &mut duplicate);
    assert!(!batch.covers(Stored::of(duplicate.as_slice()).expect("two checkout places")));
    batch.cursors = (Cursor::None, cursor(12));
    assert!(!batch.covers(stored));
    batch.cursors = (cursor(10), Cursor::FsEvents { event: 12, volume: [9; 16] });
    assert!(!batch.covers(stored));
    batch.cursors = (cursor(11), cursor(12));
    assert!(!batch.covers(stored));
    batch.cursors = (cursor(10), cursor(9));
    assert!(!batch.covers(stored));
    batch.cursors = (cursor(10), cursor(12));
    batch.dirty = DirtySnapshot::FullRescan { epoch: 3, reason: RescanReason::QueueOverflow };
    assert!(!batch.covers(stored));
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
    use std::os::unix::fs::{DirBuilderExt, PermissionsExt};
    use std::os::unix::net::{UnixListener, UnixStream};
    use std::thread;
    use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

    use super::{ClientMsg, DirtySnapshot, DirtyWatchSet, Frame, OutputStream, PROTOCOL_VERSION, Path, ProtocolError, RescanReason, ServerMsg};
    use super::super::watch::OsWatcher;
    use super::super::protocol::send_stdio;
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
    fn client_eof_cancels_a_silent_request_context() -> io::Result<()> {
        let (socket, client) = UnixStream::pair()?;
        let child = bstd::test::native("/tmp".as_ref()).expect("native request world");
        let out = child.need_out().expect("request stdout");
        let err = child.need_err().expect("request stderr");
        let mut observed = false;
        let result = server::Output::during(&socket, bstd::procs::CancelToken::NONE, |output| {
            let token = output.token();
            let code = super::super::run_request(child, &out, &err, &token, |cx, _| {
                assert!(!cx.cancelled());
                client.shutdown(std::net::Shutdown::Write)?;
                let start = Instant::now();
                while !cx.cancelled() && start.elapsed() < WAIT {
                    thread::sleep(Duration::from_millis(1));
                }
                observed = cx.cancelled() && token.is_cancelled();
                Ok(bstd::entry::Status::OK)
            });
            ServerMsg::Exit { code: i32::from(code) }
        });
        assert!(observed);
        assert_eq!(result.expect_err("reply to cancelled client").kind(), io::ErrorKind::ConnectionAborted);
        Ok(())
    }

    #[test]
    fn slow_reader_receives_every_chunk_and_exit() -> io::Result<()> {
        let (socket, client) = UnixStream::pair()?;
        let data: Vec<u8> = (0..2 * 1024 * 1024).map(|i| u8::try_from(i % 251).unwrap()).collect();
        thread::scope(|scope| {
            let expected = &data;
            let reader = scope.spawn(move || -> io::Result<()> {
                for (index, chunk) in expected.chunks(32 * 1024).enumerate() {
                    assert_eq!(receive(&client, WAIT)?, Frame::Server(ServerMsg::StreamChunk {
                        stream: OutputStream::Stdout, data: chunk.to_vec(),
                    }));
                    if index == 0 {
                        // The writer has started. Let its socket fill and
                        // stay full beyond the old 500 ms frame deadline.
                        thread::sleep(Duration::from_millis(650));
                    }
                }
                assert_eq!(receive(&client, WAIT)?, Frame::Server(ServerMsg::Exit { code: 17 }));
                Ok(())
            });
            let result = server::Output::during(&socket, bstd::procs::CancelToken::NONE, |output| {
                output.write(OutputStream::Stdout, &data, None).expect("complete output");
                ServerMsg::Exit { code: 17 }
            });
            drop(socket);
            reader.join().expect("slow reader")?;
            result
        })
    }

    #[test]
    fn disconnect_stops_backpressured_writer() -> io::Result<()> {
        let (socket, client) = UnixStream::pair()?;
        thread::scope(|scope| {
            let reader = scope.spawn(move || -> io::Result<()> {
                assert!(matches!(receive(&client, WAIT)?, Frame::Server(ServerMsg::StreamChunk { .. })));
                drop(client);
                Ok(())
            });
            let result = server::Output::during(&socket, bstd::procs::CancelToken::NONE, |output| {
                let data = vec![7; 2 * 1024 * 1024];
                assert!(output.write(OutputStream::Stderr, &data, None).is_err());
                assert!(output.token().is_cancelled());
                ServerMsg::Exit { code: 0 }
            });
            assert!(result.is_err());
            reader.join().expect("disconnecting reader")
        })
    }

    #[test]
    fn queued_output_and_exit_survive_peer_close() -> io::Result<()> {
        let (mut server, mut client) = UnixStream::pair()?;
        let chunk = Frame::Server(ServerMsg::StreamChunk { stream: OutputStream::Stderr, data: b"failed".to_vec() });
        let exit = Frame::Server(ServerMsg::Exit { code: 37 });
        send(&mut server, &chunk)?;
        send(&mut server, &exit)?;
        // Force the daemon to close before the client starts reading either frame.
        drop(server);

        assert_eq!(receive(&mut client, WAIT)?, chunk);
        assert_eq!(receive(&mut client, WAIT)?, exit);
        let error = receive(&mut client, WAIT).expect_err("frame after peer close");
        assert_eq!(error.get_ref().and_then(|e| e.downcast_ref::<ProtocolError>()), Some(&ProtocolError::UnexpectedEof));
        Ok(())
    }

    #[test]
    fn repeated_remote_runs_keep_the_callers_cwd_without_workspace_watches() -> io::Result<()> {
        use super::super::{EnvKind, REFUSED, Route, Target, route};
        use super::{native, wire};

        with_socket("remote", |endpoint| {
            let cwd = endpoint.store.join("caller");
            fs::create_dir(&cwd)?;
            fs::write(cwd.join("hello.rs"), b"println")?;
            let path = cwd.to_str().expect("ASCII test root");
            let argv = ["/bin/blaze", "run", "github:BurntSushi/ripgrep", "--grant", "fs-read=.", "--", "println", "hello.rs"]
                .map(String::from);
            let selected = route(&argv[1..])?.expect("remote run");
            assert_eq!(selected, Route { target: Target::Remote, env_kind: EnvKind::Guest });
            thread::scope(|scope| {
                let daemon = scope.spawn(|| server::serve(blaze_core::testing::os(), bstd::procs::CancelToken::NONE, endpoint, WAIT, |request, _, _| {
                    assert_eq!(request.argv, argv);
                    assert_eq!(request.cwd, cwd);
                    assert!(request.coverage.is_none());
                    let env = bstd::env::Env::from_vars(request.verify_env(native([
                        ("APP_MODE", "production"), ("DATABASE_URL", "postgres://private"), ("PWD", "/resident"),
                    ]))?);
                    assert!(env.each().any(|pair| pair == ("APP_MODE", "production")));
                    assert!(env.each().any(|pair| pair == ("DATABASE_URL", "postgres://private")));
                    assert!(env.each().any(|pair| pair == ("PWD", path)));
                    let args = bstd::args::Args::from_list(bstd::args::ArgList::given(request.argv));
                    let flags = crate::flags(&args).expect("request flags");
                    assert_eq!(flags.program, ["println", "hello.rs"]);
                    let wire = crate::program::encode_grants_wire(&flags, true, blaze_own::testing::heap().alloc())
                        .expect("encode request grants").expect("remote grant wire");
                    assert_eq!(wire.0.as_str(), "1:fs-read=.");
                    assert_eq!(fs::read(request.cwd.join(flags.program[1]))?.as_slice(), b"println");
                    Ok(0)
                }));
                for mode in ["production", "debug", "production"] {
                    let env_subset = wire(selected.env_kind, native([
                        ("PWD", path), ("DATABASE_URL", "postgres://private"), ("APP_MODE", mode),
                    ]))?;
                    let mut run = ready(endpoint)?;
                    send(&mut run, &Frame::Client(ClientMsg::RunRequest {
                        cwd: path.into(), argv: argv.clone().into(), env_subset, tty_cols: None, color: false,
                    }))?;
                    send_stdio(&run)?;
                    let expected = if mode == "debug" {
                        ServerMsg::Error { message: REFUSED.into() }
                    } else {
                        ServerMsg::Exit { code: 0 }
                    };
                    assert_eq!(receive(&mut run, WAIT)?, Frame::Server(expected));
                }
                let mut status = client::connect(endpoint)?;
                send(&mut status, &Frame::Client(ClientMsg::Status))?;
                let Frame::Server(ServerMsg::StatusReply(info)) = receive(&mut status, WAIT)?
                else { panic!("expected daemon status") };
                assert_eq!(info.requests_served, 2);
                assert_eq!(info.watched_roots, 0);
                let mut stop = client::connect(endpoint)?;
                send(&mut stop, &Frame::Client(ClientMsg::Shutdown))?;
                assert_eq!(receive(&mut stop, WAIT)?, Frame::Server(ServerMsg::ShutdownAck));
                daemon.join().expect("daemon thread")
            })
        })
    }

    #[test]
    fn stale_socket_handshake_status_streams_and_shutdown() -> io::Result<()> {
        with_socket("run", |endpoint| {
            drop(UnixListener::bind(&endpoint.socket)?);
            // Simulate a crash between bind and chmod.
            fs::set_permissions(&endpoint.socket, fs::Permissions::from_mode(0o755))?;
            thread::scope(|scope| {
                let daemon = scope.spawn(|| server::serve(blaze_core::testing::os(), bstd::procs::CancelToken::NONE, endpoint, WAIT, |request, output, _descriptors| {
                    let coverage = request.coverage.as_ref().expect("workspace watch");
                    let batch = coverage.lock().expect("watch").take(&request.cwd);
                    assert!(matches!(batch.dirty, DirtySnapshot::FullRescan { .. }));
                    output.write(OutputStream::Stdout, b"out", None)?;
                    output.write(OutputStream::Stderr, b"err", None)?;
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

                let busy = server::serve(blaze_core::testing::os(), bstd::procs::CancelToken::NONE, endpoint, WAIT, |_, _, _| panic!("second server accepted work"))
                    .expect_err("second server replaced a live listener");
                assert_eq!(busy.kind(), io::ErrorKind::AddrInUse);

                let wrong = Endpoint {
                    socket: endpoint.socket.clone(), store: endpoint.store.clone(),
                    build_id: "other".into(), store_id: endpoint.store_id.clone(),
                };
                let error = client::connect(&wrong).expect_err("mismatched build connected");
                assert_eq!(error.get_ref().and_then(|e| e.downcast_ref::<ProtocolError>()), Some(&ProtocolError::HandshakeMismatch));

                let workspace = endpoint.store.join("workspace");
                // A vanished cwd refuses the command before execution. The
                // client must still receive the refusal after sending rights.
                let mut refused = client::connect(endpoint)?;
                send(&mut refused, &Frame::Client(ClientMsg::RunRequest {
                    cwd: workspace.to_str().expect("ASCII test root").into(),
                    argv: vec!["blaze".into(), "check".into()], env_subset: Vec::new(), tty_cols: None, color: false,
                }))?;
                send_stdio(&refused)?;
                assert_eq!(receive(&mut refused, WAIT)?, Frame::Server(ServerMsg::Error { message: super::super::REFUSED.into() }));
                drop(refused);

                fs::create_dir(&workspace)?;
                let mut run = client::connect(endpoint)?;
                send(&mut run, &Frame::Client(ClientMsg::RunRequest {
                    cwd: workspace.to_str().expect("ASCII test root").into(),
                    argv: vec!["blaze".into(), "check".into()], env_subset: Vec::new(), tty_cols: None, color: false,
                }))?;
                send_stdio(&run)?;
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
    fn client_checks_every_identity_even_on_an_acknowledgement() -> io::Result<()> {
        with_socket("ack", |endpoint| {
            let listener = UnixListener::bind(&endpoint.socket)?;
            secure_socket(&endpoint.socket)?;
            listener.set_nonblocking(true)?;
            for (protocol_version, build_id, store_id) in [
                (PROTOCOL_VERSION.wrapping_add(1), "build", "store"),
                (PROTOCOL_VERSION, "old", "store"),
                (PROTOCOL_VERSION, "build", "other"),
            ] {
                thread::scope(|scope| -> io::Result<()> {
                    let client = scope.spawn(|| client::connect(endpoint));
                    let start = Instant::now();
                    let mut peer = loop {
                        match listener.accept() {
                            Ok((peer, _)) => break peer,
                            Err(error) if error.kind() == io::ErrorKind::WouldBlock && start.elapsed() < WAIT =>
                                thread::sleep(Duration::from_millis(1)),
                            Err(error) => return Err(error),
                        }
                    };
                    assert_eq!(receive(&mut peer, WAIT)?, Frame::Client(super::hello()));
                    send(&mut peer, &Frame::Server(ServerMsg::HelloAck {
                        protocol_version, build_id: build_id.into(), store_id: store_id.into(), pid: std::process::id(),
                    }))?;
                    let error = client.join().expect("client thread").expect_err("accepted incompatible daemon");
                    assert_eq!(error.get_ref().and_then(|e| e.downcast_ref::<ProtocolError>()), Some(&ProtocolError::HandshakeMismatch));
                    Ok(())
                })?;
            }
            drop(listener);
            fs::remove_file(&endpoint.socket)
        })
    }

    #[test]
    fn automatic_start_retires_a_rejected_build_before_submitting_work() -> io::Result<()> {
        with_socket("upgrade", |endpoint| {
            let mut old = endpoint.clone();
            old.build_id = "superseded".into();
            let workspace = endpoint.store.join("workspace");
            fs::create_dir(&workspace)?;
            thread::scope(|scope| {
                let stale = scope.spawn(|| server::serve(blaze_core::testing::os(), bstd::procs::CancelToken::NONE, &old, WAIT, |_, _, _| panic!("old image executed a command")));
                let mut probe = ready(&old)?;
                send(&mut probe, &Frame::Client(ClientMsg::Status))?;
                assert!(matches!(receive(&mut probe, WAIT)?, Frame::Server(ServerMsg::StatusReply(_))));
                drop(probe);

                // Replace only process creation. Both daemons bind the same name,
                // verify real peers, and answer the production protocol.
                let (launch, start) = std::sync::mpsc::sync_channel(1);
                let replacement = scope.spawn(move || {
                    start.recv_timeout(WAIT).map_err(io::Error::other)?;
                    server::serve(blaze_core::testing::os(), bstd::procs::CancelToken::NONE, endpoint, WAIT, |_, _, _| Ok(43))
                });
                let mut run = client::daemon_start_with(endpoint, WAIT, move |target, _idle, _began| {
                    assert!(!target.socket.try_exists()?);
                    launch.send(()).map_err(io::Error::other)?;
                    ready(target)
                })?;
                stale.join().expect("old image")?;
                send(&mut run, &Frame::Client(ClientMsg::RunRequest {
                    cwd: workspace.to_str().expect("ASCII test root").into(),
                    argv: vec!["blaze".into(), "check".into()], env_subset: Vec::new(), tty_cols: None, color: false,
                }))?;
                send_stdio(&run)?;
                assert_eq!(receive(&mut run, WAIT)?, Frame::Server(ServerMsg::Exit { code: 43 }));
                let mut stop = client::connect(endpoint)?;
                send(&mut stop, &Frame::Client(ClientMsg::Shutdown))?;
                assert_eq!(receive(&mut stop, WAIT)?, Frame::Server(ServerMsg::ShutdownAck));
                replacement.join().expect("replacement image")
            })
        })
    }

    #[test]
    fn live_listener_without_a_lock_is_never_reclaimed() -> io::Result<()> {
        with_socket("live", |endpoint| {
            let listener = UnixListener::bind(&endpoint.socket)?;
            fs::set_permissions(&endpoint.socket, fs::Permissions::from_mode(0o600))?;
            let error = server::serve(blaze_core::testing::os(), bstd::procs::CancelToken::NONE, endpoint, WAIT, |_, _, _| panic!("unexpected dispatch"))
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
            assert!(server::serve(blaze_core::testing::os(), bstd::procs::CancelToken::NONE, endpoint, WAIT, |_, _, _| panic!("unexpected dispatch")).is_err());
            assert_eq!(fs::read(&endpoint.socket)?, b"keep");
            fs::remove_file(&endpoint.socket)?;
            thread::scope(|scope| {
                let daemon = scope.spawn(|| server::serve(blaze_core::testing::os(), bstd::procs::CancelToken::NONE, endpoint, WAIT, |_, _, _| panic!("unexpected dispatch")));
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
            let mut set = DirtyWatchSet::default();
            let mut watcher = OsWatcher::new(blaze_core::testing::os());
            watcher.register(&mut set, root)?;
            let DirtySnapshot::FullRescan { epoch, reason: RescanReason::WatcherError(_) } = set.take_dirty(root)
            else { panic!("missing root claimed coverage") };
            fs::create_dir(root)?;
            watcher.register(&mut set, root)?;
            assert_eq!(set.take_dirty(root), DirtySnapshot::Clean { epoch });
            let (before, now) = watcher.checkpoint(root);
            assert_eq!(before, bstd::fs::Cursor::None);
            assert_ne!(now, bstd::fs::Cursor::None);
            // Keep the old inode alive so the filesystem cannot reuse it.
            fs::rename(root, endpoint.store.join("old"))?;
            fs::create_dir(root)?;
            watcher.poll_root(&mut set, root);
            assert!(matches!(set.take_dirty(root), DirtySnapshot::FullRescan {
                reason: RescanReason::CoverageLost, ..
            }));
            assert_eq!(watcher.checkpoint(root), (bstd::fs::Cursor::None, bstd::fs::Cursor::None));
            Ok(())
        })
    }

    #[test]
    fn idle_server_unlinks_socket() -> io::Result<()> {
        with_socket("idle", |endpoint| {
            let idle = Duration::from_millis(75);
            let start = Instant::now();
            server::serve(blaze_core::testing::os(), bstd::procs::CancelToken::NONE, endpoint, idle, |_, _, _| panic!("unexpected dispatch"))?;
            assert!(start.elapsed() >= idle);
            Ok(())
        })
    }
}
