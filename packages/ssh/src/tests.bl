use blaze_own::testing::{Counting, FailAt, heap};
use blaze_own::{Alloc, AllocFailure, Erased, FixedString};
use blaze_sim::{Config, check};

use crate::{
    ConfigLimits, ConfigLoader, FrameCodec, FrameError, FrameLimits, List, LoadStep, Message,
    RemoteCompletion, RemoteGitSummary, Text, glob_match, parse_config, parse_known_hosts,
};

#[track_caller]
fn allocated<T>(result: Result<T, AllocFailure>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("SSH fixture allocation failed: {error}"),
    }
}

#[test]
fn parse_openssh_config_first_match_wins_wildcards_and_includes() {
    let alloc = heap().alloc();
    let root = r#"
# Main SSH config
Include conf.d/*.conf

Host prod-api prod-db
    User deploy
    Port 2222
    IdentityFile ~/.ssh/id_ed25519_prod

Host prod-*
    HostName %h.internal.example.com
    ProxyJump bastion
    User fallback_user

Host * !bastion
    ForwardAgent yes
    Port 22
"#;
    let inc = r#"
Host bastion
    HostName 10.0.0.1
    User ops
    Port 2200
"#;

    let mut loader = ConfigLoader::new(root, ConfigLimits::SHIPPED, alloc);
    let cfg = loop {
        match loader.poll() {
            LoadStep::NeedInclude(pat) => {
                assert_eq!(pat.as_str(), "conf.d/*.conf");
                loader.feed_files(&[inc], 2);
            }
            LoadStep::Done(c) => break c,
        }
    };

    let prod = with alloc = alloc { allocated(cfg.resolve("prod-api")) };
    assert_eq!(prod.user.as_ref().map(|s| s.as_str()), Some("deploy"));
    assert_eq!(prod.port, Some(2222));
    assert_eq!(
        prod.hostname.as_ref().map(|s| s.as_str()),
        Some("prod-api.internal.example.com")
    );
    assert_eq!(prod.proxy_jump.as_ref().map(|s| s.as_str()), Some("bastion"));
    assert_eq!(prod.forward_agent, Some(true));

    let bastion = with alloc = alloc { allocated(cfg.resolve("bastion")) };
    assert_eq!(bastion.hostname.as_ref().map(|s| s.as_str()), Some("10.0.0.1"));
    assert_eq!(bastion.port, Some(2200));
    assert_eq!(bastion.forward_agent, None); // negated by `!bastion`

    let hosts = cfg.list_hosts(32, alloc);
    let names = hosts.iter().map(|h| h.alias.as_str());
    assert!(names.eq(["prod-api", "prod-db", "bastion"]));
    assert!(glob_match("prod-*", "prod-api"));
    assert!(!glob_match("prod-*", "staging-api"));
}

#[test]
fn host_globs_and_match_boundaries() {
    assert!(glob_match("**Api-?*.EXAMPLE", "api-a.example"));
    assert!(!glob_match("**Api-?*.EXAMPLE", "api-.example"));
    assert!(glob_match("caf?", "café"));
    assert!(!glob_match("caf??", "café"));
    assert!(glob_match("*-?", "café-β"));
    let alloc = heap().alloc();
    let cfg = parse_config(
        "Host api\n Port 0\nMatch user other\n User hidden\nHost db\n User deploy\n",
        ConfigLimits::SHIPPED,
        alloc,
    );
    let api = with alloc = alloc { allocated(cfg.resolve("api")) };
    assert_eq!(api.port, None);
    assert!(api.user.is_none());
    let db = with alloc = alloc { allocated(cfg.resolve("db")) };
    assert_eq!(db.user.as_ref().map(|s| s.as_str()), Some("deploy"));
}

#[test]
fn proxy_jump_and_command_share_first_match_precedence() {
    let alloc = heap().alloc();
    let cfg = parse_config(
        "Host jump\n ProxyJump relay\n ProxyCommand ignored\n\
         Host command\n ProxyCommand nc %h %p\nHost *\n ProxyJump fallback\n",
        ConfigLimits::SHIPPED,
        alloc,
    );
    let jump = with alloc = alloc { allocated(cfg.resolve("jump")) };
    assert_eq!(jump.proxy_jump.as_ref().map(|s| s.as_str()), Some("relay"));
    assert!(jump.proxy_command.is_none());
    let command = with alloc = alloc { allocated(cfg.resolve("command")) };
    assert_eq!(command.proxy_command.as_ref().map(|s| s.as_str()), Some("nc %h %p"));
    assert!(command.proxy_jump.is_none());
}

#[test]
fn include_depth_and_request_are_owned_by_the_loader() {
    let alloc = heap().alloc();
    let limits = ConfigLimits { max_include_depth: 1, ..ConfigLimits::SHIPPED };
    let mut loader = ConfigLoader::new("Include child\nInclude ../outside", limits, alloc);
    loader.feed_files(&["Host unsolicited"], 0);
    for _ in 0..2 {
        let LoadStep::NeedInclude(path) = loader.poll() else { panic!("missing request") };
        assert_eq!(path.as_str(), "child");
    }
    loader.feed_files(&["Include grandchild\nHost accepted"], 0);
    let LoadStep::Done(cfg) = loader.poll() else { panic!("unexpected nested request") };
    let hosts = cfg.list_hosts(8, alloc);
    assert_eq!(hosts.len(), 1);
    assert_eq!(hosts.as_slice().first().map(|h| h.alias.as_str()), Some("accepted"));
}

#[test]
fn includes_skip_oversized_files_without_applying_a_prefix() {
    let alloc = heap().alloc();
    let limits = ConfigLimits { max_file_bytes: 16, ..ConfigLimits::SHIPPED };
    let mut loader = ConfigLoader::new("Include parts/*", limits, alloc);
    let LoadStep::NeedInclude(path) = loader.poll() else { panic!("missing request") };
    assert_eq!(path.as_str(), "parts/*");
    loader.feed_files(&["Host bad\n User deploy", "Host ok"], 2);
    let LoadStep::Done(cfg) = loader.poll() else { panic!("unexpected request") };
    let hosts = cfg.list_hosts(8, alloc);
    assert_eq!(hosts.len(), 1);
    assert_eq!(hosts.as_slice().first().map(|h| h.alias.as_str()), Some("ok"));
}

#[test]
fn conditional_includes_are_never_loaded_globally() {
    let alloc = heap().alloc();
    let mut loader = ConfigLoader::new(
        "Host api\n Include api.conf\nMatch user ops\n Include ops.conf\n",
        ConfigLimits::SHIPPED,
        alloc,
    );
    let LoadStep::Done(cfg) = loader.poll() else { panic!("conditional include requested") };
    assert!(cfg.includes.is_empty());
}

#[test]
fn user_and_hostname_require_one_word() {
    let alloc = heap().alloc();
    let cfg = parse_config(
        "Host api\n User ops extra\n HostName api.example extra\n Port 2222\n",
        ConfigLimits::SHIPPED,
        alloc,
    );
    let api = with alloc = alloc { allocated(cfg.resolve("api")) };
    assert!(api.user.is_none());
    assert!(api.hostname.is_none());
    assert_eq!(api.port, Some(2222));
}

#[test]
fn bounded_includes_preserve_order_and_release_unread_paths() {
    let counting = Counting::new(heap().alloc());
    let erased = Erased::new(&counting);
    {
        let alloc = erased.handle();
        let limits = ConfigLimits { max_blocks: 2, ..ConfigLimits::SHIPPED };
        let mut loader = ConfigLoader::new("Include first second", limits, alloc);
        let LoadStep::NeedInclude(path) = loader.poll() else { panic!("missing include") };
        assert_eq!(path.as_str(), "second");
        loader.feed_files(&["Include child1 child2\nHost a\nHost b\nHost c"], 2);
        let LoadStep::NeedInclude(path) = loader.poll() else { panic!("missing nested include") };
        assert_eq!(path.as_str(), "child2");
        // Abandon this loader while the root and nested paths are both pending.
    }
    counting.assert_empty();
}

#[test]
fn parse_known_hosts_skips_hashed_and_extracts_ports() {
    let alloc = heap().alloc();
    let raw = "\
# comment
|1|hashed== ssh-ed25519 AAAAC3NzaC1lZDI1NTE5AAAAIAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA
github.com,140.82.121.3 ssh-ed25519 AAAAC3NzaC1lZDI1NTE5AAAAIAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA
[blaze-vm.local]:2222 ssh-ed25519 AAAAC3NzaC1lZDI1NTE5AAAAIAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA
@revoked old.example.com ssh-ed25519 AAAAC3NzaC1lZDI1NTE5AAAAIAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA
@cert-authority ca.example.com ssh-ed25519 AAAAC3NzaC1lZDI1NTE5AAAAIAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA
";
    let hosts = parse_known_hosts(raw, 32, alloc);
    assert_eq!(hosts.len(), 3);
    assert_eq!(hosts.as_slice().first().map(|h| h.host.as_str()), Some("github.com"));
    assert_eq!(hosts.as_slice().first().map(|h| h.port), Some(None));
    assert_eq!(hosts.as_slice().get(2).map(|h| h.host.as_str()), Some("blaze-vm.local"));
    assert_eq!(hosts.as_slice().get(2).map(|h| h.port), Some(Some(2222)));
}

#[test]
fn known_hosts_excludes_invalid_ports_and_hashes_in_lists() {
    let raw = "\
[bad]:abc ssh-ed25519 AAAAC3NzaC1lZDI1NTE5AAAAIAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA
[zero]:0 ssh-ed25519 AAAAC3NzaC1lZDI1NTE5AAAAIAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA
[overflow]:65536 ssh-ed25519 AAAAC3NzaC1lZDI1NTE5AAAAIAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA
mixed,|1|salt|hash ssh-ed25519 AAAAC3NzaC1lZDI1NTE5AAAAIAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA
excluded,!excluded ssh-ed25519 AAAAC3NzaC1lZDI1NTE5AAAAIAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA
*.example,api? ssh-ed25519 AAAAC3NzaC1lZDI1NTE5AAAAIAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA
mismatch ssh-rsa AAAAC3NzaC1lZDI1NTE5AAAAIAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA
malformed ssh-ed25519 AAAAC3NzaC1lZDI1NTE5AAAAIAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA!
short ssh-ed25519 AAAA
example,example ssh-ed25519 AAAAC3NzaC1lZDI1NTE5AAAAIAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA
";
    let hosts = parse_known_hosts(raw, 32, heap().alloc());
    assert_eq!(hosts.len(), 1);
    assert_eq!(hosts.as_slice().first().map(|h| h.host.as_str()), Some("example"));
}

#[test]
fn bsh1_rejects_invalid_headers_and_trailing_payload() {
    with alloc = heap().alloc() {
        let mut bad_magic = FrameCodec::new(FrameLimits::SHIPPED);
        bad_magic.push_bytes(b"BSH2\0\0\0\0\x0b");
        assert_eq!(bad_magic.next_message(), Err(FrameError::BadMagic));

        let mut oversized = FrameCodec::new(FrameLimits { max_payload_bytes: 8 });
        oversized.push_bytes(b"BSH1\x09\0\0\0");
        assert_eq!(
            oversized.next_message(),
            Err(FrameError::PayloadTooLarge { len: 9, max: 8 })
        );

        let mut trailing = FrameCodec::new(FrameLimits::SHIPPED);
        trailing.push_bytes(b"BSH1\x09\0\0\0\x0b");
        trailing.push_bytes(&1_u64.to_le_bytes());
        trailing.push_bytes(&[0]);
        assert!(trailing.next_message().is_err());
    };
}

#[test]
fn bsh1_requires_version_one_canonical_flags_and_utf8_cursor_boundaries() {
    with alloc = heap().alloc() {
        let mut hello = FrameCodec::new(FrameLimits::SHIPPED);
        hello.push_bytes(b"BSH1\x07\0\0\0\x01\x02\0\x01\0\0\0a");
        assert!(hello.next_message().is_err());

        let mut output = FrameCodec::new(FrameLimits::SHIPPED);
        output.push_bytes(b"BSH1\x0e\0\0\0\x04");
        output.push_bytes(&1_u64.to_le_bytes());
        output.push_bytes(b"\x02\x01\0\0\0a");
        assert!(output.next_message().is_err());

        let mut request = FrameCodec::new(FrameLimits::SHIPPED);
        request.push_bytes(b"BSH1\x12\0\0\0\x07");
        request.push_bytes(&1_u64.to_le_bytes());
        request.push_bytes(b"\x02\0\0\0\xc3\xa9\x01\0\0\0");
        assert_eq!(request.next_message(), Err(FrameError::InvalidCursor(1)));
    };
}

#[test]
fn refused_ssh_allocations_release_owned_text() {
    let failing = FailAt::at(Counting::new(heap().alloc()), 0);
    let erased = Erased::new(&failing);
    let alloc = erased.handle();
    with alloc = alloc {
        assert!(matches!(Text::try_from_str("client"), Err(AllocFailure::Refused { .. })));
        let text = allocated(Text::try_from_str("host"));
        let mut entries = List::new();
        failing.fail_at(failing.seen());
        assert!(matches!(entries.try_push(text), Err(AllocFailure::Refused { .. })));
        assert!(entries.is_empty());
        let cfg = parse_config("Host api\n User deploy", ConfigLimits::SHIPPED, alloc);
        failing.fail_at(failing.seen());
        assert!(matches!(cfg.resolve("api"), Err(AllocFailure::Refused { .. })));
    };
    failing.inner().assert_empty();
}

#[test]
fn bsh1_invalid_outbound_messages_leave_existing_bytes_unchanged() {
    with alloc = heap().alloc() {
        let mut wire = List::new();
        wire.data_mut().extend_from_slice(b"prefix");
        let client_id = allocated(Text::try_from_str("client"));
        let hello = Message::Hello { version: 2, client_id };
        assert_eq!(FrameCodec::encode(&hello, wire.data_mut()), Err(FrameError::BadMagic));
        assert_eq!(wire.as_slice(), b"prefix");

        let line = allocated(Text::try_from_str("é"));
        let request = Message::CompleteReq { req_id: 1, line, cursor: 1 };
        assert_eq!(FrameCodec::encode(&request, wire.data_mut()), Err(FrameError::InvalidCursor(1)));
        assert_eq!(wire.as_slice(), b"prefix");
    };
}

#[test]
fn bsh1_rejects_unknown_tags_invalid_utf8_and_impossible_lengths() {
    with alloc = heap().alloc() {
        let mut unknown = FrameCodec::new(FrameLimits::SHIPPED);
        unknown.push_bytes(b"BSH1\0\0\0\0\xff");
        assert_eq!(unknown.next_message(), Err(FrameError::UnknownTag(255)));

        let mut invalid = FrameCodec::new(FrameLimits::SHIPPED);
        invalid.push_bytes(b"BSH1\x07\0\0\0\x01\x01\0\x01\0\0\0\xff");
        assert!(matches!(invalid.next_message(), Err(FrameError::InvalidUtf8(e)) if e.valid_up_to() == 0));

        let mut truncated = FrameCodec::new(FrameLimits::SHIPPED);
        truncated.push_bytes(b"BSH1\x06\0\0\0\x01\x01\0");
        truncated.push_bytes(&u32::MAX.to_le_bytes());
        assert_eq!(truncated.next_message(), Err(FrameError::Truncated));
    };
}

#[test]
fn bsh1_completion_count_must_not_be_clamped() {
    let mut codec = with alloc = heap().alloc() { FrameCodec::new(FrameLimits::SHIPPED) };
    // 4096 encoded items, each with two empty strings and a false flag.
    codec.push_bytes(b"BSH1");
    codec.push_bytes(&(12_u32 + 4096 * 9).to_le_bytes());
    codec.push_bytes(&[8]);
    codec.push_bytes(&1_u64.to_le_bytes());
    codec.push_bytes(&4097_u32.to_le_bytes());
    codec.push_bytes(&[0; 4096 * 9]);
    assert!(codec.next_message().is_err());
}

#[test]
fn bsh1_drains_valid_prefix_before_header_error() {
    let mut codec = with alloc = heap().alloc() { FrameCodec::new(FrameLimits::SHIPPED) };
    codec.push_bytes(b"BSH1\x08\0\0\0\x0b\x01\0\0\0\0\0\0\0BSH2\0\0\0\0\x0b");
    assert_eq!(codec.next_message(), Ok(Some(Message::Ping { seq: 1 })));
    assert_eq!(codec.next_message(), Err(FrameError::BadMagic));
}

#[test]
fn bsh1_receive_limit_failure_is_sticky() {
    let mut wire = [0_u8; 3 * 17];
    // Each Ping fits individually, but the batch exceeds the receive limit.
    for frame in wire.chunks_exact_mut(17) {
        let Some(header) = frame.get_mut(..9) else { panic!("short fixture") };
        header.copy_from_slice(b"BSH1\x08\0\0\0\x0b");
    }
    let mut codec = with alloc = heap().alloc() {
        FrameCodec::new(FrameLimits { max_payload_bytes: 16 })
    };
    codec.push_bytes(&wire);
    assert_eq!(codec.next_message(), Ok(Some(Message::Ping { seq: 0 })));
    assert_eq!(codec.next_message(), Ok(Some(Message::Ping { seq: 0 })));
    let error = FrameError::PayloadTooLarge { len: wire.len(), max: 50 };
    assert_eq!(codec.next_message(), Err(error));
    let Some(first) = wire.get(..17) else { panic!("short fixture") };
    codec.push_bytes(first);
    assert_eq!(codec.next_message(), Err(error));
}

#[test]
fn bsh1_protocol_round_trips_chunked_stream() {
    let counting = Counting::new(heap().alloc());
    let erased = Erased::new(&counting);
    assert_eq!(with alloc = erased.handle() { round_trip() }, Ok(()));
    counting.assert_empty();
}

fn round_trip() -> Result<(), FrameError> using alloc: Alloc<'_> {
    let mut wire = List::new();

    let m1 = Message::Hello {
        version: 1,
        client_id: Text::try_from_str("blaze-shell").map_err(FrameError::Allocation)?,
    };
    let mut items = List::new();
    items.try_push(RemoteCompletion {
        label: Text::try_from_str("crates/").map_err(FrameError::Allocation)?,
        detail: Text::try_from_str("dir").map_err(FrameError::Allocation)?,
        is_dir: true,
    }).map_err(FrameError::Allocation)?;
    let m2 = Message::CompleteResp { req_id: 7, items };
    let m3 = Message::PromptResp {
        req_id: 9,
        summary: RemoteGitSummary {
            cwd: Text::try_from_str("/srv/app").map_err(FrameError::Allocation)?,
            branch: Text::try_from_str("main").map_err(FrameError::Allocation)?,
            dirty_count: 3,
            stashed: 1,
        },
    };

    FrameCodec::encode(&m1, wire.data_mut())?;
    FrameCodec::encode(&m2, wire.data_mut())?;
    FrameCodec::encode(&m3, wire.data_mut())?;

    let mut codec = FrameCodec::new(FrameLimits::SHIPPED);
    let mut decoded = List::new();
    // Feed 3 bytes at a time to test streaming reassembly.
    for chunk in wire.as_slice().chunks(3) {
        codec.push_bytes(chunk);
        while let Some(msg) = codec.next_message()? {
            decoded.try_push(msg).map_err(FrameError::Allocation)?;
        }
    }
    assert_eq!(decoded.len(), 3);
    assert_eq!(decoded.as_slice().first(), Some(&m1));
    assert_eq!(decoded.as_slice().get(1), Some(&m2));
    assert_eq!(decoded.as_slice().get(2), Some(&m3));
    Ok(())
}

#[test]
fn truncated_completion_releases_finished_and_partial_items() {
    let counting = Counting::new(heap().alloc());
    let erased = Erased::new(&counting);
    with alloc = erased.handle() {
        let mut codec = FrameCodec::new(FrameLimits::SHIPPED);
        // CompleteResp with two items, truncated immediately after the second label.
        codec.push_bytes(b"BSH1\x1c\0\0\0\x08");
        codec.push_bytes(&7_u64.to_le_bytes());
        codec.push_bytes(&2_u32.to_le_bytes());
        codec.push_bytes(b"\x01\0\0\0a\x01\0\0\0b\0\x01\0\0\0c");
        let buffered = counting.live_bytes();
        assert_eq!(codec.next_message(), Err(FrameError::Truncated));
        assert_eq!(counting.live_bytes(), buffered);
    };
    counting.assert_empty();
}

#[test]
fn sim_hostile_ssh_config_and_frames_never_panic() {
    check(Config::cases(120), |tape| {
        let alloc = heap().alloc();
        let mut input = FixedString::<160>::new();
        let len = tape.int_in(0..=input.capacity(), "len");
        let alphabet = b"HostName User Port Include Match * ! ? = \" # \n\t a1.-/%";
        for _ in 0..len {
            let idx = tape.index(alphabet.len(), "ch");
            let Some(&byte) = alphabet.get(idx) else { panic!("invalid tape index") };
            assert!(input.try_push(char::from(byte)).is_ok());
        }
        let s = input.as_str();
        let cfg = parse_config(s, ConfigLimits::SHIPPED, alloc);
        assert!(cfg.list_hosts(16, alloc).len() <= 16);
        assert!(parse_known_hosts(s, 16, alloc).len() <= 16);

        let mut codec = with alloc = alloc {
            FrameCodec::new(FrameLimits { max_payload_bytes: 256 })
        };
        codec.push_bytes(s.as_bytes());
        if let Err(error) = codec.next_message() {
            assert_eq!(codec.next_message(), Err(error));
        }
    });
}

#[test]
fn bsh1_rejects_command_controls_on_both_paths() {
    with alloc = heap().alloc() {
        let command = allocated(Text::try_from_str("echo\tok"));
        let msg = Message::Exec { job_id: 1, command };
        let mut wire = List::new();
        assert_eq!(FrameCodec::encode(&msg, wire.data_mut()), Ok(()));
        let mut codec = FrameCodec::new(FrameLimits::SHIPPED);
        codec.push_bytes(wire.as_slice());
        assert_eq!(codec.next_message(), Ok(Some(msg)));

        for value in ["a\0b", "a\rb", "a\nb", "a\x1bb", "a\x7fb"] {
            let command = allocated(Text::try_from_str(value));
            let msg = Message::Exec { job_id: 1, command };
            let mut wire = List::new();
            assert_eq!(FrameCodec::encode(&msg, wire.data_mut()), Err(FrameError::Truncated));
            assert!(wire.is_empty());

            let mut codec = FrameCodec::new(FrameLimits::SHIPPED);
            codec.push_bytes(b"BSH1\x0f\0\0\0\x03");
            codec.push_bytes(&1_u64.to_le_bytes());
            codec.push_bytes(&3_u32.to_le_bytes());
            codec.push_bytes(value.as_bytes());
            assert_eq!(codec.next_message(), Err(FrameError::Truncated));
        }
    };
}

#[test]
fn bsh1_welcome_validates_host_and_path() {
    with alloc = heap().alloc() {
        for (host, cwd) in [("-a", "/"), ("a ", "/"), ("a\0", "/"), ("ab", "\0")] {
            let mut codec = FrameCodec::new(FrameLimits::SHIPPED);
            codec.push_bytes(b"BSH1\x0d\0\0\0\x02\x01\0\x02\0\0\0");
            codec.push_bytes(host.as_bytes());
            codec.push_bytes(&1_u32.to_le_bytes());
            codec.push_bytes(cwd.as_bytes());
            assert_eq!(codec.next_message(), Err(FrameError::Truncated));
        }
    };
}

#[test]
fn bsh1_debug_redacts_commands_and_preserves_opaque_output() {
    use core::fmt::Write;
    with alloc = heap().alloc() {
        let command = allocated(Text::try_from_str("secret"));
        let msg = Message::Exec { job_id: 3, command };
        let mut formatted = FixedString::<256>::new();
        assert!(write!(&mut formatted, "{msg:?}").is_ok());
        assert!(!formatted.as_str().contains("secret"));

        let mut codec = FrameCodec::new(FrameLimits::SHIPPED);
        codec.push_bytes(b"BSH1\x10\0\0\0\x04");
        codec.push_bytes(&3_u64.to_le_bytes());
        codec.push_bytes(b"\0\x03\0\0\0\0\xff\n");
        let Ok(Some(Message::ExecOutput { chunk, .. })) = codec.next_message() else {
            panic!("missing binary output");
        };
        assert_eq!(chunk.as_slice(), b"\0\xff\n");
        let mut output = FixedString::<64>::new();
        assert!(write!(&mut output, "{chunk:?}").is_ok());
        assert_eq!(output.as_str(), "[redacted]");
    };
}
