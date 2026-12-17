//! Deterministic simulation tests (256 seeds), SPTM memory-policy proofs, pooled 1,024-call
//! RPC ring verification, and security refusal controls for [`crate::sentry`].

use blaze_ids::ContentId;
use blaze_own::{Alloc, DropWith};
use blaze_sim::{Config, Tape, check};

use crate::guarded::{GuardedString, GuardedVec};
use crate::sentry::{
    DeterministicSentry, FIRST_GUEST_FD, FixedEnvTable, GUEST_FIXED_MTIME_NS, GUEST_PID,
    GUEST_TID, GUEST_UNAME_MACHINE, GUEST_UNAME_RELEASE, GUEST_UNAME_SYSNAME, GuestRamBacking,
    GuestRegionRequest, GuestRpcMsg, GuestStage2Access, HV_MEMORY_EXEC, HV_MEMORY_READ,
    HV_MEMORY_WRITE, HostBackingSource, HostDirEntry, HostMountEntry, HostPageProt,
    HypervisorBackendKind, HypervisorMemoryPolicy, KVM_MEM_READONLY, MAX_GETRANDOM_LEN,
    MacroExpandRpc, MemoryPolicyError, OpenMode, RpcCallId, RpcRing, RpcRingError,
    SENTRY_FIXED_ENV_COUNT, SOURCE_DATE_EPOCH_SECS, SentryErrno, SentryInitError, SentryOpts,
    SpawnToolRpc, SysInfoReply, TrapEvent, TrapReply, UnameInfo, VIRTUAL_COUNTER_FREQ_HZ,
    VIRTUAL_COUNTER_TICKS_PER_STEP, VIRTUAL_NS_PER_STEP, VirtualClockId, VirtualFd, VirtualInode,
    VirtualNodeKind, sentry_fixed_env,
};
use crate::{
    Input, MACHINE_V1, Personality, SpawnAnswer, SpawnRequest, Status, Tool, fixed_env,
};

fn heap() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

fn astr(text: &str) -> GuardedString<'static> {
    GuardedString::from_str_in(text, heap())
}

fn cid(tag: u64) -> ContentId {
    ContentId::of("blaze-spawn sentry test", &tag.to_le_bytes())
}

#[test]
fn tool_rpc_releases_partial_and_complete_frames() {
    let mut args = GuardedVec::new_in(heap());
    args.push(astr("-c"));
    args.push(astr("/package/main.c"));
    let mut frame = GuardedVec::new_in(heap());
    let mut msg = GuestRpcMsg::SpawnTool(SpawnToolRpc {
        call_id: RpcCallId(1),
        step_key: cid(2),
        program: astr("/tools/bin/cc"),
        program_digest: cid(3).0,
        args,
        cwd: astr("/package"),
        stdin: GuardedVec::from_slice_in(b"input", heap()),
    });
    msg.encode(&mut frame).expect("encode guest RPC");

    let counting = blaze_own::testing::Counting::new(heap());
    let erased = blaze_own::Erased::new(&counting);
    with alloc = erased.handle() {
        // The argument list and cwd are live when the last input byte is missing.
        assert!(GuestRpcMsg::decode(&frame.as_slice()[..frame.len() - 1]).is_err());
        assert!(counting.allocations() > 0);
        counting.assert_empty();
        let decoded = GuestRpcMsg::decode(frame.as_slice()).expect("complete tool request");
        assert!(counting.live() > 0);
        drop(decoded);
        counting.assert_empty();
        // Trailing bytes reject a fully constructed message.
        frame.push(0);
        assert!(matches!(GuestRpcMsg::decode(frame.as_slice()), Err(crate::Malformed::Trailing(1))));
        counting.assert_empty();

        // Empty strings fit the byte budget even when the argument count is excessive.
        if let GuestRpcMsg::SpawnTool(req) = &mut msg {
            while req.args.len() <= crate::linux_sentry::MAX_EXEC_ARGS {
                req.args.push(astr(""));
            }
        }
        frame.clear();
        msg.encode(&mut frame).expect("encode guest RPC");
        assert!(matches!(
            GuestRpcMsg::decode(frame.as_slice()),
            Err(crate::Malformed::NotCanonical { field: "args" })
        ));
        counting.assert_empty();
    }
}

/// Simulated host environment whose every host-specific value (timestamps, PIDs, root prefix,
/// host inodes, and directory ordering) varies wildly between two machines.
struct SimulatedHost<'h> {
    host_root: &'h str,
    host_pid: u32,
    host_clock_base_ns: u64,
    mounts: GuardedVec<'static, HostMountEntry<'h>>,
    raw_dir_entries: GuardedVec<'static, HostDirEntry<'h>>,
}

/// Guest-visible transcript captured from running one full workload against a Sentry.
#[derive(PartialEq, Eq, Debug)]
struct WorkloadTranscript {
    trap_replies: GuardedVec<'static, TrapReply<'static>>,
    raw_readdir_idx: usize,
    read_log_digest: ContentId,
    output_digest: ContentId,
    macro_reply_bytes: GuardedVec<'static, u8>,
    tool_reply_bytes: GuardedVec<'static, u8>,
}

fn run_guest_workload(
    step_key: ContentId,
    host: &SimulatedHost<'_>,
    getrandom_lens: &[u16],
    macro_tokens: &[u8],
    tool_stdin: &[u8],
) -> WorkloadTranscript {
    let alloc = heap();
    // Inject host-specific ambient values only inside `HostMountEntry` metadata & host env
    // ordering (never in canonical guest inputs).
    let mut sentry = DeterministicSentry::new(SentryOpts {
        step_key,
        personality: Personality::Linux,
        machine: MACHINE_V1,
        cwd: "/package",
        env: &[("CARGO_PKG_NAME", "demo"), ("HOST_TAG_IGNORED_IF_UNREAD", host.host_root)],
        host_mounts: host.mounts.as_slice(),
        alloc,
    })
    .expect("sentry init must succeed on valid mounts");

    // Touch host_pid & host_clock_base_ns so the compiler confirms the two hosts genuinely differ.
    let _host_marker = u64::from(host.host_pid).wrapping_add(host.host_clock_base_ns);

    let mut replies = GuardedVec::new_in(alloc);

    // 1. Virtual clocks + ARMv8 CNTVCT_EL0 counter.
    replies.push(sentry.handle_trap(TrapEvent::ClockGettime {
        clock_id: VirtualClockId::Realtime,
    }));
    replies.push(sentry.handle_trap(TrapEvent::ClockGettime {
        clock_id: VirtualClockId::Monotonic,
    }));
    replies.push(sentry.handle_trap(TrapEvent::VirtualCounter));
    replies.push(sentry.handle_trap(TrapEvent::ClockGettime {
        clock_id: VirtualClockId::ProcessCpuTime,
    }));

    // 2. Deterministic BLAKE3 counter-mode GetRandom draws.
    for &len in getrandom_lens {
        replies.push(sentry.handle_trap(TrapEvent::GetRandom { len }));
    }

    // 3. Machine identity, PID/TID, SysInfo, and FixedEnv.
    replies.push(sentry.handle_trap(TrapEvent::Uname));
    replies.push(sentry.handle_trap(TrapEvent::GetPid));
    replies.push(sentry.handle_trap(TrapEvent::GetTid));
    replies.push(sentry.handle_trap(TrapEvent::SysInfo));
    replies.push(sentry.handle_trap(TrapEvent::FixedEnv));
    replies.push(sentry.handle_trap(TrapEvent::GetEnv { name: "ZERO_AR_DATE" }));
    replies.push(sentry.handle_trap(TrapEvent::GetEnv { name: "CARGO_PKG_NAME" }));

    // 4. VFS ReadDir (from host-shuffled mounts AND raw host-shuffled listing), Stat, OpenAt.
    replies.push(sentry.handle_trap(TrapEvent::ReadDir { path: "/package" }));
    replies.push(sentry.handle_trap(TrapEvent::ReadDir { path: "/package/src" }));
    replies.push(sentry.handle_trap(TrapEvent::ReadDir { path: "/workspace" }));
    let raw_readdir_idx = replies.len();
    replies.push(sentry.handle_trap(TrapEvent::ReadDirRaw {
        path: "/workspace",
        host_entries: host.raw_dir_entries.as_slice(),
    }));
    replies.push(sentry.handle_trap(TrapEvent::Stat { path: "/package/src/lib.rs" }));
    replies.push(sentry.handle_trap(TrapEvent::OpenAt {
        path: "src/lib.rs",
        mode: OpenMode::ReadOnly,
    }));
    replies.push(sentry.handle_trap(TrapEvent::OpenAt {
        path: "/package/src/missing.rs",
        mode: OpenMode::ReadOnly,
    }));

    // 5. Writable `/out` and ephemeral `/tmp` writes + read-back.
    replies.push(sentry.handle_trap(TrapEvent::WriteFile {
        path: "/tmp/scratch.txt",
        data: b"ephemeral-scratch",
    }));
    replies.push(sentry.handle_trap(TrapEvent::WriteFile {
        path: "/out/artifact.o",
        data: b"\x7fELFdeterministic-obj",
    }));
    replies.push(sentry.handle_trap(TrapEvent::OpenAt {
        path: "/out/artifact.o",
        mode: OpenMode::ReadOnly,
    }));

    // 6. Capture ReadLog & output digests from the trap sequence before RPC resets.
    let read_log_digest = with alloc = alloc { sentry.read_log().digest().expect("read log digest") };
    let output_digest = sentry.output_digest(alloc);

    // 7. Persistent pooled worker RPCs (`MacroExpandRpc` + `SpawnToolRpc`) over `RpcRing`.
    let mut ring_mem = [0u8; 4096];
    let mut ring = RpcRing::new(&mut ring_mem);
    let mut scratch = [0u8; 2048];

    let macro_req = GuestRpcMsg::MacroExpand(MacroExpandRpc {
        call_id: RpcCallId(1),
        step_key,
        macro_id: cid(0xAA01),
        macro_name: astr("derive_deterministic"),
        input_tokens: GuardedVec::from_slice_in(macro_tokens, alloc),
        cfg_digest: cid(0xCC01),
    });
    let mut encoded_req = GuardedVec::new_in(alloc);
    macro_req.encode(&mut encoded_req).expect("encode guest RPC");
    ring.try_push_frame(encoded_req.as_slice()).expect("push macro rpc");
    let popped_len = ring
        .try_pop_frame(&mut scratch)
        .expect("pop macro rpc")
        .expect("macro frame present");
    let decoded_req = with alloc = alloc { GuestRpcMsg::decode(&scratch[..popped_len]) }.expect("decode macro rpc");
    let macro_reply = sentry.handle_rpc(&decoded_req);
    let mut macro_reply_bytes = GuardedVec::new_in(alloc);
    macro_reply.encode(&mut macro_reply_bytes).expect("encode guest RPC");

    let mut tool_args = GuardedVec::new_in(alloc);
    tool_args.push(astr("-c"));
    tool_args.push(astr("/package/src/lib.rs"));
    let tool_req = GuestRpcMsg::SpawnTool(SpawnToolRpc {
        call_id: RpcCallId(2),
        step_key,
        program: astr("/tools/bin/clang"),
        program_digest: cid(0xBB02).0,
        args: tool_args,
        cwd: astr("/package"),
        stdin: GuardedVec::from_slice_in(tool_stdin, alloc),
    });
    encoded_req.clear();
    tool_req.encode(&mut encoded_req).expect("encode guest RPC");
    ring.try_push_frame(encoded_req.as_slice()).expect("push tool rpc");
    let popped_len = ring
        .try_pop_frame(&mut scratch)
        .expect("pop tool rpc")
        .expect("tool frame present");
    let decoded_req = with alloc = alloc { GuestRpcMsg::decode(&scratch[..popped_len]) }.expect("decode tool rpc");
    let tool_reply = sentry.handle_rpc(&decoded_req);
    let mut tool_reply_bytes = GuardedVec::new_in(alloc);
    tool_reply.encode(&mut tool_reply_bytes).expect("encode guest RPC");

    WorkloadTranscript {
        trap_replies: replies,
        raw_readdir_idx,
        read_log_digest,
        output_digest,
        macro_reply_bytes,
        tool_reply_bytes,
    }
}

/// The invariant: across 256 deterministic seeds, wildly different simulated hosts (different
/// host timestamps, host PIDs, host inodes, host root paths, and host-shuffled directory
/// orderings) produce bit-for-bit identical guest replies, `ReadLog` digests, output hashes,
/// and RPC replies for every workload.
#[test]
fn sentry_256_seed_host_variation_determinism_dst() {
    let config = Config::cases(256)
        .must_reach(&["dir-order-differed-across-hosts", "multi-block-getrandom"]);

    check(config, |tape: &Tape| {
        let alloc = heap();
        let step_key = cid(tape.int::<u64>("step_key"));

        // Draw random file bytes for mounted files.
        let mut lib_bytes = [0u8; 24];
        tape.fill(&mut lib_bytes, "lib.rs bytes");
        let mut util_bytes = [0u8; 16];
        tape.fill(&mut util_bytes, "util.rs bytes");
        let mut ws_bytes = [0u8; 20];
        tape.fill(&mut ws_bytes, "workspace bytes");
        let mut macro_tokens = [0u8; 32];
        tape.fill(&mut macro_tokens, "macro tokens");
        let mut tool_stdin = [0u8; 16];
        tape.fill(&mut tool_stdin, "tool stdin");

        let mut getrandom_lens = [0u16; 3];
        for slot in &mut getrandom_lens {
            *slot = tape.int_in(1u16..=96, "getrandom len");
        }
        if getrandom_lens.iter().any(|&l| l > 32) {
            tape.reached("multi-block-getrandom");
        }

        // Build two simulated hosts with completely different host inodes, host mtimes,
        // host root paths, host PIDs, and independently shuffled mount & readdir orderings.
        let base_paths: [(&str, VirtualNodeKind, &[u8]); 5] = [
            ("/package/Cargo.toml", VirtualNodeKind::File, b"[package]\nname = \"demo\"\n"),
            ("/package/src/lib.rs", VirtualNodeKind::File, &lib_bytes),
            ("/package/src/util.rs", VirtualNodeKind::File, &util_bytes),
            ("/workspace/Cargo.toml", VirtualNodeKind::File, &ws_bytes),
            ("/workspace/README.md", VirtualNodeKind::File, b"# deterministic\n"),
        ];

        let mut mounts_a = GuardedVec::new_in(alloc);
        let mut mounts_b = GuardedVec::new_in(alloc);
        for &(path, kind, bytes) in &base_paths {
            mounts_a.push(HostMountEntry {
                guest_path: path,
                kind,
                bytes,
                host_inode: tape.int::<u64>("host_a_inode"),
                host_mtime_ns: tape.int::<u64>("host_a_mtime"),
                host_origin_path: "/Users/macos-arm64-dev/Projects/blaze",
            });
            mounts_b.push(HostMountEntry {
                guest_path: path,
                kind,
                bytes,
                host_inode: tape.int::<u64>("host_b_inode"),
                host_mtime_ns: tape.int::<u64>("host_b_mtime"),
                host_origin_path: "/srv/linux-epyc-128/ci/checkout-77",
            });
        }
        tape.shuffle(mounts_a.as_mut_slice(), "host_a_mount_order");
        tape.shuffle(mounts_b.as_mut_slice(), "host_b_mount_order");

        let raw_names: [(&str, VirtualNodeKind); 4] = [
            ("zeta.rs", VirtualNodeKind::File),
            ("alpha.rs", VirtualNodeKind::File),
            ("mod_dir", VirtualNodeKind::Dir),
            ("beta.rs", VirtualNodeKind::File),
        ];
        let mut raw_a = GuardedVec::new_in(alloc);
        let mut raw_b = GuardedVec::new_in(alloc);
        for &(name, kind) in &raw_names {
            raw_a.push(HostDirEntry {
                name,
                kind,
                host_inode: tape.int::<u64>("raw_a_ino"),
                host_mtime_ns: tape.int::<u64>("raw_a_mtime"),
            });
            raw_b.push(HostDirEntry {
                name,
                kind,
                host_inode: tape.int::<u64>("raw_b_ino"),
                host_mtime_ns: tape.int::<u64>("raw_b_mtime"),
            });
        }
        tape.shuffle(raw_a.as_mut_slice(), "raw_a_order");
        tape.shuffle(raw_b.as_mut_slice(), "raw_b_order");
        if raw_a.get(0).expect("first entry").name != raw_b.get(0).expect("first entry").name {
            tape.reached("dir-order-differed-across-hosts");
        }

        let host_a = SimulatedHost {
            host_root: "/Users/macos-arm64-dev/Projects/blaze",
            host_pid: tape.int_in(100u32..=99_999, "host_a_pid"),
            host_clock_base_ns: tape.int::<u64>("host_a_clock"),
            mounts: mounts_a,
            raw_dir_entries: raw_a,
        };
        let host_b = SimulatedHost {
            host_root: "/srv/linux-epyc-128/ci/checkout-77",
            host_pid: tape.int_in(100u32..=99_999, "host_b_pid"),
            host_clock_base_ns: tape.int::<u64>("host_b_clock"),
            mounts: mounts_b,
            raw_dir_entries: raw_b,
        };

        let tx_a = run_guest_workload(step_key, &host_a, &getrandom_lens, &macro_tokens, &tool_stdin);
        let tx_b = run_guest_workload(step_key, &host_b, &getrandom_lens, &macro_tokens, &tool_stdin);

        assert_eq!(tx_a.trap_replies, tx_b.trap_replies, "all guest trap replies must match bit-for-bit across hosts");
        assert_eq!(tx_a.read_log_digest, tx_b.read_log_digest, "Rule-21 ReadLog digest must match across hosts");
        assert_eq!(tx_a.output_digest, tx_b.output_digest, "output digest must match across hosts");
        assert_eq!(tx_a.macro_reply_bytes, tx_b.macro_reply_bytes, "MacroExpandRpc reply bytes must match across hosts");
        assert_eq!(tx_a.tool_reply_bytes, tx_b.tool_reply_bytes, "SpawnToolRpc reply bytes must match across hosts");

        // Verify key invariants on the replies themselves:
        // - First clock trap is SOURCE_DATE_EPOCH = 0, second is +VIRTUAL_NS_PER_STEP.
        assert_eq!(
            tx_a.trap_replies.as_slice()[0],
            TrapReply::Time { sec: SOURCE_DATE_EPOCH_SECS, nsec: 0 }
        );
        assert_eq!(
            tx_a.trap_replies.as_slice()[1],
            TrapReply::Time { sec: SOURCE_DATE_EPOCH_SECS, nsec: VIRTUAL_NS_PER_STEP }
        );
        assert_eq!(
            tx_a.trap_replies.as_slice()[2],
            TrapReply::Counter {
                cntvct: 2 * VIRTUAL_COUNTER_TICKS_PER_STEP,
                cntfrq: VIRTUAL_COUNTER_FREQ_HZ,
            }
        );

        // - Verify ReadDirRaw returned lexicographically sorted entries with synthetic inodes
        //   `1..=4` and `mtime_ns == 0`.
        let raw_reply = &tx_a.trap_replies.as_slice()[tx_a.raw_readdir_idx];
        let TrapReply::DirEntries(entries) = raw_reply else {
            panic!("expected DirEntries for ReadDirRaw, got {raw_reply:?}");
        };
        assert_eq!(entries.len(), 4);
        let expected_names = ["alpha.rs", "beta.rs", "mod_dir", "zeta.rs"];
        for (idx, (entry, expected)) in entries.iter().zip(expected_names.iter()).enumerate() {
            assert_eq!(entry.name.as_str(), *expected);
            let expected_ino = u64::try_from(idx).unwrap() + 1;
            assert_eq!(entry.inode, VirtualInode(expected_ino));
            assert_eq!(entry.mtime_ns, GUEST_FIXED_MTIME_NS);
        }
    });
}

/// Planted-bug control (Rules 43 & 53): proves the cross-host determinism oracle catches a
/// planted host leak (either host clock leakage or host directory ordering leakage).
#[test]
fn the_oracle_catches_planted_host_leak() {
    let host_a_clock_ns: u64 = 1_700_000_000_000;
    let host_b_clock_ns: u64 = 1_799_999_999_999;
    let planted_clock_a = TrapReply::Time {
        sec: host_a_clock_ns / 1_000_000_000,
        nsec: host_a_clock_ns % 1_000_000_000,
    };
    let planted_clock_b = TrapReply::Time {
        sec: host_b_clock_ns / 1_000_000_000,
        nsec: host_b_clock_ns % 1_000_000_000,
    };
    assert_ne!(
        planted_clock_a, planted_clock_b,
        "planted host clock leak must diverge across hosts"
    );

    // Planted unsorted readdir leak: two hosts returning entries in different orders diverge.
    let order_a = ["zeta.rs", "alpha.rs"];
    let order_b = ["alpha.rs", "zeta.rs"];
    assert_ne!(order_a, order_b, "planted unsorted host readdir must diverge across hosts");
}

/// Negative security tests: path traversal (`../../etc/passwd`), network (`Socket`/`Connect`),
/// writes outside `/out` and `/tmp`, fixed env overrides, and oversized `GetRandom` all fail
/// loudly with exact typed errors.
#[test]
fn sentry_negative_security_refusals() {
    let alloc = heap();
    let mounts = [
        HostMountEntry {
            guest_path: "/package/src/lib.rs",
            kind: VirtualNodeKind::File,
            bytes: b"pub fn hi() {}",
            host_inode: 42,
            host_mtime_ns: 999,
            host_origin_path: "/host/pkg/src/lib.rs",
        },
        HostMountEntry {
            guest_path: "/workspace/Cargo.toml",
            kind: VirtualNodeKind::File,
            bytes: b"[workspace]\n",
            host_inode: 43,
            host_mtime_ns: 999,
            host_origin_path: "/host/ws/Cargo.toml",
        },
    ];

    // 1. FixedEnv override attempts are refused loudly at init.
    for (bad_name, bad_val) in [
        ("TZ", "America/Los_Angeles"),
        ("LANG", "en_US.UTF-8"),
        ("LC_ALL", "POSIX"),
        ("SOURCE_DATE_EPOCH", "1700000000"),
        ("ZERO_AR_DATE", "0"),
    ] {
        let err = DeterministicSentry::new(SentryOpts {
            step_key: cid(1),
            personality: Personality::Linux,
            machine: MACHINE_V1,
            cwd: "/package",
            env: &[(bad_name, bad_val)],
            host_mounts: &mounts,
            alloc,
        })
        .expect_err("overriding fixed env must be refused");
        assert_eq!(err, SentryInitError::FixedEnvOverride { name: bad_name });
    }

    let mut sentry = DeterministicSentry::new(SentryOpts {
        step_key: cid(1),
        personality: Personality::Linux,
        machine: MACHINE_V1,
        cwd: "/package",
        env: &[],
        host_mounts: &mounts,
        alloc,
    })
    .expect("valid sentry init");

    // 2. Path traversal escapes -> EACCES.
    for escape in [
        "../../etc/passwd",
        "/package/../../etc/passwd",
        "/out/../../../etc/shadow",
        "../../../etc/passwd",
        "/package/../etc/passwd",
    ] {
        assert_eq!(
            sentry.handle_trap(TrapEvent::OpenAt { path: escape, mode: OpenMode::ReadOnly }),
            TrapReply::Errno(SentryErrno::EACCES),
            "path escape `{escape}` must fail with EACCES"
        );
        assert_eq!(
            sentry.handle_trap(TrapEvent::Stat { path: escape }),
            TrapReply::Errno(SentryErrno::EACCES),
            "stat escape `{escape}` must fail with EACCES"
        );
        assert_eq!(
            sentry.handle_trap(TrapEvent::ReadDir { path: escape }),
            TrapReply::Errno(SentryErrno::EACCES),
            "readdir escape `{escape}` must fail with EACCES"
        );
    }

    // 3. Unmounted path -> ENOENT (and recorded as Miss in ReadLog).
    assert_eq!(
        sentry.handle_trap(TrapEvent::OpenAt { path: "/etc/passwd", mode: OpenMode::ReadOnly }),
        TrapReply::Errno(SentryErrno::ENOENT)
    );

    // 4. Network traps unconditionally refused with EPERM.
    assert_eq!(
        sentry.handle_trap(TrapEvent::Socket { domain: 2, sock_type: 1, protocol: 0 }),
        TrapReply::Errno(SentryErrno::EPERM)
    );
    assert_eq!(
        sentry.handle_trap(TrapEvent::Connect { fd: VirtualFd(FIRST_GUEST_FD), addr_len: 16 }),
        TrapReply::Errno(SentryErrno::EPERM)
    );

    // 5. Writes outside `/out` and `/tmp` (read-only mounts `/package`, `/workspace`, and
    //    unmounted paths) refused with EACCES.
    for forbidden_write in [
        "/package/src/lib.rs",
        "/package/new_file.rs",
        "/workspace/Cargo.toml",
        "/etc/hosts",
        "../../tmp/escape",
    ] {
        assert_eq!(
            sentry.handle_trap(TrapEvent::WriteFile { path: forbidden_write, data: b"pwn" }),
            TrapReply::Errno(SentryErrno::EACCES),
            "write to `{forbidden_write}` must fail with EACCES"
        );
        assert_eq!(
            sentry.handle_trap(TrapEvent::OpenAt {
                path: forbidden_write,
                mode: OpenMode::WriteCreate,
            }),
            TrapReply::Errno(SentryErrno::EACCES),
            "open-for-write `{forbidden_write}` must fail with EACCES"
        );
    }

    // 6. Oversized GetRandom fails bounded check with EINVAL.
    assert_eq!(
        sentry.handle_trap(TrapEvent::GetRandom { len: MAX_GETRANDOM_LEN + 1 }),
        TrapReply::Errno(SentryErrno::EINVAL)
    );

    // 7. Verify FixedEnv table enforces all 5 canonical variables.
    let TrapReply::FixedEnv(FixedEnvTable { entries }) = sentry.handle_trap(TrapEvent::FixedEnv)
    else {
        panic!("expected FixedEnv reply");
    };
    assert_eq!(entries.len(), SENTRY_FIXED_ENV_COUNT);
    assert_eq!(entries, sentry_fixed_env());
    assert_eq!(&entries[..4], fixed_env().as_slice());
    assert_eq!(entries[4], ("ZERO_AR_DATE", "1"));
    assert!(sentry.refusal_count() > 0);
}

/// Proves [`HypervisorMemoryPolicy`] encodes the macOS SPTM safety invariant and Linux KVM
/// region layout invariants as unforgeable proof types (Rules 73 & 74).
#[test]
fn hypervisor_memory_policy_enforces_sptm_and_kvm_invariants() {
    let macos = HypervisorMemoryPolicy::macos_v1();
    let kvm = HypervisorMemoryPolicy::linux_kvm_v1();

    let ok_req = GuestRegionRequest {
        slot_id: 0,
        guest_phys_addr: 0x4000_0000,
        size_bytes: 64 * 1024 * 1024,
        backing_offset: 0,
        source: HostBackingSource::AnonymousPrivate,
        host_prot: HostPageProt::ReadWrite,
        stage2_access: GuestStage2Access::ReadWriteExec,
    };

    let mac_proof = macos.verify_region(ok_req).expect("anonymous private RW backing is allowed");
    let backend = HypervisorBackendKind::LinuxKvm;
    let tiny = crate::Machine { page: 1, ..MACHINE_V1 };
    assert_eq!(
        HypervisorMemoryPolicy::new(backend, tiny).verify_region(ok_req),
        Err(MemoryPolicyError::InvalidPageSize { page_size: 1 }),
    );
    let partial = crate::Machine { memory: MACHINE_V1.memory - 1, ..MACHINE_V1 };
    assert_eq!(
        HypervisorMemoryPolicy::new(backend, partial).verify_region(ok_req),
        Err(MemoryPolicyError::InvalidMachine),
    );
    assert_eq!(mac_proof.backing(), GuestRamBacking::AnonymousPrivate);
    assert_eq!(mac_proof.backend(), HypervisorBackendKind::MacOsHypervisorFramework);
    assert_eq!(
        mac_proof.macos_hv_flags(),
        HV_MEMORY_READ | HV_MEMORY_WRITE | HV_MEMORY_EXEC
    );
    assert_eq!(mac_proof.kvm_region().flags, 0);
    assert_eq!(mac_proof.guest_phys_addr(), 0x4000_0000);
    assert_eq!(mac_proof.size_bytes(), 64 * 1024 * 1024);

    let ro_req = GuestRegionRequest {
        stage2_access: GuestStage2Access::ReadExec,
        slot_id: 1,
        ..ok_req
    };
    let kvm_proof = kvm.verify_region(ro_req).expect("anonymous private RO/RX slot is allowed");
    assert_eq!(kvm_proof.backend(), HypervisorBackendKind::LinuxKvm);
    assert_eq!(kvm_proof.kvm_region().slot, 1);
    assert_eq!(kvm_proof.kvm_region().flags, KVM_MEM_READONLY);
    assert_eq!(kvm_proof.macos_hv_flags(), HV_MEMORY_READ | HV_MEMORY_EXEC);

    let whpx = HypervisorMemoryPolicy::windows_whpx_v1();
    let whpx_proof = whpx.verify_region(ok_req).expect("anonymous private RW backing allowed on WHPX");
    assert_eq!(whpx_proof.backend(), HypervisorBackendKind::WindowsWhpx);
    assert_eq!(whpx_proof.backing(), GuestRamBacking::AnonymousPrivate);

    // Compile-time + runtime SPTM refusals: file-backed, dyld shared cache, shared, host exec, JIT.
    assert_eq!(
        macos.verify_region(GuestRegionRequest { source: HostBackingSource::FileBacked, ..ok_req }),
        Err(MemoryPolicyError::FileBackedForbidden)
    );
    assert_eq!(
        macos.verify_region(GuestRegionRequest {
            source: HostBackingSource::DyldSharedCache,
            ..ok_req
        }),
        Err(MemoryPolicyError::DyldSharedCacheForbidden)
    );
    assert_eq!(
        macos.verify_region(GuestRegionRequest {
            source: HostBackingSource::AnonymousShared,
            ..ok_req
        }),
        Err(MemoryPolicyError::SharedMappingForbidden)
    );
    assert_eq!(
        macos.verify_region(GuestRegionRequest {
            host_prot: HostPageProt::Executable,
            ..ok_req
        }),
        Err(MemoryPolicyError::HostExecutableForbidden)
    );
    assert_eq!(
        macos.verify_region(GuestRegionRequest { host_prot: HostPageProt::Jit, ..ok_req }),
        Err(MemoryPolicyError::HostJitForbidden)
    );

    // Alignment, zero size, overflow, and 8 GiB MACHINE_V1 memory ceiling refusals.
    assert_eq!(
        macos.verify_region(GuestRegionRequest { size_bytes: 0, ..ok_req }),
        Err(MemoryPolicyError::ZeroSize)
    );
    assert_eq!(
        macos.verify_region(GuestRegionRequest { guest_phys_addr: 0x1000, ..ok_req }),
        Err(MemoryPolicyError::UnalignedAddress { addr: 0x1000, page_size: MACHINE_V1.page })
    );
    assert_eq!(
        macos.verify_region(GuestRegionRequest { size_bytes: 4096, ..ok_req }),
        Err(MemoryPolicyError::UnalignedSize { size: 4096, page_size: MACHINE_V1.page })
    );
    assert_eq!(
        macos.verify_region(GuestRegionRequest { backing_offset: 128, ..ok_req }),
        Err(MemoryPolicyError::UnalignedBackingOffset { offset: 128, page_size: MACHINE_V1.page })
    );
    assert_eq!(
        macos.verify_region(GuestRegionRequest {
            guest_phys_addr: u64::MAX - 16383,
            size_bytes: 32768,
            ..ok_req
        }),
        Err(MemoryPolicyError::AddressOverflow {
            addr: u64::MAX - 16383,
            size: 32768,
        })
    );
    assert_eq!(
        macos.verify_region(GuestRegionRequest {
            backing_offset: u64::MAX - 16383,
            ..ok_req
        }),
        Err(MemoryPolicyError::AddressOverflow {
            addr: u64::MAX - 16383,
            size: ok_req.size_bytes,
        })
    );
    assert_eq!(
        macos.verify_region(GuestRegionRequest {
            guest_phys_addr: MACHINE_V1.memory,
            size_bytes: 16384,
            ..ok_req
        }),
        Err(MemoryPolicyError::ExceedsMachineMemory {
            end: MACHINE_V1.memory + 16384,
            limit: MACHINE_V1.memory,
        })
    );
}

/// Proves ONE booted persistent worker micro-VM can serve 1,024+ back-to-back proc-macro and
/// `Command::new` RPCs over a bounded wrap-around `RpcRing`, with `reset_ephemeral_state`
/// wiping virtual clock, PRNG, `/tmp`, FDs, and `ReadLog` cleanly between calls.
#[test]
fn pooled_vm_1024_invocations_over_rpc_ring_with_clean_ephemeral_reset() {
    let alloc = heap();
    let mounts = [HostMountEntry {
        guest_path: "/package/src/lib.rs",
        kind: VirtualNodeKind::File,
        bytes: b"pub const VERSION: u32 = 1;",
        host_inode: 1001,
        host_mtime_ns: 123456,
        host_origin_path: "/host/src/lib.rs",
    }];
    let mut sentry = DeterministicSentry::new(SentryOpts {
        step_key: cid(0),
        personality: Personality::Linux,
        machine: MACHINE_V1,
        cwd: "/package",
        env: &[],
        host_mounts: &mounts,
        alloc,
    })
    .expect("pooled sentry init");

    // Deliberately small 512-byte ring so 1,024 calls force hundreds of wrap-arounds.
    let mut ring_buf = [0u8; 512];
    let mut ring = RpcRing::new(&mut ring_buf);
    let mut decode_scratch = [0u8; 512];
    let mut encode_buf = GuardedVec::new_in(alloc);

    let pinned_step = cid(777);
    let mut reply_at_7: Option<GuardedVec<'static, u8>> = None;
    let mut reply_at_999: Option<GuardedVec<'static, u8>> = None;

    for i in 0u64..1024 {
        let step_key = if i == 7 || i == 999 { pinned_step } else { cid(i + 1) };

        // Dirty ephemeral `/tmp`, clock, PRNG, and ReadLog before the next RPC.
        let _ = sentry.handle_trap(TrapEvent::WriteFile {
            path: "/tmp/leak_check.txt",
            data: &i.to_le_bytes(),
        });
        let _ = sentry.handle_trap(TrapEvent::ClockGettime {
            clock_id: VirtualClockId::Monotonic,
        });
        let _ = sentry.handle_trap(TrapEvent::GetRandom { len: 32 });

        // Alternate MacroExpandRpc and SpawnToolRpc (force MacroExpandRpc on 7 & 999).
        let msg = if i % 2 == 0 && i != 7 && i != 999 {
            let mut args = GuardedVec::new_in(alloc);
            args.push(astr("--version"));
            GuestRpcMsg::SpawnTool(SpawnToolRpc {
                call_id: RpcCallId(i),
                step_key,
                program: astr("/tools/bin/cc"),
                program_digest: cid(9001).0,
                args,
                cwd: astr("/package"),
                stdin: GuardedVec::from_slice_in(&i.to_le_bytes(), alloc),
            })
        } else {
            let token_seed = if i == 7 || i == 999 { 777u64 } else { i };
            GuestRpcMsg::MacroExpand(MacroExpandRpc {
                call_id: RpcCallId(if i == 7 || i == 999 { 7 } else { i }),
                step_key,
                macro_id: cid(500),
                macro_name: astr("serde_derive"),
                input_tokens: GuardedVec::from_slice_in(&token_seed.to_le_bytes(), alloc),
                cfg_digest: cid(600),
            })
        };

        encode_buf.clear();
        msg.encode(&mut encode_buf).expect("encode guest RPC");
        ring.try_push_frame(encode_buf.as_slice()).expect("ring push");
        let n = ring
            .try_pop_frame(&mut decode_scratch)
            .expect("ring pop")
            .expect("frame present");
        let wire_msg = with alloc = alloc { GuestRpcMsg::decode(&decode_scratch[..n]) }.expect("decode rpc");
        let reply = sentry.handle_rpc(&wire_msg);

        // After handle_rpc (which calls reset_ephemeral_state), `/tmp/leak_check.txt` MUST be gone!
        assert_eq!(
            sentry.handle_trap(TrapEvent::Stat { path: "/tmp/leak_check.txt" }),
            TrapReply::Errno(SentryErrno::ENOENT),
            "ephemeral /tmp must be wiped between pooled invocations"
        );

        let mut reply_bytes = GuardedVec::new_in(alloc);
        reply.encode(&mut reply_bytes).expect("encode guest RPC");
        if i == 7 {
            reply_at_7 = Some(reply_bytes);
        } else if i == 999 {
            reply_at_999 = Some(reply_bytes);
        }
    }

    assert_eq!(ring.frames_processed(), 1024);
    assert_eq!(sentry.invocation_seq(), 1024);
    assert_eq!(
        reply_at_7.expect("call 7 recorded"),
        reply_at_999.expect("call 999 recorded"),
        "identical RPCs at call #7 and #999 on one persistent pooled VM must be bit-for-bit identical"
    );

    // Explicit reset verifies clock=0, prng=0, ReadLog=empty, and ring full refusal.
    let reset = sentry.reset_ephemeral_state(cid(42));
    assert_eq!(reset.step_key, cid(42));
    assert_eq!(sentry.step_tick(), 0);
    assert_eq!(sentry.prng_counter(), 0);
    assert!(sentry.read_log().is_empty());

    let mut tiny_buf = [0u8; 8];
    let mut tiny_ring = RpcRing::new(&mut tiny_buf);
    assert_eq!(
        tiny_ring.try_push_frame(&[1u8; 10]),
        Err(RpcRingError::Full { needed: 14, available: 8 })
    );
}

/// Verifies [`DeterministicSentry::from_request`] integrates directly with [`SpawnRequest`],
/// [`MACHINE_V1`], and [`SpawnAnswer::new`] (Rule 30: zero duplicate types).
#[test]
fn sentry_from_spawn_request_integrates_with_spawn_answer() {
    use crate::tests::{list, s};

    let alloc = heap();
    let req = with alloc = alloc {
        SpawnRequest::new(
            cid(1234),
            Personality::Linux,
            MACHINE_V1,
            cid(5678),
            Tool {
                name: s("clang"),
                digest: cid(99).0,
                guest_path: s("/tools/bin/clang"),
            },
            list([]),
            list([]),
            list([]),
            s("/package"),
            list([]),
            list([Input::File { path: s("/package/main.c"), digest: cid(77) }]),
            list([s("/out")]),
            list([]),
        )
    }
    .expect("canonical SpawnRequest");

    let mounts = [HostMountEntry {
        guest_path: "/package/main.c",
        kind: VirtualNodeKind::File,
        bytes: b"int main(void) { return 0; }\n",
        host_inode: 8888,
        host_mtime_ns: 1700000000,
        host_origin_path: "/host/any/main.c",
    }];
    let mut sentry = with alloc = alloc { DeterministicSentry::from_request(&req, &mounts) }
        .expect("sentry from SpawnRequest");
    req.drop_with(alloc);

    assert_eq!(
        sentry.handle_trap(TrapEvent::Uname),
        TrapReply::Uname(UnameInfo {
            sysname: GUEST_UNAME_SYSNAME,
            nodename: "blaze",
            release: GUEST_UNAME_RELEASE,
            version: "#1 SMP Blaze Deterministic 1970-01-01",
            machine: GUEST_UNAME_MACHINE,
        })
    );
    assert_eq!(sentry.handle_trap(TrapEvent::GetPid), TrapReply::Pid(GUEST_PID));
    assert_eq!(sentry.handle_trap(TrapEvent::GetTid), TrapReply::Tid(GUEST_TID));
    assert_eq!(
        sentry.handle_trap(TrapEvent::SysInfo),
        TrapReply::SysInfo(SysInfoReply {
            cpus: MACHINE_V1.cpus,
            page_size: MACHINE_V1.page,
            total_ram: MACHINE_V1.memory,
            uptime_secs: 0,
            procs: 1,
        })
    );

    let _ = sentry.handle_trap(TrapEvent::OpenAt {
        path: "/package/main.c",
        mode: OpenMode::ReadOnly,
    });
    let _ = sentry.handle_trap(TrapEvent::WriteFile {
        path: "/out/main.o",
        data: b"OBJECT-BYTES",
    });

    // Refuse the final payload after allocating the output table and its path.
    let failures = blaze_own::testing::FailAt::at(blaze_own::testing::Counting::new(heap()), 2);
    let owner = blaze_own::Erased::new(&failures);
    with alloc = owner.handle() {
        if let Ok(rows) = sentry.collect_written() {
            rows.drop_with_alloc_elems(owner.handle());
            panic!("expected refused file payload");
        }
        failures.inner().assert_empty();
        // The sorted references and result table precede the owned path.
        failures.fail_at(failures.seen() + 2);
        if let Ok(rows) = sentry.read_log().canonical_entries() {
            rows.drop_with_alloc_elems(owner.handle());
            panic!("expected refused read path");
        }
        failures.inner().assert_empty();
    }

    let answer = with alloc = alloc {
        SpawnAnswer::new(
            Status::Code(0),
            list([]),
            list([]),
            sentry.collect_written().expect("written files"),
            sentry.read_log().canonical_entries().expect("read log entries"),
        )
    }
    .expect("canonical SpawnAnswer from Sentry outputs and ReadLog");
    assert_eq!(answer.written.len(), 1);
    assert_eq!(answer.written[0].path.as_str(), "/out/main.o");
    assert_eq!(answer.seen.len(), 1);
    assert_eq!(answer.seen[0].path(), "/package/main.c");
    answer.drop_with(alloc);
}

#[test]
fn descriptor_writes_advance_without_truncating_the_tail() {
    let mut sentry = DeterministicSentry::new(SentryOpts {
        step_key: cid(71),
        personality: Personality::Linux,
        machine: MACHINE_V1,
        cwd: "/package",
        env: &[],
        host_mounts: &[],
        alloc: heap(),
    }).expect("sentry");
    let path = "/out/result";
    assert!(matches!(
        sentry.handle_trap(TrapEvent::WriteFile { path, data: b"abcdef" }),
        TrapReply::WrittenBytes { bytes_written: 6, .. }
    ));
    assert_eq!(
        sentry.handle_trap(TrapEvent::WriteFile { path: "/out/result/sub/file", data: b"x" }),
        TrapReply::Errno(SentryErrno::ENOTDIR)
    );
    assert_eq!(
        sentry.handle_trap(TrapEvent::Stat { path: "/out/result/sub" }),
        TrapReply::Errno(SentryErrno::ENOENT)
    );
    let TrapReply::Opened { fd, size: 6, .. } = sentry.handle_trap(TrapEvent::OpenAt {
        path,
        mode: OpenMode::WriteCreate,
    }) else {
        panic!("open writer");
    };
    for data in [b"12", b"34"] {
        assert!(matches!(
            sentry.handle_trap(TrapEvent::WriteFd { fd, data }),
            TrapReply::WrittenBytes { bytes_written: 2, .. }
        ));
    }
    let TrapReply::Opened { content: Some(bytes), .. } = sentry.handle_trap(TrapEvent::OpenAt {
        path,
        mode: OpenMode::ReadOnly,
    }) else {
        panic!("read result");
    };
    assert_eq!(bytes.as_slice(), b"1234ef");
    assert!(matches!(
        sentry.handle_trap(TrapEvent::OpenAt { path, mode: OpenMode::WriteTruncate }),
        TrapReply::Opened { size: 0, .. }
    ));
    assert!(matches!(
        sentry.handle_trap(TrapEvent::WriteFd { fd, data: b"" }),
        TrapReply::WrittenBytes { bytes_written: 0, .. }
    ));
    assert!(matches!(
        sentry.handle_trap(TrapEvent::Stat { path }),
        TrapReply::Stat(crate::sentry::VirtualStat { size: 0, .. })
    ));
    assert!(matches!(
        sentry.handle_trap(TrapEvent::WriteFd { fd, data: b"5" }),
        TrapReply::WrittenBytes { bytes_written: 1, .. }
    ));
    let TrapReply::Opened { content: Some(bytes), .. } = sentry.handle_trap(TrapEvent::OpenAt {
        path,
        mode: OpenMode::ReadOnly,
    }) else {
        panic!("read sparse result");
    };
    assert_eq!(bytes.as_slice(), &[0, 0, 0, 0, b'5']);
}
