use core::num::NonZeroU32;
use core::time::Duration;

use blaze_machine::{Batch, Chain, ChainOutcome, DriveOpts, Handler, Machine, Perform, Request, Turn, drive};
use blaze_own::testing::heap;
use blaze_own::{Alloc, with_brand};
use blaze_sim::{Broke, Config};

use super::{
    ByteLen, ByteOffset, Connect, ConnectOpts, CopyDataOpts, DmaBuf, DriverHandler,
    DriverHandlerError, FillRandom, FillRandomOpts, FixedBufIndex, FlushedProof, FsAnswer,
    FsError, FsRequest, IoAnswer, IoRequest, LENT_READ_MAX, ListOpts, Listen, ListenOpts,
    LockOpts, LockOutcome, MaxBytes, NetError, OpenOpts, ReadAllOpts, ReadIntoOpts, ReadOpts,
    RecvIntoOpts, RenameFlushedOpts, RenameUnsyncedOpts, SendFromOpts, SimHandler,
    SimHandlerError, Sleep, SleepOpts, Stat, TruncateOpts, WriteDurableOpts, WriteFrom,
    WriteFromOpts,
};
use crate::handle::{
    Conn as ConnHandle, Dir, ExitKind, File, FixedFileSlot, Handle, Listener, ReadWrite, TaskId,
    Unflushed,
};
use crate::sim::{Faults, Sim};
use crate::{Address, DirName, Driver, FileName, LockMode, RANDOM_MOST, ok, some};

// Keep projections inside the callback so lent answers cannot escape the handler.
trait Answered<R: Request>: Handler<R>
where
    Self::Error: core::fmt::Debug,
{
    fn project<#[blaze::linear] A>(
        &mut self,
        #[blaze::consumes] request: R,
        #[blaze::consumes] take: impl FnOnce(R::Answer<'_>) -> A,
    ) -> A {
        ok(self.perform(request, |outcome| {
            let Perform::Answered(answer) = outcome else { unreachable!() };
            take(answer)
        }))
    }

    fn answered<#[blaze::linear] A>(&mut self, #[blaze::consumes] request: R) -> A
    where
        R: for<'s> Request<Answer<'s> = A>,
    {
        self.project(request, |answer| answer)
    }
}

impl<R: Request, H: Handler<R>> Answered<R> for H where H::Error: core::fmt::Debug {}

#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
enum DurabilityPlant {
    #[default]
    None,
    /// Planted bug: skip `Flush` and `SyncDir`, using `RenameUnsynced` instead.
    SkipFlushAndSync,
}

/// Real durable atomic-write machine driven by `SimHandler`:
/// `OpenWrite(tmp) -> WriteFrom(tmp, buf) -> Flush(tmp) -> Close(tmp) -> RenameFlushed(tmp -> target) -> SyncDir(root)`
/// Closes `tmp` linearly on EVERY error path!
enum AtomicWrite<'io, 'a> {
    Start {
        dir: Dir<'io, ReadWrite>,
        tmp: FileName,
        target: FileName,
        buf: DmaBuf<'a>,
        plant: DurabilityPlant,
    },
    Opening {
        dir: Dir<'io, ReadWrite>,
        tmp: FileName,
        target: FileName,
        buf: DmaBuf<'a>,
        plant: DurabilityPlant,
    },
    Writing {
        dir: Dir<'io, ReadWrite>,
        tmp: FileName,
        target: FileName,
        file: File<'io, Unflushed>,
        plant: DurabilityPlant,
    },
    Flushing {
        dir: Dir<'io, ReadWrite>,
        target: FileName,
    },
    ClosingBeforeRename {
        dir: Dir<'io, ReadWrite>,
        target: FileName,
        proof: Option<FlushedProof>,
        unsynced_from: Option<FileName>,
    },
    ClosingOnError {
        err: FsError,
    },
    Renaming {
        dir: Dir<'io, ReadWrite>,
        sync_dir: bool,
    },
    SyncingDir,
}

impl<'io, 'a> Machine for AtomicWrite<'io, 'a> {
    type Req = FsRequest<'io, 'a>;
    type Out = ();
    type Err = FsError;

    fn start(self, _cx: &mut ()) -> Turn<Self, Self::Req, Self::Out, Self::Err> {
        match self {
            AtomicWrite::Start { dir, tmp, target, buf, plant } => {
                let req = dir.open_write(OpenOpts { path: tmp.clone(), create: true, truncate: true });
                Turn::Ask {
                    request: FsRequest::OpenWrite(req),
                    next: AtomicWrite::Opening { dir, tmp, target, buf, plant },
                }
            }
            AtomicWrite::Opening { .. }
            | AtomicWrite::Writing { .. }
            | AtomicWrite::Flushing { .. }
            | AtomicWrite::ClosingBeforeRename { .. }
            | AtomicWrite::ClosingOnError { .. }
            | AtomicWrite::Renaming { .. }
            | AtomicWrite::SyncingDir => unreachable!(),
        }
    }

    fn resume(
        self,
        answer: FsAnswer<'io, 'a, '_>,
        _cx: &mut (),
    ) -> Turn<Self, Self::Req, Self::Out, Self::Err> {
        match (self, answer) {
            (
                AtomicWrite::Opening { dir, tmp, target, buf, plant },
                FsAnswer::OpenedWrite(Ok(file)),
            ) => {
                let req = file.write_from(WriteFromOpts { at: ByteOffset(0), buf });
                Turn::Ask {
                    request: FsRequest::WriteFrom(req),
                    next: AtomicWrite::Writing { dir, tmp, target, file, plant },
                }
            }
            (AtomicWrite::Opening { buf, .. }, FsAnswer::OpenedWrite(Err(e))) => {
                buf.release();
                Turn::Fail(e)
            }
            (
                AtomicWrite::Writing { dir, tmp, target, file, plant },
                FsAnswer::Written(Ok(buf)),
            ) => {
                buf.release();
                if plant == DurabilityPlant::SkipFlushAndSync {
                    Turn::Ask {
                        request: FsRequest::Close(file.close()),
                        next: AtomicWrite::ClosingBeforeRename {
                            dir,
                            target,
                            proof: None,
                            unsynced_from: Some(tmp),
                        },
                    }
                } else {
                    Turn::Ask {
                        request: FsRequest::Flush(file.flush()),
                        next: AtomicWrite::Flushing { dir, target },
                    }
                }
            }
            (AtomicWrite::Writing { file, .. }, FsAnswer::Written(Err(be))) => {
                be.buf.release();
                Turn::Ask {
                    request: FsRequest::Close(file.close()),
                    next: AtomicWrite::ClosingOnError { err: be.error },
                }
            }
            (AtomicWrite::Flushing { dir, target }, FsAnswer::Flushed(Ok((file, proof)))) => {
                Turn::Ask {
                    request: FsRequest::Close(file.close()),
                    next: AtomicWrite::ClosingBeforeRename {
                        dir,
                        target,
                        proof: Some(proof),
                        unsynced_from: None,
                    },
                }
            }
            (AtomicWrite::Flushing { .. }, FsAnswer::Flushed(Err((file, err)))) => Turn::Ask {
                request: FsRequest::Close(file.close()),
                next: AtomicWrite::ClosingOnError { err },
            },
            (
                AtomicWrite::ClosingBeforeRename { dir, target, proof, unsynced_from },
                FsAnswer::Closed(Ok(())),
            ) => {
                if let Some(flushed) = proof {
                    let req = dir.rename_flushed(RenameFlushedOpts { flushed, to: target });
                    Turn::Ask {
                        request: FsRequest::RenameFlushed(req),
                        next: AtomicWrite::Renaming { dir, sync_dir: true },
                    }
                } else {
                    let Some(from) = unsynced_from else { panic!("planted path") };
                    let req = dir.rename_unsynced(RenameUnsyncedOpts { from, to: target });
                    Turn::Ask {
                        request: FsRequest::RenameUnsynced(req),
                        next: AtomicWrite::Renaming { dir, sync_dir: false },
                    }
                }
            }
            (AtomicWrite::ClosingBeforeRename { .. }, FsAnswer::Closed(Err(e))) => Turn::Fail(e),
            (AtomicWrite::ClosingOnError { err }, FsAnswer::Closed(_)) => Turn::Fail(err),
            (AtomicWrite::Renaming { dir, sync_dir }, FsAnswer::Renamed(Ok(()))) => {
                if sync_dir {
                    Turn::Ask {
                        request: FsRequest::SyncDir(dir.sync_dir()),
                        next: AtomicWrite::SyncingDir,
                    }
                } else {
                    Turn::Done(())
                }
            }
            (AtomicWrite::Renaming { .. }, FsAnswer::Renamed(Err(e))) => Turn::Fail(e),
            (AtomicWrite::SyncingDir, FsAnswer::SyncedDir(Ok(()))) => Turn::Done(()),
            (AtomicWrite::SyncingDir, FsAnswer::SyncedDir(Err(e))) => Turn::Fail(e),
            (
                AtomicWrite::Start { .. }
                | AtomicWrite::Opening { .. }
                | AtomicWrite::Writing { .. }
                | AtomicWrite::Flushing { .. }
                | AtomicWrite::ClosingBeforeRename { .. }
                | AtomicWrite::ClosingOnError { .. }
                | AtomicWrite::Renaming { .. }
                | AtomicWrite::SyncingDir,
                answer,
            ) => unreachable!("answer does not match active waiting state: {answer:?}"),
        }
    }
}

/// The invariant: every committed `AtomicWrite` survives any subsequent `Sim::crash()` intact
/// (byte-for-byte equal to the committed payload), and every failed or crashed uncommitted write
/// leaves either the previous durable payload or absent—never torn bytes, and zero leaked
/// handles on normal exit.
fn run_durability_dst(plant: DurabilityPlant) {
    let h = heap();
    blaze_sim::check(Config::cases(120), |tape| {
        let seed = tape.next_u64("sim seed");
        let fail_rate = if tape.coin("faults") { 5 } else { 0 };
        let mut sim = Sim::new(seed, Faults { fail_one_in: fail_rate, ..Faults::default() });
        let tmp = some(FileName::new("state.tmp"));
        let target = some(FileName::new("state.bin"));

        let mut last_committed: Option<[u8; 1536]> = None;
        let rounds = 1 + tape.index(4, "rounds");
        let mut verdict: Result<(), Broke> = Ok(());

        for r in 0..rounds {
            // Use > 2 sectors (1536 bytes) so an unsynced crash tears sectors visibly.
            let byte = 0xA0 + ok(u8::try_from(r));
            let payload = [byte; 1536];
            with_brand(|brand| {
                let mut handler = SimHandler::new(&mut sim, TaskId(1), brand, h.alloc());
                let root = handler.root();
                let buf = DmaBuf::from_slice_in(&payload, h.alloc());
                let machine = AtomicWrite::Start {
                    dir: root,
                    tmp: tmp.clone(),
                    target: target.clone(),
                    buf,
                    plant,
                };
                let res = drive(&mut handler, &mut (), machine, DriveOpts { max_steps: 16 });
                // Normal exit must have ZERO leaked handles.
                if let Err(e) = handler.finish_task(ExitKind::Normal) {
                    verdict = Err(Broke::Oracle(format!("handle leak on normal exit: {e}")));
                    return;
                }
                if res.is_ok() {
                    last_committed = Some(payload);
                }
            });
            if verdict.is_err() {
                return verdict;
            }

            // Cut power after each round!
            sim.crash();
            let on_disk = sim.exists(&target).then(|| sim.contents(&target));
            if last_committed.as_ref() == Some(&payload) {
                // Round committed: disk MUST hold the exact new payload, never torn or rolled back.
                if on_disk.as_deref() != Some(payload.as_slice()) {
                    return Err(Broke::Oracle(format!(
                        "durability lost after crash in round {r}: expected {} bytes of {:#x}, got {:?}",
                        payload.len(),
                        payload[0],
                        on_disk.as_ref().map(|v| (v.len(), v.first().copied()))
                    )));
                }
            } else {
                // Round failed (e.g. injected fault during Write, Flush, Rename, or trailing SyncDir):
                // disk must hold EITHER the previous durable payload OR the full untorn new payload
                // (if Rename already landed before a trailing SyncDir fault)—NEVER torn bytes.
                let matches_prev = on_disk.as_deref() == last_committed.as_ref().map(|b| b.as_slice());
                let matches_full_new = on_disk.as_deref() == Some(payload.as_slice());
                if !matches_prev && !matches_full_new {
                    return Err(Broke::Oracle(format!(
                        "torn or corrupted state after failed round {r} crash: got {:?}",
                        on_disk.as_ref().map(|v| (v.len(), v.first().copied()))
                    )));
                }
                if matches_full_new {
                    last_committed = Some(payload);
                }
            }
        }
        Ok(())
    });
}

#[test]
fn atomic_write_typestate_durability_dst() {
    run_durability_dst(DurabilityPlant::None);
}

#[test]
#[should_panic(expected = "durability lost after crash")]
fn the_oracle_catches_unflushed_rename_on_crash() {
    run_durability_dst(DurabilityPlant::SkipFlushAndSync);
}

#[test]
fn absent_file_is_not_found_and_lent_read_enforces_cap_and_leak_fails_loudly() {
    let h = heap();
    let mut sim = Sim::new(7, Faults::default());
    let missing = some(FileName::new("does-not-exist.txt"));
    let existing = some(FileName::new("hello.txt"));

    with_brand(|brand| {
        let mut handler = SimHandler::new(&mut sim, TaskId(42), brand, h.alloc());
        let ro = handler.root().narrow_read_only();

        // 1. ReadAll on missing file returns FsError::NotFound, never empty!
        let req = FsRequest::ReadAll(ro.read_all(ReadAllOpts {
            path: missing.clone(),
            max: MaxBytes(1024),
            buf: DmaBuf::with_capacity_in(ByteLen(64), h.alloc()),
        }));
        let ans = handler.project(req, |answer| {
            let FsAnswer::ReadAll(res) = answer else { unreachable!() };
            res
        });
        match ans {
            Err(be) => {
                assert_eq!(be.error, FsError::NotFound { path: missing.clone() });
                be.buf.release();
            }
            Ok(_) => panic!("missing file must return NotFound, not empty"),
        }

        // 2. Create a file, leave it open, verify capped Read rejects > LENT_READ_MAX,
        //    and verify normal exit reports LeakedHandles loudly!
        let open_req = FsRequest::OpenWrite(handler.root().open_write(OpenOpts {
            path: existing.clone(),
            create: true,
            truncate: true,
        }));
        let file = handler.project(open_req, |answer| {
            let FsAnswer::OpenedWrite(Ok(f)) = answer else { unreachable!() };
            f
        });

        let too_big = FsRequest::Read(file.read(ReadOpts {
            at: ByteOffset(0),
            len: ByteLen(LENT_READ_MAX.0 + 1),
        }));
        let err = handler.project(too_big, |answer| {
            let FsAnswer::Read(Err(e)) = answer else { unreachable!() };
            e
        });
        assert_eq!(
            err,
            FsError::LimitExceeded {
                requested: u64::from(LENT_READ_MAX.0) + 1,
                max: u64::from(LENT_READ_MAX.0),
            }
        );

        // Deliberately forget to close `file` (raw id leak test) -> normal exit MUST fail loudly!
        let _leaked_id = file.into_id();
        assert!(matches!(
            handler.finish_task(ExitKind::Normal),
            Err(SimHandlerError::LeakedHandles(l)) if l.task == TaskId(42) && l.count == 1
        ));
    });
}

// ---------------------------------------------------------------------------
// Wave 2: Network echo machine & Lock/FS/Host tests over `DriverHandler<Sim>`
// ---------------------------------------------------------------------------

/// Linear network echo machine over `IoRequest`:
/// `Listen -> Connect -> Accept -> SendFrom(client) -> RecvInto(server) -> SendFrom(server) -> RecvInto(client) -> CloseConn(client) -> CloseConn(server) -> Unlisten`
enum NetEchoMachine<'io, 'a> {
    Start {
        addr: Address,
        payload: DmaBuf<'a>,
        alloc: Alloc<'a>,
    },
    Listening {
        addr: Address,
        payload: DmaBuf<'a>,
        alloc: Alloc<'a>,
    },
    Connecting {
        listener: Listener<'io>,
        payload: DmaBuf<'a>,
        alloc: Alloc<'a>,
    },
    Accepting {
        listener: Listener<'io>,
        client: ConnHandle<'io>,
        payload: DmaBuf<'a>,
        alloc: Alloc<'a>,
    },
    ClientSending {
        listener: Listener<'io>,
        client: ConnHandle<'io>,
        server: ConnHandle<'io>,
        expected_len: usize,
        alloc: Alloc<'a>,
    },
    ServerRecving {
        listener: Listener<'io>,
        client: ConnHandle<'io>,
        server: ConnHandle<'io>,
        expected_len: usize,
    },
    ServerSending {
        listener: Listener<'io>,
        client: ConnHandle<'io>,
        server: ConnHandle<'io>,
        expected_len: usize,
    },
    ClientRecving {
        listener: Listener<'io>,
        client: ConnHandle<'io>,
        server: ConnHandle<'io>,
    },
    ClosingClient {
        listener: Listener<'io>,
        server: ConnHandle<'io>,
        received: DmaBuf<'a>,
    },
    ClosingServer {
        listener: Listener<'io>,
        received: DmaBuf<'a>,
    },
    Unlistening {
        received: DmaBuf<'a>,
    },
}

impl<'io, 'a> Machine for NetEchoMachine<'io, 'a> {
    type Req = IoRequest<'io, 'a>;
    type Out = DmaBuf<'a>;
    type Err = NetError;

    fn start(self, _cx: &mut ()) -> Turn<Self, Self::Req, Self::Out, Self::Err> {
        match self {
            NetEchoMachine::Start { addr, payload, alloc } => Turn::Ask {
                request: IoRequest::Listen(Listen::new(ListenOpts { addr: addr.clone() })),
                next: NetEchoMachine::Listening { addr, payload, alloc },
            },
            NetEchoMachine::Listening { .. }
            | NetEchoMachine::Connecting { .. }
            | NetEchoMachine::Accepting { .. }
            | NetEchoMachine::ClientSending { .. }
            | NetEchoMachine::ServerRecving { .. }
            | NetEchoMachine::ServerSending { .. }
            | NetEchoMachine::ClientRecving { .. }
            | NetEchoMachine::ClosingClient { .. }
            | NetEchoMachine::ClosingServer { .. }
            | NetEchoMachine::Unlistening { .. } => unreachable!(),
        }
    }

    fn resume(
        self,
        answer: IoAnswer<'io, 'a, '_>,
        _cx: &mut (),
    ) -> Turn<Self, Self::Req, Self::Out, Self::Err> {
        match (self, answer) {
            (
                NetEchoMachine::Listening { addr, payload, alloc },
                IoAnswer::Listened(Ok(listener)),
            ) => Turn::Ask {
                request: IoRequest::Connect(Connect::new(ConnectOpts { addr })),
                next: NetEchoMachine::Connecting { listener, payload, alloc },
            },
            (NetEchoMachine::Listening { payload, .. }, IoAnswer::Listened(Err(e))) => {
                payload.release();
                Turn::Fail(e)
            }
            (
                NetEchoMachine::Connecting { listener, payload, alloc },
                IoAnswer::Connected(Ok(client)),
            ) => {
                let req = listener.accept();
                Turn::Ask {
                    request: IoRequest::Accept(req),
                    next: NetEchoMachine::Accepting { listener, client, payload, alloc },
                }
            }
            (
                NetEchoMachine::Accepting { listener, client, payload, alloc },
                IoAnswer::Accepted(Ok(server)),
            ) => {
                let expected_len = payload.len();
                let req = client.send_from(SendFromOpts { buf: payload });
                Turn::Ask {
                    request: IoRequest::SendFrom(req),
                    next: NetEchoMachine::ClientSending {
                        listener,
                        client,
                        server,
                        expected_len,
                        alloc,
                    },
                }
            }
            (
                NetEchoMachine::ClientSending { listener, client, server, expected_len, alloc },
                IoAnswer::Sent(Ok(buf)),
            ) => {
                buf.release();
                let mut rx = DmaBuf::with_capacity_in(ByteLen(ok(u32::try_from(expected_len))), alloc);
                rx.resize_zero(expected_len);
                let req = server.recv_into(RecvIntoOpts { buf: rx });
                Turn::Ask {
                    request: IoRequest::RecvInto(req),
                    next: NetEchoMachine::ServerRecving { listener, client, server, expected_len },
                }
            }
            (
                NetEchoMachine::ServerRecving { listener, client, server, expected_len },
                IoAnswer::Recved(Ok(filled)),
            ) => {
                assert_eq!(ok(usize::try_from(filled.filled.0)), expected_len);
                let req = server.send_from(SendFromOpts { buf: filled.buf });
                Turn::Ask {
                    request: IoRequest::SendFrom(req),
                    next: NetEchoMachine::ServerSending { listener, client, server, expected_len },
                }
            }
            (
                NetEchoMachine::ServerSending { listener, client, server, expected_len },
                IoAnswer::Sent(Ok(mut buf)),
            ) => {
                buf.resize_zero(expected_len);
                let req = client.recv_into(RecvIntoOpts { buf });
                Turn::Ask {
                    request: IoRequest::RecvInto(req),
                    next: NetEchoMachine::ClientRecving { listener, client, server },
                }
            }
            (
                NetEchoMachine::ClientRecving { listener, client, server },
                IoAnswer::Recved(Ok(filled)),
            ) => Turn::Ask {
                request: IoRequest::CloseConn(client.close()),
                next: NetEchoMachine::ClosingClient { listener, server, received: filled.buf },
            },
            (
                NetEchoMachine::ClosingClient { listener, server, received },
                IoAnswer::ClosedConn(Ok(())),
            ) => Turn::Ask {
                request: IoRequest::CloseConn(server.close()),
                next: NetEchoMachine::ClosingServer { listener, received },
            },
            (
                NetEchoMachine::ClosingServer { listener, received },
                IoAnswer::ClosedConn(Ok(())),
            ) => Turn::Ask {
                request: IoRequest::Unlisten(listener.unlisten()),
                next: NetEchoMachine::Unlistening { received },
            },
            (NetEchoMachine::Unlistening { received }, IoAnswer::Unlistened(Ok(()))) => {
                Turn::Done(received)
            }
            (_, ans) => panic!("unexpected NetEchoMachine answer: {ans:?}"),
        }
    }
}

#[test]
fn net_echo_machine_over_sim_driver_handler() {
    let h = heap();
    blaze_sim::check(Config::cases(32), |tape| {
        let seed = tape.next_u64("sim seed");
        let len = 1 + tape.index(256, "payload_len");
        let fill_byte = ok(u8::try_from(tape.below(255, "fill_byte"))).wrapping_add(1);
        let bytes: [u8; 256] = core::array::from_fn(|i| fill_byte.wrapping_add(ok(u8::try_from(i))));
        let expected = &bytes[..len];

        let mut sim = Sim::new(seed, Faults::default());
        let addr = Address::Unix(some(FileName::new("echo.sock")));
        let mut verdict: Result<(), Broke> = Ok(());

        with_brand(|brand| {
            let mut handler: DriverHandler<'_, '_, Sim> =
                DriverHandler::new(&mut sim, TaskId(7), brand, h.alloc());
            let payload = DmaBuf::from_slice_in(expected, h.alloc());
            let machine = NetEchoMachine::Start { addr: addr.clone(), payload, alloc: h.alloc() };
            match drive(&mut handler, &mut (), machine, DriveOpts { max_steps: 32 }) {
                Ok(echoed) => {
                    if echoed.as_slice() != expected {
                        verdict = Err(Broke::Oracle(format!(
                            "echo mismatch: expected {} bytes, got {} bytes",
                            expected.len(),
                            echoed.len()
                        )));
                    }
                    echoed.release();
                }
                Err(e) => {
                    verdict = Err(Broke::Oracle(format!("echo machine failed: {e}")));
                }
            }

            if verdict.is_ok() {
                if let Err(e) = handler.finish_task(ExitKind::Normal) {
                    verdict = Err(Broke::Oracle(format!("leaked handles after clean echo: {e}")));
                }
            }
        });
        verdict
    });

    // Also verify Cancelled exit reclaims an open Listener + Conn cleanly in the driver.
    let mut sim = Sim::new(99, Faults::default());
    let addr = Address::Unix(some(FileName::new("cancel.sock")));
    with_brand(|brand| {
        let mut handler: DriverHandler<'_, '_, Sim> =
            DriverHandler::new(&mut sim, TaskId(8), brand, h.alloc());
        let listener = handler.project(
            IoRequest::Listen(Listen::new(ListenOpts { addr: addr.clone() })),
            |answer| {
                let IoAnswer::Listened(Ok(l)) = answer else { unreachable!() };
                l
            },
        );
        let client = handler.project(
            IoRequest::Connect(Connect::new(ConnectOpts { addr: addr.clone() })),
            |answer| {
                let IoAnswer::Connected(Ok(c)) = answer else { unreachable!() };
                c
            },
        );
        let _leaked_listener = listener.into_id();
        let _leaked_conn = client.into_id();
        let reclaimed = ok(handler.finish_task(ExitKind::Cancelled));
        assert_eq!(reclaimed, 2);
    });
}

fn exclusive_lock<'io>(handler: &mut SimHandler<'io, '_>, path: &FileName) -> LockOutcome<'io> {
    let lock = handler.root().lock(LockOpts { path: path.clone(), mode: LockMode::Exclusive });
    ok(handler.project(
        IoRequest::Lock(lock),
        |answer| {
            let IoAnswer::Locked(r) = answer else { unreachable!() };
            r
        },
    ))
}

fn expect_contended(handler: &mut SimHandler<'_, '_>, path: &FileName, message: &str) {
    match exclusive_lock(handler, path) {
        LockOutcome::Contended => {}
        LockOutcome::Acquired(lock) => {
            let _ = handler.perform(IoRequest::Unlock(lock.unlock()), |p| {
                let Perform::Answered(IoAnswer::Unlocked(r)) = p else { unreachable!() };
                r
            });
            panic!("{message}");
        }
    }
}

#[test]
fn lock_contention_and_unlock_and_fs_ops_over_sim() {
    let h = heap();
    let mut sim = Sim::new(12345, Faults::default());
    let sub_dir = some(FileName::new("work"));
    let data_file = some(FileName::new("work/data.bin"));
    let copy_file = some(FileName::new("work/copy.bin"));
    let lock_file = some(FileName::new("work/state.lock"));

    // Another process holds the lock initially.
    sim.hold_lock(&lock_file, LockMode::Exclusive);

    with_brand(|brand| {
        let mut handler: DriverHandler<'_, '_, Sim> =
            DriverHandler::new(&mut sim, TaskId(11), brand, h.alloc());
        let root = handler.root();

        // 1. MakeDir
        let made = handler.project(
            IoRequest::MakeDir(root.make_dir(sub_dir.clone())),
            |answer| {
                let IoAnswer::MadeDir(r) = answer else { unreachable!() };
                r
            },
        );
        assert_eq!(made, Ok(()));

        // 2. WriteDurable
        let payload = b"hello-blaze-wave2-payload";
        let written = ok(handler.project(
            IoRequest::WriteDurable(root.write_durable(WriteDurableOpts {
                path: data_file.clone(),
                buf: DmaBuf::from_slice_in(payload, h.alloc()),
            })),
            |answer| {
                let IoAnswer::WrittenDurable(r) = answer else { unreachable!() };
                r
            },
        ));
        written.release();

        // 3. Stat on existing & missing file
        let Some(meta) = ok(handler.project(
            IoRequest::Stat(root.stat(data_file.clone())),
            |answer| {
                let IoAnswer::Stat(r) = answer else { unreachable!() };
                r
            },
        )) else { panic!("data_file must exist") };
        assert_eq!(meta.len, ok(u64::try_from(payload.len())));
        assert!(!meta.dir);

        // 4. CopyData + Truncate
        let copied = ok(handler.project(
            IoRequest::CopyData(root.copy_data(CopyDataOpts {
                from: data_file.clone(),
                to: copy_file.clone(),
            })),
            |answer| {
                let IoAnswer::CopiedData(r) = answer else { unreachable!() };
                r
            },
        ));
        assert_eq!(copied, ByteOffset(ok(u64::try_from(payload.len()))));

        let opened_copy = ok(handler.project(
            IoRequest::OpenWrite(root.open_write(OpenOpts {
                path: copy_file.clone(),
                create: false,
                truncate: false,
            })),
            |answer| {
                let IoAnswer::OpenedWrite(r) = answer else { unreachable!() };
                r
            },
        ));
        let trunc_res = handler.project(
            IoRequest::Truncate(opened_copy.truncate(TruncateOpts { len: ByteOffset(5) })),
            |answer| {
                let IoAnswer::Truncated(r) = answer else { unreachable!() };
                r
            },
        );
        assert_eq!(trunc_res, Ok(()));
        let closed = handler.project(
            IoRequest::Close(opened_copy.close()),
            |answer| {
                let IoAnswer::Closed(r) = answer else { unreachable!() };
                r
            },
        );
        assert_eq!(closed, Ok(()));

        let Some(copy_meta) = ok(handler.project(
            IoRequest::Stat(root.stat(copy_file.clone())),
            |answer| {
                let IoAnswer::Stat(r) = answer else { unreachable!() };
                r
            },
        )) else { panic!("copy_file must exist") };
        assert_eq!(copy_meta.len, 5);

        // 5. List via Effect::Entries
        let listing = ok(handler.project(
            IoRequest::List(root.list(ListOpts { dir: DirName::Named(sub_dir.clone()) })),
            |answer| {
                let IoAnswer::Listed(r) = answer else { unreachable!() };
                r
            },
        ));
        assert_eq!(listing.len(), 2);
        assert!(listing.find("copy.bin").is_some());
        assert!(listing.find("data.bin").is_some());

        // 6. Lock contended while `sim.hold_lock` holds it!
        expect_contended(
            &mut handler,
            &lock_file,
            "lock must be contended while sim.hold_lock holds it",
        );

        // Release outside lock -> now Lock succeeds!
        handler.sim_mut().release_lock(&lock_file);
        let lock_handle = match exclusive_lock(&mut handler, &lock_file) {
            LockOutcome::Acquired(h) => h,
            LockOutcome::Contended => panic!("expected lock to be acquired after release"),
        };

        // Second exclusive lock on same file while we hold it must also contend.
        expect_contended(
            &mut handler,
            &lock_file,
            "second exclusive lock on same file while we hold it must contend",
        );

        // Unlock cleanly.
        let unlocked = handler.project(
            IoRequest::Unlock(lock_handle.unlock()),
            |answer| {
                let IoAnswer::Unlocked(r) = answer else { unreachable!() };
                r
            },
        );
        assert_eq!(unlocked, Ok(()));

        // 7. Remove files and RemoveDir
        for path in [&data_file, &copy_file, &lock_file] {
            let rm = handler.project(
                IoRequest::Remove(root.remove(path.clone())),
                |answer| {
                    let IoAnswer::Removed(r) = answer else { unreachable!() };
                    r
                },
            );
            assert_eq!(rm, Ok(()));
        }
        let rmdir = handler.project(
            IoRequest::RemoveDir(root.remove_dir(sub_dir.clone())),
            |answer| {
                let IoAnswer::RemovedDir(r) = answer else { unreachable!() };
                r
            },
        );
        assert_eq!(rmdir, Ok(()));
        let gone = ok(handler.project(
            IoRequest::Stat(root.stat(data_file.clone())),
            |answer| {
                let IoAnswer::Stat(r) = answer else { unreachable!() };
                r
            },
        ));
        assert!(gone.is_none());

        // 8. Sleep advances virtual clock
        let before = handler.driver().now();
        handler.project(
            IoRequest::Sleep(Sleep::new(SleepOpts { after: Duration::from_millis(25) })),
            |answer| {
                let IoAnswer::Slept = answer else { unreachable!() };
                ()
            },
        );
        let after = handler.driver().now();
        assert!(after.saturating_sub(before) >= Duration::from_millis(25));

        // 9. FillRandom fills caller DMA buffer and enforces RANDOM_MOST cap
        let mut rbuf = DmaBuf::with_capacity_in(ByteLen(32), h.alloc());
        rbuf.resize_zero(32);
        let filled_rng = ok(handler.project(
            IoRequest::FillRandom(FillRandom::new(FillRandomOpts { buf: rbuf })),
            |answer| {
                let IoAnswer::FilledRandom(r) = answer else { unreachable!() };
                r
            },
        ));
        assert_eq!(filled_rng.len(), 32);
        assert!(filled_rng.as_slice().iter().any(|&b| b != 0));
        filled_rng.release();

        let over_cap = DmaBuf::with_capacity_in(ByteLen(ok(u32::try_from(RANDOM_MOST + 1))), h.alloc());
        let cap_err = handler.project(
            IoRequest::FillRandom(FillRandom::new(FillRandomOpts { buf: over_cap })),
            |answer| {
                let IoAnswer::FilledRandom(Err(be)) = answer else { unreachable!() };
                be
            },
        );
        assert_eq!(
            cap_err.error,
            FsError::LimitExceeded {
                requested: ok(u64::try_from(RANDOM_MOST + 1)),
                max: ok(u64::try_from(RANDOM_MOST)),
            }
        );
        cap_err.buf.release();

        // Clean normal exit with zero leaked handles.
        assert_eq!(handler.finish_task(ExitKind::Normal), Ok(0));
    });

    // 10. Loud LeakedHandles if a Lock<'io> AND a Conn<'io> are leaked on normal exit!
    let leak_addr = Address::Unix(some(FileName::new("leak.sock")));
    let leak_lock_path = some(FileName::new("leaked.lock"));
    with_brand(|brand| {
        let mut handler: DriverHandler<'_, '_, Sim> =
            DriverHandler::new(&mut sim, TaskId(77), brand, h.alloc());
        let root = handler.root();

        let lock_handle = match handler.project(
            IoRequest::Lock(root.lock(LockOpts {
                path: leak_lock_path.clone(),
                mode: LockMode::Exclusive,
            })),
            |answer| {
                let IoAnswer::Locked(Ok(o)) = answer else { unreachable!() };
                o
            },
        ) {
            LockOutcome::Acquired(h) => h,
            LockOutcome::Contended => panic!("lock should be free"),
        };

        let listener = handler.project(
            IoRequest::Listen(Listen::new(ListenOpts { addr: leak_addr.clone() })),
            |answer| {
                let IoAnswer::Listened(Ok(l)) = answer else { unreachable!() };
                l
            },
        );
        let conn = handler.project(
            IoRequest::Connect(Connect::new(ConnectOpts { addr: leak_addr.clone() })),
            |answer| {
                let IoAnswer::Connected(Ok(c)) = answer else { unreachable!() };
                c
            },
        );

        // Unlisten properly, but deliberately leak BOTH `lock_handle` and `conn`!
        handler.project(
            IoRequest::Unlisten(listener.unlisten()),
            |answer| {
                let IoAnswer::Unlistened(Ok(())) = answer else { unreachable!() };
                ()
            },
        );

        let _leaked_lock = lock_handle.into_id();
        let _leaked_conn = conn.into_id();

        assert!(matches!(
            handler.finish_task(ExitKind::Normal),
            Err(DriverHandlerError::LeakedHandles(l)) if l.task == TaskId(77) && l.count == 2
        ));
    });
}

#[test]
fn fixed_buf_index_and_fixed_file_slot_survive_io_round_trip() {
    let h = heap();
    let mut sim = Sim::new(42, Faults::default());
    let path = some(FileName::new("fixed-ring.bin"));
    let payload = b"zero-copy-io-uring-fixed-buffer";

    with_brand(|brand| {
        let mut handler = SimHandler::new(&mut sim, TaskId(99), brand, h.alloc());
        let root = handler.root();

        let file = ok(handler.answered(root.open_write(OpenOpts { path: path.clone(), create: true, truncate: true })));

        assert_eq!(file.fixed_file_slot(), FixedFileSlot(file.id().slot()));

        let unregistered = DmaBuf::from_slice_in(payload, h.alloc());
        assert_eq!(unregistered.registered_index(), None);
        assert!(!unregistered.is_registered());

        let buf = unregistered.with_registered_index(FixedBufIndex(7));
        assert_eq!(buf.registered_index(), Some(FixedBufIndex(7)));
        assert!(buf.is_registered());

        let mut buf = ok(handler.answered(file.write_from(WriteFromOpts { at: ByteOffset(0), buf })));
        assert_eq!(buf.registered_index(), Some(FixedBufIndex(7)));
        assert!(buf.is_registered());

        let (flushed, _proof) = ok(handler.answered(file.flush()));
        assert_eq!(flushed.fixed_file_slot(), FixedFileSlot(flushed.id().slot()));

        buf.resize_zero(payload.len());
        assert_eq!(buf.registered_index(), Some(FixedBufIndex(7)));

        let filled = ok(handler.answered(flushed.read_into(ReadIntoOpts { at: ByteOffset(0), buf })));
        assert_eq!(filled.filled, ByteLen(ok(u32::try_from(payload.len()))));
        assert_eq!(filled.buf.as_slice(), payload);
        assert_eq!(filled.buf.registered_index(), Some(FixedBufIndex(7)));
        assert!(filled.buf.is_registered());
        filled.buf.release();

        let closed = handler.answered(flushed.close());
        assert_eq!(closed, Ok(()));
        assert_eq!(handler.finish_task(ExitKind::Normal), Ok(0));
    });
}

#[test]
fn chained_write_flush_and_rename_sync_short_circuit_on_error_and_commit_on_ok() {
    let h = heap();
    let mut sim = Sim::new(2026, Faults::default());
    let dir_name = some(FileName::new("chain"));
    let tmp = some(FileName::new("chain/commit.tmp"));
    let target = some(FileName::new("chain/commit.bin"));
    let ro_path = some(FileName::new("chain/readonly.bin"));
    let sc_path = some(FileName::new("chain/shortcircuit.bin"));
    let payload = [0x5Au8; 1536];

    // 1. Success path: `Chain<WriteFrom, Flush>` followed by `Chain<RenameFlushed, SyncDir>`.
    with_brand(|brand| {
        let mut handler = SimHandler::new(&mut sim, TaskId(101), brand, h.alloc());
        let root = handler.root();

        let made = handler.answered(root.make_dir(dir_name.clone()));
        assert_eq!(made, Ok(()));

        // Seed a file we will later open read-only for the short-circuit check.
        let seed_buf = ok(handler.answered(
            root.write_durable(WriteDurableOpts {
                path: ro_path.clone(),
                buf: DmaBuf::from_slice_in(b"immutable", h.alloc()),
            }),
        ));
        seed_buf.release();

        let file = ok(handler.answered(root.open_write(OpenOpts { path: tmp.clone(), create: true, truncate: true })));

        let write_req = file.write_from(WriteFromOpts {
            at: ByteOffset(0),
            buf: DmaBuf::from_slice_in(&payload, h.alloc()),
        });
        let flush_req = file.flush();
        let outcome = handler.answered(Chain::new(write_req, flush_req));

        let (flushed_file, proof) = match outcome {
            ChainOutcome::Both(Ok(buf), Ok((flushed, proof))) => {
                buf.release();
                (flushed, proof)
            }
            other => panic!("expected ChainOutcome::Both(Ok, Ok), got {other:?}"),
        };

        let closed = handler.answered(flushed_file.close());
        assert_eq!(closed, Ok(()));

        let rename_sync = Chain::new(
            root.rename_flushed(RenameFlushedOpts { flushed: proof, to: target.clone() }),
            root.sync_dir(),
        );
        let commit_out = handler.answered(rename_sync);
        assert_eq!(commit_out, ChainOutcome::Both(Ok(()), Ok(())));

        assert_eq!(handler.finish_task(ExitKind::Normal), Ok(0));
    });

    // Power cut: committed bytes & name MUST survive intact.
    sim.crash();
    assert_eq!(sim.exists(&target).then(|| sim.contents(&target)).as_deref(), Some(payload.as_slice()));

    // 2. Short-circuit paths: hold all syncs under `chain/` so if `Flush` ever ran, it would
    //    either stall or increment `sim.held_syncs()`.
    sim.hold_syncs(dir_name.clone());
    with_brand(|brand| {
        let mut handler = SimHandler::new(&mut sim, TaskId(102), brand, h.alloc());
        let root = handler.root();

        // 2a. `Chain<WriteFrom, Flush>` short-circuits on a read-only handle (`Flush` NOT run).
        let ro_file = ok(handler.answered(root.narrow_read_only().open_read(ro_path.clone())));
        let rw_file = ok(handler.answered(root.open_write(OpenOpts { path: sc_path.clone(), create: true, truncate: true })));

        let bad_write = WriteFrom {
            file: ro_file.id(),
            at: ByteOffset(0),
            buf: DmaBuf::from_slice_in(b"should-fail", h.alloc()),
        };
        let sc_out = handler.answered(Chain::new(bad_write, rw_file.flush()));
        match sc_out {
            ChainOutcome::FirstOnly(Err(be)) => {
                assert!(matches!(be.error, FsError::Io { .. }));
                be.buf.release();
            }
            other => {
                panic!("expected ChainOutcome::FirstOnly(Err) on read-only write, got {other:?}")
            }
        }
        assert_eq!(handler.driver().held_syncs(), 0, "Flush must NOT run on WriteFrom error");

        let closed_ro = handler.answered(ro_file.close());
        assert_eq!(closed_ro, Ok(()));

        // 2b. `Chain<WriteFrom, Flush>` short-circuits on a stale handle (`Flush` NOT run).
        let to_close = ok(handler.answered(root.open_write(OpenOpts { path: sc_path.clone(), create: true, truncate: false })));
        let stale_id = to_close.id();
        let closed_tmp = handler.answered(to_close.close());
        assert_eq!(closed_tmp, Ok(()));

        let rw_file2 = ok(handler.answered(root.open_write(OpenOpts { path: sc_path.clone(), create: true, truncate: false })));
        let stale_write = WriteFrom {
            file: stale_id,
            at: ByteOffset(0),
            buf: DmaBuf::from_slice_in(b"stale", h.alloc()),
        };
        let stale_out = handler.answered(Chain::new(stale_write, rw_file2.flush()));
        match stale_out {
            ChainOutcome::FirstOnly(Err(be)) => {
                assert!(matches!(be.error, FsError::StaleHandle(_)));
                be.buf.release();
            }
            other => panic!("expected ChainOutcome::FirstOnly(Err(StaleHandle)), got {other:?}"),
        }
        assert_eq!(handler.driver().held_syncs(), 0, "Flush must NOT run on stale WriteFrom");

        // 2c. `Chain<RenameFlushed, SyncDir>` short-circuits when `RenameFlushed` fails on stale dir.
        let stale_dir: Dir<'_, ReadWrite> =
            Dir::from_id(Handle::new(99, NonZeroU32::MIN, brand));
        let bad_rename = stale_dir.rename_flushed(RenameFlushedOpts {
            flushed: FlushedProof { path: tmp.clone() },
            to: target.clone(),
        });
        let rename_sc = handler.answered(Chain::new(bad_rename, root.sync_dir()));
        assert!(matches!(rename_sc, ChainOutcome::FirstOnly(Err(FsError::StaleHandle(_)))));

        assert_eq!(handler.finish_task(ExitKind::Normal), Ok(0));
    });
}

#[test]
fn batched_stat_fanout_submits_all_and_returns_exact_indices() {
    let h = heap();
    let mut sim = Sim::new(4040, Faults::default());
    let files: [(FileName, usize); 4] = [
        (some(FileName::new("b0.bin")), 11),
        (some(FileName::new("b1.bin")), 29),
        (some(FileName::new("b2.bin")), 73),
        (some(FileName::new("b3.bin")), 128),
    ];
    let missing = some(FileName::new("missing.bin"));

    with_brand(|brand| {
        let mut handler = SimHandler::new(&mut sim, TaskId(201), brand, h.alloc());
        let root = handler.root();

        // Create 4 files with distinct sizes.
        for (i, (path, size)) in files.iter().enumerate() {
            let data = [0x10 + ok(u8::try_from(i)); 128];
            let buf = ok(handler.answered(
                root.write_durable(WriteDurableOpts {
                    path: path.clone(),
                    buf: DmaBuf::from_slice_in(&data[..*size], h.alloc()),
                }),
            ));
            buf.release();
        }

        // Submit a `Batch<Stat, 8>` with 5 entries: 4 existing + 1 missing (at slot 2).
        let mut batch: Batch<Stat<'_>, 8> = Batch::new();
        assert_eq!(ok(batch.try_push(root.stat(files[0].0.clone()))), 0);
        assert_eq!(ok(batch.try_push(root.stat(files[1].0.clone()))), 1);
        assert_eq!(ok(batch.try_push(root.stat(missing.clone()))), 2);
        assert_eq!(ok(batch.try_push(root.stat(files[2].0.clone()))), 3);
        assert_eq!(ok(batch.try_push(root.stat(files[3].0.clone()))), 4);
        assert_eq!(batch.len(), 5);

        let ready = handler.answered(batch);
        assert_eq!(ready.len(), 5);

        let expected: [Option<u64>; 5] = [
            Some(ok(u64::try_from(files[0].1))),
            Some(ok(u64::try_from(files[1].1))),
            None,
            Some(ok(u64::try_from(files[2].1))),
            Some(ok(u64::try_from(files[3].1))),
        ];
        let mut seen = [false; 5];
        for entry in ready.iter() {
            let idx = usize::from(entry.index);
            assert!(idx < 5, "unexpected batch index {idx}");
            assert!(!seen[idx], "duplicate batch index {idx}");
            seen[idx] = true;
            match (&entry.answer, expected[idx]) {
                (Ok(Some(meta)), Some(exp_len)) => {
                    assert_eq!(meta.len, exp_len, "size mismatch at slot {idx}");
                    assert!(!meta.dir);
                }
                (Ok(None), None) => {}
                (got, exp) => panic!("slot {idx}: expected {exp:?}, got {got:?}"),
            }
        }
        assert!(seen.iter().all(|&s| s), "missing batch slot completion");

        // Also verify a batch containing a stale Dir handle records `StaleHandle` without stalling
        // while valid entries in the same batch complete cleanly.
        let stale_dir: Dir<'_, ReadWrite> =
            Dir::from_id(Handle::new(77, NonZeroU32::MIN, brand));
        let mut mixed: Batch<Stat<'_>, 4> = Batch::new();
        assert_eq!(ok(mixed.try_push(stale_dir.stat(files[0].0.clone()))), 0);
        assert_eq!(ok(mixed.try_push(root.stat(files[0].0.clone()))), 1);
        let mixed_ready = handler.answered(mixed);
        assert_eq!(mixed_ready.len(), 2);
        let mut saw_stale = false;
        let mut saw_valid = false;
        for entry in mixed_ready.iter() {
            match entry.index {
                0 => {
                    assert!(matches!(entry.answer, Err(FsError::StaleHandle(_))));
                    saw_stale = true;
                }
                1 => {
                    let meta = some(ok(entry.answer.as_ref()).as_ref());
                    assert_eq!(meta.len, ok(u64::try_from(files[0].1)));
                    saw_valid = true;
                }
                other => panic!("unexpected index {other}"),
            }
        }
        assert!(saw_stale && saw_valid);

        assert_eq!(handler.finish_task(ExitKind::Normal), Ok(0));
    });
}

#[test]
fn uring_sqe_plan_sets_fixed_file_fixed_buf_and_io_link_with_planted_controls() {
    use super::{
        DirectFsHandler, InMemoryDirectFs, PlannedSqe, ReadInto, SqeFlags, SqeOpcode, SqePlanPlant,
        UringSqePlan, plan_batch_stat, plan_batch_stat_with, plan_chain_write_flush,
        plan_chain_write_flush_with, plan_flush, plan_flush_with, plan_read_into,
        plan_read_into_with, plan_write_from, plan_write_from_with,
    };

    let h = heap();
    let mut fs = InMemoryDirectFs::new(h.alloc());
    let path = some(FileName::new("sqe-plan.bin"));

    with_brand(|brand| {
        let mut handler = DirectFsHandler::new(&mut fs, TaskId(300), brand, h.alloc());
        let root = handler.root();

        let file = ok(handler.answered(root.open_write(OpenOpts { path: path.clone(), create: true, truncate: true })));
        let expected_slot = file.fixed_file_slot();

        // 1. Unregistered vs registered `ReadInto` SQE planning.
        let unreg_read = file.read_into(ReadIntoOpts {
            at: ByteOffset(64),
            buf: DmaBuf::with_capacity_in(ByteLen(128), h.alloc()),
        });
        assert_eq!(
            plan_read_into(&unreg_read),
            PlannedSqe {
                opcode: SqeOpcode::Read,
                flags: SqeFlags::FIXED_FILE,
                fd_slot: Some(expected_slot),
                buf_index: None,
                offset: 64,
                len: 128,
            }
        );
        let ReadInto { buf: unreg_read_buf, .. } = unreg_read;
        unreg_read_buf.release();

        let reg_read = file.read_into(ReadIntoOpts {
            at: ByteOffset(512),
            buf: DmaBuf::with_capacity_in(ByteLen(256), h.alloc())
                .with_registered_index(FixedBufIndex(3)),
        });
        let planned_reg_read = UringSqePlan::plan_read_into(&reg_read);
        assert_eq!(
            planned_reg_read,
            PlannedSqe {
                opcode: SqeOpcode::ReadFixed,
                flags: SqeFlags::FIXED_FILE,
                fd_slot: Some(expected_slot),
                buf_index: Some(FixedBufIndex(3)),
                offset: 512,
                len: 256,
            }
        );

        // Planted control: `SkipFixedBufOpcode` degrades `ReadFixed` -> `Read` with `buf_index: None`.
        let planted_no_fixed_buf_read =
            plan_read_into_with(&reg_read, SqePlanPlant::SkipFixedBufOpcode);
        assert_eq!(planted_no_fixed_buf_read.opcode, SqeOpcode::Read);
        assert_eq!(planted_no_fixed_buf_read.buf_index, None);

        // Planted control: `SkipFixedFileFlag` drops `IOSQE_FIXED_FILE`.
        let planted_no_fixed_file_read =
            plan_read_into_with(&reg_read, SqePlanPlant::SkipFixedFileFlag);
        assert!(!planted_no_fixed_file_read.flags.contains(SqeFlags::FIXED_FILE));

        let ReadInto { buf: reg_read_buf, .. } = reg_read;
        reg_read_buf.release();

        // 2. Unregistered vs registered `WriteFrom` SQE planning.
        let unreg_write = file.write_from(WriteFromOpts {
            at: ByteOffset(16),
            buf: DmaBuf::from_slice_in(b"unregistered-io", h.alloc()),
        });
        assert_eq!(
            plan_write_from(&unreg_write),
            PlannedSqe {
                opcode: SqeOpcode::Write,
                flags: SqeFlags::FIXED_FILE,
                fd_slot: Some(expected_slot),
                buf_index: None,
                offset: 16,
                len: 15,
            }
        );
        let WriteFrom { buf: unreg_write_buf, .. } = unreg_write;
        unreg_write_buf.release();

        let reg_write = file.write_from(WriteFromOpts {
            at: ByteOffset(0),
            buf: DmaBuf::from_slice_in(b"fixed-buf-write", h.alloc())
                .with_registered_index(FixedBufIndex(5)),
        });
        assert_eq!(
            plan_write_from(&reg_write),
            PlannedSqe {
                opcode: SqeOpcode::WriteFixed,
                flags: SqeFlags::FIXED_FILE,
                fd_slot: Some(expected_slot),
                buf_index: Some(FixedBufIndex(5)),
                offset: 0,
                len: 15,
            }
        );
        let planted_no_fixed_buf_write =
            plan_write_from_with(&reg_write, SqePlanPlant::SkipFixedBufOpcode);
        assert_eq!(planted_no_fixed_buf_write.opcode, SqeOpcode::Write);
        assert_eq!(planted_no_fixed_buf_write.buf_index, None);
        let planted_no_fixed_file_write =
            plan_write_from_with(&reg_write, SqePlanPlant::SkipFixedFileFlag);
        assert!(!planted_no_fixed_file_write.flags.contains(SqeFlags::FIXED_FILE));

        // 3. `Flush` + `Chain<WriteFrom, Flush>` with `IOSQE_IO_LINK` & planted control.
        let flush_req = file.flush();
        assert_eq!(
            plan_flush(&flush_req),
            PlannedSqe {
                opcode: SqeOpcode::Fsync,
                flags: SqeFlags::FIXED_FILE,
                fd_slot: Some(expected_slot),
                buf_index: None,
                offset: 0,
                len: 0,
            }
        );
        assert!(!plan_flush_with(&flush_req, SqePlanPlant::SkipFixedFileFlag)
            .flags
            .contains(SqeFlags::FIXED_FILE));

        let chain = Chain::new(reg_write, flush_req);
        let [sqe_write, sqe_flush] = plan_chain_write_flush(&chain);
        assert_eq!(sqe_write.opcode, SqeOpcode::WriteFixed);
        assert_eq!(sqe_write.buf_index, Some(FixedBufIndex(5)));
        assert_eq!(sqe_write.flags, SqeFlags::FIXED_FILE | SqeFlags::IO_LINK);
        assert_eq!(sqe_write.fd_slot, Some(expected_slot));
        assert_eq!(sqe_flush.opcode, SqeOpcode::Fsync);
        assert_eq!(sqe_flush.flags, SqeFlags::FIXED_FILE);
        assert!(!sqe_flush.flags.contains(SqeFlags::IO_LINK));
        assert_eq!(sqe_flush.fd_slot, Some(expected_slot));

        // Planted control: `SkipIoLinkOnChain` drops `IOSQE_IO_LINK` on the first SQE!
        let [planted_write, _] =
            plan_chain_write_flush_with(&chain, SqePlanPlant::SkipIoLinkOnChain);
        assert!(!planted_write.flags.contains(SqeFlags::IO_LINK));
        assert!(planted_write.flags.contains(SqeFlags::FIXED_FILE));

        // Execute the chain so every linear value is consumed cleanly through `DirectFsHandler`.
        let chain_out = handler.answered(chain);
        let (flushed_file, _proof) = match chain_out {
            ChainOutcome::Both(Ok(buf), Ok((f, proof))) => {
                buf.release();
                (f, proof)
            }
            other => panic!("expected ChainOutcome::Both(Ok, Ok), got {other:?}"),
        };
        let closed = handler.answered(flushed_file.close());
        assert_eq!(closed, Ok(()));

        // 4. `Batch<Stat, 4>` lowers all 4 `Statx` SQEs for one single `io_uring_enter`.
        let mut batch: Batch<Stat<'_>, 4> = Batch::new();
        for name in ["s0.bin", "s1.bin", "s2.bin", "s3.bin"] {
            ok(batch.try_push(root.stat(some(FileName::new(name)))));
        }
        let planned_batch = plan_batch_stat(&batch);
        assert_eq!(planned_batch.len(), 4);
        for sqe in planned_batch.as_slice() {
            assert_eq!(
                *sqe,
                PlannedSqe {
                    opcode: SqeOpcode::Statx,
                    flags: SqeFlags::FIXED_FILE,
                    fd_slot: Some(root.id().fixed_file_slot()),
                    buf_index: None,
                    offset: 0,
                    len: 0,
                }
            );
        }
        let planted_batch = plan_batch_stat_with(&batch, SqePlanPlant::SkipFixedFileFlag);
        assert_eq!(planted_batch.len(), 4);
        for sqe in planted_batch.as_slice() {
            assert!(!sqe.flags.contains(SqeFlags::FIXED_FILE));
        }

        // Consume `batch` cleanly via `DirectFsHandler`.
        let ready = handler.answered(batch);
        assert_eq!(ready.len(), 4);

        assert_eq!(handler.finish_task(ExitKind::Normal), Ok(0));
    });
}

fn publish_direct<B: super::DirectFsBackend>(
    handler: &mut super::DirectFsHandler<'_, '_, B>,
    tmp: &FileName,
    target: &FileName,
    payload: &[u8],
    alloc: Alloc<'_>,
    index: FixedBufIndex,
    case: impl core::fmt::Display,
) {
    let root = handler.root();
    let open = root.open_write(OpenOpts { path: tmp.clone(), create: true, truncate: true });
    let file = ok(handler.answered(open));
    let write = file.write_from(WriteFromOpts {
        at: ByteOffset(0),
        buf: DmaBuf::from_slice_in(payload, alloc).with_registered_index(index),
    });
    let chain = Chain::new(write, file.flush());
    let (flushed, proof) = match handler.answered(
        chain) {
        ChainOutcome::Both(Ok(buf), Ok((f, proof))) => {
            assert_eq!(buf.registered_index(), Some(index));
            buf.release();
            (f, proof)
        }
        other => panic!("{case}: expected ChainOutcome::Both(Ok, Ok), got {other:?}"),
    };
    assert_eq!(handler.answered(flushed.close()), Ok(()));
    let rename = root.rename_flushed(RenameFlushedOpts { flushed: proof, to: target.clone() });
    assert_eq!(handler.answered(rename), Ok(()));
    assert_eq!(handler.answered(root.sync_dir()), Ok(()));
}

fn write_unflushed<B: super::DirectFsBackend>(
    handler: &mut super::DirectFsHandler<'_, '_, B>,
    path: &FileName,
    payload: &[u8],
    alloc: Alloc<'_>,
) {
    let open = handler.root().open_write(OpenOpts { path: path.clone(), create: true, truncate: true });
    let file = ok(handler.answered(open));
    let write = file.write_from(WriteFromOpts {
        at: ByteOffset(0),
        buf: DmaBuf::from_slice_in(payload, alloc),
    });
    ok(handler.answered(write)).release();
    assert_eq!(handler.answered(file.close()), Ok(()));
}

#[test]
fn direct_fs_handler_commits_chained_write_flush_without_effect_enum_bridge() {
    use super::{DirectFsHandler, InMemoryDirectFs};

    let h = heap();
    let mut fs = InMemoryDirectFs::new(h.alloc());
    let tmp = some(FileName::new("direct.tmp"));
    let target = some(FileName::new("direct.bin"));
    let dirty = some(FileName::new("unflushed.bin"));
    let missing = some(FileName::new("absent.bin"));
    let payload = b"zero-effect-bridge-direct-handler-payload";

    // Phase 1: OpenWrite -> Chain<WriteFrom, Flush> -> Close -> RenameFlushed -> SyncDir,
    // plus an unsynced/unflushed file that must vanish on crash.
    with_brand(|brand| {
        let mut handler = DirectFsHandler::new(&mut fs, TaskId(401), brand, h.alloc());
        publish_direct(&mut handler, &tmp, &target, payload, h.alloc(), FixedBufIndex(2), "in-memory");
        write_unflushed(&mut handler, &dirty, b"must-not-survive-crash", h.alloc());

        assert_eq!(handler.finish_task(ExitKind::Normal), Ok(0));
    });

    // Simulate power loss: committed `target` survives intact; `dirty` vanishes.
    fs.crash();

    // Phase 2: ReadInto on surviving file + Batch<Stat, 4> after crash.
    with_brand(|brand| {
        let mut handler = DirectFsHandler::new(&mut fs, TaskId(402), brand, h.alloc());
        let root = handler.root();
        let ro = root.narrow_read_only();

        let opened = ok(handler.answered(ro.open_read(target.clone())));
        let filled = ok(handler.answered(opened.read_into(ReadIntoOpts {
            at: ByteOffset(0),
            buf: DmaBuf::with_capacity_in(ByteLen(128), h.alloc())
                .with_registered_index(FixedBufIndex(4)),
        })));
        assert_eq!(filled.filled, ByteLen(ok(u32::try_from(payload.len()))));
        assert_eq!(filled.buf.as_slice(), payload);
        assert_eq!(filled.buf.registered_index(), Some(FixedBufIndex(4)));
        filled.buf.release();
        assert_eq!(handler.answered(opened.close()), Ok(()));

        // Unflushed file must not exist after crash.
        let dirty_open = handler.answered(ro.open_read(dirty.clone()));
        match dirty_open {
            Err(FsError::NotFound { path }) => assert_eq!(path, dirty),
            Ok(f) => {
                let _ = f.into_id();
                panic!("unflushed file must not exist after crash");
            }
            Err(other) => panic!("expected NotFound for unflushed file after crash, got {other:?}"),
        }

        // Batch<Stat, 4> across [target, tmp, dirty, missing].
        let mut batch: Batch<Stat<'_>, 4> = Batch::new();
        assert_eq!(ok(batch.try_push(root.stat(target.clone()))), 0);
        assert_eq!(ok(batch.try_push(root.stat(tmp.clone()))), 1);
        assert_eq!(ok(batch.try_push(root.stat(dirty.clone()))), 2);
        assert_eq!(ok(batch.try_push(root.stat(missing.clone()))), 3);

        let ready = handler.answered(batch);
        assert_eq!(ready.len(), 4);
        for entry in ready.iter() {
            match entry.index {
                0 => {
                    let meta = some(ok(entry.answer.as_ref()).as_ref());
                    assert_eq!(meta.len, ok(u64::try_from(payload.len())));
                    assert!(!meta.dir);
                }
                1 | 2 | 3 => {
                    assert_eq!(entry.answer, Ok(None));
                }
                other => panic!("unexpected batch index {other}"),
            }
        }

        assert_eq!(handler.finish_task(ExitKind::Normal), Ok(0));
    });
}

#[test]
fn direct_fs_handler_over_real_sim_survives_crash_without_effect_enum() {
    use super::DirectFsHandler;

    let h = heap();
    let tmp = some(FileName::new("real-sim.tmp"));
    let target = some(FileName::new("real-sim.bin"));
    let dirty = some(FileName::new("real-sim-unflushed.bin"));
    let missing = some(FileName::new("real-sim-absent.bin"));
    // > 2 sectors (1536 bytes) so unsynced writes tear visibly across sectors on crash.
    let payload = [0xC3u8; 1536];
    let dirty_payload = [0x5Du8; 1536];
    let mut saw_dirty_lost_or_torn = false;

    for seed in 0..64u64 {
        let mut sim = Sim::new(seed, Faults::default());

        // Phase 1: drive OpenWrite -> Chain<WriteFrom, Flush> -> Close -> RenameFlushed -> SyncDir
        // plus an unflushed sibling write directly against `Sim` with zero `Effect`/`Done` enum.
        with_brand(|brand| {
            let mut handler: DirectFsHandler<'_, '_, Sim> =
                DirectFsHandler::new(&mut sim, TaskId(501), brand, h.alloc());
            publish_direct(
                &mut handler,
                &tmp,
                &target,
                &payload,
                h.alloc(),
                FixedBufIndex(1),
                format_args!("seed {seed}"),
            );
            write_unflushed(&mut handler, &dirty, &dirty_payload, h.alloc());

            assert_eq!(handler.finish_task(ExitKind::Normal), Ok(0));
        });

        // Simulate real power loss against `Sim`'s crash model!
        sim.crash();

        // Flushed & dir-synced target MUST survive intact on every single seed.
        assert!(sim.exists(&target), "seed {seed}: flushed target must survive crash");
        assert_eq!(
            sim.contents(&target).as_slice(),
            payload.as_slice(),
            "seed {seed}: flushed target bytes must match exactly after crash"
        );
        assert!(!sim.exists(&tmp), "seed {seed}: renamed tmp must not exist after SyncDir + crash");

        let dirty_after = sim.exists(&dirty).then(|| sim.contents(&dirty));
        if dirty_after.as_deref() != Some(dirty_payload.as_slice()) {
            saw_dirty_lost_or_torn = true;
        }

        // Phase 2: ReadInto + Batch<Stat, 4> over the crashed `Sim`.
        with_brand(|brand| {
            let mut handler: DirectFsHandler<'_, '_, Sim> =
                DirectFsHandler::new(&mut sim, TaskId(502), brand, h.alloc());
            let root = handler.root();
            let ro = root.narrow_read_only();

            let opened = ok(handler.answered(ro.open_read(target.clone())));
            let filled = ok(handler.answered(
                opened.read_into(ReadIntoOpts {
                    at: ByteOffset(0),
                    buf: DmaBuf::with_capacity_in(ByteLen(ok(u32::try_from(payload.len()))), h.alloc())
                        .with_registered_index(FixedBufIndex(3)),
                }),
            ));
            assert_eq!(filled.filled, ByteLen(ok(u32::try_from(payload.len()))));
            assert_eq!(filled.buf.as_slice(), payload.as_slice());
            assert_eq!(filled.buf.registered_index(), Some(FixedBufIndex(3)));
            filled.buf.release();
            assert_eq!(handler.answered(opened.close()), Ok(()));

            let mut batch: Batch<Stat<'_>, 4> = Batch::new();
            assert_eq!(ok(batch.try_push(root.stat(target.clone()))), 0);
            assert_eq!(ok(batch.try_push(root.stat(tmp.clone()))), 1);
            assert_eq!(ok(batch.try_push(root.stat(dirty.clone()))), 2);
            assert_eq!(ok(batch.try_push(root.stat(missing.clone()))), 3);

            let ready = handler.answered(batch);
            assert_eq!(ready.len(), 4);
            for entry in ready.iter() {
                match entry.index {
                    0 => {
                        let meta = some(ok(entry.answer.as_ref()).as_ref());
                        assert_eq!(meta.len, ok(u64::try_from(payload.len())));
                        assert!(!meta.dir);
                    }
                    1 | 3 => {
                        assert_eq!(entry.answer, Ok(None));
                    }
                    2 => match &dirty_after {
                        Some(bytes) => {
                            let meta = some(ok(entry.answer.as_ref()).as_ref());
                            assert_eq!(meta.len, ok(u64::try_from(bytes.len())));
                            assert!(!meta.dir);
                        }
                        None => assert_eq!(entry.answer, Ok(None)),
                    },
                    other => panic!("unexpected batch index {other}"),
                }
            }

            assert_eq!(handler.finish_task(ExitKind::Normal), Ok(0));
        });
    }

    assert!(
        saw_dirty_lost_or_torn,
        "unflushed sibling must be lost or torn on crash across real Sim seeds"
    );
}

fn run_direct_atomic_publish_and_readback<B: super::DirectFsBackend>(
    backend: &mut B,
    tmp: &FileName,
    target: &FileName,
    payload: &[u8],
    alloc: Alloc<'static>,
) -> (DmaBuf<'static>, [Option<u64>; 2]) {
    use super::DirectFsHandler;

    let mut stat_lens = [None, None];

    let readback = with_brand(|brand| {
        let mut handler = DirectFsHandler::new(backend, TaskId(601), brand, alloc);
        let root = handler.root();

        publish_direct(&mut handler, tmp, target, payload, alloc, FixedBufIndex(6), "readback");

        let ro = root.narrow_read_only();
        let opened = ok(handler.answered(ro.open_read(target.clone())));
        let filled = ok(handler.answered(
            opened.read_into(ReadIntoOpts {
                at: ByteOffset(0),
                buf: DmaBuf::with_capacity_in(ByteLen(ok(u32::try_from(payload.len() + 64))), alloc),
            }),
        ));
        assert_eq!(filled.filled, ByteLen(ok(u32::try_from(payload.len()))));
        let readback = filled.buf;
        assert_eq!(handler.answered(opened.close()), Ok(()));

        let mut batch: Batch<Stat<'_>, 2> = Batch::new();
        assert_eq!(ok(batch.try_push(root.stat(target.clone()))), 0);
        assert_eq!(ok(batch.try_push(root.stat(tmp.clone()))), 1);
        let ready = handler.answered(batch);
        assert_eq!(ready.len(), 2);
        for entry in ready.iter() {
            match (&entry.answer, entry.index) {
                (Ok(Some(meta)), idx @ (0 | 1)) => {
                    assert!(!meta.dir);
                    stat_lens[usize::from(idx)] = Some(meta.len);
                }
                (Ok(None), idx @ (0 | 1)) => {
                    stat_lens[usize::from(idx)] = None;
                }
                (other, idx) => panic!("unexpected Stat answer at slot {idx}: {other:?}"),
            }
        }

        // Absent source after rename must report NotFound identically on both backends.
        let missing_open = handler.answered(ro.open_read(tmp.clone()));
        match missing_open {
            Err(FsError::NotFound { path }) => assert_eq!(path, *tmp),
            Ok(f) => {
                let _ = f.into_id();
                panic!("renamed tmp must not exist");
            }
            Err(other) => panic!("expected NotFound for renamed tmp, got {other:?}"),
        }

        assert_eq!(handler.finish_checked(), Ok(()));
        readback
    });

    (readback, stat_lens)
}

#[test]
fn direct_fs_handler_native_matches_sim_byte_for_byte() {
    use super::direct::NativeDirectFs;

    let h = heap();
    let dir = crate::temp::TempDir::for_test("blaze-direct-conform-");
    let root_path = dir.path().to_path_buf();
    let mut native = NativeDirectFs::new(root_path.clone());
    let mut sim = Sim::new(2026_1128, Faults::default());

    let tmp = some(FileName::new("atomic.tmp"));
    let target = some(FileName::new("atomic.bin"));
    let mut payload = [0u8; 2048];
    for (i, slot) in payload.iter_mut().enumerate() {
        *slot = i.wrapping_mul(31).wrapping_add(7).to_le_bytes()[0];
    }

    let (native_bytes, native_stats) =
        run_direct_atomic_publish_and_readback(&mut native, &tmp, &target, &payload, h.alloc());
    let (sim_bytes, sim_stats) =
        run_direct_atomic_publish_and_readback(&mut sim, &tmp, &target, &payload, h.alloc());

    assert_eq!(native_bytes.as_slice(), payload.as_slice());
    assert_eq!(native_bytes.as_slice(), sim_bytes.as_slice());
    assert_eq!(native_stats, [Some(ok(u64::try_from(payload.len()))), None]);
    assert_eq!(native_stats, sim_stats);
    native_bytes.release();
    sim_bytes.release();

    drop(dir);
    assert!(!root_path.exists(), "temp dir guard must clean up {}", root_path.display());
}

#[test]
fn uring_sqe_plan_chain_flush_and_rename_sync_dir_with_planted_controls() {
    use super::direct::{
        DirectFsHandler, InMemoryDirectFs, PlannedSqe, SqeFlags, SqeOpcode, SqePlanPlant,
        UringSqePlan, plan_chain_flush_sync_dir, plan_chain_flush_sync_dir_with,
        plan_chain_rename_sync_dir, plan_chain_rename_sync_dir_with,
    };

    let h = heap();
    let mut fs = InMemoryDirectFs::new(h.alloc());
    let tmp = some(FileName::new("chain-plan.tmp"));
    let target = some(FileName::new("chain-plan.bin"));

    with_brand(|brand| {
        let mut handler = DirectFsHandler::new(&mut fs, TaskId(602), brand, h.alloc());
        let root = handler.root();
        let dir_slot = root.id().fixed_file_slot();

        let file = ok(handler.answered(root.open_write(OpenOpts { path: tmp.clone(), create: true, truncate: true })));
        let file_slot = file.fixed_file_slot();

        let written = ok(handler.answered(
            file.write_from(WriteFromOpts {
                at: ByteOffset(0),
                buf: DmaBuf::from_slice_in(b"chain-flush-rename-sync", h.alloc()),
            }),
        ));
        written.release();

        // 1. `Chain<Flush, SyncDir>` lowers to linked [Fsync(file) | IO_LINK, Fsync(dir)].
        let flush_sync_chain = Chain::new(file.flush(), root.sync_dir());
        let [sqe_flush, sqe_dir_1] = plan_chain_flush_sync_dir(&flush_sync_chain);
        assert_eq!(
            sqe_flush,
            PlannedSqe {
                opcode: SqeOpcode::Fsync,
                flags: SqeFlags::FIXED_FILE | SqeFlags::IO_LINK,
                fd_slot: Some(file_slot),
                buf_index: None,
                offset: 0,
                len: 0,
            }
        );
        assert_eq!(
            sqe_dir_1,
            PlannedSqe {
                opcode: SqeOpcode::Fsync,
                flags: SqeFlags::FIXED_FILE,
                fd_slot: Some(dir_slot),
                buf_index: None,
                offset: 0,
                len: 0,
            }
        );
        assert_eq!(UringSqePlan::plan_chain_flush_sync_dir(&flush_sync_chain), [sqe_flush, sqe_dir_1]);

        // Planted control: `SkipIoLinkOnChain` drops `IOSQE_IO_LINK` on the leading `Fsync`.
        let [planted_flush, planted_dir_1] =
            plan_chain_flush_sync_dir_with(&flush_sync_chain, SqePlanPlant::SkipIoLinkOnChain);
        assert!(!planted_flush.flags.contains(SqeFlags::IO_LINK));
        assert!(planted_flush.flags.contains(SqeFlags::FIXED_FILE));
        assert_eq!(planted_dir_1, sqe_dir_1);

        let [no_fixed_flush, no_fixed_dir_1] = UringSqePlan::plan_chain_flush_sync_dir_with(
            &flush_sync_chain,
            SqePlanPlant::SkipFixedFileFlag,
        );
        assert_eq!(no_fixed_flush.flags, SqeFlags::IO_LINK);
        assert_eq!(no_fixed_dir_1.flags, SqeFlags::NONE);

        // Execute the chain cleanly to consume linear handles and mint `FlushedProof`.
        let flush_sync_out = handler.answered(flush_sync_chain);
        let (flushed_file, proof) = match flush_sync_out {
            ChainOutcome::Both(Ok((f, proof)), Ok(())) => (f, proof),
            other => panic!("expected ChainOutcome::Both(Ok, Ok), got {other:?}"),
        };
        assert_eq!(handler.answered(flushed_file.close()), Ok(()));

        // 2. `Chain<RenameFlushed, SyncDir>` lowers to linked [RenameAt(dir) | IO_LINK, Fsync(dir)].
        let rename_sync_chain = Chain::new(
            root.rename_flushed(RenameFlushedOpts { flushed: proof, to: target.clone() }),
            root.sync_dir(),
        );
        let [sqe_rename, sqe_dir_2] = plan_chain_rename_sync_dir(&rename_sync_chain);
        assert_eq!(
            sqe_rename,
            PlannedSqe {
                opcode: SqeOpcode::RenameAt,
                flags: SqeFlags::FIXED_FILE | SqeFlags::IO_LINK,
                fd_slot: Some(dir_slot),
                buf_index: None,
                offset: 0,
                len: 0,
            }
        );
        assert_eq!(
            sqe_dir_2,
            PlannedSqe {
                opcode: SqeOpcode::Fsync,
                flags: SqeFlags::FIXED_FILE,
                fd_slot: Some(dir_slot),
                buf_index: None,
                offset: 0,
                len: 0,
            }
        );
        assert_eq!(
            UringSqePlan::plan_chain_rename_sync_dir(&rename_sync_chain),
            [sqe_rename, sqe_dir_2]
        );

        // Planted control: `SkipIoLinkOnChain` drops `IOSQE_IO_LINK` on the leading `RenameAt`.
        let [planted_rename, planted_dir_2] =
            plan_chain_rename_sync_dir_with(&rename_sync_chain, SqePlanPlant::SkipIoLinkOnChain);
        assert!(!planted_rename.flags.contains(SqeFlags::IO_LINK));
        assert!(planted_rename.flags.contains(SqeFlags::FIXED_FILE));
        assert_eq!(planted_dir_2, sqe_dir_2);

        let [no_fixed_rename, no_fixed_dir_2] = UringSqePlan::plan_chain_rename_sync_dir_with(
            &rename_sync_chain,
            SqePlanPlant::SkipFixedFileFlag,
        );
        assert_eq!(no_fixed_rename.flags, SqeFlags::IO_LINK);
        assert_eq!(no_fixed_dir_2.flags, SqeFlags::NONE);

        // Execute the rename+sync chain cleanly so every linear value is consumed.
        let rename_sync_out = handler.answered(rename_sync_chain);
        assert_eq!(rename_sync_out, ChainOutcome::Both(Ok(()), Ok(())));

        assert_eq!(handler.finish_checked(), Ok(()));
    });
}
