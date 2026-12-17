//! Explicit `#![blaze::sans_io]` machine for fetching a single stored file into a caller-owned
//! [`DmaBuf`] over typed linear direct filesystem requests (`OpenRead` -> `ReadAll` -> `Close`).
//!
//! Guarantees:
//! - Reads directly into the caller-supplied `DmaBuf<'a>` (at least one byte of capacity).
//!   Success requires a zero-byte completion at the end of the returned data.
//! - Explicit `NotFound` vs empty file distinction: an absent file returns
//!   [`StoredFileFetchError::NotFound`], while an existing 0-byte file succeeds with
//!   `FilledBuf { filled: ByteLen(0), .. }`.
//! - Mandatory linear handle closure: [`Close`] is issued on BOTH the success path AND the
//!   read-error / cancellation paths so no file handle ever leaks.

#![blaze::sans_io]
#![forbid(unsafe_code)]

use core::fmt;

use blaze_core::FileName;
use blaze_core::handle::{Dir, File, ReadOnly};
use blaze_core::request::{
    BufError, ByteLen, Close, DirectFsBackend, DirectFsHandler, DirectFsHandlerError, DmaBuf,
    FilledBuf, FsError, MaxBytes, OpenRead, ReadAll, ReadAllOpts, ReadInto,
};
use blaze_machine::{
    CancelAction, CancelReason, Handler, Machine, Perform, Request, Stopped, Turn,
};
use blaze_own::Share;

/// Typed linear request union emitted by [`StoredFileFetchMachine`].
#[blaze::linear]
#[derive(Debug)]
pub enum StoredFileFetchReq<'io, 'a> {
    OpenRead(OpenRead<'io>),
    ReadInto(ReadInto<'io, 'a>),
    /// Whole-file read with a checked length and a separate EOF probe.
    ReadAll(ReadAll<'io, 'a>),
    Close(Close<'io>),
}

/// Typed answer union paired with [`StoredFileFetchReq`].
#[derive(Debug)]
pub enum StoredFileFetchAns<'io, 'a> {
    Opened(Result<File<'io, ReadOnly>, FsError>),
    Read(Result<FilledBuf<'a>, BufError<'a, FsError>>),
    Closed(Result<(), FsError>),
}

impl<'io, 'a> Request for StoredFileFetchReq<'io, 'a> {
    type Answer<'s> = StoredFileFetchAns<'io, 'a>;
}

/// Typed failure of [`StoredFileFetchMachine`], returning the caller's [`DmaBuf<'a>`] whenever
/// the machine still holds it so no caller allocation is ever lost on error.
#[derive(Debug)]
pub enum StoredFileFetchError<'a> {
    /// Target stored file does not exist (distinct from an existing 0-byte file).
    NotFound { path: FileName, buf: DmaBuf<'a> },
    /// Opening or reading the file failed (any opened handle was closed before failing).
    Io { error: FsError, buf: DmaBuf<'a> },
    /// Closing the file handle failed after reading completed.
    CloseFailed { error: FsError, buf: DmaBuf<'a> },
    /// Machine was cancelled while a read was in flight and closed the handle cleanly.
    Cancelled { reason: CancelReason },
    /// Internal state/answer protocol mismatch.
    UnexpectedState { message: &'static str },
}

impl fmt::Display for StoredFileFetchError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            StoredFileFetchError::NotFound { path, .. } => {
                write!(f, "stored file not found: {path}")
            }
            StoredFileFetchError::Io { error, .. } => write!(f, "stored file IO error: {error}"),
            StoredFileFetchError::CloseFailed { error, .. } => {
                write!(f, "stored file close failed: {error}")
            }
            StoredFileFetchError::Cancelled { reason } => {
                write!(f, "stored file fetch cancelled ({reason:?})")
            }
            StoredFileFetchError::UnexpectedState { message } => {
                write!(f, "stored file fetch unexpected state: {message}")
            }
        }
    }
}

impl core::error::Error for StoredFileFetchError<'_> {}

#[derive(Debug)]
enum State<'io, 'a> {
    Init { dir: Dir<'io, ReadOnly>, path: FileName, buf: DmaBuf<'a> },
    Opening { dir: Dir<'io, ReadOnly>, path: FileName, buf: DmaBuf<'a> },
    Reading { file: File<'io, ReadOnly> },
    ClosingOnSuccess { filled: FilledBuf<'a> },
    ClosingOnError { buf: DmaBuf<'a>, error: FsError },
    ClosingOnCancel { reason: CancelReason },
    ClosingOnUnexpected { extra: Option<File<'io, ReadOnly>>, message: &'static str },
}

/// Explicit `#![blaze::sans_io]` machine fetching one stored file via
/// `OpenRead -> ReadAll -> Close` into a caller-owned [`DmaBuf<'a>`].
#[derive(Debug)]
pub struct StoredFileFetchMachine<'io, 'a> {
    state: State<'io, 'a>,
}

impl<'io, 'a> StoredFileFetchMachine<'io, 'a> {
    /// Creates a [`StoredFileFetchMachine`] reading `path` beneath read-only directory `dir` into
    /// caller-owned `buf`.
    #[inline]
    pub fn new(dir: Dir<'io, ReadOnly>, path: FileName, buf: DmaBuf<'a>) -> Self {
        Self { state: State::Init { dir, path, buf } }
    }
}

impl<'io, 'a> Machine<()> for StoredFileFetchMachine<'io, 'a> {
    type Req = StoredFileFetchReq<'io, 'a>;
    type Out = FilledBuf<'a>;
    type Err = StoredFileFetchError<'a>;

    fn start(self, _cx: &mut ()) -> Turn<Self, Self::Req, Self::Out, Self::Err> {
        match self.state {
            State::Init { dir, path, buf } => Turn::Ask {
                request: StoredFileFetchReq::OpenRead(dir.open_read(path.share())),
                next: Self { state: State::Opening { dir, path, buf } },
            },
            State::Opening { buf, .. } | State::ClosingOnError { buf, .. } => {
                buf.release();
                Turn::Fail(StoredFileFetchError::UnexpectedState {
                    message: "StoredFileFetchMachine::start called on non-Init state",
                })
            }
            State::ClosingOnSuccess { filled } => {
                filled.buf.release();
                Turn::Fail(StoredFileFetchError::UnexpectedState {
                    message: "StoredFileFetchMachine::start called on non-Init state",
                })
            }
            State::Reading { file } => Turn::Ask {
                request: StoredFileFetchReq::Close(file.close()),
                next: Self {
                    state: State::ClosingOnUnexpected {
                        extra: None,
                        message: "StoredFileFetchMachine::start called on non-Init state",
                    },
                },
            },
            State::ClosingOnUnexpected { extra: Some(file), message } => Turn::Ask {
                request: StoredFileFetchReq::Close(file.close()),
                next: Self { state: State::ClosingOnUnexpected { extra: None, message } },
            },
            State::ClosingOnCancel { .. } | State::ClosingOnUnexpected { extra: None, .. } => {
                Turn::Fail(StoredFileFetchError::UnexpectedState {
                    message: "StoredFileFetchMachine::start called on non-Init state",
                })
            }
        }
    }

    fn resume(
        self,
        answer: StoredFileFetchAns<'io, 'a>,
        _cx: &mut (),
    ) -> Turn<Self, Self::Req, Self::Out, Self::Err> {
        match (self.state, answer) {
            (State::Opening { dir, path, buf }, StoredFileFetchAns::Opened(Ok(file))) => {
                let max = MaxBytes(u64::from(u32::try_from(buf.capacity()).unwrap_or(u32::MAX)));
                let req = dir.read_all(ReadAllOpts { path, max, buf });
                Turn::Ask {
                    request: StoredFileFetchReq::ReadAll(req),
                    next: Self { state: State::Reading { file } },
                }
            }
            (State::Opening { buf, .. }, StoredFileFetchAns::Opened(Err(FsError::NotFound { path }))) => {
                Turn::Fail(StoredFileFetchError::NotFound { path, buf })
            }
            (State::Opening { buf, .. }, StoredFileFetchAns::Opened(Err(error))) => {
                Turn::Fail(StoredFileFetchError::Io { error, buf })
            }
            (State::Reading { file }, StoredFileFetchAns::Read(Ok(filled))) => {
                let state = if usize::try_from(filled.filled.0) == Ok(filled.buf.len()) {
                    State::ClosingOnSuccess { filled }
                } else {
                    let error = FsError::Io {
                        path: None,
                        message: "inconsistent stored file read length".into(),
                    };
                    State::ClosingOnError { buf: filled.buf, error }
                };
                Turn::Ask { request: StoredFileFetchReq::Close(file.close()), next: Self { state } }
            }
            (State::Reading { file }, StoredFileFetchAns::Read(Err(be))) => Turn::Ask {
                request: StoredFileFetchReq::Close(file.close()),
                next: Self { state: State::ClosingOnError { buf: be.buf, error: be.error } },
            },
            (State::ClosingOnSuccess { filled }, StoredFileFetchAns::Closed(Ok(()))) => {
                Turn::Done(filled)
            }
            (State::ClosingOnSuccess { filled }, StoredFileFetchAns::Closed(Err(error))) => {
                Turn::Fail(StoredFileFetchError::CloseFailed { error, buf: filled.buf })
            }
            (State::ClosingOnError { buf, error }, StoredFileFetchAns::Closed(_)) => {
                Turn::Fail(StoredFileFetchError::Io { error, buf })
            }
            (State::ClosingOnCancel { reason }, StoredFileFetchAns::Closed(_)) => {
                Turn::Fail(StoredFileFetchError::Cancelled { reason })
            }
            (State::ClosingOnUnexpected { extra: Some(file), message }, StoredFileFetchAns::Closed(_)) => {
                Turn::Ask {
                    request: StoredFileFetchReq::Close(file.close()),
                    next: Self { state: State::ClosingOnUnexpected { extra: None, message } },
                }
            }
            (State::ClosingOnUnexpected { extra: None, message }, StoredFileFetchAns::Closed(_)) => {
                Turn::Fail(StoredFileFetchError::UnexpectedState { message })
            }
            (state, answer) => {
                const MSG: &str = "StoredFileFetchAns did not match active machine state";
                let first = match state {
                    State::Init { buf, .. }
                    | State::Opening { buf, .. }
                    | State::ClosingOnError { buf, .. } => {
                        buf.release();
                        None
                    }
                    State::ClosingOnSuccess { filled } => {
                        filled.buf.release();
                        None
                    }
                    State::Reading { file }
                    | State::ClosingOnUnexpected { extra: Some(file), .. } => Some(file),
                    State::ClosingOnCancel { .. }
                    | State::ClosingOnUnexpected { extra: None, .. } => None,
                };
                let second = match answer {
                    StoredFileFetchAns::Opened(Ok(file)) => Some(file),
                    StoredFileFetchAns::Read(Ok(filled)) => {
                        filled.buf.release();
                        None
                    }
                    StoredFileFetchAns::Read(Err(be)) => {
                        be.buf.release();
                        None
                    }
                    StoredFileFetchAns::Opened(Err(_)) | StoredFileFetchAns::Closed(_) => None,
                };
                match (first, second) {
                    (Some(file), extra) => Turn::Ask {
                        request: StoredFileFetchReq::Close(file.close()),
                        next: Self { state: State::ClosingOnUnexpected { extra, message: MSG } },
                    },
                    (None, Some(file)) => Turn::Ask {
                        request: StoredFileFetchReq::Close(file.close()),
                        next: Self {
                            state: State::ClosingOnUnexpected { extra: None, message: MSG },
                        },
                    },
                    (None, None) => {
                        Turn::Fail(StoredFileFetchError::UnexpectedState { message: MSG })
                    }
                }
            }
        }
    }

    fn on_cancel(
        self,
        stopped: Stopped,
        _cx: &mut (),
    ) -> CancelAction<Turn<Self, Self::Req, Self::Out, Self::Err>> {
        match self.state {
            State::Init { buf, .. }
            | State::Opening { buf, .. }
            | State::ClosingOnError { buf, .. } => {
                buf.release();
                CancelAction::Abandon
            }
            State::ClosingOnSuccess { filled } => {
                filled.buf.release();
                CancelAction::Abandon
            }
            State::Reading { file } => CancelAction::Cleanup(Turn::Ask {
                request: StoredFileFetchReq::Close(file.close()),
                next: Self { state: State::ClosingOnCancel { reason: stopped.reason } },
            }),
            State::ClosingOnUnexpected { extra: Some(file), .. } => CancelAction::Cleanup(
                Turn::Ask {
                    request: StoredFileFetchReq::Close(file.close()),
                    next: Self { state: State::ClosingOnCancel { reason: stopped.reason } },
                },
            ),
            State::ClosingOnCancel { .. } | State::ClosingOnUnexpected { extra: None, .. } => {
                CancelAction::Abandon
            }
        }
    }
}

// ReadInto always writes at buffer offset zero. Use the direct backend's slice API
// for the complete request so each short read leaves the prefix intact.
fn read_stored(
    backend: &mut impl DirectFsBackend,
    path: &FileName,
    max: MaxBytes,
    buf: &mut DmaBuf<'_>,
) -> Result<ByteLen, FsError> {
    let limit = max.0.min(u64::from(u32::try_from(buf.capacity()).unwrap_or(u32::MAX)));
    let meta = backend.stat(path)?.ok_or_else(|| FsError::NotFound { path: path.share() })?;
    if limit == 0 || meta.len > limit {
        return Err(FsError::LimitExceeded { requested: meta.len.max(1), max: limit });
    }
    let overflow = || FsError::LimitExceeded { requested: meta.len, max: limit };
    let len = usize::try_from(meta.len).map_err(|_| overflow())?;
    let count = ByteLen(u32::try_from(meta.len).map_err(|_| overflow())?);
    buf.resize_zero(len);
    fill_exact(backend, path, buf.as_mut_slice())?;
    Ok(count)
}

fn fill_exact(
    backend: &mut impl DirectFsBackend,
    path: &FileName,
    buf: &mut [u8],
) -> Result<(), FsError> {
    let invalid = |message: &'static str| FsError::Io {
        path: Some(path.share()),
        message: message.into(),
    };
    let mut filled = 0;
    while filled < buf.len() {
        let offset = u64::try_from(filled).map_err(|_| invalid("stored file offset overflow"))?;
        let remaining = buf.get_mut(filled..).ok_or_else(|| invalid("invalid stored file offset"))?;
        let n = backend.read_at(path, offset, remaining)?;
        if n == 0 {
            return Err(invalid("unexpected EOF reading stored file"));
        }
        if n > remaining.len() {
            return Err(invalid("inconsistent stored file read length"));
        }
        filled += n;
    }
    let end = u64::try_from(filled).map_err(|_| invalid("stored file offset overflow"))?;
    if backend.read_at(path, end, &mut [0])? != 0 {
        return Err(invalid("trailing bytes after stored file"));
    }
    Ok(())
}

impl<'io, 'a, 'b, B: DirectFsBackend> Handler<StoredFileFetchReq<'io, 'a>>
    for DirectFsHandler<'io, 'b, B>
{
    type Error = DirectFsHandlerError;

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: StoredFileFetchReq<'io, 'a>,
        #[blaze::consumes] deliver: impl FnOnce(Perform<StoredFileFetchAns<'io, 'a>>) -> Out,
    ) -> Result<Out, Self::Error> {
        #[inline]
        fn pass<#[blaze::linear] T>(v: T) -> T {
            v
        }
        let ans = match request {
            StoredFileFetchReq::OpenRead(req) => match Handler::perform(self, req, pass)? {
                Perform::Answered(res) => Perform::Answered(StoredFileFetchAns::Opened(res)),
                Perform::Stopped(stopped) => Perform::Stopped(stopped),
            },
            StoredFileFetchReq::ReadInto(req) => match Handler::perform(self, req, pass)? {
                Perform::Answered(res) => Perform::Answered(StoredFileFetchAns::Read(res)),
                Perform::Stopped(stopped) => Perform::Stopped(stopped),
            },
            StoredFileFetchReq::ReadAll(req) => {
                let (dir, path, max, mut buf) = req.into_parts();
                let result = if dir == self.root().narrow_read_only() {
                    read_stored(self.backend_mut(), &path, max, &mut buf)
                } else {
                    Err(FsError::Io {
                        path: Some(path),
                        message: "stored file directory is not the direct backend root".into(),
                    })
                };
                Perform::Answered(StoredFileFetchAns::Read(match result {
                    Ok(filled) => Ok(FilledBuf { buf, filled }),
                    Err(error) => Err(BufError { buf, error }),
                }))
            }
            StoredFileFetchReq::Close(req) => match Handler::perform(self, req, pass)? {
                Perform::Answered(res) => Perform::Answered(StoredFileFetchAns::Closed(res)),
                Perform::Stopped(stopped) => Perform::Stopped(stopped),
            },
        };
        Ok(deliver(ans))
    }
}

#[cfg(test)]
mod tests {
    use blaze_core::FileName;
    use blaze_core::handle::TaskId;
    use blaze_core::request::{
        ByteLen, DirectFsBackend, DirectFsHandler, DirectFsHandlerError, DmaBuf, FsError,
        InMemoryDirectFs,
    };
    use blaze_core::sim::{Faults, Sim};
    use blaze_machine::{
        CancelReason, DriveError, DriveOpts, GraceBudget, Handler, Perform, Stopped, drive,
    };
    use blaze_own::{Alloc, Share, testing::heap, with_brand};

    use super::{
        StoredFileFetchAns, StoredFileFetchError, StoredFileFetchMachine, StoredFileFetchReq,
    };

    fn run_readback_over_backend<B: DirectFsBackend>(
        backend: &mut B,
        present: &FileName,
        expected: &[u8],
        empty: &FileName,
        missing: &FileName,
        alloc: Alloc<'static>,
    ) {
        with_brand(|brand| {
            let mut handler = DirectFsHandler::new(backend, TaskId(701), brand, alloc);
            let ro = handler.root().narrow_read_only();

            // 1. Existing non-empty file reads back exact bytes into caller-owned DmaBuf.
            let Ok(expected_len) = u32::try_from(expected.len()) else { panic!("fixture length") };
            let Some(capacity) = expected_len.checked_add(32) else { panic!("fixture capacity") };
            let buf = DmaBuf::with_capacity_in(ByteLen(capacity), alloc);
            let filled = match drive(
                &mut handler,
                &mut (),
                StoredFileFetchMachine::new(ro, present.clone(), buf),
                DriveOpts { max_steps: 8 },
            ) {
                Ok(filled) => filled,
                Err(DriveError::Machine(err)) => {
                    match err {
                        StoredFileFetchError::NotFound { buf, .. }
                        | StoredFileFetchError::Io { buf, .. }
                        | StoredFileFetchError::CloseFailed { buf, .. } => buf.release(),
                        StoredFileFetchError::Cancelled { .. }
                        | StoredFileFetchError::UnexpectedState { .. } => {}
                    }
                    panic!("present file fetch failed");
                }
                Err(other) => panic!("present file fetch driver failed: {other:?}"),
            };
            assert_eq!(filled.filled, ByteLen(expected_len));
            assert_eq!(filled.buf.as_slice(), expected);
            filled.buf.release();

            // 2. Existing 0-byte file succeeds with ByteLen(0) (distinct from NotFound).
            let empty_buf = DmaBuf::with_capacity_in(ByteLen(64), alloc);
            let empty_filled = match drive(
                &mut handler,
                &mut (),
                StoredFileFetchMachine::new(ro, empty.clone(), empty_buf),
                DriveOpts { max_steps: 8 },
            ) {
                Ok(filled) => filled,
                Err(DriveError::Machine(err)) => {
                    match err {
                        StoredFileFetchError::NotFound { buf, .. }
                        | StoredFileFetchError::Io { buf, .. }
                        | StoredFileFetchError::CloseFailed { buf, .. } => buf.release(),
                        StoredFileFetchError::Cancelled { .. }
                        | StoredFileFetchError::UnexpectedState { .. } => {}
                    }
                    panic!("empty file fetch failed");
                }
                Err(other) => panic!("empty file fetch driver failed: {other:?}"),
            };
            assert_eq!(empty_filled.filled, ByteLen(0));
            assert!(empty_filled.buf.is_empty());
            empty_filled.buf.release();

            // 3. Missing file fails explicitly with NotFound and returns the caller's DmaBuf.
            let missing_buf = DmaBuf::with_capacity_in(ByteLen(64), alloc);
            let missing_res = drive(
                &mut handler,
                &mut (),
                StoredFileFetchMachine::new(ro, missing.clone(), missing_buf),
                DriveOpts { max_steps: 8 },
            );
            match missing_res {
                Err(DriveError::Machine(StoredFileFetchError::NotFound { path, buf })) => {
                    assert_eq!(path, *missing);
                    buf.release();
                }
                other => panic!("expected NotFound for missing stored file, got {other:?}"),
            }

            assert_eq!(handler.finish_checked(), Ok(()));
        });
    }

    #[test]
    fn stored_file_fetch_readback_empty_and_not_found_over_direct_sim() {
        let h = heap();
        let mut sim = Sim::new(42, Faults::default());
        let Some(present) = FileName::new("files/deadbeef") else { panic!("valid path") };
        let Some(empty) = FileName::new("files/empty") else { panic!("valid path") };
        let Some(missing) = FileName::new("files/missing") else { panic!("valid path") };
        let payload = b"pub const GENERATED_CONST: u32 = 42;\n";

        sim.change(&present, payload);
        sim.change(&empty, b"");

        run_readback_over_backend(&mut sim, &present, payload, &empty, &missing, h.alloc());
    }

    #[test]
    fn stored_file_fetch_readback_and_not_found_over_in_memory_direct_fs() {
        let h = heap();
        let alloc = h.alloc();
        let mut fs = InMemoryDirectFs::new(alloc);
        let Some(present) = FileName::new("files/cafebabe") else { panic!("valid path") };
        let Some(empty) = FileName::new("files/zero") else { panic!("valid path") };
        let Some(missing) = FileName::new("files/absent") else { panic!("valid path") };
        let payload = b"stored-in-memory-bytes";

        if let Err(err) = fs.open_write(&present, true, true) {
            panic!("{}: {err:?}", "create present");
        }
        if let Err(err) = fs.write_at(&present, 0, payload) {
            panic!("{}: {err:?}", "write present");
        }
        if let Err(err) = fs.open_write(&empty, true, true) {
            panic!("{}: {err:?}", "create empty");
        }

        run_readback_over_backend(&mut fs, &present, payload, &empty, &missing, alloc);
    }

    #[test]
    fn fetch_requires_eof_even_with_a_full_or_preinitialized_buffer() {
        let alloc = heap().alloc();
        let Some(file) = FileName::new("files/payload") else { panic!("valid path") };
        for (capacity, short) in [(0, false), (3, false), (8, false), (16, false), (8, true), (16, true)] {
            let mut sim = Sim::new(19, Faults::default());
            sim.change(&file, b"12345678");
            if short {
                let Some(dir) = FileName::new("files") else { panic!("valid dir") };
                sim.short_reads(dir, 1);
            }
            with_brand(|brand| {
                let mut handler = DirectFsHandler::new(&mut sim, TaskId(704), brand, alloc);
                let ro = handler.root().narrow_read_only();
                let mut buf = DmaBuf::with_capacity_in(ByteLen(capacity), alloc);
                buf.resize_zero(buf.capacity());
                let result = drive(
                    &mut handler,
                    &mut (),
                    StoredFileFetchMachine::new(ro, file.share(), buf),
                    DriveOpts { max_steps: 8 },
                );
                match result {
                    Ok(filled) => {
                        assert!(capacity >= 8);
                        assert_eq!(filled.filled, ByteLen(8));
                        assert_eq!(filled.buf.as_slice(), b"12345678");
                        filled.buf.release();
                    }
                    Err(DriveError::Machine(StoredFileFetchError::Io { error, buf })) => {
                        assert!(capacity < 8 && matches!(error, FsError::LimitExceeded { .. }));
                        buf.release();
                    }
                    other => panic!("unexpected stored file result: {other:?}"),
                }
                assert_eq!(handler.finish_checked(), Ok(()));
            });
        }
    }

    #[test]
    fn stored_file_size_changes_after_stat_fail_even_with_short_reads() {
        let Some(file) = FileName::new("files/payload") else { panic!("valid path") };
        let mut sim = Sim::new(19, Faults::default());
        let Some(dir) = FileName::new("files") else { panic!("valid dir") };
        sim.short_reads(dir, 1);
        sim.change(&file, b"12345678");
        let mut bytes = [0; 9];
        assert!(matches!(super::fill_exact(&mut sim, &file, &mut bytes), Err(FsError::Io { .. })));
        assert_eq!(&bytes[..8], b"12345678");
        let mut prefix = [0; 7];
        assert!(matches!(super::fill_exact(&mut sim, &file, &mut prefix), Err(FsError::Io { .. })));
        assert_eq!(&prefix, b"1234567");
    }

    #[test]
    fn stored_file_fetch_read_fault_closes_handle_cleanly_over_direct_sim() {
        let h = heap();
        let alloc = h.alloc();
        let mut sim = Sim::new(99, Faults::default());
        let Some(dir_name) = FileName::new("files") else { panic!("valid dir") };
        let Some(faulty) = FileName::new("files/faulty") else { panic!("valid path") };

        sim.change(&faulty, b"unreadable-sector-data");
        // `OpenRead` succeeds, then `ReadInto` fails with `FsError::Io`: the machine MUST emit
        // `Close` before failing so `finish_checked()` observes zero leaked handles.
        sim.fail_reads(dir_name, 1);

        with_brand(|brand| {
            let mut handler = DirectFsHandler::new(&mut sim, TaskId(702), brand, alloc);
            let ro = handler.root().narrow_read_only();
            let buf = DmaBuf::with_capacity_in(ByteLen(128), alloc);

            let res = drive(
                &mut handler,
                &mut (),
                StoredFileFetchMachine::new(ro, faulty.clone(), buf),
                DriveOpts { max_steps: 8 },
            );
            match res {
                Err(DriveError::Machine(StoredFileFetchError::Io {
                    error: FsError::Io { .. },
                    buf,
                })) => {
                    buf.release();
                }
                other => panic!("expected StoredFileFetchError::Io on read fault, got {other:?}"),
            }

            assert_eq!(handler.finish_checked(), Ok(()));
        });
    }

    struct CancelOnReadHandler<'h, 'io, 'b, B: DirectFsBackend> {
        inner: &'h mut DirectFsHandler<'io, 'b, B>,
    }

    impl<'io, 'a, 'b, B: DirectFsBackend> Handler<StoredFileFetchReq<'io, 'a>>
        for CancelOnReadHandler<'_, 'io, 'b, B>
    {
        type Error = DirectFsHandlerError;

        fn perform<Out>(
            &mut self,
            request: StoredFileFetchReq<'io, 'a>,
            deliver: impl FnOnce(Perform<StoredFileFetchAns<'io, 'a>>) -> Out,
        ) -> Result<Out, Self::Error> {
            let perf = match request {
                StoredFileFetchReq::OpenRead(req) => {
                    match Handler::perform(self.inner, req, core::convert::identity)? {
                        Perform::Answered(res) => Perform::Answered(StoredFileFetchAns::Opened(res)),
                        Perform::Stopped(s) => Perform::Stopped(s),
                    }
                }
                StoredFileFetchReq::ReadAll(req) => {
                    req.into_parts().3.release();
                    Perform::Stopped(Stopped::cancelled(GraceBudget::DEFAULT))
                }
                StoredFileFetchReq::ReadInto(req) => {
                    if let Perform::Answered(res) =
                        Handler::perform(self.inner, req, core::convert::identity)?
                    {
                        match res {
                            Ok(filled) => filled.buf.release(),
                            Err(be) => be.buf.release(),
                        }
                    }
                    Perform::Stopped(Stopped::cancelled(GraceBudget::DEFAULT))
                }
                StoredFileFetchReq::Close(req) => {
                    match Handler::perform(self.inner, req, core::convert::identity)? {
                        Perform::Answered(res) => Perform::Answered(StoredFileFetchAns::Closed(res)),
                        Perform::Stopped(s) => Perform::Stopped(s),
                    }
                }
            };
            Ok(deliver(perf))
        }
    }

    #[test]
    fn stored_file_fetch_cancel_during_read_closes_handle_cleanly() {
        let h = heap();
        let alloc = h.alloc();
        let mut sim = Sim::new(107, Faults::default());
        let Some(file) = FileName::new("files/cancelled") else { panic!("valid path") };
        sim.change(&file, b"cancelled-mid-read");

        with_brand(|brand| {
            let mut direct = DirectFsHandler::new(&mut sim, TaskId(703), brand, alloc);
            let ro = direct.root().narrow_read_only();
            let buf = DmaBuf::with_capacity_in(ByteLen(64), alloc);
            let mut cancel_handler = CancelOnReadHandler { inner: &mut direct };

            match drive(
                &mut cancel_handler,
                &mut (),
                StoredFileFetchMachine::new(ro, file.clone(), buf),
                DriveOpts { max_steps: 8 },
            ) {
                Err(DriveError::Machine(StoredFileFetchError::Cancelled {
                    reason: CancelReason::Cancelled,
                })) => {}
                Ok(filled) => {
                    filled.buf.release();
                    panic!("expected Cancelled during read, got Ok");
                }
                Err(DriveError::Machine(err)) => {
                    match err {
                        StoredFileFetchError::NotFound { buf, .. }
                        | StoredFileFetchError::Io { buf, .. }
                        | StoredFileFetchError::CloseFailed { buf, .. } => buf.release(),
                        StoredFileFetchError::Cancelled { .. }
                        | StoredFileFetchError::UnexpectedState { .. } => {}
                    }
                    panic!("expected Cancelled during read");
                }
                Err(other) => panic!("expected Cancelled during read, got {other:?}"),
            }
            assert_eq!(direct.finish_checked(), Ok(()));
        });
    }
}
