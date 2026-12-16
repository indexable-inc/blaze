//! Subsystem tests and deterministic simulation proofs for `blaze-machine`.

use core::num::NonZeroU32;

use blaze_own::cap::{CompactVec, Vec};
use blaze_own::testing::heap;
use blaze_own::{Arena, BrandedAlloc, DropWith, Erased, FixedString, Inline};
use blaze_sim::{Broke, Config};

use crate::{
    Batch, BatchReady, BufferRing, CancelAction, CancelReason, Chain, ChainOutcome,
    CompiledMachine, CompiledResultMachine, DO_STATUS_ASK, DO_STATUS_DONE, DoStatus, DoStep,
    DoWorkflow, DriveError, DriveOpts, EdgeKind, FixedVec, FnDoWorkflow, GraceBudget, GraphEdge,
    GraphError, GraphPlant, HandleOp, HandleSlot, Handler, Join, LeaseError, LeasePlant, LeasedBuf,
    Machine, MachineGraph, Perform, Race, RaceOutcome, RecordHandler, Request, ReturnBuf,
    RingBufId, RingGroupId, ScopeBudget, Script, ScriptError, StateId, StateNode, Stopped,
    TaskFrame, TaskFramePlant, TranscriptEntry, Turn, decode_do_status, drive, drive_do,
    drive_do_result, emit_lean, run_sub, verify_graph, verify_graph_with, with_brand,
};

mod buchi;
mod composition;
mod graph;
mod lease;
mod myhill_nerode;
mod primitives;
mod record;
mod task_frame;
mod terminals;
mod transport;
mod verified_race;
mod workflow;

// Shared by the transport, transcript recording and compiled workflow suites.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct ConnToken {
    slot: u32,
    generation: NonZeroU32,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum TransportReq {
    Send { conn: ConnToken, offset: usize, len: usize },
    RecvWithTimeout { conn: ConnToken, timeout_ms: u32 },
    Close { conn: ConnToken },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum NetErr {
    Reset,
    TimedOut,
    CloseFailed,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum TransportAns {
    Sent(Result<usize, NetErr>),
    RecvOrTimeout(RaceOutcome<Result<usize, NetErr>, ()>),
    Closed(Result<(), NetErr>),
}

impl Request for TransportReq {
    type Answer<'s> = TransportAns;
}

#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
enum ExchangePlant {
    #[default]
    None,
    /// Planted bug: assume full send on partial write (`sent = total_len` instead of `sent + n`).
    IgnoreShortSend,
    /// Planted bug: return `Fail(err)` directly on send/recv error without closing `conn`.
    SkipCloseOnError,
}

enum HttpExchange {
    Init { conn: ConnToken, req_len: usize, resp_target: usize, plant: ExchangePlant },
    Sending { conn: ConnToken, sent: usize, req_len: usize, resp_target: usize, plant: ExchangePlant },
    Receiving { conn: ConnToken, got: usize, resp_target: usize, plant: ExchangePlant },
    Closing { outcome: Result<usize, NetErr> },
}

impl HttpExchange {
    fn new(conn: ConnToken, req_len: usize, resp_target: usize, plant: ExchangePlant) -> Self {
        Self::Init { conn, req_len, resp_target, plant }
    }
}

impl Machine for HttpExchange {
    type Req = TransportReq;
    type Out = usize;
    type Err = NetErr;

    fn start(self, _cx: &mut ()) -> Turn<Self, Self::Req, Self::Out, Self::Err> {
        match self {
            HttpExchange::Init { conn, req_len, resp_target, plant } => Turn::Ask {
                request: TransportReq::Send { conn, offset: 0, len: req_len },
                next: HttpExchange::Sending { conn, sent: 0, req_len, resp_target, plant },
            },
            HttpExchange::Sending { .. } | HttpExchange::Receiving { .. }
            | HttpExchange::Closing { .. } => unreachable!("start called on non-Init state"),
        }
    }

    fn resume(self, answer: TransportAns, _cx: &mut ()) -> Turn<Self, Self::Req, Self::Out, Self::Err> {
        match (self, answer) {
            (
                HttpExchange::Sending { conn, sent, req_len, resp_target, plant },
                TransportAns::Sent(Ok(n)),
            ) => {
                let next_sent = if plant == ExchangePlant::IgnoreShortSend {
                    req_len
                } else {
                    sent.saturating_add(n)
                };
                if next_sent < req_len {
                    Turn::Ask {
                        request: TransportReq::Send { conn, offset: next_sent, len: req_len - next_sent },
                        next: HttpExchange::Sending { conn, sent: next_sent, req_len, resp_target, plant },
                    }
                } else {
                    Turn::Ask {
                        request: TransportReq::RecvWithTimeout { conn, timeout_ms: 500 },
                        next: HttpExchange::Receiving { conn, got: 0, resp_target, plant },
                    }
                }
            }
            (
                HttpExchange::Sending { conn, plant, .. },
                TransportAns::Sent(Err(e)),
            ) => {
                if plant == ExchangePlant::SkipCloseOnError {
                    Turn::Fail(e)
                } else {
                    Turn::Ask {
                        request: TransportReq::Close { conn },
                        next: HttpExchange::Closing { outcome: Err(e) },
                    }
                }
            }
            (
                HttpExchange::Receiving { conn, got, resp_target, plant },
                TransportAns::RecvOrTimeout(RaceOutcome::First(Ok(n))),
            ) => {
                let next_got = got.saturating_add(n);
                if next_got < resp_target && n > 0 {
                    Turn::Ask {
                        request: TransportReq::RecvWithTimeout { conn, timeout_ms: 500 },
                        next: HttpExchange::Receiving { conn, got: next_got, resp_target, plant },
                    }
                } else {
                    Turn::Ask {
                        request: TransportReq::Close { conn },
                        next: HttpExchange::Closing { outcome: Ok(next_got) },
                    }
                }
            }
            (
                HttpExchange::Receiving { conn, plant, .. },
                TransportAns::RecvOrTimeout(RaceOutcome::First(Err(e))),
            ) => {
                if plant == ExchangePlant::SkipCloseOnError {
                    Turn::Fail(e)
                } else {
                    Turn::Ask {
                        request: TransportReq::Close { conn },
                        next: HttpExchange::Closing { outcome: Err(e) },
                    }
                }
            }
            (
                HttpExchange::Receiving { conn, plant, .. },
                TransportAns::RecvOrTimeout(RaceOutcome::Second(())),
            ) => {
                if plant == ExchangePlant::SkipCloseOnError {
                    Turn::Fail(NetErr::TimedOut)
                } else {
                    Turn::Ask {
                        request: TransportReq::Close { conn },
                        next: HttpExchange::Closing { outcome: Err(NetErr::TimedOut) },
                    }
                }
            }
            (HttpExchange::Closing { outcome }, TransportAns::Closed(close_res)) => {
                match (outcome, close_res) {
                    (Ok(n), Ok(())) => Turn::Done(n),
                    (Ok(_), Err(close_err)) => Turn::Fail(close_err),
                    (Err(io_err), _) => Turn::Fail(io_err),
                }
            }
            (HttpExchange::Init { .. }, _)
            | (HttpExchange::Sending { .. }, TransportAns::RecvOrTimeout(_) | TransportAns::Closed(_))
            | (HttpExchange::Receiving { .. }, TransportAns::Sent(_) | TransportAns::Closed(_))
            | (HttpExchange::Closing { .. }, TransportAns::Sent(_) | TransportAns::RecvOrTimeout(_)) => {
                unreachable!("answer always matches active waiting state")
            }
        }
    }

    fn on_cancel(
        self,
        _stopped: Stopped,
        _cx: &mut (),
    ) -> CancelAction<Turn<Self, Self::Req, Self::Out, Self::Err>> {
        match self {
            HttpExchange::Sending { conn, .. } | HttpExchange::Receiving { conn, .. } => {
                CancelAction::Cleanup(Turn::Ask {
                    request: TransportReq::Close { conn },
                    next: HttpExchange::Closing { outcome: Err(NetErr::Reset) },
                })
            }
            HttpExchange::Init { .. } | HttpExchange::Closing { .. } => CancelAction::Abandon,
        }
    }
}
