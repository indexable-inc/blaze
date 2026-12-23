use core::time::Duration;

use blaze_core::FileName;
use blaze_machine::{CancelAction, DriveOpts, Machine, Stopped, Turn};
use blaze_own::{testing::heap, with_brand};

use crate::watch::req::{
    SimWatchHandler, SimWatchOpts, WatchAns, WatchChange, WatchChangeKind, WatchDirOpts,
    WatchDirReq, WatchError, WatchHandle, WatchReq,
};
use crate::{
    io::{Io, Limits, SimWorld},
    mem::TASK_FRAME,
};

enum WatchOneChangeMachine<'io, 'a> {
    Init { dir: &'a str },
    Opening,
    Waiting { watch: WatchHandle<'io> },
    Closing { out: Result<Option<WatchChange>, WatchError> },
}

impl<'io, 'a> Machine for WatchOneChangeMachine<'io, 'a> {
    type Req = WatchReq<'io, 'a>;
    type Out = Option<WatchChange>;
    type Err = WatchError;

    fn start(self, _cx: &mut ()) -> Turn<Self, Self::Req, Self::Out, Self::Err> {
        match self {
            WatchOneChangeMachine::Init { dir } => Turn::Ask {
                request: WatchReq::WatchDir(WatchDirReq::new(WatchDirOpts {
                    dir,
                    recursive: true,
                })),
                next: WatchOneChangeMachine::Opening,
            },
            _ => unreachable!("WatchOneChangeMachine::start called on non-Init state"),
        }
    }

    fn resume(
        self,
        answer: WatchAns<'io>,
        _cx: &mut (),
    ) -> Turn<Self, Self::Req, Self::Out, Self::Err> {
        match (self, answer) {
            (WatchOneChangeMachine::Opening, WatchAns::Watched(Ok(watch))) => {
                let poll = watch.next_change();
                Turn::Ask {
                    request: WatchReq::NextChange(poll),
                    next: WatchOneChangeMachine::Waiting { watch },
                }
            }
            (WatchOneChangeMachine::Opening, WatchAns::Watched(Err(err))) => Turn::Fail(err),
            (WatchOneChangeMachine::Waiting { watch }, WatchAns::Change(res)) => Turn::Ask {
                request: WatchReq::Unwatch(watch.unwatch()),
                next: WatchOneChangeMachine::Closing { out: res },
            },
            (WatchOneChangeMachine::Closing { out: Ok(change) }, WatchAns::Unwatched(Ok(()))) => {
                Turn::Done(change)
            }
            (WatchOneChangeMachine::Closing { out: Ok(_) }, WatchAns::Unwatched(Err(err))) => {
                Turn::Fail(err)
            }
            (WatchOneChangeMachine::Closing { out: Err(err) }, WatchAns::Unwatched(_)) => {
                Turn::Fail(err)
            }
            _ => unreachable!("typed WatchAns always matches active state"),
        }
    }

    fn on_cancel(
        self,
        _stopped: Stopped,
        _cx: &mut (),
    ) -> CancelAction<Turn<Self, Self::Req, Self::Out, Self::Err>> {
        match self {
            WatchOneChangeMachine::Waiting { watch } => CancelAction::Cleanup(Turn::Ask {
                request: WatchReq::Unwatch(watch.unwatch()),
                next: WatchOneChangeMachine::Closing { out: Ok(None) },
            }),
            WatchOneChangeMachine::Init { .. }
            | WatchOneChangeMachine::Opening
            | WatchOneChangeMachine::Closing { .. } => CancelAction::Abandon,
        }
    }
}

#[test]
fn cx_run_watch_dir_and_unwatch() {
    let h = heap();
    let io = Io::simulated(SimWorld::new(97, Limits::USUAL));
    let cx = io.cx(Duration::from_secs(10), TASK_FRAME).expect("root cx");

    with_brand(|brand| {
        let mut handler = SimWatchHandler::new(SimWatchOpts {
            brand,
            max_watches: 4,
            alloc: h.alloc(),
        });

        // 1. Direct Cx::run lifecycle: WatchDirReq -> push_change -> NextChangeReq -> UnwatchReq.
        let watch = cx
            .run(
                "bstd.watch.dir",
                &mut handler,
                WatchDirReq::new(WatchDirOpts { dir: "src", recursive: true }),
            )
            .expect("handler perform watch_dir")
            .expect("watch_dir ok");
        assert_eq!(handler.live_watches(), 1);
        assert_eq!(handler.is_recursive(&watch), Ok(true));

        let created = WatchChange::file(
            FileName::new("src/main.rs").expect("valid filename"),
            WatchChangeKind::Created,
        );
        let modified = WatchChange::file(
            FileName::new("src/lib.rs").expect("valid filename"),
            WatchChangeKind::Modified,
        );
        handler.push_change(&watch, created.clone()).expect("push created");
        handler.push_change(&watch, modified.clone()).expect("push modified");

        let first = cx
            .run("bstd.watch.next_1", &mut handler, watch.next_change())
            .expect("handler perform next 1")
            .expect("next 1 ok");
        assert_eq!(first, Some(created));

        let second = cx
            .run("bstd.watch.next_2", &mut handler, watch.next_change())
            .expect("handler perform next 2")
            .expect("next 2 ok");
        assert_eq!(second, Some(modified));

        let empty = cx
            .run("bstd.watch.next_empty", &mut handler, watch.next_change())
            .expect("handler perform next empty")
            .expect("next empty ok");
        assert_eq!(empty, None);

        // Capture a NextChangeReq before unwatching to prove generational invalidation.
        let stale_poll = watch.next_change();
        cx.run("bstd.watch.unwatch", &mut handler, watch.unwatch())
            .expect("handler perform unwatch")
            .expect("unwatch ok");
        assert_eq!(handler.live_watches(), 0);

        let stale_res = cx
            .run("bstd.watch.next_stale", &mut handler, stale_poll)
            .expect("handler perform stale poll");
        assert!(matches!(stale_res, Err(WatchError::StaleHandle { .. })));

        // 2. Driving WatchOneChangeMachine over WatchReq through Cx::drive_machine.
        let expected = WatchChange::file(
            FileName::new("Cargo.toml").expect("valid filename"),
            WatchChangeKind::Modified,
        );
        handler.queue_for_dir("pkg", expected.clone()).expect("queue_for_dir");

        let got = cx
            .drive_machine(
                "bstd.watch.machine",
                &mut handler,
                &mut (),
                WatchOneChangeMachine::Init { dir: "pkg" },
                DriveOpts { max_steps: 8 },
            )
            .expect("watch machine succeeds");
        assert_eq!(got, Some(expected));
        assert_eq!(handler.finish_check(), Ok(()));
    });
}
