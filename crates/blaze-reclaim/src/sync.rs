//! The atomics and thread-local this crate's slots and epoch use: `core`'s atomics and `std`'s
//! `thread_local!`, or under `cfg(blaze_check)` the model checker's (docs/plan/design/model-checker.md
//! "The switch").

#[cfg(not(blaze_check))]
pub(crate) use core::sync::atomic;
#[cfg(not(blaze_check))]
pub(crate) use std::thread_local;

#[cfg(blaze_check)]
pub(crate) use blaze_check::{sync::atomic, thread_local};

#[cfg(blaze_check)]
use std::{
    cell::{Cell, RefCell},
    mem::ManuallyDrop,
    rc::Rc,
};

#[cfg(blaze_check)]
use super::Local;

#[cfg(blaze_check)]
thread_local! {
    pub(super) static LOCAL: Rc<Local> = Rc::new(Local {
        slot: Cell::new(None),
        depth: Cell::new(0),
    });
}

// blaze-check marks every key gone *before* running any destructor. Keep an
// extra reference while a task is active, even if its guard drops before LOCAL.
// Model threads share an OS thread, but ThreadId includes the execution epoch.
#[cfg(blaze_check)]
std::thread_local! {
    // Outside a model, this must also outlive native LOCAL. Release the
    // backing allocation when the last task leaves.
    static ACTIVE: ManuallyDrop<RefCell<Vec<(blaze_check::thread::ThreadId, Rc<Local>)>>> =
        const { ManuallyDrop::new(RefCell::new(Vec::new())) };
}

#[cfg(blaze_check)]
pub(super) fn with_local<R>(f: impl FnOnce(&Local) -> R) -> R {
    let id = blaze_check::thread::current().id();
    let active = ACTIVE.with(|active| {
        active.borrow().iter().find(|(key, _)| *key == id).map(|(_, local)| Rc::clone(local))
    });
    let local = match active {
        Some(local) => local,
        None => match LOCAL.try_with(Rc::clone) {
            Ok(local) => local,
            Err(_destroyed) => Rc::new(Local { slot: Cell::new(None), depth: Cell::new(0) }),
        },
    };
    // Never hold a carrier borrow across an atomic operation or slot release.
    let was_active = local.depth.get() != 0;
    let result = f(&local);
    if was_active != (local.depth.get() != 0) {
        ACTIVE.with(|active| {
            let mut active = active.borrow_mut();
            if was_active {
                active.retain(|(key, _)| *key != id);
                if active.is_empty() {
                    *active = Vec::new();
                }
            } else {
                active.push((id, Rc::clone(&local)));
            }
        });
    }
    result
}
