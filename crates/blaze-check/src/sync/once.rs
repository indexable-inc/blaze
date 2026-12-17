//! `std::sync::OnceLock`. The value is in `std`'s cell; the model keeps the cell's state in
//! this execution (empty, being initialized by a thread, done) and the clock its initializer
//! released. A `static` cell an earlier execution set stays set, as one set before the model:
//! its initializer must do no operation the model sees.

use core::{fmt, panic::Location, sync::atomic::AtomicU64 as Id};

use crate::rt::{self, At, Kind, Op, Runtime, locks::Found};

enum Init {
    Native,
    Done,
    Run,
}

pub struct OnceLock<T> {
    id: Id,
    cell: std::sync::OnceLock<T>,
}

impl<T> OnceLock<T> {
    pub const fn new() -> OnceLock<T> {
        OnceLock { id: Id::new(0), cell: std::sync::OnceLock::new() }
    }

    fn object(&self, rt: &mut Runtime) -> u32 {
        rt.once(&self.id, self.cell.get().is_some())
    }

    fn done(&self) -> &T {
        self.cell.get().unwrap_or_else(|| rt::stop("completed once cell is empty".into()))
    }

    #[track_caller]
    pub fn get(&self) -> Option<&T> {
        let found = rt::op(
            Location::caller(),
            "OnceLock::get",
            |rt| Ok(Op { obj: self.object(rt), kind: Kind::Read }),
            |rt| {
                let obj = self.object(rt);
                rt.once_look(obj, false)
            },
        );
        match found {
            None => self.cell.get(),
            Some(Found::Done) => Some(self.done()),
            Some(Found::Run | Found::Empty) => None,
        }
    }

    pub fn get_mut(&mut self) -> Option<&mut T> {
        // `&mut` orders this with every other access; the model starts the cell again from
        // what it holds after.
        *self.id.get_mut() = 0;
        self.cell.get_mut()
    }

    fn begin(&self, at: At) -> Init {
        loop {
            let found = rt::op(
                at,
                "OnceLock::get_or_init",
                |rt| {
                    let obj = self.object(rt);
                    rt.once_wait(obj)?;
                    Ok(Op { obj, kind: Kind::Write })
                },
                |rt| {
                    let obj = self.object(rt);
                    rt.once_look(obj, true)
                },
            );
            match found {
                None => return Init::Native,
                Some(Found::Done) => return Init::Done,
                Some(Found::Run) => return Init::Run,
                // Another thread initializes it. Look again after the wait.
                Some(Found::Empty) => {}
            }
        }
    }

    fn finish(&self, at: At, result: std::thread::Result<T>) -> &T {
        // A concurrent get can still see an empty cell after the last
        // operation of the initializer and before publication.
        let finished = rt::op(
            at,
            "OnceLock::finish",
            |rt| Ok(Op { obj: self.object(rt), kind: Kind::Opaque }),
            |rt| {
                let obj = self.object(rt);
                rt.once_finish(obj, result.is_ok());
                Ok(())
            },
        );
        if finished.is_none() {
            rt::stop("an initializer left its model".into());
        }
        let value = match result {
            Ok(value) => value,
            Err(payload) => std::panic::resume_unwind(payload),
        };
        if self.cell.set(value).is_err() {
            rt::stop("a once cell was set while the model initialized it".into());
        }
        self.done()
    }

    #[track_caller]
    pub fn set(&self, value: T) -> Result<(), T> {
        let at = Location::caller();
        match self.begin(at) {
            Init::Native => self.cell.set(value),
            Init::Done => Err(value),
            Init::Run => {
                self.finish(at, Ok(value));
                Ok(())
            }
        }
    }

    #[track_caller]
    pub fn get_or_init<F: FnOnce() -> T>(&self, f: F) -> &T {
        let at = Location::caller();
        match self.begin(at) {
            Init::Native => self.cell.get_or_init(f),
            Init::Done => self.done(),
            Init::Run => self.finish(at, std::panic::catch_unwind(core::panic::AssertUnwindSafe(f))),
        }
    }

    pub fn into_inner(self) -> Option<T> {
        self.cell.into_inner()
    }

    pub fn take(&mut self) -> Option<T> {
        *self.id.get_mut() = 0;
        self.cell.take()
    }
}

impl<T> Default for OnceLock<T> {
    fn default() -> OnceLock<T> {
        OnceLock::new()
    }
}

impl<T> From<T> for OnceLock<T> {
    fn from(value: T) -> OnceLock<T> {
        OnceLock { id: Id::new(0), cell: std::sync::OnceLock::from(value) }
    }
}

impl<T: Clone> Clone for OnceLock<T> {
    fn clone(&self) -> OnceLock<T> {
        match self.get() {
            Some(value) => OnceLock::from(value.clone()),
            None => OnceLock::new(),
        }
    }
}

impl<T: fmt::Debug> fmt::Debug for OnceLock<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let _ = self.get();
        fmt::Debug::fmt(&self.cell, f)
    }
}

impl<T: PartialEq> PartialEq for OnceLock<T> {
    fn eq(&self, other: &OnceLock<T>) -> bool {
        self.get() == other.get()
    }
}

impl<T: Eq> Eq for OnceLock<T> {}
