//! Solver synchronization: named locks for parallel drivers, checked borrows for serial ones.

#[cfg(feature = "parallel")]
pub(crate) use blaze_lock::{Lock, LockGuard, ReadLock, Signal};

#[cfg(not(feature = "parallel"))]
pub(crate) use serial::{Lock, LockGuard, ReadLock, Signal};

#[cfg(not(feature = "parallel"))]
mod serial {
    use core::cell::{Cell, Ref, RefCell, RefMut};
    use core::time::Duration;

    // RefCell deliberately supplies no Sync implementation. A conflicting solver borrow
    // is a bug and fails at the borrow, instead of blocking the only executing thread.
    pub(crate) struct Lock<T: ?Sized>(RefCell<T>);
    pub(crate) type LockGuard<'a, T> = RefMut<'a, T>;

    impl<T> Lock<T> {
        pub(crate) const fn new(_name: &'static str, value: T) -> Self {
            Self(RefCell::new(value))
        }

        pub(crate) fn into_inner(self) -> T {
            self.0.into_inner()
        }
    }

    impl<T: ?Sized> Lock<T> {
        pub(crate) fn lock(&self) -> LockGuard<'_, T> {
            self.0.borrow_mut()
        }
    }

    pub(crate) struct ReadLock<T: ?Sized>(RefCell<T>);

    impl<T> ReadLock<T> {
        pub(crate) const fn new(_name: &'static str, value: T) -> Self {
            Self(RefCell::new(value))
        }

        pub(crate) fn into_inner(self) -> T {
            self.0.into_inner()
        }
    }

    impl<T: ?Sized> ReadLock<T> {
        pub(crate) fn read(&self) -> Ref<'_, T> {
            self.0.borrow()
        }

        pub(crate) fn write(&self) -> RefMut<'_, T> {
            self.0.borrow_mut()
        }
    }

    pub(crate) struct Signal {
        name: &'static str,
        notified: Cell<bool>,
    }

    impl Signal {
        pub(crate) const fn new(name: &'static str) -> Self {
            Self { name, notified: Cell::new(false) }
        }

        pub(crate) fn notify_all(&self) {
            self.notified.set(true);
        }

        pub(crate) fn wait_while_for<T: ?Sized>(
            &self,
            guard: &mut LockGuard<'_, T>,
            mut condition: impl FnMut(&mut T) -> bool,
            _most: Duration,
        ) -> bool {
            self.notified.take();
            assert!(
                !condition(&mut **guard),
                "{}: a serial solver cannot wait for another worker",
                self.name,
            );
            false
        }
    }
}
