//! Static records from independent modules in one linked image.
//! Each image owns its registries. Never unload a module while references
//! to its records survive. Iteration order is unspecified.
#![no_std]

/// A snapshot starts at the current head. Publishing later cannot change it.
pub struct Registry<T: Sync + 'static> {
    head: core::sync::atomic::AtomicPtr<Entry<T>>,
}

#[doc(hidden)]
pub struct Entry<T: Sync + 'static> {
    value: T,
    linked: core::sync::atomic::AtomicBool,
    next: core::sync::atomic::AtomicPtr<Self>,
}

impl<T: Sync + 'static> Entry<T> {
    pub const fn new(value: T) -> Self {
        Self {
            value,
            linked: core::sync::atomic::AtomicBool::new(false),
            next: core::sync::atomic::AtomicPtr::new(core::ptr::null_mut()),
        }
    }
}

impl<T: Sync + 'static> Registry<T> {
    #[must_use]
    pub const fn new() -> Self {
        Self { head: core::sync::atomic::AtomicPtr::new(core::ptr::null_mut()) }
    }

    #[doc(hidden)]
    pub fn link(&'static self, entry: &'static Entry<T>) {
        use core::sync::atomic::Ordering::{Acquire, AcqRel, Relaxed};
        // A repeated initializer must never create a cycle.
        if entry.linked.swap(true, Relaxed) {
            return;
        }
        let mut head = self.head.load(Acquire);
        let ptr = core::ptr::from_ref(entry).cast_mut();
        loop {
            entry.next.store(head, Relaxed);
            // Each failure accounts for one other static entry. No removal.
            match self.head.compare_exchange(head, ptr, AcqRel, Acquire) {
                Ok(_) => return,
                Err(current) => head = current,
            }
        }
    }

    pub fn records(&self) -> impl Iterator<Item = &'static T> {
        let mut ptr = self.head.load(core::sync::atomic::Ordering::Acquire);
        core::iter::from_fn(move || {
            // SAFETY: link publishes only shared static entries. Its release
            // follows the final next write and acquires the previous head.
            let entry = unsafe { ptr.as_ref() }?;
            ptr = entry.next.load(core::sync::atomic::Ordering::Relaxed);
            Some(&entry.value)
        })
    }
}

impl<T: Sync + 'static> Default for Registry<T> {
    fn default() -> Self {
        Self::new()
    }
}

/// Link a constant record before main, with no allocator or runtime services.
#[macro_export]
macro_rules! register {
    ($registry:path, $ty:ty, $value:expr $(,)?) => {
        const _: () = {
            static ENTRY: $crate::Entry<$ty> = $crate::Entry::new($value);
            extern "C" fn init() {
                ($registry).link(&ENTRY);
            }
            // SAFETY: each loader expects a C initializer pointer in this section.
            #[used]
            #[cfg_attr(target_vendor = "apple", unsafe(link_section = "__DATA,__mod_init_func"))]
            #[cfg_attr(target_os = "linux", unsafe(link_section = ".init_array"))]
            #[cfg_attr(windows, unsafe(link_section = ".CRT$XCU"))]
            static INIT: extern "C" fn() = init;
            #[cfg(not(any(target_vendor = "apple", target_os = "linux", windows)))]
            compile_error!("static registration needs an initializer section for this target");
        };
    };
}

#[cfg(test)]
mod tests {
    static NUMBERS: super::Registry<u8> = super::Registry::new();
    crate::register!(NUMBERS, u8, 3);
    crate::register!(NUMBERS, u8, 7);

    #[test]
    fn linked_before_main() {
        assert_eq!(NUMBERS.records().count(), 2);
        assert_eq!(NUMBERS.records().copied().sum::<u8>(), 10);
    }

    #[test]
    fn repeated_initialization_preserves_snapshot() {
        static LIST: super::Registry<u8> = super::Registry::new();
        static A: super::Entry<u8> = super::Entry::new(1);
        static B: super::Entry<u8> = super::Entry::new(2);
        LIST.link(&A);
        let before = LIST.records();
        LIST.link(&B);
        LIST.link(&A);
        assert!(before.copied().eq([1]));
        assert!(LIST.records().take(3).copied().eq([2, 1]));
    }
}
