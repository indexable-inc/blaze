//! The macOS direct read the thread-local access sequence rests on (`pass/tls_index.rs`; the
//! sequence itself is run natively by blaze-build's `tls/index_tests.rs`).

#![cfg(all(target_arch = "aarch64", target_os = "macos"))]

// SAFETY: Darwin's pthread_key_t is unsigned long, pointer-sized on arm64.
unsafe extern "C" {
    fn pthread_key_create(key: *mut usize, destructor: Option<unsafe extern "C" fn(*mut u8)>) -> i32;
    fn pthread_key_delete(key: usize) -> i32;
    fn pthread_getspecific(key: usize) -> *mut u8;
    fn pthread_setspecific(key: usize, value: *const u8) -> i32;
}

/// A Darwin key owned until both scoped threads have exited.
#[repr(transparent)]
pub(crate) struct Key(usize);

impl Key {
    pub(crate) fn new() -> Self {
        let mut key = 0usize;
        // SAFETY: live out-parameter. The values are thread-owned, with no destructor.
        assert_eq!(unsafe { pthread_key_create(&mut key, None) }, 0);
        Self(key)
    }

    pub(crate) fn offset(&self) -> usize {
        self.0 * 8
    }

    pub(crate) fn get(&self) -> *mut u8 {
        // SAFETY: the key is live while borrowed.
        unsafe { pthread_getspecific(self.0) }
    }

    pub(crate) fn set(&self, value: *const u8) {
        // SAFETY: the key is live and has no destructor. pthread stores only the pointer.
        assert_eq!(unsafe { pthread_setspecific(self.0, value) }, 0);
    }

    /// Darwin's _pthread_getspecific_direct indexes one word per key.
    pub(crate) fn slot(&self) -> *mut *mut u8 {
        let base: usize;
        // SAFETY: reading tpidrro_el0 has no effect and is permitted on Darwin.
        unsafe { core::arch::asm!("mrs {}, tpidrro_el0", out(reg) base) };
        let slots = (base & !7) as *mut *mut u8;
        assert!(!slots.is_null());
        slots.wrapping_add(self.0)
    }

    fn direct(&self) -> *mut u8 {
        // SAFETY: Darwin keeps the thread's slots live and pointer-aligned for its lifetime.
        // This allocated key indexes its own initialized word on the current thread.
        unsafe { self.slot().read() }
    }
}

impl Drop for Key {
    fn drop(&mut self) {
        // SAFETY: sole owner of this successfully created key, after scoped threads join.
        assert_eq!(unsafe { pthread_key_delete(self.0) }, 0);
    }
}

/// macOS private ABI (rule 45): the direct read `tls_addr` emits equals `pthread_getspecific`,
/// on two threads with different values.
#[test]
fn the_direct_tsd_read_equals_pthread_getspecific() {
    let key = Key::new();
    let check = |mark: usize| {
        assert!(key.direct().is_null(), "a fresh thread's slot is empty");
        key.set(mark as *const u8);
        let official = key.get();
        assert_eq!(official as usize, mark);
        assert_eq!(key.direct(), official, "the direct read of key {}", key.0);
    };
    std::thread::scope(|s| {
        s.spawn(|| check(0x1111_0000));
        s.spawn(|| check(0x2222_0000));
    });
}
