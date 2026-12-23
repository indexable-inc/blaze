//! Apple Objective-C runtime. Each caller supplies the exact method ABI.
//! Use naturally aligned C records, pointers and scalars only. A nil receiver
//! may leave indirect results uninitialized. Keep exceptions out of Rust.
#![no_std]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::trust(unsafe, reason = "Apple runtime dispatch and manual object ownership")]
#![cfg(target_vendor = "apple")]

use core::ffi::{CStr, c_char, c_void};
use core::ptr::NonNull;

#[link(name = "Foundation", kind = "framework")]
unsafe extern "C" {}

/// Opaque Objective-C object or class pointer (`id` / `Class`).
pub type Id = *mut c_void;

/// Opaque Objective-C selector pointer (`SEL`).
pub type Sel = *mut c_void;

// Darwin objc/objc.h defines BOOL as signed char on Intel macOS, where
// nonzero results other than 1 are possible, and as C bool on Apple Silicon.
#[cfg(target_arch = "x86_64")]
pub type Bool = i8;
#[cfg(target_arch = "x86_64")]
pub const YES: Bool = 1;
#[cfg(target_arch = "x86_64")]
pub const NO: Bool = 0;
#[cfg(not(target_arch = "x86_64"))]
pub type Bool = bool;
#[cfg(not(target_arch = "x86_64"))]
pub const YES: Bool = true;
#[cfg(not(target_arch = "x86_64"))]
pub const NO: Bool = false;

/// `NSUTF8StringEncoding` from Foundation.
const NS_UTF8_STRING_ENCODING: usize = 4;

// SAFETY: Darwin id, SEL and pool tokens are opaque pointers. Message entry
// points are only used by address, with the method ABI selected below.
#[link(name = "objc")]
unsafe extern "C" {
    fn objc_getClass(name: *const c_char) -> Id;
    fn sel_registerName(name: *const c_char) -> Sel;
    fn objc_msgSend();
    #[cfg(target_arch = "x86_64")]
    fn objc_msgSend_stret();
    fn objc_autoreleasePoolPush() -> *mut c_void;
    fn objc_autoreleasePoolPop(pool: *mut c_void);
    fn objc_retain(obj: Id) -> Id;
    fn objc_release(obj: Id);
}

/// RAII Objective-C autorelease pool guard (`objc_autoreleasePoolPush` / `Pop`).
///
/// `!Send` and `!Sync` because autorelease pools are strictly thread-local stacks.
pub struct AutoreleasePool(*mut c_void);

impl AutoreleasePool {
    /// Drain autoreleased objects after the callback, including on unwind.
    /// Keep ownership of the token private so nested callbacks cannot pop the
    /// outer pool first and leave the inner pool with an invalid token.
    #[inline]
    pub fn with<R>(body: impl FnOnce() -> R) -> R {
        let _pool = Self::new();
        body()
    }

    /// Bind to a local for one lexical scope, never move it out of that scope.
    #[inline]
    fn new() -> Self {
        // SAFETY: `objc_autoreleasePoolPush` initializes a thread-local pool frame and returns
        // an opaque token to be balanced by `objc_autoreleasePoolPop` on the same thread.
        let token = unsafe { objc_autoreleasePoolPush() };
        Self(token)
    }
}

impl Drop for AutoreleasePool {
    #[inline]
    fn drop(&mut self) {
        // SAFETY: The token came from this thread's push. All constructors
        // bind the !Send guard locally, so nested pools have already popped.
        unsafe { objc_autoreleasePoolPop(self.0) };
    }
}
/// Registers and returns an Objective-C selector for a NUL-terminated ASCII name.
#[inline]
pub fn sel(name: &CStr) -> Sel {
    // SAFETY: `name` is a valid NUL-terminated C string; `sel_registerName` is thread-safe.
    unsafe { sel_registerName(name.as_ptr()) }
}

/// Looks up an Objective-C class by NUL-terminated name (returns null if not loaded).
#[inline]
pub fn cls(name: &CStr) -> Id {
    // SAFETY: `name` is a valid NUL-terminated C string; `objc_getClass` returns a Class or null.
    unsafe { objc_getClass(name.as_ptr()) }
}

/// Retains a non-null Objective-C object (`objc_retain`).
///
/// # Safety
/// SAFETY: If non-null, `obj` must point to a live Objective-C object.
#[inline]
pub unsafe fn retain(obj: Id) -> Id {
    if obj.is_null() {
        return core::ptr::null_mut();
    }
    // SAFETY: Caller guarantees `obj` is a valid live Objective-C object.
    unsafe { objc_retain(obj) }
}

/// Releases a non-null Objective-C object (`objc_release`).
///
/// # Safety
/// SAFETY: If non-null, `obj` must point to an owned (+1) Objective-C object not used after release.
#[inline]
pub unsafe fn release(obj: Id) {
    if obj.is_null() {
        return;
    }
    // SAFETY: Caller guarantees `obj` is a valid owned (+1) Objective-C object.
    unsafe { objc_release(obj) };
}

// All return types here are scalars, pointers, or naturally aligned C records.
// On x86_64 the large records (MTLSize and MTLAccelerationStructureSizes) put
// the hidden result pointer before self. On arm64 objc_msgSend handles both
// indirect results in x8 and direct returns such as CGRect in d0..d3.
#[inline]
fn message_entry<R>() -> unsafe extern "C" fn() {
    #[cfg(target_arch = "x86_64")]
    if core::mem::size_of::<R>() > 16 {
        return objc_msgSend_stret;
    }
    objc_msgSend
}

/// Creates an autoreleased `NSString` from a Rust UTF-8 slice without NUL-termination copying.
///
/// Must be called within an active [`AutoreleasePool`].
pub fn ns_string_from_str(s: &str) -> Id {
    let string_cls = cls(c"NSString");
    if string_cls.is_null() {
        return core::ptr::null_mut();
    }
    // SAFETY: `NSString` responds to `+alloc` returning an uninitialized `NSString*`.
    let raw: Id = unsafe { msg0(string_cls, sel(c"alloc")) };
    if raw.is_null() {
        return core::ptr::null_mut();
    }
    // SAFETY: `s.as_ptr()` is valid for `s.len()` UTF-8 bytes; `initWithBytes:length:encoding:`
    // copies the bytes and returns an owned (+1) `NSString*` (or nil).
    let init: Id = unsafe {
        msg3(
            raw,
            sel(c"initWithBytes:length:encoding:"),
            s.as_ptr(),
            s.len(),
            NS_UTF8_STRING_ENCODING,
        )
    };
    if init.is_null() {
        return core::ptr::null_mut();
    }
    // SAFETY: `init` is an owned (+1) `NSString*`; autoreleasing binds it to the active pool.
    unsafe { msg0(init, sel(c"autorelease")) }
}

pub fn pool<R>(body: impl FnOnce() -> R) -> R {
    AutoreleasePool::with(body)
}

/// # Safety
/// Pass nil or a live NSString. Keep its UTF8String storage alive and
/// immutable for the borrow, including the current autorelease pool.
pub unsafe fn utf8<'a>(string: Id) -> Option<&'a str> {
    if string.is_null() {
        return None;
    }
    let bytes: *const u8 = unsafe { msg0(string, sel(c"UTF8String")) };
    if bytes.is_null() {
        return None;
    }
    let len: usize = unsafe {
        msg1(string, sel(c"lengthOfBytesUsingEncoding:"), NS_UTF8_STRING_ENCODING)
    };
    if len > isize::MAX as usize {
        return None;
    }
    core::str::from_utf8(unsafe { core::slice::from_raw_parts(bytes, len) }).ok()
}

/// One strong reference confined to its owning thread.
#[derive(Debug)]
pub struct Owned(NonNull<c_void>);

impl Owned {
    /// # Safety
    /// Transfer one +1 reference or pass nil.
    pub unsafe fn from_raw(object: Id) -> Option<Self> {
        NonNull::new(object).map(Self)
    }

    /// # Safety
    /// Pass nil or an initialized object that can be retained on this thread.
    pub unsafe fn retain(object: Id) -> Option<Self> {
        unsafe { Self::from_raw(retain(object)) }
    }

    pub fn as_ptr(&self) -> Id {
        self.0.as_ptr()
    }
}

impl Clone for Owned {
    fn clone(&self) -> Self {
        unsafe { retain(self.as_ptr()) };
        Self(self.0)
    }
}

impl Drop for Owned {
    fn drop(&mut self) {
        unsafe { release(self.as_ptr()) };
    }
}

// A variadic call puts floating point arguments in the wrong place on arm64.
macro_rules! messages {
    ($name:ident $(, $a:ident: $ty:ident)*) => {
        /// # Safety
        /// The receiver must implement the selector with these exact C argument
        /// and result types. Obey method ownership, lifetime and thread rules.
        #[inline]
        pub unsafe fn $name<$($ty,)* R>(obj: Id, selector: Sel, $($a: $ty),*) -> R {
            let send: unsafe extern "C" fn(Id, Sel, $($ty),*) -> R =
                unsafe { core::mem::transmute(message_entry::<R>()) };
            unsafe { send(obj, selector, $($a),*) }
        }
    };
}

messages!(msg0);
messages!(msg1, a: A);
messages!(msg2, a: A, b: B);
messages!(msg3, a: A, b: B, c: C);
messages!(msg4, a: A, b: B, c: C, d: D);
messages!(msg5, a: A, b: B, c: C, d: D, e: E);
messages!(msg6, a: A, b: B, c: C, d: D, e: E, f: F);
messages!(msg7, a: A, b: B, c: C, d: D, e: E, f: F, g: G);

#[repr(C)]
struct Super {
    receiver: Id,
    superclass: Id,
}

#[link(name = "objc")]
unsafe extern "C" {
    fn objc_msgSendSuper();
}

/// # Safety
/// As for msg0, with lookup starting at superclass. Return only void or a scalar.
pub unsafe fn super0<R>(superclass: Id, receiver: Id, selector: Sel) -> R {
    let send: unsafe extern "C" fn(*mut Super, Sel) -> R =
        unsafe { core::mem::transmute(objc_msgSendSuper as unsafe extern "C" fn()) };
    unsafe { send(&mut Super { receiver, superclass }, selector) }
}

/// # Safety
/// As for msg1, with lookup starting at superclass. Return only void or a scalar.
pub unsafe fn super1<A, R>(superclass: Id, receiver: Id, selector: Sel, arg: A) -> R {
    let send: unsafe extern "C" fn(*mut Super, Sel, A) -> R =
        unsafe { core::mem::transmute(objc_msgSendSuper as unsafe extern "C" fn()) };
    unsafe { send(&mut Super { receiver, superclass }, selector, arg) }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn retained_string_survives_inner_pool() {
        pool(|| {
            let value = pool(|| unsafe { Owned::retain(ns_string_from_str("a\0é")).unwrap() });
            let copy = value.clone();
            drop(value);
            assert_eq!(unsafe { utf8(copy.as_ptr()) }, Some("a\0é"));
            let len: usize = unsafe { msg0(copy.as_ptr(), sel(c"length")) };
            assert_eq!(len, 3);
        });
    }
}
