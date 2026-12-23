//! Low-level Objective-C runtime, CoreFoundation, IOSurface, Metal, and POSIX FFI wrappers
//! for macOS.
//!
//! # ARM64 ABI contract
//! On Apple Silicon (arm64 macOS), `objc_msgSend` MUST be invoked by transmuting its symbol
//! address to the exact non-variadic `unsafe extern "C" fn(Id, Sel, ...)` signature for each
//! call so floating-point (`f64`), struct (`MtlSize`), `Bool`, `u32`, and pointer
//! arguments land in the exact AAPCS64 registers. Indirect results use `x8`,
//! while homogeneous floating-point aggregates such as CGRect return in FP registers.

use core::ffi::{CStr, c_char, c_int, c_uint, c_void};
use core::sync::atomic::{AtomicPtr, Ordering};

use crate::error::{ErrorMsg, FixedMsg};

/// Opaque Objective-C object or class pointer (`id` / `Class`).
pub(crate) type Id = *mut c_void;

/// Opaque Objective-C selector pointer (`SEL`).
pub(crate) type Sel = *mut c_void;

// Darwin objc/objc.h defines BOOL as signed char on Intel macOS, where
// nonzero results other than 1 are possible, and as C bool on Apple Silicon.
#[cfg(target_arch = "x86_64")]
pub(crate) type Bool = i8;
#[cfg(target_arch = "x86_64")]
pub(crate) const YES: Bool = 1;
#[cfg(target_arch = "x86_64")]
pub(crate) const NO: Bool = 0;
#[cfg(not(target_arch = "x86_64"))]
pub(crate) type Bool = bool;
#[cfg(not(target_arch = "x86_64"))]
pub(crate) const YES: Bool = true;
#[cfg(not(target_arch = "x86_64"))]
pub(crate) const NO: Bool = false;

/// Opaque CoreFoundation `IOSurfaceRef`.
pub(crate) type IOSurfaceRef = *mut c_void;

/// `MTLSize` (`{ NSUInteger width, height, depth }`) passed by value to Metal APIs.
#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct MtlSize {
    pub(crate) width: usize,
    pub(crate) height: usize,
    pub(crate) depth: usize,
}

/// Darwin `<time.h>` uptime clock, excluding sleep.
const CLOCK_UPTIME_RAW: c_uint = 8;

/// `RTLD_NOW | RTLD_GLOBAL` on macOS (`0x2 | 0x8`).
const RTLD_NOW_GLOBAL: c_int = 0x2 | 0x8;

/// POSIX `open(2)` flags on macOS (`<sys/fcntl.h>`).
pub(crate) const O_RDONLY: c_int = 0x0000;
pub(crate) const O_WRONLY: c_int = 0x0001;
pub(crate) const O_CREAT: c_int = 0x0200;
pub(crate) const O_TRUNC: c_int = 0x0400;

/// POSIX `access(2)` mode flag on macOS (`<sys/unistd.h>`).
pub(crate) const F_OK: c_int = 0;

/// POSIX `lseek(2)` whence flag on macOS (`<sys/unistd.h>`).
pub(crate) const SEEK_END: c_int = 2;

/// Maximum stack-buffered POSIX path capacity including NUL terminator.
const POSIX_PATH_CAP: usize = 1024;

/// POSIX `errno` values on macOS (`<sys/errno.h>`).
pub(crate) const EINTR: c_int = 4;
pub(crate) const EEXIST: c_int = 17;
const ENOENT: c_int = 2;

/// `NSUTF8StringEncoding` from Foundation.
const NS_UTF8_STRING_ENCODING: usize = 4;

// SAFETY: Darwin id, SEL and pool tokens are opaque pointers. Message entry
// points are only used by address, with the method ABI selected below.
#[link(name = "objc")]
unsafe extern "C" {
    pub(crate) fn objc_getClass(name: *const c_char) -> Id;
    pub(crate) fn sel_registerName(name: *const c_char) -> Sel;
    pub(crate) fn objc_msgSend();
    #[cfg(target_arch = "x86_64")]
    fn objc_msgSend_stret();
    pub(crate) fn objc_autoreleasePoolPush() -> *mut c_void;
    pub(crate) fn objc_autoreleasePoolPop(pool: *mut c_void);
    pub(crate) fn objc_retain(obj: Id) -> Id;
    pub(crate) fn objc_release(obj: Id);
}

// SAFETY: NSTemporaryDirectory takes no arguments and returns a borrowed NSString.
#[link(name = "Foundation", kind = "framework")]
unsafe extern "C" {
    pub(crate) fn NSTemporaryDirectory() -> Id;
}

// SAFETY: Metal's C factory returns a +1 id<MTLDevice> or nil.
#[link(name = "Metal", kind = "framework")]
unsafe extern "C" {
    pub(crate) fn MTLCreateSystemDefaultDevice() -> Id;
}

// SAFETY: IOSurface uses opaque CF references, uint32_t flags/seeds, signed
// kern_return_t results and size_t allocation sizes on both macOS ABIs.
#[link(name = "IOSurface", kind = "framework")]
unsafe extern "C" {
    pub(crate) fn IOSurfaceCreate(properties: Id) -> IOSurfaceRef;
    pub(crate) fn IOSurfaceLock(surface: IOSurfaceRef, options: u32, seed: *mut u32) -> i32;
    pub(crate) fn IOSurfaceUnlock(surface: IOSurfaceRef, options: u32, seed: *mut u32) -> i32;
    pub(crate) fn IOSurfaceGetBaseAddress(surface: IOSurfaceRef) -> *mut c_void;
    pub(crate) fn IOSurfaceGetAllocSize(surface: IOSurfaceRef) -> usize;
}

// SAFETY: CFTypeRef is a const opaque pointer and CFRelease returns void.
#[link(name = "CoreFoundation", kind = "framework")]
unsafe extern "C" {
    pub(crate) fn CFRelease(cf: *const c_void);
}

// SAFETY: Darwin libSystem uses 64-bit off_t, 16-bit mode_t, native
// size_t/ssize_t and unsigned-int clockid_t. open is variadic.
unsafe extern "C" {
    fn dlopen(path: *const c_char, mode: c_int) -> *mut c_void;
    fn dlclose(handle: *mut c_void) -> c_int;
    pub(crate) fn dlerror() -> *const c_char;
    fn clock_gettime_nsec_np(clock_id: c_uint) -> u64;
    pub(crate) fn mkdir(path: *const c_char, mode: u16) -> c_int;
    pub(crate) fn access(path: *const c_char, amode: c_int) -> c_int;
    pub(crate) fn open(path: *const c_char, oflag: c_int, ...) -> c_int;
    pub(crate) fn lseek(fd: c_int, offset: i64, whence: c_int) -> i64;
    pub(crate) fn write(fd: c_int, buf: *const c_void, nbyte: usize) -> isize;
    pub(crate) fn close(fd: c_int) -> c_int;
    pub(crate) fn __error() -> *mut c_int;
    #[cfg(all(test, target_arch = "aarch64"))]
    fn mkdtemp(template: *mut c_char) -> *mut c_char;
    #[cfg(all(test, target_arch = "aarch64"))]
    fn unlink(path: *const c_char) -> c_int;
    #[cfg(all(test, target_arch = "aarch64"))]
    fn rmdir(path: *const c_char) -> c_int;
}

/// Keep each system framework loaded for as long as its registered classes and
/// function pointers can be used, with a single process-lifetime loader reference.
pub(crate) struct Framework {
    path: &'static CStr,
    handle: AtomicPtr<c_void>,
}

impl Framework {
    pub(crate) const fn new(path: &'static CStr) -> Self {
        Self { path, handle: AtomicPtr::new(core::ptr::null_mut()) }
    }

    pub(crate) fn load(&'static self) -> *mut c_void {
        let cached = self.handle.load(Ordering::Acquire);
        if !cached.is_null() {
            return cached;
        }
        // SAFETY: The path names a system framework and is permanently NUL-terminated.
        // Do not hold locks across dlopen, which may run framework initializers.
        let loaded = unsafe { dlopen(self.path.as_ptr(), RTLD_NOW_GLOBAL) };
        if loaded.is_null() {
            return loaded;
        }
        match self.handle.compare_exchange(
            core::ptr::null_mut(),
            loaded,
            Ordering::AcqRel,
            Ordering::Acquire,
        ) {
            Ok(_) => loaded,
            Err(winner) => {
                // SAFETY: Only release our successful dlopen. The winner owns
                // a separate loader reference even when both handles compare equal.
                if unsafe { dlclose(loaded) } != 0 {
                    // Report this thread's loader error through the same nil
                    // result as dlopen. The cached winner remains valid.
                    return core::ptr::null_mut();
                }
                winner
            }
        }
    }
}

/// Owns one +1 Objective-C reference, or nil. Initializers consume the
/// reference passed to them, so transfer it with `into_raw` before `init`.
pub(crate) struct OwnedId(pub(crate) Id);

impl OwnedId {
    #[inline]
    pub(crate) fn into_raw(mut self) -> Id {
        let raw = self.0;
        self.0 = core::ptr::null_mut();
        raw
    }
}

impl Drop for OwnedId {
    fn drop(&mut self) {
        // SAFETY: Each owner holds exactly one +1 reference or nil after transfer.
        unsafe { release(self.0) };
    }
}

/// Sole obligation to end an active, autoreleased Metal command encoder.
/// Drop before committing its command buffer or draining its enclosing pool.
pub(crate) struct Encoder(pub(crate) Id);

impl Drop for Encoder {
    fn drop(&mut self) {
        // SAFETY: The encoder remains live in the enclosing pool. This guard
        // uniquely ends it on normal exit, early return, and Rust unwinding.
        unsafe { msg0::<()>(self.0, sel(c"endEncoding")) };
    }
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
    pub(crate) fn new() -> Self {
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

/// Returns the `mach_absolute_time` uptime clock in nanoseconds, excluding sleep.
pub fn monotonic_ns() -> u64 {
    // SAFETY: CLOCK_UPTIME_RAW is a valid libSystem clock ID on macOS 10.12+.
    unsafe { clock_gettime_nsec_np(CLOCK_UPTIME_RAW) }
}

/// Reads the current thread's POSIX `errno` via libSystem's `__error()`.
#[inline]
pub(crate) fn last_errno() -> c_int {
    // SAFETY: `__error()` returns a valid pointer to this thread's `errno` slot.
    let ptr = unsafe { __error() };
    if ptr.is_null() {
        return 0;
    }
    // SAFETY: `ptr` is non-null, aligned, and points to thread-local `c_int` storage.
    unsafe { *ptr }
}

/// Registers and returns an Objective-C selector for a NUL-terminated ASCII name.
#[inline]
pub(crate) fn sel(name: &CStr) -> Sel {
    // SAFETY: `name` is a valid NUL-terminated C string; `sel_registerName` is thread-safe.
    unsafe { sel_registerName(name.as_ptr()) }
}

/// Looks up an Objective-C class by NUL-terminated name (returns null if not loaded).
#[inline]
pub(crate) fn cls(name: &CStr) -> Id {
    // SAFETY: `name` is a valid NUL-terminated C string; `objc_getClass` returns a Class or null.
    unsafe { objc_getClass(name.as_ptr()) }
}

/// Retains a non-null Objective-C object (`objc_retain`).
///
/// # Safety
/// SAFETY: If non-null, `obj` must point to a live Objective-C object.
#[inline]
pub(crate) unsafe fn retain(obj: Id) -> Id {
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
pub(crate) unsafe fn release(obj: Id) {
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

/// Sends a 0-argument Objective-C message with the platform's Objective-C ABI.
///
/// # Safety
/// SAFETY: A live receiver must implement `selector` with ABI `(Id, Sel) -> R`.
/// For aggregate results, nil need not initialize the indirect result slot.
#[inline]
pub(crate) unsafe fn msg0<R>(obj: Id, selector: Sel) -> R {
    // SAFETY: The entry point and exact non-variadic signature match the result ABI.
    let f: unsafe extern "C" fn(Id, Sel) -> R =
        unsafe { core::mem::transmute(message_entry::<R>()) };
    // SAFETY: Caller guarantees `obj` and `selector` match the `(Id, Sel) -> R` method signature.
    unsafe { f(obj, selector) }
}

/// Sends a 1-argument Objective-C message with exact arm64 AAPCS64 signature.
///
/// # Safety
/// SAFETY: A live receiver must implement `selector` with ABI `(Id, Sel, A1) -> R`
/// and accept `a1`. Aggregate returns require a non-nil receiver as in `msg0`.
#[inline]
pub(crate) unsafe fn msg1<A1, R>(obj: Id, selector: Sel, a1: A1) -> R {
    // SAFETY: The entry point and exact non-variadic signature match the result ABI.
    let f: unsafe extern "C" fn(Id, Sel, A1) -> R =
        unsafe { core::mem::transmute(message_entry::<R>()) };
    // SAFETY: Caller guarantees `obj`, `selector`, and `a1` match the target method signature.
    unsafe { f(obj, selector, a1) }
}

/// Sends a 2-argument Objective-C message with exact arm64 AAPCS64 signature.
///
/// # Safety
/// SAFETY: `obj`, `selector`, and `(a1, a2)` must match an Objective-C method with ABI `(Id, Sel, A1, A2) -> R`.
#[inline]
pub(crate) unsafe fn msg2<A1, A2, R>(obj: Id, selector: Sel, a1: A1, a2: A2) -> R {
    // SAFETY: The entry point and exact non-variadic signature match the result ABI.
    let f: unsafe extern "C" fn(Id, Sel, A1, A2) -> R =
        unsafe { core::mem::transmute(message_entry::<R>()) };
    // SAFETY: Caller guarantees `obj`, `selector`, and arguments match the target method signature.
    unsafe { f(obj, selector, a1, a2) }
}

/// Sends a 3-argument Objective-C message with exact arm64 AAPCS64 signature.
///
/// # Safety
/// SAFETY: `obj`, `selector`, and `(a1, a2, a3)` must match an Objective-C method with ABI `(Id, Sel, A1, A2, A3) -> R`.
#[inline]
pub(crate) unsafe fn msg3<A1, A2, A3, R>(obj: Id, selector: Sel, a1: A1, a2: A2, a3: A3) -> R {
    // SAFETY: The entry point and exact non-variadic signature match the result ABI.
    let f: unsafe extern "C" fn(Id, Sel, A1, A2, A3) -> R =
        unsafe { core::mem::transmute(message_entry::<R>()) };
    // SAFETY: Caller guarantees `obj`, `selector`, and arguments match the target method signature.
    unsafe { f(obj, selector, a1, a2, a3) }
}

/// Sends a 4-argument Objective-C message with exact arm64 AAPCS64 signature.
///
/// # Safety
/// SAFETY: `obj`, `selector`, and `(a1..=a4)` must match an Objective-C method with ABI `(Id, Sel, A1, A2, A3, A4) -> R`.
#[inline]
pub(crate) unsafe fn msg4<A1, A2, A3, A4, R>(
    obj: Id,
    selector: Sel,
    a1: A1,
    a2: A2,
    a3: A3,
    a4: A4,
) -> R {
    // SAFETY: The entry point and exact non-variadic signature match the result ABI.
    let f: unsafe extern "C" fn(Id, Sel, A1, A2, A3, A4) -> R =
        unsafe { core::mem::transmute(message_entry::<R>()) };
    // SAFETY: Caller guarantees `obj`, `selector`, and arguments match the target method signature.
    unsafe { f(obj, selector, a1, a2, a3, a4) }
}

/// Sends a 7-argument Objective-C message with exact arm64 AAPCS64 signature (used for
/// `_ANERequest::requestWithInputs:inputIndices:outputs:outputIndices:weightsBuffer:perfStats:procedureIndex:`).
///
/// # Safety
/// SAFETY: `obj`, `selector`, and `(a1..=a7)` must match an Objective-C method with the exact 7-arg ABI.
#[inline]
pub(crate) unsafe fn msg7<A1, A2, A3, A4, A5, A6, A7, R>(
    obj: Id,
    selector: Sel,
    a1: A1,
    a2: A2,
    a3: A3,
    a4: A4,
    a5: A5,
    a6: A6,
    a7: A7,
) -> R {
    // SAFETY: The entry point and exact non-variadic signature match the result ABI.
    let f: unsafe extern "C" fn(Id, Sel, A1, A2, A3, A4, A5, A6, A7) -> R =
        unsafe { core::mem::transmute(message_entry::<R>()) };
    // SAFETY: Caller guarantees `obj`, `selector`, and arguments match the target method signature.
    unsafe { f(obj, selector, a1, a2, a3, a4, a5, a6, a7) }
}

/// Creates an autoreleased `NSString` from a Rust UTF-8 slice without NUL-termination copying.
///
/// Must be called within an active [`AutoreleasePool`].
pub(crate) fn ns_string_from_str(s: &str) -> Id {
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

/// Creates an autoreleased `NSData` copying `bytes`.
///
/// Must be called within an active [`AutoreleasePool`].
pub(crate) fn ns_data_from_bytes(bytes: &[u8]) -> Id {
    let data_cls = cls(c"NSData");
    if data_cls.is_null() {
        return core::ptr::null_mut();
    }
    // SAFETY: `bytes.as_ptr()` is valid for `bytes.len()` bytes; `+dataWithBytes:length:` copies
    // them into an autoreleased `NSData*`.
    unsafe { msg2(data_cls, sel(c"dataWithBytes:length:"), bytes.as_ptr(), bytes.len()) }
}

/// Creates an autoreleased `NSNumber` wrapping an `i32`.
pub(crate) fn ns_number_i32(val: i32) -> Id {
    let num_cls = cls(c"NSNumber");
    if num_cls.is_null() {
        return core::ptr::null_mut();
    }
    // SAFETY: `NSNumber` responds to `+numberWithInt:` returning an autoreleased `NSNumber*`.
    unsafe { msg1(num_cls, sel(c"numberWithInt:"), val) }
}

/// Creates an autoreleased `NSNumber` wrapping a `usize`.
pub(crate) fn ns_number_usize(val: usize) -> Id {
    let num_cls = cls(c"NSNumber");
    if num_cls.is_null() {
        return core::ptr::null_mut();
    }
    // SAFETY: `NSNumber` responds to `+numberWithUnsignedLong:` on 64-bit macOS (`usize` == `unsigned long`).
    unsafe { msg1(num_cls, sel(c"numberWithUnsignedLong:"), val) }
}

/// Creates an autoreleased empty `NSDictionary`.
pub(crate) fn ns_empty_dict() -> Id {
    let dict_cls = cls(c"NSDictionary");
    if dict_cls.is_null() {
        return core::ptr::null_mut();
    }
    // SAFETY: `NSDictionary` responds to `+dictionary` returning an autoreleased empty dictionary.
    unsafe { msg0(dict_cls, sel(c"dictionary")) }
}

/// Creates an autoreleased empty `NSMutableDictionary`.
pub(crate) fn ns_mutable_dict() -> Id {
    let dict_cls = cls(c"NSMutableDictionary");
    if dict_cls.is_null() {
        return core::ptr::null_mut();
    }
    // SAFETY: `NSMutableDictionary` responds to `+dictionary` returning an autoreleased mutable dict.
    unsafe { msg0(dict_cls, sel(c"dictionary")) }
}

/// Creates an autoreleased empty `NSMutableArray`.
pub(crate) fn ns_mutable_array() -> Id {
    let arr_cls = cls(c"NSMutableArray");
    if arr_cls.is_null() {
        return core::ptr::null_mut();
    }
    // SAFETY: `NSMutableArray` responds to `+array` returning an autoreleased mutable array.
    unsafe { msg0(arr_cls, sel(c"array")) }
}

/// Inserts `(key, val)` into an `NSMutableDictionary`.
///
/// # Safety
/// SAFETY: If non-null, `dict` must be a valid `NSMutableDictionary*`, `key` a live
/// object conforming to NSCopying, and `val` a live Objective-C object.
pub(crate) unsafe fn dict_set_object(dict: Id, key: Id, val: Id) {
    if dict.is_null() || key.is_null() || val.is_null() {
        return;
    }
    // SAFETY: The mutable dictionary copies the caller's NSCopying key and
    // retains the live value. All three objects are non-nil.
    unsafe { msg2::<Id, Id, ()>(dict, sel(c"setObject:forKey:"), val, key) };
}

/// Appends `obj` to an `NSMutableArray`.
///
/// # Safety
/// SAFETY: If non-null, `arr` must be a valid `NSMutableArray*` and `obj` a valid Objective-C object.
pub(crate) unsafe fn array_add_object(arr: Id, obj: Id) {
    if arr.is_null() || obj.is_null() {
        return;
    }
    // SAFETY: Caller guarantees `arr` is a valid `NSMutableArray` and `obj` is a valid ObjC object.
    unsafe { msg1::<Id, ()>(arr, sel(c"addObject:"), obj) };
}

/// Creates an autoreleased `NSURL` for a local file path `NSString`.
///
/// Must be called within an active [`AutoreleasePool`].
///
/// # Safety
/// SAFETY: If non-null, `ns_path` must be a valid `NSString*`.
pub(crate) unsafe fn ns_file_url_from_path(ns_path: Id) -> Id {
    if ns_path.is_null() {
        return core::ptr::null_mut();
    }
    let url_cls = cls(c"NSURL");
    if url_cls.is_null() {
        return core::ptr::null_mut();
    }
    // SAFETY: Caller guarantees `ns_path` is a valid `NSString*`; `+[NSURL fileURLWithPath:]`
    // returns an autoreleased `NSURL*` or null.
    unsafe { msg1(url_cls, sel(c"fileURLWithPath:"), ns_path) }
}

/// Creates an autoreleased single-element `NSArray` containing `obj`.
///
/// Must be called within an active [`AutoreleasePool`].
///
/// # Safety
/// SAFETY: If non-null, `obj` must be a valid Objective-C object.
pub(crate) unsafe fn ns_array_of_one(obj: Id) -> Id {
    if obj.is_null() {
        return core::ptr::null_mut();
    }
    let arr_cls = cls(c"NSArray");
    if arr_cls.is_null() {
        return core::ptr::null_mut();
    }
    // SAFETY: Caller guarantees `obj` is a valid Objective-C object; `+[NSArray arrayWithObject:]`
    // returns an autoreleased single-element `NSArray*` or null.
    unsafe { msg1(arr_cls, sel(c"arrayWithObject:"), obj) }
}

/// Copies the UTF-8 contents of an `NSString` into a fixed-capacity [`FixedMsg`].
///
/// # Safety
/// SAFETY: If non-null, `ns` must be a valid `NSString*` called inside an active [`AutoreleasePool`].
pub(crate) unsafe fn copy_ns_string(ns: Id, dst: &mut FixedMsg) {
    if ns.is_null() {
        return;
    }
    // SAFETY: Caller guarantees `ns` is a valid `NSString*`; `-UTF8String` returns a NUL-terminated
    // C string owned by the autorelease pool (or null).
    let cstr: *const c_char = unsafe { msg0(ns, sel(c"UTF8String")) };
    if cstr.is_null() {
        return;
    }
    // SAFETY: `-UTF8String` returns a valid NUL-terminated C string alive for the enclosing pool.
    let bytes = unsafe { CStr::from_ptr(cstr) }.to_bytes();
    dst.push_bytes_lossy(bytes);
}

/// Extracts `NSError::localizedDescription` (falling back to `-description`) into [`ErrorMsg`].
///
/// # Safety
/// SAFETY: If non-null, `err` must be a valid `NSError*` called inside an active [`AutoreleasePool`].
pub(crate) unsafe fn error_description(err: Id, fallback_context: &str) -> ErrorMsg {
    let mut msg = ErrorMsg::new();
    if !err.is_null() {
        // SAFETY: Caller guarantees `err` is a valid `NSError*`.
        let desc: Id = unsafe { msg0(err, sel(c"localizedDescription")) };
        // SAFETY: `desc` is either null or a valid `NSString*`.
        unsafe { copy_ns_string(desc, &mut msg) };
        if msg.is_empty() {
            // SAFETY: Every `NSObject` responds to `-description` returning an `NSString*`.
            let raw_desc: Id = unsafe { msg0(err, sel(c"description")) };
            // SAFETY: `raw_desc` is either null or a valid `NSString*`.
            unsafe { copy_ns_string(raw_desc, &mut msg) };
        }
    }
    if msg.is_empty() {
        msg.push_str(fallback_context);
    }
    msg
}

/// Opens a file with `O_WRONLY | O_CREAT | O_TRUNC` and mode `0o644`.
///
/// # Safety
/// SAFETY: `path_nul` must point to a valid NUL-terminated C path string.
pub(crate) unsafe fn posix_open_create_trunc(path_nul: *const c_char) -> c_int {
    let flags = O_WRONLY | O_CREAT | O_TRUNC;
    let mode: c_int = 0o644;
    // SAFETY: The caller provides a valid NUL-terminated path. Darwin mode_t
    // is unsigned short, promoted to int for the variadic argument.
    unsafe { open(path_nul, flags, mode) }
}

fn copy_path_nul(path: &str, buf: &mut [u8; POSIX_PATH_CAP]) -> Result<*const c_char, ErrorMsg> {
    if path.is_empty() {
        return Err(ErrorMsg::from_str_trunc("POSIX path must not be empty"));
    }
    let Some((nul, bytes)) = buf.get_mut(..=path.len()).and_then(|prefix| prefix.split_last_mut()) else {
        return Err(ErrorMsg::from_fmt(format_args!(
            "POSIX path length {} exceeds max {}",
            path.len(),
            POSIX_PATH_CAP - 1
        )));
    };
    if path.as_bytes().contains(&0) {
        return Err(ErrorMsg::from_str_trunc("POSIX path contains interior NUL byte"));
    }
    bytes.copy_from_slice(path.as_bytes());
    *nul = 0;
    Ok(buf.as_ptr().cast::<c_char>())
}

#[cfg(all(test, target_arch = "aarch64"))]
pub(crate) fn test_archive_dir() -> Result<ErrorMsg, ErrorMsg> {
    let template = ErrorMsg::from_fmt(format_args!(
        "/tmp/silicon-archive-{}-XXXXXX",
        monotonic_ns()
    ));
    let mut buf = [0u8; POSIX_PATH_CAP];
    copy_path_nul(template.as_str(), &mut buf)?;
    // SAFETY: The writable NUL-terminated template ends with six Xs for mkdtemp to replace.
    let created = unsafe { mkdtemp(buf.as_mut_ptr().cast::<c_char>()) };
    if created.is_null() {
        return Err(ErrorMsg::from_fmt(format_args!("mkdtemp failed with errno={}", last_errno())));
    }
    let end = buf.iter().position(|&byte| byte == 0)
        .ok_or_else(|| ErrorMsg::from_str_trunc("unterminated mkdtemp result"))?;
    let path = core::str::from_utf8(&buf[..end])
        .map_err(|err| ErrorMsg::from_fmt(format_args!("invalid UTF-8 in mkdtemp result: {err}")))?;
    Ok(ErrorMsg::from_str_trunc(path))
}

#[cfg(all(test, target_arch = "aarch64"))]
pub(crate) fn remove_test_archive(dir: &str, archive: Option<&str>) -> Result<(), ErrorMsg> {
    let mut buf = [0u8; POSIX_PATH_CAP];
    if let Some(path) = archive {
        let c_path = copy_path_nul(path, &mut buf)?;
        // SAFETY: c_path points to a NUL-terminated filename in buf.
        if unsafe { unlink(c_path) } != 0 {
            let errno = last_errno();
            if errno != ENOENT {
                return Err(ErrorMsg::from_fmt(format_args!("unlink('{path}') failed with errno={errno}")));
            }
        }
    }
    let c_dir = copy_path_nul(dir, &mut buf)?;
    // SAFETY: c_dir points to a NUL-terminated directory name in buf.
    if unsafe { rmdir(c_dir) } != 0 {
        return Err(ErrorMsg::from_fmt(format_args!("rmdir('{dir}') failed with errno={}", last_errno())));
    }
    Ok(())
}

/// Checks whether `path` exists on disk via POSIX `access(path, F_OK) == 0`.
pub(crate) fn posix_path_exists(path: &str) -> Result<bool, ErrorMsg> {
    let mut buf = [0u8; POSIX_PATH_CAP];
    let c_path = copy_path_nul(path, &mut buf)?;
    // SAFETY: `c_path` points to a valid NUL-terminated path inside `buf` for the duration of `access(2)`.
    let rc = unsafe { access(c_path, F_OK) };
    if rc == 0 {
        return Ok(true);
    }
    let errno = last_errno();
    if errno == ENOENT {
        return Ok(false);
    }
    Err(ErrorMsg::from_fmt(format_args!("access('{path}') failed with errno={errno}")))
}

/// Ensures directory `path` exists via POSIX `access(F_OK)` + `mkdir(path, 0o755)`.
pub(crate) fn posix_ensure_dir(path: &str) -> Result<(), ErrorMsg> {
    let mut buf = [0u8; POSIX_PATH_CAP];
    let c_path = copy_path_nul(path, &mut buf)?;
    // SAFETY: `c_path` points to a valid NUL-terminated path inside `buf` for the duration of `access(2)`.
    if unsafe { access(c_path, F_OK) } == 0 {
        return Ok(());
    }
    let separators = path.match_indices('/').map(|(i, _)| i).filter(|&i| i != 0);
    for i in separators.chain(core::iter::once(path.len())) {
        let part = buf.get_mut(..=i)
            .ok_or_else(|| ErrorMsg::from_str_trunc("POSIX directory prefix too long"))?;
        let end = part.last_mut()
            .ok_or_else(|| ErrorMsg::from_str_trunc("empty POSIX directory prefix"))?;
        *end = 0;
        let prefix = part.as_ptr().cast::<c_char>();
        // SAFETY: `prefix` points to a valid NUL-terminated prefix inside `buf` for `access(2)`.
        let exists = unsafe { access(prefix, F_OK) } == 0;
        if !exists {
            // SAFETY: `prefix` points to a valid NUL-terminated prefix inside `buf` for `mkdir(2)`.
            let rc = unsafe { mkdir(prefix, 0o755) };
            if rc != 0 {
                let err = last_errno();
                if err != EEXIST {
                    return Err(ErrorMsg::from_fmt(format_args!(
                        "mkdir('{path}', 0o755) failed with errno={err}"
                    )));
                }
            }
        }
        if i != path.len() {
            let end = part.last_mut()
                .ok_or_else(|| ErrorMsg::from_str_trunc("empty POSIX directory prefix"))?;
            *end = b'/';
        }
    }
    Ok(())
}

/// Queries the byte length of `path` on disk via POSIX `open(O_RDONLY)` + `lseek(SEEK_END)` + `close`.
pub(crate) fn posix_file_size(path: &str) -> Result<usize, ErrorMsg> {
    let mut buf = [0u8; POSIX_PATH_CAP];
    let c_path = copy_path_nul(path, &mut buf)?;
    // SAFETY: `c_path` points to a valid NUL-terminated path; `O_RDONLY` takes no variadic mode argument.
    let fd = unsafe { open(c_path, O_RDONLY) };
    if fd < 0 {
        let err = last_errno();
        return Err(ErrorMsg::from_fmt(format_args!(
            "open('{path}', O_RDONLY) failed with errno={err}"
        )));
    }
    // SAFETY: `fd` is a valid open file descriptor returned by `open(2)`.
    let end = unsafe { lseek(fd, 0, SEEK_END) };
    let seek_err = if end < 0 { last_errno() } else { 0 };
    // SAFETY: `fd` is a valid open file descriptor exclusively owned by this function.
    let close_rc = unsafe { close(fd) };
    if end < 0 {
        if close_rc != 0 {
            return Err(ErrorMsg::from_fmt(format_args!(
                "lseek failed with errno={seek_err}; close failed with errno={} for '{path}'",
                last_errno()
            )));
        }
        return Err(ErrorMsg::from_fmt(format_args!(
            "lseek('{path}', 0, SEEK_END) failed with errno={seek_err}"
        )));
    }
    if close_rc != 0 {
        return Err(ErrorMsg::from_fmt(format_args!(
            "close('{path}') failed with errno={}", last_errno()
        )));
    }
    usize::try_from(end).map_err(|err| {
        ErrorMsg::from_fmt(format_args!("file size {end} overflows usize: {err} for '{path}'"))
    })
}
