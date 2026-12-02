use core::slice::memchr;

use libc::c_char;

pub use super::common::Env;
use crate::ffi::{CStr, OsStr, OsString};
use crate::io;
use crate::os::unix::prelude::*;
use crate::sync::{PoisonError, RwLock};
use crate::sys::cvt;
use crate::sys::helpers::run_with_cstr;

// Use `_NSGetEnviron` on Apple platforms.
//
// `_NSGetEnviron` is the documented alternative (see `man environ`), and has
// been available since the first versions of both macOS and iOS.
//
// Nowadays, specifically since macOS 10.8, `environ` has been exposed through
// `libdyld.dylib`, which is linked via. `libSystem.dylib`:
// <https://github.com/apple-oss-distributions/dyld/blob/dyld-1160.6/libdyld/libdyldGlue.cpp#L913>
//
// So in the end, it likely doesn't really matter which option we use, but the
// performance cost of using `_NSGetEnviron` is extremely miniscule, and it
// might be ever so slightly more supported, so let's just use that.
//
// NOTE: The header where this is defined (`crt_externs.h`) was added to the
// iOS 13.0 SDK, which has been the source of a great deal of confusion in the
// past about the availability of this API.
//
// NOTE(madsmtm): Neither this nor using `environ` has been verified to not
// cause App Store rejections; if this is found to be the case, an alternative
// implementation of this is possible using `[NSProcessInfo environment]`
// - which internally uses `_NSGetEnviron` and a system-wide lock on the
// environment variables to protect against `setenv`, so using that might be
// desirable anyhow? Though it also means that we have to link to Foundation.
#[cfg(target_vendor = "apple")]
pub unsafe fn environ() -> *mut *const *const c_char {
    unsafe { libc::_NSGetEnviron() as *mut *const *const c_char }
}

// On FreeBSD, environ lives in crt1.o, not libc.so, so a shared library
// cannot take a strong link-time reference to it (#153451), and dlsym cannot
// find it in a statically linked executable, which has no dynamic symbol
// table to search (#158939). A weak reference covers both: it binds at link
// time in any executable, and in a shared library the runtime linker
// resolves it against the environ the executable exports.
#[cfg(target_os = "freebsd")]
pub unsafe fn environ() -> *mut *const *const c_char {
    unsafe extern "C" {
        #[linkage = "extern_weak"]
        static environ: *mut *const *const c_char;
    }
    unsafe { environ }
}

// Use the `environ` static which is part of POSIX.
#[cfg(not(any(target_os = "freebsd", target_vendor = "apple")))]
pub unsafe fn environ() -> *mut *const *const c_char {
    unsafe extern "C" {
        static mut environ: *const *const c_char;
    }
    &raw mut environ
}

static ENV_LOCK: RwLock<()> = RwLock::new(());

pub fn env_read_lock() -> impl Drop {
    ENV_LOCK.read().unwrap_or_else(PoisonError::into_inner)
}

/// blaze: tells blaze's sandbox, when its interposer is loaded, that the environment is about to
/// be read whole, so a traced run is keyed by all of it (`__blaze_environ_walked`, which only
/// blaze's interposers define). Resolved at run time; where nothing defines it, nothing is called
/// and the program does what it does without it.
pub fn walked() {
    cfg_select! {
        all(target_os = "linux", target_env = "gnu") => {
            crate::sys::weak::dlsym! { fn __blaze_environ_walked() -> (); }
            if let Some(walked) = __blaze_environ_walked.get() {
                // SAFETY: blaze's interposers define it as `void __blaze_environ_walked(void)`,
                // which takes nothing and touches no memory of the caller's.
                unsafe { walked() }
            }
        }
        any(target_vendor = "apple", target_os = "linux", target_os = "android") => {
            crate::sys::weak::weak! { fn __blaze_environ_walked() -> (); }
            if let Some(walked) = __blaze_environ_walked.get() {
                // SAFETY: as above, the interposer's `void __blaze_environ_walked(void)`.
                unsafe { walked() }
            }
        }
        _ => {}
    }
}

/// blaze: makes the entry of `environ` that starts with `name_eq` (a name and its `=`) be
/// `entry`, a nul-terminated string that outlives the process's use of its environment.
/// Whether there was one. Only `sys::provider::spawning` calls it, under a given provider, to
/// hand each child its own seed (docs/v2/plan/design/end-state.md, D177); the array is the
/// process's own, and std's readers hold `ENV_LOCK`.
pub fn replace_entry(name_eq: &[u8], entry: *const c_char) -> bool {
    let _guard = ENV_LOCK.write().unwrap_or_else(PoisonError::into_inner);
    // SAFETY: `environ` is an array of pointers to nul-terminated strings ended by a null
    // pointer, in memory the process may write (its stack, or the C library's heap), and the
    // write lock keeps std's readers and writers away while one slot is replaced.
    unsafe {
        let environ_ptr = environ();
        if environ_ptr.is_null() {
            return false;
        }
        let mut slot = (*environ_ptr).cast_mut();
        if slot.is_null() {
            return false;
        }
        while !(*slot).is_null() {
            if CStr::from_ptr(*slot).to_bytes().starts_with(name_eq) {
                *slot = entry;
                return true;
            }
            slot = slot.add(1);
        }
    }
    false
}

/// Returns a vector of (variable, value) byte-vector pairs for all the
/// environment variables of the current process.
pub fn env() -> Env {
    if let crate::sys::provider::caps::HookOutcome::Handled(vars) =
        crate::sys::provider::caps::env_list()
    {
        return Env::new(vars);
    }
    walked();
    unsafe {
        let _guard = env_read_lock();
        let mut result = Vec::new();
        // A null return means the platform could not locate the symbol;
        // treat it like an empty environment.
        let environ_ptr = environ();
        if !environ_ptr.is_null() {
            let mut environ = *environ_ptr;
            if !environ.is_null() {
                while !(*environ).is_null() {
                    if let Some(key_value) = parse(CStr::from_ptr(*environ).to_bytes()) {
                        result.push(key_value);
                    }
                    environ = environ.add(1);
                }
            }
        }
        return Env::new(result);
    }

    fn parse(input: &[u8]) -> Option<(OsString, OsString)> {
        // Strategy (copied from glibc): Variable name and value are separated
        // by an ASCII equals sign '='. Since a variable name must not be
        // empty, allow variable names starting with an equals sign. Skip all
        // malformed lines.
        if input.is_empty() {
            return None;
        }
        let pos = memchr::memchr(b'=', &input[1..]).map(|p| p + 1);
        pos.map(|p| {
            (
                OsStringExt::from_vec(input[..p].to_vec()),
                OsStringExt::from_vec(input[p + 1..].to_vec()),
            )
        })
    }
}

pub fn getenv(k: &OsStr) -> Option<OsString> {
    if let crate::sys::provider::caps::HookOutcome::Handled(v) =
        crate::sys::provider::caps::env_get(k)
    {
        return v;
    }
    // environment variables with a nul byte can't be set, so their value is
    // always None as well
    run_with_cstr(k.as_bytes(), &|k| {
        let _guard = env_read_lock();
        let v = unsafe { libc::getenv(k.as_ptr()) } as *const libc::c_char;

        if v.is_null() {
            Ok(None)
        } else {
            // SAFETY: `v` cannot be mutated while executing this line since we've a read lock
            let bytes = unsafe { CStr::from_ptr(v) }.to_bytes().to_vec();

            Ok(Some(OsStringExt::from_vec(bytes)))
        }
    })
    .ok()
    .flatten()
}

pub unsafe fn setenv(k: &OsStr, v: &OsStr) -> io::Result<()> {
    if let crate::sys::provider::caps::HookOutcome::Handled(res) =
        crate::sys::provider::caps::env_set(k, v)
    {
        return res;
    }
    run_with_cstr(k.as_bytes(), &|k| {
        run_with_cstr(v.as_bytes(), &|v| {
            let _guard = ENV_LOCK.write();
            cvt(unsafe { libc::setenv(k.as_ptr(), v.as_ptr(), 1) }).map(drop)
        })
    })
}

pub unsafe fn unsetenv(n: &OsStr) -> io::Result<()> {
    if let crate::sys::provider::caps::HookOutcome::Handled(res) =
        crate::sys::provider::caps::env_unset(n)
    {
        return res;
    }
    run_with_cstr(n.as_bytes(), &|nbuf| {
        let _guard = ENV_LOCK.write();
        cvt(unsafe { libc::unsetenv(nbuf.as_ptr()) }).map(drop)
    })
}
