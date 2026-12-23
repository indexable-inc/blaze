//! CEF 156's process-wide C shim. Publish only after every entry resolves.
//! As in cef-rs, the owner must keep the library loaded across all CEF calls,
//! including callbacks, and join the calling threads before unloading.
use crate::bindings::Framework;
use std::ffi::{c_char, c_int, c_void, CStr};
use std::sync::atomic::{AtomicPtr, Ordering};

#[link(name = "AppKit", kind = "framework")]
unsafe extern "C" {}

unsafe extern "C" {
    fn dlopen(path: *const c_char, flags: c_int) -> *mut c_void;
    pub(crate) fn dlsym(handle: *mut c_void, name: *const c_char) -> *mut c_void;
    fn dlclose(handle: *mut c_void) -> c_int;
}

#[derive(Debug, PartialEq, Eq)]
pub enum LoadError {
    Open,
    MissingSymbol(&'static str),
    AlreadyLoaded,
}

struct Library {
    handle: *mut c_void,
    api: Framework,
}

static LOADED: AtomicPtr<Library> = AtomicPtr::new(std::ptr::null_mut());

/// # Safety
/// The path must name a trusted framework matching the generated C ABI.
/// Serialize load and unload, and call CEF only between them.
pub unsafe fn try_load(path: &CStr) -> Result<(), LoadError> {
    const RTLD_LAZY: c_int = 1;
    const RTLD_LOCAL: c_int = 4;
    const RTLD_FIRST: c_int = 0x100;
    if !LOADED.load(Ordering::Acquire).is_null() {
        return Err(LoadError::AlreadyLoaded);
    }
    let handle = unsafe { dlopen(path.as_ptr(), RTLD_LAZY | RTLD_LOCAL | RTLD_FIRST) };
    if handle.is_null() {
        return Err(LoadError::Open);
    }
    let api = match unsafe { Framework::resolve(handle, dlsym) } {
        Ok(api) => api,
        Err(error) => {
            unsafe { dlclose(handle) };
            return Err(error);
        }
    };
    LOADED.store(Box::into_raw(Box::new(Library { handle, api })), Ordering::Release);
    Ok(())
}

/// # Safety
/// Same as try_load. The path must be a valid C string.
pub unsafe extern "C" fn cef_load_library(path: *const c_char) -> c_int {
    if path.is_null() {
        return 0;
    }
    c_int::from(unsafe { try_load(CStr::from_ptr(path)) }.is_ok())
}

/// # Safety
/// All CEF calls must have finished and all CEF objects must be gone.
pub unsafe extern "C" fn cef_unload_library() -> c_int {
    let library = LOADED.swap(std::ptr::null_mut(), Ordering::AcqRel);
    if library.is_null() {
        return 0;
    }
    let library = unsafe { Box::from_raw(library) };
    c_int::from(unsafe { dlclose(library.handle) } == 0)
}

pub(crate) unsafe fn api<'a>() -> &'a Framework {
    unsafe { &(*LOADED.load(Ordering::Acquire)).api }
}

// Keep one source for the field type, symbol spelling and forwarding signature.
macro_rules! framework {
    ($( $(#[$attr:meta])* pub fn $name:ident($($arg:ident: $ty:ty),* $(,)?) $(-> $ret:ty)?; )*) => {
        pub(crate) struct Framework {
            $($name: unsafe extern "C" fn($($ty),*) $(-> $ret)?,)*
        }

        impl Framework {
            pub(crate) unsafe fn resolve(
                handle: *mut std::ffi::c_void,
                lookup: unsafe extern "C" fn(*mut std::ffi::c_void, *const std::ffi::c_char) -> *mut std::ffi::c_void,
            ) -> Result<Self, crate::LoadError> {
                Ok(Self {
                    $($name: {
                        let symbol = concat!(stringify!($name), "\0");
                        let address = unsafe { lookup(handle, symbol.as_ptr().cast()) };
                        if address.is_null() {
                            return Err(crate::LoadError::MissingSymbol(stringify!($name)));
                        }
                        // Darwin dlsym returns the function address for this exact C declaration.
                        unsafe { std::mem::transmute::<*mut std::ffi::c_void, unsafe extern "C" fn($($ty),*) $(-> $ret)?>(address) }
                    },)*
                })
            }
        }

        $(
            $(#[$attr])*
            pub unsafe extern "C" fn $name($($arg: $ty),*) $(-> $ret)? {
                unsafe { (crate::loader::api().$name)($($arg),*) }
            }
        )*
    };
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn missing_symbol_names_the_entry_before_publication() {
        unsafe extern "C" fn absent(_: *mut c_void, _: *const c_char) -> *mut c_void {
            std::ptr::null_mut()
        }
        let result = unsafe { Framework::resolve(std::ptr::null_mut(), absent) };
        assert_eq!(result.err(), Some(LoadError::MissingSymbol("cef_api_hash")));
    }
}
