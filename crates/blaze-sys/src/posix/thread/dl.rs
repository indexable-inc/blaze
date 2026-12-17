//! The dynamic loader on macOS: `dlopen`, `dlsym`, `dlerror`, `dlclose` and `dladdr`
//! (dlfcn.h, libSystem's libdyld) and dyld's image list (`_dyld_*`, mach-o/dyld.h).
//!
//! macOS only. On Linux the loader is the C library's (`ld.so`), with no kernel form, and
//! blaze-sys references no C-library symbol there. What a Linux caller uses instead:
//!
//! - its own image's program headers (what `dl_iterate_phdr` gave for the executable): the
//!   auxiliary vector's `AT_PHDR` (3) and `AT_PHNUM` (5), from the runtime's
//!   `crate::facts::Aux`, handed in;
//!   the other loaded objects: `/proc/self/maps`;
//! - a name in the user program (the launcher's `dlsym(RTLD_DEFAULT, ..)`, `dlopen` of a
//!   native library): the user program's C library, which is a different question from
//!   blaze-sys's own references.

#[cfg(target_os = "macos")]
use core::ffi::CStr;
use core::ffi::{c_char, c_int, c_void};
use core::mem::{align_of, size_of};
#[cfg(target_os = "macos")]
use core::ptr::NonNull;

/// `Dl_info` (dlfcn.h): what `dladdr` says of an address: the image's path and base, and the
/// nearest symbol at or below it with its address (null where none is exported).
///
/// replaces libc::Dl_info
#[derive(Clone, Copy, Debug)]
#[repr(C)]
pub struct Dl_info {
    pub dli_fname: *const c_char,
    pub dli_fbase: *mut c_void,
    pub dli_sname: *const c_char,
    pub dli_saddr: *mut c_void,
}

impl Dl_info {
    /// All null: the out-parameter `dladdr` fills.
    pub const ZERO: Dl_info = Dl_info {
        dli_fname: core::ptr::null(),
        dli_fbase: core::ptr::null_mut(),
        dli_sname: core::ptr::null(),
        dli_saddr: core::ptr::null_mut(),
    };
}

// dlfcn.h, 64-bit Linux (x86-64, aarch64) and macOS arm64: four pointers.
const _: () = {
    assert!(size_of::<Dl_info>() == 32);
    assert!(align_of::<Dl_info>() == 8);
    assert!(core::mem::offset_of!(Dl_info, dli_fname) == 0);
    assert!(core::mem::offset_of!(Dl_info, dli_fbase) == 8);
    assert!(core::mem::offset_of!(Dl_info, dli_sname) == 16);
    assert!(core::mem::offset_of!(Dl_info, dli_saddr) == 24);
};

/// `RTLD_DEFAULT` (dlfcn.h): the handle that searches every image in load order. -2 on macOS.
///
/// replaces libc::RTLD_DEFAULT
#[cfg(target_os = "macos")]
// Stage-0 emits integer casts in pointer constants, but only lowers
// without_provenance_mut at runtime. This lookup sentinel is never dereferenced.
pub const RTLD_DEFAULT: *mut c_void = -2isize as *mut c_void;

/// `RTLD_DEFAULT` (dlfcn.h, glibc): the handle that searches every image in load order. Null (0)
/// on Linux.
///
/// replaces libc::RTLD_DEFAULT
#[cfg(target_os = "linux")]
pub const RTLD_DEFAULT: *mut c_void = core::ptr::null_mut();

/// `RTLD_LAZY` (bits/dlfcn.h, Linux): lazy function call binding.
///
/// replaces libc::RTLD_LAZY
#[cfg(target_os = "linux")]
pub const RTLD_LAZY: c_int = 1;

/// `RTLD_NOW` (bits/dlfcn.h, Linux): immediate function call binding.
///
/// replaces libc::RTLD_NOW
#[cfg(target_os = "linux")]
pub const RTLD_NOW: c_int = 2;

/// `RTLD_NOLOAD` (bits/dlfcn.h, Linux): do not load the object; return handle if already loaded.
///
/// replaces libc::RTLD_NOLOAD
#[cfg(target_os = "linux")]
pub const RTLD_NOLOAD: c_int = 4;

/// `RTLD_LOCAL` (bits/dlfcn.h, Linux): symbols are not made available for subsequently loaded objects.
///
/// replaces libc::RTLD_LOCAL
#[cfg(target_os = "linux")]
pub const RTLD_LOCAL: c_int = 0;

/// `RTLD_GLOBAL` (bits/dlfcn.h, Linux): symbols are made available for subsequently loaded objects.
///
/// replaces libc::RTLD_GLOBAL
#[cfg(target_os = "linux")]
pub const RTLD_GLOBAL: c_int = 0x100;

/// `struct dl_phdr_info` (link.h, Linux glibc 64-bit): one loaded shared object visited by
/// [`dl_iterate_phdr`].
///
/// replaces libc::dl_phdr_info
#[cfg(target_os = "linux")]
#[derive(Clone, Copy, Debug)]
#[repr(C)]
pub struct dl_phdr_info {
    pub dlpi_addr: crate::posix::proc::Elf64_Addr,
    pub dlpi_name: *const c_char,
    pub dlpi_phdr: *const crate::posix::proc::Elf64_Phdr,
    pub dlpi_phnum: u16,
    pub dlpi_adds: u64,
    pub dlpi_subs: u64,
    pub dlpi_tls_modid: crate::posix::types::size_t,
    pub dlpi_tls_data: *mut c_void,
}

#[cfg(target_os = "linux")]
impl dl_phdr_info {
    /// All zero: an empty `dl_phdr_info` value to populate without `mem::zeroed`.
    pub const ZERO: dl_phdr_info = dl_phdr_info {
        dlpi_addr: 0,
        dlpi_name: core::ptr::null(),
        dlpi_phdr: core::ptr::null(),
        dlpi_phnum: 0,
        dlpi_adds: 0,
        dlpi_subs: 0,
        dlpi_tls_modid: 0,
        dlpi_tls_data: core::ptr::null_mut(),
    };
}

// link.h, Linux glibc (x86-64 and aarch64): 64 bytes, aligned to 8.
#[cfg(target_os = "linux")]
const _: () = {
    assert!(size_of::<dl_phdr_info>() == 64);
    assert!(align_of::<dl_phdr_info>() == 8);
    assert!(core::mem::offset_of!(dl_phdr_info, dlpi_addr) == 0);
    assert!(core::mem::offset_of!(dl_phdr_info, dlpi_name) == 8);
    assert!(core::mem::offset_of!(dl_phdr_info, dlpi_phdr) == 16);
    assert!(core::mem::offset_of!(dl_phdr_info, dlpi_phnum) == 24);
    assert!(core::mem::offset_of!(dl_phdr_info, dlpi_adds) == 32);
    assert!(core::mem::offset_of!(dl_phdr_info, dlpi_subs) == 40);
    assert!(core::mem::offset_of!(dl_phdr_info, dlpi_tls_modid) == 48);
    assert!(core::mem::offset_of!(dl_phdr_info, dlpi_tls_data) == 56);
};

#[cfg(target_os = "linux")]
// SAFETY: glibc dlfcn.h and link.h use the pointer and integer layouts checked above.
// Callers keep images, strings and callbacks live and bound callback reads by the supplied size.
unsafe extern "C" {
    /// `dlsym` (dlfcn.h, glibc): the address of `symbol` in `handle` (or [`RTLD_DEFAULT`]); null
    /// where there is none. Declaration only (never called from blaze-sys itself, so
    /// `libblaze_sys.rlib` references no C-library symbol on Linux).
    ///
    /// replaces libc::dlsym
    #[blaze::noalloc(trusted = "POSIX dlsym C loader query")]
    #[blaze::nopanic(trusted = "POSIX dlsym C loader query")]
    pub fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;

    /// `dlopen` (dlfcn.h, glibc): loads `path` with `mode` (`RTLD_*`); null on failure.
    /// Declaration only (never called from blaze-sys itself, so `libblaze_sys.rlib` references
    /// no C-library symbol on Linux).
    ///
    /// replaces libc::dlopen
    #[blaze::noalloc(trusted = "POSIX dlopen C loader call")]
    #[blaze::nopanic(trusted = "POSIX dlopen C loader call")]
    pub fn dlopen(path: *const c_char, mode: c_int) -> *mut c_void;

    /// `dlerror` (dlfcn.h, glibc): returns the last dynamic-linker error string, or null.
    /// Declaration only (never called from blaze-sys itself, so `libblaze_sys.rlib` references
    /// no C-library symbol on Linux).
    ///
    /// replaces libc::dlerror
    #[blaze::noalloc(trusted = "POSIX dlerror C loader call")]
    #[blaze::nopanic(trusted = "POSIX dlerror C loader call")]
    pub fn dlerror() -> *mut c_char;

    /// `dlclose` (dlfcn.h, glibc): releases a handle opened with [`dlopen`].
    /// Declaration only (never called from blaze-sys itself, so `libblaze_sys.rlib` references
    /// no C-library symbol on Linux).
    ///
    /// replaces libc::dlclose
    #[blaze::noalloc(trusted = "POSIX dlclose C loader call")]
    #[blaze::nopanic(trusted = "POSIX dlclose C loader call")]
    pub fn dlclose(handle: *mut c_void) -> c_int;

    /// `dladdr` (dlfcn.h, glibc): fills `info` for `address`; returns 0 if not in any image.
    /// Declaration only (never called from blaze-sys itself, so `libblaze_sys.rlib` references
    /// no C-library symbol on Linux).
    ///
    /// replaces libc::dladdr
    #[blaze::noalloc(trusted = "POSIX dladdr C loader call")]
    #[blaze::nopanic(trusted = "POSIX dladdr C loader call")]
    pub fn dladdr(address: *const c_void, info: *mut Dl_info) -> c_int;

    /// `dl_iterate_phdr` (link.h, glibc): walks loaded ELF shared objects, calling `callback`
    /// with each object's [`dl_phdr_info`]. Declaration only (never called from blaze-sys itself,
    /// so `libblaze_sys.rlib` references no C-library symbol on Linux).
    ///
    /// replaces libc::dl_iterate_phdr
    #[blaze::noalloc(trusted = "POSIX dl_iterate_phdr C loader walk")]
    #[blaze::nopanic(trusted = "POSIX dl_iterate_phdr C loader walk")]
    pub fn dl_iterate_phdr(
        callback: Option<
            unsafe extern "C" fn(info: *mut dl_phdr_info, size: crate::posix::types::size_t, data: *mut c_void) -> c_int,
        >,
        data: *mut c_void,
    ) -> c_int;
}

#[cfg(target_os = "macos")]
mod macos_dl {
    use super::{CStr, Dl_info, NonNull, c_char, c_int, c_void};

    #[doc(hidden)]
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
    pub enum RtldFlagsDomain {}

    impl crate::flags::Domain for RtldFlagsDomain {
        const NAME: &'static str = "RtldFlags";
    }

    /// `dlopen`'s mode (dlfcn.h, macOS): when symbols are bound and who else sees them.
    pub type RtldFlags = crate::flags::Flags<c_int, RtldFlagsDomain>;

    impl RtldFlags {
        /// `RTLD_LAZY`: functions bound at their first call.
        ///
        /// replaces libc::RTLD_LAZY
        pub const LAZY: Self = Self::from_bits(0x1);
        /// `RTLD_NOW`: everything bound before `dlopen` returns; a missing symbol fails it.
        ///
        /// replaces libc::RTLD_NOW
        pub const NOW: Self = Self::from_bits(0x2);
        /// `RTLD_LOCAL`: the image's symbols are not used to bind later images.
        ///
        /// replaces libc::RTLD_LOCAL
        pub const LOCAL: Self = Self::from_bits(0x4);
        /// `RTLD_GLOBAL`: they are.
        ///
        /// replaces libc::RTLD_GLOBAL
        pub const GLOBAL: Self = Self::from_bits(0x8);
        /// `RTLD_NOLOAD`: nothing loaded; the handle of an image already loaded, or null
        /// (a test for whether it is).
        ///
        /// replaces libc::RTLD_NOLOAD
        pub const NOLOAD: Self = Self::from_bits(0x10);
    }

    // SAFETY: Darwin dlfcn.h uses pointer handles and the checked Dl_info layout. Callers
    // must trust initializers and finalizers and keep handles live through all symbol uses.
    unsafe extern "C" {
        /// `dlopen` (dlfcn.h): the image at `path` loaded (or the one already loaded counted
        /// again) with `mode` ([`RtldFlags::bits`]); null on failure, with [`dlerror`] saying why.
        ///
        /// replaces libc::dlopen
        #[blaze::noalloc(trusted = "libSystem dlopen C call")]
        #[blaze::nopanic(trusted = "libSystem dlopen C call")]
        pub fn dlopen(path: *const c_char, mode: c_int) -> *mut c_void;

        /// `dlerror` (dlfcn.h): the calling thread's last loader error as text, valid until its
        /// next loader call; null where none is pending (and reading it clears it).
        ///
        /// replaces libc::dlerror
        #[blaze::noalloc(trusted = "libSystem dlerror C call")]
        #[blaze::nopanic(trusted = "libSystem dlerror C call")]
        pub fn dlerror() -> *mut c_char;

        /// `dlclose` (dlfcn.h): one count of `handle` given back.
        ///
        /// replaces libc::dlclose
        #[blaze::noalloc(trusted = "libSystem dlclose C call")]
        #[blaze::nopanic(trusted = "libSystem dlclose C call")]
        pub fn dlclose(handle: *mut c_void) -> c_int;

        /// `dladdr` (dlfcn.h): what image and symbol `address` is in, into `info`; 0 where it is in
        /// no image.
        ///
        /// replaces libc::dladdr
        #[blaze::noalloc(trusted = "libSystem dladdr C call")]
        #[blaze::nopanic(trusted = "libSystem dladdr C call")]
        pub fn dladdr(address: *const c_void, info: *mut Dl_info) -> c_int;
    }

    /// `dlsym` (dlfcn.h): the address of `symbol` in `handle` (or [`super::RTLD_DEFAULT`]); null where
    /// there is none. macos.rs's declaration, which its table of calls found at first use binds
    /// with.
    ///
    /// # Safety
    ///
    /// `handle` is [`super::RTLD_DEFAULT`], `RTLD_NEXT` or a live handle from [`dlopen`], and `symbol` a
    /// live NUL-terminated string.
    ///
    /// replaces libc::dlsym
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub unsafe fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void {
        // SAFETY: the caller supplies a live handle or dyld sentinel and a readable NUL-terminated name.
        unsafe { crate::macos::ffi::dlsym(handle, symbol) }
    }

    /// The address of `name` in the image `handle` ([`super::RTLD_DEFAULT`]: any), `None` where it is
    /// not there: `dlsym`. Used for symbols a newer system has (`getattrlistbulk`,
    /// `__unw_add_find_dynamic_unwind_sections`) and a native library's descriptor.
    ///
    /// # Safety
    ///
    /// `handle` is [`super::RTLD_DEFAULT`] or a live handle from [`dlopen`].
    ///
    /// replaces libc::dlsym (the typed form)
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub unsafe fn symbol(handle: *mut c_void, name: &CStr) -> Option<NonNull<c_void>> {
        // SAFETY: the caller's contract for `handle`; `name` is a live NUL-terminated string.
        NonNull::new(unsafe { dlsym(handle, name.as_ptr()) })
    }

    /// What image and exported symbol `address` is in: `dladdr`, `None` where it is in no image.
    /// Used by the symbolizers and a native library's own path.
    ///
    /// Returned pointers are borrowed. Keep the image loaded while using them.
    ///
    /// replaces libc::dladdr (the typed form)
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn address_info(address: *const c_void) -> Option<Dl_info> {
        let mut info = Dl_info::ZERO;
        // SAFETY: `dladdr` reads only the loader's tables (never `address` itself) and writes one
        // `Dl_info` into the live local given; the strings it points to are the loader's.
        let found = unsafe { dladdr(address, core::ptr::addr_of_mut!(info)) };
        if found == 0 { None } else { Some(info) }
    }

    // -----------------------------------------------------------------------------------------
    // dyld's image list.
    // -----------------------------------------------------------------------------------------

    // SAFETY: dyld.h takes u32 indices and returns borrowed pointers or an intptr_t slide.
    // The argument-free count is safe, but no query pins an image against unloading.
    unsafe extern "C" {
        /// `_dyld_image_count` (mach-o/dyld.h): how many images are loaded now; image 0 is the
        /// executable. Another thread may load or unload one between calls.
        ///
        /// replaces libc::_dyld_image_count
        /// replaces libc::dl_iterate_phdr (macOS: _dyld_image_count with _dyld_get_image_header and _dyld_get_image_vmaddr_slide; Linux has no kernel form: AT_PHDR/AT_PHNUM and /proc/self/maps)
        /// replaces libc::dl_phdr_info (macOS: the image's header and slide from the _dyld_* calls; Linux has no kernel form)
        #[blaze::noalloc(trusted = "libSystem dyld query")]
        #[blaze::nopanic(trusted = "libSystem dyld query")]
        pub safe fn _dyld_image_count() -> u32;

        /// `_dyld_get_image_name` (mach-o/dyld.h): image `index`'s path; null past the end.
        ///
        /// replaces libc::_dyld_get_image_name
        #[blaze::noalloc(trusted = "libSystem dyld query")]
        #[blaze::nopanic(trusted = "libSystem dyld query")]
        pub fn _dyld_get_image_name(index: u32) -> *const c_char;

        /// `_dyld_get_image_header` (mach-o/dyld.h): image `index`'s `struct mach_header` (a
        /// `mach_header_64` on a 64-bit system), where it is mapped; null past the end.
        ///
        /// replaces libc::_dyld_get_image_header
        #[blaze::noalloc(trusted = "libSystem dyld query")]
        #[blaze::nopanic(trusted = "libSystem dyld query")]
        pub fn _dyld_get_image_header(index: u32) -> *const c_void;

        /// `_dyld_get_image_vmaddr_slide` (mach-o/dyld.h): what ASLR added to image `index`'s
        /// addresses; 0 past the end. `blaze_sys::macos_sample::main_image_slide` (arm64) is
        /// image 0's, typed.
        ///
        /// replaces libc::_dyld_get_image_vmaddr_slide
        #[blaze::noalloc(trusted = "libSystem dyld query")]
        #[blaze::nopanic(trusted = "libSystem dyld query")]
        pub fn _dyld_get_image_vmaddr_slide(index: u32) -> isize;
    }
}

#[cfg(target_os = "macos")]
pub use macos_dl::{
    RtldFlags, RtldFlagsDomain, _dyld_get_image_header, _dyld_get_image_name,
    _dyld_get_image_vmaddr_slide, _dyld_image_count, address_info, dladdr, dlclose, dlerror,
    dlopen, dlsym, symbol,
};
