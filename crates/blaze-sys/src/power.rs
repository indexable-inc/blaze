//! Host power and CPU topology probes for this `no_std` crate.

/// The power supply currently running the host.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PowerSource {
    Ac,
    Battery,
    Unknown,
}

/// Physical cores in the highest performance tier, or `None` if the OS cannot report them.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn performance_cores() -> Option<u32> {
    #[cfg(target_os = "macos")]
    {
        match crate::macos::sysctl_u32(const { crate::cstr_from_nul(b"hw.perflevel0.physicalcpu\0") }) {
            Ok(count) => count.filter(|&n| n > 0),
            Err(_unavailable) => None,
        }
    }
    #[cfg(not(target_os = "macos"))]
    None
}

/// Observes the current power source using the host's public interfaces and stack buffers.
#[cfg_attr(not(target_os = "macos"), blaze::noalloc, blaze::nopanic)]
pub fn power_source() -> PowerSource {
    #[cfg(target_os = "macos")]
    {
        macos_power_source().unwrap_or(PowerSource::Unknown)
    }

    #[cfg(target_os = "linux")]
    {
        linux_power_source()
    }

    #[cfg(not(any(target_os = "macos", target_os = "linux")))]
    {
        PowerSource::Unknown
    }
}

#[cfg(target_os = "macos")]
pub(crate) use image::Image;

#[cfg(target_os = "macos")]
mod image {
    use core::ffi::{CStr, c_int, c_void};
    use core::ptr::NonNull;

    use crate::posix::thread::{RtldFlags, dlopen, dlsym};

    type Close = unsafe extern "C" fn(*mut c_void) -> c_int;
    pub(crate) struct Image {
        handle: NonNull<c_void>,
        close: Close,
    }
    // SAFETY: dyld permits closing a dlopen reference on a different thread.
    unsafe impl Send for Image {}
    // SAFETY: dlsym supports concurrent lookups and shared borrows prevent final close.
    unsafe impl Sync for Image {}

    impl Image {
        pub(crate) fn open(path: &CStr) -> Option<Self> {
            if path != const { crate::cstr_from_nul(b"/System/Library/Frameworks/IOKit.framework/IOKit\0") }
                && path != const { crate::cstr_from_nul(b"/System/Library/Frameworks/CoreFoundation.framework/CoreFoundation\0") }
                && path != const { crate::cstr_from_nul(b"/System/Library/Frameworks/Hypervisor.framework/Hypervisor\0") }
            {
                return None;
            }
            // Keep the function pointer valid through Drop even if a plugin that
            // also exports dlclose unloads. The cold table holds libSystem for life.
            let close = NonNull::new(crate::macos::cold::lookup(const { crate::cstr_from_nul(b"dlclose\0") }))?;
            // SAFETY: the resolved POSIX dlclose function has the Close signature.
            let close = unsafe { core::mem::transmute::<*mut c_void, Close>(close.as_ptr()) };
            // SAFETY: path is a NUL-terminated system framework path.
            let handle =
                unsafe { dlopen(path.as_ptr(), (RtldFlags::LAZY | RtldFlags::LOCAL).bits()) };
            Some(Self { handle: NonNull::new(handle)?, close })
        }

        pub(crate) fn symbol(&self, name: &CStr) -> Option<NonNull<c_void>> {
            // SAFETY: the handle stays open and name is NUL terminated.
            NonNull::new(unsafe { dlsym(self.handle.as_ptr(), name.as_ptr()) })
        }
    }
    impl Drop for Image {
        fn drop(&mut self) {
            // SAFETY: this Image owns one dlopen reference.
            if unsafe { crate::macos::cold::close_image(self.close, self.handle.as_ptr()) } != 0 {
                // Drop cannot report a loader error. A second close risks another owner's reference.
            }
        }
    }
}

#[cfg(target_os = "macos")]
fn macos_power_source() -> Option<PowerSource> {
    use core::ffi::{CStr, c_char, c_void};

    let io = Image::open(const { crate::cstr_from_nul(b"/System/Library/Frameworks/IOKit.framework/IOKit\0") })?;
    let cf =
        Image::open(const { crate::cstr_from_nul(b"/System/Library/Frameworks/CoreFoundation.framework/CoreFoundation\0") })?;

    type CopyInfo = unsafe extern "C" fn() -> *const c_void;
    type ProvidingType = unsafe extern "C" fn(*const c_void) -> *const c_void;
    type GetCString = unsafe extern "C" fn(*const c_void, *mut c_char, isize, u32) -> u8;
    type Release = unsafe extern "C" fn(*const c_void);
    let copy_info = io.symbol(const { crate::cstr_from_nul(b"IOPSCopyPowerSourcesInfo\0") })?;
    let providing_type = io.symbol(const { crate::cstr_from_nul(b"IOPSGetProvidingPowerSourceType\0") })?;
    let get_c_string = cf.symbol(const { crate::cstr_from_nul(b"CFStringGetCString\0") })?;
    let release = cf.symbol(const { crate::cstr_from_nul(b"CFRelease\0") })?;
    // SAFETY: the system symbols have the declared C ABI and both images remain open.
    // Copy returns owned info or null. The borrowed string is copied into a live buffer
    // with its exact capacity before the single release of non-null info.
    unsafe {
        let copy_info = core::mem::transmute::<*mut c_void, CopyInfo>(copy_info.as_ptr());
        let providing_type =
            core::mem::transmute::<*mut c_void, ProvidingType>(providing_type.as_ptr());
        let get_c_string = core::mem::transmute::<*mut c_void, GetCString>(get_c_string.as_ptr());
        let release = core::mem::transmute::<*mut c_void, Release>(release.as_ptr());
        let mut bytes = [0u8; 64];
        let Ok(capacity) = isize::try_from(bytes.len()) else {
            return None;
        };
        let info = copy_info();
        if info.is_null() {
            return None;
        }
        let source = providing_type(info);
        const UTF8: u32 = 0x0800_0100;
        // The source is borrowed from info and used before releasing info.
        let copied = !source.is_null()
            && get_c_string(source, bytes.as_mut_ptr().cast(), capacity, UTF8) != 0;
        release(info);
        if !copied {
            return None;
        }
        let Ok(name) = CStr::from_bytes_until_nul(&bytes) else {
            // A malformed source label cannot identify the host's power supply.
            return None;
        };
        if name.to_bytes() == b"AC Power" {
            Some(PowerSource::Ac)
        } else if name.to_bytes() == b"Battery Power" {
            Some(PowerSource::Battery)
        } else {
            None
        }
    }
}

#[cfg(target_os = "linux")]
#[blaze::noalloc]
#[blaze::nopanic]
fn linux_power_source() -> PowerSource {
    use core::ffi::CStr;

    use crate::{Errno, Path};
    use crate::linux::{CWD, OpenFlags, close, openat, read};

    #[blaze::noalloc]
    #[blaze::nopanic]
    fn probe<'a>(path: &CStr, buf: &'a mut [u8; 32]) -> Result<&'a [u8], Errno> {
        let fd = openat(CWD, Path::new(path), OpenFlags::READ.with(OpenFlags::CLOSE_ON_EXEC), 0)?;
        let result = read(fd.fd(), buf);
        close(fd)?;
        let mut bytes = buf.get(..result?).ok_or(Errno::Range)?;
        while let [first, tail @ ..] = bytes {
            if !first.is_ascii_whitespace() {
                break;
            }
            bytes = tail;
        }
        while let [head @ .., last] = bytes {
            if !last.is_ascii_whitespace() {
                break;
            }
            bytes = head;
        }
        Ok(bytes)
    }

    let mut buffer = [0; 32];
    let mut offline = false;
    for path in [
        const { crate::cstr_from_nul(b"/sys/class/power_supply/AC/online\0") },
        const { crate::cstr_from_nul(b"/sys/class/power_supply/ACAD/online\0") },
        const { crate::cstr_from_nul(b"/sys/class/power_supply/ADP0/online\0") },
        const { crate::cstr_from_nul(b"/sys/class/power_supply/ADP1/online\0") },
    ] {
        match probe(path, &mut buffer) {
            Ok(b"1") => return PowerSource::Ac,
            Ok(b"0") => offline = true,
            // Each path describes an optional device. Only a reported zero establishes offline.
            Ok(_) | Err(_) => {}
        }
    }
    if offline {
        return PowerSource::Battery;
    }
    for path in [const { crate::cstr_from_nul(b"/sys/class/power_supply/BAT0/status\0") }, const { crate::cstr_from_nul(b"/sys/class/power_supply/BAT1/status\0") }] {
        match probe(path, &mut buffer) {
            Ok(status) if status.starts_with(b"Discharging") => return PowerSource::Battery,
            Ok(b"Charging" | b"Full") => return PowerSource::Ac,
            // An unavailable battery provides no evidence about the other battery.
            Ok(_) | Err(_) => {}
        }
    }
    PowerSource::Unknown
}
