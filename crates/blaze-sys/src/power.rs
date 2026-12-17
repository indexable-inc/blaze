//! Host power and CPU topology probes for this `no_std` crate.

/// The power supply currently running the host.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PowerSource {
    Ac,
    Battery,
    Unknown,
}

/// Physical cores in the highest performance tier, where the OS reports them.
#[blaze::noalloc]
#[blaze::nopanic]
pub fn performance_cores() -> Option<u32> {
    #[cfg(target_os = "macos")]
    {
        crate::macos::sysctl_u32(c"hw.perflevel0.physicalcpu").ok().flatten().filter(|&n| n > 0)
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
            if path != c"/System/Library/Frameworks/IOKit.framework/IOKit"
                && path != c"/System/Library/Frameworks/CoreFoundation.framework/CoreFoundation"
                && path != c"/System/Library/Frameworks/Hypervisor.framework/Hypervisor"
            {
                return None;
            }
            // Keep the function pointer valid through Drop even if a plugin that
            // also exports dlclose unloads. The cold table holds libSystem for life.
            let close = NonNull::new(crate::macos::cold::lookup(c"dlclose"))?;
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
            let _ = unsafe { (self.close)(self.handle.as_ptr()) };
        }
    }
}

#[cfg(target_os = "macos")]
fn macos_power_source() -> Option<PowerSource> {
    use core::ffi::{CStr, c_char, c_void};

    let io = Image::open(c"/System/Library/Frameworks/IOKit.framework/IOKit")?;
    let cf =
        Image::open(c"/System/Library/Frameworks/CoreFoundation.framework/CoreFoundation")?;

    type CopyInfo = unsafe extern "C" fn() -> *const c_void;
    type ProvidingType = unsafe extern "C" fn(*const c_void) -> *const c_void;
    type GetCString = unsafe extern "C" fn(*const c_void, *mut c_char, isize, u32) -> u8;
    type Release = unsafe extern "C" fn(*const c_void);
    let copy_info = io.symbol(c"IOPSCopyPowerSourcesInfo")?;
    let providing_type = io.symbol(c"IOPSGetProvidingPowerSourceType")?;
    let get_c_string = cf.symbol(c"CFStringGetCString")?;
    let release = cf.symbol(c"CFRelease")?;
    // SAFETY: the system symbols have the declared C ABI and both images remain open.
    // Copy returns owned info or null. The borrowed string is copied into a live buffer
    // with its exact capacity before the single release of non-null info.
    unsafe {
        let copy_info = core::mem::transmute::<*mut c_void, CopyInfo>(copy_info.as_ptr());
        let providing_type =
            core::mem::transmute::<*mut c_void, ProvidingType>(providing_type.as_ptr());
        let get_c_string = core::mem::transmute::<*mut c_void, GetCString>(get_c_string.as_ptr());
        let release = core::mem::transmute::<*mut c_void, Release>(release.as_ptr());
        let info = copy_info();
        if info.is_null() {
            return None;
        }
        let source = providing_type(info);
        let mut bytes = [0u8; 64];
        const UTF8: u32 = 0x0800_0100;
        // The source is borrowed from info and used before releasing info.
        let copied = !source.is_null()
            && get_c_string(source, bytes.as_mut_ptr().cast(), bytes.len() as isize, UTF8) != 0;
        release(info);
        if !copied {
            return None;
        }
        match CStr::from_bytes_until_nul(&bytes).ok()?.to_bytes() {
            b"AC Power" => Some(PowerSource::Ac),
            b"Battery Power" => Some(PowerSource::Battery),
            _ => None,
        }
    }
}

#[cfg(target_os = "linux")]
#[blaze::noalloc]
#[blaze::nopanic]
fn linux_power_source() -> PowerSource {
    use core::ffi::CStr;

    use crate::Path;
    use crate::linux::{CWD, OpenFlags, close, openat, read};

    #[blaze::noalloc]
    #[blaze::nopanic]
    fn probe<'a>(path: &CStr, buf: &'a mut [u8; 32]) -> Option<&'a [u8]> {
        let fd = openat(CWD, Path::new(path), OpenFlags::READ.with(OpenFlags::CLOSE_ON_EXEC), 0)
            .ok()?;
        let result = read(fd.fd(), buf);
        let _ = close(fd);
        let (bytes, _) = buf.split_at_checked(result.ok()?)?;
        Some(bytes.trim_ascii())
    }

    let mut buffer = [0; 32];
    let mut offline = false;
    for path in [
        c"/sys/class/power_supply/AC/online",
        c"/sys/class/power_supply/ACAD/online",
        c"/sys/class/power_supply/ADP0/online",
        c"/sys/class/power_supply/ADP1/online",
    ] {
        match probe(path, &mut buffer) {
            Some(b"1") => return PowerSource::Ac,
            Some(b"0") => offline = true,
            Some(_) | None => {}
        }
    }
    if offline {
        return PowerSource::Battery;
    }
    for path in [c"/sys/class/power_supply/BAT0/status", c"/sys/class/power_supply/BAT1/status"] {
        match probe(path, &mut buffer) {
            Some(status)
                if status
                    .split_at_checked(b"Discharging".len())
                    .is_some_and(|(head, _)| head == b"Discharging") =>
            {
                return PowerSource::Battery;
            }
            Some(b"Charging" | b"Full") => return PowerSource::Ac,
            Some(_) | None => {}
        }
    }
    PowerSource::Unknown
}
