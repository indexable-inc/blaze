//! Thin macOS Apple Neural Engine (ANE) live driver over `AppleNeuralEngine.framework` and
//! `IOSurface`.
//!
//! Compiles MIL text graphs in-memory via `_ANEInMemoryModelDescriptor` / `_ANEInMemoryModel`,
//! stages `<NSTemporaryDirectory()>/<hex_id>/model.mil` using raw `#![no_std]` POSIX syscalls,
//! loads onto the ANE hardware, and evaluates directly on IEEE-754 FP16 `IOSurface` buffers.
//! No silent CPU fallback: every failure returns a typed [`SiliconError`].

#[cfg(target_os = "macos")]
use bstd::safety::{Align, ScopeGuard, WireSlice};
#[cfg(target_os = "macos")]
use core::ffi::{CStr, c_char, c_void};

use crate::error::{ErrorMsg, SiliconError};
#[cfg(target_os = "macos")]
use crate::fp16;
#[cfg(target_os = "macos")]
use crate::objc::{
    self, AutoreleasePool, EEXIST, EINTR, IOSurfaceRef, Id, array_add_object, cls,
    copy_ns_string, dict_set_object, error_description, last_errno, msg0, msg1, msg2, msg3, msg4,
    msg7, ns_data_from_bytes, ns_empty_dict, ns_mutable_array, ns_mutable_dict, ns_number_i32,
    ns_number_usize, ns_string_from_str, posix_open_create_trunc, release, retain, sel,
};

#[cfg(target_os = "macos")]
const ANE_FRAMEWORK_PATH: &CStr =
    c"/System/Library/PrivateFrameworks/AppleNeuralEngine.framework/AppleNeuralEngine";

/// ANE QoS class used for compile, load, evaluate, and unload.
#[cfg(target_os = "macos")]
const ANE_QOS: u32 = 21;

/// `kIOSurfaceLockReadOnly`.
#[cfg(target_os = "macos")]
const K_IOSURFACE_LOCK_READ_ONLY: u32 = 1;

/// Hardware capabilities reported by `_ANEDeviceInfo`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct AneDeviceInfo {
    pub has_ane: bool,
    pub num_anes: u32,
    pub num_ane_cores: u32,
    pub sub_type: ErrorMsg,
    pub arch_type: ErrorMsg,
}

/// Host wall-clock timing for one ANE hardware evaluation.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct AneEvalTiming {
    pub elapsed_ns: u64,
}

/// Owning handle to an `IOSurfaceRef` backing an ANE FP16 input or output tensor.
pub struct IoSurfaceBuf {
    #[cfg(target_os = "macos")]
    surface: IOSurfaceRef,
    alloc_bytes: usize,
    logical_elems: usize,
}

/// Owning handle to a compiled and loaded `_ANEInMemoryModel` program.
pub struct AneProgram {
    #[cfg(target_os = "macos")]
    model: Id,
    #[cfg(target_os = "macos")]
    descriptor: Id,
    hex_id: ErrorMsg,
}

#[cfg(target_os = "macos")]
#[derive(Clone)]
struct PathBuf1024 {
    buf: [u8; 1024],
    len: usize,
}

#[cfg(target_os = "macos")]
impl PathBuf1024 {
    const fn new() -> Self {
        Self { buf: [0u8; 1024], len: 0 }
    }

    fn staging_dir(tmp: &CStr, hex_id: &str) -> Result<Self, SiliconError> {
        if !tmp.to_bytes().starts_with(b"/")
            || matches!(hex_id, "" | "." | "..")
            || hex_id.contains('/')
            || hex_id.as_bytes().contains(&0)
        {
            return Err(SiliconError::AneIoFailed(ErrorMsg::from_str_trunc(
                "invalid ANE temporary directory or model identifier",
            )));
        }
        let mut dir = Self::new();
        dir.push_bytes(tmp.to_bytes())?;
        if !dir.ends_with_slash() {
            dir.push_bytes(b"/")?;
        }
        dir.push_bytes(hex_id.as_bytes())?;
        Ok(dir)
    }

    fn push_bytes(&mut self, bytes: &[u8]) -> Result<(), SiliconError> {
        // Append only. Reserve the final zero byte of the freshly initialized buffer.
        let end = self.len.saturating_add(bytes.len());
        let Some(dst) = self.buf.split_last_mut().and_then(|(_, path)| path.get_mut(self.len..end))
        else {
            return Err(SiliconError::AneIoFailed(ErrorMsg::from_str_trunc(
                "ANE temporary MIL path exceeds 1023 bytes",
            )));
        };
        dst.copy_from_slice(bytes);
        self.len = end;
        Ok(())
    }

    fn ends_with_slash(&self) -> bool {
        self.buf.get(..self.len).is_some_and(|path| path.ends_with(b"/"))
    }

    fn as_c_ptr(&self) -> *const c_char {
        self.buf.as_ptr().cast::<c_char>()
    }
}

// Foundation collection helpers skip nil. Reject partial requests before insertion.
#[cfg(target_os = "macos")]
fn require_objects(
    objects: &[Id],
    error: fn(ErrorMsg) -> SiliconError,
    label: &str,
) -> Result<(), SiliconError> {
    if objects.iter().any(|obj| obj.is_null()) {
        return Err(error(ErrorMsg::from_str_trunc(label)));
    }
    Ok(())
}

#[cfg(target_os = "macos")]
fn ensure_ane_framework() -> Result<(), SiliconError> {
    static ANE: objc::Framework = objc::Framework::new(ANE_FRAMEWORK_PATH);
    let handle = ANE.load();
    if handle.is_null() {
        let mut msg = ErrorMsg::from_str_trunc("AppleNeuralEngine.framework loader error: ");
        // SAFETY: `dlerror` returns a thread-local NUL-terminated error string or null.
        let err_ptr = unsafe { objc::dlerror() };
        if !err_ptr.is_null() {
            // SAFETY: `err_ptr` is non-null and NUL-terminated from `dlerror()`.
            let err_bytes = unsafe { CStr::from_ptr(err_ptr) }.to_bytes();
            msg.push_bytes_lossy(err_bytes);
        } else {
            msg.push_str("unknown dlopen error");
        }
        return Err(SiliconError::AneUnavailable(msg));
    }
    Ok(())
}

impl AneDeviceInfo {
    /// Loads `AppleNeuralEngine.framework` and queries `_ANEDeviceInfo`.
    #[cfg(target_os = "macos")]
    pub fn query() -> Result<Self, SiliconError> {
        let _pool = AutoreleasePool::new();
        ensure_ane_framework()?;
        let info_cls = cls(c"_ANEDeviceInfo");
        if info_cls.is_null() {
            return Err(SiliconError::AneUnavailable(ErrorMsg::from_str_trunc(
                "Objective-C class _ANEDeviceInfo not found",
            )));
        }

        // SAFETY: `_ANEDeviceInfo` responds to `+hasANE` returning `BOOL`.
        let has_ane: objc::Bool = unsafe { msg0(info_cls, sel(c"hasANE")) };
        // SAFETY: `_ANEDeviceInfo` responds to `+numANEs` returning `unsigned int` (`u32`).
        let num_anes: u32 = unsafe { msg0(info_cls, sel(c"numANEs")) };
        // SAFETY: `_ANEDeviceInfo` responds to `+numANECores` returning `unsigned int` (`u32`).
        let num_ane_cores: u32 = unsafe { msg0(info_cls, sel(c"numANECores")) };

        let mut sub_type = ErrorMsg::new();
        // SAFETY: `_ANEDeviceInfo` responds to `+aneSubType` returning an `NSString*`.
        let sub_ns: Id = unsafe { msg0(info_cls, sel(c"aneSubType")) };
        // SAFETY: `sub_ns` is null or a valid `NSString*`.
        unsafe { copy_ns_string(sub_ns, &mut sub_type) };

        let mut arch_type = ErrorMsg::new();
        // SAFETY: `_ANEDeviceInfo` responds to `+aneArchitectureType` returning an `NSString*`.
        let arch_ns: Id = unsafe { msg0(info_cls, sel(c"aneArchitectureType")) };
        // SAFETY: `arch_ns` is null or a valid `NSString*`.
        unsafe { copy_ns_string(arch_ns, &mut arch_type) };

        Ok(Self {
            has_ane: has_ane != objc::NO,
            num_anes,
            num_ane_cores,
            sub_type,
            arch_type,
        })
    }

    /// Refuses cleanly on non-macOS hosts.
    #[cfg(not(target_os = "macos"))]
    pub fn query() -> Result<Self, SiliconError> {
        Err(SiliconError::UnsupportedPlatform(ErrorMsg::from_str_trunc(
            "Apple Neural Engine requires macOS",
        )))
    }
}

impl IoSurfaceBuf {
    /// Allocates an `IOSurface` sized for `elem_count` IEEE-754 FP16 (`u16`) elements
    /// (at least 64 bytes, rounded up to a 64-byte multiple).
    pub fn new_f16(elem_count: usize) -> Result<Self, SiliconError> {
        if elem_count == 0 {
            return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
                "IoSurfaceBuf::new_f16 requires elem_count > 0",
            )));
        }
        let Some(raw_bytes) = elem_count.checked_mul(2) else {
            return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
                "IoSurfaceBuf::new_f16 byte count overflow",
            )));
        };
        Self::create_surface(raw_bytes, elem_count)
    }

    /// Allocates an `IOSurface` sized for at least `nbytes` bytes (minimum 64 bytes, rounded up
    /// to a 64-byte multiple).
    pub fn new_bytes(nbytes: usize) -> Result<Self, SiliconError> {
        if nbytes == 0 {
            return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
                "IoSurfaceBuf::new_bytes requires nbytes > 0",
            )));
        }
        Self::create_surface(nbytes, nbytes / 2)
    }

    #[cfg(target_os = "macos")]
    fn create_surface(raw_bytes: usize, logical_elems: usize) -> Result<Self, SiliconError> {
        let Some(alloc_bytes) = Align::new(64).and_then(|a| a.checked_up(raw_bytes.max(a.get()))) else {
            return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
                "IOSurface allocation size overflow after 64-byte alignment",
            )));
        };
        if isize::try_from(alloc_bytes).is_err() {
            return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
                "IOSurface is too large for a Rust slice",
            )));
        }

        let _pool = AutoreleasePool::new();
        let props = ns_mutable_dict();
        if props.is_null() {
            return Err(SiliconError::IoSurfaceFailed(ErrorMsg::from_str_trunc(
                "failed to allocate NSMutableDictionary for IOSurface properties",
            )));
        }

        let k_width = ns_string_from_str("IOSurfaceWidth");
        let k_height = ns_string_from_str("IOSurfaceHeight");
        let k_bpe = ns_string_from_str("IOSurfaceBytesPerElement");
        let k_bpr = ns_string_from_str("IOSurfaceBytesPerRow");
        let k_alloc = ns_string_from_str("IOSurfaceAllocSize");
        let k_fmt = ns_string_from_str("IOSurfacePixelFormat");

        let v_bytes = ns_number_usize(alloc_bytes);
        let v_one = ns_number_i32(1);
        let v_zero = ns_number_i32(0);
        require_objects(
            &[k_width, k_height, k_bpe, k_bpr, k_alloc, k_fmt, v_bytes, v_one, v_zero],
            SiliconError::IoSurfaceFailed,
            "failed to allocate IOSurface property keys or values",
        )?;

        // SAFETY: `props` is a valid `NSMutableDictionary` and keys/values are valid Foundation objects.
        unsafe { dict_set_object(props, k_width, v_bytes) };
        // SAFETY: the live mutable dictionary receives a checked NSString and NSNumber.
        unsafe { dict_set_object(props, k_height, v_one) };
        // SAFETY: the live mutable dictionary receives a checked NSString and NSNumber.
        unsafe { dict_set_object(props, k_bpe, v_one) };
        // SAFETY: the live mutable dictionary receives a checked NSString and NSNumber.
        unsafe { dict_set_object(props, k_bpr, v_bytes) };
        // SAFETY: the live mutable dictionary receives a checked NSString and NSNumber.
        unsafe { dict_set_object(props, k_alloc, v_bytes) };
        // SAFETY: the live mutable dictionary receives a checked NSString and NSNumber.
        unsafe { dict_set_object(props, k_fmt, v_zero) };

        // SAFETY: `props` is a toll-free bridged `CFDictionaryRef`; `IOSurfaceCreate` returns an
        // owned (+1) `IOSurfaceRef` or null.
        let surface = unsafe { objc::IOSurfaceCreate(props) };
        if surface.is_null() {
            return Err(SiliconError::IoSurfaceFailed(ErrorMsg::from_fmt(format_args!(
                "IOSurfaceCreate returned null for {alloc_bytes} bytes"
            ))));
        }

        let surface = ScopeGuard::new(surface, |owned| {
            // SAFETY: the guard owns the +1 reference until transfer to IoSurfaceBuf.
            unsafe { objc::CFRelease(owned.cast_const()) };
        });
        // SAFETY: `surface` holds a valid non-null `IOSurfaceRef`.
        let actual_alloc = unsafe { objc::IOSurfaceGetAllocSize(*surface) };
        if actual_alloc < alloc_bytes || isize::try_from(actual_alloc).is_err() {
            return Err(SiliconError::IoSurfaceFailed(ErrorMsg::from_fmt(format_args!(
                "invalid IOSurface extent {actual_alloc} for request of {alloc_bytes} bytes"
            ))));
        }

        let buf = Self { surface: surface.defuse(), alloc_bytes: actual_alloc, logical_elems };
        buf.with_mapping(0, |base| {
            // SAFETY: the fresh surface is exclusively owned and locked for writing.
            // The nonplanar base spans the checked allocation, including padding.
            unsafe { base.write_bytes(0, actual_alloc) };
        })?;
        Ok(buf)
    }

    #[cfg(target_os = "macos")]
    fn with_mapping(&self, options: u32, access: impl FnOnce(*mut u8)) -> Result<(), SiliconError> {
        // SAFETY: self owns a live surface and callers use either write or read-only mode.
        let rc = unsafe { objc::IOSurfaceLock(self.surface, options, core::ptr::null_mut()) };
        if rc != 0 {
            return Err(SiliconError::IoSurfaceFailed(ErrorMsg::from_fmt(format_args!(
                "IOSurfaceLock(options={options}) failed with kern_return_t={rc}"
            ))));
        }
        let mut unlock_status = 0;
        let lock = ScopeGuard::new(self, |buf| {
            // SAFETY: the guard borrows the live surface and pairs the successful
            // lock with one unlock using the same options, including on unwind.
            unlock_status = unsafe {
                objc::IOSurfaceUnlock(buf.surface, options, core::ptr::null_mut())
            };
        });
        // SAFETY: the surface is locked for the entire callback. Check for nil before access.
        let base = unsafe { objc::IOSurfaceGetBaseAddress(self.surface) };
        if !base.is_null() {
            access(base.cast::<u8>());
        }
        drop(lock);
        if unlock_status != 0 {
            return Err(SiliconError::IoSurfaceFailed(ErrorMsg::from_fmt(format_args!(
                "IOSurfaceUnlock(options={options}) failed with kern_return_t={unlock_status}"
            ))));
        }
        if base.is_null() {
            return Err(SiliconError::IoSurfaceFailed(ErrorMsg::from_str_trunc(
                "IOSurfaceGetBaseAddress returned null while locked",
            )));
        }
        Ok(())
    }

    #[cfg(not(target_os = "macos"))]
    fn create_surface(_raw_bytes: usize, _logical_elems: usize) -> Result<Self, SiliconError> {
        Err(SiliconError::UnsupportedPlatform(ErrorMsg::from_str_trunc(
            "IOSurface allocation requires macOS",
        )))
    }

    /// Logical FP16 element count tracked by this buffer.
    #[inline]
    pub fn elem_count(&self) -> usize {
        self.logical_elems
    }

    /// Backing allocation size in bytes reported by `IOSurfaceGetAllocSize`.
    #[inline]
    pub fn alloc_bytes(&self) -> usize {
        self.alloc_bytes
    }

    /// Encodes `data` as IEEE-754 binary16 (FP16) and writes it into the locked `IOSurface`.
    #[cfg(target_os = "macos")]
    pub fn write_f32_as_f16(&mut self, data: &[f32]) -> Result<(), SiliconError> {
        let Some(byte_len) = data.len().checked_mul(2) else {
            return Err(SiliconError::IoSurfaceFailed(ErrorMsg::from_str_trunc(
                "write_f32_as_f16 byte length overflow",
            )));
        };
        if data.len() > self.logical_elems {
            return Err(SiliconError::IoSurfaceFailed(ErrorMsg::from_fmt(format_args!(
                "write_f32_as_f16 has {} elements but IOSurface holds {} logical elements",
                data.len(), self.logical_elems
            ))));
        }

        self.with_mapping(0, |base| {
            // SAFETY: &mut self excludes other access. The initialized non-null mapping
            // stays write-locked, and byte_len is bounded by the validated logical size.
            let dst = unsafe { core::slice::from_raw_parts_mut(base, byte_len) };
            for (chunk, &val) in dst.chunks_exact_mut(2).zip(data.iter()) {
                chunk.copy_from_slice(&fp16::f32_to_f16(val).to_le_bytes());
            }
        })
    }

    /// Refuses cleanly on non-macOS hosts.
    #[cfg(not(target_os = "macos"))]
    pub fn write_f32_as_f16(&mut self, _data: &[f32]) -> Result<(), SiliconError> {
        Err(SiliconError::UnsupportedPlatform(ErrorMsg::from_str_trunc(
            "IOSurface write requires macOS",
        )))
    }

    /// Locks the `IOSurface` read-only and decodes its IEEE-754 binary16 (FP16) contents into `out`.
    #[cfg(target_os = "macos")]
    pub fn read_f16_as_f32(&self, out: &mut [f32]) -> Result<(), SiliconError> {
        let Some(byte_len) = out.len().checked_mul(2) else {
            return Err(SiliconError::IoSurfaceFailed(ErrorMsg::from_str_trunc(
                "read_f16_as_f32 byte length overflow",
            )));
        };
        if out.len() > self.logical_elems {
            return Err(SiliconError::IoSurfaceFailed(ErrorMsg::from_fmt(format_args!(
                "read_f16_as_f32 has {} elements but IOSurface holds {} logical elements",
                out.len(), self.logical_elems
            ))));
        }

        self.with_mapping(K_IOSURFACE_LOCK_READ_ONLY, |base| {
            // SAFETY: the initialized non-null mapping stays read-locked throughout
            // the borrow, and byte_len is bounded by the validated logical size.
            let src = unsafe { core::slice::from_raw_parts(base, byte_len) };
            for (chunk, dst) in src.chunks_exact(2).zip(out.iter_mut()) {
                if let &[lo, hi] = chunk {
                    *dst = fp16::f16_to_f32(u16::from_le_bytes([lo, hi]));
                }
            }
        })
    }

    /// Refuses cleanly on non-macOS hosts.
    #[cfg(not(target_os = "macos"))]
    pub fn read_f16_as_f32(&self, _out: &mut [f32]) -> Result<(), SiliconError> {
        Err(SiliconError::UnsupportedPlatform(ErrorMsg::from_str_trunc(
            "IOSurface read requires macOS",
        )))
    }
}

#[cfg(target_os = "macos")]
impl Drop for IoSurfaceBuf {
    fn drop(&mut self) {
        // SAFETY: `self.surface` is owned (+1) from `IOSurfaceCreate`.
        unsafe { objc::CFRelease(self.surface.cast_const()) };
    }
}

/// Size in bytes of the CoreML `BLOBFILE` header preceding raw FP16 weight payload bytes.
pub const ANE_WEIGHT_BLOB_HEADER_BYTES: usize = 128;

/// Builds the 128-byte CoreML `BLOBFILE` header for a single contiguous IEEE-754 FP16 weight
/// payload of `data_bytes` bytes (offset `64` in MIL `BLOBFILE(..., offset=uint64(64))`).
pub fn build_fp16_weight_blob_header(data_bytes: usize) -> Result<[u8; ANE_WEIGHT_BLOB_HEADER_BYTES], SiliconError> {
    let data_bytes = u32::try_from(data_bytes).map_err(|err| {
        SiliconError::InvalidArgument(ErrorMsg::from_fmt(format_args!(
            "ANE weight payload exceeds u32 ({data_bytes} bytes): {err}"
        )))
    })?;
    if data_bytes == 0 || data_bytes % 2 != 0 {
        return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
            "ANE FP16 weight blob payload must be non-empty, even-sized, and <= u32::MAX bytes",
        )));
    }
    // Two 64-byte records. The second holds magic, FP16 type, size and data offset.
    let words: [u32; ANE_WEIGHT_BLOB_HEADER_BYTES / 4] = [
        1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0xDEAD_BEEF, 2, data_bytes, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    ];
    let mut hdr = [0u8; ANE_WEIGHT_BLOB_HEADER_BYTES];
    for (dst, word) in hdr.chunks_exact_mut(4).zip(words) {
        dst.copy_from_slice(&word.to_le_bytes());
    }
    Ok(hdr)
}

#[cfg(target_os = "macos")]
fn write_all_posix_file(path: &PathBuf1024, bytes: &[u8], label: &str) -> Result<(), SiliconError> {
    // SAFETY: `path.as_c_ptr()` is a valid NUL-terminated file path.
    let fd = unsafe { posix_open_create_trunc(path.as_c_ptr()) };
    if fd < 0 {
        let err = last_errno();
        return Err(SiliconError::AneIoFailed(ErrorMsg::from_fmt(format_args!(
            "open({label}) failed (errno={err})"
        ))));
    }

    let mut rem = bytes;
    let write_error = loop {
        if rem.is_empty() {
            break None;
        }
        // SAFETY: `fd` is an open writable descriptor and `rem.as_ptr()` is valid for `rem.len()` bytes.
        let n = unsafe { objc::write(fd, rem.as_ptr().cast::<c_void>(), rem.len()) };
        if n < 0 {
            let err = last_errno();
            if err == EINTR {
                continue;
            }
            break Some(ErrorMsg::from_fmt(format_args!(
                "write({label}) failed (errno={err})"
            )));
        }
        let Some(tail) = usize::try_from(n)
            .map_or(None, |len| rem.get(len..))
            .filter(|tail| tail.len() < rem.len())
        else {
            break Some(ErrorMsg::from_fmt(format_args!(
                "write({label}) returned invalid count {n}"
            )));
        };
        rem = tail;
    };

    // SAFETY: `fd` is open and no longer referenced after `close`.
    let close_rc = unsafe { objc::close(fd) };
    if close_rc < 0 {
        let err = last_errno();
        if let Some(cause) = write_error {
            return Err(SiliconError::AneIoFailed(ErrorMsg::from_fmt(format_args!(
                "{cause}; close({label}) failed (errno={err})"
            ))));
        }
        return Err(SiliconError::AneIoFailed(ErrorMsg::from_fmt(format_args!(
            "close({label}) failed (errno={err})"
        ))));
    }
    match write_error {
        Some(cause) => Err(SiliconError::AneIoFailed(cause)),
        None => Ok(()),
    }
}

#[cfg(target_os = "macos")]
fn stage_mil_files(
    hex_id: &str,
    mil_source: &str,
    weight_blob: Option<&[u8]>,
) -> Result<(), SiliconError> {
    // SAFETY: `NSTemporaryDirectory` returns an autoreleased `NSString*` in the active pool.
    let tmp_ns: Id = unsafe { objc::NSTemporaryDirectory() };
    // Never route a path passed to O_TRUNC through a truncating diagnostic buffer.
    require_objects(&[tmp_ns], SiliconError::AneIoFailed, "NSTemporaryDirectory returned nil")?;
    // SAFETY: NSString returns a pool-scoped C string.
    let tmp: *const c_char = unsafe { msg0(tmp_ns, sel(c"fileSystemRepresentation")) };
    if tmp.is_null() {
        return Err(SiliconError::AneIoFailed(ErrorMsg::from_str_trunc(
            "NSTemporaryDirectory has no filesystem representation",
        )));
    }
    // SAFETY: the non-null C string is live through the copy in staging_dir.
    let base_dir = PathBuf1024::staging_dir(unsafe { CStr::from_ptr(tmp) }, hex_id)?;
    // Check the longest path before creating directories or truncating model.mil.
    let suffix_len = if weight_blob.is_some() {
        b"/weights/weight.bin".len()
    } else {
        b"/model.mil".len()
    };
    if base_dir.len + suffix_len >= base_dir.buf.len() {
        return Err(SiliconError::AneIoFailed(ErrorMsg::from_str_trunc(
            "ANE temporary MIL path exceeds 1023 bytes",
        )));
    }

    // SAFETY: `base_dir.as_c_ptr()` is a valid NUL-terminated directory path.
    let mk_rc = unsafe { objc::mkdir(base_dir.as_c_ptr(), 0o755) };
    if mk_rc < 0 {
        let err = last_errno();
        if err != EEXIST {
            return Err(SiliconError::AneIoFailed(ErrorMsg::from_fmt(format_args!(
                "mkdir for ANE MIL staging dir failed (errno={err})"
            ))));
        }
    }

    let mut mil_path = base_dir.clone();
    mil_path.push_bytes(b"/model.mil")?;
    write_all_posix_file(&mil_path, mil_source.as_bytes(), "model.mil")?;

    if let Some(blob) = weight_blob {
        let mut weights_dir = base_dir;
        weights_dir.push_bytes(b"/weights")?;
        // SAFETY: `weights_dir.as_c_ptr()` is a valid NUL-terminated directory path.
        let mk_w_rc = unsafe { objc::mkdir(weights_dir.as_c_ptr(), 0o755) };
        if mk_w_rc < 0 {
            let err = last_errno();
            if err != EEXIST {
                return Err(SiliconError::AneIoFailed(ErrorMsg::from_fmt(format_args!(
                    "mkdir for ANE weights dir failed (errno={err})"
                ))));
            }
        }
        weights_dir.push_bytes(b"/weight.bin")?;
        write_all_posix_file(&weights_dir, blob, "weights/weight.bin")?;
    }

    Ok(())
}

impl AneProgram {
    /// Compiles and loads a weightless MIL text graph onto the live Apple Neural Engine.
    #[cfg(target_os = "macos")]
    pub fn compile_mil(mil_source: &str) -> Result<Self, SiliconError> {
        Self::compile_mil_inner(mil_source, None)
    }

    /// Compiles and loads a MIL text graph referencing `@model_path/weights/weight.bin` (with
    /// a 128-byte CoreML `BLOBFILE` header from [`build_fp16_weight_blob_header`]) onto the live
    /// Apple Neural Engine.
    #[cfg(target_os = "macos")]
    pub fn compile_mil_with_weights(
        mil_source: &str,
        weight_blob: &[u8],
    ) -> Result<Self, SiliconError> {
        let mut blob = WireSlice::new(weight_blob);
        let header = blob.take_bytes(ANE_WEIGHT_BLOB_HEADER_BYTES).ok_or_else(|| {
            SiliconError::InvalidArgument(ErrorMsg::from_str_trunc("truncated ANE FP16 weight blob header"))
        })?;
        let expected = build_fp16_weight_blob_header(blob.remaining())?;
        if header != expected.as_slice() {
            return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
                "ANE FP16 weight blob header does not match its payload",
            )));
        }
        Self::compile_mil_inner(mil_source, Some(weight_blob))
    }

    #[cfg(target_os = "macos")]
    fn compile_mil_inner(
        mil_source: &str,
        weight_blob: Option<&[u8]>,
    ) -> Result<Self, SiliconError> {
        if mil_source.is_empty() {
            return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
                "AneProgram::compile_mil requires non-empty MIL source",
            )));
        }

        let dev_info = AneDeviceInfo::query()?;
        if !dev_info.has_ane {
            return Err(SiliconError::AneUnavailable(ErrorMsg::from_str_trunc(
                "_ANEDeviceInfo reported hasANE == false",
            )));
        }

        let _pool = AutoreleasePool::new();
        let desc_cls = cls(c"_ANEInMemoryModelDescriptor");
        let model_cls = cls(c"_ANEInMemoryModel");
        if desc_cls.is_null() || model_cls.is_null() {
            return Err(SiliconError::AneUnavailable(ErrorMsg::from_str_trunc(
                "ANE private classes _ANEInMemoryModelDescriptor / _ANEInMemoryModel not found",
            )));
        }

        let mil_data = ns_data_from_bytes(mil_source.as_bytes());
        let weights = if let Some(blob) = weight_blob {
            let blob_data = ns_data_from_bytes(blob);
            let entry = ns_mutable_dict();
            let outer = ns_mutable_dict();
            if blob_data.is_null() || entry.is_null() || outer.is_null() {
                return Err(SiliconError::AneCompileFailed(ErrorMsg::from_str_trunc(
                    "failed to construct weights NSDictionary for ANE MIL descriptor",
                )));
            }
            let k_offset = ns_string_from_str("offset");
            let k_data = ns_string_from_str("data");
            let k_path = ns_string_from_str("@model_path/weights/weight.bin");
            let v_zero = ns_number_i32(0);
            require_objects(
                &[k_offset, k_data, k_path, v_zero],
                SiliconError::AneCompileFailed,
                "failed to allocate ANE weight descriptor keys or values",
            )?;
            // SAFETY: `entry` and `outer` are valid `NSMutableDictionary` objects with Foundation keys/values.
            unsafe { dict_set_object(entry, k_offset, v_zero) };
            // SAFETY: the live mutable dictionary receives a checked NSString key and NSData.
            unsafe { dict_set_object(entry, k_data, blob_data) };
            // SAFETY: both dictionaries and the NSString path key are live and non-null.
            unsafe { dict_set_object(outer, k_path, entry) };
            outer
        } else {
            ns_empty_dict()
        };
        if mil_data.is_null() || weights.is_null() {
            return Err(SiliconError::AneCompileFailed(ErrorMsg::from_str_trunc(
                "failed to construct NSData / NSDictionary for MIL descriptor",
            )));
        }

        // SAFETY: `_ANEInMemoryModelDescriptor` responds to `+modelWithMILText:weights:optionsPlist:`
        // returning an autoreleased descriptor or null.
        let desc: Id = unsafe {
            msg3(
                desc_cls,
                sel(c"modelWithMILText:weights:optionsPlist:"),
                mil_data,
                weights,
                core::ptr::null_mut::<c_void>(),
            )
        };
        if desc.is_null() {
            return Err(SiliconError::AneCompileFailed(ErrorMsg::from_str_trunc(
                "_ANEInMemoryModelDescriptor::modelWithMILText:weights:optionsPlist: returned nil",
            )));
        }

        // SAFETY: `_ANEInMemoryModel` responds to `+inMemoryModelWithDescriptor:` returning an
        // autoreleased model or null.
        let model: Id = unsafe { msg1(model_cls, sel(c"inMemoryModelWithDescriptor:"), desc) };
        if model.is_null() {
            return Err(SiliconError::AneCompileFailed(ErrorMsg::from_str_trunc(
                "_ANEInMemoryModel::inMemoryModelWithDescriptor: returned nil",
            )));
        }

        let mut hex_id = ErrorMsg::new();
        // SAFETY: `model` responds to `-hexStringIdentifier` returning an `NSString*`.
        let hex_ns: Id = unsafe { msg0(model, sel(c"hexStringIdentifier")) };
        require_objects(&[hex_ns], SiliconError::AneCompileFailed, "nil ANE model identifier")?;
        // SAFETY: `hex_ns` is a checked NSString within the active pool.
        unsafe { copy_ns_string(hex_ns, &mut hex_id) };
        // SAFETY: NSString length counts UTF-16 units, one per ASCII hex digit.
        let hex_len: usize = unsafe { msg0(hex_ns, sel(c"length")) };
        if hex_id.is_empty() || !hex_id.as_str().is_ascii() || hex_id.len() != hex_len {
            return Err(SiliconError::AneCompileFailed(ErrorMsg::from_str_trunc(
                "_ANEInMemoryModel::hexStringIdentifier invalid or truncated",
            )));
        }

        stage_mil_files(hex_id.as_str(), mil_source, weight_blob)?;

        let empty_opts = ns_empty_dict();
        require_objects(&[empty_opts], SiliconError::AneCompileFailed, "nil ANE compile options")?;
        let mut err_obj: Id = core::ptr::null_mut();
        // SAFETY: `model` responds to `-compileWithQoS:options:error:` returning `BOOL`.
        let compile_ok: objc::Bool = unsafe {
            msg3(
                model,
                sel(c"compileWithQoS:options:error:"),
                ANE_QOS,
                empty_opts,
                &raw mut err_obj,
            )
        };
        if compile_ok == objc::NO {
            // SAFETY: `err_obj` is null or an autoreleased `NSError*`.
            let msg = unsafe { error_description(err_obj, "ANE compileWithQoS failed") };
            return Err(SiliconError::AneCompileFailed(msg));
        }

        let mut load_err: Id = core::ptr::null_mut();
        // SAFETY: `model` is compiled; `-loadWithQoS:options:error:` loads it onto ANE hardware.
        let load_ok: objc::Bool = unsafe {
            msg3(model, sel(c"loadWithQoS:options:error:"), ANE_QOS, empty_opts, &raw mut load_err)
        };
        if load_ok == objc::NO {
            // SAFETY: `load_err` is null or an autoreleased `NSError*`.
            let msg = unsafe { error_description(load_err, "ANE loadWithQoS failed") };
            return Err(SiliconError::AneLoadFailed(msg));
        }

        // Retain descriptor and model so they survive past the enclosing `AutoreleasePool`.
        // SAFETY: `desc` is a live Objective-C object from `+modelWithMILText:...`.
        let retained_desc = unsafe { retain(desc) };
        // SAFETY: `model` is a live Objective-C object from `+inMemoryModelWithDescriptor:`.
        let retained_model = unsafe { retain(model) };

        Ok(Self { model: retained_model, descriptor: retained_desc, hex_id })
    }

    /// Refuses cleanly on non-macOS hosts.
    #[cfg(not(target_os = "macos"))]
    pub fn compile_mil(_mil_source: &str) -> Result<Self, SiliconError> {
        Err(SiliconError::UnsupportedPlatform(ErrorMsg::from_str_trunc(
            "Apple Neural Engine compilation requires macOS",
        )))
    }

    /// Refuses cleanly on non-macOS hosts.
    #[cfg(not(target_os = "macos"))]
    pub fn compile_mil_with_weights(
        _mil_source: &str,
        _weight_blob: &[u8],
    ) -> Result<Self, SiliconError> {
        Err(SiliconError::UnsupportedPlatform(ErrorMsg::from_str_trunc(
            "Apple Neural Engine compilation requires macOS",
        )))
    }

    /// Returns the `_ANEInMemoryModel` hex identifier assigned by AppleNeuralEngine.
    #[inline]
    pub fn hex_id(&self) -> &str {
        self.hex_id.as_str()
    }

    /// Evaluates the loaded ANE program synchronously against the given `IOSurface` inputs and
    /// outputs.
    pub fn evaluate(
        &self,
        inputs: &[&IoSurfaceBuf],
        outputs: &[&mut IoSurfaceBuf],
    ) -> Result<AneEvalTiming, SiliconError> {
        self.evaluate_surfaces(inputs.iter().copied(), outputs.iter().map(|buf| &**buf))
    }

    /// Evaluates from borrowed surfaces. Callers hold exclusive borrows of output surfaces.
    #[cfg(target_os = "macos")]
    pub(crate) fn evaluate_surfaces<'a>(
        &self,
        inputs: impl ExactSizeIterator<Item = &'a IoSurfaceBuf>,
        outputs: impl ExactSizeIterator<Item = &'a IoSurfaceBuf>,
    ) -> Result<AneEvalTiming, SiliconError> {
        if inputs.len() == 0 || outputs.len() == 0 {
            return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
                "AneProgram::evaluate requires at least one input and one output IOSurface",
            )));
        }

        let _pool = AutoreleasePool::new();
        let surf_cls = cls(c"_ANEIOSurfaceObject");
        let req_cls = cls(c"_ANERequest");
        if surf_cls.is_null() || req_cls.is_null() {
            return Err(SiliconError::AneUnavailable(ErrorMsg::from_str_trunc(
                "ANE private classes _ANEIOSurfaceObject / _ANERequest not found",
            )));
        }

        let in_arr = ns_mutable_array();
        let in_idx = ns_mutable_array();
        let out_arr = ns_mutable_array();
        let out_idx = ns_mutable_array();
        if in_arr.is_null() || in_idx.is_null() || out_arr.is_null() || out_idx.is_null() {
            return Err(SiliconError::AneEvalFailed(ErrorMsg::from_str_trunc(
                "failed to allocate NSMutableArray for ANE request",
            )));
        }

        for (i, buf) in inputs.enumerate() {
            // SAFETY: `_ANEIOSurfaceObject` responds to `+objectWithIOSurface:` taking `IOSurfaceRef`.
            let obj: Id = unsafe { msg1(surf_cls, sel(c"objectWithIOSurface:"), buf.surface) };
            if obj.is_null() {
                return Err(SiliconError::IoSurfaceFailed(ErrorMsg::from_fmt(format_args!(
                    "_ANEIOSurfaceObject::objectWithIOSurface: returned nil for input {i}"
                ))));
            }
            // SAFETY: `in_arr` is a valid `NSMutableArray` and `obj` is non-null.
            unsafe { array_add_object(in_arr, obj) };
            let idx_num = ns_number_usize(i);
            require_objects(&[idx_num], SiliconError::AneEvalFailed, "nil ANE input index")?;
            // SAFETY: `in_idx` is a valid `NSMutableArray` and `idx_num` is an `NSNumber*`.
            unsafe { array_add_object(in_idx, idx_num) };
        }

        for (i, buf) in outputs.enumerate() {
            // SAFETY: `_ANEIOSurfaceObject` responds to `+objectWithIOSurface:` taking `IOSurfaceRef`.
            let obj: Id = unsafe { msg1(surf_cls, sel(c"objectWithIOSurface:"), buf.surface) };
            if obj.is_null() {
                return Err(SiliconError::IoSurfaceFailed(ErrorMsg::from_fmt(format_args!(
                    "_ANEIOSurfaceObject::objectWithIOSurface: returned nil for output {i}"
                ))));
            }
            // SAFETY: `out_arr` is a valid `NSMutableArray` and `obj` is non-null.
            unsafe { array_add_object(out_arr, obj) };
            let idx_num = ns_number_usize(i);
            require_objects(&[idx_num], SiliconError::AneEvalFailed, "nil ANE output index")?;
            // SAFETY: `out_idx` is a valid `NSMutableArray` and `idx_num` is an `NSNumber*`.
            unsafe { array_add_object(out_idx, idx_num) };
        }

        let proc_idx = ns_number_i32(0);
        require_objects(&[proc_idx], SiliconError::AneEvalFailed, "nil ANE procedure index")?;
        // SAFETY: the checked class factory takes four live NSArray objects, two optional
        // object pointers (nil), and an NSNumber procedure index. It returns a +0 request.
        let req: Id = unsafe {
            msg7(
                req_cls,
                sel(c"requestWithInputs:inputIndices:outputs:outputIndices:weightsBuffer:perfStats:procedureIndex:"),
                in_arr,
                in_idx,
                out_arr,
                out_idx,
                core::ptr::null_mut::<c_void>(),
                core::ptr::null_mut::<c_void>(),
                proc_idx,
            )
        };
        if req.is_null() {
            return Err(SiliconError::AneEvalFailed(ErrorMsg::from_str_trunc(
                "_ANERequest::requestWithInputs:... returned nil",
            )));
        }

        let empty_opts = ns_empty_dict();
        require_objects(&[empty_opts], SiliconError::AneEvalFailed, "nil ANE evaluate options")?;
        let mut err_obj: Id = core::ptr::null_mut();
        let start_ns = objc::monotonic_ns();
        // SAFETY: the loaded model takes a u32 QoS, live options and request, and writable
        // NSError**. The caller holds the surfaces through the synchronous BOOL return.
        let eval_ok: objc::Bool = unsafe {
            msg4(
                self.model,
                sel(c"evaluateWithQoS:options:request:error:"),
                ANE_QOS,
                empty_opts,
                req,
                &raw mut err_obj,
            )
        };
        let elapsed_ns = objc::monotonic_ns().saturating_sub(start_ns);
        if eval_ok == objc::NO {
            // SAFETY: `err_obj` is null or an autoreleased `NSError*`.
            let msg = unsafe { error_description(err_obj, "ANE evaluateWithQoS failed") };
            return Err(SiliconError::AneEvalFailed(msg));
        }

        Ok(AneEvalTiming { elapsed_ns })
    }

    #[cfg(not(target_os = "macos"))]
    pub(crate) fn evaluate_surfaces<'a>(
        &self,
        _inputs: impl ExactSizeIterator<Item = &'a IoSurfaceBuf>,
        _outputs: impl ExactSizeIterator<Item = &'a IoSurfaceBuf>,
    ) -> Result<AneEvalTiming, SiliconError> {
        Err(SiliconError::UnsupportedPlatform(ErrorMsg::from_str_trunc(
            "Apple Neural Engine evaluation requires macOS",
        )))
    }
}

#[cfg(target_os = "macos")]
impl Drop for AneProgram {
    fn drop(&mut self) {
        let _pool = AutoreleasePool::new();
        let mut err_obj: Id = core::ptr::null_mut();
        // SAFETY: the retained model takes QoS and a writable NSError** before release.
        let _ok: objc::Bool = unsafe {
            msg2(self.model, sel(c"unloadWithQoS:error:"), ANE_QOS, &raw mut err_obj)
        };
        // SAFETY: `self.model` was retained (+1) in `compile_mil`.
        unsafe { release(self.model) };
        // SAFETY: `self.descriptor` was retained (+1) in `compile_mil`.
        unsafe { release(self.descriptor) };
    }
}

#[cfg(all(test, target_os = "macos"))]
mod tests {
    use super::*;

    #[test]
    fn staging_path_preserves_long_directory_and_rejects_overflow() -> Result<(), SiliconError> {
        let mut bytes = [b'a'; 1024];
        bytes[0] = b'/';
        bytes[600] = 0;
        let path_error = |err| SiliconError::AneIoFailed(ErrorMsg::from_fmt(format_args!("{err}")));
        let tmp = CStr::from_bytes_with_nul(&bytes[..601]).map_err(path_error)?;
        let dir = PathBuf1024::staging_dir(tmp, "fe")?;
        assert_eq!(&dir.buf[..600], &bytes[..600]);
        assert_eq!(&dir.buf[600..=dir.len], b"/fe\0");
        assert!(PathBuf1024::staging_dir(tmp, "../other").is_err());
        bytes[600] = b'a';
        bytes[1023] = 0;
        let full = CStr::from_bytes_with_nul(&bytes).map_err(path_error)?;
        assert!(PathBuf1024::staging_dir(full, "fe").is_err());
        Ok(())
    }

    #[test]
    fn nil_collection_member_fails_the_request() {
        let _pool = AutoreleasePool::new();
        let index = ns_number_usize(0);
        assert!(require_objects(&[index], SiliconError::AneEvalFailed, "index").is_ok());
        assert!(matches!(
            require_objects(&[index, core::ptr::null_mut()], SiliconError::AneEvalFailed, "index"),
            Err(SiliconError::AneEvalFailed(msg)) if msg.as_str() == "index"
        ));
    }

    #[test]
    fn malformed_fp16_blob_rejected_before_device_query() -> Result<(), SiliconError> {
        let mut blob = [0u8; ANE_WEIGHT_BLOB_HEADER_BYTES + 4];
        blob[..ANE_WEIGHT_BLOB_HEADER_BYTES].copy_from_slice(&build_fp16_weight_blob_header(4)?);
        for len in [0, 128, 129, 130] {
            assert!(matches!(
                AneProgram::compile_mil_with_weights("model", &blob[..len]),
                Err(SiliconError::InvalidArgument(_))
            ));
        }
        blob[80] = 0;
        assert!(matches!(
            AneProgram::compile_mil_with_weights("model", &blob),
            Err(SiliconError::InvalidArgument(_))
        ));
        Ok(())
    }
}
