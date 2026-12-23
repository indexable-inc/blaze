//! Native VideoToolbox compression calls. Create results transfer ownership, Get results
//! borrow their source. All CoreFoundation values built here are immutable.
#![no_std]
#![cfg(target_os = "macos")]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::trust(unsafe, reason = "macOS VideoToolbox, CoreMedia, CoreVideo and CoreFoundation ABI")]

use core::{ffi::c_void, ptr::{NonNull, null}};

#[repr(C)]
pub struct Value { _opaque: [u8; 0] }
#[repr(C)]
pub struct CMSampleBuffer { _opaque: [u8; 0] }
#[repr(C)]
pub struct Block { _opaque: [u8; 0] }
#[repr(C)]
pub struct Format { _opaque: [u8; 0] }
#[repr(C)]
pub struct VTCompressionSession { _opaque: [u8; 0] }
#[repr(C)]
pub struct CVPixelBuffer { _opaque: [u8; 0] }
#[repr(C)]
pub struct CVPixelBufferPool { _opaque: [u8; 0] }

/// One +1 reference to an object released by CFRelease.
pub struct Owned<T>(NonNull<T>);

impl<T> Owned<T> {
    /// # Safety
    /// The caller transfers a live +1 CF reference of type T.
    pub unsafe fn take(ptr: NonNull<T>) -> Self {
        Self(ptr)
    }

    /// # Safety
    /// The pointer must be a live CF reference of type T.
    pub unsafe fn retain(ptr: NonNull<T>) -> Self {
        // SAFETY: the caller lends a live reference for this call.
        unsafe { CFRetain(ptr.as_ptr().cast()) };
        Self(ptr)
    }
}

impl<T> core::ops::Deref for Owned<T> {
    type Target = T;
    fn deref(&self) -> &T {
        // SAFETY: the +1 reference lives at least as long as this borrow.
        unsafe { self.0.as_ref() }
    }
}

impl<T> Drop for Owned<T> {
    fn drop(&mut self) {
        // SAFETY: consumes our +1 reference once.
        unsafe { CFRelease(self.0.as_ptr().cast()) };
    }
}

#[link(name = "CoreFoundation", kind = "framework")]
unsafe extern "C" {
    fn CFRetain(value: *const c_void) -> *const c_void;
    fn CFRelease(value: *const c_void);
    static kCFTypeDictionaryKeyCallBacks: u8;
    static kCFTypeDictionaryValueCallBacks: u8;
    pub static kCFBooleanTrue: &'static Value;
    pub static kCFBooleanFalse: &'static Value;
    fn CFNumberCreate(alloc: *const c_void, kind: isize, bytes: *const c_void) -> *mut Value;
    fn CFDataCreate(alloc: *const c_void, bytes: *const u8, count: isize) -> *mut Value;
    fn CFStringCreateWithCString(alloc: *const c_void, text: *const core::ffi::c_char, encoding: u32) -> *mut Value;
    fn CFDictionaryCreate(alloc: *const c_void, keys: *const &Value, values: *const &Value,
        count: isize, key_callbacks: *const u8, value_callbacks: *const u8) -> *mut Value;
    fn CFGetTypeID(value: &Value) -> usize;
    fn CFDictionaryGetTypeID() -> usize;
    fn CFDataGetTypeID() -> usize;
    fn CFDictionaryGetValue<'a>(dict: &'a Value, key: &Value) -> Option<&'a Value>;
    fn CFArrayGetCount(array: &Value) -> isize;
    fn CFArrayGetValueAtIndex(array: &Value, index: isize) -> Option<&Value>;
    fn CFDataGetLength(data: &Value) -> isize;
    fn CFDataGetBytePtr(data: &Value) -> *const u8;
}

impl Value {
    pub fn integer(value: i32) -> Option<Owned<Self>> {
        // SAFETY: type 3 is kCFNumberSInt32Type. Create copies the scalar and returns +1.
        NonNull::new(unsafe { CFNumberCreate(null(), 3, (&raw const value).cast()) }).map(Owned)
    }

    pub fn real(value: f64) -> Option<Owned<Self>> {
        // SAFETY: type 6 is kCFNumberFloat64Type. Create copies the scalar and returns +1.
        NonNull::new(unsafe { CFNumberCreate(null(), 6, (&raw const value).cast()) }).map(Owned)
    }

    pub fn data(bytes: &[u8]) -> Option<Owned<Self>> {
        let count = isize::try_from(bytes.len()).ok()?;
        // SAFETY: Create copies count bytes from the slice and returns +1.
        NonNull::new(unsafe { CFDataCreate(null(), bytes.as_ptr(), count) }).map(Owned)
    }

    pub fn dictionary<const N: usize>(keys: [&Self; N], values: [&Self; N]) -> Option<Owned<Self>> {
        let count = isize::try_from(N).ok()?;
        // SAFETY: both arrays have count CF objects. The callbacks retain them for the
        // lifetime of the +1 dictionary. Only the addresses of the callback tables are used.
        NonNull::new(unsafe {
            CFDictionaryCreate(null(), keys.as_ptr(), values.as_ptr(), count,
                &raw const kCFTypeDictionaryKeyCallBacks, &raw const kCFTypeDictionaryValueCallBacks)
        }).map(Owned)
    }

    fn lookup(&self, key: &Value) -> Option<&Value> {
        // SAFETY: check the type before lookup. Our dictionaries and CoreMedia's
        // attachments and extension dictionaries contain only CF objects.
        unsafe {
            if CFGetTypeID(self) != CFDictionaryGetTypeID() { return None; }
            CFDictionaryGetValue(self, key)
        }
    }

    fn bytes(&self) -> Option<&[u8]> {
        // SAFETY: checked CFData, immutable for the borrow. A zero-length CFData
        // may have a null byte pointer.
        unsafe {
            if CFGetTypeID(self) != CFDataGetTypeID() { return None; }
            let len = usize::try_from(CFDataGetLength(self)).ok()?;
            if len == 0 { return Some(&[]); }
            let start = CFDataGetBytePtr(self);
            if start.is_null() { return None; }
            Some(core::slice::from_raw_parts(start, len))
        }
    }
}

// CMTimeMake and the sample timestamp getters return these 24 bytes by value.
#[repr(C)]
#[derive(Clone, Copy)]
pub struct CMTime {
    pub value: i64,
    pub timescale: i32,
    pub flags: u32,
    pub epoch: i64,
}

pub const HEVC: u32 = u32::from_be_bytes(*b"hvc1");
pub const NV12: u32 = u32::from_be_bytes(*b"420v");
pub const P010: u32 = u32::from_be_bytes(*b"x420");
pub const VALID: u32 = 1;
pub const FRAME_DROPPED: u32 = 2;
pub const PROPAGATE: u32 = 1;

#[link(name = "CoreMedia", kind = "framework")]
unsafe extern "C" {
    pub static kCMFormatDescriptionExtension_SampleDescriptionExtensionAtoms: &'static Value;
    pub static kCMSampleAttachmentKey_NotSync: &'static Value;
    pub static kCMTimeInvalid: CMTime;
    pub fn CMTimeMake(value: i64, scale: i32) -> CMTime;
    pub fn CMSampleBufferGetPresentationTimeStamp(sample: &CMSampleBuffer) -> CMTime;
    pub fn CMSampleBufferGetDecodeTimeStamp(sample: &CMSampleBuffer) -> CMTime;
    pub fn CMSampleBufferGetDuration(sample: &CMSampleBuffer) -> CMTime;
    pub fn CMSampleBufferGetDataBuffer(sample: &CMSampleBuffer) -> Option<&Block>;
    pub fn CMBlockBufferGetDataLength(block: &Block) -> usize;
    pub fn CMBlockBufferCopyDataBytes(block: &Block, offset: usize, len: usize, dest: *mut c_void) -> i32;
    fn CMSampleBufferGetSampleAttachmentsArray(sample: &CMSampleBuffer, create: u8) -> Option<&Value>;
    fn CMSampleBufferGetFormatDescription(sample: &CMSampleBuffer) -> Option<&Format>;
    fn CMFormatDescriptionGetExtension<'a>(format: &'a Format, key: &Value) -> Option<&'a Value>;
}

impl CMSampleBuffer {
    pub fn is_sync(&self) -> bool {
        // SAFETY: a finished sample's attachments are an immutable array of dictionaries.
        // kCFBooleanTrue is the singleton representing a true NotSync flag.
        unsafe {
            let Some(array) = CMSampleBufferGetSampleAttachmentsArray(self, 0) else { return true };
            if CFArrayGetCount(array) <= 0 { return true; }
            let flag = CFArrayGetValueAtIndex(array, 0).and_then(|d| d.lookup(kCMSampleAttachmentKey_NotSync));
            !flag.is_some_and(|value| core::ptr::eq(value, kCFBooleanTrue))
        }
    }

    pub fn format(&self) -> Option<&Format> {
        // SAFETY: the sample owns the description.
        unsafe { CMSampleBufferGetFormatDescription(self) }
    }
}

impl Format {
    pub fn atom(&self, name: &core::ffi::CStr) -> Option<&[u8]> {
        // SAFETY: the format owns its extension values. The UTF-8 key is copied
        // from a terminated string and released after lookup.
        unsafe {
            let atoms = CMFormatDescriptionGetExtension(self, kCMFormatDescriptionExtension_SampleDescriptionExtensionAtoms)?;
            let key = Owned(NonNull::new(CFStringCreateWithCString(null(), name.as_ptr(), 0x0800_0100))?);
            atoms.lookup(&key)?.bytes()
        }
    }
}

#[link(name = "CoreVideo", kind = "framework")]
unsafe extern "C" {
    pub static kCVImageBufferChromaLocationBottomFieldKey: &'static Value;
    pub static kCVImageBufferChromaLocationTopFieldKey: &'static Value;
    pub static kCVImageBufferChromaLocation_Left: &'static Value;
    pub static kCVImageBufferColorPrimariesKey: &'static Value;
    pub static kCVImageBufferColorPrimaries_ITU_R_2020: &'static Value;
    pub static kCVImageBufferColorPrimaries_ITU_R_709_2: &'static Value;
    pub static kCVImageBufferColorPrimaries_P3_D65: &'static Value;
    pub static kCVImageBufferTransferFunctionKey: &'static Value;
    pub static kCVImageBufferTransferFunction_ITU_R_2100_HLG: &'static Value;
    pub static kCVImageBufferTransferFunction_ITU_R_709_2: &'static Value;
    pub static kCVImageBufferTransferFunction_SMPTE_ST_2084_PQ: &'static Value;
    pub static kCVImageBufferYCbCrMatrixKey: &'static Value;
    pub static kCVImageBufferYCbCrMatrix_ITU_R_2020: &'static Value;
    pub static kCVImageBufferYCbCrMatrix_ITU_R_709_2: &'static Value;
    pub static kCVPixelBufferHeightKey: &'static Value;
    pub static kCVPixelBufferIOSurfacePropertiesKey: &'static Value;
    pub static kCVPixelBufferPixelFormatTypeKey: &'static Value;
    pub static kCVPixelBufferWidthKey: &'static Value;
    pub fn CVPixelBufferPoolCreatePixelBuffer(alloc: *const c_void, pool: &CVPixelBufferPool, out: *mut *mut CVPixelBuffer) -> i32;
    pub fn CVPixelBufferLockBaseAddress(buffer: &CVPixelBuffer, flags: u64) -> i32;
    pub fn CVPixelBufferUnlockBaseAddress(buffer: &CVPixelBuffer, flags: u64) -> i32;
    pub fn CVPixelBufferGetBaseAddressOfPlane(buffer: &CVPixelBuffer, plane: usize) -> *mut c_void;
    pub fn CVPixelBufferGetBytesPerRowOfPlane(buffer: &CVPixelBuffer, plane: usize) -> usize;
    pub fn CVPixelBufferGetHeightOfPlane(buffer: &CVPixelBuffer, plane: usize) -> usize;
    pub fn CVBufferSetAttachment(buffer: &CVPixelBuffer, key: &Value, value: &Value, mode: u32);
}

pub type Output = unsafe extern "C-unwind" fn(*mut c_void, *mut c_void, i32, u32, *mut CMSampleBuffer);

#[link(name = "VideoToolbox", kind = "framework")]
unsafe extern "C" {
    pub static kVTCompressionPropertyKey_AllowFrameReordering: &'static Value;
    pub static kVTCompressionPropertyKey_ColorPrimaries: &'static Value;
    pub static kVTCompressionPropertyKey_ContentLightLevelInfo: &'static Value;
    pub static kVTCompressionPropertyKey_ExpectedFrameRate: &'static Value;
    pub static kVTCompressionPropertyKey_HDRMetadataInsertionMode: &'static Value;
    pub static kVTCompressionPropertyKey_MasteringDisplayColorVolume: &'static Value;
    pub static kVTCompressionPropertyKey_MaxKeyFrameInterval: &'static Value;
    pub static kVTCompressionPropertyKey_PrioritizeEncodingSpeedOverQuality: &'static Value;
    pub static kVTCompressionPropertyKey_ProfileLevel: &'static Value;
    pub static kVTCompressionPropertyKey_Quality: &'static Value;
    pub static kVTCompressionPropertyKey_RealTime: &'static Value;
    pub static kVTCompressionPropertyKey_TransferFunction: &'static Value;
    pub static kVTCompressionPropertyKey_YCbCrMatrix: &'static Value;
    pub static kVTHDRMetadataInsertionMode_Auto: &'static Value;
    pub static kVTProfileLevel_HEVC_Main10_AutoLevel: &'static Value;
    pub static kVTProfileLevel_HEVC_Main_AutoLevel: &'static Value;
    pub static kVTVideoEncoderSpecification_RequireHardwareAcceleratedVideoEncoder: &'static Value;
    pub fn VTCompressionSessionCreate(alloc: *const c_void, width: i32, height: i32, codec: u32,
        spec: &Value, attrs: &Value, pixel_alloc: *const c_void, callback: Output,
        context: *mut c_void, out: *mut *mut VTCompressionSession) -> i32;
    pub fn VTCompressionSessionInvalidate(session: &VTCompressionSession);
    pub fn VTSessionSetProperty(session: &VTCompressionSession, key: &Value, value: &Value) -> i32;
    pub fn VTCompressionSessionPrepareToEncodeFrames(session: &VTCompressionSession) -> i32;
    pub fn VTCompressionSessionGetPixelBufferPool(session: &VTCompressionSession) -> *mut CVPixelBufferPool;
    pub fn VTCompressionSessionEncodeFrame(session: &VTCompressionSession, image: &CVPixelBuffer,
        pts: CMTime, duration: CMTime, properties: *const Value, context: *mut c_void, flags: *mut u32) -> i32;
    pub fn VTCompressionSessionCompleteFrames(session: &VTCompressionSession, time: CMTime) -> i32;
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dictionary_keeps_values_alive_and_checks_their_type() {
        // SAFETY: process-lifetime VideoToolbox string constants.
        let (key, other) = unsafe { (kVTCompressionPropertyKey_Quality, kVTCompressionPropertyKey_RealTime) };
        let dict = Value::dictionary([key], [&Value::data(b"abc").unwrap()]).unwrap();
        assert_eq!(dict.lookup(key).unwrap().bytes(), Some(&b"abc"[..]));
        assert!(dict.lookup(other).is_none());
        assert!(dict.bytes().is_none());
    }

    #[test]
    fn media_time_round_trip() {
        // SAFETY: positive timescale.
        let t = unsafe { CMTimeMake(-7, 600) };
        let (value, scale, flags, epoch) = (t.value, t.timescale, t.flags, t.epoch);
        assert_eq!((value, scale, flags, epoch), (-7, 600, VALID, 0));
    }
}
