//! Thin macOS Metal 4 compute driver with Aaltonen single-root-pointer (`gpuAddress`) dispatch.
//!
//! No silent CPU fallback: every unavailable device, MSL compilation error, pipeline creation
//! error, or GPU command-buffer fault returns a typed [`SiliconError`] carrying the exact
//! `NSError::localizedDescription`.
//!
//! Dispatch uses trusted Metal shaders. Any indirect GPU address a shader
//! follows must refer to a declared, resident resource for that command.
//! The driver tracks host exclusion for those resources, not arbitrary
//! addresses embedded in shader inputs.

#[cfg(target_os = "macos")]
use core::ffi::c_void;

#[cfg(any(target_os = "macos", test))]
use core::sync::atomic::AtomicU64;
use core::sync::atomic::{AtomicI32, AtomicU32, Ordering};

use blaze_core::lock::Lock;
use bstd::int::Int;
#[cfg(target_os = "macos")]
use bstd::safety::FiniteF64;
use bstd::safety::{Align, PublishedBool, SliceSafeExt};
use bstd::vec::FixedVec;

use crate::abi::{GpuAddr, Pod};
use crate::error::{ErrorMsg, SiliconError};
#[cfg(target_os = "macos")]
use crate::objc::{
    self, AutoreleasePool, Id, MtlSize, OwnedId, cls, copy_ns_string, error_description, msg0, msg1,
    msg2, msg3, msg4, ns_array_of_one, ns_file_url_from_path, ns_string_from_str, posix_file_size,
    posix_path_exists, release, sel,
};

/// `MTLResourceStorageModeShared` (`0 << 4`).
#[cfg(target_os = "macos")]
const MTL_RESOURCE_STORAGE_MODE_SHARED: usize = 0;

/// `MTLResourceUsageRead | MTLResourceUsageWrite` (`1 | 2`).
#[cfg(target_os = "macos")]
const MTL_RESOURCE_USAGE_READ_WRITE: usize = 1 | 2;

/// `MTLCommandBufferStatusCompleted`.
#[cfg(any(target_os = "macos", test))]
const MTL_COMMAND_BUFFER_STATUS_COMPLETED: usize = 4;

/// `MTLPipelineOptionFailOnBinaryArchiveMiss` from `<Metal/MTLDevice.h>`.
pub const MTL_PIPELINE_OPTION_FAIL_ON_BINARY_ARCHIVE_MISS: usize = 1 << 2;

#[cfg(any(target_os = "macos", test))]
pub(crate) const METAL_COMPUTE_BUFFER_SLOTS: usize = 31;

#[cfg(target_os = "macos")]
const METAL_INLINE_BYTES_LIMIT: usize = 4096;

/// `MTLTextureUsageShaderRead | MTLTextureUsageShaderWrite` (`0x0001 | 0x0002 = 3`) from `<Metal/MTLTexture.h>`.
#[cfg(target_os = "macos")]
const MTL_TEXTURE_USAGE_SHADER_READ_WRITE: usize = 1 | 2;

/// `MTLStorageModePrivate` (`2`) from `<Metal/MTLResource.h>`.
#[cfg(target_os = "macos")]
const MTL_STORAGE_MODE_PRIVATE: usize = 2;

/// Static capabilities queried from the live Metal GPU device.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct MetalDeviceInfo {
    pub name: ErrorMsg,
    pub has_unified_memory: bool,
    pub recommended_max_working_set_bytes: u64,
    pub max_threadgroup_memory_bytes: u64,
    pub max_threads_per_threadgroup: u64,
}

/// GPU and host wall-clock timing for one completed Metal compute dispatch.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct MetalDispatchTiming {
    pub gpu_elapsed_ns: u64,
    pub host_elapsed_ns: u64,
}

/// Cache lookup outcome, total pipeline load/compile time, and serialized AGX binary archive
/// size for [`MetalDevice::compile_msl_cached`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct MetalPipelineCacheStats {
    pub cache_hit: bool,
    pub compile_elapsed_ns: u64,
    pub archive_bytes: usize,
}

/// Metal Shading Language (`MTLLanguageVersion`) target for MSL compilation.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum MetalLanguageVersion {
    /// Let Metal pick the platform default language version.
    Default,
    /// Metal 2.4 (`(2 << 16) + 4`).
    V2_4,
    /// Metal 3.2 (`(3 << 16) + 2`).
    V3_2,
    /// Metal 4.0 (`4 << 16`, macOS 26+ — enables `<metal_tensor>` & `mpp::tensor_ops`).
    V4_0,
    /// Metal 4.1 (`(4 << 16) + 1`, macOS 27+ — Apple M5 Neural Accelerators).
    V4_1,
}

impl MetalLanguageVersion {
    /// Returns the `MTLLanguageVersion` raw `NSUInteger` value, or `None` for [`Self::Default`].
    #[inline]
    pub const fn raw_value(self) -> Option<usize> {
        match self {
            Self::Default => None,
            Self::V2_4 => Some((2 << 16) + 4),
            Self::V3_2 => Some((3 << 16) + 2),
            Self::V4_0 => Some(4 << 16),
            Self::V4_1 => Some((4 << 16) + 1),
        }
    }
}

/// Maximum byte capacity of the cache directory path stored inline in [`MetalPipelineCache`].
pub const PIPELINE_CACHE_DIR_CAP: usize = 256;

/// Deterministic `#![no_std]` 128-bit content mixer (dual keyed 64-bit lanes + SplitMix64
/// cross-lane avalanche) for content-addressed `MTLBinaryArchive` keys.
struct PipelineKeyHasher {
    lo: u64,
    hi: u64,
}

impl PipelineKeyHasher {
    #[inline]
    const fn new() -> Self {
        Self { lo: 0xCBF2_9CE4_8422_2325, hi: 0xAF63_DC4C_8601_EC8C }
    }

    #[inline]
    fn write_u64(&mut self, value: u64) {
        self.write_bytes(&value.to_le_bytes());
    }

    #[inline]
    fn write_bytes(&mut self, bytes: &[u8]) {
        const PRIME_LO: u64 = 0x0000_0100_0000_01B3;
        const PRIME_HI: u64 = 0x9E37_79B9_7F4A_7C15;
        for &b in bytes {
            self.lo ^= u64::from(b);
            self.lo = self.lo.wrapping_mul(PRIME_LO);
            self.hi ^= u64::from(b).wrapping_add(0x9E);
            self.hi = self.hi.rotate_left(13).wrapping_mul(PRIME_HI);
            self.lo ^= self.hi >> 31;
        }
    }

    #[inline]
    fn write_tagged_str(&mut self, tag: u8, s: &str) {
        self.write_bytes(&[tag]);
        self.write_u64(s.len().widen_to());
        self.write_bytes(s.as_bytes());
    }

    #[inline]
    fn finish_hex(self) -> [u8; 32] {
        let mut a = self.lo ^ self.hi.rotate_left(29);
        a = (a ^ (a >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        a = (a ^ (a >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        a ^= a >> 31;

        let mut b = self.hi ^ a.rotate_left(17);
        b = (b ^ (b >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        b = (b ^ (b >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        b ^= b >> 31;

        let mut out = [0u8; 32];
        let bytes = a.to_be_bytes().into_iter().chain(b.to_be_bytes());
        for (dst, digit) in out.iter_mut().zip(bytes.flat_map(|byte| [byte >> 4, byte & 15])) {
            *dst = if digit < 10 { b'0' + digit } else { b'a' + (digit - 10) };
        }
        out
    }
}

/// Zero-allocation `#![no_std]` content-addressed `MTLBinaryArchive` pipeline cache.
///
/// Keys every compiled Metal compute pipeline by a deterministic 128-bit digest over
/// `(msl_source, entry_name, language_version, gpu_device_name)` (Rule 21) and stores
/// precompiled Apple AGX machine code at `<cache_dir>/agx_<entry>_<hex>.metallib`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct MetalPipelineCache {
    dir_buf: [u8; PIPELINE_CACHE_DIR_CAP],
    version: MetalLanguageVersion,
}

impl MetalPipelineCache {
    /// Creates a content-addressed pipeline cache rooted at `cache_dir` for `version`.
    ///
    /// Rejects empty paths, interior NUL bytes, or paths exceeding [`PIPELINE_CACHE_DIR_CAP`].
    pub fn new(cache_dir: &str, version: MetalLanguageVersion) -> Result<Self, SiliconError> {
        let trimmed = cache_dir.trim_end_matches('/');
        let normalized = if !trimmed.is_empty() {
            trimmed
        } else if cache_dir.starts_with('/') {
            "/"
        } else {
            ""
        };
        if normalized.is_empty() {
            return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
                "MetalPipelineCache::new requires a non-empty cache_dir",
            )));
        }
        if normalized.as_bytes().contains(&0) {
            return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
                "MetalPipelineCache::new cache_dir must not contain NUL bytes",
            )));
        }
        let mut dir_buf = [0u8; PIPELINE_CACHE_DIR_CAP];
        let Some(dst) = dir_buf.get_mut(..normalized.len()) else {
            return Err(SiliconError::InvalidArgument(ErrorMsg::from_fmt(format_args!(
                "MetalPipelineCache::new cache_dir length {} exceeds max {PIPELINE_CACHE_DIR_CAP}",
                normalized.len()
            ))));
        };
        dst.copy_from_slice(normalized.as_bytes());
        Ok(Self { dir_buf, version })
    }

    /// Returns the normalized cache directory path stored in this cache handle.
    #[inline]
    pub fn cache_dir(&self) -> &str {
        core::str::from_utf8(&self.dir_buf).unwrap_or("").trim_end_matches('\0')
    }

    /// Returns the [`MetalLanguageVersion`] configured for this pipeline cache.
    #[inline]
    pub const fn language_version(&self) -> MetalLanguageVersion {
        self.version
    }

    /// Computes a deterministic 128-bit lowercase hexadecimal content key covering every input
    /// that affects compiled AGX pipeline code: MSL source text, entry function name, Metal
    /// language version, and GPU device name.
    pub fn content_hash_hex(
        msl_source: &str,
        entry_name: &str,
        version: MetalLanguageVersion,
        device_name: &str,
    ) -> [u8; 32] {
        let mut hasher = PipelineKeyHasher::new();
        hasher.write_bytes(b"blaze.silicon.agx.v1");
        hasher.write_tagged_str(1, msl_source);
        hasher.write_tagged_str(2, entry_name);
        let (ver_tag, ver_raw): (u8, u64) = match version {
            MetalLanguageVersion::Default => (0, 0),
            MetalLanguageVersion::V2_4 => (1, version.raw_value().unwrap_or(0).widen_to()),
            MetalLanguageVersion::V3_2 => (2, version.raw_value().unwrap_or(0).widen_to()),
            MetalLanguageVersion::V4_0 => (3, version.raw_value().unwrap_or(0).widen_to()),
            MetalLanguageVersion::V4_1 => (4, version.raw_value().unwrap_or(0).widen_to()),
        };
        hasher.write_bytes(&[3, ver_tag]);
        hasher.write_u64(ver_raw);
        hasher.write_tagged_str(4, device_name);
        hasher.finish_hex()
    }

    /// Formats `<cache_dir>/agx_<entry>_<hex>.metallib` into a fixed stack [`ErrorMsg`] buffer.
    pub fn archive_path(
        &self,
        msl_source: &str,
        entry_name: &str,
        device_name: &str,
    ) -> Result<ErrorMsg, SiliconError> {
        if msl_source.is_empty() || entry_name.is_empty() {
            return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
                "MetalPipelineCache::archive_path requires non-empty msl_source and entry_name",
            )));
        }
        let hash_hex = Self::content_hash_hex(msl_source, entry_name, self.version, device_name);
        let mut path = ErrorMsg::new();
        let dir = self.cache_dir();
        path.push_str(dir);
        if !dir.ends_with('/') {
            path.push_str("/");
        }
        path.push_str("agx_");
        let mut sanitized = [0u8; 64];
        for (dst, b) in sanitized.iter_mut().zip(entry_name.bytes()) {
            *dst = if b.is_ascii_alphanumeric() || b == b'_' || b == b'-' { b } else { b'_' };
        }
        if let Ok(entry_str) = core::str::from_utf8(&sanitized) {
            path.push_str(entry_str.trim_end_matches('\0'));
        }
        path.push_str("_");
        if let Ok(hex_str) = core::str::from_utf8(&hash_hex) {
            path.push_str(hex_str);
        }
        path.push_str(".metallib");
        Ok(path)
    }

    /// Compiles or loads `entry_name` from `msl_source` using its content-addressed
    /// `MTLBinaryArchive` path, returning both the compiled [`MetalKernel`] and cache telemetry.
    pub fn compile_with_stats(
        &self,
        metal: &MetalDevice,
        msl_source: &str,
        entry_name: &str,
    ) -> Result<(MetalKernel, MetalPipelineCacheStats), SiliconError> {
        if msl_source.is_empty() || entry_name.is_empty() {
            return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
                "MetalPipelineCache::compile requires non-empty msl_source and entry_name",
            )));
        }
        let info = metal.info();
        let archive_path = self.archive_path(msl_source, entry_name, info.name.as_str())?;
        #[cfg(target_os = "macos")]
        {
            objc::posix_ensure_dir(self.cache_dir()).map_err(SiliconError::MetalCompileFailed)?;
        }
        metal.compile_msl_cached_with_version(
            msl_source,
            entry_name,
            archive_path.as_str(),
            self.version,
        )
    }

    /// Compiles or loads `entry_name` from `msl_source` via the content-addressed
    /// `MTLBinaryArchive` cache for `metal`.
    pub fn compile(
        &self,
        metal: &MetalDevice,
        msl_source: &str,
        entry_name: &str,
    ) -> Result<MetalKernel, SiliconError> {
        self.compile_with_stats(metal, msl_source, entry_name).map(|(kernel, _)| kernel)
    }
}

#[cfg(target_os = "macos")]
impl MetalKernel {
    /// # Safety
    /// The three owned, non-nil objects must be the source MTLLibrary, its MTLFunction
    /// and the corresponding MTLComputePipelineState, respectively.
    // SAFETY: The caller supplies the matched +1 objects, all transferred to MetalKernel.
    unsafe fn from_pipeline(library: OwnedId, function: OwnedId, pipeline: OwnedId) -> Self {
        // SAFETY: The retained MTLComputePipelineState returns this limit as NSUInteger.
        let max_total_threads_per_tg: usize =
            unsafe { msg0(pipeline.0, sel(c"maxTotalThreadsPerThreadgroup")) };
        // SAFETY: The same live pipeline reports threadExecutionWidth as NSUInteger.
        let thread_exec_width: usize = unsafe { msg0(pipeline.0, sel(c"threadExecutionWidth")) };
        Self {
            library: library.into_raw(),
            function: function.into_raw(),
            pipeline: pipeline.into_raw(),
            max_total_threads_per_tg,
            thread_exec_width,
        }
    }
}

/// Owning handle to the system default Metal GPU device and its command queue.
pub struct MetalDevice {
    #[cfg(target_os = "macos")]
    device: Id,
    #[cfg(target_os = "macos")]
    queue: Id,
}

// SAFETY: Metal devices and command queues are thread-safe retained objects.
#[cfg(target_os = "macos")]
unsafe impl Send for MetalDevice {}

// SAFETY: Shared access to the device and queue only invokes thread-safe Metal methods.
#[cfg(target_os = "macos")]
unsafe impl Sync for MetalDevice {}

/// Pixel formats for offscreen GPU-private [`MetalTexture2d`] attachments (exact `<Metal/MTLPixelFormat.h>` values).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MetalTexFormat {
    /// `MTLPixelFormatRGBA16Float` (`115`) — 64-bit linear HDR color / G-buffer / temporal history.
    Rgba16Float,
    /// `MTLPixelFormatRGBA32Float` (`125`) — 128-bit full-precision HDR / reservoir accumulation.
    Rgba32Float,
    /// `MTLPixelFormatR32Float` (`55`) — 32-bit scalar linear depth / moments / variance.
    R32Float,
    /// `MTLPixelFormatRG16Float` (`65`) — 32-bit screen-space motion vectors / octahedral normals.
    Rg16Float,
    /// `MTLPixelFormatRGBA8Unorm` (`70`) — 32-bit normalized albedo / material masks.
    Rgba8Unorm,
}

impl MetalTexFormat {
    /// Returns the exact macOS `MTLPixelFormat` (`NSUInteger`) enum value.
    #[inline]
    pub const fn raw_pixel_format(self) -> usize {
        match self {
            Self::Rgba16Float => 115,
            Self::Rgba32Float => 125,
            Self::R32Float => 55,
            Self::Rg16Float => 65,
            Self::Rgba8Unorm => 70,
        }
    }
}

fn buffer_error(reason: &str) -> SiliconError {
    SiliconError::MetalBufferFailed(ErrorMsg::from_str_trunc(reason))
}

#[cfg(any(target_os = "macos", test))]
static NEXT_BUFFER_ID: AtomicU64 = AtomicU64::new(1);

#[cfg(any(target_os = "macos", test))]
fn next_buffer_id() -> Result<u64, SiliconError> {
    NEXT_BUFFER_ID.fetch_update(Ordering::Relaxed, Ordering::Relaxed, |n| n.checked_add(1))
        .map_err(|id| SiliconError::MetalBufferFailed(ErrorMsg::from_fmt(format_args!(
            "Metal buffer IDs exhausted at {id}"
        ))))
}

// MetalBuffer is Send but deliberately !Sync. Only its owner can start a host
// borrow or a submission. A different thread can *finish* a command, so it
// holds only IDs, never pointers into a movable (or already dropped) buffer.
#[cfg(any(target_os = "macos", test))]
pub(crate) const COMMAND_BUFFERS: usize = 128;
type AsyncLeaseTable = FixedVec<(u64, u32), 4096>;
#[blaze::lock_exception(tried = "claimed", why = "Overlapping submissions share buffer IDs and command completion may remove the final lease on another thread")]
static ASYNC_LEASES: Lock<AsyncLeaseTable> =
    Lock::unrecorded("blaze_silicon.async_buffers", FixedVec::new());
static ASYNC_INFLIGHT_TOTAL: AtomicU32 = AtomicU32::new(0);

/// Owns rollback until moved into a committed command. Each distinct buffer
/// contributes once per command, even across multiple passes.
#[cfg(any(target_os = "macos", test))]
pub(crate) struct AsyncLeases {
    ids: FixedVec<u64, COMMAND_BUFFERS>,
}

#[cfg(any(target_os = "macos", test))]
impl AsyncLeases {
    pub(crate) fn new() -> Self {
        Self { ids: FixedVec::new() }
    }

    pub(crate) fn bind(&mut self, buffer: &MetalBuffer) -> Result<(), SiliconError> {
        let id = buffer.buffer_id;
        if self.ids.as_slice().contains(&id) {
            return Ok(());
        }
        buffer.check_gpu_bind()?;
        let mut table = ASYNC_LEASES.lock();
        let total = ASYNC_INFLIGHT_TOTAL.load(Ordering::Relaxed).checked_add(1)
            .ok_or_else(|| buffer_error("Metal async lease count overflow"))?;
        self.ids.push(id).map_err(|full| SiliconError::MetalBufferFailed(
            ErrorMsg::from_fmt(format_args!("Metal command buffer leases: {full}")),
        ))?;
        if let Some(entry) = table.as_mut_slice().iter_mut().find(|entry| entry.0 == id) {
            // Each count is bounded by the aggregate checked above.
            entry.1 += 1;
        } else if let Err(full) = table.push((id, 1)) {
            // Roll back the just-appended ID before Drop can observe it.
            if self.ids.pop() != Some(id) {
                return Err(buffer_error("Metal async lease table full and rollback ID mismatch"));
            }
            return Err(SiliconError::MetalBufferFailed(ErrorMsg::from_fmt(format_args!(
                "Metal async lease table full at {} entries", full.cap
            ))));
        }
        ASYNC_INFLIGHT_TOTAL.store(total, Ordering::Release);
        Ok(())
    }
}

#[cfg(any(target_os = "macos", test))]
impl Drop for AsyncLeases {
    fn drop(&mut self) {
        if self.ids.is_empty() {
            return;
        }
        let mut table = ASYNC_LEASES.lock();
        let mut released = 0u32;
        for &id in self.ids.as_slice() {
            // Remove only a matching registration, under the same lock as bind.
            if let Some((index, entry)) = table.as_mut_slice().iter_mut().enumerate()
                .find(|(_, entry)| entry.0 == id)
            {
                if entry.1 == 1 {
                    table.remove_swap(index);
                } else {
                    entry.1 -= 1;
                }
                // At most COMMAND_BUFFERS distinct IDs per command.
                released += 1;
            }
        }
        ASYNC_INFLIGHT_TOTAL.fetch_sub(released, Ordering::Release);
    }
}

/// Kept on the submitting stack until the synchronous command finishes.
#[cfg(any(target_os = "macos", test))]
pub(crate) struct SyncLeases<'a> {
    buffers: FixedVec<&'a MetalBuffer, COMMAND_BUFFERS>,
}

#[cfg(any(target_os = "macos", test))]
impl<'a> SyncLeases<'a> {
    pub(crate) fn new() -> Self {
        Self { buffers: FixedVec::new() }
    }

    pub(crate) fn bind(&mut self, buffer: &'a MetalBuffer) -> Result<(), SiliconError> {
        if self.buffers.as_slice().iter().any(|b| b.buffer_id == buffer.buffer_id) {
            return Ok(());
        }
        buffer.check_gpu_bind()?;
        let next = buffer.sync_gpu_inflight.load(Ordering::Relaxed).checked_add(1)
            .ok_or_else(|| buffer_error("Metal synchronous lease count overflow"))?;
        self.buffers.push(buffer).map_err(|full| SiliconError::MetalBufferFailed(
            ErrorMsg::from_fmt(format_args!("Metal synchronous buffer leases: {full}")),
        ))?;
        buffer.sync_gpu_inflight.store(next, Ordering::Release);
        Ok(())
    }
}

#[cfg(any(target_os = "macos", test))]
impl Drop for SyncLeases<'_> {
    fn drop(&mut self) {
        for buffer in self.buffers.as_slice() {
            buffer.sync_gpu_inflight.fetch_sub(1, Ordering::Release);
        }
    }
}

/// Owning handle to a `StorageModeShared` Metal buffer with its 64-bit GPU virtual address.
pub struct MetalBuffer {
    buffer_id: u64,
    host_guards: AtomicI32,
    unscoped_host_read_latch: PublishedBool,
    sync_gpu_inflight: AtomicU32,
    #[cfg(all(test, not(target_os = "macos")))]
    test_mapping: core::cell::UnsafeCell<[u32; 2]>,
    #[cfg(target_os = "macos")]
    raw: Id,
    #[cfg(target_os = "macos")]
    contents_ptr: *mut u8,
    #[cfg(target_os = "macos")]
    gpu_addr: u64,
    len_bytes: usize,
}

// SAFETY: Moving transfers the retained mapping and its inline access state.
// Outstanding GPU commands retain their resources and track only unique IDs.
// The raw fields prevent Sync, serializing all new borrows and bindings.
#[cfg(target_os = "macos")]
unsafe impl Send for MetalBuffer {}

/// Type-safe owning handle to a `StorageModeShared` Metal buffer storing `len` elements of `T`.
pub struct MetalBuf<T: Pod> {
    inner: MetalBuffer,
    len: usize,
    _ty: core::marker::PhantomData<T>,
}

/// Owning handle to a GPU-private (`MTLStorageModePrivate`) offscreen 2D Metal texture usable
/// for both `shader_read` and `shader_write` across multi-pass compute pipelines with zero host copies.
pub struct MetalTexture2d {
    #[cfg(target_os = "macos")]
    raw: Id,
    width: u32,
    height: u32,
    format: MetalTexFormat,
}

/// Owning handle to a compiled Metal compute library, entry function, and pipeline state.
pub struct MetalKernel {
    #[cfg(target_os = "macos")]
    library: Id,
    #[cfg(target_os = "macos")]
    function: Id,
    #[cfg(target_os = "macos")]
    pipeline: Id,
    max_total_threads_per_tg: usize,
    thread_exec_width: usize,
}

// SAFETY: The retained Metal library, function, and pipeline can be transferred across threads.
#[cfg(target_os = "macos")]
unsafe impl Send for MetalKernel {}

/// A shared Metal buffer bound at a specific MSL buffer index.
pub struct MetalSlotBinding<'a> {
    pub slot: usize,
    pub buffer: &'a MetalBuffer,
}

/// Uniform bytes copied into a Metal compute encoder at a specific MSL buffer index.
pub struct MetalUniformBinding<'a> {
    pub slot: usize,
    pub bytes: &'a [u8],
}

/// A committed Metal command buffer that waits for execution before releasing its resources.
#[must_use]
pub(crate) struct MetalInFlightCmd {
    #[cfg(target_os = "macos")]
    command: Option<OwnedId>,
    #[cfg(target_os = "macos")]
    leases: core::cell::Cell<Option<AsyncLeases>>,
    #[cfg(target_os = "macos")]
    host_start_ns: u64,
    #[cfg(not(target_os = "macos"))]
    _unsupported: core::convert::Infallible,
}

// SAFETY: The committed, retained command buffer can be waited on and released on any thread.
#[cfg(target_os = "macos")]
unsafe impl Send for MetalInFlightCmd {}

#[cfg(target_os = "macos")]
enum ComputeBinding<'a> {
    Root { root: &'a MetalBuffer, resident: &'a [&'a MetalBuffer] },
    Buffers(&'a [&'a MetalBuffer]),
    Indexed {
        buffers: &'a [MetalSlotBinding<'a>],
        uniform: Option<MetalUniformBinding<'a>>,
    },
}

impl MetalDevice {
    /// Opens the system default Metal GPU device and creates its command queue.
    #[cfg(target_os = "macos")]
    #[inline]
    pub(crate) fn raw_device(&self) -> Id {
        self.device
    }

    #[cfg(target_os = "macos")]
    #[inline]
    pub(crate) fn raw_queue(&self) -> Id {
        self.queue
    }

    /// Opens the system default Metal GPU device and creates its command queue.
    #[cfg(target_os = "macos")]
    pub fn system_default() -> Result<Self, SiliconError> {
        let _pool = AutoreleasePool::new();
        // SAFETY: `MTLCreateSystemDefaultDevice` takes no arguments and returns an owned (+1)
        // `id<MTLDevice>` or null if no Metal GPU is available.
        let device = OwnedId(unsafe { objc::MTLCreateSystemDefaultDevice() });
        if device.0.is_null() {
            return Err(SiliconError::MetalUnavailable(ErrorMsg::from_str_trunc(
                "MTLCreateSystemDefaultDevice returned nil",
            )));
        }
        // SAFETY: `device.0` is a valid live `id<MTLDevice>`; `-newCommandQueue` returns an owned
        // (+1) `id<MTLCommandQueue>` or null.
        let queue: Id = unsafe { msg0(device.0, sel(c"newCommandQueue")) };
        if queue.is_null() {
            return Err(SiliconError::MetalUnavailable(ErrorMsg::from_str_trunc(
                "MTLDevice::newCommandQueue returned nil",
            )));
        }
        Ok(Self { device: device.into_raw(), queue })
    }

    /// Refuses cleanly on non-macOS hosts (Rule 3: never silently fall back to CPU).
    #[cfg(not(target_os = "macos"))]
    pub fn system_default() -> Result<Self, SiliconError> {
        Err(SiliconError::UnsupportedPlatform(ErrorMsg::from_str_trunc(
            "Metal GPU driver requires macOS",
        )))
    }

    /// Queries static device properties (name, unified memory, working set, threadgroup limits).
    #[cfg(target_os = "macos")]
    pub fn info(&self) -> MetalDeviceInfo {
        let _pool = AutoreleasePool::new();
        let mut name = ErrorMsg::new();
        // SAFETY: `self.device` is a valid `id<MTLDevice>`; `-name` returns an autoreleased `NSString*`.
        let name_ns: Id = unsafe { msg0(self.device, sel(c"name")) };
        // SAFETY: `name_ns` is a valid `NSString*` (or null).
        unsafe { copy_ns_string(name_ns, &mut name) };

        // SAFETY: `-hasUnifiedMemory` returns `BOOL` on `id<MTLDevice>`.
        let unified: objc::Bool = unsafe { msg0(self.device, sel(c"hasUnifiedMemory")) };
        // SAFETY: `-recommendedMaxWorkingSetSize` returns `uint64_t` on `id<MTLDevice>`.
        let working_set: u64 = unsafe { msg0(self.device, sel(c"recommendedMaxWorkingSetSize")) };
        // SAFETY: `-maxThreadgroupMemoryLength` returns `NSUInteger` (`usize`) on `id<MTLDevice>`.
        let tg_mem: usize = unsafe { msg0(self.device, sel(c"maxThreadgroupMemoryLength")) };
        // SAFETY: `-maxThreadsPerThreadgroup` returns `MTLSize` as a 24-byte aggregate.
        let max_tg: MtlSize = unsafe { msg0(self.device, sel(c"maxThreadsPerThreadgroup")) };

        MetalDeviceInfo {
            name,
            has_unified_memory: unified != objc::NO,
            recommended_max_working_set_bytes: working_set,
            max_threadgroup_memory_bytes: tg_mem.widen_to(),
            max_threads_per_threadgroup: max_tg.width.widen_to(),
        }
    }

    /// Queries static device properties (unreachable on non-macOS since `Self` cannot be constructed).
    #[cfg(not(target_os = "macos"))]
    pub fn info(&self) -> MetalDeviceInfo {
        MetalDeviceInfo {
            name: ErrorMsg::new(),
            has_unified_memory: false,
            recommended_max_working_set_bytes: 0,
            max_threadgroup_memory_bytes: 0,
            max_threads_per_threadgroup: 0,
        }
    }

    #[cfg(target_os = "macos")]
    fn validate_shared_length(&self, len_bytes: usize) -> Result<(), SiliconError> {
        // SAFETY: The retained MTLDevice reports maxBufferLength as an NSUInteger.
        let device_limit: usize = unsafe { msg0(self.device, sel(c"maxBufferLength")) };
        let limit = device_limit.min(isize::MAX.unsigned_abs());
        if len_bytes == 0 || len_bytes > limit {
            return Err(SiliconError::InvalidArgument(ErrorMsg::from_fmt(format_args!(
                "shared Metal buffer length {len_bytes} is outside 1..={limit} bytes"
            ))));
        }
        Ok(())
    }

    /// Allocates a zero-initialized `MTLResourceStorageModeShared` buffer of `len_bytes` bytes.
    #[cfg(target_os = "macos")]
    pub fn new_buffer_shared(&self, len_bytes: usize) -> Result<MetalBuffer, SiliconError> {
        let _pool = AutoreleasePool::new();
        self.validate_shared_length(len_bytes)?;
        // SAFETY: `self.device` is a valid `id<MTLDevice>`; `-newBufferWithLength:options:`
        // returns an owned (+1) `id<MTLBuffer>` or null.
        let raw: Id = unsafe {
            msg2(
                self.device,
                sel(c"newBufferWithLength:options:"),
                len_bytes,
                MTL_RESOURCE_STORAGE_MODE_SHARED,
            )
        };
        // SAFETY: This transfers the fresh +1 shared allocation (or nil)
        // with the exact validated byte count used by newBufferWithLength.
        let buffer = unsafe { MetalBuffer::from_raw(raw, len_bytes) }?;
        // SAFETY: The fresh mapping is uniquely owned, non-null, and writable for len_bytes.
        // Initialize it before creating even a byte slice.
        unsafe { buffer.contents().write_bytes(0, len_bytes) };
        Ok(buffer)
    }

    /// Refuses cleanly on non-macOS hosts.
    #[cfg(not(target_os = "macos"))]
    pub fn new_buffer_shared(&self, _len_bytes: usize) -> Result<MetalBuffer, SiliconError> {
        Err(SiliconError::UnsupportedPlatform(ErrorMsg::from_str_trunc(
            "Metal buffer allocation requires macOS",
        )))
    }

    /// Allocates a `MTLResourceStorageModeShared` buffer initialized with `bytes`.
    #[cfg(target_os = "macos")]
    pub fn new_buffer_from_bytes(&self, bytes: &[u8]) -> Result<MetalBuffer, SiliconError> {
        let _pool = AutoreleasePool::new();
        self.validate_shared_length(bytes.len())?;
        // SAFETY: `bytes.as_ptr()` is valid for `bytes.len()` bytes; `-newBufferWithBytes:length:options:`
        // copies `bytes` into a new owned (+1) `id<MTLBuffer>`.
        let raw: Id = unsafe {
            msg3(
                self.device,
                sel(c"newBufferWithBytes:length:options:"),
                bytes.as_ptr().cast::<c_void>(),
                bytes.len(),
                MTL_RESOURCE_STORAGE_MODE_SHARED,
            )
        };
        // SAFETY: This transfers the fresh +1 shared allocation (or nil)
        // of the validated length copied by newBufferWithBytes.
        unsafe { MetalBuffer::from_raw(raw, bytes.len()) }
    }

    /// Refuses cleanly on non-macOS hosts.
    #[cfg(not(target_os = "macos"))]
    pub fn new_buffer_from_bytes(&self, _bytes: &[u8]) -> Result<MetalBuffer, SiliconError> {
        Err(SiliconError::UnsupportedPlatform(ErrorMsg::from_str_trunc(
            "Metal buffer allocation requires macOS",
        )))
    }

    /// Allocates a zero-initialized typed `StorageModeShared` GPU buffer of `len` elements of `T`.
    pub fn new_typed_buffer<T: Pod>(&self, len: usize) -> Result<MetalBuf<T>, SiliconError> {
        let elem_size = core::mem::size_of::<T>();
        if elem_size == 0 {
            return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
                "new_typed_buffer does not support zero-sized types",
            )));
        }
        if len == 0 {
            return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
                "new_typed_buffer requires len > 0",
            )));
        }
        let byte_len = len.checked_mul(elem_size).ok_or_else(|| {
            SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
                "new_typed_buffer byte size overflow",
            ))
        })?;
        let inner = self.new_buffer_shared(byte_len)?;
        let align = core::mem::align_of::<T>();
        let ptr = inner.contents();
        if !Align::new(align).is_some_and(|a| a.is_aligned(ptr.addr())) {
            return Err(SiliconError::MetalBufferFailed(ErrorMsg::from_fmt(format_args!(
                "Metal buffer pointer {:p} is not aligned to {align}",
                ptr
            ))));
        }
        Ok(MetalBuf { inner, len, _ty: core::marker::PhantomData })
    }

    /// Allocates a typed `StorageModeShared` GPU buffer initialized with a copy of `data`.
    pub fn new_typed_buffer_from_slice<T: Pod>(
        &self,
        data: &[T],
    ) -> Result<MetalBuf<T>, SiliconError> {
        if data.is_empty() {
            return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
                "new_typed_buffer_from_slice requires non-empty slice",
            )));
        }
        let mut buf = self.new_typed_buffer::<T>(data.len())?;
        buf.try_as_mut_slice()?.try_copy_from(data).map_err(|len| {
            SiliconError::MetalBufferFailed(ErrorMsg::from_fmt(format_args!("Metal upload: {len}")))
        })?;
        Ok(buf)
    }

    /// Allocates a GPU-private (`MTLStorageModePrivate`) 2D offscreen texture with
    /// `MTLTextureUsageShaderRead | MTLTextureUsageShaderWrite` for zero-copy multi-pass compute
    /// G-buffers, motion vectors, temporal history ping-pong, and ReSTIR reservoirs.
    #[cfg(target_os = "macos")]
    pub fn new_texture_2d(
        &self,
        width: u32,
        height: u32,
        format: MetalTexFormat,
    ) -> Result<MetalTexture2d, SiliconError> {
        // A 2D texture on the Mac GPU families has at most 16K texels per axis.
        // Reject invalid descriptors before Metal validation can raise an exception.
        if !(1..=16_384).contains(&width) || !(1..=16_384).contains(&height) {
            return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
                "new_texture_2d requires both dimensions in 1..=16384",
            )));
        }
        let _pool = AutoreleasePool::new();
        let desc_cls = cls(c"MTLTextureDescriptor");
        if desc_cls.is_null() {
            return Err(SiliconError::MetalUnavailable(ErrorMsg::from_str_trunc(
                "MTLTextureDescriptor class unavailable",
            )));
        }
        // SAFETY: `+[MTLTextureDescriptor texture2DDescriptorWithPixelFormat:width:height:mipmapped:]`
        // takes `(MTLPixelFormat, NSUInteger, NSUInteger, BOOL)` and returns an autoreleased descriptor.
        let desc: Id = unsafe {
            msg4(
                desc_cls,
                sel(c"texture2DDescriptorWithPixelFormat:width:height:mipmapped:"),
                format.raw_pixel_format(),
                width.widen_to::<usize>(),
                height.widen_to::<usize>(),
                objc::NO,
            )
        };
        if desc.is_null() {
            return Err(SiliconError::MetalBufferFailed(ErrorMsg::from_fmt(format_args!(
                "MTLTextureDescriptor returned nil for {width}x{height} format={format:?}"
            ))));
        }
        // SAFETY: `desc` is a valid autoreleased `MTLTextureDescriptor*`; setting `usage` to
        // `MTLTextureUsageShaderRead | MTLTextureUsageShaderWrite`.
        unsafe { msg1::<usize, ()>(desc, sel(c"setUsage:"), MTL_TEXTURE_USAGE_SHADER_READ_WRITE) };
        // SAFETY: `desc` is a valid autoreleased `MTLTextureDescriptor*`; setting `storageMode` to
        // `MTLStorageModePrivate` so the texture resides purely in GPU-private tile/VRAM memory.
        unsafe { msg1::<usize, ()>(desc, sel(c"setStorageMode:"), MTL_STORAGE_MODE_PRIVATE) };
        // SAFETY: `self.device` is a valid `id<MTLDevice>`; `-newTextureWithDescriptor:` returns an
        // owned (+1) `id<MTLTexture>` or nil.
        let raw: Id = unsafe { msg1(self.device, sel(c"newTextureWithDescriptor:"), desc) };
        if raw.is_null() {
            return Err(SiliconError::MetalBufferFailed(ErrorMsg::from_fmt(format_args!(
                "MTLDevice::newTextureWithDescriptor returned nil for {width}x{height} format={format:?}"
            ))));
        }
        Ok(MetalTexture2d { raw, width, height, format })
    }

    /// Refuses cleanly on non-macOS hosts.
    #[cfg(not(target_os = "macos"))]
    pub fn new_texture_2d(
        &self,
        _width: u32,
        _height: u32,
        _format: MetalTexFormat,
    ) -> Result<MetalTexture2d, SiliconError> {
        Err(SiliconError::UnsupportedPlatform(ErrorMsg::from_str_trunc(
            "Metal texture allocation requires macOS",
        )))
    }

    #[cfg(target_os = "macos")]
    fn compile_library_and_function(
        &self,
        msl_source: &str,
        entry_name: &str,
        version: MetalLanguageVersion,
    ) -> Result<(OwnedId, OwnedId), SiliconError> {
        let src_ns = ns_string_from_str(msl_source);
        if src_ns.is_null() {
            return Err(SiliconError::MetalCompileFailed(ErrorMsg::from_str_trunc(
                "failed to create NSString for MSL source",
            )));
        }

        let opts_cls = cls(c"MTLCompileOptions");
        let opts = if opts_cls.is_null() {
            OwnedId(core::ptr::null_mut())
        } else {
            // SAFETY: `MTLCompileOptions` responds to `+new` returning an owned (+1) instance.
            OwnedId(unsafe { msg0(opts_cls, sel(c"new")) })
        };

        if let Some(raw_ver) = version.raw_value() {
            if opts.0.is_null() {
                return Err(SiliconError::MetalCompileFailed(ErrorMsg::from_str_trunc(
                    "MTLCompileOptions unavailable to set requested Metal language version",
                )));
            }
            // SAFETY: `opts.0` is a valid `MTLCompileOptions*` and `raw_ver` is a valid
            // `MTLLanguageVersion` (`NSUInteger`) value for `-setLanguageVersion:`.
            unsafe { msg1::<usize, ()>(opts.0, sel(c"setLanguageVersion:"), raw_ver) };
        }

        let mut err_obj: Id = core::ptr::null_mut();
        // SAFETY: `self.device` is a valid `id<MTLDevice>`; `src_ns`, `opts.0`, and `&raw mut err_obj`
        // match `-newLibraryWithSource:options:error:` returning owned (+1) `id<MTLLibrary>` or null.
        let library_raw: Id = unsafe {
            msg3(
                self.device,
                sel(c"newLibraryWithSource:options:error:"),
                src_ns,
                opts.0,
                &raw mut err_obj,
            )
        };
        drop(opts);
        if library_raw.is_null() {
            // SAFETY: `err_obj` is either null or an autoreleased `NSError*` set by Metal.
            let msg = unsafe { error_description(err_obj, "MSL library compilation failed") };
            return Err(SiliconError::MetalCompileFailed(msg));
        }
        let library = OwnedId(library_raw);

        let entry_ns = ns_string_from_str(entry_name);
        if entry_ns.is_null() {
            return Err(SiliconError::MetalCompileFailed(ErrorMsg::from_str_trunc(
                "failed to create NSString for entry function name",
            )));
        }

        // SAFETY: `library.0` is a valid `id<MTLLibrary>`; `-newFunctionWithName:` returns an owned
        // (+1) `id<MTLFunction>` or null.
        let function_raw: Id = unsafe { msg1(library.0, sel(c"newFunctionWithName:"), entry_ns) };
        if function_raw.is_null() {
            return Err(SiliconError::MetalCompileFailed(ErrorMsg::from_fmt(format_args!(
                "MSL entry function '{entry_name}' not found in compiled library"
            ))));
        }
        let function = OwnedId(function_raw);
        Ok((library, function))
    }

    /// Compiles Metal Shading Language (`msl_source`) using [`MetalLanguageVersion::Default`]
    /// and builds a compute pipeline for `entry_name`.
    pub fn compile_msl(
        &self,
        msl_source: &str,
        entry_name: &str,
    ) -> Result<MetalKernel, SiliconError> {
        self.compile_msl_with_version(msl_source, entry_name, MetalLanguageVersion::Default)
    }

    /// Compiles Metal Shading Language (`msl_source`) with an explicit [`MetalLanguageVersion`]
    /// and builds a compute pipeline for `entry_name`.
    #[cfg(target_os = "macos")]
    pub fn compile_msl_with_version(
        &self,
        msl_source: &str,
        entry_name: &str,
        version: MetalLanguageVersion,
    ) -> Result<MetalKernel, SiliconError> {
        if msl_source.is_empty() || entry_name.is_empty() {
            return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
                "compile_msl requires non-empty msl_source and entry_name",
            )));
        }
        let _pool = AutoreleasePool::new();
        let (library, function) =
            self.compile_library_and_function(msl_source, entry_name, version)?;

        let mut pipe_err: Id = core::ptr::null_mut();
        // SAFETY: `self.device` and `function.0` are valid; `-newComputePipelineStateWithFunction:error:`
        // returns an owned (+1) `id<MTLComputePipelineState>` or null.
        let pipeline_raw: Id = unsafe {
            msg2(
                self.device,
                sel(c"newComputePipelineStateWithFunction:error:"),
                function.0,
                &raw mut pipe_err,
            )
        };
        if pipeline_raw.is_null() {
            // SAFETY: `pipe_err` is null or an autoreleased `NSError*`.
            let msg = unsafe { error_description(pipe_err, "compute pipeline creation failed") };
            return Err(SiliconError::MetalCompileFailed(msg));
        }
        let pipeline = OwnedId(pipeline_raw);

        // SAFETY: The checked +1 pipeline was created from this owned library's function.
        Ok(unsafe { MetalKernel::from_pipeline(library, function, pipeline) })
    }

    /// Refuses cleanly on non-macOS hosts.
    #[cfg(not(target_os = "macos"))]
    pub fn compile_msl_with_version(
        &self,
        _msl_source: &str,
        _entry_name: &str,
        _version: MetalLanguageVersion,
    ) -> Result<MetalKernel, SiliconError> {
        Err(SiliconError::UnsupportedPlatform(ErrorMsg::from_str_trunc(
            "Metal MSL compilation requires macOS",
        )))
    }

    /// Compiles or loads a compute pipeline using [`MetalLanguageVersion::Default`] backed by a
    /// persistent `MTLBinaryArchive` at `archive_path` so warm launches load precompiled Apple AGX
    /// machine code directly from disk.
    pub fn compile_msl_cached(
        &self,
        msl_source: &str,
        entry_name: &str,
        archive_path: &str,
    ) -> Result<(MetalKernel, MetalPipelineCacheStats), SiliconError> {
        self.compile_msl_cached_with_version(
            msl_source,
            entry_name,
            archive_path,
            MetalLanguageVersion::Default,
        )
    }

    /// Compiles or loads a compute pipeline with an explicit [`MetalLanguageVersion`] backed by a
    /// persistent `MTLBinaryArchive` at `archive_path` so warm launches load precompiled Apple AGX
    /// machine code directly from disk.
    #[cfg(target_os = "macos")]
    pub fn compile_msl_cached_with_version(
        &self,
        msl_source: &str,
        entry_name: &str,
        archive_path: &str,
        version: MetalLanguageVersion,
    ) -> Result<(MetalKernel, MetalPipelineCacheStats), SiliconError> {
        if msl_source.is_empty() || entry_name.is_empty() || archive_path.is_empty() {
            return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
                "compile_msl_cached requires non-empty msl_source, entry_name, and archive_path",
            )));
        }

        let start_ns = objc::monotonic_ns();
        let _pool = AutoreleasePool::new();

        let cache_hit = posix_path_exists(archive_path).map_err(SiliconError::InvalidArgument)?;

        let path_ns = ns_string_from_str(archive_path);
        if path_ns.is_null() {
            return Err(SiliconError::MetalCompileFailed(ErrorMsg::from_str_trunc(
                "failed to create NSString for archive_path",
            )));
        }
        // SAFETY: `path_ns` is a valid autoreleased `NSString*` in the active pool.
        let url = unsafe { ns_file_url_from_path(path_ns) };
        if url.is_null() {
            return Err(SiliconError::MetalCompileFailed(ErrorMsg::from_str_trunc(
                "failed to create NSURL for archive_path",
            )));
        }

        let archive_desc_cls = cls(c"MTLBinaryArchiveDescriptor");
        if archive_desc_cls.is_null() {
            return Err(SiliconError::MetalCompileFailed(ErrorMsg::from_str_trunc(
                "MTLBinaryArchiveDescriptor class unavailable",
            )));
        }
        // SAFETY: +new on the checked MTLBinaryArchiveDescriptor class returns +1 or nil.
        let archive_desc = OwnedId(unsafe { msg0(archive_desc_cls, sel(c"new")) });
        if archive_desc.0.is_null() {
            return Err(SiliconError::MetalCompileFailed(ErrorMsg::from_str_trunc(
                "MTLBinaryArchiveDescriptor::new returned nil",
            )));
        }

        if cache_hit {
            // SAFETY: `archive_desc.0` is a valid `MTLBinaryArchiveDescriptor*` and `url` is a valid `NSURL*`.
            unsafe { msg1::<Id, ()>(archive_desc.0, sel(c"setUrl:"), url) };
        }

        let mut archive_err: Id = core::ptr::null_mut();
        // SAFETY: `self.device` and `archive_desc.0` are valid; `-newBinaryArchiveWithDescriptor:error:`
        // returns an owned (+1) `id<MTLBinaryArchive>` or null.
        let archive_raw: Id = unsafe {
            msg2(
                self.device,
                sel(c"newBinaryArchiveWithDescriptor:error:"),
                archive_desc.0,
                &raw mut archive_err,
            )
        };
        drop(archive_desc);
        if archive_raw.is_null() {
            // SAFETY: `archive_err` is null or an autoreleased `NSError*`.
            let msg = unsafe {
                error_description(
                    archive_err,
                    "MTLDevice::newBinaryArchiveWithDescriptor:error: failed",
                )
            };
            return Err(SiliconError::MetalCompileFailed(msg));
        }
        let archive = OwnedId(archive_raw);

        let (library, function) =
            self.compile_library_and_function(msl_source, entry_name, version)?;

        let pipe_desc_cls = cls(c"MTLComputePipelineDescriptor");
        if pipe_desc_cls.is_null() {
            return Err(SiliconError::MetalCompileFailed(ErrorMsg::from_str_trunc(
                "MTLComputePipelineDescriptor class unavailable",
            )));
        }
        // SAFETY: +new on the checked MTLComputePipelineDescriptor class returns +1 or nil.
        let pipe_desc = OwnedId(unsafe { msg0(pipe_desc_cls, sel(c"new")) });
        if pipe_desc.0.is_null() {
            return Err(SiliconError::MetalCompileFailed(ErrorMsg::from_str_trunc(
                "MTLComputePipelineDescriptor::new returned nil",
            )));
        }

        // SAFETY: `pipe_desc.0` is a valid `MTLComputePipelineDescriptor*` and `function.0` is a valid `id<MTLFunction>`.
        unsafe { msg1::<Id, ()>(pipe_desc.0, sel(c"setComputeFunction:"), function.0) };

        if !cache_hit {
            let mut add_err: Id = core::ptr::null_mut();
            // SAFETY: `archive.0` is a valid `id<MTLBinaryArchive>` and `pipe_desc.0` is a valid
            // `MTLComputePipelineDescriptor*`; returns `BOOL`.
            let added: objc::Bool = unsafe {
                msg2(
                    archive.0,
                    sel(c"addComputePipelineFunctionsWithDescriptor:error:"),
                    pipe_desc.0,
                    &raw mut add_err,
                )
            };
            if added == objc::NO {
                // SAFETY: `add_err` is null or an autoreleased `NSError*`.
                let msg = unsafe {
                    error_description(
                        add_err,
                        "MTLBinaryArchive::addComputePipelineFunctionsWithDescriptor:error: failed",
                    )
                };
                return Err(SiliconError::MetalCompileFailed(msg));
            }

            let mut ser_err: Id = core::ptr::null_mut();
            // SAFETY: `archive.0` is a valid `id<MTLBinaryArchive>` and `url` is a valid `NSURL*`;
            // returns `BOOL`.
            let serialized: objc::Bool =
                unsafe { msg2(archive.0, sel(c"serializeToURL:error:"), url, &raw mut ser_err) };
            if serialized == objc::NO {
                // SAFETY: `ser_err` is null or an autoreleased `NSError*`.
                let msg = unsafe {
                    error_description(ser_err, "MTLBinaryArchive::serializeToURL:error: failed")
                };
                return Err(SiliconError::MetalCompileFailed(msg));
            }
        }

        // SAFETY: `archive.0` is a valid Objective-C object inside the active autorelease pool.
        let archives_arr = unsafe { ns_array_of_one(archive.0) };
        if archives_arr.is_null() {
            return Err(SiliconError::MetalCompileFailed(ErrorMsg::from_str_trunc(
                "failed to create NSArray for MTLBinaryArchive",
            )));
        }
        // SAFETY: `pipe_desc.0` is a valid `MTLComputePipelineDescriptor*` and `archives_arr` is a valid `NSArray*`.
        unsafe { msg1::<Id, ()>(pipe_desc.0, sel(c"setBinaryArchives:"), archives_arr) };

        let options = if cache_hit { MTL_PIPELINE_OPTION_FAIL_ON_BINARY_ARCHIVE_MISS } else { 0 };
        let mut pipe_err: Id = core::ptr::null_mut();
        // SAFETY: `self.device` and `pipe_desc.0` are valid; `options` is an MTLPipelineOption,
        // `reflection=nil`, and `&raw mut pipe_err` match `-newComputePipelineStateWithDescriptor:options:reflection:error:`.
        let pipeline_raw: Id = unsafe {
            msg4(
                self.device,
                sel(c"newComputePipelineStateWithDescriptor:options:reflection:error:"),
                pipe_desc.0,
                options,
                core::ptr::null_mut::<Id>(),
                &raw mut pipe_err,
            )
        };
        if pipeline_raw.is_null() {
            // SAFETY: `pipe_err` is null or an autoreleased `NSError*`.
            let msg = unsafe {
                error_description(
                    pipe_err,
                    "MTLDevice::newComputePipelineStateWithDescriptor:options:reflection:error: failed",
                )
            };
            return Err(SiliconError::MetalCompileFailed(msg));
        }
        let pipeline = OwnedId(pipeline_raw);

        let archive_bytes =
            posix_file_size(archive_path).map_err(SiliconError::MetalCompileFailed)?;

        // SAFETY: The checked +1 pipeline's descriptor used this owned library's function.
        let kernel = unsafe { MetalKernel::from_pipeline(library, function, pipeline) };

        drop(pipe_desc);
        drop(archive);

        let compile_elapsed_ns = objc::monotonic_ns().saturating_sub(start_ns);
        Ok((kernel, MetalPipelineCacheStats { cache_hit, compile_elapsed_ns, archive_bytes }))
    }

    /// Refuses cleanly on non-macOS hosts.
    #[cfg(not(target_os = "macos"))]
    pub fn compile_msl_cached_with_version(
        &self,
        _msl_source: &str,
        _entry_name: &str,
        _archive_path: &str,
        _version: MetalLanguageVersion,
    ) -> Result<(MetalKernel, MetalPipelineCacheStats), SiliconError> {
        Err(SiliconError::UnsupportedPlatform(ErrorMsg::from_str_trunc(
            "Metal binary archive pipeline caching requires macOS",
        )))
    }

    /// Dispatches a compute kernel using Aaltonen's single-root-pointer model:
    /// binds ONLY `root_buf` at `[[buffer(0)]]` and declares every buffer in `resident_buffers`
    /// resident with `MTLResourceUsageRead | MTLResourceUsageWrite` so 64-bit `device` GPU
    /// pointers stored inside `root_buf` resolve cleanly on Apple Silicon.
    #[cfg(target_os = "macos")]
    pub fn dispatch_root(
        &self,
        kernel: &MetalKernel,
        root_buf: &MetalBuffer,
        resident_buffers: &[&MetalBuffer],
        threadgroups: [usize; 3],
        threads_per_tg: [usize; 3],
    ) -> Result<MetalDispatchTiming, SiliconError> {
        let mut leases = SyncLeases::new();
        leases.bind(root_buf)?;
        for buffer in resident_buffers {
            leases.bind(buffer)?;
        }
        self.dispatch_internal(
            kernel,
            ComputeBinding::Root { root: root_buf, resident: resident_buffers },
            threadgroups,
            threads_per_tg,
        )
    }

    /// Refuses cleanly on non-macOS hosts.
    #[cfg(not(target_os = "macos"))]
    pub fn dispatch_root(
        &self,
        _kernel: &MetalKernel,
        _root_buf: &MetalBuffer,
        _resident_buffers: &[&MetalBuffer],
        _threadgroups: [usize; 3],
        _threads_per_tg: [usize; 3],
    ) -> Result<MetalDispatchTiming, SiliconError> {
        Err(SiliconError::UnsupportedPlatform(ErrorMsg::from_str_trunc(
            "Metal dispatch requires macOS",
        )))
    }

    /// Dispatches a compute kernel binding `buffers[i]` directly at `[[buffer(i)]]`.
    #[cfg(target_os = "macos")]
    pub fn dispatch_buffers(
        &self,
        kernel: &MetalKernel,
        buffers: &[&MetalBuffer],
        threadgroups: [usize; 3],
        threads_per_tg: [usize; 3],
    ) -> Result<MetalDispatchTiming, SiliconError> {
        validate_buffer_count(buffers.len())?;
        let mut leases = SyncLeases::new();
        for buffer in buffers {
            leases.bind(buffer)?;
        }
        self.dispatch_internal(kernel, ComputeBinding::Buffers(buffers), threadgroups, threads_per_tg)
    }

    /// Refuses cleanly on non-macOS hosts.
    #[cfg(not(target_os = "macos"))]
    pub fn dispatch_buffers(
        &self,
        _kernel: &MetalKernel,
        _buffers: &[&MetalBuffer],
        _threadgroups: [usize; 3],
        _threads_per_tg: [usize; 3],
    ) -> Result<MetalDispatchTiming, SiliconError> {
        Err(SiliconError::UnsupportedPlatform(ErrorMsg::from_str_trunc(
            "Metal dispatch requires macOS",
        )))
    }

    /// Commits a dispatch with explicit MSL buffer slots and an optional inline uniform.
    ///
    /// The command buffer retains the bound resources. CPU access to their shared
    /// contents must remain suspended until the returned command has finished.
    #[cfg(target_os = "macos")]
    pub(crate) fn submit_indexed(
        &self,
        kernel: &MetalKernel,
        buffers: &[MetalSlotBinding<'_>],
        uniform: Option<MetalUniformBinding<'_>>,
        threadgroups: [usize; 3],
        threads_per_tg: [usize; 3],
    ) -> Result<MetalInFlightCmd, SiliconError> {
        let mut occupied = [false; METAL_COMPUTE_BUFFER_SLOTS];
        for binding in buffers {
            let Some(slot) = occupied.get_mut(binding.slot) else {
                return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
                    "Metal buffer slot is outside 0..31",
                )));
            };
            if core::mem::replace(slot, true) {
                return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
                    "Metal buffer slot is bound more than once",
                )));
            }
        }
        if let Some(binding) = &uniform {
            if occupied.get(binding.slot) != Some(&false) {
                return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
                    "Metal uniform slot is occupied or outside 0..31",
                )));
            }
            if binding.bytes.is_empty() || binding.bytes.len() > METAL_INLINE_BYTES_LIMIT {
                return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
                    "Metal inline uniforms require 1 to 4096 bytes",
                )));
            }
        }
        self.submit_internal(
            kernel,
            ComputeBinding::Indexed { buffers, uniform },
            threadgroups,
            threads_per_tg,
        )
    }

    /// Refuses cleanly on non-macOS hosts.
    #[cfg(not(target_os = "macos"))]
    pub(crate) fn submit_indexed(
        &self,
        _kernel: &MetalKernel,
        _buffers: &[MetalSlotBinding<'_>],
        _uniform: Option<MetalUniformBinding<'_>>,
        _threadgroups: [usize; 3],
        _threads_per_tg: [usize; 3],
    ) -> Result<MetalInFlightCmd, SiliconError> {
        Err(SiliconError::UnsupportedPlatform(ErrorMsg::from_str_trunc(
            "Metal dispatch requires macOS",
        )))
    }

    #[cfg(target_os = "macos")]
    fn dispatch_internal(
        &self,
        kernel: &MetalKernel,
        binding: ComputeBinding<'_>,
        threadgroups: [usize; 3],
        threads_per_tg: [usize; 3],
    ) -> Result<MetalDispatchTiming, SiliconError> {
        self.submit_internal(kernel, binding, threadgroups, threads_per_tg)?.wait_and_finish()
    }

    #[cfg(target_os = "macos")]
    pub(crate) fn validate_pipeline_device(
        &self,
        kernel: &MetalKernel,
        threads_per_tg: [usize; 3],
    ) -> Result<(), SiliconError> {
        // SAFETY: The live device returns an MTLSize. The pipeline's total
        // thread limit alone does not constrain individual dimensions.
        let limit: MtlSize = unsafe { msg0(self.device, sel(c"maxThreadsPerThreadgroup")) };
        let [x, y, z] = threads_per_tg;
        if x > limit.width || y > limit.height || z > limit.depth {
            return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
                "Metal threadgroup exceeds a device axis limit",
            )));
        }
        // SAFETY: The live pipeline and each retained buffer expose their
        // owning MTLDevice. Metal requires the command queue's device for all.
        let pipeline_device: Id = unsafe { msg0(kernel.pipeline, sel(c"device")) };
        if pipeline_device != self.device {
            return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
                "Metal pipeline belongs to a different device",
            )));
        }
        Ok(())
    }

    #[cfg(target_os = "macos")]
    pub(crate) fn validate_buffer_device(&self, buffer: &MetalBuffer) -> Result<(), SiliconError> {
        // SAFETY: The borrowed buffer retains its MTLBuffer throughout this query.
        let owner: Id = unsafe { msg0(buffer.raw, sel(c"device")) };
        if owner != self.device {
            return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
                "Metal buffer belongs to a different device",
            )));
        }
        Ok(())
    }

    #[cfg(target_os = "macos")]
    fn submit_internal(
        &self,
        kernel: &MetalKernel,
        binding: ComputeBinding<'_>,
        threadgroups: [usize; 3],
        threads_per_tg: [usize; 3],
    ) -> Result<MetalInFlightCmd, SiliconError> {
        validate_dispatch(threadgroups, threads_per_tg, kernel.max_total_threads_per_tg)?;
        let _pool = AutoreleasePool::new();
        self.validate_pipeline_device(kernel, threads_per_tg)?;
        let mut leases = AsyncLeases::new();
        match &binding {
            ComputeBinding::Root { root, resident } => {
                self.validate_buffer_device(root)?;
                for buffer in *resident {
                    self.validate_buffer_device(buffer)?;
                }
            }
            ComputeBinding::Buffers(buffers) => {
                for buffer in *buffers {
                    self.validate_buffer_device(buffer)?;
                }
            }
            ComputeBinding::Indexed { buffers, .. } => {
                for binding in *buffers {
                    self.validate_buffer_device(binding.buffer)?;
                    leases.bind(binding.buffer)?;
                }
            }
        }

        let host_start_ns = objc::monotonic_ns();

        // SAFETY: `self.queue` is a valid `id<MTLCommandQueue>`; `-commandBuffer` returns an
        // autoreleased `id<MTLCommandBuffer>` or null.
        let cmd: Id = unsafe { msg0(self.queue, sel(c"commandBuffer")) };
        if cmd.is_null() {
            return Err(SiliconError::MetalExecutionFailed(ErrorMsg::from_str_trunc(
                "MTLCommandQueue::commandBuffer returned nil",
            )));
        }

        // SAFETY: `cmd` is a valid `id<MTLCommandBuffer>`; `-computeCommandEncoder` returns an
        // autoreleased `id<MTLComputeCommandEncoder>` or null.
        let enc: Id = unsafe { msg0(cmd, sel(c"computeCommandEncoder")) };
        if enc.is_null() {
            return Err(SiliconError::MetalExecutionFailed(ErrorMsg::from_str_trunc(
                "MTLCommandBuffer::computeCommandEncoder returned nil",
            )));
        }

        let encoder = objc::Encoder(enc);
        // SAFETY: `enc` and `kernel.pipeline` are valid Metal objects.
        unsafe { msg1::<Id, ()>(enc, sel(c"setComputePipelineState:"), kernel.pipeline) };

        match binding {
            ComputeBinding::Root { root, resident } => {
                // SAFETY: `enc` and `root.raw` are valid Metal objects; binds root at `buffer(0)`.
                unsafe {
                    msg3::<Id, usize, usize, ()>(
                        enc,
                        sel(c"setBuffer:offset:atIndex:"),
                        root.raw,
                        0usize,
                        0usize,
                    );
                }
                for buf in resident {
                    // SAFETY: `enc` and `buf.raw` are valid Metal objects; declares GPU residency
                    // for indirect 64-bit `device` pointers stored in `root`.
                    unsafe {
                        msg2::<Id, usize, ()>(
                            enc,
                            sel(c"useResource:usage:"),
                            buf.raw,
                            MTL_RESOURCE_USAGE_READ_WRITE,
                        );
                    }
                }
            }
            ComputeBinding::Buffers(buffers) => {
                for (idx, buf) in buffers.iter().enumerate() {
                    // SAFETY: `enc` and `buf.raw` are valid Metal objects; binds at `buffer(idx)`.
                    unsafe {
                        msg3::<Id, usize, usize, ()>(
                            enc,
                            sel(c"setBuffer:offset:atIndex:"),
                            buf.raw,
                            0usize,
                            idx,
                        );
                    }
                }
            }
            ComputeBinding::Indexed { buffers, uniform } => {
                for binding in buffers {
                    // SAFETY: The encoder and buffer are live, and the slot has been validated.
                    unsafe {
                        msg3::<Id, usize, usize, ()>(
                            enc,
                            sel(c"setBuffer:offset:atIndex:"),
                            binding.buffer.raw,
                            0,
                            binding.slot,
                        )
                    };
                }
                if let Some(binding) = uniform {
                    // SAFETY: Metal copies the live slice during this call; size and slot were checked.
                    unsafe {
                        msg3::<*const u8, usize, usize, ()>(
                            enc,
                            sel(c"setBytes:length:atIndex:"),
                            binding.bytes.as_ptr(),
                            binding.bytes.len(),
                            binding.slot,
                        )
                    };
                }
            }
        }

        let [width, height, depth] = threadgroups;
        let tg_grid = MtlSize { width, height, depth };
        let [width, height, depth] = threads_per_tg;
        let tg_size = MtlSize { width, height, depth };
        // SAFETY: `enc` is an active compute encoder; `tg_grid` and `tg_size` match `MTLSize` ABI.
        unsafe {
            msg2::<MtlSize, MtlSize, ()>(
                enc,
                sel(c"dispatchThreadgroups:threadsPerThreadgroup:"),
                tg_grid,
                tg_size,
            );
        }

        drop(encoder);
        // SAFETY: The command is live, encoding ended, and bindings have either
        // these indexed leases or stack leases through dispatch_internal's wait.
        Ok(unsafe { commit_command(cmd, host_start_ns, leases) })
    }
}

/// # Safety
/// `cmd` must be a live, uncommitted retaining MTLCommandBuffer with all
/// encoders ended. Cover every buffer with `leases` or stack leases held
/// through a synchronous wait before the returned command can escape.
#[cfg(target_os = "macos")]
// SAFETY: The caller supplies an ended, uncommitted command and covers each
// binding through completion. The returned owner retains the command and leases.
pub(crate) unsafe fn commit_command(
    cmd: Id,
    host_start_ns: u64,
    leases: AsyncLeases,
) -> MetalInFlightCmd {
    // SAFETY: Retain the live command before its autorelease pool drains.
    let command = OwnedId(unsafe { objc::retain(cmd) });
    // SAFETY: The caller has finished encoding this uncommitted command.
    unsafe { msg0::<()>(cmd, sel(c"commit")) };
    MetalInFlightCmd {
        command: Some(command),
        host_start_ns,
        leases: core::cell::Cell::new(Some(leases)),
    }
}

#[cfg(any(target_os = "macos", test))]
pub(crate) fn validate_buffer_count(count: usize) -> Result<(), SiliconError> {
    if count > METAL_COMPUTE_BUFFER_SLOTS {
        return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
            "Metal compute buffer indices must be in 0..31",
        )));
    }
    Ok(())
}

pub(crate) fn validate_dispatch(
    threadgroups: [usize; 3],
    threads_per_tg: [usize; 3],
    max: usize,
) -> Result<(), SiliconError> {
    let mut total = 1usize;
    for (axis, (groups, threads)) in threadgroups.into_iter().zip(threads_per_tg).enumerate() {
        let grid = groups.checked_mul(threads);
        // MSL exposes threads_per_grid as uint3 even though MTLSize uses NSUInteger.
        if !matches!(grid, Some(n) if n > 0 && u32::try_from(n).is_ok()) {
            return Err(SiliconError::InvalidArgument(ErrorMsg::from_fmt(format_args!(
                "Metal thread grid axis {axis} must fit a nonzero u32"
            ))));
        }
        total = total.checked_mul(threads).filter(|&n| n <= max).ok_or_else(|| {
            SiliconError::InvalidArgument(ErrorMsg::from_fmt(format_args!(
                "threads_per_tg {threads_per_tg:?} exceeds pipeline max ({max})"
            )))
        })?;
    }
    Ok(())
}

#[test]
fn metal_dispatch_rejects_out_of_range_bindings_and_grid_overflow() {
    assert!(validate_buffer_count(31).is_ok());
    assert!(validate_buffer_count(32).is_err());
    assert!(validate_dispatch([1; 3], [32, 32, 1], 1024).is_ok());
    assert!(validate_dispatch([1; 3], [32, 32, 2], 1024).is_err());
    assert!(validate_dispatch([1, 0, 1], [1; 3], 1024).is_err());
    assert!(validate_dispatch([1; 3], [1, 1, 0], 1024).is_err());
    assert!(validate_dispatch([u32::MAX.widen_to::<usize>(), 1, 1], [2, 1, 1], 1024).is_err());
    assert!(validate_dispatch([1, usize::MAX, 1], [1, 2, 1], 1024).is_err());
}

#[cfg(target_os = "macos")]
#[test]
fn live_metal_limits_and_oversized_shared_buffer() {
    let Ok(device) = MetalDevice::system_default() else {
        // Device discovery can be blocked by the sandbox.
        return;
    };
    assert!(device.info().max_threads_per_threadgroup > 0);
    assert!(matches!(
        device.new_buffer_shared(usize::MAX),
        Err(SiliconError::InvalidArgument(_))
    ));
}

#[cfg(any(target_os = "macos", test))]
fn require_completed(status: usize, failure: impl FnOnce() -> ErrorMsg) -> Result<(), SiliconError> {
    if status == MTL_COMMAND_BUFFER_STATUS_COMPLETED {
        return Ok(());
    }
    Err(SiliconError::MetalExecutionFailed(ErrorMsg::from_fmt(format_args!(
        "status={status}: {}", failure()
    ))))
}

#[test]
fn only_completed_commands_can_report_timing() {
    let mut queried = false;
    assert!(require_completed(4, || {
        queried = true;
        ErrorMsg::new()
    }).is_ok());
    assert!(!queried);
    for status in [0, 1, 2, 3, 5] {
        assert!(matches!(
            require_completed(status, || ErrorMsg::from_str_trunc("GPU fault")),
            Err(SiliconError::MetalExecutionFailed(msg)) if msg.as_str().ends_with("GPU fault")
        ));
    }
}

impl MetalInFlightCmd {
    #[cfg(target_os = "macos")]
    pub(crate) fn wait_until_completed(&self) {
        if let Some(command) = &self.command {
            let _pool = AutoreleasePool::new();
            command.wait_until_completed();
            // ring_slot waits before reuse, but retains the command for timing.
            drop(self.leases.take());
        }
    }

    /// Waits for the submitted command and reads its GPU timestamps.
    #[cfg(target_os = "macos")]
    pub(crate) fn wait_and_finish(self) -> Result<MetalDispatchTiming, SiliconError> {
        let (host_elapsed_ns, elapsed) = self.wait_for_timestamps()?;
        let gpu_elapsed_ns = elapsed.ok_or_else(|| {
            SiliconError::MetalExecutionFailed(ErrorMsg::from_str_trunc(
                "Metal command buffer completed without valid GPU timestamps",
            ))
        })?;
        Ok(MetalDispatchTiming { gpu_elapsed_ns, host_elapsed_ns })
    }

    /// Presentation and unified dispatch report zero for unavailable timing on success.
    #[cfg(target_os = "macos")]
    pub(crate) fn wait_and_finish_optional_timing(self) -> Result<MetalDispatchTiming, SiliconError> {
        let (host_elapsed_ns, elapsed) = self.wait_for_timestamps()?;
        Ok(MetalDispatchTiming { gpu_elapsed_ns: elapsed.unwrap_or(0), host_elapsed_ns })
    }

    #[cfg(target_os = "macos")]
    fn wait_for_timestamps(mut self) -> Result<(u64, Option<u64>), SiliconError> {
        let _pool = AutoreleasePool::new();
        self.wait_until_completed();
        let command = self.command.take().ok_or_else(|| {
            SiliconError::MetalExecutionFailed(ErrorMsg::from_str_trunc("missing Metal command"))
        })?;
        let cmd = command.0;

        let host_elapsed_ns = objc::monotonic_ns().saturating_sub(self.host_start_ns);

        // SAFETY: `cmd` has completed; `-status` returns `MTLCommandBufferStatus` (`usize`).
        let status: usize = unsafe { msg0(cmd, sel(c"status")) };
        require_completed(status, || {
            // SAFETY: `-error` returns an autoreleased `NSError*` or null.
            let err_obj: Id = unsafe { msg0(cmd, sel(c"error")) };
            // SAFETY: `err_obj` is null or a valid `NSError*`.
            unsafe { error_description(err_obj, "Metal command buffer did not complete") }
        })?;

        // SAFETY: `-GPUStartTime` returns `CFTimeInterval` (`f64` in `d0`).
        let gpu_start: f64 = unsafe { msg0(cmd, sel(c"GPUStartTime")) };
        // SAFETY: `-GPUEndTime` returns `CFTimeInterval` (`f64` in `d0`).
        let gpu_end: f64 = unsafe { msg0(cmd, sel(c"GPUEndTime")) };
        let (Some(start), Some(end)) = (FiniteF64::new(gpu_start), FiniteF64::new(gpu_end)) else {
            return Ok((host_elapsed_ns, None));
        };
        if start.get() <= 0.0 || end < start {
            return Ok((host_elapsed_ns, None));
        }
        let Ok(elapsed) = core::time::Duration::try_from_secs_f64(end.get() - start.get()) else {
            return Ok((host_elapsed_ns, None));
        };
        let Ok(ns) = u64::try_from(elapsed.as_nanos()) else {
            return Ok((host_elapsed_ns, None));
        };
        Ok((host_elapsed_ns, Some(ns)))
    }

    /// Refuses cleanly on non-macOS hosts.
    #[cfg(not(target_os = "macos"))]
    pub(crate) fn wait_and_finish(self) -> Result<MetalDispatchTiming, SiliconError> {
        Err(SiliconError::UnsupportedPlatform(ErrorMsg::from_str_trunc(
            "Metal dispatch requires macOS",
        )))
    }
}

#[cfg(target_os = "macos")]
impl OwnedId {
    fn wait_until_completed(&self) {
        // SAFETY: The caller holds a retained and committed Metal command buffer.
        unsafe { msg0::<()>(self.0, sel(c"waitUntilCompleted")) };
    }
}

#[cfg(target_os = "macos")]
impl Drop for MetalInFlightCmd {
    fn drop(&mut self) {
        self.wait_until_completed();
    }
}

#[cfg(target_os = "macos")]
impl Drop for MetalDevice {
    fn drop(&mut self) {
        // SAFETY: `self.queue` is owned (+1) from `-newCommandQueue`.
        unsafe { release(self.queue) };
        // SAFETY: `self.device` is owned (+1) from `MTLCreateSystemDefaultDevice`.
        unsafe { release(self.device) };
    }
}

impl MetalBuffer {
    /// # Safety
    /// Transfer nil or a fresh +1 shared MTLBuffer of exactly `len_bytes`
    /// in 1..=isize::MAX. Initialize its bytes before exposing host access.
    #[cfg(target_os = "macos")]
    // SAFETY: The caller establishes ownership and extent. OwnedId covers
    // all failure paths before ownership transfers to MetalBuffer.
    unsafe fn from_raw(raw: Id, len_bytes: usize) -> Result<Self, SiliconError> {
        if raw.is_null() {
            return Err(SiliconError::MetalBufferFailed(ErrorMsg::from_fmt(format_args!(
                "Metal failed to allocate shared buffer of {len_bytes} bytes"
            ))));
        }
        let owned = OwnedId(raw);
        // SAFETY: `raw` is a valid `StorageModeShared` `id<MTLBuffer>`; `-contents` returns its
        // mapped CPU pointer.
        let contents_void: *mut c_void = unsafe { msg0(raw, sel(c"contents")) };
        if contents_void.is_null() {
            return Err(SiliconError::MetalBufferFailed(ErrorMsg::from_str_trunc(
                "MTLBuffer::contents returned null for StorageModeShared buffer",
            )));
        }
        let address = sel(c"gpuAddress");
        // SAFETY: MTLBuffer conforms to NSObject. The address selector was
        // introduced in macOS 13 and cannot be sent to older implementations.
        let supported: objc::Bool = unsafe { msg1(raw, sel(c"respondsToSelector:"), address) };
        if supported == objc::NO {
            return Err(buffer_error("MTLBuffer does not support gpuAddress"));
        }
        // SAFETY: The live buffer responds to gpuAddress with a 64-bit GPU VA.
        let gpu_addr: u64 = unsafe { msg0(raw, address) };
        if gpu_addr == 0 {
            return Err(buffer_error("MTLBuffer returned a null GPU address"));
        }
        Ok(Self {
            buffer_id: next_buffer_id()?,
            host_guards: AtomicI32::new(0),
            unscoped_host_read_latch: PublishedBool::new(false),
            sync_gpu_inflight: AtomicU32::new(0),
            raw: owned.into_raw(),
            contents_ptr: contents_void.cast::<u8>(),
            gpu_addr,
            len_bytes,
        })
    }

    /// Returns the real 64-bit Apple Silicon GPU virtual address (`-[MTLBuffer gpuAddress]`).
    #[inline]
    pub fn gpu_address(&self) -> u64 {
        #[cfg(target_os = "macos")]
        {
            self.gpu_addr
        }
        #[cfg(not(target_os = "macos"))]
        {
            0
        }
    }

    /// Returns the real 64-bit Apple Silicon GPU virtual address wrapped as a typed [`GpuAddr`].
    #[inline]
    pub fn gpu_addr(&self) -> GpuAddr {
        GpuAddr::new(self.gpu_address())
    }

    /// Returns the mapped CPU pointer to the shared buffer's backing bytes.
    #[inline]
    pub fn contents(&self) -> *mut u8 {
        #[cfg(target_os = "macos")]
        {
            self.contents_ptr
        }
        #[cfg(all(test, not(target_os = "macos")))]
        {
            self.test_mapping.get().cast()
        }
        #[cfg(all(not(test), not(target_os = "macos")))]
        {
            core::ptr::null_mut()
        }
    }

    /// Returns the buffer's logical byte length.
    #[inline]
    pub const fn len_bytes(&self) -> usize {
        self.len_bytes
    }

    /// Returns the raw Objective-C `id<MTLBuffer>` handle for internal Metal drivers (`rt`, `window`).
    #[cfg(target_os = "macos")]
    #[inline]
    pub(crate) fn raw_buffer(&self) -> Id {
        self.raw
    }

    #[cfg(all(test, not(target_os = "macos")))]
    pub(crate) fn test_buffer() -> Result<Self, SiliconError> {
        Ok(Self {
            buffer_id: next_buffer_id()?,
            host_guards: AtomicI32::new(0),
            unscoped_host_read_latch: PublishedBool::new(false),
            sync_gpu_inflight: AtomicU32::new(0),
            test_mapping: core::cell::UnsafeCell::new([0; 2]),
            len_bytes: 8,
        })
    }

    pub fn is_gpu_in_flight(&self) -> bool {
        if self.sync_gpu_inflight.load(Ordering::Acquire) != 0 {
            return true;
        }
        if ASYNC_INFLIGHT_TOTAL.load(Ordering::Acquire) == 0 {
            return false;
        }
        ASYNC_LEASES.lock().as_slice().iter().any(|entry| entry.0 == self.buffer_id)
    }

    pub fn has_active_host_borrow(&self) -> bool {
        self.host_guards.load(Ordering::Acquire) != 0
            || self.unscoped_host_read_latch.load()
    }

    pub(crate) fn is_host_mut_borrowed(&self) -> bool {
        self.host_guards.load(Ordering::Acquire) < 0
    }

    pub(crate) fn check_gpu_bind(&self) -> Result<(), SiliconError> {
        if self.has_active_host_borrow() {
            return Err(buffer_error(
                "Metal buffer host borrow active: drop guards or reclaim_for_gpu after as_slice",
            ));
        }
        Ok(())
    }

    /// Exclusive access proves all references from as_slice have expired.
    /// Forgotten scoped guards remain counted, and GPU leases are unaffected.
    pub fn reclaim_for_gpu(&mut self) {
        self.unscoped_host_read_latch.store(false);
    }

    fn mapping<T: Pod>(&self) -> Result<(*mut T, usize), SiliconError> {
        if self.is_gpu_in_flight() {
            return Err(buffer_error("Metal buffer is in flight on the GPU"));
        }
        let size = core::mem::size_of::<T>();
        let ptr = self.contents().cast::<T>();
        if size == 0 || self.len_bytes == 0 || isize::try_from(self.len_bytes).is_err()
            || self.len_bytes % size != 0 || ptr.is_null()
            || !Align::new(core::mem::align_of::<T>()).is_some_and(|a| a.is_aligned(ptr.addr()))
        {
            return Err(buffer_error("invalid Metal buffer element size, length or alignment"));
        }
        Ok((ptr, self.len_bytes / size))
    }

    pub(crate) fn reserve_read<T: Pod>(&self) -> Result<(*mut T, usize), SiliconError> {
        let (ptr, len) = self.mapping::<T>()?;
        let readers = self.host_guards.load(Ordering::Acquire);
        if readers < 0 || readers == i32::MAX {
            return Err(buffer_error("Metal buffer is exclusively borrowed or reader limit reached"));
        }
        self.host_guards.store(readers + 1, Ordering::Release);
        Ok((ptr, len))
    }

    /// Reserve a read until Drop without setting the unscoped read latch.
    pub fn try_borrow_slice<T: Pod>(&self) -> Result<MetalSliceGuard<'_, T>, SiliconError> {
        let (ptr, len) = self.reserve_read::<T>()?;
        // SAFETY: mapping checked extent, alignment and completion. The reader
        // count excludes GPU and CPU writers for this guard's lifetime. All
        // bytes are initialized and Pod accepts every bit pattern.
        let slice = unsafe { core::slice::from_raw_parts(ptr, len) };
        Ok(MetalSliceGuard { buffer: self, slice })
    }

    /// Returns an empty, unreserved view on conflict or invalid layout. Valid
    /// mappings are never empty. Use `try_borrow_slice` for the exact error.
    pub fn borrow_slice<T: Pod>(&self) -> MetalSliceGuard<'_, T> {
        self.try_borrow_slice().unwrap_or_else(|_| MetalSliceGuard { buffer: self, slice: &[] })
    }

    /// # Safety
    /// End exactly one successful reserve_read on this buffer after its last
    /// use. Serialize against all other acquisitions and releases.
    // SAFETY: The caller owns one positive reader count and has ended its view.
    pub(crate) unsafe fn release_read(&self) {
        self.host_guards.fetch_sub(1, Ordering::Release);
    }

    pub(crate) fn reserve_write<T: Pod>(&self) -> Result<(*mut T, usize), SiliconError> {
        let (ptr, len) = self.mapping::<T>()?;
        if self.has_active_host_borrow() {
            return Err(buffer_error("Metal buffer already has a host borrow"));
        }
        self.host_guards.store(-1, Ordering::Release);
        Ok((ptr, len))
    }

    /// Reserve exclusive access until Drop. An earlier as_slice requires reclaim first.
    pub fn try_borrow_mut_slice<T: Pod>(&self) -> Result<MetalSliceMutGuard<'_, T>, SiliconError> {
        let (ptr, len) = self.reserve_write::<T>()?;
        // SAFETY: mapping checked extent, alignment and completion. No other
        // host views exist and -1 prevents new views and submissions. Pod
        // accepts initialized bytes and cannot introduce uninitialized padding.
        let slice = unsafe { core::slice::from_raw_parts_mut(ptr, len) };
        Ok(MetalSliceMutGuard { buffer: self, slice })
    }

    /// Returns an empty, unreserved view on conflict or invalid layout. Valid
    /// mappings are never empty. Use `try_borrow_mut_slice` for the exact error.
    pub fn borrow_mut_slice<T: Pod>(&self) -> MetalSliceMutGuard<'_, T> {
        self.try_borrow_mut_slice()
            .unwrap_or_else(|_| MetalSliceMutGuard { buffer: self, slice: &mut [] })
    }

    /// # Safety
    /// End exactly one successful reserve_write on this buffer after its last
    /// use. Serialize against all other acquisitions and releases.
    // SAFETY: The caller owns the exclusive reservation and has ended its view.
    pub(crate) unsafe fn release_write(&self) {
        self.host_guards.store(0, Ordering::Release);
    }

    /// Blocks device bindings until exclusive reclaim. Prefer borrow_slice
    /// for temporary reads. Returns an empty slice on conflict or invalid
    /// layout. Use `try_as_slice` for the exact error.
    ///
    /// ```compile_fail
    /// fn invalid_zero(buf: &blaze_silicon::MetalBuffer) {
    ///     let _ = buf.as_slice::<core::num::NonZeroU32>();
    /// }
    /// ```
    pub fn as_slice<T: Pod>(&self) -> &[T] {
        self.try_as_slice().unwrap_or_default()
    }

    /// Reads until exclusive reclaim, refusing conflicting host and GPU access.
    pub fn try_as_slice<T: Pod>(&self) -> Result<&[T], SiliconError> {
        let (ptr, len) = self.mapping::<T>()?;
        if self.is_host_mut_borrowed() {
            return Err(buffer_error("Metal buffer exclusively borrowed"));
        }
        self.unscoped_host_read_latch.store(true);
        // SAFETY: mapping validated the initialized Pod extent and completion.
        // The latch excludes device and scoped host writes until &mut self.
        Ok(unsafe { core::slice::from_raw_parts(ptr, len) })
    }

    /// Returns an empty slice on conflict or invalid layout. Use
    /// `try_as_mut_slice` for the exact error.
    ///
    /// ```compile_fail
    /// fn invalidate_bytes(buf: &mut blaze_silicon::MetalBuffer) {
    ///     let _ = buf.as_mut_slice::<core::mem::MaybeUninit<u32>>();
    /// }
    /// ```
    pub fn as_mut_slice<T: Pod>(&mut self) -> &mut [T] {
        self.try_as_mut_slice().unwrap_or_default()
    }

    /// Reclaims a prior unscoped read and maps the complete buffer exclusively.
    pub fn try_as_mut_slice<T: Pod>(&mut self) -> Result<&mut [T], SiliconError> {
        let (ptr, len) = self.mapping::<T>()?;
        if self.host_guards.load(Ordering::Acquire) != 0 {
            return Err(buffer_error("Metal buffer host guard active"));
        }
        // Touch only the latch after deriving ptr. In simulated buffers the
        // mapping is inline and reborrowing the whole buffer mutably could
        // invalidate that pointer.
        self.unscoped_host_read_latch.store(false);
        // SAFETY: mapping validated the initialized Pod extent and completion.
        // &mut self excludes other access and Pod writes preserve initialization.
        Ok(unsafe { core::slice::from_raw_parts_mut(ptr, len) })
    }
}

#[cfg(target_os = "macos")]
impl Drop for MetalBuffer {
    fn drop(&mut self) {
        // SAFETY: `self.raw` is owned (+1) from `-newBufferWithLength:options:` or `-newBufferWithBytes:length:options:`.
        unsafe { release(self.raw) };
    }
}

/// Scoped reader. The buffer reference also keeps guards thread-confined.
pub struct MetalSliceGuard<'a, T: Pod> {
    buffer: &'a MetalBuffer,
    slice: &'a [T],
}

/// Scoped exclusive writer to a shared mapping.
pub struct MetalSliceMutGuard<'a, T: Pod> {
    buffer: &'a MetalBuffer,
    slice: &'a mut [T],
}

impl<T: Pod> Drop for MetalSliceGuard<'_, T> {
    fn drop(&mut self) {
        if !self.slice.is_empty() {
            // SAFETY: Only a successful reservation creates a nonempty guard.
            // Its last reborrow ended before Drop, and the buffer is !Sync.
            unsafe { self.buffer.release_read() };
        }
    }
}

impl<T: Pod> Drop for MetalSliceMutGuard<'_, T> {
    fn drop(&mut self) {
        if !self.slice.is_empty() {
            // SAFETY: Only a successful reservation creates a nonempty guard.
            // Its unique reborrow ended before Drop, and the buffer is !Sync.
            unsafe { self.buffer.release_write() };
        }
    }
}

impl<T: Pod> core::ops::Deref for MetalSliceGuard<'_, T> {
    type Target = [T];
    fn deref(&self) -> &[T] { self.slice }
}

impl<T: Pod> AsRef<[T]> for MetalSliceGuard<'_, T> {
    fn as_ref(&self) -> &[T] { self }
}

impl<T: Pod + PartialEq> PartialEq<[T]> for MetalSliceGuard<'_, T> {
    fn eq(&self, rhs: &[T]) -> bool { self.as_ref() == rhs }
}

impl<T: Pod + PartialEq> PartialEq<&[T]> for MetalSliceGuard<'_, T> {
    fn eq(&self, rhs: &&[T]) -> bool { self.as_ref() == *rhs }
}

impl<T: Pod + PartialEq, const N: usize> PartialEq<[T; N]> for MetalSliceGuard<'_, T> {
    fn eq(&self, rhs: &[T; N]) -> bool { self.as_ref() == rhs.as_slice() }
}

impl<T: Pod + PartialEq, const N: usize> PartialEq<&[T; N]> for MetalSliceGuard<'_, T> {
    fn eq(&self, rhs: &&[T; N]) -> bool { self.as_ref() == rhs.as_slice() }
}

impl<T: Pod + core::fmt::Debug> core::fmt::Debug for MetalSliceGuard<'_, T> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Debug::fmt(self.as_ref(), f)
    }
}

impl<T: Pod> core::ops::Deref for MetalSliceMutGuard<'_, T> {
    type Target = [T];
    fn deref(&self) -> &[T] { self.slice }
}

impl<T: Pod> AsRef<[T]> for MetalSliceMutGuard<'_, T> {
    fn as_ref(&self) -> &[T] { self }
}

impl<T: Pod + PartialEq> PartialEq<[T]> for MetalSliceMutGuard<'_, T> {
    fn eq(&self, rhs: &[T]) -> bool { self.as_ref() == rhs }
}

impl<T: Pod + PartialEq> PartialEq<&[T]> for MetalSliceMutGuard<'_, T> {
    fn eq(&self, rhs: &&[T]) -> bool { self.as_ref() == *rhs }
}

impl<T: Pod + PartialEq, const N: usize> PartialEq<[T; N]> for MetalSliceMutGuard<'_, T> {
    fn eq(&self, rhs: &[T; N]) -> bool { self.as_ref() == rhs.as_slice() }
}

impl<T: Pod + PartialEq, const N: usize> PartialEq<&[T; N]> for MetalSliceMutGuard<'_, T> {
    fn eq(&self, rhs: &&[T; N]) -> bool { self.as_ref() == rhs.as_slice() }
}

impl<T: Pod + core::fmt::Debug> core::fmt::Debug for MetalSliceMutGuard<'_, T> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Debug::fmt(self.as_ref(), f)
    }
}

impl<T: Pod> core::ops::DerefMut for MetalSliceMutGuard<'_, T> {
    fn deref_mut(&mut self) -> &mut [T] { self.slice }
}

impl<T: Pod> AsMut<[T]> for MetalSliceMutGuard<'_, T> {
    fn as_mut(&mut self) -> &mut [T] { self }
}

impl<T: Pod> MetalBuf<T> {
    pub fn try_borrow_slice(&self) -> Result<MetalSliceGuard<'_, T>, SiliconError> {
        self.inner.try_borrow_slice()
    }

    /// Returns an empty, unreserved view if the mapping is unavailable.
    pub fn borrow_slice(&self) -> MetalSliceGuard<'_, T> {
        self.inner.borrow_slice()
    }

    pub fn try_borrow_mut_slice(&self) -> Result<MetalSliceMutGuard<'_, T>, SiliconError> {
        self.inner.try_borrow_mut_slice()
    }

    /// Returns an empty, unreserved view if the mapping is unavailable.
    pub fn borrow_mut_slice(&self) -> MetalSliceMutGuard<'_, T> {
        self.inner.borrow_mut_slice()
    }

    pub fn reclaim_for_gpu(&mut self) {
        self.inner.reclaim_for_gpu();
    }

    pub fn is_gpu_in_flight(&self) -> bool {
        self.inner.is_gpu_in_flight()
    }

    pub fn has_active_host_borrow(&self) -> bool {
        self.inner.has_active_host_borrow()
    }

    /// Returns the complete typed mapping or the reason access was refused.
    pub fn try_as_slice(&self) -> Result<&[T], SiliconError> {
        self.inner.try_as_slice()
    }

    /// Returns the complete exclusive mapping or the reason access was refused.
    pub fn try_as_mut_slice(&mut self) -> Result<&mut [T], SiliconError> {
        self.inner.try_as_mut_slice()
    }

    /// Returns the complete typed mapping, or an empty slice when unavailable.
    #[inline]
    pub fn as_slice(&self) -> &[T] {
        self.inner.as_slice()
    }

    /// Returns the complete exclusive mapping, or an empty slice when unavailable.
    #[inline]
    pub fn as_mut_slice(&mut self) -> &mut [T] {
        self.inner.as_mut_slice()
    }

    /// Number of `T` elements stored in this GPU buffer.
    #[inline]
    pub fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` if the buffer stores zero elements.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Borrows the underlying untyped [`MetalBuffer`] for encoder bindings and GPU-address queries.
    #[inline]
    pub fn raw_buffer_ref(&self) -> &MetalBuffer {
        &self.inner
    }

    /// Returns the 64-bit Apple Silicon GPU virtual address of this buffer.
    #[inline]
    pub fn gpu_address(&self) -> u64 {
        self.inner.gpu_address()
    }

    /// Returns the 64-bit Apple Silicon GPU virtual address wrapped as a typed [`GpuAddr`].
    #[inline]
    pub fn gpu_addr(&self) -> GpuAddr {
        self.inner.gpu_addr()
    }
}

impl MetalTexture2d {
    /// Texture width in pixels.
    #[inline]
    pub fn width(&self) -> u32 {
        self.width
    }

    /// Texture height in pixels.
    #[inline]
    pub fn height(&self) -> u32 {
        self.height
    }

    /// Pixel format of this offscreen texture.
    #[inline]
    pub fn format(&self) -> MetalTexFormat {
        self.format
    }

    /// Returns the raw Objective-C `id<MTLTexture>` handle for internal Metal drivers.
    #[cfg(target_os = "macos")]
    #[inline]
    pub(crate) fn raw_texture(&self) -> Id {
        self.raw
    }
}

#[cfg(target_os = "macos")]
impl Drop for MetalTexture2d {
    fn drop(&mut self) {
        // SAFETY: `self.raw` is owned (+1) from `-newTextureWithDescriptor:`.
        unsafe { release(self.raw) };
    }
}

impl MetalKernel {
    /// Returns the raw Objective-C `id<MTLComputePipelineState>` handle for internal Metal drivers.
    #[cfg(target_os = "macos")]
    #[inline]
    pub(crate) fn raw_pipeline(&self) -> Id {
        self.pipeline
    }

    /// Maximum total threads per threadgroup allowed by this compiled compute pipeline.
    #[inline]
    pub fn max_total_threads_per_threadgroup(&self) -> usize {
        self.max_total_threads_per_tg
    }

    /// SIMD / warp execution width reported by this compiled compute pipeline.
    #[inline]
    pub fn thread_execution_width(&self) -> usize {
        self.thread_exec_width
    }
}

#[cfg(target_os = "macos")]
impl Drop for MetalKernel {
    fn drop(&mut self) {
        // SAFETY: `self.pipeline` is owned (+1) from `-newComputePipelineStateWithFunction:error:`.
        unsafe { release(self.pipeline) };
        // SAFETY: `self.function` is owned (+1) from `-newFunctionWithName:`.
        unsafe { release(self.function) };
        // SAFETY: `self.library` is owned (+1) from `-newLibraryWithSource:options:error:`.
        unsafe { release(self.library) };
    }
}
