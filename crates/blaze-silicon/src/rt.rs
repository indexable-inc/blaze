//! Hardware ray-tracing acceleration structures (BLAS + TLAS) on Apple Silicon Metal RT cores.
//!
//! Builds true GPU BVHs via `MTLPrimitiveAccelerationStructureDescriptor`,
//! `MTLInstanceAccelerationStructureDescriptor`, and `MTLAccelerationStructureCommandEncoder`
//! with zero silent CPU fallback.

use bstd::int::Int;
#[cfg(any(target_os = "macos", test))]
use bstd::safety::{Align, WireSlice};

use crate::error::{ErrorMsg, SiliconError};
use crate::fp16::counter_f32;
use crate::metal::{MetalBuffer, MetalDevice};
#[cfg(target_os = "macos")]
use crate::metal::SyncLeases;
#[cfg(target_os = "macos")]
use crate::objc::{
    AutoreleasePool, Bool, Encoder, Id, NO, OwnedId, YES, array_add_object, cls, error_description,
    msg0, msg1, msg2, msg3, msg4, ns_array_of_one, ns_mutable_array, release, retain, sel,
};

/// `MTLIndexTypeUInt32` (`1`) from `<Metal/MTLStageInputOutputDescriptor.h>`.
#[cfg(target_os = "macos")]
const MTL_INDEX_TYPE_UINT32: usize = 1;

/// `MTLAccelerationStructureUsageNone` (`0`) from `<Metal/MTLAccelerationStructure.h>`:
/// default static high-quality BVH usage; all Metal BLASes support compaction via
/// `writeCompactedAccelerationStructureSize:toBuffer:offset:` without an extra usage flag.
#[cfg(target_os = "macos")]
const MTL_ACCEL_USAGE_NONE: usize = 0;

/// `MTLAccelerationStructureUsagePreferFastBuild` (`1 << 1`) for per-frame TLAS updates.
#[cfg(target_os = "macos")]
const MTL_ACCEL_USAGE_PREFER_FAST_BUILD: usize = 1 << 1;

/// `MTLCommandBufferStatusCompleted` (`4`).
#[cfg(target_os = "macos")]
const MTL_COMMAND_BUFFER_STATUS_COMPLETED: usize = 4;

/// `MTLAccelerationStructureInstanceOptionOpaque` (`1 << 2`).
pub const MTL_INSTANCE_OPTION_OPAQUE: u32 = 1 << 2;

/// `MTLAccelerationStructureSizes` returned by `-[MTLDevice accelerationStructureSizesWithDescriptor:]`.
#[cfg(any(target_os = "macos", test))]
#[repr(C)]
#[derive(Clone, Copy)]
struct MtlAccelSizes {
    acceleration_structure_size: usize,
    build_scratch_buffer_size: usize,
    refit_scratch_buffer_size: usize,
}

#[cfg(any(target_os = "macos", test))]
impl MtlAccelSizes {
    fn fits_build(self, destination: usize, scratch: usize) -> bool {
        self.acceleration_structure_size != 0
            && self.acceleration_structure_size <= destination
            && self.build_scratch_buffer_size <= scratch
    }
}

/// Exact 64-byte ABI match for `MTLAccelerationStructureInstanceDescriptor` on macOS arm64.
#[repr(C)]
#[derive(Clone, Copy)]
pub struct MtlInstanceDescriptor {
    /// Column-major 4×3 affine transform (`MTLPackedFloat4x3`: col0, col1, col2, translation).
    pub transformation_matrix: [[f32; 3]; 4],
    /// `MTLAccelerationStructureInstanceOptions` (e.g. [`MTL_INSTANCE_OPTION_OPAQUE`]).
    pub options: u32,
    /// 8-bit ray visibility mask (`0xFF` = visible to all rays).
    pub mask: u32,
    /// Offset into the intersection function table (`0` for opaque triangle geometry).
    pub intersection_function_table_offset: u32,
    /// Index into the TLAS's `instancedAccelerationStructures` BLAS array.
    pub acceleration_structure_index: u32,
}

const _: () = {
    use core::mem::offset_of;
    let _: [(); 64] = [(); core::mem::size_of::<MtlInstanceDescriptor>()];
    let _: [(); 4] = [(); core::mem::align_of::<MtlInstanceDescriptor>()];
    let _: [(); 0] = [(); offset_of!(MtlInstanceDescriptor, transformation_matrix)];
    let _: [(); 48] = [(); offset_of!(MtlInstanceDescriptor, options)];
    let _: [(); 52] = [(); offset_of!(MtlInstanceDescriptor, mask)];
    let _: [(); 56] = [(); offset_of!(MtlInstanceDescriptor, intersection_function_table_offset)];
    let _: [(); 60] = [(); offset_of!(MtlInstanceDescriptor, acceleration_structure_index)];
};

// SAFETY: Twelve f32s and four u32s occupy every byte and accept all bit patterns.
unsafe impl crate::abi::Pod for MtlInstanceDescriptor {}

// The final word of each index or instance record selects a vertex or BLAS.
// Inspect only the submitted prefix, even if the allocation has trailing padding.
#[cfg(any(target_os = "macos", test))]
fn valid_indices(bytes: &[u8], count: usize, stride: usize, limit: usize) -> bool {
    if stride < 4 || count == 0 || WireSlice::new(bytes).checked_reserve_count(count, stride).is_none() {
        return false;
    }
    bytes.chunks_exact(stride).take(count).all(|record| {
        let [.., a, b, c, d] = record else { return false };
        usize::try_from(u32::from_ne_bytes([*a, *b, *c, *d])).is_ok_and(|index| index < limit)
    })
}

#[cfg(any(target_os = "macos", test))]
fn validate_triangles(
    vertex_bytes: usize,
    vertex_stride: usize,
    indices: &[u8],
    triangle_count: usize,
) -> Result<(), SiliconError> {
    if vertex_bytes < 12 || vertex_stride < 12
        || !Align::new(4).is_some_and(|a| a.is_aligned(vertex_stride))
    {
        return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
            "BLAS requires float3 vertices and a multiple-of-four stride of at least 12 bytes",
        )));
    }
    let vertex_count = 1 + (vertex_bytes - 12) / vertex_stride;
    if !triangle_count.checked_mul(3).is_some_and(|n| valid_indices(indices, n, 4, vertex_count)) {
        return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
            "BLAS requires nonempty, complete triangles with in-bounds vertex indices",
        )));
    }
    Ok(())
}

impl MtlInstanceDescriptor {
    /// Constructs an opaque instance descriptor with an identity 4×3 transform.
    #[inline]
    pub const fn identity(blas_index: u32) -> Self {
        Self {
            transformation_matrix: [
                [1.0, 0.0, 0.0],
                [0.0, 1.0, 0.0],
                [0.0, 0.0, 1.0],
                [0.0, 0.0, 0.0],
            ],
            options: MTL_INSTANCE_OPTION_OPAQUE,
            mask: 0xFF,
            intersection_function_table_offset: 0,
            acceleration_structure_index: blas_index,
        }
    }
}

/// Owning handle to a GPU-built hardware `id<MTLAccelerationStructure>` (BLAS or TLAS).
pub struct MetalAccelStruct {
    #[cfg(target_os = "macos")]
    raw: Id,
    // A TLAS references its child structures indirectly. Keep them alive
    // independently of the caller's handles, in descriptor index order.
    #[cfg(target_os = "macos")]
    blases: Option<OwnedId>,
    size_bytes: usize,
    scratch_bytes: usize,
}

/// Keeps the exact inputs of the pre-lease CPU index check together for encoding.
#[cfg(target_os = "macos")]
pub(crate) struct ValidatedInstances<'a> {
    blases: &'a [&'a MetalAccelStruct],
    instance_buf: &'a MetalBuffer,
    instance_count: usize,
}

#[cfg(target_os = "macos")]
// SAFETY: Moving transfers the retained structure and its private, never-mutated
// array of retained Metal children. Both can be released on the receiving thread.
unsafe impl Send for MetalAccelStruct {}

impl MetalAccelStruct {
    /// Size in bytes of the hardware BVH acceleration structure in GPU memory.
    #[inline]
    pub fn size_bytes(&self) -> usize {
        self.size_bytes
    }

    /// Required scratch buffer size in bytes for rebuilding this acceleration structure.
    #[inline]
    pub fn scratch_bytes(&self) -> usize {
        self.scratch_bytes
    }

    /// Returns the compaction ratio `self.size_bytes() / uncompacted` (e.g. `0.5` means the
    /// compacted BVH occupies 50% of the uncompacted footprint), or `1.0` if `uncompacted == 0`.
    #[inline]
    pub fn compacted_ratio(&self, uncompacted: usize) -> f32 {
        if uncompacted == 0 {
            1.0
        } else {
            // Both byte counts fit the finite binary32 range. Round each
            // independently to preserve the original single-precision division.
            counter_f32(self.size_bytes.widen_to::<u64>()) / counter_f32(uncompacted.widen_to::<u64>())
        }
    }

    #[cfg(target_os = "macos")]
    #[inline]
    pub(crate) fn raw_accel(&self) -> Id {
        self.raw
    }

    /// Verify that useResource will declare every indirect reference of this TLAS.
    #[cfg(target_os = "macos")]
    pub(crate) fn validate_blases(&self, blases: &[&MetalAccelStruct]) -> Result<&OwnedId, SiliconError> {
        let Some(array) = &self.blases else {
            return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
                "expected a TLAS, got a BLAS",
            )));
        };
        // SAFETY: The TLAS owns this private NSArray. Its count is an NSUInteger.
        let count: usize = unsafe { msg0(array.0, sel(c"count")) };
        if count != blases.len() || !blases.iter().enumerate().all(|(index, blas)| {
            // SAFETY: The count matched and the array is never mutated after construction.
            let child: Id = unsafe { msg1(array.0, sel(c"objectAtIndex:"), index) };
            child == blas.raw
        }) {
            return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
                "TLAS requires its original BLAS handles in descriptor order",
            )));
        }
        Ok(array)
    }
}

#[cfg(target_os = "macos")]
impl Drop for MetalAccelStruct {
    fn drop(&mut self) {
        // SAFETY: `self.raw` is owned (+1) from `-newAccelerationStructureWithSize:`.
        unsafe { release(self.raw) };
    }
}

impl MetalDevice {
    /// Queries `-[MTLDevice supportsRaytracing]` (true on Apple Silicon M1–M5+ hardware RT GPUs).
    #[cfg(target_os = "macos")]
    pub fn supports_raytracing(&self) -> bool {
        let _pool = AutoreleasePool::new();
        // SAFETY: `self.raw_device()` is a live `id<MTLDevice>`; `-supportsRaytracing` returns `BOOL`.
        let supported: Bool = unsafe { msg0(self.raw_device(), sel(c"supportsRaytracing")) };
        supported != NO
    }

    /// Refuses on non-macOS hosts.
    #[cfg(not(target_os = "macos"))]
    pub fn supports_raytracing(&self) -> bool {
        false
    }

    /// Returns the BVH and scratch allocation sizes for tightly packed indexed triangles.
    #[cfg(target_os = "macos")]
    pub(crate) fn triangle_blas_sizes(
        &self,
        vertices: &MetalBuffer,
        indices: &MetalBuffer,
        primitive_count: u32,
    ) -> Result<(usize, usize), SiliconError> {
        if !self.supports_raytracing() {
            return Err(SiliconError::UnsupportedPlatform(ErrorMsg::from_str_trunc(
                "Metal GPU reports supportsRaytracing == false",
            )));
        }
        if primitive_count == 0 {
            return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
                "triangle_blas_sizes requires a nonzero primitive count",
            )));
        }
        let _pool = AutoreleasePool::new();
        self.validate_buffer_device(vertices)?;
        self.validate_buffer_device(indices)?;
        // Metal requires a vertex buffer even for sizing. Supply the same
        // indexed layout as the build; nil indexBuffer means non-indexed.
        let desc = Self::make_triangle_blas_descriptor(
            vertices.raw_buffer(),
            12,
            indices.raw_buffer(),
            usize::try_from(primitive_count).map_err(|err| {
                SiliconError::InvalidArgument(ErrorMsg::from_fmt(format_args!(
                    "BLAS primitive count {primitive_count} overflows usize: {err}"
                )))
            })?,
        )?;
        self.blas_sizes(desc)
    }

    #[cfg(not(target_os = "macos"))]
    pub(crate) fn triangle_blas_sizes(
        &self,
        _vertices: &MetalBuffer,
        _indices: &MetalBuffer,
        _primitive_count: u32,
    ) -> Result<(usize, usize), SiliconError> {
        Err(SiliconError::UnsupportedPlatform(ErrorMsg::from_str_trunc(
            "Metal hardware ray tracing requires macOS",
        )))
    }

    #[cfg(target_os = "macos")]
    fn prepare_triangle_blas<'a>(
        &self,
        leases: &mut SyncLeases<'a>,
        vertex_buf: &'a MetalBuffer,
        vertex_stride: usize,
        index_buf: &'a MetalBuffer,
        triangle_count: usize,
    ) -> Result<Id, SiliconError> {
        if !self.supports_raytracing() {
            return Err(SiliconError::UnsupportedPlatform(ErrorMsg::from_str_trunc(
                "Metal GPU reports supportsRaytracing == false",
            )));
        }
        self.validate_buffer_device(vertex_buf)?;
        self.validate_buffer_device(index_buf)?;
        validate_triangles(
            vertex_buf.len_bytes(),
            vertex_stride,
            index_buf.try_borrow_slice::<u8>()?.as_ref(),
            triangle_count,
        )?;
        leases.bind(vertex_buf)?;
        leases.bind(index_buf)?;
        Self::make_triangle_blas_descriptor(
            vertex_buf.raw_buffer(),
            vertex_stride,
            index_buf.raw_buffer(),
            triangle_count,
        )
    }

    /// Builds a hardware bottom-level acceleration structure (BLAS) from an indexed triangle mesh
    /// (`float3` positions at `vertex_stride` bytes, `u32` triangle indices).
    #[cfg(target_os = "macos")]
    pub fn build_triangle_blas(
        &self,
        vertex_buf: &MetalBuffer,
        vertex_stride: usize,
        index_buf: &MetalBuffer,
        triangle_count: usize,
    ) -> Result<MetalAccelStruct, SiliconError> {
        let _pool = AutoreleasePool::new();
        let mut leases = SyncLeases::new();
        let desc = self.prepare_triangle_blas(
            &mut leases, vertex_buf, vertex_stride, index_buf, triangle_count,
        )?;
        self.build_accel_from_descriptor(desc)
    }

    /// Refuses cleanly on non-macOS hosts.
    #[cfg(not(target_os = "macos"))]
    pub fn build_triangle_blas(
        &self,
        _vertex_buf: &MetalBuffer,
        _vertex_stride: usize,
        _index_buf: &MetalBuffer,
        _triangle_count: usize,
    ) -> Result<MetalAccelStruct, SiliconError> {
        Err(SiliconError::UnsupportedPlatform(ErrorMsg::from_str_trunc(
            "Metal hardware ray tracing requires macOS",
        )))
    }

    /// Builds a hardware bottom-level acceleration structure (BLAS) and compacts it on-GPU via
    /// `writeCompactedAccelerationStructureSize:toBuffer:offset:` +
    /// `copyAndCompactAccelerationStructure:toAccelerationStructure:`, returning
    /// `(compacted_blas, uncompacted_size_bytes)`.
    #[cfg(target_os = "macos")]
    pub fn build_compacted_triangle_blas(
        &self,
        vertex_buf: &MetalBuffer,
        vertex_stride: usize,
        index_buf: &MetalBuffer,
        triangle_count: usize,
    ) -> Result<(MetalAccelStruct, usize), SiliconError> {
        let _pool = AutoreleasePool::new();
        let mut inputs = SyncLeases::new();
        let desc = self.prepare_triangle_blas(
            &mut inputs, vertex_buf, vertex_stride, index_buf, triangle_count,
        )?;
        // SAFETY: `desc` is a valid autoreleased `MTLPrimitiveAccelerationStructureDescriptor*`;
        // `MTLAccelerationStructureUsageNone` (`0`) requests full-quality static BVH construction
        // eligible for hardware compaction.
        unsafe { msg1::<usize, ()>(desc, sel(c"setUsage:"), MTL_ACCEL_USAGE_NONE) };

        let (uncompacted_size, scratch_len) = self.blas_sizes(desc)?;
        // The three-argument compacted-size query has only a 32-bit output.
        if u32::try_from(uncompacted_size).is_err() {
            return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
                "BLAS exceeds the 32-bit compacted-size query range",
            )));
        }

        // SAFETY: `-newAccelerationStructureWithSize:` returns an owned (+1) `id<MTLAccelerationStructure>`.
        let uncompacted_raw: Id = unsafe {
            msg1(self.raw_device(), sel(c"newAccelerationStructureWithSize:"), uncompacted_size)
        };
        if uncompacted_raw.is_null() {
            return Err(SiliconError::MetalExecutionFailed(ErrorMsg::from_str_trunc(
                "newAccelerationStructureWithSize(uncompacted BLAS) returned nil",
            )));
        }
        let uncompacted = MetalAccelStruct {
            raw: uncompacted_raw,
            blases: None,
            size_bytes: uncompacted_size,
            scratch_bytes: scratch_len,
        };
        let scratch = self.new_buffer_shared(scratch_len)?;
        let size_buf = self.new_buffer_shared(core::mem::size_of::<u32>())?;
        let mut outputs = SyncLeases::new();
        outputs.bind(&scratch)?;
        outputs.bind(&size_buf)?;

        // Pass 1: Build uncompacted BLAS + query compacted byte size into `size_buf` (`u32`).
        // SAFETY: `self.raw_queue()` is a live `id<MTLCommandQueue>`.
        let cmd1: Id = unsafe { msg0(self.raw_queue(), sel(c"commandBuffer")) };
        if cmd1.is_null() {
            return Err(SiliconError::MetalExecutionFailed(ErrorMsg::from_str_trunc(
                "commandBuffer returned nil during compacted BLAS build",
            )));
        }
        // SAFETY: `cmd1` is a live `id<MTLCommandBuffer>`.
        let enc1: Id = unsafe { msg0(cmd1, sel(c"accelerationStructureCommandEncoder")) };
        if enc1.is_null() {
            return Err(SiliconError::MetalExecutionFailed(ErrorMsg::from_str_trunc(
                "accelerationStructureCommandEncoder returned nil during compacted BLAS build",
            )));
        }
        let encoding = Encoder(enc1);
        // SAFETY: `uncompacted.raw`, `desc`, and `scratch` are valid live Metal objects sized for this BLAS.
        unsafe {
            msg4::<Id, Id, Id, usize, ()>(
                enc1,
                sel(c"buildAccelerationStructure:descriptor:scratchBuffer:scratchBufferOffset:"),
                uncompacted.raw,
                desc,
                scratch.raw_buffer(),
                0,
            );
        }
        // SAFETY: `writeCompactedAccelerationStructureSize:toBuffer:offset:` writes a 32-bit `u32`
        // compacted byte size into `size_buf` at offset 0.
        unsafe {
            msg3::<Id, Id, usize, ()>(
                enc1,
                sel(c"writeCompactedAccelerationStructureSize:toBuffer:offset:"),
                uncompacted.raw,
                size_buf.raw_buffer(),
                0,
            );
        }
        drop(encoding);
        // SAFETY: The only encoder on this uncommitted command has ended. Input
        // and output leases remain live through the immediately following wait.
        unsafe { msg0::<()>(cmd1, sel(c"commit")) };
        // SAFETY: The enclosing pool keeps the committed command live through writeback.
        unsafe { msg0::<()>(cmd1, sel(c"waitUntilCompleted")) };
        drop(outputs);
        drop(inputs);
        // SAFETY: `-status` returns `MTLCommandBufferStatus`.
        let status1: usize = unsafe { msg0(cmd1, sel(c"status")) };
        if status1 != MTL_COMMAND_BUFFER_STATUS_COMPLETED {
            // SAFETY: `-error` returns an autoreleased `NSError*` or nil.
            let err_obj: Id = unsafe { msg0(cmd1, sel(c"error")) };
            // SAFETY: `err_obj` is null or a valid `NSError*`.
            let msg = unsafe { error_description(err_obj, "Metal BLAS build+size query failed") };
            return Err(SiliconError::MetalExecutionFailed(msg));
        }

        let sizes = size_buf.try_borrow_slice::<u32>()?;
        let Some(&word) = sizes.first() else {
            return Err(SiliconError::MetalExecutionFailed(ErrorMsg::from_str_trunc(
                "missing compacted BLAS size word",
            )));
        };
        let compacted_size = usize::try_from(word).map_err(|err| {
            SiliconError::MetalExecutionFailed(ErrorMsg::from_fmt(format_args!(
                "compacted BLAS size {word} overflows usize: {err}"
            )))
        })?;
        if compacted_size == 0 || compacted_size > uncompacted_size {
            return Err(SiliconError::MetalExecutionFailed(ErrorMsg::from_str_trunc(
                "Metal returned an invalid compacted BLAS size",
            )));
        }

        // Pass 2: Allocate tight compacted BLAS and copy+compact on GPU.
        // SAFETY: `-newAccelerationStructureWithSize:` returns an owned (+1) `id<MTLAccelerationStructure>`.
        let compacted_raw: Id = unsafe {
            msg1(self.raw_device(), sel(c"newAccelerationStructureWithSize:"), compacted_size)
        };
        if compacted_raw.is_null() {
            return Err(SiliconError::MetalExecutionFailed(ErrorMsg::from_str_trunc(
                "newAccelerationStructureWithSize(compacted BLAS) returned nil",
            )));
        }
        let compacted = MetalAccelStruct {
            raw: compacted_raw,
            blases: None,
            size_bytes: compacted_size,
            scratch_bytes: scratch_len,
        };

        // SAFETY: `self.raw_queue()` is a live `id<MTLCommandQueue>`.
        let cmd2: Id = unsafe { msg0(self.raw_queue(), sel(c"commandBuffer")) };
        if cmd2.is_null() {
            return Err(SiliconError::MetalExecutionFailed(ErrorMsg::from_str_trunc(
                "commandBuffer returned nil during BLAS compaction copy",
            )));
        }
        // SAFETY: `cmd2` is a live `id<MTLCommandBuffer>`.
        let enc2: Id = unsafe { msg0(cmd2, sel(c"accelerationStructureCommandEncoder")) };
        if enc2.is_null() {
            return Err(SiliconError::MetalExecutionFailed(ErrorMsg::from_str_trunc(
                "accelerationStructureCommandEncoder returned nil during BLAS compaction copy",
            )));
        }
        let encoding = Encoder(enc2);
        // SAFETY: `uncompacted.raw` and `compacted.raw` are disjoint live acceleration structures
        // where `compacted` is sized to the exact `compacted_size` reported by Pass 1.
        unsafe {
            msg2::<Id, Id, ()>(
                enc2,
                sel(c"copyAndCompactAccelerationStructure:toAccelerationStructure:"),
                uncompacted.raw,
                compacted.raw,
            );
        }
        drop(encoding);
        // SAFETY: The only encoder on this uncommitted command has ended. Both
        // acceleration structures remain live until the copy completes.
        unsafe { msg0::<()>(cmd2, sel(c"commit")) };
        // SAFETY: The enclosing pool keeps this committed command live through the wait.
        unsafe { msg0::<()>(cmd2, sel(c"waitUntilCompleted")) };
        // SAFETY: `-status` returns `MTLCommandBufferStatus`.
        let status2: usize = unsafe { msg0(cmd2, sel(c"status")) };
        if status2 != MTL_COMMAND_BUFFER_STATUS_COMPLETED {
            // SAFETY: `-error` returns an autoreleased `NSError*` or nil.
            let err_obj: Id = unsafe { msg0(cmd2, sel(c"error")) };
            // SAFETY: `err_obj` is null or a valid `NSError*`.
            let msg = unsafe { error_description(err_obj, "Metal BLAS copyAndCompact failed") };
            return Err(SiliconError::MetalExecutionFailed(msg));
        }

        drop(uncompacted);
        Ok((compacted, uncompacted_size))
    }

    /// Refuses cleanly on non-macOS hosts.
    #[cfg(not(target_os = "macos"))]
    pub fn build_compacted_triangle_blas(
        &self,
        _vertex_buf: &MetalBuffer,
        _vertex_stride: usize,
        _index_buf: &MetalBuffer,
        _triangle_count: usize,
    ) -> Result<(MetalAccelStruct, usize), SiliconError> {
        Err(SiliconError::UnsupportedPlatform(ErrorMsg::from_str_trunc(
            "Metal hardware ray tracing requires macOS",
        )))
    }

    #[cfg(target_os = "macos")]
    fn make_triangle_blas_descriptor(
        vertex_buf: Id,
        vertex_stride: usize,
        index_buf: Id,
        triangle_count: usize,
    ) -> Result<Id, SiliconError> {
        let geom_cls = cls(c"MTLAccelerationStructureTriangleGeometryDescriptor");
        let prim_cls = cls(c"MTLPrimitiveAccelerationStructureDescriptor");
        if geom_cls.is_null() || prim_cls.is_null() {
            return Err(SiliconError::MetalUnavailable(ErrorMsg::from_str_trunc(
                "Metal ray-tracing descriptor classes unavailable",
            )));
        }

        // SAFETY: `+descriptor` returns an autoreleased `MTLAccelerationStructureTriangleGeometryDescriptor*`.
        let geom: Id = unsafe { msg0(geom_cls, sel(c"descriptor")) };
        if geom.is_null() {
            return Err(SiliconError::MetalExecutionFailed(ErrorMsg::from_str_trunc(
                "MTLAccelerationStructureTriangleGeometryDescriptor::descriptor returned nil",
            )));
        }

        // SAFETY: The triangle descriptor accepts the live Metal vertex buffer.
        unsafe { msg1::<Id, ()>(geom, sel(c"setVertexBuffer:"), vertex_buf) };
        // SAFETY: The triangle descriptor takes the vertex offset as an NSUInteger.
        unsafe { msg1::<usize, ()>(geom, sel(c"setVertexBufferOffset:"), 0) };
        // SAFETY: The triangle descriptor takes the vertex stride as an NSUInteger.
        unsafe { msg1::<usize, ()>(geom, sel(c"setVertexStride:"), vertex_stride) };
        // Packed float3 is the default. setVertexFormat: only exists on macOS 13+.
        // SAFETY: The triangle descriptor accepts the live Metal index buffer.
        unsafe { msg1::<Id, ()>(geom, sel(c"setIndexBuffer:"), index_buf) };
        // SAFETY: The triangle descriptor takes the index offset as an NSUInteger.
        unsafe { msg1::<usize, ()>(geom, sel(c"setIndexBufferOffset:"), 0) };
        // SAFETY: UInt32 is a valid MTLIndexType for the triangle descriptor.
        unsafe { msg1::<usize, ()>(geom, sel(c"setIndexType:"), MTL_INDEX_TYPE_UINT32) };
        // SAFETY: The triangle descriptor takes the triangle count as an NSUInteger.
        unsafe { msg1::<usize, ()>(geom, sel(c"setTriangleCount:"), triangle_count) };
        // SAFETY: The triangle descriptor's opaque setter takes an Objective-C BOOL.
        unsafe { msg1::<Bool, ()>(geom, sel(c"setOpaque:"), YES) };

        // SAFETY: `+descriptor` returns an autoreleased `MTLPrimitiveAccelerationStructureDescriptor*`.
        let desc: Id = unsafe { msg0(prim_cls, sel(c"descriptor")) };
        if desc.is_null() {
            return Err(SiliconError::MetalExecutionFailed(ErrorMsg::from_str_trunc(
                "MTLPrimitiveAccelerationStructureDescriptor::descriptor returned nil",
            )));
        }
        // SAFETY: `geom` is a valid autoreleased `MTLAccelerationStructureTriangleGeometryDescriptor*`.
        let geom_arr = unsafe { ns_array_of_one(geom) };
        if geom_arr.is_null() {
            return Err(SiliconError::MetalExecutionFailed(ErrorMsg::from_str_trunc(
                "failed to create NSArray for BLAS geometry descriptor",
            )));
        }
        // SAFETY: `geom_arr` is a valid `NSArray` of one geometry descriptor.
        unsafe { msg1::<Id, ()>(desc, sel(c"setGeometryDescriptors:"), geom_arr) };
        Ok(desc)
    }

    /// Allocates and builds a hardware top-level acceleration structure (TLAS) over `blases` and
    /// `instance_buf` (`instance_count` tightly packed [`MtlInstanceDescriptor`] records), plus
    /// returns the reusable GPU scratch buffer for zero-allocation per-frame TLAS rebuilds.
    /// Rebuilds and dispatches must supply the same BLAS handles in the same order.
    #[cfg(target_os = "macos")]
    pub fn build_instance_tlas(
        &self,
        blases: &[&MetalAccelStruct],
        instance_buf: &MetalBuffer,
        instance_count: usize,
    ) -> Result<(MetalAccelStruct, MetalBuffer), SiliconError> {
        if !self.supports_raytracing() {
            return Err(SiliconError::UnsupportedPlatform(ErrorMsg::from_str_trunc(
                "Metal GPU reports supportsRaytracing == false",
            )));
        }
        let _pool = AutoreleasePool::new();
        let instances = self.validate_tlas_instances(blases, instance_buf, instance_count)?;
        let mut leases = SyncLeases::new();
        leases.bind(instance_buf)?;
        let array = ns_mutable_array();
        if array.is_null() {
            return Err(SiliconError::MetalExecutionFailed(ErrorMsg::from_str_trunc(
                "failed to allocate NSMutableArray for TLAS BLAS list",
            )));
        }
        for blas in blases {
            if blas.blases.is_some() {
                return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
                    "TLAS instance children must be bottom-level acceleration structures",
                )));
            }
            // SAFETY: The private mutable array retains each live BLAS on insertion.
            unsafe { array_add_object(array, blas.raw) };
        }
        // SAFETY: The enclosing pool owns the live array. Transfer a separate
        // +1 to the TLAS and release it on any intervening failure via OwnedId.
        let children = OwnedId(unsafe { retain(array) });
        let desc = self.make_tlas_descriptor(instances, &children)?;

        // SAFETY: `-accelerationStructureSizesWithDescriptor:` returns `MTLAccelerationStructureSizes`.
        let sizes: MtlAccelSizes = unsafe {
            msg1(self.raw_device(), sel(c"accelerationStructureSizesWithDescriptor:"), desc)
        };
        if sizes.acceleration_structure_size == 0 {
            return Err(SiliconError::MetalExecutionFailed(ErrorMsg::from_str_trunc(
                "TLAS accelerationStructureSizesWithDescriptor returned size 0",
            )));
        }

        // SAFETY: `-newAccelerationStructureWithSize:` returns an owned (+1) `id<MTLAccelerationStructure>`.
        let raw: Id = unsafe {
            msg1(
                self.raw_device(),
                sel(c"newAccelerationStructureWithSize:"),
                sizes.acceleration_structure_size,
            )
        };
        if raw.is_null() {
            return Err(SiliconError::MetalExecutionFailed(ErrorMsg::from_str_trunc(
                "newAccelerationStructureWithSize(TLAS) returned nil",
            )));
        }

        let scratch_len = sizes.build_scratch_buffer_size.max(64);
        let tlas = MetalAccelStruct {
            raw,
            blases: Some(children),
            size_bytes: sizes.acceleration_structure_size,
            scratch_bytes: scratch_len,
        };
        let scratch = self.new_buffer_shared(scratch_len)?;
        self.encode_and_wait_accel_build(tlas.raw, desc, &scratch)?;
        Ok((tlas, scratch))
    }

    /// Refuses cleanly on non-macOS hosts.
    #[cfg(not(target_os = "macos"))]
    pub fn build_instance_tlas(
        &self,
        _blases: &[&MetalAccelStruct],
        _instance_buf: &MetalBuffer,
        _instance_count: usize,
    ) -> Result<(MetalAccelStruct, MetalBuffer), SiliconError> {
        Err(SiliconError::UnsupportedPlatform(ErrorMsg::from_str_trunc(
            "Metal hardware ray tracing requires macOS",
        )))
    }

    /// Rebuilds an existing TLAS in-place into `cmd_buf` (non-blocking, used right before the
    /// hardware RT compute pass on the same command buffer for 120 Hz zero-bubble animation).
    ///
    /// # Safety
    /// `cmd_buf` must be a live uncommitted command buffer on this device with no active encoder.
    /// The caller must hold GPU leases on the validated instance and scratch buffers through
    /// command completion, or discard the command without committing it.
    #[cfg(target_os = "macos")]
    // SAFETY: Both callers lease inputs and scratch before encoding and retain
    // the leases through completion or discard the uncommitted command.
    pub(crate) unsafe fn encode_tlas_rebuild_on_cmd_buf(
        &self,
        cmd_buf: Id,
        tlas: &MetalAccelStruct,
        instances: ValidatedInstances<'_>,
        scratch: &MetalBuffer,
    ) -> Result<(), SiliconError> {
        if cmd_buf.is_null() {
            return Err(SiliconError::MetalExecutionFailed(ErrorMsg::from_str_trunc(
                "TLAS rebuild requires a live command buffer",
            )));
        }
        instances.instance_buf.check_gpu_bind()?;
        scratch.check_gpu_bind()?;
        let children = tlas.validate_blases(instances.blases)?;
        if core::ptr::eq(instances.instance_buf, scratch) {
            return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
                "TLAS rebuild cannot use scratch storage as instance input",
            )));
        }
        let desc = self.make_tlas_descriptor(instances, children)?;
        // The rebuild may describe more instances than the original allocation.
        // SAFETY: `desc` is the live Metal instance descriptor for this build.
        let sizes: MtlAccelSizes = unsafe {
            msg1(self.raw_device(), sel(c"accelerationStructureSizesWithDescriptor:"), desc)
        };
        if !sizes.fits_build(tlas.size_bytes(), scratch.len_bytes()) {
            return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
                "TLAS rebuild requires sufficient destination and scratch storage",
            )));
        }
        // SAFETY: `cmd_buf` is a live `id<MTLCommandBuffer>`.
        let enc: Id = unsafe { msg0(cmd_buf, sel(c"accelerationStructureCommandEncoder")) };
        if enc.is_null() {
            return Err(SiliconError::MetalExecutionFailed(ErrorMsg::from_str_trunc(
                "accelerationStructureCommandEncoder returned nil",
            )));
        }
        let _encoding = Encoder(enc);
        // SAFETY: `tlas.raw`, `desc`, and `scratch` are valid live Metal objects sized for this TLAS.
        unsafe {
            msg4::<Id, Id, Id, usize, ()>(
                enc,
                sel(c"buildAccelerationStructure:descriptor:scratchBuffer:scratchBufferOffset:"),
                tlas.raw,
                desc,
                scratch.raw_buffer(),
                0,
            );
        }
        Ok(())
    }

    #[cfg(target_os = "macos")]
    pub(crate) fn validate_tlas_instances<'a>(
        &self,
        blases: &'a [&'a MetalAccelStruct],
        instance_buf: &'a MetalBuffer,
        instance_count: usize,
    ) -> Result<ValidatedInstances<'a>, SiliconError> {
        self.validate_buffer_device(instance_buf)?;
        for blas in blases {
            // SAFETY: Each borrowed acceleration structure retains its Metal resource.
            let owner: Id = unsafe { msg0(blas.raw, sel(c"device")) };
            if owner != self.raw_device() {
                return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
                    "TLAS child belongs to a different Metal device",
                )));
            }
        }
        if !valid_indices(
            instance_buf.try_borrow_slice::<u8>()?.as_ref(),
            instance_count,
            core::mem::size_of::<MtlInstanceDescriptor>(),
            blases.len(),
        ) {
            return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
                "TLAS requires nonempty, complete instances with in-bounds BLAS indices",
            )));
        }
        Ok(ValidatedInstances { blases, instance_buf, instance_count })
    }

    #[cfg(target_os = "macos")]
    fn make_tlas_descriptor(
        &self,
        instances: ValidatedInstances<'_>,
        children: &OwnedId,
    ) -> Result<Id, SiliconError> {
        let ValidatedInstances { instance_buf, instance_count, .. } = instances;
        let inst_cls = cls(c"MTLInstanceAccelerationStructureDescriptor");
        if inst_cls.is_null() {
            return Err(SiliconError::MetalUnavailable(ErrorMsg::from_str_trunc(
                "MTLInstanceAccelerationStructureDescriptor class unavailable",
            )));
        }
        // SAFETY: `+descriptor` returns an autoreleased `MTLInstanceAccelerationStructureDescriptor*`.
        let desc: Id = unsafe { msg0(inst_cls, sel(c"descriptor")) };
        if desc.is_null() {
            return Err(SiliconError::MetalExecutionFailed(ErrorMsg::from_str_trunc(
                "MTLInstanceAccelerationStructureDescriptor::descriptor returned nil",
            )));
        }
        // SAFETY: Both callers pass the retained array matching the validated instance indices.
        unsafe { msg1::<Id, ()>(desc, sel(c"setInstancedAccelerationStructures:"), children.0) };
        // SAFETY: `instance_buf` is the live Metal buffer containing the instance descriptors.
        unsafe { msg1::<Id, ()>(desc, sel(c"setInstanceDescriptorBuffer:"), instance_buf.raw_buffer()) };
        // SAFETY: The instance descriptor starts at byte zero in `instance_buf`.
        unsafe { msg1::<usize, ()>(desc, sel(c"setInstanceDescriptorBufferOffset:"), 0) };
        // SAFETY: The instance descriptor takes the instance count as an NSUInteger.
        unsafe { msg1::<usize, ()>(desc, sel(c"setInstanceCount:"), instance_count) };
        // SAFETY: PreferFastBuild is a valid usage option for this descriptor.
        unsafe { msg1::<usize, ()>(desc, sel(c"setUsage:"), MTL_ACCEL_USAGE_PREFER_FAST_BUILD) };
        Ok(desc)
    }

    #[cfg(target_os = "macos")]
    fn blas_sizes(&self, desc: Id) -> Result<(usize, usize), SiliconError> {
        // SAFETY: `-accelerationStructureSizesWithDescriptor:` returns `MTLAccelerationStructureSizes`.
        let sizes: MtlAccelSizes = unsafe {
            msg1(self.raw_device(), sel(c"accelerationStructureSizesWithDescriptor:"), desc)
        };
        if sizes.acceleration_structure_size == 0 {
            return Err(SiliconError::MetalExecutionFailed(ErrorMsg::from_str_trunc(
                "BLAS accelerationStructureSizesWithDescriptor returned size 0",
            )));
        }
        Ok((sizes.acceleration_structure_size, sizes.build_scratch_buffer_size.max(64)))
    }

    #[cfg(target_os = "macos")]
    fn build_accel_from_descriptor(&self, desc: Id) -> Result<MetalAccelStruct, SiliconError> {
        let (size_bytes, scratch_bytes) = self.blas_sizes(desc)?;
        // SAFETY: `-newAccelerationStructureWithSize:` returns an owned (+1) `id<MTLAccelerationStructure>`.
        let raw: Id = unsafe {
            msg1(
                self.raw_device(),
                sel(c"newAccelerationStructureWithSize:"),
                size_bytes,
            )
        };
        if raw.is_null() {
            return Err(SiliconError::MetalExecutionFailed(ErrorMsg::from_str_trunc(
                "newAccelerationStructureWithSize(BLAS) returned nil",
            )));
        }
        let accel = MetalAccelStruct {
            raw,
            blases: None,
            size_bytes,
            scratch_bytes,
        };
        let scratch = self.new_buffer_shared(scratch_bytes)?;
        self.encode_and_wait_accel_build(accel.raw, desc, &scratch)?;
        Ok(accel)
    }

    #[cfg(target_os = "macos")]
    fn encode_and_wait_accel_build(
        &self,
        accel: Id,
        desc: Id,
        scratch: &MetalBuffer,
    ) -> Result<(), SiliconError> {
        let mut leases = SyncLeases::new();
        leases.bind(scratch)?;
        // SAFETY: `self.raw_queue()` is a live `id<MTLCommandQueue>`.
        let cmd_buf: Id = unsafe { msg0(self.raw_queue(), sel(c"commandBuffer")) };
        if cmd_buf.is_null() {
            return Err(SiliconError::MetalExecutionFailed(ErrorMsg::from_str_trunc(
                "commandBuffer returned nil during acceleration structure build",
            )));
        }
        // SAFETY: `cmd_buf` is a live `id<MTLCommandBuffer>`.
        let enc: Id = unsafe { msg0(cmd_buf, sel(c"accelerationStructureCommandEncoder")) };
        if enc.is_null() {
            return Err(SiliconError::MetalExecutionFailed(ErrorMsg::from_str_trunc(
                "accelerationStructureCommandEncoder returned nil",
            )));
        }
        let encoding = Encoder(enc);
        // SAFETY: Encoding hardware BVH build on valid acceleration structure and scratch buffer.
        unsafe {
            msg4::<Id, Id, Id, usize, ()>(
                enc,
                sel(c"buildAccelerationStructure:descriptor:scratchBuffer:scratchBufferOffset:"),
                accel,
                desc,
                scratch.raw_buffer(),
                0,
            );
        }
        drop(encoding);
        // SAFETY: The encoder has ended and `cmd_buf` is live and ready to submit.
        unsafe { msg0::<()>(cmd_buf, sel(c"commit")) };
        // SAFETY: `cmd_buf` is live and has been committed.
        unsafe { msg0::<()>(cmd_buf, sel(c"waitUntilCompleted")) };
        // SAFETY: `-status` returns `MTLCommandBufferStatus` (`4` == Completed).
        let status: usize = unsafe { msg0(cmd_buf, sel(c"status")) };
        if status != MTL_COMMAND_BUFFER_STATUS_COMPLETED {
            // SAFETY: `-error` returns an autoreleased `NSError*` or nil.
            let err_obj: Id = unsafe { msg0(cmd_buf, sel(c"error")) };
            // SAFETY: `err_obj` is nil or the completed command's live NSError in this pool.
            let msg = unsafe { error_description(err_obj, "Metal accel build failed") };
            return Err(SiliconError::MetalExecutionFailed(msg));
        }
        Ok(())
    }
}

#[test]
fn blas_checks_complete_triangles_and_last_strided_vertex() {
    let mut indices = [0u8; 13];
    indices[8..12].copy_from_slice(&2u32.to_ne_bytes());
    assert!(validate_triangles(44, 16, &indices, 1).is_ok());
    assert!(validate_triangles(43, 16, &indices, 1).is_err());
    assert!(validate_triangles(44, 13, &indices, 1).is_err());
    assert!(validate_triangles(44, 16, &indices[..11], 1).is_err());
    assert!(validate_triangles(44, 16, &indices, usize::MAX).is_err());
    assert!(validate_triangles(44, 16, &indices, 0).is_err());
}

#[test]
fn tlas_checks_every_instance_and_rebuild_capacity() {
    let mut instances = [0u8; 128];
    instances[124..].copy_from_slice(&1u32.to_ne_bytes());
    assert!(valid_indices(&instances, 1, 64, 1));
    assert!(!valid_indices(&instances, 2, 64, 1));
    assert!(valid_indices(&instances, 2, 64, 2));
    assert!(!valid_indices(&instances[..127], 2, 64, 2));
    assert!(!valid_indices(&instances, usize::MAX, 64, 2));
    let sizes = MtlAccelSizes {
        acceleration_structure_size: 256,
        build_scratch_buffer_size: 128,
        refit_scratch_buffer_size: 0,
    };
    assert!(sizes.fits_build(256, 128));
    assert!(!sizes.fits_build(255, 128));
    assert!(!sizes.fits_build(256, 127));
}
