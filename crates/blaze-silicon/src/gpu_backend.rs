//! Bounded bstd GPU capability backed by shared Metal buffers and live command buffers.

use bstd::gpu::{
    AccelStructId, BindingAccess, GpuBackend, GpuBufId, GpuDispatchKind, GpuDispatchNeed,
    GpuDispatchOutcome, GpuDispatchStatus, GpuError, GpuLimits, MAX_SAFE_BINDINGS, MAX_UNIFORM_BYTES,
    SafeKernelRef, SubmissionId,
};
use bstd::int::Int;
use bstd::machine::{Handler, Perform};
use bstd::vec::FixedVec;
use blaze_core::lock::Lock;
use blaze_text::{PutDisplay, Writes};
use core::sync::atomic::{AtomicU32, Ordering};

use crate::error::{ErrorMsg, SiliconError};
use crate::metal::{
    MetalBuffer, MetalDevice, MetalDispatchTiming, MetalInFlightCmd, MetalKernel,
    MetalLanguageVersion, MetalPipelineCache, MetalPipelineCacheStats, MetalSlotBinding,
    MetalUniformBinding,
};
use crate::rt::MetalAccelStruct;

pub const MAX_METAL_BUFFERS: usize = 256;
pub const MAX_METAL_ACCELS: usize = 32;
pub const MAX_METAL_SUBMISSIONS: usize = 64;
pub const MAX_METAL_KERNELS: usize = 64;

static NEXT_BACKEND_ID: AtomicU32 = AtomicU32::new(1);

/// Resources and deterministic fuel policy granted to a Metal backend.
#[derive(Clone, Copy)]
pub struct MetalBackendConfig {
    pub limits: GpuLimits,
    pub vram_quota_bytes: u64,
    pub fuel_per_workgroup: u64,
    pub pipeline_cache: Option<MetalPipelineCache>,
}

impl MetalBackendConfig {
    pub const fn new(limits: GpuLimits, vram_quota_bytes: u64, fuel_per_workgroup: u64) -> Self {
        Self { limits, vram_quota_bytes, fuel_per_workgroup, pipeline_cache: None }
    }

    pub const fn with_pipeline_cache(mut self, cache: MetalPipelineCache) -> Self {
        self.pipeline_cache = Some(cache);
        self
    }
}

impl Default for MetalBackendConfig {
    fn default() -> Self {
        Self::new(GpuLimits::DEFAULT, GpuLimits::DEFAULT.max_buffer_bytes, 1)
    }
}

/// Associates host-trusted MSL and a uniform binding slot with verified kernel metadata.
pub struct MetalKernelSpec<'a> {
    pub kernel_ref: SafeKernelRef,
    pub msl_source: &'a str,
    pub entry_name: &'a str,
    pub language_version: MetalLanguageVersion,
    pub uniform_slot: Option<u8>,
}

struct KernelSlot {
    verified: SafeKernelRef,
    uniform_slot: Option<u8>,
    kernel: MetalKernel,
}

struct BufferSlot {
    id: GpuBufId,
    buffer: MetalBuffer,
}

struct AccelSlot {
    id: AccelStructId,
    accel: MetalAccelStruct,
}

enum SubmissionWork {
    Command {
        cmd: MetalInFlightCmd,
        fuel: u64,
        bytes: u64,
    },
    FuelExhausted,
    Rejected(SiliconError),
}

struct SubmissionSlot {
    id: SubmissionId,
    work: SubmissionWork,
}

struct MetalBackendState {
    // Drop outstanding command buffers before shared buffers when the backend is destroyed.
    submissions: [Option<SubmissionSlot>; MAX_METAL_SUBMISSIONS],
    buffers: [Option<BufferSlot>; MAX_METAL_BUFFERS],
    accels: [Option<AccelSlot>; MAX_METAL_ACCELS],
    kernels: [Option<KernelSlot>; MAX_METAL_KERNELS],
    backend_id: u32,
    local_seq: u32,
    vram_bytes: u64,
    live_buffers: u32,
    live_accels: u32,
    in_flight_dma: u32,
    total_dispatches: u64,
    total_gpu_fuel_used: u64,
    total_vram_bytes_ms: u64,
    archive_hits: u64,
    archive_misses: u64,
    last_timing: Option<MetalDispatchTiming>,
    last_error: Option<SiliconError>,
}

impl MetalBackendState {
    const fn new(backend_id: u32) -> Self {
        Self {
            submissions: [const { None }; MAX_METAL_SUBMISSIONS],
            buffers: [const { None }; MAX_METAL_BUFFERS],
            accels: [const { None }; MAX_METAL_ACCELS],
            kernels: [const { None }; MAX_METAL_KERNELS],
            backend_id,
            local_seq: 0,
            vram_bytes: 0,
            live_buffers: 0,
            live_accels: 0,
            in_flight_dma: 0,
            total_dispatches: 0,
            total_gpu_fuel_used: 0,
            total_vram_bytes_ms: 0,
            archive_hits: 0,
            archive_misses: 0,
            last_timing: None,
            last_error: None,
        }
    }

    fn next_id(&mut self) -> Result<u64, GpuError> {
        self.local_seq = self.local_seq.checked_add(1).ok_or(GpuError::BackendTableFull {
            table: "Metal resource identifiers",
            capacity: u32::MAX.widen_to(),
        })?;
        Ok((u64::from(self.backend_id) << 32) | u64::from(self.local_seq))
    }

    fn unavailable_buffer(&mut self, id: GpuBufId) -> GpuError {
        self.last_error = Some(SiliconError::MetalBufferFailed(ErrorMsg::from_text(|out| {
            out.str("Metal buffer ").show(&id.raw())
                .str(" is reserved for an outstanding hardware operation")
        })));
        GpuError::UnknownBuffer { buf_id: id }
    }
}

/// Live Metal implementation of the bstd GPU capability. Register shaders only from a trusted host.
/// Shaders must access only declared resources and stay within their bounds.
/// Use `GpuBuf::with_unified_slice` or `GpuBuf::with_unified_slice_mut` for
/// zero-copy access. Guard-returning APIs depend on public release-by-ID
/// hooks and return `GpuError::NotUnifiedMemory` even on unified hardware.
pub struct MetalGpuBackend {
    state: Lock<MetalBackendState>,
    device: MetalDevice,
    config: MetalBackendConfig,
    has_unified_memory: bool,
}

impl MetalGpuBackend {
    pub fn open(config: MetalBackendConfig) -> Result<Self, SiliconError> {
        Self::from_device(MetalDevice::system_default()?, config)
    }

    pub fn from_device(device: MetalDevice, mut config: MetalBackendConfig) -> Result<Self, SiliconError> {
        config.limits.validate().map_err(|error| {
            SiliconError::InvalidArgument(ErrorMsg::from_text(|out| {
                out.str("Metal limits: ").put_display(&error)
            }))
        })?;
        if config.fuel_per_workgroup == 0 {
            return Err(invalid("Metal fuel per workgroup must be nonzero"));
        }
        config.limits.supports_hw_ray_tracing &= device.supports_raytracing();
        let has_unified_memory = device.info().has_unified_memory;
        // Zero marks exhaustion so a backend prefix is never reissued.
        let backend_id = NEXT_BACKEND_ID
            .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |id| {
                (id != 0).then(|| id.wrapping_add(1))
            })
            .map_err(|id| SiliconError::InvalidArgument(ErrorMsg::from_fmt(format_args!(
                "Metal backend identifiers exhausted at reserved ID {id}"
            ))))?;
        Ok(Self {
            #[blaze::lock_exception(
                tried = "claimed",
                why = "GpuBackend uses shared references, and submitting work must update command slots and buffer reservations together"
            )]
            state: Lock::new("blaze_silicon.metal_backend", MetalBackendState::new(backend_id)),
            device,
            config,
            has_unified_memory,
        })
    }

    pub const fn device(&self) -> &MetalDevice {
        &self.device
    }

    pub const fn has_unified_memory(&self) -> bool {
        self.has_unified_memory
    }

    pub const fn limits(&self) -> GpuLimits {
        self.config.limits
    }

    pub fn register_msl_kernel(
        &self,
        spec: &MetalKernelSpec<'_>,
    ) -> Result<Option<MetalPipelineCacheStats>, SiliconError> {
        if spec.uniform_slot.is_some_and(|slot| usize::from(slot) >= MAX_SAFE_BINDINGS) {
            return Err(invalid("Metal uniform slot exceeds bstd's binding range"));
        }
        if (spec.kernel_ref.uniform_schema_hash() != 0) != spec.uniform_slot.is_some() {
            return Err(invalid("Metal uniform slot must match the verified kernel's uniform schema"));
        }
        let mut state = self.state.lock();
        if state.kernels.iter().flatten().any(|entry| {
            entry.verified.kernel_id() == spec.kernel_ref.kernel_id()
        }) {
            return Err(invalid("Metal kernel ID is already registered"));
        }
        let entry = vacant(&mut state.kernels, "Metal kernels")
            .map_err(|error| SiliconError::InvalidArgument(ErrorMsg::from_fmt(format_args!(
                "Metal kernel registration: {error}"
            ))))?;
        match self.compile_kernel(spec) {
            Ok((kernel, stats)) => {
                *entry = Some(KernelSlot {
                    verified: spec.kernel_ref,
                    uniform_slot: spec.uniform_slot,
                    kernel,
                });
                if let Some(stats) = stats {
                    if stats.cache_hit {
                        state.archive_hits = state.archive_hits.saturating_add(1);
                    } else {
                        state.archive_misses = state.archive_misses.saturating_add(1);
                    }
                }
                Ok(stats)
            }
            Err(error) => {
                state.last_error = Some(error);
                Err(error)
            }
        }
    }

    fn compile_kernel(
        &self,
        spec: &MetalKernelSpec<'_>,
    ) -> Result<(MetalKernel, Option<MetalPipelineCacheStats>), SiliconError> {
        let (kernel, stats) = match &self.config.pipeline_cache {
            Some(cache) => {
                if cache.language_version() != spec.language_version {
                    return Err(invalid("Metal pipeline cache and shader language versions differ"));
                }
                let (kernel, stats) =
                    cache.compile_with_stats(&self.device, spec.msl_source, spec.entry_name)?;
                (kernel, Some(stats))
            }
            None => (
                self.device.compile_msl_with_version(
                    spec.msl_source,
                    spec.entry_name,
                    spec.language_version,
                )?,
                None,
            ),
        };
        let threads = spec.kernel_ref.workgroup_size().into_iter()
            .try_fold(1u64, |count, axis| count.checked_mul(u64::from(axis)));
        let max = kernel.max_total_threads_per_threadgroup().widen_to::<u64>();
        if threads.map_or(true, |count| count > max) {
            return Err(invalid("verified workgroup exceeds the Metal pipeline's thread limit"));
        }
        Ok((kernel, stats))
    }

    pub fn total_dispatches(&self) -> u64 {
        self.state.lock().total_dispatches
    }

    pub fn total_gpu_fuel_used(&self) -> u64 {
        self.state.lock().total_gpu_fuel_used
    }

    pub fn total_vram_bytes_ms(&self) -> u64 {
        self.state.lock().total_vram_bytes_ms
    }

    pub fn archive_hits(&self) -> u64 {
        self.state.lock().archive_hits
    }

    pub fn archive_misses(&self) -> u64 {
        self.state.lock().archive_misses
    }

    pub fn last_timing(&self) -> Option<MetalDispatchTiming> {
        self.state.lock().last_timing
    }

    pub fn last_error(&self) -> Option<SiliconError> {
        self.state.lock().last_error
    }

    fn vram_limit(&self, max_buffer_bytes: u64) -> u64 {
        max_buffer_bytes.min(self.config.limits.max_buffer_bytes).min(self.config.vram_quota_bytes)
    }
}

fn invalid(message: &str) -> SiliconError {
    SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(message))
}

fn buffer(buffers: &[Option<BufferSlot>], id: GpuBufId) -> Result<&BufferSlot, GpuError> {
    buffers.iter().flatten().find(|slot| slot.id == id)
        .ok_or(GpuError::UnknownBuffer { buf_id: id })
}

fn vacant<'a, T>(
    slots: &'a mut [Option<T>],
    table: &'static str,
) -> Result<&'a mut Option<T>, GpuError> {
    let capacity = slots.len();
    slots.iter_mut().find(|slot| slot.is_none())
        .ok_or(GpuError::BackendTableFull { table, capacity })
}

fn host_len(byte_len: u64) -> Result<usize, GpuError> {
    let Ok(len) = isize::try_from(byte_len) else {
        return Err(GpuError::OutOfMemory { asked: byte_len });
    };
    Ok(len.unsigned_abs())
}

fn check_length(expected: usize, actual: usize) -> Result<(), GpuError> {
    if expected != actual {
        return Err(GpuError::LengthMismatch { expected, actual });
    }
    Ok(())
}

fn checked_vram(used: u64, asked: u64, limit: u64) -> Result<u64, GpuError> {
    used.checked_add(asked)
        .filter(|&next| next <= limit)
        .ok_or(GpuError::BufferQuotaExceeded { limit, used, asked })
}

impl GpuBackend for MetalGpuBackend {
    fn alloc_vram(&self, byte_len: u64, max_buffer_bytes: u64) -> Result<GpuBufId, GpuError> {
        // Metal rejects zero-length MTLBuffers.
        if byte_len == 0 {
            return Err(GpuError::OutOfMemory { asked: byte_len });
        }
        let len = host_len(byte_len)?;
        let mut state = self.state.lock();
        let vram_bytes = checked_vram(
            state.vram_bytes,
            byte_len,
            self.vram_limit(max_buffer_bytes),
        )?;
        let id = GpuBufId::from_raw(state.next_id()?);
        let entry = vacant(&mut state.buffers, "Metal buffers")?;
        match self.device.new_buffer_shared(len) {
            Ok(buffer) => {
                *entry = Some(BufferSlot { id, buffer });
                state.vram_bytes = vram_bytes;
                state.live_buffers += 1;
                Ok(id)
            }
            Err(error) => {
                state.last_error = Some(error);
                Err(GpuError::OutOfMemory { asked: byte_len })
            }
        }
    }

    fn free_vram(&self, id: GpuBufId, byte_len: u64) -> Result<(), GpuError> {
        let mut state = self.state.lock();
        let entry = state.buffers.iter_mut()
            .find(|entry| matches!(entry, Some(slot) if slot.id == id))
            .ok_or(GpuError::UnknownBuffer { buf_id: id })?;
        let slot = entry.as_ref().ok_or(GpuError::UnknownBuffer { buf_id: id })?;
        if slot.buffer.has_active_host_borrow() {
            return Err(GpuError::BufferHostBorrowed { buf_id: id });
        }
        if slot.buffer.is_gpu_in_flight() {
            return Err(state.unavailable_buffer(id));
        }
        let len = slot.buffer.len_bytes();
        check_length(len, host_len(byte_len)?)?;
        drop(entry.take());
        state.vram_bytes -= len.widen_to::<u64>();
        state.live_buffers -= 1;
        Ok(())
    }

    fn write_vram(&self, id: GpuBufId, bytes: &[u8]) -> Result<(), GpuError> {
        let mut guard = self.state.lock();
        let state = &mut *guard;
        let slot = buffer(&state.buffers, id)?;
        if slot.buffer.has_active_host_borrow() {
            return Err(GpuError::BufferHostBorrowed { buf_id: id });
        }
        if slot.buffer.is_gpu_in_flight() {
            return Err(state.unavailable_buffer(id));
        }
        check_length(slot.buffer.len_bytes(), bytes.len())?;
        let mut dst = slot.buffer.try_borrow_mut_slice::<u8>().map_err(|error| {
            state.last_error = Some(error);
            GpuError::BufferHostBorrowed { buf_id: id }
        })?;
        dst.as_mut().copy_from_slice(bytes);
        Ok(())
    }

    fn read_vram(&self, id: GpuBufId, dst: &mut [u8]) -> Result<(), GpuError> {
        let mut guard = self.state.lock();
        let state = &mut *guard;
        let slot = buffer(&state.buffers, id)?;
        if slot.buffer.is_host_mut_borrowed() {
            return Err(GpuError::BufferHostBorrowed { buf_id: id });
        }
        if slot.buffer.is_gpu_in_flight() {
            return Err(state.unavailable_buffer(id));
        }
        check_length(slot.buffer.len_bytes(), dst.len())?;
        // The copy completes under the backend lock. No host view escapes to
        // require an exclusive reclaim before this buffer's next submission.
        let bytes = slot.buffer.try_borrow_slice::<u8>().map_err(|error| {
            state.last_error = Some(error);
            GpuError::BufferHostBorrowed { buf_id: id }
        })?;
        dst.copy_from_slice(&bytes);
        Ok(())
    }

    fn build_accel_struct(
        &self,
        geometry_id: GpuBufId,
        primitive_count: u32,
        max_buffer_bytes: u64,
    ) -> Result<(AccelStructId, u64), GpuError> {
        if !self.config.limits.supports_hw_ray_tracing || !self.device.supports_raytracing() {
            return Err(GpuError::RayTracingUnsupported);
        }
        if primitive_count == 0 {
            return Err(GpuError::EmptyGeometry);
        }
        let vertices = primitive_count.checked_mul(3).ok_or(GpuError::EmptyGeometry)?;
        let index_bytes = u64::from(vertices) * 4;
        let mut guard = self.state.lock();
        let state = &mut *guard;
        let geometry = &buffer(&state.buffers, geometry_id)?.buffer;
        if geometry.len_bytes().widen_to::<u64>() < u64::from(primitive_count) * 36 {
            return Err(GpuError::EmptyGeometry);
        }
        if geometry.has_active_host_borrow() {
            return Err(GpuError::BufferHostBorrowed { buf_id: geometry_id });
        }
        if geometry.is_gpu_in_flight() {
            return Err(state.unavailable_buffer(geometry_id));
        }
        let limit = self.vram_limit(max_buffer_bytes);
        checked_vram(state.vram_bytes, index_bytes, limit)?;
        let mut indices = self.device.new_buffer_shared(host_len(index_bytes)?)
            .map_err(|error| {
                state.last_error = Some(error);
                GpuError::OutOfMemory { asked: index_bytes }
            })?;
        let (bvh_bytes, scratch_bytes) = self.device
            .triangle_blas_sizes(geometry, &indices, primitive_count)
            .map_err(|error| {
                state.last_error = Some(error);
                GpuError::OutOfMemory { asked: index_bytes }
            })?;
        let peak_bytes = index_bytes.checked_add(bvh_bytes.widen_to())
            .and_then(|bytes| bytes.checked_add(scratch_bytes.widen_to()))
            .ok_or(GpuError::OutOfMemory { asked: u64::MAX })?;
        checked_vram(state.vram_bytes, peak_bytes, limit)?;
        let words = indices.try_as_mut_slice::<u32>().map_err(|error| {
            state.last_error = Some(error);
            GpuError::OutOfMemory { asked: index_bytes }
        })?;
        for (dst, index) in words.iter_mut().zip(0..vertices) {
            *dst = index;
        }
        let built = self.device.build_triangle_blas(geometry, 12, &indices, primitive_count.widen_to());
        let accel = match built {
            Ok(accel) => accel,
            Err(error) => {
                state.last_error = Some(error);
                return Err(GpuError::OutOfMemory { asked: peak_bytes });
            }
        };
        let byte_len = accel.size_bytes().widen_to::<u64>();
        let vram_bytes = checked_vram(state.vram_bytes, byte_len, limit)?;
        let id = AccelStructId::from_raw(state.next_id()?);
        *vacant(&mut state.accels, "Metal acceleration structures")? = Some(AccelSlot { id, accel });
        state.vram_bytes = vram_bytes;
        state.live_accels += 1;
        Ok((id, byte_len))
    }

    fn free_accel_struct(&self, id: AccelStructId, byte_len: u64) -> Result<(), GpuError> {
        let mut state = self.state.lock();
        let entry = state.accels.iter_mut()
            .find(|slot| matches!(slot, Some(entry) if entry.id == id))
            .ok_or(GpuError::UnknownAccelStruct { accel_id: id })?;
        let len = entry.as_ref().ok_or(GpuError::UnknownAccelStruct { accel_id: id })?
            .accel.size_bytes();
        check_length(len, host_len(byte_len)?)?;
        drop(entry.take());
        state.vram_bytes -= len.widen_to::<u64>();
        state.live_accels -= 1;
        Ok(())
    }

    fn submit_need(&self, need: GpuDispatchNeed) -> Result<SubmissionId, GpuError> {
        let mut state = self.state.lock();
        self.submit_locked(&mut state, &need)
    }

    fn complete_submission(&self, id: SubmissionId) -> Result<GpuDispatchOutcome, GpuError> {
        let mut state = self.state.lock();
        Self::complete_locked(&mut state, id)
    }

    fn vram_bytes(&self) -> u64 {
        self.state.lock().vram_bytes
    }

    fn live_buffers(&self) -> u32 {
        self.state.lock().live_buffers
    }

    fn live_accel_structs(&self) -> u32 {
        self.state.lock().live_accels
    }

    fn in_flight_dma(&self) -> u32 {
        self.state.lock().in_flight_dma
    }

    // #4004's guard constructors are private and their release hooks are
    // callable by ID. Leave both legacy acquisition and release at the trait
    // defaults. Only the scoped callbacks can pin a Metal allocation.
    fn with_unified_bytes<R>(
        &self,
        id: GpuBufId,
        byte_len: u64,
        f: impl FnOnce(&[u8]) -> R,
    ) -> Result<R, GpuError>
    where
        Self: Sized,
    {
        let lease = self.reserve_host(id, byte_len, HostAccess::Read)?;
        // SAFETY: reserve_read checked the initialized, non-null u8 extent.
        // The lease pins the independent MTLBuffer allocation and excludes
        // writers through f. R cannot borrow the callback argument.
        Ok(f(unsafe { core::slice::from_raw_parts(lease.ptr, lease.len) }))
    }

    fn with_unified_bytes_mut<R>(
        &self,
        id: GpuBufId,
        byte_len: u64,
        f: impl FnOnce(&mut [u8]) -> R,
    ) -> Result<R, GpuError>
    where
        Self: Sized,
    {
        let lease = self.reserve_host(id, byte_len, HostAccess::Write)?;
        // SAFETY: reserve_write checked the initialized u8 extent and
        // excludes all other host and device access until this lease drops.
        // f receives the only view, which cannot escape through R.
        Ok(f(unsafe { core::slice::from_raw_parts_mut(lease.ptr, lease.len) }))
    }
}

enum HostAccess {
    Read,
    Write,
}

struct HostLease<'a> {
    backend: &'a MetalGpuBackend,
    id: GpuBufId,
    access: HostAccess,
    ptr: *mut u8,
    len: usize,
}

impl Drop for HostLease<'_> {
    fn drop(&mut self) {
        let state = self.backend.state.lock();
        // free_vram rejects reserved slots and IDs never repeat.
        if let Ok(slot) = buffer(&state.buffers, self.id) {
            // SAFETY: each private lease owns exactly one matching reservation.
            // The callback has ended (including unwind) before this drop runs.
            unsafe {
                match self.access {
                    HostAccess::Read => slot.buffer.release_read(),
                    HostAccess::Write => slot.buffer.release_write(),
                }
            }
        }
    }
}

impl MetalGpuBackend {
    fn reserve_host(
        &self,
        id: GpuBufId,
        byte_len: u64,
        access: HostAccess,
    ) -> Result<HostLease<'_>, GpuError> {
        if !self.has_unified_memory {
            return Err(GpuError::NotUnifiedMemory);
        }
        let mut state = self.state.lock();
        let slot = buffer(&state.buffers, id)?;
        if slot.buffer.is_gpu_in_flight() {
            return Err(state.unavailable_buffer(id));
        }
        check_length(slot.buffer.len_bytes(), host_len(byte_len)?)?;
        let reservation = match access {
            HostAccess::Read => slot.buffer.reserve_read::<u8>(),
            HostAccess::Write => slot.buffer.reserve_write::<u8>(),
        };
        let (ptr, len) = reservation.map_err(|error| {
            state.last_error = Some(error);
            GpuError::BufferHostBorrowed { buf_id: id }
        })?;
        // Release the state lock before calling user code. Nested reads are
        // legal and conflicting operations must return an error without waiting.
        Ok(HostLease { backend: self, id, access, ptr, len })
    }

    fn submit_locked(
        &self,
        state: &mut MetalBackendState,
        need: &GpuDispatchNeed,
    ) -> Result<SubmissionId, GpuError> {
        need.validate(&self.config.limits)?;
        for (index, binding) in need.bindings.iter().enumerate() {
            let Some(binding) = binding else { continue };
            if need.bindings.iter().take(index).flatten().any(|previous| {
                previous.buf_id == binding.buf_id
                    && (previous.access == BindingAccess::ReadWrite
                        || binding.access == BindingAccess::ReadWrite)
            }) {
                return Err(GpuError::DuplicateBindingSlot { slot: binding.slot });
            }
        }
        if need.kind == GpuDispatchKind::RayQuery {
            return Err(GpuError::RayTracingUnsupported);
        }
        let id = SubmissionId::from_raw(state.next_id()?);
        let kernel = state.kernels.iter().flatten()
            .find(|entry| entry.verified.kernel_id() == need.kernel_id
                && entry.verified.safety_cert_digest() == need.safety_cert_digest)
            .ok_or(GpuError::UnverifiedKernel { kernel_id: need.kernel_id })?;
        let schema = kernel.verified.uniform_schema_hash();
        if schema != need.uniform_schema_hash {
            return Err(GpuError::UniformSchemaMismatch { expected: schema, actual: need.uniform_schema_hash });
        }
        if kernel.verified.workgroup_size() != need.workgroup_size {
            return Err(GpuError::InvalidWorkgroupSize {
                kernel_id: need.kernel_id,
                workgroup_size: need.workgroup_size,
            });
        }
        let max_fuel = u64::from(kernel.verified.max_gpu_fuel());
        if need.gpu_fuel_budget > max_fuel {
            return Err(GpuError::InvalidFuelBudget { requested: need.gpu_fuel_budget, max: max_fuel });
        }
        let uniform_len = usize::from(need.uniform_len);
        if uniform_len > MAX_UNIFORM_BYTES {
            return Err(GpuError::UniformTooLarge { max: MAX_UNIFORM_BYTES, actual: uniform_len });
        }
        let uniform = match kernel.uniform_slot {
            Some(_) if uniform_len == 0 => {
                return Err(GpuError::MissingUniform { expected_schema_hash: schema });
            }
            Some(slot) => Some(MetalUniformBinding { slot: usize::from(slot), bytes: need.uniform_slice() }),
            None if uniform_len != 0 => {
                return Err(GpuError::UniformTooLarge { max: 0, actual: uniform_len });
            }
            None => None,
        };
        let table_full = |capacity| GpuError::BackendTableFull {
            table: "Metal dispatch bindings",
            capacity,
        };
        let mut bindings = FixedVec::<_, MAX_SAFE_BINDINGS>::new();
        let mut refs = FixedVec::<_, MAX_SAFE_BINDINGS>::new();
        let mut bytes = 0u64;
        for binding in need.bindings.iter().flatten() {
            if kernel.uniform_slot == Some(binding.slot) {
                return Err(GpuError::DuplicateBindingSlot { slot: binding.slot });
            }
            let slot = buffer(&state.buffers, binding.buf_id)?;
            if slot.buffer.has_active_host_borrow() {
                return Err(GpuError::BufferHostBorrowed { buf_id: binding.buf_id });
            }
            check_length(slot.buffer.len_bytes(), host_len(binding.byte_len)?)?;
            bindings.push(MetalSlotBinding { slot: usize::from(binding.slot), buffer: &slot.buffer })
                .map_err(|full| table_full(full.cap))?;
            if !refs.as_slice().contains(&binding.buf_id) {
                refs.push(binding.buf_id).map_err(|full| table_full(full.cap))?;
                bytes = bytes.saturating_add(slot.buffer.len_bytes().widen_to());
            }
        }
        let fuel = need.total_workgroups()
            .and_then(|groups| groups.checked_mul(self.config.fuel_per_workgroup));
        let entry = vacant(&mut state.submissions, "Metal submissions")?;
        let work = if let Some(fuel) = fuel.filter(|&fuel| fuel <= need.gpu_fuel_budget) {
            let submitted = self.device.submit_indexed(
                &kernel.kernel,
                bindings.as_slice(),
                uniform,
                need.grid.map(|axis| axis.widen_to()),
                need.workgroup_size.map(|axis| axis.widen_to()),
            );
            drop(bindings);
            match submitted {
                Ok(cmd) => {
                    state.in_flight_dma += 1;
                    SubmissionWork::Command { cmd, fuel, bytes }
                }
                Err(error) => SubmissionWork::Rejected(error),
            }
        } else {
            SubmissionWork::FuelExhausted
        };
        *entry = Some(SubmissionSlot { id, work });
        Ok(id)
    }

    fn complete_locked(
        state: &mut MetalBackendState,
        id: SubmissionId,
    ) -> Result<GpuDispatchOutcome, GpuError> {
        let entry = state.submissions.iter_mut()
            .find(|slot| matches!(slot, Some(entry) if entry.id == id))
            .and_then(Option::take)
            .ok_or(GpuError::UnknownSubmission { sub_id: id })?;
        let (status, timing, error, gpu_fuel_used, vram_bytes_ms) = match entry.work {
            SubmissionWork::Command { cmd, fuel, bytes } => {
                let result = cmd.wait_and_finish();
                state.in_flight_dma -= 1;
                match result {
                    Ok(timing) => {
                        let byte_ns = u128::from(bytes) * u128::from(timing.gpu_elapsed_ns);
                        let byte_ms =
                            (byte_ns / 1_000_000 + u128::from(byte_ns % 1_000_000 != 0)).saturate();
                        (GpuDispatchStatus::Completed, Some(timing), None, fuel, byte_ms)
                    }
                    Err(error) => (GpuDispatchStatus::DeviceRejected, None, Some(error), 0, 0),
                }
            }
            SubmissionWork::FuelExhausted => (GpuDispatchStatus::FuelExhausted, None, None, 0, 0),
            SubmissionWork::Rejected(error) => {
                (GpuDispatchStatus::DeviceRejected, None, Some(error), 0, 0)
            }
        };
        state.last_error = error;
        state.last_timing = timing;
        state.total_dispatches = state.total_dispatches.saturating_add(1);
        state.total_gpu_fuel_used = state.total_gpu_fuel_used.saturating_add(gpu_fuel_used);
        state.total_vram_bytes_ms = state.total_vram_bytes_ms.saturating_add(vram_bytes_ms);
        Ok(GpuDispatchOutcome { gpu_fuel_used, vram_bytes_ms, status })
    }
}

impl Drop for MetalGpuBackend {
    fn drop(&mut self) {
        for entry in &mut self.state.get_mut().submissions {
            // Dropping an outstanding Metal command waits before releasing its resources.
            drop(entry.take());
        }
    }
}

impl Handler<GpuDispatchNeed> for MetalGpuBackend {
    type Error = GpuError;

    fn perform<#[blaze::linear] Out>(
        &mut self,
        #[blaze::consumes] request: GpuDispatchNeed,
        #[blaze::consumes] deliver: impl FnOnce(Perform<GpuDispatchOutcome>) -> Out,
    ) -> Result<Out, Self::Error> {
        let outcome = {
            let mut state = self.state.lock();
            let submission = self.submit_locked(&mut state, &request)?;
            Self::complete_locked(&mut state, submission)?
        };
        Ok(deliver(Perform::Answered(outcome)))
    }
}
