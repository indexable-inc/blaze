//! Bounded bstd GPU capability backed by shared Metal buffers and live command buffers.

use bstd::gpu::{
    AccelStructId, BindingAccess, GpuBackend, GpuBufId, GpuDispatchKind, GpuDispatchNeed,
    GpuDispatchOutcome, GpuDispatchStatus, GpuError, GpuLimits, MAX_SAFE_BINDINGS, MAX_UNIFORM_BYTES,
    SafeKernelRef, SubmissionId, UnifiedBytes, UnifiedBytesMut,
};
use bstd::int::Int;
use bstd::machine::{Handler, Perform};
use bstd::vec::FixedVec;
use blaze_core::lock::Lock;
use blaze_text::{PutDisplay, Writes};
use core::sync::atomic::{AtomicU32, Ordering};

use crate::error::{ErrorMsg, SiliconError};
use crate::metal::{
    MetalDevice, MetalDispatchTiming, MetalInFlightCmd, MetalKernel, MetalLanguageVersion,
    MetalPipelineCache, MetalPipelineCacheStats, MetalSlotBinding, MetalUniformBinding,
    SharedMetalBuf,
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
    len: usize,
    buffer: SharedMetalBuf,
    in_flight_refs: u32,
}

struct AccelSlot {
    id: AccelStructId,
    accel: MetalAccelStruct,
}

enum SubmissionWork {
    Command {
        cmd: MetalInFlightCmd,
        refs: FixedVec<usize, MAX_SAFE_BINDINGS>,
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

    fn buffer_index(&self, id: GpuBufId) -> Result<usize, GpuError> {
        self.buffers
            .iter()
            .position(|slot| matches!(slot, Some(buffer) if buffer.id == id))
            .ok_or(GpuError::UnknownBuffer { buf_id: id })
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
            .map_err(|_| invalid("Metal backend identifiers exhausted"))?;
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
        let index = vacant(&state.kernels, "Metal kernels")
            .map_err(|_| invalid("Metal kernel table is full"))?;
        match self.compile_kernel(spec) {
            Ok((kernel, stats)) => {
                state.kernels[index] = Some(KernelSlot {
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
        if threads.is_none_or(|count| count > max) {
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
        max_buffer_bytes.min(self.config.vram_quota_bytes)
    }
}

fn invalid(message: &str) -> SiliconError {
    SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(message))
}

fn vacant<T>(slots: &[Option<T>], table: &'static str) -> Result<usize, GpuError> {
    slots.iter().position(Option::is_none)
        .ok_or(GpuError::BackendTableFull { table, capacity: slots.len() })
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
        let len = usize::try_from(byte_len).map_err(|_| GpuError::OutOfMemory { asked: byte_len })?;
        let mut state = self.state.lock();
        let vram_bytes = checked_vram(
            state.vram_bytes,
            byte_len,
            self.vram_limit(max_buffer_bytes),
        )?;
        let index = vacant(&state.buffers, "Metal buffers")?;
        let id = GpuBufId::from_raw(state.next_id()?);
        match self.device.new_buffer_shared(len) {
            Ok(buffer) => {
                state.buffers[index] = Some(BufferSlot {
                    id,
                    len,
                    buffer: SharedMetalBuf::new(buffer),
                    in_flight_refs: 0,
                });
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
        let index = state.buffer_index(id)?;
        let slot = state.buffers[index].as_ref().expect("live Metal buffer");
        if slot.buffer.is_host_borrowed() {
            return Err(GpuError::BufferHostBorrowed { buf_id: id });
        }
        if slot.in_flight_refs != 0 {
            return Err(state.unavailable_buffer(id));
        }
        let len = slot.len;
        check_length(len, byte_len.saturate())?;
        drop(state.buffers[index].take());
        state.vram_bytes -= len.widen_to::<u64>();
        state.live_buffers -= 1;
        Ok(())
    }

    fn write_vram(&self, id: GpuBufId, bytes: &[u8]) -> Result<(), GpuError> {
        let mut state = self.state.lock();
        let index = state.buffer_index(id)?;
        let Some(slot) = &mut state.buffers[index] else {
            return Err(GpuError::UnknownBuffer { buf_id: id });
        };
        if slot.buffer.is_host_borrowed() {
            return Err(GpuError::BufferHostBorrowed { buf_id: id });
        }
        if slot.in_flight_refs != 0 {
            return Err(state.unavailable_buffer(id));
        }
        check_length(slot.len, bytes.len())?;
        slot.buffer.inner_mut().as_mut_slice::<u8>().copy_from_slice(bytes);
        Ok(())
    }

    fn read_vram(&self, id: GpuBufId, dst: &mut [u8]) -> Result<(), GpuError> {
        let mut state = self.state.lock();
        let index = state.buffer_index(id)?;
        let Some(slot) = &state.buffers[index] else {
            return Err(GpuError::UnknownBuffer { buf_id: id });
        };
        if slot.buffer.is_host_mut_borrowed() {
            return Err(GpuError::BufferHostBorrowed { buf_id: id });
        }
        if slot.in_flight_refs != 0 {
            return Err(state.unavailable_buffer(id));
        }
        check_length(slot.len, dst.len())?;
        dst.copy_from_slice(slot.buffer.inner().as_slice::<u8>());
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
        let mut state = self.state.lock();
        let geometry_index = state.buffer_index(geometry_id)?;
        let geometry = state.buffers[geometry_index].as_ref().expect("live Metal geometry");
        if geometry.len.widen_to::<u64>() < u64::from(primitive_count) * 36 {
            return Err(GpuError::EmptyGeometry);
        }
        if geometry.buffer.is_host_borrowed() {
            return Err(GpuError::BufferHostBorrowed { buf_id: geometry_id });
        }
        if geometry.in_flight_refs != 0 {
            return Err(state.unavailable_buffer(geometry_id));
        }
        let (bvh_bytes, scratch_bytes) = self.device.triangle_blas_sizes(primitive_count)
            .map_err(|error| {
                state.last_error = Some(error);
                GpuError::OutOfMemory { asked: index_bytes }
            })?;
        let limit = self.vram_limit(max_buffer_bytes);
        let peak_bytes = index_bytes.checked_add(bvh_bytes.widen_to())
            .and_then(|bytes| bytes.checked_add(scratch_bytes.widen_to()))
            .ok_or(GpuError::OutOfMemory { asked: u64::MAX })?;
        checked_vram(state.vram_bytes, peak_bytes, limit)?;
        let index_len = usize::try_from(index_bytes)
            .map_err(|_| GpuError::OutOfMemory { asked: index_bytes })?;
        let accel_index = vacant(&state.accels, "Metal acceleration structures")?;
        let id = AccelStructId::from_raw(state.next_id()?);
        let geometry = state.buffers[geometry_index].as_ref().expect("live Metal geometry").buffer.inner();
        let built = self.device.new_buffer_shared(index_len).and_then(|mut indices| {
            for (dst, index) in indices.as_mut_slice::<u32>().iter_mut().zip(0..vertices) {
                *dst = index;
            }
            self.device.build_triangle_blas(geometry, 12, &indices, primitive_count.widen_to())
        });
        let accel = match built {
            Ok(accel) => accel,
            Err(error) => {
                state.last_error = Some(error);
                return Err(GpuError::OutOfMemory { asked: peak_bytes });
            }
        };
        let byte_len = accel.size_bytes().widen_to::<u64>();
        state.vram_bytes = checked_vram(state.vram_bytes, byte_len, limit)?;
        state.live_accels += 1;
        state.accels[accel_index] = Some(AccelSlot { id, accel });
        Ok((id, byte_len))
    }

    fn free_accel_struct(&self, id: AccelStructId, byte_len: u64) -> Result<(), GpuError> {
        let mut state = self.state.lock();
        let index = state.accels.iter().position(|slot| {
            matches!(slot, Some(entry) if entry.id == id)
        }).ok_or(GpuError::UnknownAccelStruct { accel_id: id })?;
        let accel = &state.accels[index].as_ref().expect("live Metal acceleration structure").accel;
        let len = accel.size_bytes();
        check_length(len, byte_len.saturate())?;
        drop(state.accels[index].take());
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

    fn unified_slice(&self, id: GpuBufId, byte_len: u64) -> Result<UnifiedBytes<'_>, GpuError> {
        if !self.has_unified_memory {
            return Err(GpuError::NotUnifiedMemory);
        }
        let mut state = self.state.lock();
        let index = state.buffer_index(id)?;
        let Some(slot) = &mut state.buffers[index] else {
            return Err(GpuError::UnknownBuffer { buf_id: id });
        };
        if slot.in_flight_refs != 0 {
            return Err(state.unavailable_buffer(id));
        }
        let expected = usize::try_from(byte_len)
            .map_err(|_| GpuError::LengthMismatch { expected: slot.len, actual: usize::MAX })?;
        check_length(slot.len, expected)?;
        slot.buffer.acquire_unified_slice(id, &self.device)
    }

    fn unified_slice_mut(
        &self,
        id: GpuBufId,
        byte_len: u64,
    ) -> Result<UnifiedBytesMut<'_>, GpuError> {
        if !self.has_unified_memory {
            return Err(GpuError::NotUnifiedMemory);
        }
        let mut state = self.state.lock();
        let index = state.buffer_index(id)?;
        let Some(slot) = &mut state.buffers[index] else {
            return Err(GpuError::UnknownBuffer { buf_id: id });
        };
        if slot.in_flight_refs != 0 {
            return Err(state.unavailable_buffer(id));
        }
        let expected = usize::try_from(byte_len)
            .map_err(|_| GpuError::LengthMismatch { expected: slot.len, actual: usize::MAX })?;
        check_length(slot.len, expected)?;
        slot.buffer.acquire_unified_slice_mut(id, &self.device)
    }

    fn release_unified_slice(&self, id: GpuBufId) {
        let mut state = self.state.lock();
        if let Ok(index) = state.buffer_index(id) {
            if let Some(slot) = &mut state.buffers[index] {
                slot.buffer.release_unified_slice();
            }
        }
    }

    fn release_unified_slice_mut(&self, id: GpuBufId) {
        let mut state = self.state.lock();
        if let Ok(index) = state.buffer_index(id) {
            if let Some(slot) = &mut state.buffers[index] {
                slot.buffer.release_unified_slice_mut();
            }
        }
    }
}

impl MetalGpuBackend {
    fn submit_locked(
        &self,
        state: &mut MetalBackendState,
        need: &GpuDispatchNeed,
    ) -> Result<SubmissionId, GpuError> {
        need.validate(&self.config.limits)?;
        for (index, binding) in need.bindings.iter().enumerate() {
            let Some(binding) = binding else { continue };
            if need.bindings[..index].iter().flatten().any(|previous| {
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
        let index = vacant(&state.submissions, "Metal submissions")?;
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
        let table_full = GpuError::BackendTableFull {
            table: "Metal dispatch bindings",
            capacity: MAX_SAFE_BINDINGS,
        };
        let mut bindings = FixedVec::<_, MAX_SAFE_BINDINGS>::new();
        let mut refs = FixedVec::<_, MAX_SAFE_BINDINGS>::new();
        let mut bytes = 0u64;
        for binding in need.bindings.iter().flatten() {
            if kernel.uniform_slot == Some(binding.slot) {
                return Err(GpuError::DuplicateBindingSlot { slot: binding.slot });
            }
            let buffer_index = state.buffer_index(binding.buf_id)?;
            let slot = state.buffers[buffer_index].as_ref().expect("live Metal buffer");
            if slot.buffer.is_host_borrowed() {
                return Err(GpuError::BufferHostBorrowed { buf_id: binding.buf_id });
            }
            check_length(slot.len, binding.byte_len.saturate())?;
            bindings.push(MetalSlotBinding { slot: usize::from(binding.slot), buffer: slot.buffer.inner() })
                .map_err(|_| table_full)?;
            if !refs.as_slice().contains(&buffer_index) {
                refs.push(buffer_index).map_err(|_| table_full)?;
                bytes = bytes.saturating_add(slot.len.widen_to());
            }
        }
        let fuel = need.total_workgroups()
            .and_then(|groups| groups.checked_mul(self.config.fuel_per_workgroup));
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
                    for &buffer in refs.as_slice() {
                        state.buffers[buffer].as_mut()
                            .expect("validated Metal buffer slot").in_flight_refs += 1;
                    }
                    state.in_flight_dma += 1;
                    SubmissionWork::Command { cmd, refs, fuel, bytes }
                }
                Err(error) => SubmissionWork::Rejected(error),
            }
        } else {
            SubmissionWork::FuelExhausted
        };
        state.submissions[index] = Some(SubmissionSlot { id, work });
        Ok(id)
    }

    fn complete_locked(
        state: &mut MetalBackendState,
        id: SubmissionId,
    ) -> Result<GpuDispatchOutcome, GpuError> {
        let index = state.submissions.iter().position(|slot| {
            matches!(slot, Some(entry) if entry.id == id)
        }).ok_or(GpuError::UnknownSubmission { sub_id: id })?;
        let entry = state.submissions[index].take().expect("live Metal submission");
        let (status, timing, error, gpu_fuel_used, vram_bytes_ms) = match entry.work {
            SubmissionWork::Command { cmd, refs, fuel, bytes } => {
                let result = cmd.wait_and_finish();
                for &buffer in refs.as_slice() {
                    state.buffers[buffer].as_mut()
                        .expect("in-flight Metal buffer slot").in_flight_refs -= 1;
                }
                state.in_flight_dma -= 1;
                match result {
                    Ok(timing) => {
                        let byte_ns = u128::from(bytes) * u128::from(timing.gpu_elapsed_ns);
                        let byte_ms = byte_ns.div_ceil(1_000_000).saturate();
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

    fn perform<Out>(
        &mut self,
        #[blaze::consumes] request: GpuDispatchNeed,
        deliver: impl FnOnce(Perform<GpuDispatchOutcome>) -> Out,
    ) -> Result<Out, Self::Error> {
        let outcome = {
            let mut state = self.state.lock();
            let submission = self.submit_locked(&mut state, &request)?;
            Self::complete_locked(&mut state, submission)?
        };
        Ok(deliver(Perform::Answered(outcome)))
    }
}
