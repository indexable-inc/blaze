//! `Gpu`, the capability to use a graphics/compute device (docs/plan/design/std.md, "Gpu, video and
//! images"):
//!
//! - **Capability authority (`#[blaze::capability]`)**: a hardware device comes only from
//!   [`Io::gpu`](crate::io::Io::gpu) (or [`Io::need_gpu`](crate::io::Io::need_gpu)), or an
//!   explicit host grant via [`Gpu::grant_for_host`]; [`Gpu::cpu`] is always available as the
//!   deterministic CPU provider used by tests and simulations (plus [`Gpu::cpu_discrete`] to model
//!   discrete host/device dirty-range coherence on the CPU). [`Gpu::token`] mints a zero-byte
//!   `Copy` proof token ([`GpuToken`]) for `CxBundle` / `using` functions, and [`Gpu::ray_tracing`]
//!   gates hardware ray tracing explicitly via `Option<GpuRayTracing>` with zero silent fallback.
//!   Hardware video encoding ([`crate::video::Encoder::hardware`]) takes `&Gpu` to prove the
//!   program was handed a device.
//! - **Narrowing**: [`Gpu::with_budget`] and [`Gpu::with_limits`] tighten memory budgets and
//!   device limits and never widen them; narrowed handles account against both their own limit and
//!   every enclosing limit.
//! - **Safe linear VRAM buffers (`#[blaze::linear]` [`GpuBuf`] / [`SafeGpuBuf`])**: strictly
//!   `T: Pod` (compiler-verified zero padding holes, zero raw pointers), zero stored allocators,
//!   bounded VRAM quota enforcement, and explicit teardown via [`GpuBuf::free`] or
//!   [`blaze_own::DropWith`]. Hardware ray tracing adds linear [`AccelStruct`] BVH handles built
//!   from `&GpuBuf<V: Pod>`.
//! - **Borrow-checked race-free dispatch ([`DispatchEncoder`], [`SafeKernelRef`], [`GpuSubmission`])**:
//!   [`SafeKernelRef::from_verified`] requires a non-zero safety certificate digest;
//!   [`DispatchEncoder`] borrows read-only inputs as `&'a GpuBuf<T>` (`bind_ro`) and exclusive
//!   outputs as `&'a mut GpuBuf<T>` (`bind_rw`), so Rust's borrow checker statically forbids GPU
//!   data races and CPU/GPU use-after-free while a linear [`GpuSubmission`] is in flight.
//! - **Sans-IO serverless dispatch ([`GpuDispatchNeed`], [`GpuDispatchOutcome`], [`SimGpuBackend`])**:
//!   implements [`blaze_machine::Request`] with deterministic GPU fuel & VRAM byte-ms billing
//!   receipts for both [`GpuDispatchKind::Compute`] and [`GpuDispatchKind::RayQuery`].
//! - **Explicit-allocator host/device buffers & scoped compute**: [`Buffer<T, A>`],
//!   [`DeviceBuffer<T, A>`], [`RenderTarget<A>`], and [`Gpu::scope`] execute deterministically and
//!   check [`Cx`] cancellation and deadlines between workgroups and scanlines.

#![forbid(unsafe_code)]

use alloc::sync::Arc;
use core::alloc::Allocator;
use core::{
    fmt,
    marker::PhantomData,
    mem::{align_of, size_of},
    ops::{Deref, DerefMut, Range},
    sync::atomic::{AtomicU64, Ordering},
};

use blaze_core::lock::Lock;
use blaze_machine::{Handler, Perform, Request};
use blaze_own::{
    DropWith, Vec as OwnVec,
    pod::{
        CastError, Pod, bytes_of, bytes_of_slice, bytes_of_slice_mut, try_cast_slice,
        try_cast_slice_mut, try_from_bytes, try_pod_read_unaligned,
    },
};

use crate::{Stopped, cx::Cx, own::Capability, unfinished::Unfinished};

/// Which provider backs a [`Gpu`] capability.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Backend {
    /// Deterministic CPU compute/render provider (always available).
    Cpu,
    /// Native macOS Metal device (and its media engine for hardware video encoding).
    Metal,
}

impl fmt::Display for Backend {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Backend::Cpu => f.write_str("cpu"),
            Backend::Metal => f.write_str("metal"),
        }
    }
}

/// Host/device memory coherence model of a [`Gpu`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MemoryKind {
    /// Host and device address the same memory (e.g., Apple silicon, CPU provider); host writes
    /// need no upload copy.
    Unified,
    /// Separate host and device memory (a discrete card); host writes mark dirty ranges that
    /// must be synced to the device before use.
    Discrete,
}

impl fmt::Display for MemoryKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            MemoryKind::Unified => f.write_str("unified"),
            MemoryKind::Discrete => f.write_str("discrete"),
        }
    }
}

/// Maximum number of buffer binding slots supported by [`DispatchEncoder`] and [`GpuDispatchNeed`].
pub const MAX_SAFE_BINDINGS: usize = 16;

/// Maximum number of acceleration structure (BVH/TLAS) bindings per ray-query dispatch.
pub const MAX_ACCEL_BINDINGS: usize = 4;

/// Maximum inline byte size of a kernel uniform block bound through [`DispatchEncoder::bind_uniform`].
pub const MAX_UNIFORM_BYTES: usize = 256;

macro_rules! backend_id {
    (#[$doc:meta] $name:ident, #[$constructor:meta] from_raw) => {
        #[$doc]
        #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
        pub struct $name(u64);

        impl $name {
            #[$constructor]
            #[inline]
            pub const fn from_raw(raw: u64) -> Self {
                Self(raw)
            }

            /// Underlying backend identifier.
            #[inline]
            pub const fn raw(self) -> u64 {
                self.0
            }
        }
    };
}

backend_id! {
    /// Unique identifier for a live VRAM buffer allocated through a [`GpuBackend`].
    GpuBufId,
    /// Constructs a [`GpuBufId`] from a backend-assigned non-zero identifier.
    from_raw
}

backend_id! {
    /// Unique identifier for a live hardware BVH / acceleration structure ([`AccelStruct`]).
    AccelStructId,
    /// Constructs an [`AccelStructId`] from a backend-assigned identifier.
    from_raw
}

backend_id! {
    /// Unique identifier for an in-flight GPU submission ([`GpuSubmission`]).
    SubmissionId,
    /// Constructs a [`SubmissionId`] from a backend-assigned identifier.
    from_raw
}

/// Device and tenant execution limits carried by a [`Gpu`] capability.
///
/// Limits narrow monotonically through [`Gpu::with_limits`] and never widen.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct GpuLimits {
    /// Maximum VRAM bytes allowed for a single buffer or tenant VRAM quota.
    pub max_buffer_bytes: u64,
    /// Maximum workgroup count along the X dispatch axis.
    pub max_workgroups_x: u32,
    /// Maximum workgroup count along the Y dispatch axis.
    pub max_workgroups_y: u32,
    /// Maximum workgroup count along the Z dispatch axis.
    pub max_workgroups_z: u32,
    /// Maximum buffer/resource bindings permitted in one dispatch (`1..=MAX_SAFE_BINDINGS`).
    pub max_bindings: u8,
    /// Maximum deterministic shader fuel budget permitted per dispatch.
    pub max_gpu_fuel: u64,
    /// Whether the underlying device supports hardware ray tracing (`Gpu::ray_tracing`).
    pub supports_hw_ray_tracing: bool,
}

impl GpuLimits {
    /// Conservative default compute limits (hardware ray tracing disabled unless granted).
    pub const DEFAULT: Self = Self {
        max_buffer_bytes: 256 << 20,
        max_workgroups_x: 65_535,
        max_workgroups_y: 65_535,
        max_workgroups_z: 65_535,
        max_bindings: MAX_SAFE_BINDINGS as u8,
        max_gpu_fuel: 10_000_000,
        supports_hw_ray_tracing: false,
    };

    /// Validates that every axis, binding count, and fuel bound is non-zero and within
    /// [`MAX_SAFE_BINDINGS`].
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn validate(&self) -> Result<(), GpuError> {
        if self.max_workgroups_x == 0
            || self.max_workgroups_y == 0
            || self.max_workgroups_z == 0
            || self.max_bindings == 0
            || (self.max_bindings as usize) > MAX_SAFE_BINDINGS
            || self.max_gpu_fuel == 0
        {
            return Err(GpuError::InvalidLimits);
        }
        Ok(())
    }

    /// Returns `true` iff every field of `self` is no wider than `outer`.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn is_within(&self, outer: &GpuLimits) -> bool {
        self.max_buffer_bytes <= outer.max_buffer_bytes
            && self.max_workgroups_x <= outer.max_workgroups_x
            && self.max_workgroups_y <= outer.max_workgroups_y
            && self.max_workgroups_z <= outer.max_workgroups_z
            && self.max_bindings <= outer.max_bindings
            && self.max_gpu_fuel <= outer.max_gpu_fuel
            && (!self.supports_hw_ray_tracing || outer.supports_hw_ray_tracing)
    }
}

/// Typed failures from [`Gpu`] budgeting, allocation, dispatch, ray tracing, and offscreen
/// rendering.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum GpuError {
    /// An allocation would exceed the capability's (or an enclosing capability's) byte budget.
    BudgetExceeded { limit: u64, used: u64, asked: u64 },
    /// [`Gpu::with_budget`] was asked for a limit higher than the capability's current budget.
    BudgetWidened { current: u64, requested: u64 },
    /// The caller's allocator could not satisfy the allocation (or its byte size overflowed).
    OutOfMemory { asked: u64 },
    /// A compute [`Grid`] had a zero dimension or overflowed thread coordinates / total count.
    InvalidGrid { groups: [u32; 3], threads: [u32; 3] },
    /// A [`RenderTarget`] had a zero width or height, or its byte size overflowed.
    InvalidDimensions { width: u32, height: u32 },
    /// A host/device transfer slice length did not match the target buffer or range.
    LengthMismatch { expected: usize, actual: usize },
    /// The task's [`Cx`] was cancelled before or during execution.
    Cancelled,
    /// The task's [`Cx`] deadline passed before or during execution.
    Deadline,
    /// A linear VRAM buffer or BVH allocation exceeded the device/tenant VRAM quota.
    BufferQuotaExceeded { limit: u64, used: u64, asked: u64 },
    /// Attempted to allocate a [`GpuBuf`] with a zero-sized `Pod` element type.
    ZeroSizedElement,
    /// Attempted to construct a [`SafeKernelRef`] or execute a [`GpuDispatchNeed`] with an
    /// all-zero (unverified) safety certificate digest.
    UnverifiedKernel { kernel_id: u128 },
    /// A kernel's workgroup dimensions contain a zero axis.
    InvalidWorkgroupSize { kernel_id: u128, workgroup_size: [u32; 3] },
    /// CPU uniform struct schema hash did not match [`SafeKernelRef::uniform_schema_hash`].
    UniformSchemaMismatch { expected: u128, actual: u128 },
    /// Bound uniform payload exceeds [`MAX_UNIFORM_BYTES`].
    UniformTooLarge { max: usize, actual: usize },
    /// Uniform block was already bound on this [`DispatchEncoder`].
    DuplicateUniformBinding,
    /// Kernel requires a uniform block (`uniform_schema_hash != 0`), but none was bound.
    MissingUniform { expected_schema_hash: u128 },
    /// A buffer or acceleration-structure binding slot was bound more than once.
    DuplicateBindingSlot { slot: u8 },
    /// Binding slot index exceeded [`MAX_SAFE_BINDINGS`].
    BindingSlotOutOfRange { slot: u8, max_slots: u8 },
    /// Total bindings exceeded [`GpuLimits::max_bindings`].
    TooManyBindings { count: u8, max: u8 },
    /// Dispatch workgroup grid exceeded [`GpuLimits`].
    GridExceedsLimits { grid: [u32; 3], max: [u32; 3] },
    /// Requested GPU fuel budget is zero or exceeds the device/kernel cap.
    InvalidFuelBudget { requested: u64, max: u64 },
    /// [`GpuLimits`] contained a zero bound or `max_bindings > MAX_SAFE_BINDINGS`.
    InvalidLimits,
    /// [`Gpu::with_limits`] was asked to widen a limit or enable an ungranted feature.
    LimitsWidened,
    /// Backend could not locate the referenced [`GpuBufId`].
    UnknownBuffer { buf_id: GpuBufId },
    /// Backend could not locate the referenced [`AccelStructId`].
    UnknownAccelStruct { accel_id: AccelStructId },
    /// Backend could not locate the referenced [`SubmissionId`].
    UnknownSubmission { sub_id: SubmissionId },
    /// Fixed-capacity backend table reached its bounded limit.
    BackendTableFull { table: &'static str, capacity: usize },
    /// Hardware ray tracing was requested on a [`Gpu`] whose limits do not grant it.
    RayTracingUnsupported,
    /// Attempted to build an [`AccelStruct`] from zero primitives or an empty geometry buffer.
    EmptyGeometry,
    /// Ray-query dispatch specified `max_ray_steps == 0`.
    InvalidRayStepBound { max_ray_steps: u32 },
    /// Ray-query dispatch had no [`AccelStruct`] bound.
    MissingAccelStruct,
    /// Plain compute dispatch unexpectedly carried an [`AccelStruct`] binding.
    UnexpectedAccelStructInCompute,
    /// Zero-copy unified-memory slice borrow was requested on discrete VRAM or a non-unified backend.
    NotUnifiedMemory,
    /// Attempted to dispatch, free, or conflict-borrow a [`GpuBuf`] while a zero-copy unified-memory
    /// CPU slice borrow is alive.
    BufferHostBorrowed { buf_id: GpuBufId },
    /// Unified-memory backend pointer was not aligned to `align_of::<T>()`.
    MisalignedUnifiedBuffer { required_align: usize },
}

impl fmt::Display for GpuError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            GpuError::BudgetExceeded { limit, used, asked } => {
                write!(f, "gpu budget exceeded: asked {asked} bytes with {used} of {limit} bytes used")
            }
            GpuError::BudgetWidened { current, requested } => {
                write!(f, "gpu budget cannot be widened from {current} bytes to {requested} bytes")
            }
            GpuError::OutOfMemory { asked } => {
                write!(f, "gpu allocator out of memory for {asked} bytes")
            }
            GpuError::InvalidGrid { groups, threads } => {
                write!(f, "invalid gpu dispatch grid: groups={groups:?}, threads={threads:?}")
            }
            GpuError::InvalidDimensions { width, height } => {
                write!(f, "invalid gpu render target dimensions: {width}x{height}")
            }
            GpuError::LengthMismatch { expected, actual } => {
                write!(f, "gpu buffer transfer length mismatch: expected {expected} elements, got {actual}")
            }
            GpuError::Cancelled => f.write_str("gpu operation cancelled"),
            GpuError::Deadline => f.write_str("gpu operation deadline exceeded"),
            GpuError::BufferQuotaExceeded { limit, used, asked } => {
                write!(f, "gpu vram quota exceeded: asked {asked} bytes with {used} of {limit} bytes used")
            }
            GpuError::ZeroSizedElement => {
                f.write_str("gpu buffer refused: zero-sized Pod element type is not allowed in VRAM")
            }
            GpuError::UnverifiedKernel { kernel_id } => {
                write!(f, "gpu kernel {kernel_id:#x} refused: missing/zero safety certificate digest")
            }
            GpuError::InvalidWorkgroupSize { kernel_id, workgroup_size } => {
                write!(f, "gpu kernel {kernel_id:#x} refused: invalid workgroup_size={workgroup_size:?}")
            }
            GpuError::UniformSchemaMismatch { expected, actual } => {
                write!(f, "gpu uniform schema hash mismatch: expected {expected:#x}, got {actual:#x}")
            }
            GpuError::UniformTooLarge { max, actual } => {
                write!(f, "gpu uniform block too large: {actual} bytes exceeds max {max} bytes")
            }
            GpuError::DuplicateUniformBinding => {
                f.write_str("gpu dispatch refused: uniform block was already bound")
            }
            GpuError::MissingUniform { expected_schema_hash } => {
                write!(f, "gpu dispatch refused: missing required uniform block (schema {expected_schema_hash:#x})")
            }
            GpuError::DuplicateBindingSlot { slot } => {
                write!(f, "gpu dispatch refused: duplicate binding slot {slot}")
            }
            GpuError::BindingSlotOutOfRange { slot, max_slots } => {
                write!(f, "gpu dispatch refused: binding slot {slot} out of range (max {max_slots})")
            }
            GpuError::TooManyBindings { count, max } => {
                write!(f, "gpu dispatch refused: {count} bindings exceed device limit {max}")
            }
            GpuError::GridExceedsLimits { grid, max } => {
                write!(f, "gpu dispatch grid {grid:?} exceeds device max workgroups {max:?}")
            }
            GpuError::InvalidFuelBudget { requested, max } => {
                write!(f, "gpu fuel budget {requested} invalid (must be in 1..={max})")
            }
            GpuError::InvalidLimits => f.write_str("gpu limits invalid: bounds must be non-zero"),
            GpuError::LimitsWidened => f.write_str("gpu limits cannot be widened"),
            GpuError::UnknownBuffer { buf_id } => {
                write!(f, "gpu backend could not find buffer id {}", buf_id.raw())
            }
            GpuError::UnknownAccelStruct { accel_id } => {
                write!(f, "gpu backend could not find accel struct id {}", accel_id.raw())
            }
            GpuError::UnknownSubmission { sub_id } => {
                write!(f, "gpu backend could not find submission id {}", sub_id.raw())
            }
            GpuError::BackendTableFull { table, capacity } => {
                write!(f, "gpu backend table `{table}` full (capacity {capacity})")
            }
            GpuError::RayTracingUnsupported => {
                f.write_str("gpu hardware ray tracing not supported or not granted on this device")
            }
            GpuError::EmptyGeometry => {
                f.write_str("gpu accel struct build refused: geometry buffer or primitive count is zero")
            }
            GpuError::InvalidRayStepBound { max_ray_steps } => {
                write!(f, "gpu ray query refused: invalid max_ray_steps={max_ray_steps} (must be > 0)")
            }
            GpuError::MissingAccelStruct => {
                f.write_str("gpu ray query refused: at least one AccelStruct must be bound")
            }
            GpuError::UnexpectedAccelStructInCompute => {
                f.write_str("gpu compute dispatch refused: AccelStruct bound without submit_ray_query")
            }
            GpuError::NotUnifiedMemory => {
                f.write_str("gpu zero-copy unified slice refused: device/backend does not expose unified memory")
            }
            GpuError::BufferHostBorrowed { buf_id } => {
                write!(
                    f,
                    "gpu operation refused: buffer id {} currently has an active unified-memory CPU slice borrow",
                    buf_id.raw()
                )
            }
            GpuError::MisalignedUnifiedBuffer { required_align } => {
                write!(
                    f,
                    "gpu zero-copy unified slice refused: backend buffer pointer is not aligned to {required_align} bytes"
                )
            }
        }
    }
}

impl core::error::Error for GpuError {}

/// Lock-free hierarchical byte accounting for [`Gpu`] capabilities and their narrowed children.
struct BudgetNode {
    /// Maximum live bytes allowed at this node (`None` = unlimited).
    limit: Option<u64>,
    /// Currently live bytes allocated through this node or any narrowed child.
    used: AtomicU64,
    /// Enclosing budget node this capability was narrowed from, if any.
    outer: Option<Arc<BudgetNode>>,
}

impl BudgetNode {
    #[blaze::nonblocking]
    fn new(limit: Option<u64>, outer: Option<Arc<BudgetNode>>) -> Arc<BudgetNode> {
        // alloc: once per `Gpu` root or `Gpu::with_budget` narrowing.
        Arc::new(BudgetNode {
            limit,
            used: AtomicU64::new(0),
            outer,
        })
    }

    #[blaze::noalloc]
    #[blaze::nonblocking]
    fn try_reserve_here(&self, bytes: u64) -> Result<(), GpuError> {
        if bytes == 0 {
            return Ok(());
        }
        let mut current = self.used.load(Ordering::Acquire);
        loop {
            let Some(next) = current.checked_add(bytes) else {
                return Err(GpuError::BudgetExceeded {
                    limit: self.limit.unwrap_or(u64::MAX),
                    used: current,
                    asked: bytes,
                });
            };
            if let Some(limit) = self.limit.filter(|&limit| next > limit) {
                return Err(GpuError::BudgetExceeded {
                    limit,
                    used: current,
                    asked: bytes,
                });
            }
            match self.used.compare_exchange_weak(
                current,
                next,
                Ordering::AcqRel,
                Ordering::Acquire,
            ) {
                Ok(_) => return Ok(()),
                Err(observed) => current = observed,
            }
        }
    }

    #[blaze::noalloc]
    #[blaze::nonblocking]
    fn try_reserve(&self, bytes: u64) -> Result<(), GpuError> {
        if bytes == 0 {
            return Ok(());
        }
        self.try_reserve_here(bytes)?;
        if let Some(Err(err)) = self.outer.as_ref().map(|outer| outer.try_reserve(bytes)) {
            self.used.fetch_sub(bytes, Ordering::AcqRel);
            return Err(err);
        }
        Ok(())
    }

    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    fn release(&self, bytes: u64) {
        if bytes == 0 {
            return;
        }
        let mut at = Some(self);
        while let Some(node) = at {
            node.used.fetch_sub(bytes, Ordering::AcqRel);
            at = node.outer.as_deref();
        }
    }

    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    fn used(&self) -> u64 {
        self.used.load(Ordering::Acquire)
    }

    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    fn remaining(&self) -> Option<u64> {
        let mut min_rem: Option<u64> = None;
        let mut at = Some(self);
        while let Some(node) = at {
            if let Some(limit) = node.limit {
                let rem = limit.saturating_sub(node.used.load(Ordering::Acquire));
                min_rem = Some(match min_rem {
                    Some(prev) => prev.min(rem),
                    None => rem,
                });
            }
            at = node.outer.as_deref();
        }
        min_rem
    }
}

/// RAII byte reservation against a [`BudgetNode`] chain; releases automatically on drop.
struct BudgetLease {
    node: Arc<BudgetNode>,
    bytes: u64,
}

impl BudgetLease {
    #[blaze::noalloc]
    #[blaze::nonblocking]
    fn acquire(node: &Arc<BudgetNode>, bytes: u64) -> Result<BudgetLease, GpuError> {
        node.try_reserve(bytes)?;
        Ok(BudgetLease {
            node: Arc::clone(node),
            bytes,
        })
    }

    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    fn bytes(&self) -> u64 {
        self.bytes
    }
}

impl Drop for BudgetLease {
    fn drop(&mut self) {
        self.node.release(self.bytes);
    }
}

/// Checks `cx` for cancellation or an expired deadline.
#[blaze::noalloc]
#[blaze::nonblocking]
fn check_cx(cx: &Cx) -> Result<(), GpuError> {
    match cx.stopped(cx.io()) {
        Ok(()) => Ok(()),
        Err(Stopped::Cancelled { .. }) => Err(GpuError::Cancelled),
        Err(Stopped::Deadline { .. }) => Err(GpuError::Deadline),
        Err(Stopped::OutOfMemory { asked, .. }) => Err(GpuError::OutOfMemory { asked: asked as u64 }),
        Err(Stopped::Stalled { .. }) => Err(GpuError::Cancelled),
    }
}

/// Computes `len * size_of::<T>()` as `u64`, checking for overflow.
#[blaze::pure]
#[blaze::nopanic]
#[blaze::noalloc]
#[blaze::nonblocking]
fn checked_byte_len<T>(len: usize) -> Result<u64, GpuError> {
    let elem = size_of::<T>();
    let total = len
        .checked_mul(elem)
        .ok_or(GpuError::OutOfMemory { asked: u64::MAX })?;
    u64::try_from(total).map_err(|_| GpuError::OutOfMemory { asked: u64::MAX })
}

/// Zero-byte `Copy` proof token proving the caller holds a [`Gpu`] capability.
///
/// Pure `using {}` code has no `GpuToken` and cannot forge one; it is minted only from a live
/// [`Gpu`] via [`Gpu::token`]. Fits in zero bytes inside [`crate::context::CxBundle`] and
/// `bstd::using_fn!` (`using(gpu: GpuToken)`).
#[blaze::capability]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct GpuToken {
    _private: (),
}

impl Capability for GpuToken {}

const _: () = {
    assert!(size_of::<GpuToken>() == 0, "GpuToken must be a 0-byte Copy proof token");
    const fn is_copy_send_sync<T: Copy + Send + Sync>() {}
    is_copy_send_sync::<GpuToken>();
};

/// Zero-byte `Copy` proof token proving the caller's [`Gpu`] device supports hardware ray tracing.
///
/// Obtained ONLY via [`Gpu::ray_tracing`] when [`GpuLimits::supports_hw_ray_tracing`] is `true`
/// (zero silent software fallback — Rule 3 `no-fallback`, matching `Neon::detect()`).
#[blaze::capability]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct GpuRayTracing {
    _private: (),
}

impl Capability for GpuRayTracing {}

const _: () = {
    assert!(size_of::<GpuRayTracing>() == 0, "GpuRayTracing must be a 0-byte Copy proof token");
    const fn is_copy_send_sync<T: Copy + Send + Sync>() {}
    is_copy_send_sync::<GpuRayTracing>();
};

/// Zero-byte `Copy` proof token proving the caller's [`Gpu`] device exposes unified CPU/GPU
/// memory ([`MemoryKind::Unified`], e.g. Apple Silicon).
///
/// Obtained ONLY via [`Gpu::unified_memory`] when [`Gpu::memory_kind`] is [`MemoryKind::Unified`]
/// (zero silent staging-copy fallback — Rule 3 `no-fallback`, matching [`GpuRayTracing`]).
#[blaze::capability]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct GpuUnifiedMemory {
    _private: (),
}

impl Capability for GpuUnifiedMemory {}

const _: () = {
    assert!(
        size_of::<GpuUnifiedMemory>() == 0,
        "GpuUnifiedMemory must be a 0-byte Copy proof token"
    );
    const fn is_copy_send_sync<T: Copy + Send + Sync>() {}
    is_copy_send_sync::<GpuUnifiedMemory>();
};

/// A graphics/compute device capability (`#[blaze::capability]`).
///
/// Hardware devices come only from [`Io::gpu`](crate::io::Io::gpu),
/// [`Io::need_gpu`](crate::io::Io::need_gpu), or an explicit host runtime grant via
/// [`Gpu::grant_for_host`]. [`Gpu::cpu`] constructs the deterministic CPU provider available
/// everywhere (including tests and the simulation). Cloning a `Gpu` copies the authority it holds
/// and shares its budget accounting; it never widens authority.
#[blaze::capability]
pub struct Gpu {
    backend: Backend,
    memory_kind: MemoryKind,
    limits: GpuLimits,
    budget: Arc<BudgetNode>,
}

impl Capability for Gpu {}

// `Gpu` is safe to share across tasks and threads (atomic budget accounting only).
const _: () = {
    const fn is_send_sync<T: Send + Sync>() {}
    is_send_sync::<Gpu>();
};

impl Clone for Gpu {
    fn clone(&self) -> Gpu {
        Gpu {
            backend: self.backend,
            memory_kind: self.memory_kind,
            limits: self.limits,
            budget: Arc::clone(&self.budget),
        }
    }
}

impl fmt::Debug for Gpu {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Gpu")
            .field("backend", &self.backend)
            .field("memory_kind", &self.memory_kind)
            .field("limits", &self.limits)
            .field("budget_bytes", &self.budget.limit)
            .field("used_bytes", &self.budget.used())
            .finish()
    }
}

impl Gpu {
    /// What `Io::gpu` gives: a Metal device on a native macOS world (whose media engine the
    /// hardware video encoder runs on); none in the simulation, which has no hardware device,
    /// nor on other targets until their providers exist.
    #[blaze::nonblocking]
    pub(crate) fn offered(native: bool) -> Option<Gpu> {
        if native && cfg!(target_os = "macos") {
            let memory_kind = if cfg!(target_arch = "aarch64") {
                MemoryKind::Unified
            } else {
                MemoryKind::Discrete
            };
            Some(Gpu {
                backend: Backend::Metal,
                memory_kind,
                limits: GpuLimits::DEFAULT,
                budget: BudgetNode::new(None, None),
            })
        } else {
            None
        }
    }

    /// Host/runtime capability grant constructor with explicit device [`GpuLimits`].
    ///
    /// Rejects invalid limits (`GpuError::InvalidLimits`) loudly.
    #[blaze::nonblocking]
    pub fn grant_for_host(
        backend: Backend,
        memory_kind: MemoryKind,
        limits: GpuLimits,
    ) -> Result<Gpu, GpuError> {
        limits.validate()?;
        Ok(Gpu {
            backend,
            memory_kind,
            limits,
            budget: BudgetNode::new(Some(limits.max_buffer_bytes), None),
        })
    }

    /// Always-available deterministic CPU compute/render provider with [`MemoryKind::Unified`]
    /// and no default memory cap.
    #[blaze::nonblocking]
    pub fn cpu() -> Gpu {
        Gpu {
            backend: Backend::Cpu,
            memory_kind: MemoryKind::Unified,
            limits: GpuLimits::DEFAULT,
            budget: BudgetNode::new(None, None),
        }
    }

    /// Deterministic CPU provider modeling [`MemoryKind::Discrete`] host/device dirty-range
    /// tracking, with no default memory cap.
    #[blaze::nonblocking]
    pub fn cpu_discrete() -> Gpu {
        Gpu {
            backend: Backend::Cpu,
            memory_kind: MemoryKind::Discrete,
            limits: GpuLimits::DEFAULT,
            budget: BudgetNode::new(None, None),
        }
    }

    /// The provider backing this device.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn backend(&self) -> Backend {
        self.backend
    }

    /// Whether this device uses unified or discrete host/device memory.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn memory_kind(&self) -> MemoryKind {
        self.memory_kind
    }

    /// The execution and resource limits attached to this [`Gpu`] capability.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn limits(&self) -> GpuLimits {
        self.limits
    }

    /// Mints a zero-byte `Copy` [`GpuToken`] proof token from this capability.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn token(&self) -> GpuToken {
        GpuToken { _private: () }
    }

    /// Explicitly probes hardware ray-tracing support on this [`Gpu`] capability.
    ///
    /// Returns `Some(GpuRayTracing)` iff [`GpuLimits::supports_hw_ray_tracing`] is `true`, and
    /// `None` otherwise — zero silent software fallback (Rule 3 `no-fallback`).
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn ray_tracing(&self) -> Option<GpuRayTracing> {
        if self.limits.supports_hw_ray_tracing {
            Some(GpuRayTracing { _private: () })
        } else {
            None
        }
    }

    /// Explicitly probes unified CPU/GPU memory support on this [`Gpu`] capability.
    ///
    /// Returns `Ok(GpuUnifiedMemory)` iff [`Self::memory_kind`] is [`MemoryKind::Unified`], and
    /// `Err(GpuError::NotUnifiedMemory)` on discrete VRAM — zero silent staging-copy fallback
    /// (Rule 3 `no-fallback`).
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn unified_memory(&self) -> Result<GpuUnifiedMemory, GpuError> {
        match self.memory_kind {
            MemoryKind::Unified => Ok(GpuUnifiedMemory { _private: () }),
            MemoryKind::Discrete => Err(GpuError::NotUnifiedMemory),
        }
    }

    /// Monotonically narrows this capability's [`GpuLimits`].
    ///
    /// Rejects invalid limits (`GpuError::InvalidLimits`) or any attempt to widen a limit or
    /// enable hardware ray tracing on a device without it (`GpuError::LimitsWidened`).
    #[blaze::nonblocking]
    pub fn with_limits(&self, limits: GpuLimits) -> Result<Gpu, GpuError> {
        limits.validate()?;
        if !limits.is_within(&self.limits) {
            return Err(GpuError::LimitsWidened);
        }
        let budget = if let Some(current) = self.budget.limit {
            let narrowed = current.min(limits.max_buffer_bytes);
            BudgetNode::new(Some(narrowed), Some(Arc::clone(&self.budget)))
        } else {
            Arc::clone(&self.budget)
        };
        Ok(Gpu {
            backend: self.backend,
            memory_kind: self.memory_kind,
            limits,
            budget,
        })
    }

    /// Allocates a zero-initialized linear [`GpuBuf<T>`] (`T: Pod`) on `backend`, enforcing this
    /// capability's limits and VRAM quota.
    #[track_caller]
    pub fn alloc_buf<T: Pod, B: GpuBackend>(
        &self,
        backend: &B,
        len: usize,
    ) -> Result<GpuBuf<T>, GpuError> {
        GpuBuf::alloc_zeroed(self, backend, len)
    }

    /// Allocates a linear [`GpuBuf<T>`] (`T: Pod`) initialized from `src` on `backend`, enforcing
    /// this capability's limits and VRAM quota.
    #[track_caller]
    pub fn alloc_buf_from_slice<T: Pod, B: GpuBackend>(
        &self,
        backend: &B,
        src: &[T],
    ) -> Result<GpuBuf<T>, GpuError> {
        GpuBuf::alloc_from_slice(self, backend, src)
    }

    /// This capability's own byte limit (`None` when unbounded).
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn budget_bytes(&self) -> Option<u64> {
        self.budget.limit
    }

    /// Live bytes currently allocated through this capability (and any children narrowed from
    /// it).
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn used_bytes(&self) -> u64 {
        self.budget.used()
    }

    /// Effective remaining bytes available under this capability and all enclosing budgets
    /// (`None` if neither this capability nor any enclosing one has a limit).
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn remaining_bytes(&self) -> Option<u64> {
        self.budget.remaining()
    }

    /// Narrows this capability to a byte budget of at most `max_bytes`.
    ///
    /// Returns [`GpuError::BudgetWidened`] if `self` already has a budget strictly smaller than
    /// `max_bytes`. Allocations made through the returned handle count against both the new
    /// limit and `self`'s budget chain.
    #[blaze::nonblocking]
    pub fn with_budget(&self, max_bytes: u64) -> Result<Gpu, GpuError> {
        if let Some(current) = self.budget.limit.filter(|&current| max_bytes > current) {
            return Err(GpuError::BudgetWidened {
                current,
                requested: max_bytes,
            });
        }
        Ok(Gpu {
            backend: self.backend,
            memory_kind: self.memory_kind,
            limits: self.limits,
            budget: BudgetNode::new(Some(max_bytes), Some(Arc::clone(&self.budget))),
        })
    }

    fn alloc_buffer_in<T, A: Allocator>(
        &self,
        len: usize,
        alloc: A,
        init: impl FnOnce(&mut OwnVec<T, A>, u64) -> Result<(), GpuError>,
    ) -> Result<Buffer<T, A>, GpuError> {
        let byte_len = checked_byte_len::<T>(len)?;
        let lease = BudgetLease::acquire(&self.budget, byte_len)?;
        let mut data = OwnVec::try_with_capacity_in(len, alloc)
            .map_err(|_| GpuError::OutOfMemory { asked: byte_len })?;
        init(&mut data, byte_len)?;
        Ok(Buffer {
            data,
            memory_kind: self.memory_kind,
            dirty: None,
            _lease: lease,
        })
    }

    /// Allocates a host-accessible [`Buffer`] of `len` elements initialized to clones of `fill`
    /// inside `alloc`, counted against this device's budget.
    pub fn buffer_in<T: Clone, A: Allocator>(
        &self,
        len: usize,
        fill: T,
        alloc: A,
    ) -> Result<Buffer<T, A>, GpuError> {
        self.alloc_buffer_in(len, alloc, |data, _| {
            data.resize(len, fill);
            Ok(())
        })
    }

    /// Allocates a host-accessible [`Buffer`] of `len` default/zeroed elements inside `alloc`,
    /// counted against this device's budget.
    pub fn buffer_zeroed_in<T: Default, A: Allocator>(
        &self,
        len: usize,
        alloc: A,
    ) -> Result<Buffer<T, A>, GpuError> {
        self.alloc_buffer_in(len, alloc, |data, _| {
            data.resize_with(len, T::default);
            Ok(())
        })
    }

    /// Allocates a host-accessible [`Buffer`] initialized from `src` inside `alloc`, counted
    /// against this device's budget.
    pub fn buffer_from_slice_in<T: Clone, A: Allocator>(
        &self,
        src: &[T],
        alloc: A,
    ) -> Result<Buffer<T, A>, GpuError> {
        self.alloc_buffer_in(src.len(), alloc, |data, byte_len| {
            data.try_extend_from_slice(src)
                .map_err(|_| GpuError::OutOfMemory { asked: byte_len })
        })
    }

    /// Allocates a device-only [`DeviceBuffer`] of `len` elements initialized to clones of
    /// `fill` inside `alloc`, counted against this device's budget.
    pub fn device_buffer_in<T: Clone, A: Allocator>(
        &self,
        len: usize,
        fill: T,
        alloc: A,
    ) -> Result<DeviceBuffer<T, A>, GpuError> {
        self.buffer_in(len, fill, alloc).map(Buffer::into_device)
    }

    /// Allocates a device-only [`DeviceBuffer`] of `len` default/zeroed elements inside `alloc`,
    /// counted against this device's budget.
    pub fn device_buffer_zeroed_in<T: Default, A: Allocator>(
        &self,
        len: usize,
        alloc: A,
    ) -> Result<DeviceBuffer<T, A>, GpuError> {
        self.buffer_zeroed_in(len, alloc).map(Buffer::into_device)
    }

    /// Allocates a device-only [`DeviceBuffer`] initialized from `src` inside `alloc`, counted
    /// against this device's budget.
    pub fn device_buffer_from_slice_in<T: Clone, A: Allocator>(
        &self,
        src: &[T],
        alloc: A,
    ) -> Result<DeviceBuffer<T, A>, GpuError> {
        self.buffer_from_slice_in(src, alloc).map(Buffer::into_device)
    }

    /// Allocates an offscreen RGBA8 [`RenderTarget`] of `width` × `height` pixels in `alloc`,
    /// zero-initialized and counted against this device's budget.
    pub fn render_target_in<A: Allocator>(
        &self,
        width: u32,
        height: u32,
        alloc: A,
    ) -> Result<RenderTarget<A>, GpuError> {
        if width == 0 || height == 0 {
            return Err(GpuError::InvalidDimensions { width, height });
        }
        let pixel_count = usize::try_from(width)
            .ok()
            .and_then(|w| usize::try_from(height).ok().and_then(|h| w.checked_mul(h)))
            .ok_or(GpuError::InvalidDimensions { width, height })?;
        let byte_len_usize = pixel_count
            .checked_mul(4)
            .ok_or(GpuError::InvalidDimensions { width, height })?;
        let byte_len = u64::try_from(byte_len_usize)
            .map_err(|_| GpuError::InvalidDimensions { width, height })?;
        let lease = BudgetLease::acquire(&self.budget, byte_len)?;
        let mut pixels = OwnVec::try_with_capacity_in(byte_len_usize, alloc)
            .map_err(|_| GpuError::OutOfMemory { asked: byte_len })?;
        pixels.resize(byte_len_usize, 0);
        Ok(RenderTarget {
            width,
            height,
            pixels,
            memory_kind: self.memory_kind,
            _lease: lease,
        })
    }

    /// Runs a scoped GPU command pass under `cx`.
    ///
    /// Checks `cx` for cancellation and deadline expiration before entering `f`, and again
    /// before and between workgroups of every [`GpuScope::dispatch`].
    pub fn scope<'g, 'cx, R>(
        &'g self,
        cx: &'cx Cx,
        f: impl FnOnce(&mut GpuScope<'g, 'cx>) -> Result<R, GpuError>,
    ) -> Result<R, GpuError> {
        check_cx(cx)?;
        let mut scope = GpuScope {
            gpu: self,
            cx,
            dispatches: 0,
            threads_executed: 0,
        };
        f(&mut scope)
    }
}

/// A host-accessible GPU buffer allocated in a caller-provided allocator `A` and counted against
/// the [`Gpu`] capability's memory budget.
pub struct Buffer<T, A: Allocator> {
    data: OwnVec<T, A>,
    memory_kind: MemoryKind,
    /// Dirty element range `[lo, hi)` pending upload on [`MemoryKind::Discrete`] devices.
    dirty: Option<(usize, usize)>,
    _lease: BudgetLease,
}

impl<T, A: Allocator> Buffer<T, A> {
    /// Number of elements in the buffer.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn len(&self) -> usize {
        self.data.len()
    }

    /// Whether the buffer holds zero elements.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn is_empty(&self) -> bool {
        self.data.is_empty()
    }

    /// Byte size charged against the [`Gpu`] budget.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn byte_len(&self) -> u64 {
        self._lease.bytes()
    }

    /// Memory coherence kind of the device that owns this buffer.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn memory_kind(&self) -> MemoryKind {
        self.memory_kind
    }

    /// Backing allocator handed in at construction.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn allocator(&self) -> &A {
        self.data.allocator()
    }

    /// Shared host view of the buffer's elements.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn as_slice(&self) -> &[T] {
        self.data.as_slice()
    }

    /// Mutable host view of the buffer's elements.
    ///
    /// On [`MemoryKind::Discrete`] devices, marks `(0, self.len())` dirty (when non-empty).
    /// On [`MemoryKind::Unified`] devices, leaves [`Buffer::dirty_range`] as `None`.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn as_mut_slice(&mut self) -> &mut [T] {
        let len = self.data.len();
        if self.memory_kind == MemoryKind::Discrete && len > 0 {
            self.mark_dirty(0, len);
        }
        self.data.as_mut_slice()
    }

    /// Mutable host view of a sub-range of the buffer's elements.
    ///
    /// Returns `None` if `range` is out of bounds or inverted. On [`MemoryKind::Discrete`]
    /// devices, merges `(range.start, range.end)` into [`Buffer::dirty_range`] when non-empty.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn as_mut_range(&mut self, range: Range<usize>) -> Option<&mut [T]> {
        let len = self.data.len();
        if range.start > range.end || range.end > len {
            return None;
        }
        if self.memory_kind == MemoryKind::Discrete && range.start < range.end {
            self.mark_dirty(range.start, range.end);
        }
        self.data.as_mut_slice().get_mut(range)
    }

    /// Half-open element range `(lo, hi)` dirtied by host writes on a discrete device, or `None`
    /// if clean (always `None` on [`MemoryKind::Unified`]).
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn dirty_range(&self) -> Option<(usize, usize)> {
        self.dirty
    }

    /// Clears the pending dirty range once host writes have been uploaded to the device.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn mark_synced(&mut self) {
        self.dirty = None;
    }

    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    fn mark_dirty(&mut self, lo: usize, hi: usize) {
        self.dirty = Some(match self.dirty {
            Some((prev_lo, prev_hi)) => (prev_lo.min(lo), prev_hi.max(hi)),
            None => (lo, hi),
        });
    }

    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    fn into_device(self) -> DeviceBuffer<T, A> {
        DeviceBuffer {
            data: self.data,
            memory_kind: self.memory_kind,
            _lease: self._lease,
        }
    }
}

impl<T, A: Allocator> fmt::Debug for Buffer<T, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Buffer")
            .field("len", &self.data.len())
            .field("byte_len", &self._lease.bytes())
            .field("memory_kind", &self.memory_kind)
            .field("dirty", &self.dirty)
            .finish()
    }
}

/// A device-only GPU buffer with no direct host slice access (for kernel intermediates or
/// discrete VRAM allocations). Data moves in and out only through explicit
/// [`DeviceBuffer::upload_from`] and [`DeviceBuffer::download_into`] transfers.
pub struct DeviceBuffer<T, A: Allocator> {
    data: OwnVec<T, A>,
    memory_kind: MemoryKind,
    _lease: BudgetLease,
}

impl<T, A: Allocator> DeviceBuffer<T, A> {
    /// Number of elements in the buffer.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn len(&self) -> usize {
        self.data.len()
    }

    /// Whether the buffer holds zero elements.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn is_empty(&self) -> bool {
        self.data.is_empty()
    }

    /// Byte size charged against the [`Gpu`] budget.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn byte_len(&self) -> u64 {
        self._lease.bytes()
    }

    /// Memory coherence kind of the device that owns this buffer.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn memory_kind(&self) -> MemoryKind {
        self.memory_kind
    }

    /// Backing allocator handed in at construction.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn allocator(&self) -> &A {
        self.data.allocator()
    }

    /// Explicitly uploads `src` into this device buffer.
    ///
    /// Returns [`GpuError::LengthMismatch`] if `src.len() != self.len()`.
    pub fn upload_from(&mut self, src: &[T]) -> Result<(), GpuError>
    where
        T: Clone,
    {
        if src.len() != self.data.len() {
            return Err(GpuError::LengthMismatch {
                expected: self.data.len(),
                actual: src.len(),
            });
        }
        self.data.as_mut_slice().clone_from_slice(src);
        Ok(())
    }

    /// Explicitly uploads `src` starting at element `offset`.
    ///
    /// Returns [`GpuError::LengthMismatch`] if `offset + src.len() > self.len()`.
    pub fn upload_range(&mut self, offset: usize, src: &[T]) -> Result<(), GpuError>
    where
        T: Clone,
    {
        let Some(end) = offset.checked_add(src.len()) else {
            return Err(GpuError::LengthMismatch {
                expected: self.data.len().saturating_sub(offset),
                actual: src.len(),
            });
        };
        if end > self.data.len() {
            return Err(GpuError::LengthMismatch {
                expected: self.data.len().saturating_sub(offset),
                actual: src.len(),
            });
        }
        self.data.as_mut_slice()[offset..end].clone_from_slice(src);
        Ok(())
    }

    /// Explicitly downloads the entire device buffer into `dst`.
    ///
    /// Returns [`GpuError::LengthMismatch`] if `dst.len() != self.len()`.
    pub fn download_into(&self, dst: &mut [T]) -> Result<(), GpuError>
    where
        T: Clone,
    {
        if dst.len() != self.data.len() {
            return Err(GpuError::LengthMismatch {
                expected: self.data.len(),
                actual: dst.len(),
            });
        }
        dst.clone_from_slice(self.data.as_slice());
        Ok(())
    }

    /// Explicitly downloads elements starting at `offset` into `dst`.
    ///
    /// Returns [`GpuError::LengthMismatch`] if `offset + dst.len() > self.len()`.
    pub fn download_range(&self, offset: usize, dst: &mut [T]) -> Result<(), GpuError>
    where
        T: Clone,
    {
        let Some(end) = offset.checked_add(dst.len()) else {
            return Err(GpuError::LengthMismatch {
                expected: self.data.len().saturating_sub(offset),
                actual: dst.len(),
            });
        };
        if end > self.data.len() {
            return Err(GpuError::LengthMismatch {
                expected: self.data.len().saturating_sub(offset),
                actual: dst.len(),
            });
        }
        dst.clone_from_slice(&self.data.as_slice()[offset..end]);
        Ok(())
    }

    /// Device-to-device copy from another [`DeviceBuffer`] of the same length.
    pub fn copy_from_device<B: Allocator>(
        &mut self,
        src: &DeviceBuffer<T, B>,
    ) -> Result<(), GpuError>
    where
        T: Clone,
    {
        self.upload_from(src.data.as_slice())
    }
}

impl<T, A: Allocator> fmt::Debug for DeviceBuffer<T, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("DeviceBuffer")
            .field("len", &self.data.len())
            .field("byte_len", &self._lease.bytes())
            .field("memory_kind", &self.memory_kind)
            .finish()
    }
}

/// 3D compute dispatch grid: `groups` workgroups, each with `threads` local invocations.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Grid {
    pub groups: [u32; 3],
    pub threads: [u32; 3],
}

impl Grid {
    /// Constructs a validated 3D compute dispatch grid.
    ///
    /// Rejects any zero dimension, any axis whose `groups[i] * threads[i]` overflows `u32`, or
    /// any grid whose total thread count overflows `u64`.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn new(groups: [u32; 3], threads: [u32; 3]) -> Result<Grid, GpuError> {
        let grid = Grid { groups, threads };
        grid.validate()?;
        Ok(grid)
    }

    /// 1D grid covering at least `count` invocations with `threads_x` threads per workgroup.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn cover_1d(count: u32, threads_x: u32) -> Result<Grid, GpuError> {
        if count == 0 || threads_x == 0 {
            return Err(GpuError::InvalidGrid {
                groups: [0, 1, 1],
                threads: [threads_x, 1, 1],
            });
        }
        let groups_x = count.saturating_sub(1).checked_div(threads_x).unwrap_or(0).saturating_add(1);
        Grid::new([groups_x, 1, 1], [threads_x, 1, 1])
    }

    /// 2D grid covering at least `width` × `height` invocations with `threads_x` × `threads_y`
    /// threads per workgroup.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn cover_2d(
        width: u32,
        height: u32,
        threads_x: u32,
        threads_y: u32,
    ) -> Result<Grid, GpuError> {
        if width == 0 || height == 0 || threads_x == 0 || threads_y == 0 {
            return Err(GpuError::InvalidGrid {
                groups: [0, 0, 1],
                threads: [threads_x, threads_y, 1],
            });
        }
        let groups_x = width.saturating_sub(1).checked_div(threads_x).unwrap_or(0).saturating_add(1);
        let groups_y = height.saturating_sub(1).checked_div(threads_y).unwrap_or(0).saturating_add(1);
        Grid::new([groups_x, groups_y, 1], [threads_x, threads_y, 1])
    }

    /// Validates that every dimension is non-zero and no global coordinate or total thread count
    /// overflows.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn validate(&self) -> Result<(), GpuError> {
        let err = || GpuError::InvalidGrid {
            groups: self.groups,
            threads: self.threads,
        };
        let [gx, gy, gz] = self.groups;
        let [tx, ty, tz] = self.threads;
        let mut total: u64 = 1;
        for (g, t) in [(gx, tx), (gy, ty), (gz, tz)] {
            if g == 0 || t == 0 {
                return Err(err());
            }
            let Some(extent) = g.checked_mul(t) else {
                return Err(err());
            };
            let Some(next) = total.checked_mul(u64::from(extent)) else {
                return Err(err());
            };
            total = next;
        }
        Ok(())
    }

    /// Total number of workgroups in the grid.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn total_groups(&self) -> u64 {
        let [gx, gy, gz] = self.groups;
        u64::from(gx).saturating_mul(u64::from(gy)).saturating_mul(u64::from(gz))
    }

    /// Number of local threads per workgroup.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn threads_per_group(&self) -> u64 {
        let [tx, ty, tz] = self.threads;
        u64::from(tx).saturating_mul(u64::from(ty)).saturating_mul(u64::from(tz))
    }

    /// Total number of thread invocations across all workgroups.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn total_threads(&self) -> u64 {
        self.total_groups().saturating_mul(self.threads_per_group())
    }
}

/// Coordinates of a single compute invocation inside a [`GpuScope::dispatch`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ThreadId {
    /// Workgroup coordinates `[gx, gy, gz]`.
    pub group: [u32; 3],
    /// Local thread coordinates `[lx, ly, lz]` within the workgroup.
    pub local: [u32; 3],
    /// Global thread coordinates `[gx * tx + lx, gy * ty + ly, gz * tz + lz]`.
    pub global: [u32; 3],
}

/// Execution summary returned by [`GpuScope::dispatch`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct DispatchStats {
    /// Workgroups completed during this dispatch.
    pub groups_executed: u64,
    /// Total thread invocations completed during this dispatch.
    pub threads_executed: u64,
    /// Backend that executed the dispatch.
    pub backend: Backend,
}

/// Scoped GPU compute pass created by [`Gpu::scope`].
pub struct GpuScope<'g, 'cx> {
    gpu: &'g Gpu,
    cx: &'cx Cx,
    dispatches: u64,
    threads_executed: u64,
}

impl<'g, 'cx> GpuScope<'g, 'cx> {
    /// The [`Gpu`] capability backing this scope.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn gpu(&self) -> &'g Gpu {
        self.gpu
    }

    /// The task context governing cancellation and deadlines for this scope.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn cx(&self) -> &'cx Cx {
        self.cx
    }

    /// Number of dispatches completed so far in this scope.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn dispatches(&self) -> u64 {
        self.dispatches
    }

    /// Total thread invocations completed across all dispatches in this scope.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn total_threads_executed(&self) -> u64 {
        self.threads_executed
    }

    /// Marks `buf` synced for device execution inside this scope.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn sync_buffer<T, A: Allocator>(&mut self, buf: &mut Buffer<T, A>) {
        buf.mark_synced();
    }

    /// Dispatches `kernel` across `grid` deterministically.
    ///
    /// Workgroups execute in `(z, y, x)` order (`x` fastest) and local threads within each
    /// workgroup execute in `(z, y, x)` order. Cancellation and deadline checks against `cx`
    /// run before the dispatch and before every workgroup, aborting with
    /// [`GpuError::Cancelled`] or [`GpuError::Deadline`] if tripped.
    pub fn dispatch(
        &mut self,
        grid: Grid,
        mut kernel: impl FnMut(ThreadId),
    ) -> Result<DispatchStats, GpuError> {
        grid.validate()?;
        check_cx(self.cx)?;

        let [gx_max, gy_max, gz_max] = grid.groups;
        let [tx_max, ty_max, tz_max] = grid.threads;
        let per_group = grid.threads_per_group();

        let mut groups_executed: u64 = 0;
        let mut threads_executed: u64 = 0;

        for gz in 0..gz_max {
            let base_z = gz * tz_max;
            for gy in 0..gy_max {
                let base_y = gy * ty_max;
                for gx in 0..gx_max {
                    check_cx(self.cx)?;
                    let base_x = gx * tx_max;
                    for lz in 0..tz_max {
                        let global_z = base_z + lz;
                        for ly in 0..ty_max {
                            let global_y = base_y + ly;
                            for lx in 0..tx_max {
                                kernel(ThreadId {
                                    group: [gx, gy, gz],
                                    local: [lx, ly, lz],
                                    global: [base_x + lx, global_y, global_z],
                                });
                            }
                        }
                    }
                    groups_executed += 1;
                    threads_executed += per_group;
                }
            }
        }

        self.dispatches += 1;
        self.threads_executed += threads_executed;

        Ok(DispatchStats {
            groups_executed,
            threads_executed,
            backend: self.gpu.backend,
        })
    }
}

/// Offscreen RGBA8 pixel target allocated in a caller-provided allocator `A` and counted
/// against the [`Gpu`] capability's memory budget.
pub struct RenderTarget<A: Allocator> {
    width: u32,
    height: u32,
    pixels: OwnVec<u8, A>,
    memory_kind: MemoryKind,
    _lease: BudgetLease,
}

impl<A: Allocator> RenderTarget<A> {
    /// Width in pixels (always `>= 1`).
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn width(&self) -> u32 {
        self.width
    }

    /// Height in pixels (always `>= 1`).
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn height(&self) -> u32 {
        self.height
    }

    /// Byte size (`width * height * 4`) charged against the [`Gpu`] budget.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn byte_len(&self) -> u64 {
        self._lease.bytes()
    }

    /// Memory coherence kind of the device that owns this target.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn memory_kind(&self) -> MemoryKind {
        self.memory_kind
    }

    /// Backing allocator handed in at construction.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn allocator(&self) -> &A {
        self.pixels.allocator()
    }

    /// Raw RGBA8 pixels in row-major order (`len == width * height * 4`).
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn pixels(&self) -> &[u8] {
        self.pixels.as_slice()
    }

    /// Mutable raw RGBA8 pixels in row-major order (`len == width * height * 4`).
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn pixels_mut(&mut self) -> &mut [u8] {
        self.pixels.as_mut_slice()
    }

    /// Fills every pixel with `rgba`.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn clear(&mut self, rgba: [u8; 4]) {
        let [r, g, b, a] = rgba;
        let pixels = self.pixels.as_mut_slice();
        let mut i = 0usize;
        while let Some([pr, pg, pb, pa]) = pixels.get_mut(i..i.wrapping_add(4)) {
            *pr = r;
            *pg = g;
            *pb = b;
            *pa = a;
            i = i.wrapping_add(4);
        }
    }

    /// Writes `rgba` at `(x, y)`. Returns `true` if in bounds, `false` otherwise.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn set_pixel(&mut self, x: u32, y: u32, rgba: [u8; 4]) -> bool {
        if x >= self.width || y >= self.height {
            return false;
        }
        let Some(idx) = (y as usize)
            .checked_mul(self.width as usize)
            .and_then(|row| row.checked_add(x as usize))
            .and_then(|px| px.checked_mul(4))
        else {
            return false;
        };
        let Some(end) = idx.checked_add(4) else {
            return false;
        };
        let Some(dst) = self.pixels.as_mut_slice().get_mut(idx..end) else {
            return false;
        };
        let [r, g, b, a] = rgba;
        if let Some(chunk) = dst.first_chunk_mut::<4>() {
            *chunk = [r, g, b, a];
            return true;
        }
        false
    }

    /// Reads the RGBA8 pixel at `(x, y)`, or `None` if out of bounds.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn get_pixel(&self, x: u32, y: u32) -> Option<[u8; 4]> {
        if x >= self.width || y >= self.height {
            return None;
        }
        let idx = (y as usize)
            .checked_mul(self.width as usize)?
            .checked_add(x as usize)?
            .checked_mul(4)?;
        let end = idx.checked_add(4)?;
        self.pixels.as_slice().get(idx..end)?.first_chunk::<4>().copied()
    }

    /// Evaluates `shader(x, y)` deterministically over every pixel in row-major order, checking
    /// `cx` for cancellation and deadline expiration before each scanline.
    pub fn fill_shader(
        &mut self,
        cx: &Cx,
        mut shader: impl FnMut(u32, u32) -> [u8; 4],
    ) -> Result<(), GpuError> {
        check_cx(cx)?;
        let width = self.width;
        let height = self.height;
        let row_bytes = (width as usize) * 4;
        let buf = self.pixels.as_mut_slice();
        for y in 0..height {
            check_cx(cx)?;
            let row_start = (y as usize) * row_bytes;
            let row = &mut buf[row_start..row_start + row_bytes];
            for x in 0..width {
                let offset = (x as usize) * 4;
                row[offset..offset + 4].copy_from_slice(&shader(x, y));
            }
        }
        Ok(())
    }
}

impl<A: Allocator> fmt::Debug for RenderTarget<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RenderTarget")
            .field("width", &self.width)
            .field("height", &self.height)
            .field("byte_len", &self._lease.bytes())
            .field("memory_kind", &self.memory_kind)
            .finish()
    }
}

// =================================================================================================
// Safe Linear VRAM Buffers, Proof-Carrying Kernels, Borrow-Checked Dispatch, Hardware RT & Sans-IO
// =================================================================================================

/// Linear, strongly typed VRAM buffer (`T: Pod`, zero raw pointers, zero stored allocators).
///
/// - Strictly requires `T: blaze_own::pod::Pod` (compiler-verified zero padding holes, zero raw
///   pointers, safe CPU↔GPU byte transfer).
/// - Rejects zero-sized element types (`GpuError::ZeroSizedElement`) and enforces bounded VRAM
///   quotas (`GpuError::BufferQuotaExceeded`).
/// - Marked `#[blaze::linear]` so VRAM cannot silently leak: every buffer must be explicitly freed
///   via [`GpuBuf::free`] or [`blaze_own::DropWith::drop_with`].
#[blaze::linear]
#[must_use = "linear VRAM buffer must be freed via `GpuBuf::free` or `DropWith::drop_with`"]
pub struct GpuBuf<T: Pod> {
    id: GpuBufId,
    len: usize,
    byte_len: u64,
    _ty: PhantomData<fn() -> T>,
    unfinished: Unfinished,
}

/// Canonical alias emphasizing the safe linear `T: Pod` VRAM buffer guarantees.
pub type SafeGpuBuf<T> = GpuBuf<T>;

const _: () = {
    const fn is_send_sync<T: Send + Sync>() {}
    is_send_sync::<GpuBuf<f32>>();
};

impl<T: Pod> GpuBuf<T> {
    /// Allocates a zero-initialized linear VRAM buffer of `len` elements of `T: Pod`.
    ///
    /// Rejects zero-sized types (`GpuError::ZeroSizedElement`) and allocations exceeding either
    /// `gpu.limits().max_buffer_bytes` or `backend`'s VRAM quota (`GpuError::BufferQuotaExceeded`).
    #[track_caller]
    pub fn alloc_zeroed<B: GpuBackend>(
        gpu: &Gpu,
        backend: &B,
        len: usize,
    ) -> Result<Self, GpuError> {
        let elem = size_of::<T>();
        if elem == 0 {
            return Err(GpuError::ZeroSizedElement);
        }
        let max_bytes = effective_vram_limit(gpu);
        let total_usize = len.checked_mul(elem).ok_or(GpuError::BufferQuotaExceeded {
            limit: max_bytes,
            used: backend.vram_bytes(),
            asked: u64::MAX,
        })?;
        let byte_len = u64::try_from(total_usize).map_err(|_| GpuError::BufferQuotaExceeded {
            limit: max_bytes,
            used: backend.vram_bytes(),
            asked: u64::MAX,
        })?;
        if byte_len > max_bytes {
            return Err(GpuError::BufferQuotaExceeded {
                limit: max_bytes,
                used: backend.vram_bytes(),
                asked: byte_len,
            });
        }
        let id = backend.alloc_vram(byte_len, max_bytes)?;
        Ok(Self {
            id,
            len,
            byte_len,
            _ty: PhantomData,
            unfinished: Unfinished::new("GpuBuf", "free(gpu, backend) or drop_with(backend)"),
        })
    }

    /// Allocates a linear VRAM buffer initialized with a safe byte copy of `src: &[T]`.
    #[track_caller]
    pub fn alloc_from_slice<B: GpuBackend>(
        gpu: &Gpu,
        backend: &B,
        src: &[T],
    ) -> Result<Self, GpuError> {
        let elem = size_of::<T>();
        if elem == 0 {
            return Err(GpuError::ZeroSizedElement);
        }
        let max_bytes = effective_vram_limit(gpu);
        let bytes = bytes_of_slice(src);
        let byte_len = u64::try_from(bytes.len()).map_err(|_| GpuError::BufferQuotaExceeded {
            limit: max_bytes,
            used: backend.vram_bytes(),
            asked: u64::MAX,
        })?;
        if byte_len > max_bytes {
            return Err(GpuError::BufferQuotaExceeded {
                limit: max_bytes,
                used: backend.vram_bytes(),
                asked: byte_len,
            });
        }
        let id = backend.alloc_vram(byte_len, max_bytes)?;
        if let Err(err) = backend.write_vram(id, bytes) {
            let _ = backend.free_vram(id, byte_len);
            return Err(err);
        }
        Ok(Self {
            id,
            len: src.len(),
            byte_len,
            _ty: PhantomData,
            unfinished: Unfinished::new("GpuBuf", "free(gpu, backend) or drop_with(backend)"),
        })
    }

    /// Backend-assigned unique VRAM allocation identifier.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn id(&self) -> GpuBufId {
        self.id
    }

    /// Number of `T` elements in this buffer.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn len(&self) -> usize {
        self.len
    }

    /// Whether this buffer holds zero elements.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Total VRAM byte size of this buffer (`len * size_of::<T>()`).
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn byte_len(&self) -> u64 {
        self.byte_len
    }

    /// Size in bytes of each `T: Pod` element.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn elem_size(&self) -> usize {
        size_of::<T>()
    }

    /// Safely uploads `src` from CPU memory into this VRAM buffer.
    ///
    /// Takes `&mut self`, so Rust's borrow checker statically prevents CPU overwrites while any
    /// [`GpuSubmission`] holds a shared or exclusive borrow of this buffer.
    pub fn upload<B: GpuBackend>(
        &mut self,
        gpu: &Gpu,
        backend: &B,
        src: &[T],
    ) -> Result<(), GpuError> {
        let _ = gpu;
        if src.len() != self.len {
            return Err(GpuError::LengthMismatch {
                expected: self.len,
                actual: src.len(),
            });
        }
        backend.write_vram(self.id, bytes_of_slice(src))
    }

    /// Safely downloads this VRAM buffer into `dst` in CPU memory.
    ///
    /// Takes `&self`, so Rust's borrow checker statically prevents reading an output buffer while
    /// any [`GpuSubmission`] holds an exclusive `&mut` (`bind_rw`) borrow of it.
    pub fn download<B: GpuBackend>(
        &self,
        gpu: &Gpu,
        backend: &B,
        dst: &mut [T],
    ) -> Result<(), GpuError> {
        let _ = gpu;
        if dst.len() != self.len {
            return Err(GpuError::LengthMismatch {
                expected: self.len,
                actual: dst.len(),
            });
        }
        backend.read_vram(self.id, bytes_of_slice_mut(dst))
    }

    /// Zero-copy read-only CPU slice borrow on unified-memory devices ([`MemoryKind::Unified`]).
    ///
    /// Verifies [`Gpu::unified_memory`] and delegates to [`GpuBackend::unified_slice`] (returning
    /// `Err(GpuError::NotUnifiedMemory)` on discrete VRAM — zero silent copy fallback). The
    /// returned [`UnifiedSlice`] borrow guard holds `&self` and registers an active host borrow on
    /// `backend` until dropped, forbidding [`GpuBuf::free`], [`GpuBuf::upload`], and GPU kernel
    /// dispatches referencing this buffer while the CPU slice borrow is alive.
    pub fn as_unified_slice<'a, 'b, B: GpuBackend>(
        &'a self,
        gpu: &Gpu,
        backend: &'b B,
    ) -> Result<UnifiedSlice<'a, 'b, T, B>, GpuError> {
        let unified = gpu.unified_memory()?;
        self.as_unified_slice_with(unified, backend)
    }

    /// Zero-copy exclusive mutable CPU slice borrow on unified-memory devices
    /// ([`MemoryKind::Unified`]).
    ///
    /// Verifies [`Gpu::unified_memory`] and delegates to [`GpuBackend::unified_slice_mut`]
    /// (returning `Err(GpuError::NotUnifiedMemory)` on discrete VRAM — zero silent copy fallback).
    /// The returned [`UnifiedSliceMut`] borrow guard holds `&mut self` (statically forbidding both
    /// `bind_ro` and `bind_rw` GPU dispatches, `upload`, `download`, and `free` at compile time)
    /// and tracks the exclusive host borrow on `backend` until dropped.
    pub fn as_unified_slice_mut<'a, 'b, B: GpuBackend>(
        &'a mut self,
        gpu: &Gpu,
        backend: &'b B,
    ) -> Result<UnifiedSliceMut<'a, 'b, T, B>, GpuError> {
        let unified = gpu.unified_memory()?;
        self.as_unified_slice_mut_with(unified, backend)
    }

    /// Runs a callback while holding a shared host borrow of the buffer.
    pub fn with_unified_slice<B: GpuBackend, R>(
        &self,
        gpu: &Gpu,
        backend: &B,
        f: impl FnOnce(&[T]) -> R,
    ) -> Result<R, GpuError> {
        gpu.unified_memory()?;
        backend.with_unified_bytes(self.id, self.byte_len, |bytes| {
            self.validate_unified_slice(try_cast_slice::<u8, T>(bytes), bytes.len()).map(f)
        })?
    }

    /// Runs a callback while holding an exclusive host borrow of the buffer.
    pub fn with_unified_slice_mut<B: GpuBackend, R>(
        &mut self,
        gpu: &Gpu,
        backend: &B,
        f: impl FnOnce(&mut [T]) -> R,
    ) -> Result<R, GpuError> {
        gpu.unified_memory()?;
        backend.with_unified_bytes_mut(self.id, self.byte_len, |bytes| {
            let actual_bytes = bytes.len();
            self.validate_unified_slice(try_cast_slice_mut::<u8, T>(bytes), actual_bytes).map(f)
        })?
    }

    fn validate_unified_slice<S: AsRef<[T]>>(
        &self,
        cast: Result<S, CastError>,
        actual_bytes: usize,
    ) -> Result<S, GpuError> {
        let slice = cast.map_err(|err| map_unified_cast_error::<T>(err, self.len, actual_bytes))?;
        let actual = slice.as_ref().len();
        if actual != self.len {
            return Err(GpuError::LengthMismatch { expected: self.len, actual });
        }
        Ok(slice)
    }

    /// Zero-copy read-only CPU slice borrow using a pre-checked [`GpuUnifiedMemory`] proof token.
    pub fn as_unified_slice_with<'a, 'b, B: GpuBackend>(
        &'a self,
        unified: GpuUnifiedMemory,
        backend: &'b B,
    ) -> Result<UnifiedSlice<'a, 'b, T, B>, GpuError> {
        let raw = backend.unified_slice(self.id, self.byte_len)?;
        // Own the release before validation. The temporary views below end before
        // this guard drops on either an error or an unwind.
        let mut guard = UnifiedSlice {
            id: self.id,
            slice: None,
            backend,
            _buf: PhantomData,
            _proof: unified,
        };
        let bytes = raw.into_bytes();
        let cast = try_cast_slice::<u8, T>(bytes);
        guard.slice = Some(self.validate_unified_slice(cast, bytes.len())?);
        Ok(guard)
    }

    /// Zero-copy exclusive mutable CPU slice borrow using a pre-checked [`GpuUnifiedMemory`] proof
    /// token.
    pub fn as_unified_slice_mut_with<'a, 'b, B: GpuBackend>(
        &'a mut self,
        unified: GpuUnifiedMemory,
        backend: &'b B,
    ) -> Result<UnifiedSliceMut<'a, 'b, T, B>, GpuError> {
        let raw = backend.unified_slice_mut(self.id, self.byte_len)?;
        // Own the release before validation. The temporary views below end before
        // this guard drops on either an error or an unwind.
        let mut guard = UnifiedSliceMut {
            id: self.id,
            slice: None,
            backend,
            _buf: PhantomData,
            _proof: unified,
        };
        let bytes = raw.into_bytes_mut();
        let actual_bytes = bytes.len();
        let cast = try_cast_slice_mut::<u8, T>(bytes);
        guard.slice = Some(self.validate_unified_slice(cast, actual_bytes)?);
        Ok(guard)
    }

    /// Explicitly frees this VRAM buffer back to `backend`, consuming the linear handle.
    #[blaze::consumes]
    pub fn free<B: GpuBackend>(self, gpu: &Gpu, backend: &B) -> Result<(), GpuError> {
        let _ = gpu;
        let GpuBuf { id, len: _, byte_len, _ty: _, unfinished } = self;
        unfinished.finished();
        backend.free_vram(id, byte_len)
    }
}

impl<'b, T: Pod, B: GpuBackend> DropWith<&'b B> for GpuBuf<T> {
    #[blaze::consumes]
    fn drop_with(self, backend: &'b B) {
        let GpuBuf { id, len: _, byte_len, _ty: _, unfinished } = self;
        unfinished.finished();
        let _ = backend.free_vram(id, byte_len);
    }
}

impl<'g, 'b, T: Pod, B: GpuBackend> DropWith<(&'g Gpu, &'b B)> for GpuBuf<T> {
    #[blaze::consumes]
    fn drop_with(self, (gpu, backend): (&'g Gpu, &'b B)) {
        let _ = self.free(gpu, backend);
    }
}

impl<T: Pod> fmt::Debug for GpuBuf<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("GpuBuf")
            .field("id", &self.id)
            .field("len", &self.len)
            .field("byte_len", &self.byte_len)
            .finish()
    }
}

#[inline]
const fn map_unified_cast_error<T: Pod>(
    err: CastError,
    expected_len: usize,
    actual_bytes: usize,
) -> GpuError {
    match err {
        CastError::AlignmentMismatch | CastError::TargetAlignmentGreaterAndInputNotAligned => {
            GpuError::MisalignedUnifiedBuffer {
                required_align: align_of::<T>(),
            }
        }
        CastError::SizeMismatch
        | CastError::OutputSliceWouldHaveSlop
        | CastError::InvalidBitPattern => GpuError::LengthMismatch {
            expected: expected_len,
            actual: match actual_bytes.checked_div(size_of::<T>()) {
                Some(n) => n,
                None => 0,
            },
        },
    }
}

/// Zero-copy read-only byte view returned by [`GpuBackend::unified_slice`].
///
/// ```compile_fail,E0515
/// fn escape<'a>(view: bstd::gpu::UnifiedBytes<'a>) -> &'a [u8] {
///     view.as_bytes()
/// }
/// ```
pub struct UnifiedBytes<'a> {
    bytes: &'a [u8],
}

impl<'a> UnifiedBytes<'a> {
    /// Wraps a pinned unified-memory read-only byte slice from a backend driver.
    #[inline]
    pub const fn new(bytes: &'a [u8]) -> Self {
        Self { bytes }
    }

    /// Underlying read-only byte slice.
    #[inline]
    pub const fn as_bytes(&self) -> &[u8] {
        self.bytes
    }

    /// Borrows a typed view after checking alignment and length.
    pub fn try_as_slice<T: Pod>(&self) -> Result<&[T], CastError> {
        try_cast_slice(self.as_bytes())
    }

    // Only the typed guard may take over the backend lifetime.
    fn into_bytes(self) -> &'a [u8] {
        self.bytes
    }
}

/// Zero-copy exclusive mutable byte view returned by [`GpuBackend::unified_slice_mut`].
///
/// ```compile_fail,E0515
/// fn escape<'a>(mut view: bstd::gpu::UnifiedBytesMut<'a>) -> &'a mut [u8] {
///     view.as_bytes_mut()
/// }
/// ```
pub struct UnifiedBytesMut<'a> {
    bytes: &'a mut [u8],
}

impl<'a> UnifiedBytesMut<'a> {
    /// Wraps a pinned unified-memory exclusive mutable byte slice from a backend driver.
    #[inline]
    pub const fn new(bytes: &'a mut [u8]) -> Self {
        Self { bytes }
    }

    /// Underlying read-only byte view.
    #[inline]
    pub const fn as_bytes(&self) -> &[u8] {
        self.bytes
    }

    /// Underlying exclusive mutable byte view.
    #[inline]
    pub fn as_bytes_mut(&mut self) -> &mut [u8] {
        self.bytes
    }

    /// Borrows a typed view after checking alignment and length.
    pub fn try_as_slice<T: Pod>(&self) -> Result<&[T], CastError> {
        try_cast_slice(self.as_bytes())
    }

    /// Exclusively borrows a typed view after checking alignment and length.
    pub fn try_as_slice_mut<T: Pod>(&mut self) -> Result<&mut [T], CastError> {
        try_cast_slice_mut(self.as_bytes_mut())
    }

    // Only the typed guard may take over the backend lifetime.
    fn into_bytes_mut(self) -> &'a mut [u8] {
        self.bytes
    }
}

macro_rules! unified_bytes_guard {
    ($guard:ident, $view:ident, $release:ident) => {
        /// A pinned host borrow. All byte and typed views expire with this guard.
        #[must_use]
        pub struct $guard<'b, B: GpuBackend + ?Sized> {
            bytes: Option<$view<'b>>,
            id: GpuBufId,
            backend: &'b B,
        }

        impl<B: GpuBackend + ?Sized> $guard<'_, B> {
            /// Borrows the underlying bytes for the lifetime of this guard borrow.
            pub fn as_bytes(&self) -> &[u8] {
                self.bytes.as_ref().map($view::as_bytes).unwrap_or_default()
            }

            /// Borrows a typed view after checking alignment and length.
            pub fn try_as_slice<T: Pod>(&self) -> Result<&[T], CastError> {
                try_cast_slice(self.as_bytes())
            }
        }

        impl<B: GpuBackend + ?Sized> Drop for $guard<'_, B> {
            fn drop(&mut self) {
                self.bytes = None;
                self.backend.$release(self.id);
            }
        }
    };
}

unified_bytes_guard!(UnifiedBytesGuard, UnifiedBytes, release_unified_slice);
unified_bytes_guard!(UnifiedBytesMutGuard, UnifiedBytesMut, release_unified_slice_mut);

impl<B: GpuBackend + ?Sized> UnifiedBytesMutGuard<'_, B> {
    /// Exclusively borrows the underlying bytes.
    pub fn as_bytes_mut(&mut self) -> &mut [u8] {
        self.bytes.as_mut().map(UnifiedBytesMut::as_bytes_mut).unwrap_or_default()
    }

    /// Exclusively borrows a typed view after checking alignment and length.
    pub fn try_as_slice_mut<T: Pod>(&mut self) -> Result<&mut [T], CastError> {
        try_cast_slice_mut(self.as_bytes_mut())
    }
}

/// Proof-checked zero-copy read-only host borrow guard for a unified-memory [`GpuBuf<T>`].
///
/// While alive, holds a shared borrow of the [`GpuBuf`] (statically forbidding [`GpuBuf::free`],
/// [`GpuBuf::upload`], and [`DispatchEncoder::bind_rw`]) and an active host borrow on `backend`
/// (refusing any GPU kernel dispatch reading or writing this buffer with
/// [`GpuError::BufferHostBorrowed`]).
///
/// ```compile_fail,E0502
/// use bstd::gpu::{
///     Backend, DispatchEncoder, Gpu, GpuBuf, GpuLimits, MemoryKind, SafeKernelDesc,
///     SafeKernelRef, SimGpuBackend,
/// };
///
/// let limits = GpuLimits::DEFAULT;
/// let gpu = Gpu::grant_for_host(Backend::Cpu, MemoryKind::Unified, limits).unwrap();
/// let backend = SimGpuBackend::new(limits);
/// let kernel = SafeKernelRef::from_verified(SafeKernelDesc {
///     kernel_id: 1,
///     safety_cert_digest: [0x22; 32],
///     uniform_schema_hash: 0,
///     workgroup_size: [64, 1, 1],
///     max_gpu_fuel: 10_000,
/// }).unwrap();
///
/// let mut buf = GpuBuf::<f32>::alloc_zeroed(&gpu, &backend, 4).unwrap();
/// let view = buf.as_unified_slice(&gpu, &backend).unwrap();
/// let mut enc = DispatchEncoder::new(&kernel);
/// let _ = enc.bind_rw(0, &mut buf); // E0502: cannot mutably bind `buf` while `view` is alive
/// let _ = view.len();
/// ```
#[must_use = "unified-memory borrow guard holds the zero-copy CPU slice lease until dropped"]
pub struct UnifiedSlice<'a, 'b, T: Pod, B: GpuBackend> {
    id: GpuBufId,
    slice: Option<&'b [T]>,
    backend: &'b B,
    _buf: PhantomData<&'a GpuBuf<T>>,
    _proof: GpuUnifiedMemory,
}

macro_rules! unified_slice_access {
    ($guard:ident) => {
        impl<T: Pod, B: GpuBackend> $guard<'_, '_, T, B> {
            /// Returns the zero-copy read-only host slice bounded by the guard lifetime.
            #[inline]
            pub fn as_slice(&self) -> &[T] {
                self.slice.as_deref().unwrap_or_default()
            }

            /// Returns the [`GpuUnifiedMemory`] proof token that authorized this borrow.
            #[inline]
            pub const fn unified_proof(&self) -> GpuUnifiedMemory {
                self._proof
            }
        }

        impl<T: Pod, B: GpuBackend> Deref for $guard<'_, '_, T, B> {
            type Target = [T];

            #[inline]
            fn deref(&self) -> &[T] {
                self.as_slice()
            }
        }

        impl<T: Pod, B: GpuBackend> AsRef<[T]> for $guard<'_, '_, T, B> {
            #[inline]
            fn as_ref(&self) -> &[T] {
                self.as_slice()
            }
        }

        impl<T: Pod + fmt::Debug, B: GpuBackend> fmt::Debug for $guard<'_, '_, T, B> {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.debug_struct(core::stringify!($guard))
                    .field("id", &self.id)
                    .field("slice", &self.as_slice())
                    .finish()
            }
        }
    };
}

unified_slice_access!(UnifiedSlice);

impl<T: Pod, B: GpuBackend> Drop for UnifiedSlice<'_, '_, T, B> {
    fn drop(&mut self) {
        self.slice = None;
        self.backend.release_unified_slice(self.id);
    }
}

/// Proof-checked zero-copy exclusive mutable host borrow guard for a unified-memory [`GpuBuf<T>`].
///
/// While alive, holds an exclusive `&mut` borrow of the [`GpuBuf`] (statically forbidding both
/// [`DispatchEncoder::bind_ro`] and [`DispatchEncoder::bind_rw`], [`GpuBuf::upload`],
/// [`GpuBuf::download`], and [`GpuBuf::free`] at compile time) and marks the buffer exclusively
/// host-borrowed on `backend` until dropped.
///
/// ```compile_fail,E0502
/// use bstd::gpu::{
///     Backend, DispatchEncoder, Gpu, GpuBuf, GpuLimits, MemoryKind, SafeKernelDesc,
///     SafeKernelRef, SimGpuBackend,
/// };
///
/// let limits = GpuLimits::DEFAULT;
/// let gpu = Gpu::grant_for_host(Backend::Cpu, MemoryKind::Unified, limits).unwrap();
/// let backend = SimGpuBackend::new(limits);
/// let kernel = SafeKernelRef::from_verified(SafeKernelDesc {
///     kernel_id: 1,
///     safety_cert_digest: [0x22; 32],
///     uniform_schema_hash: 0,
///     workgroup_size: [64, 1, 1],
///     max_gpu_fuel: 10_000,
/// }).unwrap();
///
/// let mut buf = GpuBuf::<f32>::alloc_zeroed(&gpu, &backend, 4).unwrap();
/// let mut view = buf.as_unified_slice_mut(&gpu, &backend).unwrap();
/// let mut enc = DispatchEncoder::new(&kernel);
/// let _ = enc.bind_ro(0, &buf); // E0502: cannot bind `buf` for GPU reading while `view` is alive
/// view[0] = 1.0;
/// ```
#[must_use = "unified-memory borrow guard holds the exclusive zero-copy CPU slice lease until dropped"]
pub struct UnifiedSliceMut<'a, 'b, T: Pod, B: GpuBackend> {
    id: GpuBufId,
    slice: Option<&'b mut [T]>,
    backend: &'b B,
    _buf: PhantomData<&'a mut GpuBuf<T>>,
    _proof: GpuUnifiedMemory,
}

unified_slice_access!(UnifiedSliceMut);

impl<T: Pod, B: GpuBackend> UnifiedSliceMut<'_, '_, T, B> {
    /// Returns the zero-copy exclusive mutable host slice bounded by the guard lifetime.
    #[inline]
    pub fn as_mut_slice(&mut self) -> &mut [T] {
        self.slice.as_deref_mut().unwrap_or_default()
    }
}

impl<T: Pod, B: GpuBackend> DerefMut for UnifiedSliceMut<'_, '_, T, B> {
    #[inline]
    fn deref_mut(&mut self) -> &mut [T] {
        self.as_mut_slice()
    }
}

impl<T: Pod, B: GpuBackend> AsMut<[T]> for UnifiedSliceMut<'_, '_, T, B> {
    #[inline]
    fn as_mut(&mut self) -> &mut [T] {
        self.as_mut_slice()
    }
}

impl<T: Pod, B: GpuBackend> Drop for UnifiedSliceMut<'_, '_, T, B> {
    fn drop(&mut self) {
        self.slice = None;
        self.backend.release_unified_slice_mut(self.id);
    }
}

/// Computes the effective per-allocation VRAM byte ceiling from a [`Gpu`] capability.
#[blaze::nopanic]
#[blaze::noalloc]
#[blaze::nonblocking]
fn effective_vram_limit(gpu: &Gpu) -> u64 {
    match gpu.remaining_bytes() {
        Some(rem) => gpu.limits.max_buffer_bytes.min(rem),
        None => gpu.limits.max_buffer_bytes,
    }
}

/// Linear hardware BVH / ray-tracing acceleration structure built from a `Pod` geometry buffer.
///
/// Requires a [`GpuRayTracing`] capability proof obtained via [`Gpu::ray_tracing`] (zero silent
/// software fallback) and must be explicitly freed via [`AccelStruct::free`] or
/// [`blaze_own::DropWith::drop_with`].
#[blaze::linear]
#[must_use = "linear hardware AccelStruct must be freed via `AccelStruct::free` or `DropWith::drop_with`"]
pub struct AccelStruct {
    id: AccelStructId,
    primitive_count: u32,
    byte_len: u64,
    unfinished: Unfinished,
}

const _: () = {
    const fn is_send_sync<T: Send + Sync>() {}
    is_send_sync::<AccelStruct>();
};

impl AccelStruct {
    /// Builds a hardware BVH acceleration structure strictly from `&GpuBuf<V>` (`V: Pod`).
    ///
    /// Rejects empty geometry (`GpuError::EmptyGeometry`) and VRAM quota exhaustion
    /// (`GpuError::BufferQuotaExceeded`).
    #[track_caller]
    pub fn build<V: Pod, B: GpuBackend>(
        rt: GpuRayTracing,
        gpu: &Gpu,
        backend: &B,
        geometry: &GpuBuf<V>,
        primitive_count: u32,
    ) -> Result<Self, GpuError> {
        let _ = rt;
        if primitive_count == 0 || geometry.is_empty() {
            return Err(GpuError::EmptyGeometry);
        }
        let max_bytes = effective_vram_limit(gpu);
        let (id, byte_len) = backend.build_accel_struct(geometry.id(), primitive_count, max_bytes)?;
        Ok(Self {
            id,
            primitive_count,
            byte_len,
            unfinished: Unfinished::new("AccelStruct", "free(rt, backend) or drop_with(backend)"),
        })
    }

    /// Backend-assigned unique acceleration structure identifier.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn id(&self) -> AccelStructId {
        self.id
    }

    /// Number of geometry primitives indexed in this BVH.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn primitive_count(&self) -> u32 {
        self.primitive_count
    }

    /// VRAM bytes occupied by this BVH.
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn byte_len(&self) -> u64 {
        self.byte_len
    }

    /// Explicitly frees this acceleration structure back to `backend`, consuming the linear handle.
    #[blaze::consumes]
    pub fn free<B: GpuBackend>(self, rt: GpuRayTracing, backend: &B) -> Result<(), GpuError> {
        let _ = rt;
        let AccelStruct { id, primitive_count: _, byte_len, unfinished } = self;
        unfinished.finished();
        backend.free_accel_struct(id, byte_len)
    }
}

impl<'b, B: GpuBackend> DropWith<(GpuRayTracing, &'b B)> for AccelStruct {
    #[blaze::consumes]
    fn drop_with(self, (rt, backend): (GpuRayTracing, &'b B)) {
        let _ = self.free(rt, backend);
    }
}

impl<'b, B: GpuBackend> DropWith<&'b B> for AccelStruct {
    #[blaze::consumes]
    fn drop_with(self, backend: &'b B) {
        let AccelStruct { id, primitive_count: _, byte_len, unfinished } = self;
        unfinished.finished();
        let _ = backend.free_accel_struct(id, byte_len);
    }
}

impl fmt::Debug for AccelStruct {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("AccelStruct")
            .field("id", &self.id)
            .field("primitive_count", &self.primitive_count)
            .field("byte_len", &self.byte_len)
            .finish()
    }
}

/// Named descriptor passed to [`SafeKernelRef::from_verified`] (`#[blaze::args]`, Rule 83).
#[blaze::args]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SafeKernelDesc {
    /// Content-addressed kernel identifier.
    pub kernel_id: u128,
    /// Cryptographic digest of the compiler's static GPU safety certificate (must be non-zero).
    pub safety_cert_digest: [u8; 32],
    /// Schema hash of the kernel's uniform struct (`0` if the kernel takes no uniform block).
    pub uniform_schema_hash: u128,
    /// Workgroup local invocation size `[tx, ty, tz]` (every axis must be `>= 1`).
    pub workgroup_size: [u32; 3],
    /// Maximum shader fuel permitted for a single dispatch of this kernel (must be `>= 1`).
    pub max_gpu_fuel: u32,
}

/// Proof-carrying reference to a statically verified GPU kernel (Rule 74 `verify-once`).
///
/// Can ONLY be constructed through [`SafeKernelRef::from_verified`], which loudly rejects any
/// all-zero (unverified) `safety_cert_digest`, zero workgroup axis, or zero fuel cap.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct SafeKernelRef {
    kernel_id: u128,
    safety_cert_digest: [u8; 32],
    uniform_schema_hash: u128,
    workgroup_size: [u32; 3],
    max_gpu_fuel: u32,
}

impl SafeKernelRef {
    /// Validates and seals a verified kernel descriptor into a proof-carrying [`SafeKernelRef`].
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn from_verified(desc: SafeKernelDesc) -> Result<Self, GpuError> {
        let mut all_zero = true;
        for b in desc.safety_cert_digest {
            if b != 0 {
                all_zero = false;
            }
        }
        if all_zero {
            return Err(GpuError::UnverifiedKernel {
                kernel_id: desc.kernel_id,
            });
        }
        let [wx, wy, wz] = desc.workgroup_size;
        if wx == 0 || wy == 0 || wz == 0 {
            return Err(GpuError::InvalidWorkgroupSize {
                kernel_id: desc.kernel_id,
                workgroup_size: desc.workgroup_size,
            });
        }
        if desc.max_gpu_fuel == 0 {
            return Err(GpuError::InvalidFuelBudget {
                requested: 0,
                max: 0,
            });
        }
        Ok(Self {
            kernel_id: desc.kernel_id,
            safety_cert_digest: desc.safety_cert_digest,
            uniform_schema_hash: desc.uniform_schema_hash,
            workgroup_size: desc.workgroup_size,
            max_gpu_fuel: desc.max_gpu_fuel,
        })
    }

    #[inline]
    pub const fn kernel_id(&self) -> u128 {
        self.kernel_id
    }

    #[inline]
    pub const fn safety_cert_digest(&self) -> [u8; 32] {
        self.safety_cert_digest
    }

    #[inline]
    pub const fn uniform_schema_hash(&self) -> u128 {
        self.uniform_schema_hash
    }

    #[inline]
    pub const fn workgroup_size(&self) -> [u32; 3] {
        self.workgroup_size
    }

    #[inline]
    pub const fn max_gpu_fuel(&self) -> u32 {
        self.max_gpu_fuel
    }
}

/// Access mode of a buffer bound to a GPU dispatch slot.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BindingAccess {
    /// Immutable read-only buffer binding (`&'a GpuBuf<T>`).
    ReadOnly,
    /// Exclusive read-write buffer binding (`&'a mut GpuBuf<T>`).
    ReadWrite,
}

/// Sans-IO descriptor of one buffer bound to a [`DispatchEncoder`] / [`GpuDispatchNeed`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct BindingDesc {
    pub slot: u8,
    pub buf_id: GpuBufId,
    pub byte_len: u64,
    pub access: BindingAccess,
}

/// Sans-IO descriptor of one read-only hardware BVH bound to a ray-query dispatch.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct AccelBindingDesc {
    pub slot: u8,
    pub accel_id: AccelStructId,
    pub byte_len: u64,
    pub primitive_count: u32,
}

/// Kind of GPU dispatch carried by a [`GpuDispatchNeed`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum GpuDispatchKind {
    /// Standard compute shader dispatch.
    Compute,
    /// Hardware ray-query dispatch over one or more bound [`AccelStruct`] BVHs.
    RayQuery,
}

/// Terminal execution status of a [`GpuDispatchNeed`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum GpuDispatchStatus {
    /// Dispatch completed all workgroups within its GPU fuel budget.
    Completed,
    /// Dispatch hit its deterministic GPU fuel budget and halted safely.
    FuelExhausted,
    /// Host device rejected the dispatch (fault, unknown resource, or policy failure).
    DeviceRejected,
}

/// Deterministic execution and 4D billing receipt returned for every [`GpuDispatchNeed`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct GpuDispatchOutcome {
    /// Exact deterministic GPU shader fuel consumed.
    pub gpu_fuel_used: u64,
    /// Exact VRAM byte-milliseconds accrued while bound buffers were held.
    pub vram_bytes_ms: u64,
    /// Terminal completion status.
    pub status: GpuDispatchStatus,
}

/// Sans-IO description of a verified GPU compute or ray-query dispatch.
///
/// Implements [`blaze_machine::Request`] with `Answer<'s> = GpuDispatchOutcome`, letting
/// `#![blaze::sans_io]` serverless tenants yield verified GPU work without touching Metal,
/// Vulkan, or CUDA directly while metering exact GPU fuel and VRAM usage.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct GpuDispatchNeed {
    pub kind: GpuDispatchKind,
    pub kernel_id: u128,
    pub safety_cert_digest: [u8; 32],
    pub uniform_schema_hash: u128,
    pub grid: [u32; 3],
    pub workgroup_size: [u32; 3],
    pub bindings: [Option<BindingDesc>; MAX_SAFE_BINDINGS],
    pub binding_count: u8,
    pub accel_bindings: [Option<AccelBindingDesc>; MAX_ACCEL_BINDINGS],
    pub accel_binding_count: u8,
    pub uniform_bytes: [u8; MAX_UNIFORM_BYTES],
    pub uniform_len: u16,
    pub gpu_fuel_budget: u64,
    pub vram_bytes_bound: u64,
    /// Bounded BVH traversal steps per ray (`0` for [`GpuDispatchKind::Compute`], strictly `> 0`
    /// for [`GpuDispatchKind::RayQuery`]).
    pub max_ray_steps: u32,
}

impl Request for GpuDispatchNeed {
    type Answer<'s> = GpuDispatchOutcome;
}

impl GpuDispatchNeed {
    /// Total workgroups in `self.grid`, or `None` on zero dimension or `u64` overflow.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn total_workgroups(&self) -> Option<u64> {
        let [gx, gy, gz] = self.grid;
        if gx == 0 || gy == 0 || gz == 0 {
            return None;
        }
        let Some(xy) = (gx as u64).checked_mul(gy as u64) else {
            return None;
        };
        xy.checked_mul(gz as u64)
    }

    /// Re-validates all safety invariants of a [`GpuDispatchNeed`] against `limits` (used by
    /// serverless hosts before admitting tenant GPU work).
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn validate(&self, limits: &GpuLimits) -> Result<(), GpuError> {
        limits.validate()?;
        let mut all_zero = true;
        for b in self.safety_cert_digest {
            if b != 0 {
                all_zero = false;
            }
        }
        if all_zero {
            return Err(GpuError::UnverifiedKernel {
                kernel_id: self.kernel_id,
            });
        }
        let [wx, wy, wz] = self.workgroup_size;
        if wx == 0 || wy == 0 || wz == 0 {
            return Err(GpuError::InvalidWorkgroupSize {
                kernel_id: self.kernel_id,
                workgroup_size: self.workgroup_size,
            });
        }
        if self.total_workgroups().is_none() {
            return Err(GpuError::InvalidGrid {
                groups: self.grid,
                threads: self.workgroup_size,
            });
        }
        let [gx, gy, gz] = self.grid;
        if gx > limits.max_workgroups_x
            || gy > limits.max_workgroups_y
            || gz > limits.max_workgroups_z
        {
            return Err(GpuError::GridExceedsLimits {
                grid: self.grid,
                max: [
                    limits.max_workgroups_x,
                    limits.max_workgroups_y,
                    limits.max_workgroups_z,
                ],
            });
        }
        if self.gpu_fuel_budget == 0 || self.gpu_fuel_budget > limits.max_gpu_fuel {
            return Err(GpuError::InvalidFuelBudget {
                requested: self.gpu_fuel_budget,
                max: limits.max_gpu_fuel,
            });
        }
        let total_bindings = self
            .binding_count
            .saturating_add(self.accel_binding_count);
        if total_bindings > limits.max_bindings {
            return Err(GpuError::TooManyBindings {
                count: total_bindings,
                max: limits.max_bindings,
            });
        }
        let mut seen_slots: u32 = 0;
        let mut counted_bufs: u8 = 0;
        for slot_opt in self.bindings {
            let Some(entry) = slot_opt else { continue };
            if usize::from(entry.slot) >= MAX_SAFE_BINDINGS {
                return Err(GpuError::BindingSlotOutOfRange {
                    slot: entry.slot,
                    max_slots: MAX_SAFE_BINDINGS as u8,
                });
            }
            let bit = 1u32.wrapping_shl(u32::from(entry.slot));
            if (seen_slots & bit) != 0 {
                return Err(GpuError::DuplicateBindingSlot { slot: entry.slot });
            }
            seen_slots |= bit;
            counted_bufs = counted_bufs.saturating_add(1);
        }
        let mut counted_accels: u8 = 0;
        for slot_opt in self.accel_bindings {
            let Some(entry) = slot_opt else { continue };
            if usize::from(entry.slot) >= MAX_SAFE_BINDINGS {
                return Err(GpuError::BindingSlotOutOfRange {
                    slot: entry.slot,
                    max_slots: MAX_SAFE_BINDINGS as u8,
                });
            }
            let bit = 1u32.wrapping_shl(u32::from(entry.slot));
            if (seen_slots & bit) != 0 {
                return Err(GpuError::DuplicateBindingSlot { slot: entry.slot });
            }
            seen_slots |= bit;
            counted_accels = counted_accels.saturating_add(1);
        }
        if counted_bufs != self.binding_count || counted_accels != self.accel_binding_count {
            return Err(GpuError::TooManyBindings {
                count: counted_bufs.saturating_add(counted_accels),
                max: limits.max_bindings,
            });
        }
        match self.kind {
            GpuDispatchKind::Compute => {
                if self.accel_binding_count != 0 {
                    return Err(GpuError::UnexpectedAccelStructInCompute);
                }
                if self.max_ray_steps != 0 {
                    return Err(GpuError::InvalidRayStepBound {
                        max_ray_steps: self.max_ray_steps,
                    });
                }
            }
            GpuDispatchKind::RayQuery => {
                if !limits.supports_hw_ray_tracing {
                    return Err(GpuError::RayTracingUnsupported);
                }
                if self.max_ray_steps == 0 {
                    return Err(GpuError::InvalidRayStepBound { max_ray_steps: 0 });
                }
                if self.accel_binding_count == 0 {
                    return Err(GpuError::MissingAccelStruct);
                }
            }
        }
        Ok(())
    }

    /// Borrowed slice of the bound uniform bytes (`&self.uniform_bytes[..self.uniform_len]`).
    #[inline]
    pub fn uniform_slice(&self) -> &[u8] {
        let end = usize::from(self.uniform_len).min(MAX_UNIFORM_BYTES);
        &self.uniform_bytes[..end]
    }
}

/// Borrow-checked, race-free GPU compute & ray-query dispatch encoder.
///
/// Read-only inputs borrow `&'a GpuBuf<T>` ([`DispatchEncoder::bind_ro`]) and exclusive outputs
/// borrow `&'a mut GpuBuf<T>` ([`DispatchEncoder::bind_rw`]). Because every bound buffer's borrow
/// lives for `'a` and transfers into the linear [`GpuSubmission<'a>`], Rust's borrow checker
/// statically forbids aliasing `&buf` + `&mut buf` (`E0502`) or two `&mut buf` bindings (`E0499`)
/// in a single dispatch — eliminating GPU data races at compile time!
///
/// # Compile-Time Race Freedom
///
/// Aliasing a buffer as both read-only and read-write in one dispatch is refused at compile time:
///
/// ```compile_fail,E0502
/// use bstd::gpu::{
///     Backend, DispatchEncoder, Gpu, GpuBuf, GpuLimits, MemoryKind, SafeKernelDesc,
///     SafeKernelRef, SimGpuBackend,
/// };
///
/// let limits = GpuLimits::DEFAULT;
/// let gpu = Gpu::grant_for_host(Backend::Cpu, MemoryKind::Unified, limits).unwrap();
/// let backend = SimGpuBackend::new(limits);
/// let kernel = SafeKernelRef::from_verified(SafeKernelDesc {
///     kernel_id: 1,
///     safety_cert_digest: [0x11; 32],
///     uniform_schema_hash: 0,
///     workgroup_size: [64, 1, 1],
///     max_gpu_fuel: 10_000,
/// }).unwrap();
///
/// let mut buf = GpuBuf::<f32>::alloc_zeroed(&gpu, &backend, 16).unwrap();
/// let mut enc = DispatchEncoder::new(&kernel);
/// enc.bind_ro(0, &buf).unwrap();
/// enc.bind_rw(1, &mut buf).unwrap(); // E0502: cannot borrow `buf` as mutable while immutably borrowed
/// let _ = enc;
/// ```
///
/// Binding the same buffer mutably to two slots is also refused at compile time:
///
/// ```compile_fail,E0499
/// use bstd::gpu::{
///     Backend, DispatchEncoder, Gpu, GpuBuf, GpuLimits, MemoryKind, SafeKernelDesc,
///     SafeKernelRef, SimGpuBackend,
/// };
///
/// let limits = GpuLimits::DEFAULT;
/// let gpu = Gpu::grant_for_host(Backend::Cpu, MemoryKind::Unified, limits).unwrap();
/// let backend = SimGpuBackend::new(limits);
/// let kernel = SafeKernelRef::from_verified(SafeKernelDesc {
///     kernel_id: 1,
///     safety_cert_digest: [0x11; 32],
///     uniform_schema_hash: 0,
///     workgroup_size: [64, 1, 1],
///     max_gpu_fuel: 10_000,
/// }).unwrap();
///
/// let mut buf = GpuBuf::<f32>::alloc_zeroed(&gpu, &backend, 16).unwrap();
/// let mut enc = DispatchEncoder::new(&kernel);
/// enc.bind_rw(0, &mut buf).unwrap();
/// enc.bind_rw(1, &mut buf).unwrap(); // E0499: cannot borrow `buf` as mutable more than once
/// let _ = enc;
/// ```
pub struct DispatchEncoder<'a> {
    kernel: SafeKernelRef,
    bindings: [Option<BindingDesc>; MAX_SAFE_BINDINGS],
    binding_count: u8,
    accel_bindings: [Option<AccelBindingDesc>; MAX_ACCEL_BINDINGS],
    accel_binding_count: u8,
    used_slots_mask: u32,
    vram_bytes_bound: u64,
    uniform_bytes: [u8; MAX_UNIFORM_BYTES],
    uniform_len: u16,
    uniform_bound: bool,
    _borrows: PhantomData<&'a mut ()>,
}

impl<'a> DispatchEncoder<'a> {
    /// Starts encoding a dispatch for the verified `kernel`.
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub const fn new(kernel: &SafeKernelRef) -> Self {
        Self {
            kernel: *kernel,
            bindings: [None; MAX_SAFE_BINDINGS],
            binding_count: 0,
            accel_bindings: [None; MAX_ACCEL_BINDINGS],
            accel_binding_count: 0,
            used_slots_mask: 0,
            vram_bytes_bound: 0,
            uniform_bytes: [0u8; MAX_UNIFORM_BYTES],
            uniform_len: 0,
            uniform_bound: false,
            _borrows: PhantomData,
        }
    }

    /// Binds a read-only input buffer `&'a GpuBuf<T>` to `slot`.
    pub fn bind_ro<T: Pod>(&mut self, slot: u8, buf: &'a GpuBuf<T>) -> Result<(), GpuError> {
        self.insert_buf_binding(slot, buf.id(), buf.byte_len(), BindingAccess::ReadOnly)
    }

    /// Binds an exclusive read-write output buffer `&'a mut GpuBuf<T>` to `slot`.
    pub fn bind_rw<T: Pod>(&mut self, slot: u8, buf: &'a mut GpuBuf<T>) -> Result<(), GpuError> {
        self.insert_buf_binding(slot, buf.id(), buf.byte_len(), BindingAccess::ReadWrite)
    }

    /// Binds a read-only hardware BVH [`AccelStruct`] to `slot` for ray-query dispatches.
    pub fn bind_accel_struct(
        &mut self,
        rt: GpuRayTracing,
        slot: u8,
        tlas: &'a AccelStruct,
    ) -> Result<(), GpuError> {
        let _ = rt;
        if usize::from(slot) >= MAX_SAFE_BINDINGS {
            return Err(GpuError::BindingSlotOutOfRange {
                slot,
                max_slots: MAX_SAFE_BINDINGS as u8,
            });
        }
        let bit = 1u32 << slot;
        if (self.used_slots_mask & bit) != 0 {
            return Err(GpuError::DuplicateBindingSlot { slot });
        }
        let idx = usize::from(self.accel_binding_count);
        if idx >= MAX_ACCEL_BINDINGS {
            return Err(GpuError::TooManyBindings {
                count: self.accel_binding_count.saturating_add(1),
                max: MAX_ACCEL_BINDINGS as u8,
            });
        }
        self.accel_bindings[idx] = Some(AccelBindingDesc {
            slot,
            accel_id: tlas.id(),
            byte_len: tlas.byte_len(),
            primitive_count: tlas.primitive_count(),
        });
        self.accel_binding_count += 1;
        self.used_slots_mask |= bit;
        self.vram_bytes_bound = self.vram_bytes_bound.saturating_add(tlas.byte_len());
        Ok(())
    }

    /// Binds a `Pod` uniform struct after verifying its `schema_hash` matches
    /// [`SafeKernelRef::uniform_schema_hash`].
    pub fn bind_uniform<U: Pod>(&mut self, schema_hash: u128, val: &U) -> Result<(), GpuError> {
        if schema_hash != self.kernel.uniform_schema_hash() {
            return Err(GpuError::UniformSchemaMismatch {
                expected: self.kernel.uniform_schema_hash(),
                actual: schema_hash,
            });
        }
        if self.uniform_bound {
            return Err(GpuError::DuplicateUniformBinding);
        }
        let raw = bytes_of(val);
        if raw.len() > MAX_UNIFORM_BYTES {
            return Err(GpuError::UniformTooLarge {
                max: MAX_UNIFORM_BYTES,
                actual: raw.len(),
            });
        }
        self.uniform_bytes[..raw.len()].copy_from_slice(raw);
        self.uniform_len = raw.len() as u16;
        self.uniform_bound = true;
        Ok(())
    }

    fn insert_buf_binding(
        &mut self,
        slot: u8,
        buf_id: GpuBufId,
        byte_len: u64,
        access: BindingAccess,
    ) -> Result<(), GpuError> {
        if usize::from(slot) >= MAX_SAFE_BINDINGS {
            return Err(GpuError::BindingSlotOutOfRange {
                slot,
                max_slots: MAX_SAFE_BINDINGS as u8,
            });
        }
        let bit = 1u32 << slot;
        if (self.used_slots_mask & bit) != 0 {
            return Err(GpuError::DuplicateBindingSlot { slot });
        }
        let idx = usize::from(self.binding_count);
        if idx >= MAX_SAFE_BINDINGS {
            return Err(GpuError::TooManyBindings {
                count: self.binding_count.saturating_add(1),
                max: MAX_SAFE_BINDINGS as u8,
            });
        }
        self.bindings[idx] = Some(BindingDesc {
            slot,
            buf_id,
            byte_len,
            access,
        });
        self.binding_count += 1;
        self.used_slots_mask |= bit;
        self.vram_bytes_bound = self.vram_bytes_bound.saturating_add(byte_len);
        Ok(())
    }

    /// Number of bound buffers.
    #[inline]
    pub const fn binding_count(&self) -> usize {
        self.binding_count as usize
    }

    /// Number of bound acceleration structures.
    #[inline]
    pub const fn accel_binding_count(&self) -> usize {
        self.accel_binding_count as usize
    }

    /// Total VRAM bytes currently bound across buffers and acceleration structures.
    #[inline]
    pub const fn vram_bytes_bound(&self) -> u64 {
        self.vram_bytes_bound
    }

    fn build_need(
        self,
        gpu: &Gpu,
        kind: GpuDispatchKind,
        grid: [u32; 3],
        gpu_fuel_budget: u64,
        max_ray_steps: u32,
    ) -> Result<GpuDispatchNeed, GpuError> {
        let limits = gpu.limits();
        if self.kernel.uniform_schema_hash() != 0 && !self.uniform_bound {
            return Err(GpuError::MissingUniform {
                expected_schema_hash: self.kernel.uniform_schema_hash(),
            });
        }
        let max_fuel = limits.max_gpu_fuel.min(u64::from(self.kernel.max_gpu_fuel()));
        if gpu_fuel_budget == 0 || gpu_fuel_budget > max_fuel {
            return Err(GpuError::InvalidFuelBudget {
                requested: gpu_fuel_budget,
                max: max_fuel,
            });
        }
        let need = GpuDispatchNeed {
            kind,
            kernel_id: self.kernel.kernel_id(),
            safety_cert_digest: self.kernel.safety_cert_digest(),
            uniform_schema_hash: self.kernel.uniform_schema_hash(),
            grid,
            workgroup_size: self.kernel.workgroup_size(),
            bindings: self.bindings,
            binding_count: self.binding_count,
            accel_bindings: self.accel_bindings,
            accel_binding_count: self.accel_binding_count,
            uniform_bytes: self.uniform_bytes,
            uniform_len: self.uniform_len,
            gpu_fuel_budget,
            vram_bytes_bound: self.vram_bytes_bound,
            max_ray_steps,
        };
        need.validate(&limits)?;
        Ok(need)
    }

    /// Finalizes a validated sans-IO compute [`GpuDispatchNeed`] without submitting to a backend
    /// (for serverless tenants yielding GPU work through [`blaze_machine::Machine`]).
    pub fn into_need(
        self,
        gpu: &Gpu,
        grid: [u32; 3],
        gpu_fuel_budget: u64,
    ) -> Result<GpuDispatchNeed, GpuError> {
        self.build_need(gpu, GpuDispatchKind::Compute, grid, gpu_fuel_budget, 0)
    }

    /// Finalizes a validated sans-IO hardware ray-query [`GpuDispatchNeed`].
    pub fn into_ray_query_need(
        self,
        gpu: &Gpu,
        rt: GpuRayTracing,
        grid: [u32; 3],
        gpu_fuel_budget: u64,
        max_ray_steps: u32,
    ) -> Result<GpuDispatchNeed, GpuError> {
        let _ = rt;
        self.build_need(
            gpu,
            GpuDispatchKind::RayQuery,
            grid,
            gpu_fuel_budget,
            max_ray_steps,
        )
    }

    /// Submits a compute dispatch to `backend`, returning a linear [`GpuSubmission<'a>`] that
    /// holds all bound buffer borrows until [`GpuSubmission::wait`] completes.
    #[track_caller]
    pub fn submit<B: GpuBackend>(
        self,
        gpu: &Gpu,
        backend: &B,
        grid: [u32; 3],
        gpu_fuel_budget: u64,
    ) -> Result<GpuSubmission<'a>, GpuError> {
        let need = self.into_need(gpu, grid, gpu_fuel_budget)?;
        let id = backend.submit_need(need)?;
        Ok(GpuSubmission {
            id,
            need,
            _borrows: PhantomData,
            unfinished: Unfinished::new("GpuSubmission", "wait(gpu, backend) or drop_with(backend)"),
        })
    }

    /// Submits a hardware ray-query dispatch to `backend`, requiring a [`GpuRayTracing`]
    /// capability proof and returning a linear [`GpuSubmission<'a>`].
    #[track_caller]
    pub fn submit_ray_query<B: GpuBackend>(
        self,
        gpu: &Gpu,
        rt: GpuRayTracing,
        backend: &B,
        grid: [u32; 3],
        gpu_fuel_budget: u64,
        max_ray_steps: u32,
    ) -> Result<GpuSubmission<'a>, GpuError> {
        let need = self.into_ray_query_need(gpu, rt, grid, gpu_fuel_budget, max_ray_steps)?;
        let id = backend.submit_need(need)?;
        Ok(GpuSubmission {
            id,
            need,
            _borrows: PhantomData,
            unfinished: Unfinished::new("GpuSubmission", "wait(gpu, backend) or drop_with(backend)"),
        })
    }
}

/// Linear handle to an in-flight GPU dispatch borrowing all bound [`GpuBuf`] and [`AccelStruct`]
/// resources for `'a`.
///
/// Must be consumed via [`GpuSubmission::wait`] (or [`blaze_own::DropWith::drop_with`]). While a
/// `GpuSubmission<'a>` is live, `in_flight_dma` is incremented and Rust's borrow checker statically
/// forbids freeing or mutating any bound buffer (and forbids reading any `ReadWrite` output
/// buffer) — eliminating GPU use-after-free and CPU/GPU data races at compile time!
///
/// # Compile-Time UAF & Overwrite Prevention
///
/// Freeing a bound buffer while a submission is still in flight is refused at compile time:
///
/// ```compile_fail,E0505
/// use bstd::gpu::{
///     Backend, DispatchEncoder, Gpu, GpuBuf, GpuLimits, MemoryKind, SafeKernelDesc,
///     SafeKernelRef, SimGpuBackend,
/// };
///
/// let limits = GpuLimits::DEFAULT;
/// let gpu = Gpu::grant_for_host(Backend::Cpu, MemoryKind::Unified, limits).unwrap();
/// let backend = SimGpuBackend::new(limits);
/// let kernel = SafeKernelRef::from_verified(SafeKernelDesc {
///     kernel_id: 1,
///     safety_cert_digest: [0x22; 32],
///     uniform_schema_hash: 0,
///     workgroup_size: [64, 1, 1],
///     max_gpu_fuel: 10_000,
/// }).unwrap();
///
/// let buf_in = GpuBuf::<f32>::alloc_zeroed(&gpu, &backend, 16).unwrap();
/// let mut buf_out = GpuBuf::<f32>::alloc_zeroed(&gpu, &backend, 16).unwrap();
/// let mut enc = DispatchEncoder::new(&kernel);
/// enc.bind_ro(0, &buf_in).unwrap();
/// enc.bind_rw(1, &mut buf_out).unwrap();
/// let sub = enc.submit(&gpu, &backend, [1, 1, 1], 1_000).unwrap();
/// let _ = buf_in.free(&gpu, &backend); // E0505: cannot move out of `buf_in` while borrowed by `sub`
/// let _ = sub.wait(&gpu, &backend);
/// ```
///
/// Mutating / uploading into a bound buffer while a submission is still in flight is also refused:
///
/// ```compile_fail,E0499
/// use bstd::gpu::{
///     Backend, DispatchEncoder, Gpu, GpuBuf, GpuLimits, MemoryKind, SafeKernelDesc,
///     SafeKernelRef, SimGpuBackend,
/// };
///
/// let limits = GpuLimits::DEFAULT;
/// let gpu = Gpu::grant_for_host(Backend::Cpu, MemoryKind::Unified, limits).unwrap();
/// let backend = SimGpuBackend::new(limits);
/// let kernel = SafeKernelRef::from_verified(SafeKernelDesc {
///     kernel_id: 1,
///     safety_cert_digest: [0x22; 32],
///     uniform_schema_hash: 0,
///     workgroup_size: [64, 1, 1],
///     max_gpu_fuel: 10_000,
/// }).unwrap();
///
/// let buf_in = GpuBuf::<f32>::alloc_zeroed(&gpu, &backend, 4).unwrap();
/// let mut buf_out = GpuBuf::<f32>::alloc_zeroed(&gpu, &backend, 4).unwrap();
/// let mut enc = DispatchEncoder::new(&kernel);
/// enc.bind_ro(0, &buf_in).unwrap();
/// enc.bind_rw(1, &mut buf_out).unwrap();
/// let sub = enc.submit(&gpu, &backend, [1, 1, 1], 1_000).unwrap();
/// let _ = buf_out.upload(&gpu, &backend, &[1.0, 2.0, 3.0, 4.0]); // E0499: borrowed by `sub`
/// let _ = sub.wait(&gpu, &backend);
/// ```
#[blaze::linear]
#[must_use = "in-flight GPU submission must be awaited via `GpuSubmission::wait`"]
pub struct GpuSubmission<'a> {
    id: SubmissionId,
    need: GpuDispatchNeed,
    _borrows: PhantomData<&'a mut ()>,
    unfinished: Unfinished,
}

impl<'a> GpuSubmission<'a> {
    /// Backend-assigned submission identifier.
    #[inline]
    pub const fn id(&self) -> SubmissionId {
        self.id
    }

    /// The validated sans-IO dispatch descriptor currently in flight.
    #[inline]
    pub const fn need(&self) -> &GpuDispatchNeed {
        &self.need
    }

    /// Awaits completion of this dispatch on `backend`, decrementing `in_flight_dma`, releasing
    /// the `'a` buffer borrows, and returning the deterministic [`GpuDispatchOutcome`] receipt.
    #[blaze::consumes]
    pub fn wait<B: GpuBackend>(
        self,
        gpu: &Gpu,
        backend: &B,
    ) -> Result<GpuDispatchOutcome, GpuError> {
        let _ = gpu;
        let GpuSubmission { id, need: _, _borrows: _, unfinished } = self;
        unfinished.finished();
        backend.complete_submission(id)
    }
}

impl<'a, 'b, B: GpuBackend> DropWith<&'b B> for GpuSubmission<'a> {
    #[blaze::consumes]
    fn drop_with(self, backend: &'b B) {
        let GpuSubmission { id, need: _, _borrows: _, unfinished } = self;
        unfinished.finished();
        let _ = backend.complete_submission(id);
    }
}

impl fmt::Debug for GpuSubmission<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("GpuSubmission")
            .field("id", &self.id)
            .field("kernel_id", &self.need.kernel_id)
            .field("kind", &self.need.kind)
            .field("grid", &self.need.grid)
            .finish()
    }
}

/// Low-level device VRAM and dispatch submission interface implemented by hardware drivers
/// (Metal / Vulkan / CUDA) and the deterministic [`SimGpuBackend`].
pub trait GpuBackend {
    /// Allocates `byte_len` bytes of zero-initialized VRAM, enforcing `max_buffer_bytes` and the
    /// backend's VRAM quota.
    fn alloc_vram(&self, byte_len: u64, max_buffer_bytes: u64) -> Result<GpuBufId, GpuError>;

    /// Releases a live VRAM buffer back to the backend.
    fn free_vram(&self, id: GpuBufId, byte_len: u64) -> Result<(), GpuError>;

    /// Copies `bytes` from CPU memory into the VRAM buffer `id`.
    fn write_vram(&self, id: GpuBufId, bytes: &[u8]) -> Result<(), GpuError>;

    /// Copies bytes from the VRAM buffer `id` into `dst`.
    fn read_vram(&self, id: GpuBufId, dst: &mut [u8]) -> Result<(), GpuError>;

    /// Builds a hardware BVH from `geometry_id` covering `primitive_count` primitives.
    /// Returns `(accel_id, bvh_vram_bytes)`.
    fn build_accel_struct(
        &self,
        geometry_id: GpuBufId,
        primitive_count: u32,
        max_buffer_bytes: u64,
    ) -> Result<(AccelStructId, u64), GpuError>;

    /// Releases a live hardware BVH back to the backend.
    fn free_accel_struct(&self, id: AccelStructId, byte_len: u64) -> Result<(), GpuError>;

    /// Enqueues a validated [`GpuDispatchNeed`], incrementing `in_flight_dma`.
    fn submit_need(&self, need: GpuDispatchNeed) -> Result<SubmissionId, GpuError>;

    /// Completes an in-flight submission, decrementing `in_flight_dma` and returning its
    /// deterministic [`GpuDispatchOutcome`].
    fn complete_submission(&self, id: SubmissionId) -> Result<GpuDispatchOutcome, GpuError>;

    /// Live VRAM bytes currently allocated (buffers + acceleration structures).
    fn vram_bytes(&self) -> u64;

    /// Number of currently live [`GpuBuf`] allocations.
    fn live_buffers(&self) -> u32;

    /// Number of currently live [`AccelStruct`] allocations.
    fn live_accel_structs(&self) -> u32;

    /// Number of submissions currently in flight.
    fn in_flight_dma(&self) -> u32;

    /// Pins a shared byte view until the returned guard drops.
    fn borrow_unified_bytes(
        &self,
        id: GpuBufId,
        byte_len: u64,
    ) -> Result<UnifiedBytesGuard<'_, Self>, GpuError>
    where
        Self: Sized,
    {
        let expected = usize::try_from(byte_len)
            .map_err(|_| GpuError::OutOfMemory { asked: byte_len })?;
        let guard = UnifiedBytesGuard {
            bytes: Some(self.unified_slice(id, byte_len)?),
            id,
            backend: self,
        };
        let actual = guard.as_bytes().len();
        if actual != expected {
            return Err(GpuError::LengthMismatch { expected, actual });
        }
        Ok(guard)
    }

    /// Pins an exclusive byte view until the returned guard drops.
    fn borrow_unified_bytes_mut(
        &self,
        id: GpuBufId,
        byte_len: u64,
    ) -> Result<UnifiedBytesMutGuard<'_, Self>, GpuError>
    where
        Self: Sized,
    {
        let expected = usize::try_from(byte_len)
            .map_err(|_| GpuError::OutOfMemory { asked: byte_len })?;
        let guard = UnifiedBytesMutGuard {
            bytes: Some(self.unified_slice_mut(id, byte_len)?),
            id,
            backend: self,
        };
        let actual = guard.as_bytes().len();
        if actual != expected {
            return Err(GpuError::LengthMismatch { expected, actual });
        }
        Ok(guard)
    }

    /// Runs a callback with a shared host borrow of the buffer.
    fn with_unified_bytes<R>(
        &self,
        id: GpuBufId,
        byte_len: u64,
        f: impl FnOnce(&[u8]) -> R,
    ) -> Result<R, GpuError>
    where
        Self: Sized,
    {
        let guard = self.borrow_unified_bytes(id, byte_len)?;
        Ok(f(guard.as_bytes()))
    }

    /// Runs a callback with an exclusive host borrow of the buffer.
    fn with_unified_bytes_mut<R>(
        &self,
        id: GpuBufId,
        byte_len: u64,
        f: impl FnOnce(&mut [u8]) -> R,
    ) -> Result<R, GpuError>
    where
        Self: Sized,
    {
        let mut guard = self.borrow_unified_bytes_mut(id, byte_len)?;
        Ok(f(guard.as_bytes_mut()))
    }

    /// Driver hook for a zero-copy read-only byte view. Callers use
    /// [`Self::borrow_unified_bytes`] or [`Self::with_unified_bytes`].
    ///
    /// Discrete-VRAM backends return `Err(GpuError::NotUnifiedMemory)` by default (Rule 3: zero
    /// silent staging-copy fallback). Unified-memory backends must keep the buffer pinned and
    /// refuse freeing or GPU dispatches on `id` until [`Self::release_unified_slice`] runs.
    fn unified_slice(&self, id: GpuBufId, byte_len: u64) -> Result<UnifiedBytes<'_>, GpuError> {
        let _ = (id, byte_len);
        Err(GpuError::NotUnifiedMemory)
    }

    /// Driver hook for a zero-copy exclusive byte view. Callers use
    /// [`Self::borrow_unified_bytes_mut`] or [`Self::with_unified_bytes_mut`].
    ///
    /// Discrete-VRAM backends return `Err(GpuError::NotUnifiedMemory)` by default. Unified-memory
    /// backends must enforce exclusive host access and refuse freeing, reads/writes, or GPU
    /// dispatches on `id` until [`Self::release_unified_slice_mut`] runs.
    fn unified_slice_mut(
        &self,
        id: GpuBufId,
        byte_len: u64,
    ) -> Result<UnifiedBytesMut<'_>, GpuError> {
        let _ = (id, byte_len);
        Err(GpuError::NotUnifiedMemory)
    }

    /// Releases a read-only unified-memory host borrow acquired via [`Self::unified_slice`].
    ///
    /// Only guards may call this hook, after clearing their views. Calling it directly
    /// can invalidate live references. Use [`Self::borrow_unified_bytes`] or
    /// [`Self::with_unified_bytes`]. H118 removes ID-based release once
    /// `MetalGpuBackend` migrates.
    fn release_unified_slice(&self, id: GpuBufId) {
        let _ = id;
    }

    /// Releases an exclusive mutable unified-memory host borrow acquired via
    /// [`Self::unified_slice_mut`].
    ///
    /// Only guards may call this hook, after clearing their views. Calling it directly
    /// can invalidate live references. Use [`Self::borrow_unified_bytes_mut`] or
    /// [`Self::with_unified_bytes_mut`]. H118 removes ID-based release once
    /// `MetalGpuBackend` migrates.
    fn release_unified_slice_mut(&self, id: GpuBufId) {
        let _ = id;
    }
}

/// Maximum live [`GpuBuf`] handles tracked by [`SimGpuBackend`].
const MAX_SIM_BUFFERS: usize = 64;
/// Maximum live [`AccelStruct`] handles tracked by [`SimGpuBackend`].
const MAX_SIM_ACCELS: usize = 16;
/// Maximum concurrent in-flight submissions tracked by [`SimGpuBackend`].
const MAX_SIM_SUBMISSIONS: usize = 64;
/// Maximum registered simulated kernel behaviors on [`SimGpuBackend`].
const MAX_SIM_KERNELS: usize = 16;
/// Inline `#![no_std]` zero-heap byte pool for simulated buffer contents (compacted on free).
const SIM_DATA_POOL_BYTES: usize = 16 * 1024;
/// Bytes per primitive charged for simulated BVH acceleration structures.
const SIM_BVH_BYTES_PER_PRIMITIVE: u64 = 64;

/// Deterministic kernel behavior selectable per `kernel_id` in [`SimGpuBackend`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SimKernelBehavior {
    /// Accounts fuel and `vram_bytes_ms` without mutating buffers.
    MeterOnly,
    /// Reads `f32` elements from binding slot 0 (`ReadOnly`), reads `(scale: f32, bias: f32)`
    /// from the first 8 bytes of `uniform_bytes`, and writes `scale * x + bias` to slot 1 (`ReadWrite`).
    ScaleBiasF32,
    /// Reads `primitive_count` from the first bound [`AccelStruct`] and writes
    /// `[primitive_count, max_ray_steps]` as two `u32`s into binding slot 0 (`ReadWrite`).
    RayQueryProbe,
}

/// Planted-bug switches for DST oracle control tests (Rule 43 `dst-not-review`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SimGpuPlant {
    /// Real implementation, no bug planted.
    None,
    /// Planted bug: forgets to subtract freed VRAM bytes on `free_vram`.
    LeakVramOnFree,
    /// Planted bug: reports `gpu_fuel_used = 0` when a dispatch exhausts fuel.
    DropFuelBillingOnExhaust,
    /// Planted bug: forgets to decrement `in_flight_dma` on completion.
    LeakInFlightOnComplete,
}

#[derive(Clone, Copy)]
struct SimBufSlot {
    id: GpuBufId,
    byte_len: u64,
    data_offset: usize,
    data_len: usize,
    has_backing: bool,
}

#[derive(Clone, Copy)]
struct SimAccelSlot {
    id: AccelStructId,
    primitive_count: u32,
    byte_len: u64,
}

#[derive(Clone, Copy)]
struct SimSubmissionSlot {
    id: SubmissionId,
    need: GpuDispatchNeed,
}

#[derive(Clone, Copy)]
struct SimKernelEntry {
    kernel_id: u128,
    behavior: SimKernelBehavior,
}

struct SimGpuState {
    next_buf_id: u64,
    next_accel_id: u64,
    next_sub_id: u64,
    live_buffers: u32,
    live_accel_structs: u32,
    vram_bytes: u64,
    in_flight_dma: u32,
    total_dispatches: u64,
    total_gpu_fuel_used: u64,
    total_vram_bytes_ms: u64,
    reject_next_dispatch: bool,
    buffers: [Option<SimBufSlot>; MAX_SIM_BUFFERS],
    accels: [Option<SimAccelSlot>; MAX_SIM_ACCELS],
    submissions: [Option<SimSubmissionSlot>; MAX_SIM_SUBMISSIONS],
    kernels: [Option<SimKernelEntry>; MAX_SIM_KERNELS],
    pool: [u8; SIM_DATA_POOL_BYTES],
    pool_used: usize,
}

impl SimGpuState {
    const fn new() -> Self {
        Self {
            next_buf_id: 1,
            next_accel_id: 1,
            next_sub_id: 1,
            live_buffers: 0,
            live_accel_structs: 0,
            vram_bytes: 0,
            in_flight_dma: 0,
            total_dispatches: 0,
            total_gpu_fuel_used: 0,
            total_vram_bytes_ms: 0,
            reject_next_dispatch: false,
            buffers: [None; MAX_SIM_BUFFERS],
            accels: [None; MAX_SIM_ACCELS],
            submissions: [None; MAX_SIM_SUBMISSIONS],
            kernels: [None; MAX_SIM_KERNELS],
            pool: [0u8; SIM_DATA_POOL_BYTES],
            pool_used: 0,
        }
    }

    fn find_buf_index(&self, id: GpuBufId) -> Option<usize> {
        self.buffers
            .iter()
            .position(|slot| matches!(slot, Some(s) if s.id == id))
    }

    fn find_accel_index(&self, id: AccelStructId) -> Option<usize> {
        self.accels
            .iter()
            .position(|slot| matches!(slot, Some(s) if s.id == id))
    }

    fn kernel_behavior(&self, kernel_id: u128) -> SimKernelBehavior {
        for entry in self.kernels.iter().flatten() {
            if entry.kernel_id == kernel_id {
                return entry.behavior;
            }
        }
        SimKernelBehavior::MeterOnly
    }
}

/// Deterministic zero-hardware GPU backend for unit tests, serverless simulation, and DSTs.
///
/// Strictly `#![no_std]`, `#![forbid(unsafe_code)]`, zero heap allocation, and protected by a
/// named [`blaze_core::lock::Lock`] (Rule 12 `standard-structures`). Implements both
/// [`GpuBackend`] and [`blaze_machine::Handler<GpuDispatchNeed>`].
pub struct SimGpuBackend {
    limits: GpuLimits,
    vram_quota_bytes: u64,
    fuel_per_workgroup: u64,
    ms_per_workgroup: u64,
    plant: SimGpuPlant,
    state: Lock<SimGpuState>,
}

const _: () = {
    const fn is_send_sync<T: Send + Sync>() {}
    is_send_sync::<SimGpuBackend>();
};

impl SimGpuBackend {
    /// Creates a deterministic simulation backend enforcing `limits` (with VRAM quota equal to
    /// `limits.max_buffer_bytes`, `64` fuel/workgroup, and `1` ms/workgroup).
    pub fn new(limits: GpuLimits) -> Self {
        Self::with_config(limits, limits.max_buffer_bytes, 64, 1, SimGpuPlant::None)
    }

    /// Creates a deterministic simulation backend with explicit VRAM quota and cost model.
    pub fn with_config(
        limits: GpuLimits,
        vram_quota_bytes: u64,
        fuel_per_workgroup: u64,
        ms_per_workgroup: u64,
        plant: SimGpuPlant,
    ) -> Self {
        Self {
            limits,
            vram_quota_bytes,
            fuel_per_workgroup: fuel_per_workgroup.max(1),
            ms_per_workgroup: ms_per_workgroup.max(1),
            plant,
            #[blaze::lock_exception(tried = "claimed", why = "SimGpuBackend shares deterministic simulation state across &self GpuBackend trait methods")]
            state: Lock::new("bstd.gpu.sim_backend", SimGpuState::new()),
        }
    }

    /// Registers a deterministic simulated kernel implementation for `kernel_id`.
    pub fn register_kernel(
        &self,
        kernel_id: u128,
        behavior: SimKernelBehavior,
    ) -> Result<(), GpuError> {
        let mut st = self.state.lock();
        for slot in st.kernels.iter_mut() {
            if let Some(existing) = slot.as_mut().filter(|entry| entry.kernel_id == kernel_id) {
                existing.behavior = behavior;
                return Ok(());
            }
        }
        for slot in st.kernels.iter_mut() {
            if slot.is_none() {
                *slot = Some(SimKernelEntry {
                    kernel_id,
                    behavior,
                });
                return Ok(());
            }
        }
        Err(GpuError::BackendTableFull {
            table: "sim_kernels",
            capacity: MAX_SIM_KERNELS,
        })
    }

    /// Fault-injection switch: causes the next completed dispatch to return
    /// [`GpuDispatchStatus::DeviceRejected`].
    pub fn set_reject_next_dispatch(&self, reject: bool) {
        self.state.lock().reject_next_dispatch = reject;
    }

    /// Cumulative dispatches executed on this backend.
    pub fn total_dispatches(&self) -> u64 {
        self.state.lock().total_dispatches
    }

    /// Cumulative GPU fuel billed across all dispatches.
    pub fn total_gpu_fuel_used(&self) -> u64 {
        self.state.lock().total_gpu_fuel_used
    }

    /// Cumulative VRAM byte-milliseconds billed across all dispatches.
    pub fn total_vram_bytes_ms(&self) -> u64 {
        self.state.lock().total_vram_bytes_ms
    }

    /// Directly executes a sans-IO [`GpuDispatchNeed`] and returns its deterministic
    /// [`GpuDispatchOutcome`] receipt (used by serverless hosts and [`Handler<GpuDispatchNeed>`]).
    pub fn execute_need(&self, need: GpuDispatchNeed) -> Result<GpuDispatchOutcome, GpuError> {
        need.validate(&self.limits)?;
        let mut st = self.state.lock();
        Ok(self.run_need_locked(&mut st, &need))
    }

    fn run_need_locked(&self, st: &mut SimGpuState, need: &GpuDispatchNeed) -> GpuDispatchOutcome {
        if st.reject_next_dispatch {
            st.reject_next_dispatch = false;
            st.total_dispatches = st.total_dispatches.saturating_add(1);
            return GpuDispatchOutcome {
                gpu_fuel_used: 0,
                vram_bytes_ms: 0,
                status: GpuDispatchStatus::DeviceRejected,
            };
        }

        // Verify every referenced buffer and acceleration structure is currently live.
        for binding in need.bindings.iter().flatten() {
            if st.find_buf_index(binding.buf_id).is_none() {
                st.total_dispatches = st.total_dispatches.saturating_add(1);
                return GpuDispatchOutcome {
                    gpu_fuel_used: 0,
                    vram_bytes_ms: 0,
                    status: GpuDispatchStatus::DeviceRejected,
                };
            }
        }
        for accel in need.accel_bindings.iter().flatten() {
            if st.find_accel_index(accel.accel_id).is_none() {
                st.total_dispatches = st.total_dispatches.saturating_add(1);
                return GpuDispatchOutcome {
                    gpu_fuel_used: 0,
                    vram_bytes_ms: 0,
                    status: GpuDispatchStatus::DeviceRejected,
                };
            }
        }

        let groups = need.total_workgroups().unwrap_or(1);
        let fuel_per_group = match need.kind {
            GpuDispatchKind::Compute => self.fuel_per_workgroup,
            GpuDispatchKind::RayQuery => self
                .fuel_per_workgroup
                .saturating_add(u64::from(need.max_ray_steps)),
        };
        let required_fuel = groups.saturating_mul(fuel_per_group);

        if required_fuel > need.gpu_fuel_budget {
            let gpu_fuel_used = match self.plant {
                SimGpuPlant::DropFuelBillingOnExhaust => 0,
                SimGpuPlant::None
                | SimGpuPlant::LeakVramOnFree
                | SimGpuPlant::LeakInFlightOnComplete => need.gpu_fuel_budget,
            };
            let executed_groups = (need.gpu_fuel_budget / fuel_per_group.max(1)).max(1);
            let elapsed_ms = executed_groups.saturating_mul(self.ms_per_workgroup);
            let vram_bytes_ms = need.vram_bytes_bound.saturating_mul(elapsed_ms);
            st.total_dispatches = st.total_dispatches.saturating_add(1);
            st.total_gpu_fuel_used = st.total_gpu_fuel_used.saturating_add(gpu_fuel_used);
            st.total_vram_bytes_ms = st.total_vram_bytes_ms.saturating_add(vram_bytes_ms);
            return GpuDispatchOutcome {
                gpu_fuel_used,
                vram_bytes_ms,
                status: GpuDispatchStatus::FuelExhausted,
            };
        }

        let behavior = st.kernel_behavior(need.kernel_id);
        match behavior {
            SimKernelBehavior::MeterOnly => {}
            SimKernelBehavior::ScaleBiasF32 => {
                Self::exec_scale_bias_f32(st, need);
            }
            SimKernelBehavior::RayQueryProbe => {
                Self::exec_ray_query_probe(st, need);
            }
        }

        let gpu_fuel_used = required_fuel;
        let elapsed_ms = groups.saturating_mul(self.ms_per_workgroup).max(1);
        let vram_bytes_ms = need.vram_bytes_bound.saturating_mul(elapsed_ms);
        st.total_dispatches = st.total_dispatches.saturating_add(1);
        st.total_gpu_fuel_used = st.total_gpu_fuel_used.saturating_add(gpu_fuel_used);
        st.total_vram_bytes_ms = st.total_vram_bytes_ms.saturating_add(vram_bytes_ms);
        GpuDispatchOutcome {
            gpu_fuel_used,
            vram_bytes_ms,
            status: GpuDispatchStatus::Completed,
        }
    }

    fn exec_scale_bias_f32(st: &mut SimGpuState, need: &GpuDispatchNeed) {
        let uniform = need.uniform_slice();
        if uniform.len() < 8 {
            return;
        }
        let Ok(scale) = try_pod_read_unaligned::<f32>(&uniform[0..4]) else {
            return;
        };
        let Ok(bias) = try_pod_read_unaligned::<f32>(&uniform[4..8]) else {
            return;
        };

        let mut ro_id = None;
        let mut rw_id = None;
        for b in need.bindings.iter().flatten() {
            if b.slot == 0 && b.access == BindingAccess::ReadOnly {
                ro_id = Some(b.buf_id);
            } else if b.slot == 1 && b.access == BindingAccess::ReadWrite {
                rw_id = Some(b.buf_id);
            }
        }
        let (Some(ro_id), Some(rw_id)) = (ro_id, rw_id) else {
            return;
        };
        let (Some(ro_idx), Some(rw_idx)) = (st.find_buf_index(ro_id), st.find_buf_index(rw_id))
        else {
            return;
        };
        let (Some(ro), Some(rw)) = (st.buffers[ro_idx], st.buffers[rw_idx]) else {
            return;
        };
        if !ro.has_backing || !rw.has_backing {
            return;
        }
        let count = ro.data_len.min(rw.data_len) / 4;
        for i in 0..count {
            let src_off = ro.data_offset + i * 4;
            let dst_off = rw.data_offset + i * 4;
            if let Ok(x) = try_pod_read_unaligned::<f32>(&st.pool[src_off..src_off + 4]) {
                let y = scale * x + bias;
                st.pool[dst_off..dst_off + 4].copy_from_slice(bytes_of(&y));
            }
        }
    }

    fn exec_ray_query_probe(st: &mut SimGpuState, need: &GpuDispatchNeed) {
        let Some(first_accel) = need.accel_bindings.iter().flatten().next() else {
            return;
        };
        let Some(rw_binding) = need
            .bindings
            .iter()
            .flatten()
            .find(|b| b.access == BindingAccess::ReadWrite)
        else {
            return;
        };
        let Some(rw_idx) = st.find_buf_index(rw_binding.buf_id) else {
            return;
        };
        let Some(rw) = st.buffers[rw_idx] else {
            return;
        };
        if !rw.has_backing || rw.data_len < 8 {
            return;
        }
        let payload: [u32; 2] = [first_accel.primitive_count, need.max_ray_steps];
        let payload_bytes = bytes_of(&payload);
        st.pool[rw.data_offset..rw.data_offset + 8].copy_from_slice(payload_bytes);
    }
}

impl GpuBackend for SimGpuBackend {
    fn alloc_vram(&self, byte_len: u64, max_buffer_bytes: u64) -> Result<GpuBufId, GpuError> {
        let mut st = self.state.lock();
        let effective_quota = self.vram_quota_bytes.min(max_buffer_bytes);
        let Some(next_vram) = st.vram_bytes.checked_add(byte_len) else {
            return Err(GpuError::BufferQuotaExceeded {
                limit: effective_quota,
                used: st.vram_bytes,
                asked: byte_len,
            });
        };
        if next_vram > effective_quota {
            return Err(GpuError::BufferQuotaExceeded {
                limit: effective_quota,
                used: st.vram_bytes,
                asked: byte_len,
            });
        }
        let Some(free_idx) = st.buffers.iter().position(|s| s.is_none()) else {
            return Err(GpuError::BackendTableFull {
                table: "sim_buffers",
                capacity: MAX_SIM_BUFFERS,
            });
        };

        let id = GpuBufId(st.next_buf_id);
        st.next_buf_id = st.next_buf_id.saturating_add(1);

        let remaining = SIM_DATA_POOL_BYTES.saturating_sub(st.pool_used);
        let (data_offset, data_len, has_backing) = match usize::try_from(byte_len) {
            Ok(len_usize) if len_usize <= remaining => {
                let start = st.pool_used;
                let end = start + len_usize;
                st.pool[start..end].fill(0);
                st.pool_used = end;
                (start, len_usize, true)
            }
            Ok(_) | Err(_) => (0, 0, false),
        };

        st.buffers[free_idx] = Some(SimBufSlot {
            id,
            byte_len,
            data_offset,
            data_len,
            has_backing,
        });
        st.vram_bytes = next_vram;
        st.live_buffers = st.live_buffers.saturating_add(1);
        Ok(id)
    }

    fn free_vram(&self, id: GpuBufId, byte_len: u64) -> Result<(), GpuError> {
        let mut st = self.state.lock();
        let Some(idx) = st.find_buf_index(id) else {
            return Err(GpuError::UnknownBuffer { buf_id: id });
        };
        let Some(slot) = st.buffers[idx].take() else {
            return Err(GpuError::UnknownBuffer { buf_id: id });
        };
        if slot.has_backing && slot.data_len > 0 {
            let end = slot.data_offset + slot.data_len;
            let pool_used = st.pool_used;
            st.pool.copy_within(end..pool_used, slot.data_offset);
            st.pool_used -= slot.data_len;
            for other in st.buffers.iter_mut().flatten() {
                if other.has_backing && other.data_offset >= end {
                    other.data_offset -= slot.data_len;
                }
            }
        }
        st.live_buffers = st.live_buffers.saturating_sub(1);
        if self.plant != SimGpuPlant::LeakVramOnFree {
            st.vram_bytes = st.vram_bytes.saturating_sub(slot.byte_len.max(byte_len));
        }
        Ok(())
    }

    fn write_vram(&self, id: GpuBufId, bytes: &[u8]) -> Result<(), GpuError> {
        let mut st = self.state.lock();
        let Some(idx) = st.find_buf_index(id) else {
            return Err(GpuError::UnknownBuffer { buf_id: id });
        };
        let Some(slot) = st.buffers[idx] else {
            return Err(GpuError::UnknownBuffer { buf_id: id });
        };
        if u64::try_from(bytes.len()).unwrap_or(u64::MAX) != slot.byte_len {
            return Err(GpuError::LengthMismatch {
                expected: slot.byte_len as usize,
                actual: bytes.len(),
            });
        }
        if !slot.has_backing {
            return Err(GpuError::OutOfMemory {
                asked: slot.byte_len,
            });
        }
        let end = slot.data_offset + slot.data_len;
        st.pool[slot.data_offset..end].copy_from_slice(bytes);
        Ok(())
    }

    fn read_vram(&self, id: GpuBufId, dst: &mut [u8]) -> Result<(), GpuError> {
        let st = self.state.lock();
        let Some(idx) = st.find_buf_index(id) else {
            return Err(GpuError::UnknownBuffer { buf_id: id });
        };
        let Some(slot) = st.buffers[idx] else {
            return Err(GpuError::UnknownBuffer { buf_id: id });
        };
        if u64::try_from(dst.len()).unwrap_or(u64::MAX) != slot.byte_len {
            return Err(GpuError::LengthMismatch {
                expected: slot.byte_len as usize,
                actual: dst.len(),
            });
        }
        if !slot.has_backing {
            return Err(GpuError::OutOfMemory {
                asked: slot.byte_len,
            });
        }
        let end = slot.data_offset + slot.data_len;
        dst.copy_from_slice(&st.pool[slot.data_offset..end]);
        Ok(())
    }

    fn build_accel_struct(
        &self,
        geometry_id: GpuBufId,
        primitive_count: u32,
        max_buffer_bytes: u64,
    ) -> Result<(AccelStructId, u64), GpuError> {
        if !self.limits.supports_hw_ray_tracing {
            return Err(GpuError::RayTracingUnsupported);
        }
        let mut st = self.state.lock();
        if st.find_buf_index(geometry_id).is_none() {
            return Err(GpuError::UnknownBuffer {
                buf_id: geometry_id,
            });
        }
        let byte_len = u64::from(primitive_count).saturating_mul(SIM_BVH_BYTES_PER_PRIMITIVE);
        let effective_quota = self.vram_quota_bytes.min(max_buffer_bytes);
        let Some(next_vram) = st.vram_bytes.checked_add(byte_len) else {
            return Err(GpuError::BufferQuotaExceeded {
                limit: effective_quota,
                used: st.vram_bytes,
                asked: byte_len,
            });
        };
        if next_vram > effective_quota {
            return Err(GpuError::BufferQuotaExceeded {
                limit: effective_quota,
                used: st.vram_bytes,
                asked: byte_len,
            });
        }
        let Some(free_idx) = st.accels.iter().position(|s| s.is_none()) else {
            return Err(GpuError::BackendTableFull {
                table: "sim_accels",
                capacity: MAX_SIM_ACCELS,
            });
        };
        let id = AccelStructId(st.next_accel_id);
        st.next_accel_id = st.next_accel_id.saturating_add(1);
        st.accels[free_idx] = Some(SimAccelSlot {
            id,
            primitive_count,
            byte_len,
        });
        st.vram_bytes = next_vram;
        st.live_accel_structs = st.live_accel_structs.saturating_add(1);
        Ok((id, byte_len))
    }

    fn free_accel_struct(&self, id: AccelStructId, byte_len: u64) -> Result<(), GpuError> {
        let mut st = self.state.lock();
        let Some(idx) = st.find_accel_index(id) else {
            return Err(GpuError::UnknownAccelStruct { accel_id: id });
        };
        let Some(slot) = st.accels[idx].take() else {
            return Err(GpuError::UnknownAccelStruct { accel_id: id });
        };
        st.live_accel_structs = st.live_accel_structs.saturating_sub(1);
        if self.plant != SimGpuPlant::LeakVramOnFree {
            st.vram_bytes = st.vram_bytes.saturating_sub(slot.byte_len.max(byte_len));
        }
        Ok(())
    }

    fn submit_need(&self, need: GpuDispatchNeed) -> Result<SubmissionId, GpuError> {
        need.validate(&self.limits)?;
        let mut st = self.state.lock();
        let Some(free_idx) = st.submissions.iter().position(|s| s.is_none()) else {
            return Err(GpuError::BackendTableFull {
                table: "sim_submissions",
                capacity: MAX_SIM_SUBMISSIONS,
            });
        };
        let id = SubmissionId(st.next_sub_id);
        st.next_sub_id = st.next_sub_id.saturating_add(1);
        st.submissions[free_idx] = Some(SimSubmissionSlot { id, need });
        st.in_flight_dma = st.in_flight_dma.saturating_add(1);
        Ok(id)
    }

    fn complete_submission(&self, id: SubmissionId) -> Result<GpuDispatchOutcome, GpuError> {
        let mut st = self.state.lock();
        let Some(idx) = st
            .submissions
            .iter()
            .position(|s| matches!(s, Some(slot) if slot.id == id))
        else {
            return Err(GpuError::UnknownSubmission { sub_id: id });
        };
        let Some(slot) = st.submissions[idx].take() else {
            return Err(GpuError::UnknownSubmission { sub_id: id });
        };
        let outcome = self.run_need_locked(&mut st, &slot.need);
        if self.plant != SimGpuPlant::LeakInFlightOnComplete {
            st.in_flight_dma = st.in_flight_dma.saturating_sub(1);
        }
        Ok(outcome)
    }

    fn vram_bytes(&self) -> u64 {
        self.state.lock().vram_bytes
    }

    fn live_buffers(&self) -> u32 {
        self.state.lock().live_buffers
    }

    fn live_accel_structs(&self) -> u32 {
        self.state.lock().live_accel_structs
    }

    fn in_flight_dma(&self) -> u32 {
        self.state.lock().in_flight_dma
    }
}

impl Handler<GpuDispatchNeed> for SimGpuBackend {
    type Error = GpuError;

    fn perform<Out>(
        &mut self,
        #[blaze::consumes] request: GpuDispatchNeed,
        deliver: impl FnOnce(Perform<GpuDispatchOutcome>) -> Out,
    ) -> Result<Out, Self::Error> {
        let outcome = self.execute_need(request)?;
        Ok(deliver(Perform::Answered(outcome)))
    }
}

// Unused import guard when `try_from_bytes` is only needed by downstream callers.
const _: fn(&[u8]) -> Result<&u32, blaze_own::pod::CastError> = try_from_bytes::<u32>;

#[cfg(test)]
mod tests {
    use blaze_machine::{DriveOpts, Machine, Turn, drive};
    use blaze_own::DropWith;
    use blaze_sim::Config;

    use super::*;
    use crate::context::CxBundle;

    #[repr(C)]
    #[derive(Clone, Copy, PartialEq, Debug)]
    struct ScaleBiasUniform {
        scale: f32,
        bias: f32,
    }

    blaze_own::impl_pod!(ScaleBiasUniform {
        scale: f32,
        bias: f32,
    });

    #[repr(C)]
    #[derive(Clone, Copy, PartialEq, Debug)]
    struct Vertex3 {
        x: f32,
        y: f32,
        z: f32,
    }

    blaze_own::impl_pod!(Vertex3 {
        x: f32,
        y: f32,
        z: f32,
    });

    const UNIFORM_HASH: u128 = 0xCAFE_BABE_DEAD_BEEF_1234_5678_9ABC_DEF0;
    const KERNEL_SCALE_BIAS: u128 = 0x1001;
    const KERNEL_RAY_PROBE: u128 = 0x2002;

    fn sample_limits(rt: bool) -> GpuLimits {
        GpuLimits {
            max_buffer_bytes: 4096,
            max_workgroups_x: 64,
            max_workgroups_y: 32,
            max_workgroups_z: 8,
            max_bindings: 8,
            max_gpu_fuel: 50_000,
            supports_hw_ray_tracing: rt,
        }
    }

    fn verified_scale_kernel() -> SafeKernelRef {
        SafeKernelRef::from_verified(SafeKernelDesc {
            kernel_id: KERNEL_SCALE_BIAS,
            safety_cert_digest: [0xA5; 32],
            uniform_schema_hash: UNIFORM_HASH,
            workgroup_size: [64, 1, 1],
            max_gpu_fuel: 20_000,
        })
        .expect("verified kernel")
    }

    #[test]
    fn full_safe_gpu_lifecycle_capability_linear_buffers_and_metering() {
        let limits = sample_limits(false);
        let gpu = Gpu::grant_for_host(Backend::Cpu, MemoryKind::Unified, limits)
            .expect("host gpu grant");
        assert_eq!(gpu.limits(), limits);

        // Zero-byte Copy proof token works inside CxBundle / using_fn!.
        let tok: GpuToken = gpu.token();
        assert_eq!(core::mem::size_of_val(&tok), 0);
        let cx_bundle = CxBundle::pair(&gpu, tok);
        assert_eq!(*cx_bundle.get::<GpuToken, _>(), tok);
        assert_eq!(cx_bundle.get::<&Gpu, _>().limits(), limits);

        let backend = SimGpuBackend::with_config(limits, 4096, 100, 2, SimGpuPlant::None);
        backend
            .register_kernel(KERNEL_SCALE_BIAS, SimKernelBehavior::ScaleBiasF32)
            .expect("register kernel");

        let kernel = verified_scale_kernel();

        // Allocate linear Pod VRAM buffers (ro + rw).
        let buf_in = match GpuBuf::<f32>::alloc_from_slice(&gpu, &backend, &[1.0, 2.0, 3.0, 4.0]) {
            Ok(b) => b,
            Err(e) => panic!("alloc_from_slice failed: {e}"),
        };
        let mut buf_out = match gpu.alloc_buf::<f32, _>(&backend, 4) {
            Ok(b) => b,
            Err(e) => {
                let _ = buf_in.free(&gpu, &backend);
                panic!("alloc_buf failed: {e}");
            }
        };
        assert_eq!(backend.live_buffers(), 2);
        assert_eq!(backend.vram_bytes(), 32);
        assert_eq!(buf_in.elem_size(), 4);

        // Bind ro + rw + matching uniform schema.
        let params = ScaleBiasUniform {
            scale: 2.5,
            bias: 1.0,
        };
        let mut enc = DispatchEncoder::new(&kernel);
        enc.bind_ro(0, &buf_in).expect("bind_ro");
        enc.bind_rw(1, &mut buf_out).expect("bind_rw");
        enc.bind_uniform(UNIFORM_HASH, &params)
            .expect("bind_uniform");
        assert_eq!(enc.binding_count(), 2);
        assert_eq!(enc.vram_bytes_bound(), 32);

        // Submit -> in_flight_dma == 1 while buffers remain borrowed.
        let sub = match enc.submit(&gpu, &backend, [4, 1, 1], 1_000) {
            Ok(s) => s,
            Err(e) => panic!("submit failed: {e}"),
        };
        assert_eq!(backend.in_flight_dma(), 1);
        assert_eq!(sub.need().kernel_id, KERNEL_SCALE_BIAS);

        // Wait -> in_flight_dma == 0 and exact deterministic billing receipt.
        let outcome = match sub.wait(&gpu, &backend) {
            Ok(o) => o,
            Err(e) => panic!("wait failed: {e}"),
        };
        assert_eq!(backend.in_flight_dma(), 0);
        assert_eq!(outcome.status, GpuDispatchStatus::Completed);
        assert_eq!(outcome.gpu_fuel_used, 400); // 4 workgroups * 100 fuel/workgroup
        assert_eq!(outcome.vram_bytes_ms, 32 * 8); // 32 bytes * (4 * 2 ms)

        // Download verified Pod output and verify GPU computation results.
        let mut out = [0.0f32; 4];
        buf_out
            .download(&gpu, &backend, &mut out)
            .expect("download");
        assert_eq!(out, [3.5, 6.0, 8.5, 11.0]);

        // Explicit linear teardown via `free` and `DropWith`.
        buf_in.free(&gpu, &backend).expect("free buf_in");
        buf_out.drop_with(&backend);
        assert_eq!(backend.live_buffers(), 0);
        assert_eq!(backend.vram_bytes(), 0);
    }

    #[test]
    fn sans_io_dispatch_need_machine_roundtrip_and_fuel_exhausted_metering() {
        let limits = sample_limits(false);
        let gpu = Gpu::grant_for_host(Backend::Cpu, MemoryKind::Unified, limits).expect("gpu");
        let mut backend = SimGpuBackend::with_config(limits, 4096, 100, 3, SimGpuPlant::None);

        let kernel = SafeKernelRef::from_verified(SafeKernelDesc {
            kernel_id: 0x3333,
            safety_cert_digest: [0x77; 32],
            uniform_schema_hash: 0,
            workgroup_size: [32, 1, 1],
            max_gpu_fuel: 5_000,
        })
        .expect("kernel");

        let buf = match GpuBuf::<u32>::alloc_zeroed(&gpu, &backend, 16) {
            Ok(b) => b,
            Err(e) => panic!("alloc failed: {e}"),
        };

        // 1. Successful sans-IO Machine -> Handler<GpuDispatchNeed> round-trip.
        let mut enc_ok = DispatchEncoder::new(&kernel);
        enc_ok.bind_ro(0, &buf).expect("bind_ro");
        let need_ok = enc_ok.into_need(&gpu, [3, 1, 1], 500).expect("into_need");

        struct OneShotGpuMachine {
            need: Option<GpuDispatchNeed>,
        }
        impl Machine<()> for OneShotGpuMachine {
            type Req = GpuDispatchNeed;
            type Out = GpuDispatchOutcome;
            type Err = ();

            fn start(mut self, _cx: &mut ()) -> Turn<Self, Self::Req, Self::Out, Self::Err> {
                match self.need.take() {
                    Some(request) => Turn::Ask {
                        request,
                        next: self,
                    },
                    None => Turn::Fail(()),
                }
            }

            fn resume(
                self,
                answer: GpuDispatchOutcome,
                _cx: &mut (),
            ) -> Turn<Self, Self::Req, Self::Out, Self::Err> {
                Turn::Done(answer)
            }
        }

        let res = drive(
            &mut backend,
            &mut (),
            OneShotGpuMachine {
                need: Some(need_ok),
            },
            DriveOpts { max_steps: 4 },
        )
        .expect("sans-io gpu drive");
        assert_eq!(res.status, GpuDispatchStatus::Completed);
        assert_eq!(res.gpu_fuel_used, 300); // 3 groups * 100 fuel
        assert_eq!(res.vram_bytes_ms, 64 * 9); // 64 bytes * (3 * 3 ms)

        // 2. FuelExhausted metering: 10 workgroups need 1000 fuel, budget is 250.
        let mut enc_exhaust = DispatchEncoder::new(&kernel);
        enc_exhaust.bind_ro(0, &buf).expect("bind_ro");
        let need_exhaust = enc_exhaust
            .into_need(&gpu, [10, 1, 1], 250)
            .expect("into_need exhaust");
        let exhausted = backend
            .execute_need(need_exhaust)
            .expect("execute_need exhaust");
        assert_eq!(exhausted.status, GpuDispatchStatus::FuelExhausted);
        assert_eq!(exhausted.gpu_fuel_used, 250);
        assert_eq!(exhausted.vram_bytes_ms, 64 * 6); // floor(250/100)=2 groups * 3ms = 6ms

        // 3. DeviceRejected fault injection.
        backend.set_reject_next_dispatch(true);
        let rejected = backend.execute_need(need_ok).expect("execute_need reject");
        assert_eq!(rejected.status, GpuDispatchStatus::DeviceRejected);
        assert_eq!(rejected.gpu_fuel_used, 0);
        assert_eq!(rejected.vram_bytes_ms, 0);

        buf.free(&gpu, &backend).expect("free");
        assert_eq!(backend.live_buffers(), 0);
        assert_eq!(backend.vram_bytes(), 0);
    }

    #[test]
    fn gpu_refusals_cert_schema_slots_quota_grid_and_zst() {
        let limits = sample_limits(false);
        let gpu = Gpu::grant_for_host(Backend::Cpu, MemoryKind::Unified, limits).expect("gpu");
        let backend = SimGpuBackend::new(limits);

        // 1. Unverified (all-zero) safety certificate digest rejected loudly.
        assert_eq!(
            SafeKernelRef::from_verified(SafeKernelDesc {
                kernel_id: 42,
                safety_cert_digest: [0u8; 32],
                uniform_schema_hash: 0,
                workgroup_size: [64, 1, 1],
                max_gpu_fuel: 1_000,
            })
            .unwrap_err(),
            GpuError::UnverifiedKernel { kernel_id: 42 }
        );

        // 2. Zero-sized Pod element rejected.
        match GpuBuf::<()>::alloc_zeroed(&gpu, &backend, 8) {
            Ok(b) => {
                let _ = b.free(&gpu, &backend);
                panic!("ZST buffer must be refused");
            }
            Err(err) => assert_eq!(err, GpuError::ZeroSizedElement),
        }

        // 3. VRAM quota exceeded rejected (limit = 4096 bytes, ask = 8192 bytes).
        match GpuBuf::<f32>::alloc_zeroed(&gpu, &backend, 2048) {
            Ok(b) => {
                let _ = b.free(&gpu, &backend);
                panic!("oversized buffer must be refused");
            }
            Err(err) => assert_eq!(
                err,
                GpuError::BufferQuotaExceeded {
                    limit: 4096,
                    used: 0,
                    asked: 8192,
                }
            ),
        }
        assert_eq!(backend.live_buffers(), 0);
        assert_eq!(backend.vram_bytes(), 0);

        // 4. Uniform schema hash mismatch rejected.
        let kernel = verified_scale_kernel();
        let buf_a = match GpuBuf::<f32>::alloc_zeroed(&gpu, &backend, 4) {
            Ok(b) => b,
            Err(e) => panic!("alloc buf_a: {e}"),
        };
        let mut buf_b = match GpuBuf::<f32>::alloc_zeroed(&gpu, &backend, 4) {
            Ok(b) => b,
            Err(e) => {
                let _ = buf_a.free(&gpu, &backend);
                panic!("alloc buf_b: {e}");
            }
        };

        let mut enc = DispatchEncoder::new(&kernel);
        let params = ScaleBiasUniform {
            scale: 1.0,
            bias: 0.0,
        };
        assert_eq!(
            enc.bind_uniform(0xBAD_0000, &params).unwrap_err(),
            GpuError::UniformSchemaMismatch {
                expected: UNIFORM_HASH,
                actual: 0xBAD_0000,
            }
        );

        // 5. Duplicate binding slot rejected (separate encoder so borrow scope ends cleanly).
        {
            let mut dup_enc = DispatchEncoder::new(&kernel);
            dup_enc.bind_ro(0, &buf_a).expect("slot 0 ro");
            assert_eq!(
                dup_enc.bind_rw(0, &mut buf_b).unwrap_err(),
                GpuError::DuplicateBindingSlot { slot: 0 }
            );
        }

        // 6. Grid exceeding max_workgroups rejected.
        enc.bind_ro(0, &buf_a).expect("slot 0 ro");
        enc.bind_rw(1, &mut buf_b).expect("slot 1 rw");
        enc.bind_uniform(UNIFORM_HASH, &params)
            .expect("matching uniform");
        match enc.submit(&gpu, &backend, [65, 1, 1], 1_000) {
            Ok(sub) => {
                let _ = sub.wait(&gpu, &backend);
                panic!("oversized grid must be refused");
            }
            Err(err) => assert_eq!(
                err,
                GpuError::GridExceedsLimits {
                    grid: [65, 1, 1],
                    max: [64, 32, 8],
                }
            ),
        }
        assert_eq!(backend.in_flight_dma(), 0);

        // 7. Limits narrowing cannot widen or grant ray tracing.
        let wider_rt = GpuLimits {
            supports_hw_ray_tracing: true,
            ..limits
        };
        assert_eq!(gpu.with_limits(wider_rt).unwrap_err(), GpuError::LimitsWidened);

        buf_a.free(&gpu, &backend).expect("free buf_a");
        buf_b.free(&gpu, &backend).expect("free buf_b");
        assert_eq!(backend.live_buffers(), 0);
    }

    #[test]
    fn hardware_ray_tracing_capability_gating_accel_struct_and_ray_query() {
        // 1. Device without hardware RT returns None (zero silent fallback).
        let no_rt_limits = sample_limits(false);
        let no_rt_gpu =
            Gpu::grant_for_host(Backend::Cpu, MemoryKind::Unified, no_rt_limits).expect("gpu");
        assert!(no_rt_gpu.ray_tracing().is_none());

        // 2. Device with hardware RT returns Some(GpuRayTracing) (0-byte Copy proof).
        let rt_limits = sample_limits(true);
        let rt_gpu =
            Gpu::grant_for_host(Backend::Metal, MemoryKind::Unified, rt_limits).expect("rt gpu");
        let rt: GpuRayTracing = rt_gpu.ray_tracing().expect("hw ray tracing supported");
        assert_eq!(core::mem::size_of_val(&rt), 0);

        // Narrowing can turn RT off, never back on.
        let narrowed = rt_gpu
            .with_limits(sample_limits(false))
            .expect("narrowing disables RT");
        assert!(narrowed.ray_tracing().is_none());

        let backend = SimGpuBackend::with_config(rt_limits, 4096, 50, 1, SimGpuPlant::None);
        backend
            .register_kernel(KERNEL_RAY_PROBE, SimKernelBehavior::RayQueryProbe)
            .expect("register rt kernel");

        // Build AccelStruct strictly from &GpuBuf<Vertex3: Pod>.
        let verts = [
            Vertex3 { x: 0.0, y: 0.0, z: 0.0 },
            Vertex3 { x: 1.0, y: 0.0, z: 0.0 },
            Vertex3 { x: 0.0, y: 1.0, z: 0.0 },
        ];
        let geom_buf = match GpuBuf::<Vertex3>::alloc_from_slice(&rt_gpu, &backend, &verts) {
            Ok(b) => b,
            Err(e) => panic!("alloc geom: {e}"),
        };
        let mut hit_out = match GpuBuf::<u32>::alloc_zeroed(&rt_gpu, &backend, 2) {
            Ok(b) => b,
            Err(e) => {
                let _ = geom_buf.free(&rt_gpu, &backend);
                panic!("alloc hit_out: {e}");
            }
        };

        // Empty primitive_count is refused loudly.
        match AccelStruct::build(rt, &rt_gpu, &backend, &geom_buf, 0) {
            Ok(a) => {
                let _ = a.free(rt, &backend);
                panic!("empty geometry must be refused");
            }
            Err(err) => assert_eq!(err, GpuError::EmptyGeometry),
        }

        let tlas = match AccelStruct::build(rt, &rt_gpu, &backend, &geom_buf, 12) {
            Ok(a) => a,
            Err(e) => {
                let _ = geom_buf.free(&rt_gpu, &backend);
                let _ = hit_out.free(&rt_gpu, &backend);
                panic!("build accel: {e}");
            }
        };
        assert_eq!(tlas.primitive_count(), 12);
        assert_eq!(tlas.byte_len(), 12 * SIM_BVH_BYTES_PER_PRIMITIVE);
        assert_eq!(backend.live_accel_structs(), 1);

        let rt_kernel = SafeKernelRef::from_verified(SafeKernelDesc {
            kernel_id: KERNEL_RAY_PROBE,
            safety_cert_digest: [0xEE; 32],
            uniform_schema_hash: 0,
            workgroup_size: [8, 8, 1],
            max_gpu_fuel: 20_000,
        })
        .expect("rt kernel");

        // Plain compute dispatch rejects bound AccelStruct.
        let mut bad_enc = DispatchEncoder::new(&rt_kernel);
        bad_enc.bind_rw(0, &mut hit_out).expect("bind rw");
        bad_enc
            .bind_accel_struct(rt, 1, &tlas)
            .expect("bind tlas");
        match bad_enc.submit(&rt_gpu, &backend, [2, 1, 1], 5_000) {
            Ok(s) => {
                let _ = s.wait(&rt_gpu, &backend);
                panic!("compute submit with accel struct must fail");
            }
            Err(err) => assert_eq!(err, GpuError::UnexpectedAccelStructInCompute),
        }

        // Ray-query dispatch with max_ray_steps == 0 is refused.
        let mut zero_steps_enc = DispatchEncoder::new(&rt_kernel);
        zero_steps_enc.bind_rw(0, &mut hit_out).expect("bind rw");
        zero_steps_enc
            .bind_accel_struct(rt, 1, &tlas)
            .expect("bind tlas");
        match zero_steps_enc.submit_ray_query(&rt_gpu, rt, &backend, [2, 1, 1], 5_000, 0) {
            Ok(s) => {
                let _ = s.wait(&rt_gpu, &backend);
                panic!("zero ray steps must fail");
            }
            Err(err) => assert_eq!(err, GpuError::InvalidRayStepBound { max_ray_steps: 0 }),
        }

        // Valid RayQuery dispatch executes and meters BVH VRAM + ray steps.
        let mut enc = DispatchEncoder::new(&rt_kernel);
        enc.bind_rw(0, &mut hit_out).expect("bind rw");
        enc.bind_accel_struct(rt, 1, &tlas).expect("bind tlas");
        let sub = match enc.submit_ray_query(&rt_gpu, rt, &backend, [2, 2, 1], 5_000, 64) {
            Ok(s) => s,
            Err(e) => panic!("submit_ray_query failed: {e}"),
        };
        assert_eq!(backend.in_flight_dma(), 1);
        assert_eq!(sub.need().kind, GpuDispatchKind::RayQuery);
        assert_eq!(sub.need().max_ray_steps, 64);

        let outcome = match sub.wait(&rt_gpu, &backend) {
            Ok(o) => o,
            Err(e) => panic!("ray query wait failed: {e}"),
        };
        assert_eq!(backend.in_flight_dma(), 0);
        assert_eq!(outcome.status, GpuDispatchStatus::Completed);
        // 4 workgroups * (50 base fuel + 64 ray steps) = 456 fuel.
        assert_eq!(outcome.gpu_fuel_used, 4 * (50 + 64));

        let mut probe = [0u32; 2];
        hit_out
            .download(&rt_gpu, &backend, &mut probe)
            .expect("download probe");
        assert_eq!(probe, [12, 64]);

        tlas.free(rt, &backend).expect("free tlas");
        geom_buf.free(&rt_gpu, &backend).expect("free geom");
        hit_out.free(&rt_gpu, &backend).expect("free hit_out");
        assert_eq!(backend.live_accel_structs(), 0);
        assert_eq!(backend.live_buffers(), 0);
        assert_eq!(backend.vram_bytes(), 0);
    }

    fn run_gpu_billing_and_vram_dst(plant: SimGpuPlant) -> Result<(), String> {
        let limits = sample_limits(true);
        let gpu = Gpu::grant_for_host(Backend::Cpu, MemoryKind::Unified, limits)
            .map_err(|e| format!("grant: {e}"))?;
        let kernel = SafeKernelRef::from_verified(SafeKernelDesc {
            kernel_id: 0x9999,
            safety_cert_digest: [0x5A; 32],
            uniform_schema_hash: 0,
            workgroup_size: [16, 1, 1],
            max_gpu_fuel: 10_000,
        })
        .map_err(|e| format!("kernel: {e}"))?;

        let result = std::panic::catch_unwind(|| {
            blaze_sim::check(Config::cases(48), |tape| {
                let fuel_per_wg = tape.int_in(10..=100, "fuel_per_wg");
                let ms_per_wg = tape.int_in(1..=4, "ms_per_wg");
                let backend =
                    SimGpuBackend::with_config(limits, 4096, fuel_per_wg, ms_per_wg, plant);

                let mut model_vram: u64 = 0;
                let mut model_fuel: u64 = 0;
                let mut model_vram_ms: u64 = 0;

                let ops = tape.int_in(4..=16, "op_count");
                for _ in 0..ops {
                    let elems = tape.int_in(1usize..=64, "elems");
                    let groups = tape.int_in(1u32..=8, "groups");
                    let budget = tape.int_in(1u64..=1000, "fuel_budget");
                    let inject_reject = tape.coin("reject_dispatch");

                    let buf = match GpuBuf::<u32>::alloc_zeroed(&gpu, &backend, elems) {
                        Ok(b) => b,
                        Err(e) => panic!("unexpected alloc failure: {e}"),
                    };
                    let bytes = buf.byte_len();
                    model_vram += bytes;
                    assert_eq!(backend.vram_bytes(), model_vram, "vram after alloc");
                    assert_eq!(backend.live_buffers(), 1, "live buffers after alloc");

                    let mut enc = DispatchEncoder::new(&kernel);
                    enc.bind_ro(0, &buf).expect("bind_ro");
                    if inject_reject {
                        backend.set_reject_next_dispatch(true);
                    }
                    let sub = match enc.submit(&gpu, &backend, [groups, 1, 1], budget) {
                        Ok(s) => s,
                        Err(e) => {
                            let _ = buf.free(&gpu, &backend);
                            panic!("unexpected submit failure: {e}");
                        }
                    };
                    assert_eq!(backend.in_flight_dma(), 1, "in_flight_dma during flight");

                    let outcome = match sub.wait(&gpu, &backend) {
                        Ok(o) => o,
                        Err(e) => {
                            let _ = buf.free(&gpu, &backend);
                            panic!("unexpected wait failure: {e}");
                        }
                    };
                    assert_eq!(backend.in_flight_dma(), 0, "in_flight_dma must drain to 0");

                    let required = u64::from(groups) * fuel_per_wg;
                    if inject_reject {
                        assert_eq!(outcome.status, GpuDispatchStatus::DeviceRejected);
                        assert_eq!(outcome.gpu_fuel_used, 0);
                        assert_eq!(outcome.vram_bytes_ms, 0);
                    } else if required > budget {
                        assert_eq!(outcome.status, GpuDispatchStatus::FuelExhausted);
                        assert_eq!(
                            outcome.gpu_fuel_used, budget,
                            "fuel exhaustion must bill full budget"
                        );
                        model_fuel += budget;
                        model_vram_ms += outcome.vram_bytes_ms;
                    } else {
                        assert_eq!(outcome.status, GpuDispatchStatus::Completed);
                        assert_eq!(outcome.gpu_fuel_used, required);
                        model_fuel += required;
                        model_vram_ms += bytes * u64::from(groups) * ms_per_wg;
                    }

                    assert_eq!(backend.total_gpu_fuel_used(), model_fuel, "cumulative fuel");
                    assert_eq!(
                        backend.total_vram_bytes_ms(),
                        model_vram_ms,
                        "cumulative vram_bytes_ms"
                    );

                    buf.free(&gpu, &backend).expect("free");
                    model_vram -= bytes;
                    assert_eq!(backend.vram_bytes(), model_vram, "vram after free");
                    assert_eq!(backend.live_buffers(), 0, "live buffers after free");
                }
            });
        });
        match result {
            Ok(()) => Ok(()),
            Err(_) => Err("dst oracle caught invariant violation".into()),
        }
    }

    #[test]
    fn gpu_vram_dma_and_billing_dst_passes() {
        run_gpu_billing_and_vram_dst(SimGpuPlant::None).expect("real backend passes DST");
    }

    #[test]
    fn gpu_dst_oracle_catches_planted_vram_dma_and_billing_bugs() {
        assert!(
            run_gpu_billing_and_vram_dst(SimGpuPlant::LeakVramOnFree).is_err(),
            "DST oracle must catch leaked VRAM"
        );
        assert!(
            run_gpu_billing_and_vram_dst(SimGpuPlant::DropFuelBillingOnExhaust).is_err(),
            "DST oracle must catch unbilled fuel exhaustion"
        );
        assert!(
            run_gpu_billing_and_vram_dst(SimGpuPlant::LeakInFlightOnComplete).is_err(),
            "DST oracle must catch leaked in_flight_dma"
        );
    }

    #[test]
    fn using_fn_capability_threading_and_new_error_display() {
        crate::using_fn! {
            fn compute_vram_limit() -> u64
            using(gpu: &Gpu, tok: GpuToken)
            {
                let _ = tok;
                gpu.limits().max_buffer_bytes
            }
        }

        crate::using_fn! {
            fn rt_enabled_check() -> bool
            using(gpu: &Gpu, rt: GpuRayTracing)
            {
                let _ = rt;
                gpu.limits().supports_hw_ray_tracing
            }
        }

        let limits = sample_limits(true);
        let gpu = Gpu::grant_for_host(Backend::Cpu, MemoryKind::Unified, limits).expect("gpu");
        let tok = gpu.token();
        let rt = gpu.ray_tracing().expect("hw rt enabled");

        let bundle = CxBundle::triple(&gpu, tok, rt);
        assert_eq!(crate::call_using!(&bundle => compute_vram_limit()), 4096);
        assert!(crate::call_using!(&bundle => rt_enabled_check()));

        // Every new error variant formats clearly and names its item/bound.
        let new_errors = [
            GpuError::BufferQuotaExceeded {
                limit: 1024,
                used: 512,
                asked: 1024,
            },
            GpuError::ZeroSizedElement,
            GpuError::UnverifiedKernel { kernel_id: 7 },
            GpuError::InvalidWorkgroupSize {
                kernel_id: 7,
                workgroup_size: [0, 1, 1],
            },
            GpuError::UniformSchemaMismatch {
                expected: 1,
                actual: 2,
            },
            GpuError::UniformTooLarge {
                max: 256,
                actual: 512,
            },
            GpuError::DuplicateUniformBinding,
            GpuError::MissingUniform {
                expected_schema_hash: 0xAA,
            },
            GpuError::DuplicateBindingSlot { slot: 3 },
            GpuError::BindingSlotOutOfRange {
                slot: 20,
                max_slots: 16,
            },
            GpuError::TooManyBindings { count: 9, max: 8 },
            GpuError::GridExceedsLimits {
                grid: [100, 1, 1],
                max: [64, 32, 8],
            },
            GpuError::InvalidFuelBudget {
                requested: 0,
                max: 1000,
            },
            GpuError::InvalidLimits,
            GpuError::LimitsWidened,
            GpuError::UnknownBuffer {
                buf_id: GpuBufId::from_raw(99),
            },
            GpuError::UnknownAccelStruct {
                accel_id: AccelStructId::from_raw(88),
            },
            GpuError::UnknownSubmission {
                sub_id: SubmissionId::from_raw(77),
            },
            GpuError::BackendTableFull {
                table: "sim_buffers",
                capacity: 64,
            },
            GpuError::RayTracingUnsupported,
            GpuError::EmptyGeometry,
            GpuError::InvalidRayStepBound { max_ray_steps: 0 },
            GpuError::MissingAccelStruct,
            GpuError::UnexpectedAccelStructInCompute,
            GpuError::NotUnifiedMemory,
            GpuError::BufferHostBorrowed {
                buf_id: GpuBufId::from_raw(55),
            },
            GpuError::MisalignedUnifiedBuffer { required_align: 8 },
        ];
        for err in new_errors {
            assert!(!format!("{err}").is_empty());
        }
    }

    #[test]
    fn unified_memory_proof_and_discrete_refusal() {
        let limits = GpuLimits::DEFAULT;
        let gpu_unified = Gpu::grant_for_host(Backend::Cpu, MemoryKind::Unified, limits)
            .expect("unified gpu");
        let gpu_discrete = Gpu::grant_for_host(Backend::Cpu, MemoryKind::Discrete, limits)
            .expect("discrete gpu");

        assert!(gpu_unified.unified_memory().is_ok());
        assert_eq!(gpu_discrete.unified_memory(), Err(GpuError::NotUnifiedMemory));

        // Discrete/default SimGpuBackend refuses unified slice borrows loudly (zero fallback).
        let backend = SimGpuBackend::new(limits);
        let mut buf = GpuBuf::<u32>::alloc_from_slice(&gpu_unified, &backend, &[1, 2, 3, 4])
            .expect("alloc buf");
        assert_eq!(
            buf.as_unified_slice(&gpu_discrete, &backend).err(),
            Some(GpuError::NotUnifiedMemory)
        );
        assert_eq!(
            buf.as_unified_slice_mut(&gpu_discrete, &backend).err(),
            Some(GpuError::NotUnifiedMemory)
        );
        assert_eq!(
            buf.as_unified_slice(&gpu_unified, &backend).err(),
            Some(GpuError::NotUnifiedMemory)
        );
        assert_eq!(
            buf.as_unified_slice_mut(&gpu_unified, &backend).err(),
            Some(GpuError::NotUnifiedMemory)
        );
        buf.free(&gpu_unified, &backend).expect("free buf");
    }
}

#[cfg(test)]
mod unified_lease_tests {
    use core::cell::{Cell, RefCell};

    use super::*;

    // One logical u32 buffer. Give each writer a disjoint stack slot so even
    // deliberately broken release ordering cannot create aliased test references.
    struct LeaseBackend<'a> {
        sim: SimGpuBackend,
        reads: [u32; 2],
        writes: RefCell<core::slice::IterMut<'a, [u32; 2]>>,
        window: Cell<(usize, usize)>,
        borrows: Cell<i32>, // -1 for an exclusive writer, otherwise reader count
        acquired: Cell<u32>,
        released: Cell<u32>,
    }

    impl<'a> LeaseBackend<'a> {
        fn new(slots: &'a mut [[u32; 2]]) -> Self {
            Self {
                sim: SimGpuBackend::new(GpuLimits::DEFAULT),
                reads: [7, 0],
                writes: RefCell::new(slots.iter_mut()),
                window: Cell::new((0, 4)),
                borrows: Cell::new(0),
                acquired: Cell::new(0),
                released: Cell::new(0),
            }
        }

        fn idle(&self, id: GpuBufId) -> Result<(), GpuError> {
            if self.borrows.get() != 0 {
                return Err(GpuError::BufferHostBorrowed { buf_id: id });
            }
            Ok(())
        }

        fn assert_pinned(&self, id: GpuBufId) {
            let busy = GpuError::BufferHostBorrowed { buf_id: id };
            assert_eq!(self.free_vram(id, 4), Err(busy));
            assert_eq!(self.borrow_unified_bytes_mut(id, 4).err(), Some(busy));
        }

        fn assert_balanced(&self) {
            assert_eq!(self.borrows.get(), 0);
            assert_eq!(self.acquired.get(), self.released.get());
        }
    }

    macro_rules! simulated_gpu_methods {
        () => {
            fn alloc_vram(&self, len: u64, max: u64) -> Result<GpuBufId, GpuError> {
                self.sim.alloc_vram(len, max)
            }
            fn free_vram(&self, id: GpuBufId, len: u64) -> Result<(), GpuError> {
                self.idle(id)?;
                self.sim.free_vram(id, len)
            }
            fn write_vram(&self, id: GpuBufId, bytes: &[u8]) -> Result<(), GpuError> {
                self.idle(id)?;
                self.sim.write_vram(id, bytes)
            }
            fn read_vram(&self, id: GpuBufId, dst: &mut [u8]) -> Result<(), GpuError> {
                self.idle(id)?;
                self.sim.read_vram(id, dst)
            }
            fn build_accel_struct(
                &self,
                id: GpuBufId,
                count: u32,
                max: u64,
            ) -> Result<(AccelStructId, u64), GpuError> {
                self.idle(id)?;
                self.sim.build_accel_struct(id, count, max)
            }
            fn free_accel_struct(&self, id: AccelStructId, len: u64) -> Result<(), GpuError> {
                self.sim.free_accel_struct(id, len)
            }
            fn submit_need(&self, need: GpuDispatchNeed) -> Result<SubmissionId, GpuError> {
                self.sim.submit_need(need)
            }
            fn complete_submission(&self, id: SubmissionId) -> Result<GpuDispatchOutcome, GpuError> {
                self.sim.complete_submission(id)
            }
            fn vram_bytes(&self) -> u64 {
                self.sim.vram_bytes()
            }
            fn live_buffers(&self) -> u32 {
                self.sim.live_buffers()
            }
            fn live_accel_structs(&self) -> u32 {
                self.sim.live_accel_structs()
            }
            fn in_flight_dma(&self) -> u32 {
                self.sim.in_flight_dma()
            }
        };
    }

    impl GpuBackend for LeaseBackend<'_> {
        fn unified_slice(&self, id: GpuBufId, len: u64) -> Result<UnifiedBytes<'_>, GpuError> {
            assert_eq!(len, 4);
            if self.borrows.get() < 0 {
                return Err(GpuError::BufferHostBorrowed { buf_id: id });
            }
            self.borrows.set(self.borrows.get() + 1);
            self.acquired.set(self.acquired.get() + 1);
            let (start, end) = self.window.get();
            Ok(UnifiedBytes::new(&bytes_of_slice(&self.reads)[start..end]))
        }

        fn unified_slice_mut(
            &self,
            id: GpuBufId,
            len: u64,
        ) -> Result<UnifiedBytesMut<'_>, GpuError> {
            assert_eq!(len, 4);
            self.idle(id)?;
            let slot = self.writes.borrow_mut().next().expect("writer slot");
            self.borrows.set(-1);
            self.acquired.set(self.acquired.get() + 1);
            let (start, end) = self.window.get();
            Ok(UnifiedBytesMut::new(&mut bytes_of_slice_mut(slot)[start..end]))
        }

        fn release_unified_slice(&self, _: GpuBufId) {
            assert!(self.borrows.get() > 0);
            self.borrows.set(self.borrows.get() - 1);
            self.released.set(self.released.get() + 1);
        }

        fn release_unified_slice_mut(&self, _: GpuBufId) {
            assert_eq!(self.borrows.replace(0), -1);
            self.released.set(self.released.get() + 1);
        }

        simulated_gpu_methods!();
    }

    // The RefCell borrow itself owns the lease. No raw view or release hook exists.
    struct ScopedBackend {
        sim: SimGpuBackend,
        words: RefCell<[u32; 2]>,
        window: Cell<(usize, usize)>,
    }

    impl ScopedBackend {
        fn idle(&self, id: GpuBufId) -> Result<(), GpuError> {
            self.words.try_borrow_mut().map(drop)
                .map_err(|_| GpuError::BufferHostBorrowed { buf_id: id })
        }
    }

    impl GpuBackend for ScopedBackend {
        simulated_gpu_methods!();

        fn with_unified_bytes<R>(
            &self,
            id: GpuBufId,
            len: u64,
            f: impl FnOnce(&[u8]) -> R,
        ) -> Result<R, GpuError> {
            assert_eq!(len, 4);
            let words = self.words.try_borrow()
                .map_err(|_| GpuError::BufferHostBorrowed { buf_id: id })?;
            let (start, end) = self.window.get();
            Ok(f(&bytes_of_slice(&words[..])[start..end]))
        }

        fn with_unified_bytes_mut<R>(
            &self,
            id: GpuBufId,
            len: u64,
            f: impl FnOnce(&mut [u8]) -> R,
        ) -> Result<R, GpuError> {
            assert_eq!(len, 4);
            let mut words = self.words.try_borrow_mut()
                .map_err(|_| GpuError::BufferHostBorrowed { buf_id: id })?;
            let (start, end) = self.window.get();
            Ok(f(&mut bytes_of_slice_mut(&mut words[..])[start..end]))
        }
    }

    #[test]
    fn typed_callbacks_work_with_scoped_byte_hooks_only() {
        let gpu = Gpu::cpu();
        let backend = ScopedBackend {
            sim: SimGpuBackend::new(GpuLimits::DEFAULT),
            words: RefCell::new([0; 2]),
            window: Cell::new((0, 4)),
        };
        let mut buf = GpuBuf::<u32>::alloc_zeroed(&gpu, &backend, 1).expect("allocate");
        let id = buf.id();
        let busy = GpuError::BufferHostBorrowed { buf_id: id };
        let discrete = Gpu::grant_for_host(Backend::Cpu, MemoryKind::Discrete, GpuLimits::DEFAULT)
            .expect("discrete gpu");
        assert_eq!(
            buf.with_unified_slice(&discrete, &backend, |_| ()),
            Err(GpuError::NotUnifiedMemory)
        );
        assert_eq!(
            buf.with_unified_slice_mut(&discrete, &backend, |_| ()),
            Err(GpuError::NotUnifiedMemory)
        );
        buf.with_unified_slice_mut(&gpu, &backend, |words| {
            assert_eq!(backend.idle(id), Err(busy));
            words[0] = 42;
        })
        .expect("write");
        assert_eq!(buf.with_unified_slice(&gpu, &backend, |words| {
            assert_eq!(backend.idle(id), Err(busy));
            words[0]
        }), Ok(42));
        for (window, error) in [
            ((1, 5), GpuError::MisalignedUnifiedBuffer { required_align: 4 }),
            ((0, 3), GpuError::LengthMismatch { expected: 1, actual: 0 }),
            ((0, 8), GpuError::LengthMismatch { expected: 1, actual: 2 }),
        ] {
            backend.window.set(window);
            assert_eq!(buf.with_unified_slice(&gpu, &backend, |_| ()), Err(error));
            assert_eq!(buf.with_unified_slice_mut(&gpu, &backend, |_| ()), Err(error));
        }
        buf.free(&gpu, &backend).expect("free");
    }

    #[test]
    fn unified_guards_pin_until_last_reader_or_writer_drops() {
        let gpu = Gpu::cpu();
        let mut slots = [[0; 2]; 2];
        let backend = LeaseBackend::new(&mut slots);
        let mut buf = GpuBuf::<u32>::alloc_zeroed(&gpu, &backend, 1).expect("allocate");
        let id = buf.id();
        let busy = GpuError::BufferHostBorrowed { buf_id: id };
        {
            let bytes = backend.borrow_unified_bytes(id, 4).expect("read bytes");
            assert_eq!(bytes.try_as_slice::<u32>().expect("words"), &[7]);
            let view = buf.as_unified_slice(&gpu, &backend).expect("read");
            assert_eq!(view.as_ref(), &[7]);
            assert_eq!(backend.borrows.get(), 2);
            drop(view);
            backend.assert_pinned(id);
            assert_eq!(buf.as_unified_slice_mut(&gpu, &backend).err(), Some(busy));
        }
        backend.assert_balanced();
        {
            let mut bytes = backend.borrow_unified_bytes_mut(id, 4).expect("write bytes");
            bytes.try_as_slice_mut::<u32>().expect("words")[0] = 42;
            assert_eq!(bytes.try_as_slice::<u32>().expect("read back"), &[42]);
            backend.assert_pinned(id);
            assert_eq!(buf.as_unified_slice(&gpu, &backend).err(), Some(busy));
            assert_eq!(buf.as_unified_slice_mut(&gpu, &backend).err(), Some(busy));
        }
        {
            let mut view = buf.as_unified_slice_mut(&gpu, &backend).expect("write");
            view.as_mut()[0] = 3;
            assert_eq!(view[0], 3);
            backend.assert_pinned(id);
        }
        backend.assert_balanced();
        buf.free(&gpu, &backend).expect("free");
    }

    #[test]
    fn scoped_views_release_at_callback_return() {
        let gpu = Gpu::cpu();
        let mut slots = [[0; 2]; 2];
        let backend = LeaseBackend::new(&mut slots);
        let mut buf = GpuBuf::<u32>::alloc_zeroed(&gpu, &backend, 1).expect("allocate");
        let id = buf.id();
        assert_eq!(buf.with_unified_slice(&gpu, &backend, |words| {
            backend.assert_pinned(id);
            words[0]
        }), Ok(7));
        backend.assert_balanced();
        assert_eq!(buf.with_unified_slice_mut(&gpu, &backend, |words| {
            backend.assert_pinned(id);
            words[0] = 9;
            words[0]
        }), Ok(9));
        backend.assert_balanced();
        assert_eq!(backend.with_unified_bytes(id, 4, |bytes| {
            backend.assert_pinned(id);
            bytes.len()
        }), Ok(4));
        assert_eq!(backend.with_unified_bytes_mut(id, 4, |bytes| {
            backend.assert_pinned(id);
            bytes.fill(1);
            bytes[0]
        }), Ok(1));
        backend.assert_balanced();
        buf.free(&gpu, &backend).expect("free");
    }

    #[test]
    #[cfg(panic = "unwind")]
    fn scoped_lease_releases_when_callback_unwinds() {
        let gpu = Gpu::cpu();
        let mut slots = [[0; 2]; 1];
        let backend = LeaseBackend::new(&mut slots);
        let mut buf = GpuBuf::<u32>::alloc_zeroed(&gpu, &backend, 1).expect("allocate");
        let result = crate::rt::catch_unwind(core::panic::AssertUnwindSafe(|| {
            buf.with_unified_slice_mut(&gpu, &backend, |_| -> () {
                panic!("planted callback panic");
            })
        }));
        assert!(result.is_err());
        assert_eq!(backend.acquired.get(), 1);
        backend.assert_balanced();
        buf.free(&gpu, &backend).expect("free");
    }

    #[test]
    fn unified_cast_and_length_failures_release_both_kinds_of_borrow() {
        let gpu = Gpu::cpu();
        let mut slots = [[0; 2]; 5];
        let backend = LeaseBackend::new(&mut slots);
        let mut buf = GpuBuf::<u32>::alloc_zeroed(&gpu, &backend, 1).expect("allocate");
        for window in [(1, 5), (0, 3), (0, 8)] {
            backend.window.set(window);
            let read = buf.as_unified_slice(&gpu, &backend).err();
            backend.assert_balanced();
            let write = buf.as_unified_slice_mut(&gpu, &backend).err();
            backend.assert_balanced();
            assert_eq!(read, write);
            if window.0 != 0 {
                assert_eq!(read, Some(GpuError::MisalignedUnifiedBuffer { required_align: 4 }));
            } else {
                assert!(matches!(read, Some(GpuError::LengthMismatch { .. })));
            }
        }
        assert_eq!(backend.acquired.get(), 6);
        let id = buf.id();
        assert!(matches!(
            backend.borrow_unified_bytes(id, 4).err(),
            Some(GpuError::LengthMismatch { .. })
        ));
        backend.assert_balanced();
        assert!(matches!(
            backend.borrow_unified_bytes_mut(id, 4).err(),
            Some(GpuError::LengthMismatch { .. })
        ));
        backend.assert_balanced();
        backend.window.set((0, 4));
        drop(buf.as_unified_slice_mut(&gpu, &backend).expect("reacquire"));
        backend.assert_balanced();
        buf.free(&gpu, &backend).expect("free");
    }

    #[test]
    fn unified_byte_views_reject_misalignment_and_partial_words() {
        let mut words = [0u32; 2];
        let bytes = bytes_of_slice_mut(&mut words);
        for (range, error) in [
            (1..5, CastError::AlignmentMismatch),
            (0..3, CastError::OutputSliceWouldHaveSlop),
        ] {
            let mut view = UnifiedBytesMut::new(&mut bytes[range]);
            assert_eq!(view.try_as_slice_mut::<u32>().err(), Some(error));
            assert_eq!(view.try_as_slice::<u32>().err(), Some(error));
            let read = UnifiedBytes::new(view.as_bytes());
            assert_eq!(read.try_as_slice::<u32>().err(), Some(error));
        }
    }
}
