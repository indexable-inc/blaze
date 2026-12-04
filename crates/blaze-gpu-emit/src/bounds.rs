//! Robust GPU buffer bounds proof, branchless clamping plan, and `Pod` / raw-pointer
//! enforcement (`bounds.rs`).
//!
//! Prevents GPU page faults, out-of-bounds VRAM corruption, and cross-tenant memory leaks:
//! 1. **Raw pointer rejection (`GpuSafetyError::RawPointerInSafeKernel`):** forbids `AddrSpace::Generic`
//!    pointers, integer/pointer casts (`PtrAddr`, `Expose`, `FromExposed`, `PtrWithAddr`), null
//!    pointers, cross-address-space casts, and untracked pointer roots.
//! 2. **`Pod` buffer element enforcement (`GpuSafetyError::NonPodBufferElement`):** every buffer
//!    load/store element type must be Plain Old Data (`i8`/`i16`/`i32`/`i64`/`f16`/`f32`, 2/4-lane
//!    vectors thereof, or compounds recursively composed of `Pod` fields — never pointers, opaque
//!    handles, `i1`, `i128`, `f64`, `f128`, or scalable vectors).
//! 3. **0%-overhead static bounds proofs:** proves in-bounds accesses for constant offsets, masked
//!    indices (`idx & mask`), and counted-loop induction variables (`for i in 0..N` via
//!    [`LoopFuelPlan::iv_range`]) against known slot sizes or [`BufferSpec::static_len_bytes`].
//!    Provably out-of-bounds constant accesses are rejected at compile time
//!    (`GpuSafetyError::StaticOutOfBounds`).
//! 4. **Branchless robust clamping plan:** every unproven dynamic buffer access is planned for
//!    branchless clamping (`min(idx, len - 1)` with empty-buffer safe guard) across MSL 4.1,
//!    WGSL, and SPIR-V 1.6.
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, zero stored allocators.

use core::alloc::Allocator;

use blaze_fixed::planted::{NoPlant, Planted};
use blaze_lir::{
    AddrSpace, Block, Op, Scalar, Ty, Value, View,
    func::{NONE, SlotKind},
    ty::Form,
};
use blaze_own::{BrandedAlloc, DropWith, LinearGuard, UnmanagedVec};

use crate::{
    gpu_fuel::{LoopFuelPlan, const_i128},
    plant::SafetyPlant,
    safe_kernel::{GpuSafetyError, GpuSafetyPolicy, SharedBufferSpec},
    structurize::RangeU32,
};

/// Proven root object backing a GPU memory access.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum PtrRoot {
    /// Function-local or workgroup-shared stack slot (`view.slots[slot]`).
    Slot {
        slot: u32,
        is_shared: bool,
        size_bytes: u32,
    },
    /// Kernel / shader entry buffer parameter (`Block(0)` `Op::Param`).
    Param {
        inst: u32,
        param_index: u32,
        space: AddrSpace,
    },
}

/// Bounds enforcement action decided for a single memory access (`Op::Load` / `Op::Store`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum BoundsAction {
    /// Statically proven in bounds (`0 <= off && off + access_bytes <= len_bytes`):
    /// emits direct access with **0% clamping overhead!**
    ProvenInBounds,
    /// Dynamic offset against a known compile-time byte length `len_bytes >= access_bytes`:
    /// emits branchless `min(off, len_bytes - access_bytes)` (no runtime length parameter needed).
    ClampStatic { len_bytes: u32 },
    /// Dynamic offset (or constant offset) against a runtime-sized buffer:
    /// emits branchless `min(off, len - access_bytes)` + empty-buffer safe guard
    /// (`_bz_len_v{root}` in MSL, `arrayLength(&v{root})` in WGSL, `OpArrayLength` in SPIR-V).
    ClampDynamic,
}

/// Complete bounds & addressing plan for one `Op::Load` or `Op::Store` instruction.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct MemAccessPlan {
    pub inst: u32,
    pub root: PtrRoot,
    pub access_bytes: u32,
    pub const_byte_offset: i64,
    /// Dynamic byte-offset SSA values accumulated across `Op::PtrAdd` chains (`dyn_offset_vals[range]`).
    pub dyn_offsets: RangeU32,
    pub action: BoundsAction,
}

/// Zero-stored-allocator bounds & `Pod` verification plan for one GPU function.
#[blaze::linear]
pub struct BoundsPlan<'id> {
    /// All verified memory access plans, in instruction order.
    pub accesses: UnmanagedVec<'id, MemAccessPlan>,
    /// O(1) lookup from instruction index (`0..view.len()`) to index in `accesses` (or `NONE`).
    pub inst_to_access: UnmanagedVec<'id, u32>,
    /// Flat dynamic offset value list indexed by `MemAccessPlan::dyn_offsets` (Rule 95: CSR, never `Vec<Vec<_>>`).
    pub dyn_offset_vals: UnmanagedVec<'id, Value>,
    /// Indexed by 0-based `Block(0)` parameter index: `true` iff MSL needs a companion runtime
    /// length parameter `constant uint& _bz_len_v{inst}`.
    pub param_needs_runtime_len: UnmanagedVec<'id, bool>,
    /// Count of memory accesses proven statically in bounds (0% clamping overhead).
    pub proven_in_bounds: u32,
    /// Count of memory accesses clamped against a known static buffer length.
    pub clamped_static: u32,
    /// Count of memory accesses clamped against a runtime buffer length.
    pub clamped_dynamic: u32,
    /// Total verified workgroup-shared SRAM bytes across LIR `WorkgroupShared` slots and
    /// declared [`SharedBufferSpec`] arrays.
    pub shared_memory_bytes: u32,
}

impl<'id> BoundsPlan<'id> {
    /// Looks up the verified [`MemAccessPlan`] for instruction `inst`.
    #[inline]
    pub fn access(&self, inst: usize) -> Option<MemAccessPlan> {
        let idx = self.inst_to_access.as_slice().get(inst).copied().unwrap_or(NONE);
        if idx == NONE {
            None
        } else {
            self.accesses.as_slice().get(idx as usize).copied()
        }
    }

    /// Returns the dynamic `Op::PtrAdd` byte-offset SSA operands for `plan`.
    #[inline]
    pub fn dyn_offsets(&self, range: RangeU32) -> &[Value] {
        &self.dyn_offset_vals.as_slice()[range.as_range()]
    }

    /// Whether entry parameter `param_index` needs a companion runtime length binding in MSL.
    #[inline]
    pub fn needs_runtime_len(&self, param_index: usize) -> bool {
        self.param_needs_runtime_len
            .as_slice()
            .get(param_index)
            .copied()
            .unwrap_or(false)
    }

    /// Total number of clamped memory accesses (static + dynamic).
    #[inline]
    pub fn total_clamped(&self) -> u32 {
        self.clamped_static.saturating_add(self.clamped_dynamic)
    }

    /// Releases all flat buffers back into `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.accesses.free(alloc);
        self.inst_to_access.free(alloc);
        self.dyn_offset_vals.free(alloc);
        self.param_needs_runtime_len.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for BoundsPlan<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Typed reason why a GPU buffer element type failed the `Pod` check (Rule 19).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct NonPodReason(pub &'static str);

impl NonPodReason {
    #[inline]
    pub const fn as_str(self) -> &'static str {
        self.0
    }
}

/// Checks whether `ty` is Plain Old Data (`Pod`) safe for GPU buffer storage/loads.
///
/// Rejects raw pointers (`Scalar::Ptr`), opaque GPU handles (`Tex2d`/`Sampler`/`Tlas`),
/// `i1` (implementation-defined bit layout in buffers), `i128`/`f64`/`f128`/`None`, scalable
/// vectors, and compounds containing any non-`Pod` member.
pub fn is_pod_gpu_ty(view: View<'_>, ty: Ty) -> Result<u32, NonPodReason> {
    is_pod_gpu_ty_depth(view, ty, 0)
}

fn is_pod_gpu_ty_depth(view: View<'_>, ty: Ty, depth: u32) -> Result<u32, NonPodReason> {
    if depth > 16 {
        return Err(NonPodReason("compound type nesting exceeds Pod verification depth bound"));
    }
    match ty.form() {
        Form::Scalar => match ty.elem() {
            Scalar::I8 => Ok(1),
            Scalar::I16 | Scalar::F16 => Ok(2),
            Scalar::I32 | Scalar::F32 => Ok(4),
            Scalar::I64 => Ok(8),
            Scalar::Ptr => Err(NonPodReason("pointer type is not Pod in GPU buffers")),
            Scalar::I1 => Err(NonPodReason("i1/bool is not Pod in GPU buffers (use u8/u32)")),
            Scalar::Tex2d | Scalar::Sampler | Scalar::Tlas => {
                Err(NonPodReason("opaque GPU resource handle is not Pod in buffers"))
            }
            Scalar::I128 | Scalar::F64 | Scalar::F128 | Scalar::None => {
                Err(NonPodReason("scalar type is not a portable GPU Pod element type"))
            }
        },
        Form::Vector => {
            let lanes = ty.lanes();
            if lanes != 2 && lanes != 4 {
                return Err(NonPodReason("only 2-lane and 4-lane vectors are Pod GPU buffer elements"));
            }
            let elem_bytes = is_pod_gpu_ty_depth(view, Ty::scalar(ty.elem()), depth + 1)?;
            elem_bytes
                .checked_mul(lanes)
                .ok_or(NonPodReason("vector byte size overflow"))
        }
        Form::Compound => {
            let members = view.members(ty);
            if members.is_empty() {
                return Err(NonPodReason("empty compound type is not a valid GPU buffer element"));
            }
            let mut total = 0u32;
            for &m in members {
                let sz = is_pod_gpu_ty_depth(view, Ty(m), depth + 1)?;
                total = total.checked_add(sz).ok_or(NonPodReason("compound byte size overflow"))?;
            }
            Ok(total)
        }
        Form::Scalable => Err(NonPodReason("scalable vector type is not Pod on GPU")),
    }
}

fn is_valid_gpu_ident(name: &str) -> bool {
    let bytes = name.as_bytes();
    let Some(&first) = bytes.first() else {
        return false;
    };
    if !(first.is_ascii_alphabetic() || first == b'_') {
        return false;
    }
    bytes[1..].iter().all(|&b| b.is_ascii_alphanumeric() || b == b'_')
}

/// Verifies all declared [`SharedBufferSpec`] entries and LIR `SlotKind::WorkgroupShared` slots
/// against `max_shared_bytes` (default `32_768` bytes for Apple Silicon / WGSL threadgroup SRAM).
///
/// Enforces:
/// - Every `SharedBufferSpec` has a valid non-empty GPU identifier and no duplicate names.
/// - Every `SharedBufferSpec` has `len > 0` with non-overflowing byte size.
/// - Total shared SRAM bytes across all LIR workgroup-shared slots and declared buffers is
///   `<= max_shared_bytes`, else returns [`GpuSafetyError::SharedMemoryBudgetExceeded`].
pub fn verify_shared_buffers(
    view: View<'_>,
    shared_buffers: &[SharedBufferSpec],
    max_shared_bytes: u32,
) -> Result<u32, GpuSafetyError> {
    let mut total_bytes: u64 = 0;

    for slot in view.slots {
        if SlotKind::from_byte(slot.kind) == Some(SlotKind::WorkgroupShared) {
            total_bytes = total_bytes.saturating_add(u64::from(slot.size.max(1)));
        }
    }

    for (i, spec) in shared_buffers.iter().enumerate() {
        if !is_valid_gpu_ident(spec.name) {
            return Err(GpuSafetyError::InvalidPolicy {
                what: "shared buffer name must be a non-empty valid GPU identifier",
            });
        }
        if spec.len == 0 {
            return Err(GpuSafetyError::InvalidPolicy {
                what: "shared buffer len must be > 0",
            });
        }
        for prev in &shared_buffers[..i] {
            if prev.name == spec.name {
                return Err(GpuSafetyError::InvalidPolicy {
                    what: "duplicate shared buffer name",
                });
            }
        }
        let buf_bytes = u64::from(spec.len).saturating_mul(u64::from(spec.elem_ty.byte_size()));
        total_bytes = total_bytes.saturating_add(buf_bytes);
    }

    if total_bytes > u64::from(max_shared_bytes) {
        if total_bytes > u64::from(u32::MAX) && max_shared_bytes == u32::MAX {
            return Err(GpuSafetyError::InvalidPolicy {
                what: "shared memory total bytes overflow u32",
            });
        }
        let required = if total_bytes > u64::from(u32::MAX) {
            u32::MAX
        } else {
            total_bytes as u32
        };
        return Err(GpuSafetyError::SharedMemoryBudgetExceeded {
            required,
            max: max_shared_bytes,
        });
    }

    Ok(total_bytes as u32)
}

/// Runs `Pod`, raw-pointer rejection, and static/dynamic buffer-bounds analysis on `view`.
pub fn analyze_gpu_bounds<'id, A: Allocator>(
    view: View<'_>,
    fuel: &LoopFuelPlan<'_>,
    policy: GpuSafetyPolicy<'_>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<BoundsPlan<'id>, GpuSafetyError> {
    analyze_gpu_bounds_planted(view, fuel, policy, NoPlant, alloc)
}

/// Planted-bug seam of [`analyze_gpu_bounds`] for negative control tests (Rule 43).
pub fn analyze_gpu_bounds_planted<'id, A: Allocator, P: Planted<SafetyPlant>>(
    view: View<'_>,
    fuel: &LoopFuelPlan<'_>,
    policy: GpuSafetyPolicy<'_>,
    plant: P,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<BoundsPlan<'id>, GpuSafetyError> {
    let n_insts = view.len();
    let entry_params = if view.blocks() > 0 { view.params(Block(0)) } else { 0..0 };
    let n_entry_params = entry_params.len();

    let mut accesses = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, MemAccessPlan>| v.free(alloc));
    let mut inst_to_access = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    inst_to_access.resize(alloc, n_insts, NONE);
    let mut dyn_offset_vals = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, Value>| v.free(alloc));
    let mut param_needs_runtime_len =
        LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, bool>| v.free(alloc));
    param_needs_runtime_len.resize(alloc, n_entry_params, false);

    if view.blocks() == 0 || plant.has(SafetyPlant::SkipBoundsAndPodCheck) {
        return Ok(BoundsPlan {
            accesses: LinearGuard::dismiss(accesses),
            inst_to_access: LinearGuard::dismiss(inst_to_access),
            dyn_offset_vals: LinearGuard::dismiss(dyn_offset_vals),
            param_needs_runtime_len: LinearGuard::dismiss(param_needs_runtime_len),
            proven_in_bounds: 0,
            clamped_static: 0,
            clamped_dynamic: 0,
            shared_memory_bytes: 0,
        });
    }

    // 0. Verify workgroup-shared SRAM declarations & LIR shared slots fit within budget.
    let shared_memory_bytes =
        verify_shared_buffers(view, policy.shared_buffers, policy.max_shared_bytes)?;

    // 1. Validate entry parameters: reject generic/untyped raw pointers (`AddrSpace::Generic`),
    //    while allowing concrete GPU buffer spaces (`Global`, `Shared`, `Constant`, `Param`)
    //    and opaque GPU handles (`Tex2d`, `Sampler`, `Tlas`).
    for p_inst in entry_params.start..entry_params.end {
        let ty = Ty(view.tys[p_inst]);
        if ty.is_ptr() && ty.addr_space() == AddrSpace::Generic {
            return Err(GpuSafetyError::RawPointerInSafeKernel {
                inst: p_inst as u32,
                op: Op::Param,
                reason: "generic/untyped raw pointer parameter is forbidden in safe GPU kernels (use ptr(global)/ptr(constant)/ptr(shared))",
            });
        }
    }

    let mut proven_in_bounds = 0u32;
    let mut clamped_static = 0u32;
    let mut clamped_dynamic = 0u32;

    // Temporary scratch for collecting dynamic `PtrAdd` offsets per memory instruction.
    let mut tmp_dyn = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, Value>| v.free(alloc));

    // 2. Scan every instruction for raw-pointer ops, non-Pod buffer accesses, and bounds proofs.
    for at in 0..n_insts {
        let op = view.op(at);
        let ty = Ty(view.tys[at]);

        match op {
            // Raw address / provenance / pointer-integer manipulation is strictly forbidden in safe GPU kernels!
            Op::PtrAddr
            | Op::Expose
            | Op::FromExposed
            | Op::PtrWithAddr
            | Op::FuncAddr
            | Op::DataAddr
            | Op::TlsAddr => {
                return Err(GpuSafetyError::RawPointerInSafeKernel {
                    inst: at as u32,
                    op,
                    reason: "raw pointer address / provenance manipulation is forbidden in safe GPU kernels",
                });
            }
            Op::Null if ty.is_ptr() => {
                return Err(GpuSafetyError::RawPointerInSafeKernel {
                    inst: at as u32,
                    op,
                    reason: "null pointer value is forbidden in safe GPU kernels",
                });
            }
            Op::AddrSpaceCast => {
                let mut o = view.operands(at);
                let src = o.value();
                let src_space = view.ty(src).addr_space();
                let dst_space = ty.addr_space();
                if dst_space == AddrSpace::Generic || src_space != dst_space {
                    return Err(GpuSafetyError::RawPointerInSafeKernel {
                        inst: at as u32,
                        op,
                        reason: "cross-address-space or generic pointer cast is forbidden in safe GPU kernels",
                    });
                }
            }
            Op::PtrAdd => {
                if ty.is_ptr() && ty.addr_space() == AddrSpace::Generic {
                    return Err(GpuSafetyError::RawPointerInSafeKernel {
                        inst: at as u32,
                        op,
                        reason: "generic raw pointer arithmetic is forbidden in safe GPU kernels",
                    });
                }
            }
            Op::Memcpy
            | Op::Memmove
            | Op::Memset
            | Op::Memcmp
            | Op::MaskedLoad
            | Op::MaskedStore
            | Op::Gather
            | Op::Scatter => {
                return Err(GpuSafetyError::RawPointerInSafeKernel {
                    inst: at as u32,
                    op,
                    reason: "unchecked bulk/masked raw memory op is forbidden in safe GPU kernels",
                });
            }
            Op::Load | Op::Store => {
                let mut o = view.operands(at);
                let (elem_ty, ptr, imm_offset) = if op == Op::Load {
                    let ptr = o.value();
                    let off = o.offset();
                    (ty, ptr, off)
                } else {
                    let val = o.value();
                    let ptr = o.value();
                    let off = o.offset();
                    (view.ty(val), ptr, off)
                };

                // 2a. Enforce `Pod` buffer element type!
                let access_bytes = is_pod_gpu_ty(view, elem_ty).map_err(|reason| {
                    GpuSafetyError::NonPodBufferElement {
                        inst: at as u32,
                        ty: elem_ty,
                        reason: reason.as_str(),
                    }
                })?;

                // 2b. Reject generic pointer dereference & trace pointer back to a valid root!
                if view.ty(ptr).addr_space() == AddrSpace::Generic {
                    return Err(GpuSafetyError::RawPointerInSafeKernel {
                        inst: at as u32,
                        op,
                        reason: "memory access through generic raw pointer is forbidden in safe GPU kernels",
                    });
                }

                tmp_dyn.clear();
                let mut const_off = i64::from(imm_offset);
                let root = decompose_ptr(
                    view,
                    entry_params.start..entry_params.end,
                    ptr,
                    &mut const_off,
                    &mut tmp_dyn,
                    alloc,
                )
                .ok_or(GpuSafetyError::RawPointerInSafeKernel {
                    inst: at as u32,
                    op,
                    reason: "pointer root could not be traced to a known GPU buffer param or slot",
                })?;

                // 2c. Determine static byte length if known (slot size or `BufferSpec::static_len_bytes`).
                let static_len_bytes: Option<u32> = match root {
                    PtrRoot::Slot { size_bytes, .. } => Some(size_bytes),
                    PtrRoot::Param { param_index, .. } => policy
                        .buffer_specs
                        .iter()
                        .find(|s| s.param_index == param_index)
                        .and_then(|s| s.static_len_bytes),
                };

                // 2d. Compute interval `[min_byte, max_byte]` of `const_off + sum(dyn_offsets)`!
                let mut range_opt: Option<(i128, i128)> = Some((i128::from(const_off), i128::from(const_off)));
                for &dv in tmp_dyn.as_slice() {
                    if let Some((acc_lo, acc_hi)) = range_opt {
                        if let Some((d_lo, d_hi)) = eval_value_range(view, dv, fuel, 0) {
                            range_opt = acc_lo
                                .checked_add(d_lo)
                                .zip(acc_hi.checked_add(d_hi));
                        } else {
                            range_opt = None;
                        }
                    }
                }

                let action = match (static_len_bytes, range_opt) {
                    (Some(len_bytes), Some((lo, hi))) => {
                        let end_hi = hi.saturating_add(i128::from(access_bytes));
                        if lo >= 0 && end_hi <= i128::from(len_bytes) {
                            proven_in_bounds = proven_in_bounds.saturating_add(1);
                            BoundsAction::ProvenInBounds
                        } else if tmp_dyn.is_empty() {
                            // Purely constant offset provably out of bounds of static buffer/slot!
                            return Err(GpuSafetyError::StaticOutOfBounds {
                                inst: at as u32,
                                offset_bytes: const_off,
                                access_bytes,
                                len_bytes,
                            });
                        } else if len_bytes < access_bytes {
                            return Err(GpuSafetyError::StaticOutOfBounds {
                                inst: at as u32,
                                offset_bytes: const_off,
                                access_bytes,
                                len_bytes,
                            });
                        } else {
                            clamped_static = clamped_static.saturating_add(1);
                            BoundsAction::ClampStatic { len_bytes }
                        }
                    }
                    (Some(len_bytes), None) => {
                        if len_bytes < access_bytes {
                            return Err(GpuSafetyError::StaticOutOfBounds {
                                inst: at as u32,
                                offset_bytes: const_off,
                                access_bytes,
                                len_bytes,
                            });
                        }
                        clamped_static = clamped_static.saturating_add(1);
                        BoundsAction::ClampStatic { len_bytes }
                    }
                    (None, _) => {
                        if let PtrRoot::Param { param_index, .. } = root
                            && (param_index as usize) < param_needs_runtime_len.len()
                        {
                            param_needs_runtime_len.as_mut_slice()[param_index as usize] = true;
                        }
                        clamped_dynamic = clamped_dynamic.saturating_add(1);
                        BoundsAction::ClampDynamic
                    }
                };

                // Record dynamic offset values in flat CSR buffer (preserving original order).
                let start = dyn_offset_vals.len() as u32;
                let len = tmp_dyn.len() as u32;
                for &dv in tmp_dyn.as_slice() {
                    dyn_offset_vals.push(alloc, dv);
                }

                let plan_idx = accesses.len() as u32;
                accesses.push(
                    alloc,
                    MemAccessPlan {
                        inst: at as u32,
                        root,
                        access_bytes,
                        const_byte_offset: const_off,
                        dyn_offsets: RangeU32 { start, len },
                        action,
                    },
                );
                inst_to_access.as_mut_slice()[at] = plan_idx;
            }
            Op::AtomicLoad | Op::AtomicStore | Op::AtomicRmw | Op::Cmpxchg => {
                // Validate Pod element type and concrete address space on atomics as well.
                let mut o = view.operands(at);
                let (elem_ty, ptr) = match op {
                    Op::AtomicLoad => (ty, o.value()),
                    Op::AtomicStore => {
                        let val = o.value();
                        (view.ty(val), o.value())
                    }
                    Op::AtomicRmw => {
                        let _rmw = o.rmw();
                        (ty, o.value())
                    }
                    Op::Cmpxchg => {
                        let ptr = o.value();
                        let exp = o.value();
                        (view.ty(exp), ptr)
                    }
                    _ => unreachable!(),
                };
                let _ = is_pod_gpu_ty(view, elem_ty).map_err(|reason| {
                    GpuSafetyError::NonPodBufferElement {
                        inst: at as u32,
                        ty: elem_ty,
                        reason: reason.as_str(),
                    }
                })?;
                if view.ty(ptr).addr_space() == AddrSpace::Generic {
                    return Err(GpuSafetyError::RawPointerInSafeKernel {
                        inst: at as u32,
                        op,
                        reason: "atomic access through generic raw pointer is forbidden in safe GPU kernels",
                    });
                }
            }
            _ => {}
        }
    }

    Ok(BoundsPlan {
        accesses: LinearGuard::dismiss(accesses),
        inst_to_access: LinearGuard::dismiss(inst_to_access),
        dyn_offset_vals: LinearGuard::dismiss(dyn_offset_vals),
        param_needs_runtime_len: LinearGuard::dismiss(param_needs_runtime_len),
        proven_in_bounds,
        clamped_static,
        clamped_dynamic,
        shared_memory_bytes,
    })
}

/// Traces `ptr` through `PtrAdd`/`AddrSpaceCast`/`Freeze` chains back to a proven [`PtrRoot`],
/// accumulating constant byte offsets into `const_off` and dynamic offset SSA values into `dyn_out`.
fn decompose_ptr<'id, A: Allocator>(
    view: View<'_>,
    entry_params: core::ops::Range<usize>,
    mut ptr: Value,
    const_off: &mut i64,
    dyn_out: &mut UnmanagedVec<'id, Value>,
    alloc: &BrandedAlloc<'id, A>,
) -> Option<PtrRoot> {
    for _ in 0..64 {
        let idx = ptr.index();
        if idx >= view.len() {
            return None;
        }
        match view.op(idx) {
            Op::SlotAddr => {
                let mut o = view.operands(idx);
                let slot = o.slot().0;
                let rec = view.slots.get(slot as usize)?;
                let is_shared = SlotKind::from_byte(rec.kind) == Some(SlotKind::WorkgroupShared);
                return Some(PtrRoot::Slot {
                    slot,
                    is_shared,
                    size_bytes: rec.size.max(1),
                });
            }
            Op::Param => {
                if !entry_params.contains(&idx) {
                    // Non-entry block-param pointer (phi over pointers): conservatively refuse untracked pointer phi!
                    return None;
                }
                let space = Ty(view.tys[idx]).addr_space();
                if space == AddrSpace::Generic {
                    return None;
                }
                let param_index = (idx - entry_params.start) as u32;
                return Some(PtrRoot::Param {
                    inst: idx as u32,
                    param_index,
                    space,
                });
            }
            Op::PtrAdd => {
                let mut o = view.operands(idx);
                let base = o.value();
                let off = o.value();
                if let Some(c) = const_i128(view, off) {
                    let c64 = i64::try_from(c).ok()?;
                    *const_off = const_off.checked_add(c64)?;
                } else {
                    dyn_out.push(alloc, off);
                }
                ptr = base;
            }
            Op::AddrSpaceCast | Op::Freeze => {
                let mut o = view.operands(idx);
                ptr = o.value();
            }
            _ => return None,
        }
    }
    None
}

/// Bounded abstract-interpretation interval evaluator `[lo, hi]` for integer SSA expressions,
/// leveraging counted-loop induction variable ranges from [`LoopFuelPlan`].
fn eval_value_range(
    view: View<'_>,
    val: Value,
    fuel: &LoopFuelPlan<'_>,
    depth: u32,
) -> Option<(i128, i128)> {
    if depth > 16 {
        return None;
    }
    let idx = val.index();
    if idx >= view.len() {
        return None;
    }
    if let Some(c) = const_i128(view, val) {
        return Some((c, c));
    }
    if let Some(iv_r) = fuel.iv_range(val) {
        return Some(iv_r);
    }

    match view.op(idx) {
        Op::Add => {
            let mut o = view.operands(idx);
            let (a, b) = (o.value(), o.value());
            let (alo, ahi) = eval_value_range(view, a, fuel, depth + 1)?;
            let (blo, bhi) = eval_value_range(view, b, fuel, depth + 1)?;
            Some((alo.checked_add(blo)?, ahi.checked_add(bhi)?))
        }
        Op::Sub => {
            let mut o = view.operands(idx);
            let (a, b) = (o.value(), o.value());
            let (alo, ahi) = eval_value_range(view, a, fuel, depth + 1)?;
            let (blo, bhi) = eval_value_range(view, b, fuel, depth + 1)?;
            Some((alo.checked_sub(bhi)?, ahi.checked_sub(blo)?))
        }
        Op::Mul => {
            let mut o = view.operands(idx);
            let (a, b) = (o.value(), o.value());
            let (alo, ahi) = eval_value_range(view, a, fuel, depth + 1)?;
            let (blo, bhi) = eval_value_range(view, b, fuel, depth + 1)?;
            let p1 = alo.checked_mul(blo)?;
            let p2 = alo.checked_mul(bhi)?;
            let p3 = ahi.checked_mul(blo)?;
            let p4 = ahi.checked_mul(bhi)?;
            Some((p1.min(p2).min(p3).min(p4), p1.max(p2).max(p3).max(p4)))
        }
        Op::Shl => {
            let mut o = view.operands(idx);
            let (a, b) = (o.value(), o.value());
            let (alo, ahi) = eval_value_range(view, a, fuel, depth + 1)?;
            let shift = const_i128(view, b)?;
            if alo >= 0 && (0..=30).contains(&shift) {
                let s = shift as u32;
                Some((alo << s, ahi << s))
            } else {
                None
            }
        }
        Op::Lshr => {
            let mut o = view.operands(idx);
            let (a, b) = (o.value(), o.value());
            let (alo, ahi) = eval_value_range(view, a, fuel, depth + 1)?;
            let shift = const_i128(view, b)?;
            if alo >= 0 && (0..=31).contains(&shift) {
                let s = shift as u32;
                Some((alo >> s, ahi >> s))
            } else {
                None
            }
        }
        Op::And => {
            let mut o = view.operands(idx);
            let (a, b) = (o.value(), o.value());
            if let Some(mask) = const_i128(view, b)
                && mask >= 0
            {
                return Some((0, mask));
            }
            if let Some(mask) = const_i128(view, a)
                && mask >= 0
            {
                return Some((0, mask));
            }
            let (alo, ahi) = eval_value_range(view, a, fuel, depth + 1)?;
            let (blo, bhi) = eval_value_range(view, b, fuel, depth + 1)?;
            if alo >= 0 && blo >= 0 {
                Some((0, ahi.min(bhi)))
            } else {
                None
            }
        }
        Op::Umin => {
            let mut o = view.operands(idx);
            let (a, b) = (o.value(), o.value());
            if let Some(c) = const_i128(view, b)
                && c >= 0
            {
                return Some((0, c));
            }
            if let Some(c) = const_i128(view, a)
                && c >= 0
            {
                return Some((0, c));
            }
            let (alo, ahi) = eval_value_range(view, a, fuel, depth + 1)?;
            let (blo, bhi) = eval_value_range(view, b, fuel, depth + 1)?;
            if alo >= 0 && blo >= 0 {
                Some((alo.min(blo), ahi.min(bhi)))
            } else {
                None
            }
        }
        Op::Zext | Op::Sext | Op::Freeze => {
            let mut o = view.operands(idx);
            let src = o.value();
            let (lo, hi) = eval_value_range(view, src, fuel, depth + 1)?;
            if view.op(idx) == Op::Zext && lo < 0 {
                None
            } else {
                Some((lo, hi))
            }
        }
        _ => None,
    }
}
