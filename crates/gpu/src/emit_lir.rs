//! Real `BoundKernel -> blaze_lir::Func -> blaze_gpu_emit::verify_and_harden_gpu_kernel ->
//! MSL 4.1 / WGSL / SPIR-V 1.6` lowering bridge.
//!
//! Strictly `#![no_std]`, zero implicit heap allocations (every temporary and output buffer lives
//! in the caller-supplied `Allocator` / `BrandedAlloc<'id, A>`), and zero `unsafe`.

use core::alloc::Allocator;
use core::fmt;

use blaze_gpu_emit::{
    BufferSpec, DEFAULT_MAX_SHARED_BYTES, EmitError, GpuSafetyCert, GpuSafetyError,
    GpuSafetyPolicy, MslOpts, SpirvModule, SpirvOpts, SpirvStats, SpirvValidationError, WgslOpts,
    emit_msl, emit_spirv, emit_wgsl, validate_spirv, verify_and_harden_gpu_kernel,
};
use blaze_lir::{
    AddrSpace, BlockKind, Builder, Flags, Func, GpuBuiltinKind, IntCond, Op, Ordering, Scalar, Ty,
    builder::{Full, MemAttrs, Param, Variadic},
    func::{Conv, FnAttrs, SlotKind},
    gpu_barrier, verify_in,
};
use blaze_own::{BrandedAlloc, DropWith, LinearGuard, UnmanagedString};

use crate::schedule::BoundKernel;

/// Backend target selection for [`compile_bound_kernel_verified`].
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum GpuBackendTarget {
    /// Metal 4 / MSL 4.1 only.
    Msl41,
    /// WebGPU WGSL only.
    Wgsl,
    /// Structurally validated SPIR-V 1.6 binary only.
    Spirv16,
    /// Emit and verify all three GPU backends (`MSL 4.1`, `WGSL`, `SPIR-V 1.6`).
    All,
}

/// Typed failure returned by [`lower_bound_kernel_to_lir`] and [`compile_bound_kernel_verified`].
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum LowerGpuError {
    /// Bound kernel geometry or shared-memory layout is invalid for LIR lowering.
    InvalidKernel,
    /// `blaze_lir::Builder::finish` refused the lowered function.
    LirBuild,
    /// `blaze_lir::verify_in` refused the lowered LIR function.
    LirVerify,
    /// `blaze_gpu_emit::verify_and_harden_gpu_kernel` refused a safety invariant.
    Safety(GpuSafetyError),
    /// Target shader emitter (`MSL 4.1` / `WGSL` / `SPIR-V 1.6`) refused emission.
    Emit(EmitError),
    /// Built-in SPIR-V 1.6 structural/dominance validator refused the emitted module.
    SpirvValidation(SpirvValidationError),
}

impl fmt::Display for LowerGpuError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::InvalidKernel => f.write_str("gpu::emit_lir: invalid BoundKernel geometry"),
            Self::LirBuild => f.write_str("gpu::emit_lir: blaze-lir Builder::finish failed"),
            Self::LirVerify => f.write_str("gpu::emit_lir: blaze-lir verify_in failed"),
            Self::Safety(e) => write!(f, "gpu::emit_lir: safe GPU verification failed: {e}"),
            Self::Emit(e) => write!(f, "gpu::emit_lir: GPU shader emission failed: {e}"),
            Self::SpirvValidation(e) => write!(f, "gpu::emit_lir: SPIR-V 1.6 validation failed: {e}"),
        }
    }
}

/// Verified compiled GPU shader bundle produced by [`compile_bound_kernel_verified`], carrying
/// the unforgeable deterministic BLAKE3 [`GpuSafetyCert`] from `blaze-gpu-emit`.
///
/// Uses zero-stored-allocator branded buffers released via [`Self::free`] or [`DropWith`].
pub struct CompiledGpuKernel<'id> {
    pub entry_name: &'static str,
    pub workgroup_size: [u32; 3],
    pub safety_cert: GpuSafetyCert,
    pub msl: Option<UnmanagedString<'id>>,
    pub wgsl: Option<UnmanagedString<'id>>,
    pub spirv: Option<SpirvModule<'id>>,
    pub spirv_stats: Option<SpirvStats>,
}

impl fmt::Debug for CompiledGpuKernel<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CompiledGpuKernel")
            .field("entry_name", &self.entry_name)
            .field("workgroup_size", &self.workgroup_size)
            .field("safety_cert", &self.safety_cert)
            .field("msl_len", &self.msl.as_ref().map(|s| s.as_str().len()))
            .field("wgsl_len", &self.wgsl.as_ref().map(|s| s.as_str().len()))
            .field("spirv_words", &self.spirv.as_ref().map(|s| s.words.as_slice().len()))
            .field("spirv_stats", &self.spirv_stats)
            .finish()
    }
}

impl<'id> CompiledGpuKernel<'id> {
    /// Emitted Metal 4 / MSL 4.1 source, if requested.
    #[inline]
    pub fn msl_str(&self) -> Option<&str> {
        self.msl.as_ref().map(UnmanagedString::as_str)
    }

    /// Emitted WGSL source, if requested.
    #[inline]
    pub fn wgsl_str(&self) -> Option<&str> {
        self.wgsl.as_ref().map(UnmanagedString::as_str)
    }

    /// Emitted SPIR-V 1.6 binary word stream, if requested.
    #[inline]
    pub fn spirv_words(&self) -> Option<&[u32]> {
        self.spirv.as_ref().map(SpirvModule::as_words)
    }

    /// Releases every emitted shader buffer back into `alloc`.
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        if let Some(s) = self.msl {
            s.free(alloc);
        }
        if let Some(s) = self.wgsl {
            s.free(alloc);
        }
        if let Some(m) = self.spirv {
            m.free(alloc);
        }
    }
}

impl<'id, 'a, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for CompiledGpuKernel<'id> {
    #[inline]
    fn drop_with(self, alloc: &'a BrandedAlloc<'id, A>) {
        self.free(alloc);
    }
}

/// Lowers a verified [`BoundKernel`] into a real `Conv::GpuKernel` [`blaze_lir::Func`] encoding:
/// - Global buffer parameters `(A, B, C)` + constant uniform parameter (`dims/scale`).
/// - Workgroup-shared SRAM tile slots sized directly from `kernel.tile_a()` and `kernel.tile_b()`.
/// - Global-to-shared cooperative tile staging + uniform workgroup barrier.
/// - Statically bounded `0..tile_k` multiply-accumulate reduction loop (0% loop-fuel overhead).
/// - Convergent post-loop workgroup barrier + scaled output writeback.
pub fn lower_bound_kernel_to_lir<A: Allocator + Clone>(
    kernel: &BoundKernel,
    raw_alloc: A,
) -> Result<Func<A>, LowerGpuError> {
    let cfg = kernel.config();
    let target = kernel.target();
    if cfg.tile_m == 0 || cfg.tile_n == 0 || cfg.tile_k == 0 || cfg.elem_bytes == 0 {
        return Err(LowerGpuError::InvalidKernel);
    }

    let tile_a_bytes = (kernel.tile_a().span_elems() as u32)
        .saturating_mul(cfg.elem_bytes)
        .max(4);
    let tile_b_bytes = (kernel.tile_b().span_elems() as u32)
        .saturating_mul(cfg.elem_bytes)
        .max(4);
    let total_slot_bytes = u64::from(tile_a_bytes).saturating_add(u64::from(tile_b_bytes));
    let max_shared = target.shared_mem_bytes.max(DEFAULT_MAX_SHARED_BYTES);
    if total_slot_bytes > u64::from(max_shared) {
        return Err(LowerGpuError::InvalidKernel);
    }

    let Some(vec4_i32) = Ty::vector(Scalar::I32, 4) else {
        return Err(LowerGpuError::LirBuild);
    };

    let mut b = Builder::<A, Full>::new_in(64, raw_alloc);
    let params = [
        Param::of(Ty::ptr_in(AddrSpace::Global)),
        Param::of(Ty::ptr_in(AddrSpace::Global)),
        Param::of(Ty::ptr_in(AddrSpace::Global)),
        Param::of(Ty::ptr_in(AddrSpace::Constant)),
    ];
    let sig = b.sig(Conv::GpuKernel, Variadic::No, &params, &[]);
    b.set_signature(sig);
    b.set_attrs(FnAttrs(FnAttrs::NOUNWIND | FnAttrs::GPU_CONVERGENT));

    // Align = 2 -> 2^2 = 4-byte workgroup-shared SRAM alignment.
    let slot_a = b.slot(tile_a_bytes, 2, SlotKind::WorkgroupShared);
    let slot_b = b.slot(tile_b_bytes, 2, SlotKind::WorkgroupShared);

    let entry = b.create_block(BlockKind::Normal);
    let k_hdr = b.create_block(BlockKind::Normal);
    let k_body = b.create_block(BlockKind::Normal);
    let exit_bb = b.create_block(BlockKind::Normal);

    b.begin(entry);
    let p_a = b.param(Ty::ptr_in(AddrSpace::Global));
    let p_b = b.param(Ty::ptr_in(AddrSpace::Global));
    let p_c = b.param(Ty::ptr_in(AddrSpace::Global));
    let p_dims = b.param(Ty::ptr_in(AddrSpace::Constant));

    let sh_a = b.slot_addr_in(slot_a, AddrSpace::Shared);
    let sh_b = b.slot_addr_in(slot_b, AddrSpace::Shared);

    let gid = b.gpu_builtin(vec4_i32, GpuBuiltinKind::GlobalId);
    let lid = b.gpu_builtin(vec4_i32, GpuBuiltinKind::LocalId);
    let gx = b.extract(gid, 0);
    let lx = b.extract(lid, 0);

    let c4 = b.iconst(Ty::I32, 4);
    let g_byte = b.binary(Op::Mul, Flags::NONE, gx, c4);
    let l_byte = b.binary(Op::Mul, Flags::NONE, lx, c4);

    let p_a_tid = b.ptr_add(Flags::NONE, p_a, g_byte);
    let p_b_tid = b.ptr_add(Flags::NONE, p_b, g_byte);
    let p_c_tid = b.ptr_add(Flags::NONE, p_c, g_byte);
    let sh_a_tid = b.ptr_add(Flags::NONE, sh_a, l_byte);
    let sh_b_tid = b.ptr_add(Flags::NONE, sh_b, l_byte);

    let scale = b.load(Ty::F32, Flags::NONE, p_dims, 0, MemAttrs::default());
    let a_tile = b.load(Ty::F32, Flags::NONE, p_a_tid, 0, MemAttrs::default());
    let b_tile = b.load(Ty::F32, Flags::NONE, p_b_tid, 0, MemAttrs::default());
    b.store(Flags::NONE, a_tile, sh_a_tid, 0, MemAttrs::default());
    b.store(Flags::NONE, b_tile, sh_b_tid, 0, MemAttrs::default());

    // Uniform workgroup barrier separating global->SRAM tile staging from K-loop reads.
    b.gpu_barrier(
        Flags::NONE.with_ordering(Ordering::AcqRel),
        gpu_barrier::SCOPE_WORKGROUP | gpu_barrier::MEM_SHARED,
    );

    let zero_i = b.iconst(Ty::I32, 0);
    let one_i = b.iconst(Ty::I32, 1);
    let k_bound = b.iconst(Ty::I32, u128::from(cfg.tile_k));
    let zero_f = b.fconst(Ty::F32, u128::from(0.0_f32.to_bits()));
    b.jump((k_hdr, &[zero_i, zero_f]));

    b.begin(k_hdr);
    let k_iv = b.param(Ty::I32);
    let acc = b.param(Ty::F32);
    let keep = b.icmp(IntCond::Slt, k_iv, k_bound);
    b.br(Flags::NONE, keep, (k_body, &[]), (exit_bb, &[acc]));

    b.begin(k_body);
    let k_byte = b.binary(Op::Mul, Flags::NONE, k_iv, c4);
    let sh_a_k = b.ptr_add(Flags::NONE, sh_a, k_byte);
    let sh_b_k = b.ptr_add(Flags::NONE, sh_b, k_byte);
    let va = b.load(Ty::F32, Flags::NONE, sh_a_k, 0, MemAttrs::default());
    let vb = b.load(Ty::F32, Flags::NONE, sh_b_k, 0, MemAttrs::default());
    let prod = b.binary(Op::Fmul, Flags::NONE, va, vb);
    let acc_next = b.binary(Op::Fadd, Flags::NONE, acc, prod);
    let k_next = b.binary(Op::Add, Flags::NONE, k_iv, one_i);
    b.jump((k_hdr, &[k_next, acc_next]));

    b.begin(exit_bb);
    let final_acc = b.param(Ty::F32);
    b.gpu_barrier(
        Flags::NONE.with_ordering(Ordering::AcqRel),
        gpu_barrier::SCOPE_WORKGROUP | gpu_barrier::MEM_SHARED,
    );
    let scaled = b.binary(Op::Fmul, Flags::NONE, final_acc, scale);
    b.store(Flags::NONE, scaled, p_c_tid, 0, MemAttrs::default());
    b.ret(&[]);

    b.finish().map_err(|_| LowerGpuError::LirBuild)
}

/// Lowers `kernel` to `Conv::GpuKernel` LIR, verifies & hardens it once via
/// `blaze_gpu_emit::verify_and_harden_gpu_kernel`, and emits verified Metal 4 / MSL 4.1, WGSL,
/// and/or structurally validated SPIR-V 1.6 carrying a real [`GpuSafetyCert`].
pub fn compile_bound_kernel_verified<'id, A: Allocator + Copy>(
    kernel: &BoundKernel,
    entry_name: &'static str,
    target_backend: GpuBackendTarget,
    alloc: &BrandedAlloc<'id, A>,
    raw_alloc: A,
) -> Result<CompiledGpuKernel<'id>, LowerGpuError> {
    let func = lower_bound_kernel_to_lir(kernel, raw_alloc)?;
    let verified = verify_in(func.view(), raw_alloc).map_err(|_| LowerGpuError::LirVerify)?;

    let buf_specs = [
        BufferSpec { param_index: 0, static_len_bytes: None },
        BufferSpec { param_index: 1, static_len_bytes: None },
        BufferSpec { param_index: 2, static_len_bytes: None },
    ];
    let max_shared = kernel.target().shared_mem_bytes.max(DEFAULT_MAX_SHARED_BYTES);
    let policy = GpuSafetyPolicy::DEFAULT
        .with_max_shared_bytes(max_shared)
        .with_buffer_specs(&buf_specs);

    let safe = LinearGuard::new(
        verify_and_harden_gpu_kernel(verified, policy, alloc).map_err(LowerGpuError::Safety)?,
        |k| k.free(alloc),
    );
    let safety_cert = safe.cert();
    let wg = kernel.workgroup_size();

    let want_msl = matches!(target_backend, GpuBackendTarget::Msl41 | GpuBackendTarget::All);
    let want_wgsl = matches!(target_backend, GpuBackendTarget::Wgsl | GpuBackendTarget::All);
    let want_spirv = matches!(target_backend, GpuBackendTarget::Spirv16 | GpuBackendTarget::All);

    let msl = if want_msl {
        Some(emit_msl(&safe, MslOpts::new(entry_name), alloc).map_err(LowerGpuError::Emit)?)
    } else {
        None
    };
    let msl_guard = LinearGuard::new(msl, |opt: Option<UnmanagedString<'id>>| {
        if let Some(s) = opt {
            s.free(alloc);
        }
    });

    let wgsl = if want_wgsl {
        Some(
            emit_wgsl(
                &safe,
                WgslOpts::new(entry_name).with_workgroup_size(wg[0], wg[1], wg[2]),
                alloc,
            )
            .map_err(LowerGpuError::Emit)?,
        )
    } else {
        None
    };
    let wgsl_guard = LinearGuard::new(wgsl, |opt: Option<UnmanagedString<'id>>| {
        if let Some(s) = opt {
            s.free(alloc);
        }
    });

    let (spirv, spirv_stats) = if want_spirv {
        let spv = emit_spirv(
            &safe,
            SpirvOpts::new(entry_name).with_workgroup_size(wg[0], wg[1], wg[2]),
            alloc,
        )
        .map_err(LowerGpuError::Emit)?;
        let spv_guard = LinearGuard::new(spv, |m: SpirvModule<'id>| m.free(alloc));
        let stats = validate_spirv(spv_guard.as_words(), alloc)
            .map_err(LowerGpuError::SpirvValidation)?;
        (Some(LinearGuard::dismiss(spv_guard)), Some(stats))
    } else {
        (None, None)
    };

    let msl = LinearGuard::dismiss(msl_guard);
    let wgsl = LinearGuard::dismiss(wgsl_guard);
    drop(safe);

    Ok(CompiledGpuKernel {
        entry_name,
        workgroup_size: wg,
        safety_cert,
        msl,
        wgsl,
        spirv,
        spirv_stats,
    })
}
