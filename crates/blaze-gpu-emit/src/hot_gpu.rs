//! Live GPU shader & `#[comptime]` lookup-table hot-reload delta producer (`hot_gpu`).
//!
//! Compiles verified structured RVSDG [`AirGpuModule`] functions into deterministic
//! [`CompiledShaderBlob`] records (covering WGSL, Metal / MSL, SPIR-V 1.6, and PTX 8.4/8.7)
//! tagged with their stable [`ShaderId`], [`ShaderContentHash`], Rule-74 [`AirGpuSafetyCert`],
//! and uniform-buffer [`UniformSchemaHash`] (agreeing bit-for-bit with
//! `HotTypeSchema::schema_hash` / `bstd::reflect::type_schema_hash_u128::<U>()`).
//!
//! [`diff_shader_blobs`] and [`diff_shader_and_const_blobs`] compute minimal, deterministically
//! sorted [`ShaderDelta`] plans so `blaze run --hot` swaps ONLY edited shaders whose uniform
//! layouts match live, while reporting detailed uniform-buffer field diffs whenever a uniform
//! struct changed.
//!
//! Strictly `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, and **zero stored
//! allocators**. Growth and teardown use the caller's allocation capability.

use core::fmt;

use crate::gpu::AirGpuModule;
use blaze_blake3::Hasher;
use crate::numeric::usize_to_u64;
use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard};

use crate::{
    AirGpuSafetyCert, GpuAirVerifyError, GpuEmitOpts, GpuSafetyPolicy, LowerGpuError, PtxEmitOpts,
    PtxTarget, SpirvValidationError, VerifiedGpuAir, emit_msl, emit_ptx, emit_spirv, emit_wgsl,
    validate_spirv, verify_safe_gpu_air,
};

/// Typed emission error returned by [`compile_shader_blob`] (Rule 3: never silently fall back).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum EmitError {
    /// Storage for the emitted blob or uniform layout could not be allocated.
    Allocation(AllocFailure),
    /// GPU safety verification failed.
    Safety(GpuAirVerifyError),
    /// Direct structured GPU AIR -> GPU lowering failed.
    Lower(LowerGpuError),
    /// Emitted SPIR-V 1.6 binary failed structural/dominance validation.
    SpirvValidation(SpirvValidationError),
    /// The safety policy requires a loop guard that PTX emission cannot encode.
    PtxLoopFuelRequired,
    /// Supplied uniform metadata is inconsistent with the binding or its byte layout.
    InvalidUniformLayout { what: &'static str },
}

impl EmitError {
    /// Concise static description of the emission error.
    #[inline]
    pub const fn describe(&self) -> &'static str {
        match *self {
            Self::Allocation(_) => "shader blob allocation failed",
            Self::Safety(e) => e.describe(),
            Self::Lower(e) => e.describe(),
            Self::SpirvValidation(e) => e.describe(),
            Self::PtxLoopFuelRequired => "PTX emission cannot instrument required loop fuel",
            Self::InvalidUniformLayout { what } => what,
        }
    }
}

impl From<GpuAirVerifyError> for EmitError {
    #[inline]
    fn from(err: GpuAirVerifyError) -> Self {
        Self::Safety(err)
    }
}

impl From<LowerGpuError> for EmitError {
    #[inline]
    fn from(err: LowerGpuError) -> Self {
        Self::Lower(err)
    }
}

impl From<SpirvValidationError> for EmitError {
    #[inline]
    fn from(err: SpirvValidationError) -> Self {
        Self::SpirvValidation(err)
    }
}

impl fmt::Debug for EmitError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.describe())
    }
}

impl fmt::Display for EmitError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Allocation(error) => write!(f, "shader blob allocation failed: {error:?}"),
            Self::Safety(e) => {
                f.write_str("GPU safety verification failed: ")?;
                f.write_str(e.describe())
            }
            Self::Lower(e) => {
                f.write_str("GPU AIR lowering failed: ")?;
                f.write_str(e.describe())
            }
            Self::SpirvValidation(e) => {
                f.write_str("SPIR-V validation failed: ")?;
                f.write_str(e.describe())
            }
            Self::PtxLoopFuelRequired | Self::InvalidUniformLayout { .. } => {
                f.write_str(self.describe())
            }
        }
    }
}

impl core::error::Error for EmitError {}

/// BLAKE3 derive-key domain for stable shader identity (`canonical_path + stage + target + entry`).
pub const SHADER_ID_DOMAIN: &str = "blaze hot shader id 1";

/// BLAKE3 derive-key domain for emitted shader payload content hashes.
pub const SHADER_CONTENT_DOMAIN: &str = "blaze hot shader content 1";

/// BLAKE3 derive-key domain for `#[comptime]` constant lookup table identities and payloads.
pub const COMPTIME_CONST_DOMAIN: &str = "blaze hot comptime const 1";

/// BLAKE3 derive-key domain for uniform-buffer layout schema hashes built directly in `hot_gpu`.
pub const UNIFORM_LAYOUT_DOMAIN: &str = "blaze hot uniform layout 1";

/// BLAKE3 derive-key domain for device-specific compiled shader blobs.
pub const BINARY_ARCHIVE_KEY_DOMAIN: &str = "blaze gpu binary archive key 1";

#[inline]
const fn digest_to_u128(digest: [u8; 32]) -> u128 {
    let [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, ..] = digest;
    u128::from_le_bytes([a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p])
}

#[inline]
fn hash_part(h: &mut Hasher, bytes: &[u8]) {
    h.update(&usize_to_u64(bytes.len()).to_le_bytes());
    h.update(bytes);
}

/// Stable 128-bit identity of a compiled GPU shader entry point (invariant across shader body edits).
#[cfg_attr(not(blaze), derive(Clone, Copy, PartialEq, Eq, Hash))]
#[derive(PartialOrd, Ord, Default)]
#[repr(transparent)]
pub struct ShaderId(pub u128);

impl ShaderId {
    #[inline]
    pub const fn as_u128(self) -> u128 {
        self.0
    }

    /// Deterministically derives a [`ShaderId`] from canonical item path, stage, target, and entry
    /// point name (machine-free, span-free; Rule 25).
    pub fn derive(
        canonical_path: &str,
        stage: ShaderStage,
        target: ShaderTarget,
        entry_point: &str,
    ) -> Self {
        let mut h = Hasher::new_derive_key(SHADER_ID_DOMAIN);
        hash_part(&mut h, canonical_path.as_bytes());
        h.update(&[stage.as_u8(), target.as_u8()]);
        hash_part(&mut h, entry_point.as_bytes());
        Self(digest_to_u128(h.finalize()))
    }
}

impl fmt::Debug for ShaderId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "ShaderId({:#034x})", self.0)
    }
}

/// Deterministic 128-bit BLAKE3 content hash of a compiled shader's emitted bytes.
#[cfg_attr(not(blaze), derive(Clone, Copy, PartialEq, Eq, Hash))]
#[derive(PartialOrd, Ord, Default)]
#[repr(transparent)]
pub struct ShaderContentHash(pub u128);

impl ShaderContentHash {
    #[inline]
    pub const fn as_u128(self) -> u128 {
        self.0
    }

    /// Computes the deterministic content hash of emitted shader bytes for `(stage, target, entry)`.
    pub fn compute(
        stage: ShaderStage,
        target: ShaderTarget,
        entry_point: &str,
        source_bytes: &[u8],
    ) -> Self {
        let mut h = Hasher::new_derive_key(SHADER_CONTENT_DOMAIN);
        h.update(&[stage.as_u8(), target.as_u8()]);
        hash_part(&mut h, entry_point.as_bytes());
        hash_part(&mut h, source_bytes);
        Self(digest_to_u128(h.finalize()))
    }
}

impl fmt::Debug for ShaderContentHash {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "ShaderContentHash({:#034x})", self.0)
    }
}

/// Deterministic 128-bit structural schema hash of a shader's uniform buffer layout (agrees
/// bit-for-bit with `HotTypeSchema::schema_hash` / `bstd::reflect::type_schema_hash_u128::<U>()`).
#[cfg_attr(not(blaze), derive(Clone, Copy, PartialEq, Eq, Hash))]
#[derive(PartialOrd, Ord, Default)]
#[repr(transparent)]
pub struct UniformSchemaHash(pub u128);

impl UniformSchemaHash {
    /// Sentinel for shaders that bind no uniform buffer.
    pub const NONE: Self = Self(0);

    #[inline]
    pub const fn from_u128(raw: u128) -> Self {
        Self(raw)
    }

    #[inline]
    pub const fn as_u128(self) -> u128 {
        self.0
    }
}

impl fmt::Debug for UniformSchemaHash {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "UniformSchemaHash({:#034x})", self.0)
    }
}

/// GPU shader execution stage.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum ShaderStage {
    Vertex = 0,
    Fragment = 1,
    Compute = 2,
    Device = 3,
}

/// Emitted GPU shader target backend.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum ShaderTarget {
    Wgsl = 0,
    Msl = 1,
    Spirv = 2,
    Ptx = 3,
}

impl ShaderStage {
    const fn as_u8(self) -> u8 {
        match self {
            Self::Vertex => 0,
            Self::Fragment => 1,
            Self::Compute => 2,
            Self::Device => 3,
        }
    }
}

impl ShaderTarget {
    const fn as_u8(self) -> u8 {
        match self {
            Self::Wgsl => 0,
            Self::Msl => 1,
            Self::Spirv => 2,
            Self::Ptx => 3,
        }
    }
}

/// Borrowed descriptor of one field in a uniform buffer struct (aligned with `HotFieldSchema`).
#[cfg_attr(not(blaze), derive(Clone, Copy, PartialEq, Eq, Debug))]
pub struct UniformFieldSpec<'a> {
    pub name: &'a str,
    pub field_type_hash: u128,
    pub offset: u32,
    pub size: u32,
    pub align: u32,
}

/// Borrowed descriptor of a shader's uniform buffer layout snapshot.
#[cfg_attr(not(blaze), derive(Clone, Copy, Debug))]
pub struct UniformLayoutSpec<'a> {
    pub schema_hash: UniformSchemaHash,
    pub size: u32,
    pub align: u32,
    pub fields: &'a [UniformFieldSpec<'a>],
}

impl UniformLayoutSpec<'_> {
    // Field types are opaque hashes. The producer supplies target-specific alignments
    // and strides. Check the resulting byte ranges independently of declaration order.
    fn validate(&self, expected: UniformSchemaHash) -> Result<(), EmitError> using alloc: Alloc<'_> {
        if self.schema_hash == UniformSchemaHash::NONE || self.schema_hash != expected {
            return Err(EmitError::InvalidUniformLayout { what: "uniform binding schema mismatch" });
        }
        if !self.align.is_power_of_two() || self.size == 0 || !self.size.is_multiple_of(self.align) {
            return Err(EmitError::InvalidUniformLayout {
                what: "invalid uniform struct alignment or tail padding",
            });
        }
        let mut ranges = Vec::try_with_capacity(self.fields.len()).map_err(EmitError::Allocation)?;
        for field in self.fields {
            if !field.align.is_power_of_two()
                || field.align > self.align
                || !field.offset.is_multiple_of(field.align)
                || field.size == 0
            {
                ranges.free();
                return Err(EmitError::InvalidUniformLayout {
                    what: "invalid uniform field size or alignment",
                });
            }
            let Some(end) = field.offset.checked_add(field.size).filter(|&end| end <= self.size) else {
                ranges.free();
                return Err(EmitError::InvalidUniformLayout {
                    what: "uniform field exceeds struct size",
                });
            };
            ranges.push((field.offset, end, field.name));
        }
        ranges.as_mut_slice().sort_unstable_by_key(|range| range.0);
        let sorted = ranges.as_slice();
        let overlap = sorted.iter().zip(sorted.iter().skip(1)).any(|(a, b)| a.1 > b.0);
        if overlap {
            ranges.free();
            return Err(EmitError::InvalidUniformLayout { what: "overlapping uniform fields" });
        }
        // Snapshot diffs identify fields by name, so two disjoint ranges must
        // not resolve to the same field during a hot reload.
        ranges.as_mut_slice().sort_unstable_by_key(|range| range.2);
        let sorted = ranges.as_slice();
        let duplicate = sorted.iter().zip(sorted.iter().skip(1)).any(|(a, b)| a.2 == b.2);
        ranges.free();
        if duplicate {
            return Err(EmitError::InvalidUniformLayout { what: "duplicate uniform field name" });
        }
        Ok(())
    }
}

/// Owned zero-stored-allocator field entry inside [`UniformLayoutSnapshot`].
#[blaze::linear]
pub struct UniformFieldOwned {
    pub name: String,
    pub field_type_hash: u128,
    pub offset: u32,
    pub size: u32,
    pub align: u32,
}

impl fmt::Debug for UniformFieldOwned {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("UniformFieldOwned")
            .field("name", &self.name.as_str())
            .field("field_type_hash", &self.field_type_hash)
            .field("offset", &self.offset)
            .field("size", &self.size)
            .field("align", &self.align)
            .finish()
    }
}

impl<'a> DropWith<Alloc<'a>> for UniformFieldOwned {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.name.drop_with(alloc);
    }
}

/// Owned zero-stored-allocator snapshot of a shader's uniform buffer layout, attached to a
/// [`CompiledShaderBlob`] so [`diff_shader_blobs`] reports exact field diffs when a uniform struct
/// changes.
#[cfg_attr(not(blaze), derive(Debug))]
#[blaze::linear]
pub struct UniformLayoutSnapshot {
    pub schema_hash: UniformSchemaHash,
    pub size: u32,
    pub align: u32,
    pub fields: Vec<UniformFieldOwned>,
}

impl UniformLayoutSnapshot {
    /// Clones a borrowed [`UniformLayoutSpec`] into owned storage.
    pub fn from_spec(spec: &UniformLayoutSpec<'_>) -> Result<Self, AllocFailure>
    using alloc: Alloc<'_> {
        let mut fields = LinearGuard::new(
            Vec::try_with_capacity(spec.fields.len())?,
            move |v: Vec<UniformFieldOwned>| v.drop_with_alloc_elems(alloc),
        );
        for f in spec.fields {
            let name = String::try_from_str(f.name)?;
            fields.push(UniformFieldOwned {
                name,
                field_type_hash: f.field_type_hash,
                offset: f.offset,
                size: f.size,
                align: f.align,
            });
        }
        Ok(Self {
            schema_hash: spec.schema_hash,
            size: spec.size,
            align: spec.align,
            fields: LinearGuard::dismiss(fields),
        })
    }
}

impl<'a> DropWith<Alloc<'a>> for UniformLayoutSnapshot {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.fields.drop_with_alloc_elems(alloc);
    }
}

/// Computes a deterministic [`UniformSchemaHash`] from a uniform struct's canonical path, size,
/// align, and fields (for standalone callers not already passing a `HotTypeSchema::schema_hash`).
pub fn hash_uniform_layout(
    type_path: &str,
    size: u32,
    align: u32,
    fields: &[UniformFieldSpec<'_>],
) -> UniformSchemaHash {
    let mut h = Hasher::new_derive_key(UNIFORM_LAYOUT_DOMAIN);
    hash_part(&mut h, type_path.as_bytes());
    h.update(&size.to_le_bytes());
    h.update(&align.to_le_bytes());
    h.update(&usize_to_u64(fields.len()).to_le_bytes());
    for f in fields {
        hash_part(&mut h, f.name.as_bytes());
        h.update(&f.field_type_hash.to_le_bytes());
        h.update(&f.offset.to_le_bytes());
        h.update(&f.size.to_le_bytes());
        h.update(&f.align.to_le_bytes());
    }
    UniformSchemaHash(digest_to_u128(h.finalize()))
}

/// One compiled GPU shader blob produced for hot-reload tracking.
#[blaze::linear]
pub struct CompiledShaderBlob {
    pub shader_id: ShaderId,
    pub stage: ShaderStage,
    pub target: ShaderTarget,
    pub entry_point: String,
    pub content_hash: ShaderContentHash,
    pub safety_cert: AirGpuSafetyCert,
    pub uniform_schema_hash: UniformSchemaHash,
    pub uniform_layout: Option<UniformLayoutSnapshot>,
    pub source_bytes: Vec<u8>,
}

impl<'a> DropWith<Alloc<'a>> for CompiledShaderBlob {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.entry_point.drop_with(alloc);
        self.uniform_layout.drop_with(alloc);
        self.source_bytes.drop_with(alloc);
    }
}

/// Keys a compiled shader blob by content hash, target, stage and device name.
/// Metal's native archive cache in `blaze-silicon` uses a separate domain over MSL source,
/// entry point, language version and device name.
pub fn binary_archive_key(blob: &CompiledShaderBlob, device_name: &str) -> ShaderContentHash {
    let mut h = Hasher::new_derive_key(BINARY_ARCHIVE_KEY_DOMAIN);
    h.update(&blob.content_hash.as_u128().to_le_bytes());
    h.update(&[blob.target.as_u8(), blob.stage.as_u8()]);
    hash_part(&mut h, device_name.as_bytes());
    ShaderContentHash(digest_to_u128(h.finalize()))
}

/// Options controlling [`compile_shader_blob`].
#[cfg_attr(not(blaze), derive(Clone, Copy))]
pub struct ShaderBlobOpts<'a> {
    /// Canonical module-qualified Rust path of the shader function (never a host file path).
    pub canonical_path: &'a str,
    /// GPU shader execution stage (`Compute` default).
    pub stage: ShaderStage,
    /// Target shader backend (`Wgsl`, `Msl`, `Spirv`, or `Ptx`).
    pub target: ShaderTarget,
    /// Entry point symbol emitted in shader source/binary.
    pub entry_point: &'a str,
    /// Workgroup size for compute shaders (`[64, 1, 1]` default).
    pub workgroup_size: [u32; 3],
    /// Deterministic uniform buffer schema hash (`UniformSchemaHash::NONE` if unbound).
    pub uniform_schema_hash: UniformSchemaHash,
    /// Optional detailed uniform field layout for reporting field-level diffs on mismatch.
    pub uniform_layout: Option<&'a UniformLayoutSpec<'a>>,
    /// GPU safety verification policy enforced before emission.
    pub safety_policy: GpuSafetyPolicy,
    /// NVIDIA SM architecture when `target == ShaderTarget::Ptx`.
    pub ptx_target: PtxTarget,
}

impl<'a> ShaderBlobOpts<'a> {
    /// Constructs default compute-stage options for `(canonical_path, target, entry_point)`.
    #[inline]
    pub fn compute(canonical_path: &'a str, target: ShaderTarget, entry_point: &'a str) -> Self {
        Self {
            canonical_path,
            stage: ShaderStage::Compute,
            target,
            entry_point,
            workgroup_size: [64, 1, 1],
            uniform_schema_hash: UniformSchemaHash::NONE,
            uniform_layout: None,
            safety_policy: GpuSafetyPolicy::default(),
            ptx_target: PtxTarget::Sm80,
        }
    }
}

fn emit_shader_bytes(
    module: &AirGpuModule,
    safe: &crate::verify::VerifiedSafeGpuAir,
    opts: &ShaderBlobOpts<'_>,
) -> Result<Vec<u8>, EmitError> using alloc: Alloc<'_> {
    let safety_cert = safe.cert();
    let [x, y, z] = opts.workgroup_size;
    let emit_opts = GpuEmitOpts::new()
        .with_entry_name(opts.entry_point)
        .with_workgroup_size(x, y, z)
        .with_loop_fuel(safety_cert.loop_fuel);

    Ok(match opts.target {
        ShaderTarget::Wgsl => {
            emit_wgsl(module, safe.verified(), safe.func_idx(), emit_opts)?.into_bytes()
        }
        ShaderTarget::Msl => {
            emit_msl(module, safe.verified(), safe.func_idx(), emit_opts)?.into_bytes()
        }
        ShaderTarget::Spirv => {
            let spv = LinearGuard::new(
                emit_spirv(module, safe.verified(), safe.func_idx(), emit_opts)?,
                move |v: crate::SpirvModule| v.drop_with(alloc),
            );
            validate_spirv(spv.as_words())?;
            let mut bytes = LinearGuard::new(
                Vec::try_with_capacity(core::mem::size_of_val(spv.as_words()))
                    .map_err(EmitError::Allocation)?,
                move |v: Vec<u8>| v.drop_with(alloc),
            );
            for &word in spv.as_words() {
                bytes.extend_from_slice(&word.to_le_bytes());
            }
            drop(spv);
            LinearGuard::dismiss(bytes)
        }
        ShaderTarget::Ptx => {
            if safety_cert.loop_fuel.is_some() {
                return Err(EmitError::PtxLoopFuelRequired);
            }
            let ptx_opts = PtxEmitOpts::new()
                .with_entry_name(opts.entry_point)
                .with_target(opts.ptx_target)
                .with_workgroup_size(x, y, z);
            emit_ptx(module, safe.verified(), safe.func_idx(), ptx_opts)?.into_bytes()
        }
    })
}

/// Verifies GPU safety invariants via [`verify_safe_gpu_air`] and compiles function `func_idx`
/// of a verified RVSDG [`AirGpuModule`] directly into a deterministic [`CompiledShaderBlob`] for
/// live hot-reload diffing (zero Relooper).
pub fn compile_shader_blob(
    module: &AirGpuModule,
    verified: &VerifiedGpuAir,
    func_idx: usize,
    opts: ShaderBlobOpts<'_>,
) -> Result<CompiledShaderBlob, EmitError> using alloc: Alloc<'_> {
    if let Some(layout) = opts.uniform_layout {
        layout.validate(opts.uniform_schema_hash)?;
    }
    let safe = verify_safe_gpu_air(module, verified, func_idx, opts.safety_policy)?;
    let safety_cert = *safe.cert();
    let source_bytes = emit_shader_bytes(module, &safe, &opts)?;
    let source_bytes = LinearGuard::new(source_bytes, move |v: Vec<u8>| v.drop_with(alloc));
    let shader_id =
        ShaderId::derive(opts.canonical_path, opts.stage, opts.target, opts.entry_point);
    let content_hash = ShaderContentHash::compute(
        opts.stage,
        opts.target,
        opts.entry_point,
        source_bytes.as_slice(),
    );

    let mut blob = LinearGuard::new(
        CompiledShaderBlob {
            shader_id,
            stage: opts.stage,
            target: opts.target,
            entry_point: String::new(),
            content_hash,
            safety_cert,
            uniform_schema_hash: opts.uniform_schema_hash,
            uniform_layout: None,
            source_bytes: LinearGuard::dismiss(source_bytes),
        },
        move |b: CompiledShaderBlob| b.drop_with(alloc),
    );
    blob.entry_point.try_push_str(opts.entry_point).map_err(EmitError::Allocation)?;
    if let Some(spec) = opts.uniform_layout {
        let layout = UniformLayoutSnapshot::from_spec(spec).map_err(EmitError::Allocation)?;
        blaze_own::replace_linear(&mut blob.uniform_layout, Some(layout)).drop_with(alloc);
    }
    Ok(LinearGuard::dismiss(blob))
}

/// One compiled `#[comptime]` constant lookup table blob (e.g. BRDF LUT, noise table, SDF palette)
/// tracked alongside GPU shaders for live upload deltas.
#[blaze::linear]
pub struct ComptimeConstBlob {
    pub const_id: u128,
    pub name: String,
    pub schema_hash: u128,
    pub content_hash: u128,
    pub bytes: Vec<u8>,
}

impl fmt::Debug for ComptimeConstBlob {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ComptimeConstBlob")
            .field("const_id", &self.const_id)
            .field("name", &self.name.as_str())
            .field("schema_hash", &self.schema_hash)
            .field("content_hash", &self.content_hash)
            .field("bytes", &self.bytes)
            .finish()
    }
}

impl ComptimeConstBlob {
    /// Constructs a deterministic [`ComptimeConstBlob`] from a canonical item path, element/table
    /// schema hash, and evaluated constant bytes.
    pub fn from_bytes(
        canonical_path: &str,
        schema_hash: u128,
        raw_bytes: &[u8],
    ) -> Result<Self, AllocFailure> using alloc: Alloc<'_> {
        let mut id_h = Hasher::new_derive_key(COMPTIME_CONST_DOMAIN);
        hash_part(&mut id_h, b"const_id");
        hash_part(&mut id_h, canonical_path.as_bytes());
        let const_id = digest_to_u128(id_h.finalize());

        let mut content_h = Hasher::new_derive_key(COMPTIME_CONST_DOMAIN);
        hash_part(&mut content_h, b"const_bytes");
        content_h.update(&schema_hash.to_le_bytes());
        hash_part(&mut content_h, raw_bytes);
        let content_hash = digest_to_u128(content_h.finalize());

        let name = LinearGuard::new(
            String::try_from_str(canonical_path)?,
            move |s: String| s.drop_with(alloc),
        );
        let bytes = Vec::try_from_slice(raw_bytes)?;

        Ok(Self { const_id, name: LinearGuard::dismiss(name), schema_hash, content_hash, bytes })
    }
}

impl<'a> DropWith<Alloc<'a>> for ComptimeConstBlob {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.name.drop_with(alloc);
        self.bytes.drop_with(alloc);
    }
}

/// Kind of per-field difference reported when a shader's uniform buffer struct changed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum UniformFieldDiffKind {
    Moved { old_offset: u32, new_offset: u32 },
    TypeChanged { old_type_hash: u128, new_type_hash: u128 },
    Added { new_offset: u32, size: u32 },
    Removed { old_offset: u32, size: u32 },
}

/// One field difference inside [`UniformLayoutChange`].
#[blaze::linear]
pub struct UniformFieldDiff {
    pub name: String,
    pub kind: UniformFieldDiffKind,
}

impl fmt::Debug for UniformFieldDiff {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("UniformFieldDiff")
            .field("name", &self.name.as_str())
            .field("kind", &self.kind)
            .finish()
    }
}

impl<'a> DropWith<Alloc<'a>> for UniformFieldDiff {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.name.drop_with(alloc);
    }
}

/// Detailed uniform-buffer schema diff reported alongside a shader change when
/// `old.uniform_schema_hash != new.uniform_schema_hash`.
#[cfg_attr(not(blaze), derive(Debug))]
#[blaze::linear]
pub struct UniformLayoutChange {
    pub old_schema_hash: UniformSchemaHash,
    pub new_schema_hash: UniformSchemaHash,
    pub old_size: Option<u32>,
    pub new_size: Option<u32>,
    pub old_align: Option<u32>,
    pub new_align: Option<u32>,
    pub field_diffs: Vec<UniformFieldDiff>,
}

impl<'a> DropWith<Alloc<'a>> for UniformLayoutChange {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.field_diffs.drop_with_alloc_elems(alloc);
    }
}

/// Action required for one changed shader in a [`ShaderDelta`].
#[derive(Debug)]
#[blaze::linear]
pub enum ShaderChangeKind {
    /// Shader code changed and uniform buffer layout is identical: safe live hot-swap!
    HotSwapLive,
    /// Uniform buffer schema changed: live swap requires uniform buffer migration / bind-group
    /// rebuild described by `layout_change`.
    UniformSchemaMismatch(UniformLayoutChange),
    /// New shader added in the updated build.
    Added,
    /// Previously active shader removed in the updated build.
    Removed,
}

impl<'a> DropWith<Alloc<'a>> for ShaderChangeKind {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        if let ShaderChangeKind::UniformSchemaMismatch(change) = self {
            change.drop_with(alloc);
        }
    }
}

/// One shader entry in a [`ShaderDelta`], ordered deterministically by `shader_id`.
#[cfg_attr(not(blaze), derive(Debug))]
#[blaze::linear]
pub struct ShaderDeltaEntry {
    pub shader_id: ShaderId,
    pub stage: ShaderStage,
    pub target: ShaderTarget,
    pub old_content_hash: Option<ShaderContentHash>,
    pub new_content_hash: Option<ShaderContentHash>,
    /// Index into the caller's `new` slice when present (`None` for [`ShaderChangeKind::Removed`]).
    pub new_index: Option<usize>,
    pub kind: ShaderChangeKind,
}

impl<'a> DropWith<Alloc<'a>> for ShaderDeltaEntry {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.kind.drop_with(alloc);
    }
}

/// One changed `#[comptime]` lookup table in a [`ShaderDelta`].
#[cfg_attr(not(blaze), derive(Clone, Copy, PartialEq, Eq, Debug))]
pub struct ConstTableDeltaEntry {
    pub const_id: u128,
    pub old_content_hash: Option<u128>,
    pub new_content_hash: Option<u128>,
    /// Index into the caller's `new_consts` slice (`None` when removed).
    pub new_index: Option<usize>,
    /// `true` iff the lookup table's element/table schema hash is unchanged (safe in-place upload).
    pub schema_compatible: bool,
}

/// Minimal deterministic GPU hot-reload delta between two snapshots of compiled shaders (and
/// optional `#[comptime]` lookup tables).
#[cfg_attr(not(blaze), derive(Debug))]
#[blaze::linear]
pub struct ShaderDelta {
    pub unchanged_shaders: u32,
    pub unchanged_consts: u32,
    /// Changed/added/removed shaders, sorted deterministically by [`ShaderId`].
    pub shader_changes: Vec<ShaderDeltaEntry>,
    /// Changed/added/removed comptime lookup tables, sorted deterministically by `const_id`.
    pub const_changes: Vec<ConstTableDeltaEntry>,
}

impl ShaderDelta {
    /// Returns `true` iff neither shaders nor comptime lookup tables changed.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.shader_changes.is_empty() && self.const_changes.is_empty()
    }

    /// Returns `true` iff every changed shader has a matching uniform schema and every changed
    /// comptime table has a compatible schema (allowing 100% live hot-swap without pipeline
    /// bind-group teardown).
    pub fn all_live_hot_swappable(&self) -> bool {
        self.shader_changes
            .as_slice()
            .iter()
            .all(|e| matches!(e.kind, ShaderChangeKind::HotSwapLive))
            && self.const_changes.as_slice().iter().all(|c| c.schema_compatible)
    }
}

impl<'a> DropWith<Alloc<'a>> for ShaderDelta {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.shader_changes.drop_with_alloc_elems(alloc);
        self.const_changes.drop_with(alloc);
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SnapshotPair<R> {
    Present { old: Option<R>, new: R },
    Removed(R),
}

// Sort keys and positions only, leaving linear owners in place. For repeated keys,
// compare each new occurrence to the first old one, as for a first-match lookup.
fn pair_snapshots<'a, T, K: Copy + Ord>(
    old: &'a [T],
    new: &'a [T],
    key: impl Fn(&'a T) -> K,
) -> Result<Vec<SnapshotPair<(usize, &'a T)>>, AllocFailure> using alloc: Alloc<'_> {
    let mut keys = LinearGuard::new(
        Vec::try_with_capacity(old.len().saturating_add(new.len()))?,
        move |v: Vec<(K, bool, (usize, &'a T))>| v.drop_with(alloc),
    );
    for (index, item) in old.iter().enumerate() {
        keys.push((key(item), false, (index, item)));
    }
    for (index, item) in new.iter().enumerate() {
        keys.push((key(item), true, (index, item)));
    }
    keys.as_mut_slice().sort_unstable_by_key(|row| (row.0, row.1, (row.2).0));
    let mut pairs = Vec::try_with_capacity(keys.len())?;
    for group in keys.as_slice().chunk_by(|a, b| a.0 == b.0) {
        let Some(first) = group.first() else { continue };
        if group.iter().any(|row| row.1) {
            let old = (!first.1).then_some(first.2);
            for &(_, _, new) in group.iter().filter(|row| row.1) {
                pairs.push(SnapshotPair::Present { old, new });
            }
        } else {
            for &(_, _, old) in group {
                pairs.push(SnapshotPair::Removed(old));
            }
        }
    }
    Ok(pairs)
}

fn diff_uniform_snapshots(
    old_hash: UniformSchemaHash,
    new_hash: UniformSchemaHash,
    old_layout: Option<&UniformLayoutSnapshot>,
    new_layout: Option<&UniformLayoutSnapshot>,
) -> Result<UniformLayoutChange, AllocFailure> using alloc: Alloc<'_> {
    let mut field_diffs = LinearGuard::new(
        Vec::new(),
        move |v: Vec<UniformFieldDiff>| v.drop_with_alloc_elems(alloc),
    );
    if let (Some(ol), Some(nl)) = (old_layout, new_layout) {
        let mut pairs = LinearGuard::new(
            pair_snapshots(ol.fields.as_slice(), nl.fields.as_slice(), |f| f.name.as_str())?,
            move |v: Vec<SnapshotPair<(usize, &UniformFieldOwned)>>| v.drop_with(alloc),
        );
        // Report fields in declaration order, with removals last.
        pairs.as_mut_slice().sort_unstable_by_key(|pair| match *pair {
            SnapshotPair::Present { new: (index, _), .. } => (false, index),
            SnapshotPair::Removed((index, _)) => (true, index),
        });
        for &pair in pairs.as_slice() {
            let (field, kind) = match pair {
                SnapshotPair::Present { old: Some((_, of)), new: (_, nf) } => {
                    let kind = if of.field_type_hash != nf.field_type_hash {
                        UniformFieldDiffKind::TypeChanged {
                            old_type_hash: of.field_type_hash,
                            new_type_hash: nf.field_type_hash,
                        }
                    } else if of.offset != nf.offset {
                        UniformFieldDiffKind::Moved { old_offset: of.offset, new_offset: nf.offset }
                    } else {
                        continue;
                    };
                    (nf, kind)
                }
                SnapshotPair::Present { old: None, new: (_, nf) } => {
                    (nf, UniformFieldDiffKind::Added { new_offset: nf.offset, size: nf.size })
                }
                SnapshotPair::Removed((_, of)) => {
                    (of, UniformFieldDiffKind::Removed { old_offset: of.offset, size: of.size })
                }
            };
            field_diffs.try_reserve(1)?;
            let name = String::try_from_str(field.name.as_str())?;
            field_diffs.push(UniformFieldDiff { name, kind });
        }
    }
    Ok(UniformLayoutChange {
        old_schema_hash: old_hash,
        new_schema_hash: new_hash,
        old_size: old_layout.map(|l| l.size),
        new_size: new_layout.map(|l| l.size),
        old_align: old_layout.map(|l| l.align),
        new_align: new_layout.map(|l| l.align),
        field_diffs: LinearGuard::dismiss(field_diffs),
    })
}

/// Computes the minimal, deterministically sorted [`ShaderDelta`] between `old` and `new` compiled
/// shader blob slices.
pub fn diff_shader_blobs(
    old: &[CompiledShaderBlob],
    new: &[CompiledShaderBlob],
) -> Result<ShaderDelta, AllocFailure> using alloc: Alloc<'_> {
    diff_shader_and_const_blobs(old, new, &[], &[])
}

/// Computes the minimal, deterministically sorted [`ShaderDelta`] across both compiled GPU shaders
/// and `#[comptime]` constant lookup tables.
pub fn diff_shader_and_const_blobs(
    old_shaders: &[CompiledShaderBlob],
    new_shaders: &[CompiledShaderBlob],
    old_consts: &[ComptimeConstBlob],
    new_consts: &[ComptimeConstBlob],
) -> Result<ShaderDelta, AllocFailure> using alloc: Alloc<'_> {
    let plan = LinearGuard::new(
        pair_snapshots(old_shaders, new_shaders, |s| s.shader_id)?,
        move |v: Vec<SnapshotPair<(usize, &CompiledShaderBlob)>>| v.drop_with(alloc),
    );
    let mut unchanged_shaders = 0u32;
    let mut shader_changes = LinearGuard::new(
        Vec::new(),
        move |v: Vec<ShaderDeltaEntry>| v.drop_with_alloc_elems(alloc),
    );
    for &pair in plan.as_slice() {
        let (shader, old_content_hash, new_index, kind) = match pair {
            SnapshotPair::Present { old: Some((_, ob)), new: (new, nb) } => {
                let kind = if ob.uniform_schema_hash != nb.uniform_schema_hash {
                    ShaderChangeKind::UniformSchemaMismatch(diff_uniform_snapshots(
                        ob.uniform_schema_hash,
                        nb.uniform_schema_hash,
                        ob.uniform_layout.as_ref(),
                        nb.uniform_layout.as_ref(),
                    )?)
                } else if ob.content_hash != nb.content_hash {
                    ShaderChangeKind::HotSwapLive
                } else {
                    unchanged_shaders = unchanged_shaders.saturating_add(1);
                    continue;
                };
                (nb, Some(ob.content_hash), Some(new), kind)
            }
            SnapshotPair::Present { old: None, new: (new, nb) } => {
                (nb, None, Some(new), ShaderChangeKind::Added)
            }
            SnapshotPair::Removed((_, ob)) => {
                (ob, Some(ob.content_hash), None, ShaderChangeKind::Removed)
            }
        };
        if let Err(refused) = shader_changes.try_push(ShaderDeltaEntry {
            shader_id: shader.shader_id,
            stage: shader.stage,
            target: shader.target,
            old_content_hash,
            new_content_hash: new_index.map(|_| shader.content_hash),
            new_index,
            kind,
        }) {
            refused.value.drop_with(alloc);
            return Err(refused.why);
        }
    }
    drop(plan);

    let plan = LinearGuard::new(
        pair_snapshots(old_consts, new_consts, |c| c.const_id)?,
        move |v: Vec<SnapshotPair<(usize, &ComptimeConstBlob)>>| v.drop_with(alloc),
    );
    let mut const_changes = LinearGuard::new(
        Vec::new(),
        move |v: Vec<ConstTableDeltaEntry>| v.drop_with(alloc),
    );
    let mut unchanged_consts = 0u32;
    for &pair in plan.as_slice() {
        let (table, old_content_hash, new_index, schema_compatible) = match pair {
            SnapshotPair::Present { old: Some((_, oc)), new: (new, nc) } => {
                let compatible = oc.schema_hash == nc.schema_hash;
                if compatible && oc.content_hash == nc.content_hash {
                    unchanged_consts = unchanged_consts.saturating_add(1);
                    continue;
                }
                (nc, Some(oc.content_hash), Some(new), compatible)
            }
            SnapshotPair::Present { old: None, new: (new, nc) } => (nc, None, Some(new), true),
            SnapshotPair::Removed((_, oc)) => {
                (oc, Some(oc.content_hash), None, false)
            }
        };
        const_changes.try_push(ConstTableDeltaEntry {
            const_id: table.const_id,
            old_content_hash,
            new_content_hash: new_index.map(|_| table.content_hash),
            new_index,
            schema_compatible,
        }).map_err(|refused| refused.why)?;
    }

    Ok(ShaderDelta {
        unchanged_shaders,
        unchanged_consts,
        shader_changes: LinearGuard::dismiss(shader_changes),
        const_changes: LinearGuard::dismiss(const_changes),
    })
}

#[cfg(test)]
mod tests {
    use crate::{GpuSafetyPolicy, PtxTarget, verify_module};
    use crate::gpu::{
        AddrSpace, AirGpuModule, AirGpuTy, BinaryOp, EffectMask, NodeKind, NumericPolicy,
        RegionKind, ScalarTy, Uniformity,
    };
    use blaze_own::{
        Alloc, DropWith, Erased, LinearGuard,
        cap::CompactVec,
        testing::{Counting, FailAt, TestHeap},
    };

    use super::{
        CompiledShaderBlob, ComptimeConstBlob, EmitError, ShaderBlobOpts, ShaderChangeKind, ShaderStage, ShaderTarget,
        SnapshotPair, UniformFieldDiffKind, UniformFieldSpec, UniformLayoutSpec, compile_shader_blob,
        diff_shader_and_const_blobs, diff_shader_blobs, hash_uniform_layout, pair_snapshots,
    };

    #[test]
    fn uniform_snapshot_releases_partial_fields_on_refusal() {
        // Allocate the table and first name, then refuse the second name.
        let counting = Counting::new(TestHeap);
        let failing = FailAt::at(&counting, 2);
        let erased = Erased::new(&failing);
        let handle = erased.handle();
        with alloc = handle {
            let fields = [
                UniformFieldSpec { name: "x", field_type_hash: 1, offset: 0, size: 4, align: 4 },
                UniformFieldSpec { name: "y", field_type_hash: 1, offset: 4, size: 4, align: 4 },
            ];
            let spec = UniformLayoutSpec {
                schema_hash: super::UniformSchemaHash(1),
                size: 8,
                align: 4,
                fields: &fields,
            };
            let snapshot = super::UniformLayoutSnapshot::from_spec(&spec);
            assert!(snapshot.is_err());
            snapshot.drop_with(handle);
        }
        counting.assert_empty();
    }

    #[test]
    fn uniform_layout_checks_offsets_padding_and_schema() {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        with alloc = erased.handle() {
            let hash = super::UniformSchemaHash(1);
            let vector = UniformFieldSpec {
                name: "v", field_type_hash: 1, offset: 0, size: 12, align: 16,
            };
            let scalar = UniformFieldSpec {
                name: "s", field_type_hash: 2, offset: 12, size: 4, align: 4,
            };
            let fields = [scalar, vector];
            let layout = UniformLayoutSpec { schema_hash: hash, size: 16, align: 16, fields: &fields };
            assert_eq!(layout.validate(hash), Ok(()));
            assert!(layout.validate(super::UniformSchemaHash(2)).is_err());
            assert!(UniformLayoutSpec { size: 20, ..layout }.validate(hash).is_err());
            for bad in [
                UniformFieldSpec { name: "v", ..scalar },
                UniformFieldSpec { offset: 8, ..scalar },
                UniformFieldSpec { offset: 13, ..scalar },
                UniformFieldSpec { offset: u32::MAX - 3, ..scalar },
                UniformFieldSpec { align: 0, ..scalar },
                UniformFieldSpec { align: 3, ..scalar },
            ] {
                let invalid = [vector, bad];
                assert!(UniformLayoutSpec { fields: &invalid, ..layout }.validate(hash).is_err());
            }
        }
        counting.assert_empty();
    }

    #[test]
    fn snapshot_pairs_preserve_first_matches_and_order_by_key() -> Result<(), blaze_own::AllocFailure> {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        with alloc = erased.handle() {
            let pairs = pair_snapshots(&[3, 1, 3, 4], &[3, 2, 3], |value| *value)?;
            assert_eq!(pairs.as_slice(), &[
                SnapshotPair::Removed((1, &1)),
                SnapshotPair::Present { old: None, new: (1, &2) },
                SnapshotPair::Present { old: Some((0, &3)), new: (0, &3) },
                SnapshotPair::Present { old: Some((0, &3)), new: (2, &3) },
                SnapshotPair::Removed((3, &4)),
            ]);
            pairs.free();
        }
        counting.assert_empty();
        Ok(())
    }

    fn make_compute_shader(add_const: i32) -> AirGpuModule using alloc: Alloc<'_> {
        let mut m = AirGpuModule::new();
        let root = m.create_region(
            RegionKind::FuncRoot,
            &[
                (
                    AirGpuTy::Ptr { elem: ScalarTy::I32, space: AddrSpace::Global },
                    Uniformity::Uniform,
                    EffectMask::PURE,
                ),
                (
                    AirGpuTy::Ptr { elem: ScalarTy::I32, space: AddrSpace::Uniform },
                    Uniformity::Uniform,
                    EffectMask::PURE,
                ),
                (AirGpuTy::State, Uniformity::Uniform, EffectMask::PURE),
            ],
        );
        let buf = m.region_params(root)[0];
        let uni = m.region_params(root)[1];
        let s0 = m.region_params(root)[2];

        let gid = m.push_node(
            NodeKind::GpuThreadId { axis: 0 },
            EffectMask::PURE,
            Uniformity::Divergent,
            NumericPolicy::STRICT,
            &[(AirGpuTy::U32, Uniformity::Divergent, EffectMask::PURE)],
        );
        let idx0 = m.push_node(
            NodeKind::ConstU32(0),
            EffectMask::PURE,
            Uniformity::Uniform,
            NumericPolicy::STRICT,
            &[(AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE)],
        );
        let u_ld = m.push_node(
            NodeKind::Load { buf: uni, idx: m.node_outputs(idx0)[0], state: s0 },
            EffectMask::READ_MEM,
            Uniformity::Uniform,
            NumericPolicy::STRICT,
            &[
                (AirGpuTy::I32, Uniformity::Uniform, EffectMask::PURE),
                (AirGpuTy::State, Uniformity::Uniform, EffectMask::READ_MEM),
            ],
        );
        let u_val = m.node_outputs(u_ld)[0];
        let s1 = m.node_outputs(u_ld)[1];

        let k = m.push_node(
            NodeKind::ConstI32(add_const),
            EffectMask::PURE,
            Uniformity::Uniform,
            NumericPolicy::STRICT,
            &[(AirGpuTy::I32, Uniformity::Uniform, EffectMask::PURE)],
        );
        let sum = m.push_node(
            NodeKind::Binary { op: BinaryOp::Add, lhs: u_val, rhs: m.node_outputs(k)[0] },
            EffectMask::PURE,
            Uniformity::Uniform,
            NumericPolicy::STRICT,
            &[(AirGpuTy::I32, Uniformity::Uniform, EffectMask::PURE)],
        );
        let st = m.push_node(
            NodeKind::Store {
                buf,
                idx: m.node_outputs(gid)[0],
                val: m.node_outputs(sum)[0],
                state: s1,
            },
            EffectMask::WRITE_MEM,
            Uniformity::Divergent,
            NumericPolicy::STRICT,
            &[(AirGpuTy::State, Uniformity::Divergent, EffectMask::WRITE_MEM)],
        );
        let s2 = m.node_outputs(st)[0];
        m.seal_region(root, &[gid, idx0, u_ld, k, sum, st], &[s2]);
        m.push_func("compute_main", root, true, [64, 1, 1]);
        m
    }

    #[test]
    fn shader_edit_produces_minimal_deterministic_delta_and_checks_uniform_schema_zero_leak() -> Result<(), EmitError> {
        let counting = Counting::new(TestHeap);

        let erased = Erased::new(&counting);
        let handle = erased.handle();
        with alloc = handle {
            let u_fields_v1 = [
                UniformFieldSpec {
                    name: "time",
                    field_type_hash: 0x1111,
                    offset: 0,
                    size: 4,
                    align: 4,
                },
                UniformFieldSpec {
                    name: "exposure",
                    field_type_hash: 0x1111,
                    offset: 4,
                    size: 4,
                    align: 4,
                },
            ];
            let u_hash_v1 = hash_uniform_layout("scene::Uniforms", 8, 4, &u_fields_v1);
            let u_spec_v1 = UniformLayoutSpec {
                schema_hash: u_hash_v1,
                size: 8,
                align: 4,
                fields: &u_fields_v1,
            };

            let u_fields_v2_changed = [
                UniformFieldSpec {
                    name: "exposure",
                    field_type_hash: 0x1111,
                    offset: 0,
                    size: 4,
                    align: 4,
                },
                UniformFieldSpec {
                    name: "time",
                    field_type_hash: 0x2222,
                    offset: 8,
                    size: 8,
                    align: 8,
                },
            ];
            let u_hash_v2 = hash_uniform_layout("scene::Uniforms", 16, 8, &u_fields_v2_changed);
            let u_spec_v2 = UniformLayoutSpec {
                schema_hash: u_hash_v2,
                size: 16,
                align: 8,
                fields: &u_fields_v2_changed,
            };

            let m_unchanged = LinearGuard::new(make_compute_shader(10), |m| m.drop_with(handle));
            let m_edited_v1 = LinearGuard::new(make_compute_shader(20), |m| m.drop_with(handle));
            let m_edited_v2 = LinearGuard::new(make_compute_shader(99), |m| m.drop_with(handle));

            let v_unchanged = verify_module(&m_unchanged)?;
            let v_edited_v1 = verify_module(&m_edited_v1)?;
            let v_edited_v2 = verify_module(&m_edited_v2)?;

            // Build snapshot 1 (2 shaders: one WGSL unchanged, one MSL edited)
            let b_wgsl_old = compile_shader_blob(
                &m_unchanged,
                &v_unchanged,
                0,
                ShaderBlobOpts {
                    canonical_path: "scene::cull_cs",
                    stage: ShaderStage::Compute,
                    target: ShaderTarget::Wgsl,
                    entry_point: "main",
                    workgroup_size: [64, 1, 1],
                    uniform_schema_hash: u_hash_v1,
                    uniform_layout: Some(&u_spec_v1),
                    safety_policy: GpuSafetyPolicy::default(),
                    ptx_target: PtxTarget::Sm80,
                },
            )?;
            let b_wgsl_old = LinearGuard::new(b_wgsl_old, |blob| blob.drop_with(handle));
            let b_msl_old = compile_shader_blob(
                &m_edited_v1,
                &v_edited_v1,
                0,
                ShaderBlobOpts {
                    canonical_path: "scene::shade_cs",
                    stage: ShaderStage::Compute,
                    target: ShaderTarget::Msl,
                    entry_point: "shade_main",
                    workgroup_size: [64, 1, 1],
                    uniform_schema_hash: u_hash_v1,
                    uniform_layout: Some(&u_spec_v1),
                    safety_policy: GpuSafetyPolicy::default(),
                    ptx_target: PtxTarget::Sm80,
                },
            )?;
            let b_msl_old = LinearGuard::new(b_msl_old, |blob| blob.drop_with(handle));

            // Build snapshot 2: `cull_cs` unchanged, `shade_cs` edited with SAME uniform schema!
            let b_wgsl_new = compile_shader_blob(
                &m_unchanged,
                &v_unchanged,
                0,
                ShaderBlobOpts {
                    canonical_path: "scene::cull_cs",
                    stage: ShaderStage::Compute,
                    target: ShaderTarget::Wgsl,
                    entry_point: "main",
                    workgroup_size: [64, 1, 1],
                    uniform_schema_hash: u_hash_v1,
                    uniform_layout: Some(&u_spec_v1),
                    safety_policy: GpuSafetyPolicy::default(),
                    ptx_target: PtxTarget::Sm80,
                },
            )?;
            let b_wgsl_new = LinearGuard::new(b_wgsl_new, |blob| blob.drop_with(handle));
            let b_msl_new_compat = compile_shader_blob(
                &m_edited_v2,
                &v_edited_v2,
                0,
                ShaderBlobOpts {
                    canonical_path: "scene::shade_cs",
                    stage: ShaderStage::Compute,
                    target: ShaderTarget::Msl,
                    entry_point: "shade_main",
                    workgroup_size: [64, 1, 1],
                    uniform_schema_hash: u_hash_v1,
                    uniform_layout: Some(&u_spec_v1),
                    safety_policy: GpuSafetyPolicy::default(),
                    ptx_target: PtxTarget::Sm80,
                },
            )?;
            let b_msl_new_compat = LinearGuard::new(b_msl_new_compat, |blob| blob.drop_with(handle));

            let lut_old =
                ComptimeConstBlob::from_bytes("scene::BRDF_LUT", 0xABCD, &[1, 2, 3, 4])
                    .map_err(EmitError::Allocation)?;
            let lut_old = LinearGuard::new(lut_old, |lut| lut.drop_with(handle));
            let lut_new =
                ComptimeConstBlob::from_bytes("scene::BRDF_LUT", 0xABCD, &[1, 2, 9, 4])
                    .map_err(EmitError::Allocation)?;
            let lut_new = LinearGuard::new(lut_new, |lut| lut.drop_with(handle));

            let mut old_blobs = LinearGuard::new(CompactVec::new(), |v: CompactVec<CompiledShaderBlob>| {
                v.drop_with_alloc_elems(handle);
            });
            old_blobs.push(LinearGuard::dismiss(b_wgsl_old));
            old_blobs.push(LinearGuard::dismiss(b_msl_old));
            let mut new_compat_blobs = LinearGuard::new(CompactVec::new(), |v: CompactVec<CompiledShaderBlob>| {
                v.drop_with_alloc_elems(handle);
            });
            new_compat_blobs.push(LinearGuard::dismiss(b_msl_new_compat));
            new_compat_blobs.push(LinearGuard::dismiss(b_wgsl_new)); // reversed order tests determinism

            let delta = diff_shader_and_const_blobs(
                old_blobs.as_slice(),
                new_compat_blobs.as_slice(),
                core::slice::from_ref(&*lut_old),
                core::slice::from_ref(&*lut_new),
            )
            .map_err(EmitError::Allocation)?;
            assert_eq!(delta.unchanged_shaders, 1, "unchanged WGSL shader must not be re-uploaded");
            assert_eq!(delta.shader_changes.len(), 1, "only edited MSL shader should be in delta");
            assert!(delta.all_live_hot_swappable());
            let entry = &delta.shader_changes.as_slice()[0];
            assert_eq!(entry.stage, ShaderStage::Compute);
            assert_eq!(entry.target, ShaderTarget::Msl);
            assert!(matches!(entry.kind, ShaderChangeKind::HotSwapLive));
            assert_eq!(delta.const_changes.len(), 1);
            assert!(delta.const_changes.as_slice()[0].schema_compatible);
            delta.drop_with(handle);

            // Snapshot 3: uniform buffer struct layout changes -> delta reports exact field diffs!
            let b_msl_new_incompat = compile_shader_blob(
                &m_edited_v2,
                &v_edited_v2,
                0,
                ShaderBlobOpts {
                    canonical_path: "scene::shade_cs",
                    stage: ShaderStage::Compute,
                    target: ShaderTarget::Msl,
                    entry_point: "shade_main",
                    workgroup_size: [64, 1, 1],
                    uniform_schema_hash: u_hash_v2,
                    uniform_layout: Some(&u_spec_v2),
                    safety_policy: GpuSafetyPolicy::default(),
                    ptx_target: PtxTarget::Sm80,
                },
            )?;
            let b_msl_new_incompat = LinearGuard::new(b_msl_new_incompat, |blob| blob.drop_with(handle));

            let incompat_delta = diff_shader_blobs(
                &old_blobs.as_slice()[1..2],
                core::slice::from_ref(&*b_msl_new_incompat),
            )
            .map_err(EmitError::Allocation)?;
            assert!(!incompat_delta.all_live_hot_swappable());
            assert_eq!(incompat_delta.shader_changes.len(), 1);
            match &incompat_delta.shader_changes.as_slice()[0].kind {
                ShaderChangeKind::UniformSchemaMismatch(change) => {
                    assert_eq!(change.old_schema_hash, u_hash_v1);
                    assert_eq!(change.new_schema_hash, u_hash_v2);
                    assert_eq!(change.old_size, Some(8));
                    assert_eq!(change.new_size, Some(16));
                    assert_eq!(change.field_diffs.len(), 2);
                    assert_eq!(change.field_diffs.as_slice()[0].name.as_str(), "exposure");
                    assert_eq!(
                        change.field_diffs.as_slice()[0].kind,
                        UniformFieldDiffKind::Moved { old_offset: 4, new_offset: 0 }
                    );
                    assert_eq!(change.field_diffs.as_slice()[1].name.as_str(), "time");
                    assert_eq!(
                        change.field_diffs.as_slice()[1].kind,
                        UniformFieldDiffKind::TypeChanged {
                            old_type_hash: 0x1111,
                            new_type_hash: 0x2222,
                        }
                    );
                }
                other => panic!("expected UniformSchemaMismatch, got {other:?}"),
            }
            incompat_delta.drop_with(handle);
        }

        counting.assert_empty();
        Ok(())
    }
}
