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
//! allocators**: all owning buffers use Blaze's branded unmanaged collections
//! (`BrandedAlloc<'id, A>`, `UnmanagedVec<'id, T>`, `UnmanagedString<'id>`).

use core::alloc::Allocator;
use core::fmt;

use blaze_air::gpu::AirGpuModule;
use blaze_blake3::Hasher;
use blaze_own::{BrandedAlloc, LinearGuard, UnmanagedString, UnmanagedVec};

use crate::{
    AirGpuSafetyCert, GpuAirVerifyError, GpuEmitOpts, GpuSafetyPolicy, LowerGpuError, PtxEmitOpts,
    PtxTarget, SpirvValidationError, VerifiedGpuAir, emit_msl, emit_ptx, emit_spirv, emit_wgsl,
    validate_spirv, verify_safe_gpu_air,
};

/// Typed emission error returned by [`compile_shader_blob`] (Rule 3: never silently fall back).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum EmitError {
    /// GPU safety verification failed.
    Safety(GpuAirVerifyError),
    /// Direct structured GPU AIR -> GPU lowering failed.
    Lower(LowerGpuError),
    /// Emitted SPIR-V 1.6 binary failed structural/dominance validation.
    SpirvValidation(SpirvValidationError),
    /// The safety policy requires a loop guard that PTX emission cannot encode.
    PtxLoopFuelRequired,
}

impl EmitError {
    /// Concise static description of the emission error.
    #[inline]
    pub const fn describe(&self) -> &'static str {
        match *self {
            Self::Safety(e) => e.describe(),
            Self::Lower(e) => e.describe(),
            Self::SpirvValidation(e) => e.describe(),
            Self::PtxLoopFuelRequired => "PTX emission cannot instrument required loop fuel",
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
            Self::PtxLoopFuelRequired => f.write_str(self.describe()),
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

/// BLAKE3 derive-key domain for content-addressed binary archive cache keys shared across
/// `blaze-gpu-emit` and `blaze-silicon`'s `MTLBinaryArchive`.
pub const BINARY_ARCHIVE_KEY_DOMAIN: &str = "blaze gpu binary archive key 1";

#[inline]
const fn digest_to_u128(d: [u8; 32]) -> u128 {
    u128::from_le_bytes([
        d[0], d[1], d[2], d[3], d[4], d[5], d[6], d[7], d[8], d[9], d[10], d[11], d[12], d[13],
        d[14], d[15],
    ])
}

#[inline]
fn hash_part(h: &mut Hasher, bytes: &[u8]) {
    h.update(&u64::try_from(bytes.len()).expect("byte count fits in u64").to_le_bytes());
    h.update(bytes);
}

/// Stable 128-bit identity of a compiled GPU shader entry point (invariant across shader body edits).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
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
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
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
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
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
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct UniformFieldSpec<'a> {
    pub name: &'a str,
    pub field_type_hash: u128,
    pub offset: u32,
    pub size: u32,
    pub align: u32,
}

/// Borrowed descriptor of a shader's uniform buffer layout snapshot.
#[derive(Clone, Copy, Debug)]
pub struct UniformLayoutSpec<'a> {
    pub schema_hash: UniformSchemaHash,
    pub size: u32,
    pub align: u32,
    pub fields: &'a [UniformFieldSpec<'a>],
}

/// Owned zero-stored-allocator field entry inside [`UniformLayoutSnapshot`].
#[derive(Debug)]
pub struct UniformFieldOwned<'id> {
    pub name: UnmanagedString<'id>,
    pub field_type_hash: u128,
    pub offset: u32,
    pub size: u32,
    pub align: u32,
}

impl<'id> UniformFieldOwned<'id> {
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.name.free(alloc);
    }
}

/// Owned zero-stored-allocator snapshot of a shader's uniform buffer layout, attached to a
/// [`CompiledShaderBlob`] so [`diff_shader_blobs`] reports exact field diffs when a uniform struct
/// changes.
#[derive(Debug)]
pub struct UniformLayoutSnapshot<'id> {
    pub schema_hash: UniformSchemaHash,
    pub size: u32,
    pub align: u32,
    pub fields: UnmanagedVec<'id, UniformFieldOwned<'id>>,
}

impl<'id> UniformLayoutSnapshot<'id> {
    /// Clones a borrowed [`UniformLayoutSpec`] into branded unmanaged storage.
    pub fn from_spec<A: Allocator>(
        spec: &UniformLayoutSpec<'_>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Self {
        let mut fields = UnmanagedVec::new();
        fields.reserve(alloc, spec.fields.len());
        for f in spec.fields {
            let mut name = UnmanagedString::new();
            name.push_str(alloc, f.name);
            fields.push(
                alloc,
                UniformFieldOwned {
                    name,
                    field_type_hash: f.field_type_hash,
                    offset: f.offset,
                    size: f.size,
                    align: f.align,
                },
            );
        }
        Self { schema_hash: spec.schema_hash, size: spec.size, align: spec.align, fields }
    }

    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let mut fields = self.fields;
        while let Some(f) = fields.pop() {
            f.free(alloc);
        }
        fields.free(alloc);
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
    h.update(&u64::try_from(fields.len()).expect("field count fits in u64").to_le_bytes());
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
pub struct CompiledShaderBlob<'id> {
    pub shader_id: ShaderId,
    pub stage: ShaderStage,
    pub target: ShaderTarget,
    pub entry_point: UnmanagedString<'id>,
    pub content_hash: ShaderContentHash,
    pub safety_cert: AirGpuSafetyCert,
    pub uniform_schema_hash: UniformSchemaHash,
    pub uniform_layout: Option<UniformLayoutSnapshot<'id>>,
    pub source_bytes: UnmanagedVec<'id, u8>,
}

impl<'id> CompiledShaderBlob<'id> {
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.entry_point.free(alloc);
        if let Some(layout) = self.uniform_layout {
            layout.free(alloc);
        }
        self.source_bytes.free(alloc);
    }
}

/// Computes the canonical content-addressed binary archive cache key for `blob` on `device_name`,
/// hashing `(blob.content_hash, blob.target, blob.stage, device_name)` deterministically with
/// BLAKE3 so `blaze-gpu-emit` and `blaze-silicon`'s `MTLBinaryArchive` share one cache key.
pub fn binary_archive_key(blob: &CompiledShaderBlob<'_>, device_name: &str) -> ShaderContentHash {
    let mut h = Hasher::new_derive_key(BINARY_ARCHIVE_KEY_DOMAIN);
    h.update(&blob.content_hash.as_u128().to_le_bytes());
    h.update(&[blob.target.as_u8(), blob.stage.as_u8()]);
    hash_part(&mut h, device_name.as_bytes());
    ShaderContentHash(digest_to_u128(h.finalize()))
}

/// Options controlling [`compile_shader_blob`].
#[derive(Clone, Copy)]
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

/// Verifies GPU safety invariants via [`verify_safe_gpu_air`] and compiles function `func_idx`
/// of a verified RVSDG [`AirGpuModule`] directly into a deterministic [`CompiledShaderBlob`] for
/// live hot-reload diffing (zero Relooper).
pub fn compile_shader_blob<'id, A: Allocator>(
    module: &AirGpuModule<'id>,
    verified: &VerifiedGpuAir,
    func_idx: usize,
    opts: ShaderBlobOpts<'_>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<CompiledShaderBlob<'id>, EmitError> {
    let safe = verify_safe_gpu_air(module, verified, func_idx, opts.safety_policy, alloc)?;
    let safety_cert = *safe.cert();
    let emit_opts = GpuEmitOpts::new()
        .with_entry_name(opts.entry_point)
        .with_workgroup_size(opts.workgroup_size[0], opts.workgroup_size[1], opts.workgroup_size[2])
        .with_loop_fuel(safety_cert.loop_fuel);

    let mut source_bytes =
        LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u8>| v.free(alloc));

    match opts.target {
        ShaderTarget::Wgsl => {
            let emitted = LinearGuard::new(
                emit_wgsl(module, safe.verified(), safe.func_idx(), emit_opts, alloc)?,
                |s: UnmanagedString<'id>| s.free(alloc),
            );
            source_bytes.extend_from_slice(alloc, emitted.as_str().as_bytes());
        }
        ShaderTarget::Msl => {
            let emitted = LinearGuard::new(
                emit_msl(module, safe.verified(), safe.func_idx(), emit_opts, alloc)?,
                |s: UnmanagedString<'id>| s.free(alloc),
            );
            source_bytes.extend_from_slice(alloc, emitted.as_str().as_bytes());
        }
        ShaderTarget::Spirv => {
            let spv = LinearGuard::new(
                emit_spirv(module, safe.verified(), safe.func_idx(), emit_opts, alloc)?,
                |m| m.free(alloc),
            );
            let _stats = validate_spirv(spv.as_words(), alloc)?;
            source_bytes.reserve(alloc, spv.as_words().len().saturating_mul(4));
            for &word in spv.as_words() {
                source_bytes.extend_from_slice(alloc, &word.to_le_bytes());
            }
        }
        ShaderTarget::Ptx => {
            if safety_cert.loop_fuel.is_some() {
                return Err(EmitError::PtxLoopFuelRequired);
            }
            let ptx_opts = PtxEmitOpts::new()
                .with_entry_name(opts.entry_point)
                .with_target(opts.ptx_target)
                .with_workgroup_size(
                    opts.workgroup_size[0],
                    opts.workgroup_size[1],
                    opts.workgroup_size[2],
                );
            let emitted = LinearGuard::new(
                emit_ptx(module, safe.verified(), safe.func_idx(), ptx_opts, alloc)?,
                |s: UnmanagedString<'id>| s.free(alloc),
            );
            source_bytes.extend_from_slice(alloc, emitted.as_str().as_bytes());
        }
    }

    let shader_id =
        ShaderId::derive(opts.canonical_path, opts.stage, opts.target, opts.entry_point);
    let content_hash = ShaderContentHash::compute(
        opts.stage,
        opts.target,
        opts.entry_point,
        source_bytes.as_slice(),
    );

    let mut entry_point = UnmanagedString::new();
    entry_point.push_str(alloc, opts.entry_point);

    let uniform_layout =
        opts.uniform_layout.map(|spec| UniformLayoutSnapshot::from_spec(spec, alloc));

    Ok(CompiledShaderBlob {
        shader_id,
        stage: opts.stage,
        target: opts.target,
        entry_point,
        content_hash,
        safety_cert,
        uniform_schema_hash: opts.uniform_schema_hash,
        uniform_layout,
        source_bytes: LinearGuard::dismiss(source_bytes),
    })
}

/// One compiled `#[comptime]` constant lookup table blob (e.g. BRDF LUT, noise table, SDF palette)
/// tracked alongside GPU shaders for live upload deltas.
#[derive(Debug)]
pub struct ComptimeConstBlob<'id> {
    pub const_id: u128,
    pub name: UnmanagedString<'id>,
    pub schema_hash: u128,
    pub content_hash: u128,
    pub bytes: UnmanagedVec<'id, u8>,
}

impl<'id> ComptimeConstBlob<'id> {
    /// Constructs a deterministic [`ComptimeConstBlob`] from a canonical item path, element/table
    /// schema hash, and evaluated constant bytes.
    pub fn from_bytes<A: Allocator>(
        canonical_path: &str,
        schema_hash: u128,
        raw_bytes: &[u8],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Self {
        let mut id_h = Hasher::new_derive_key(COMPTIME_CONST_DOMAIN);
        hash_part(&mut id_h, b"const_id");
        hash_part(&mut id_h, canonical_path.as_bytes());
        let const_id = digest_to_u128(id_h.finalize());

        let mut content_h = Hasher::new_derive_key(COMPTIME_CONST_DOMAIN);
        hash_part(&mut content_h, b"const_bytes");
        content_h.update(&schema_hash.to_le_bytes());
        hash_part(&mut content_h, raw_bytes);
        let content_hash = digest_to_u128(content_h.finalize());

        let mut name = UnmanagedString::new();
        name.push_str(alloc, canonical_path);
        let mut bytes = UnmanagedVec::new();
        bytes.reserve(alloc, raw_bytes.len());
        bytes.extend_from_slice(alloc, raw_bytes);

        Self { const_id, name, schema_hash, content_hash, bytes }
    }

    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.name.free(alloc);
        self.bytes.free(alloc);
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
#[derive(Debug)]
pub struct UniformFieldDiff<'id> {
    pub name: UnmanagedString<'id>,
    pub kind: UniformFieldDiffKind,
}

impl<'id> UniformFieldDiff<'id> {
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.name.free(alloc);
    }
}

/// Detailed uniform-buffer schema diff reported alongside a shader change when
/// `old.uniform_schema_hash != new.uniform_schema_hash`.
#[derive(Debug)]
pub struct UniformLayoutChange<'id> {
    pub old_schema_hash: UniformSchemaHash,
    pub new_schema_hash: UniformSchemaHash,
    pub old_size: Option<u32>,
    pub new_size: Option<u32>,
    pub old_align: Option<u32>,
    pub new_align: Option<u32>,
    pub field_diffs: UnmanagedVec<'id, UniformFieldDiff<'id>>,
}

impl<'id> UniformLayoutChange<'id> {
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let mut diffs = self.field_diffs;
        while let Some(d) = diffs.pop() {
            d.free(alloc);
        }
        diffs.free(alloc);
    }
}

/// Action required for one changed shader in a [`ShaderDelta`].
#[derive(Debug)]
pub enum ShaderChangeKind<'id> {
    /// Shader code changed and uniform buffer layout is identical: safe live hot-swap!
    HotSwapLive,
    /// Uniform buffer schema changed: live swap requires uniform buffer migration / bind-group
    /// rebuild described by `layout_change`.
    UniformSchemaMismatch(UniformLayoutChange<'id>),
    /// New shader added in the updated build.
    Added,
    /// Previously active shader removed in the updated build.
    Removed,
}

impl<'id> ShaderChangeKind<'id> {
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        if let ShaderChangeKind::UniformSchemaMismatch(change) = self {
            change.free(alloc);
        }
    }
}

/// One shader entry in a [`ShaderDelta`], ordered deterministically by `shader_id`.
#[derive(Debug)]
pub struct ShaderDeltaEntry<'id> {
    pub shader_id: ShaderId,
    pub stage: ShaderStage,
    pub target: ShaderTarget,
    pub old_content_hash: Option<ShaderContentHash>,
    pub new_content_hash: Option<ShaderContentHash>,
    /// Index into the caller's `new` slice when present (`None` for [`ShaderChangeKind::Removed`]).
    pub new_index: Option<usize>,
    pub kind: ShaderChangeKind<'id>,
}

impl<'id> ShaderDeltaEntry<'id> {
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.kind.free(alloc);
    }
}

/// One changed `#[comptime]` lookup table in a [`ShaderDelta`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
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
#[derive(Debug)]
pub struct ShaderDelta<'id> {
    pub unchanged_shaders: u32,
    pub unchanged_consts: u32,
    /// Changed/added/removed shaders, sorted deterministically by [`ShaderId`].
    pub shader_changes: UnmanagedVec<'id, ShaderDeltaEntry<'id>>,
    /// Changed/added/removed comptime lookup tables, sorted deterministically by `const_id`.
    pub const_changes: UnmanagedVec<'id, ConstTableDeltaEntry>,
}

impl<'id> ShaderDelta<'id> {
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

    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let mut sc = self.shader_changes;
        while let Some(entry) = sc.pop() {
            entry.free(alloc);
        }
        sc.free(alloc);
        self.const_changes.free(alloc);
    }
}

fn diff_uniform_snapshots<'id, A: Allocator>(
    old_hash: UniformSchemaHash,
    new_hash: UniformSchemaHash,
    old_layout: Option<&UniformLayoutSnapshot<'id>>,
    new_layout: Option<&UniformLayoutSnapshot<'id>>,
    alloc: &BrandedAlloc<'id, A>,
) -> UniformLayoutChange<'id> {
    let mut field_diffs = UnmanagedVec::new();
    if let (Some(ol), Some(nl)) = (old_layout, new_layout) {
        for nf in nl.fields.as_slice() {
            if let Some(of) =
                ol.fields.as_slice().iter().find(|f| f.name.as_str() == nf.name.as_str())
            {
                let kind = if of.field_type_hash != nf.field_type_hash {
                    Some(UniformFieldDiffKind::TypeChanged {
                        old_type_hash: of.field_type_hash,
                        new_type_hash: nf.field_type_hash,
                    })
                } else if of.offset != nf.offset {
                    Some(UniformFieldDiffKind::Moved {
                        old_offset: of.offset,
                        new_offset: nf.offset,
                    })
                } else {
                    None
                };
                if let Some(kind) = kind {
                    let mut name = UnmanagedString::new();
                    name.push_str(alloc, nf.name.as_str());
                    field_diffs.push(alloc, UniformFieldDiff { name, kind });
                }
            } else {
                let mut name = UnmanagedString::new();
                name.push_str(alloc, nf.name.as_str());
                field_diffs.push(
                    alloc,
                    UniformFieldDiff {
                        name,
                        kind: UniformFieldDiffKind::Added { new_offset: nf.offset, size: nf.size },
                    },
                );
            }
        }
        for of in ol.fields.as_slice() {
            if !nl.fields.as_slice().iter().any(|f| f.name.as_str() == of.name.as_str()) {
                let mut name = UnmanagedString::new();
                name.push_str(alloc, of.name.as_str());
                field_diffs.push(
                    alloc,
                    UniformFieldDiff {
                        name,
                        kind: UniformFieldDiffKind::Removed {
                            old_offset: of.offset,
                            size: of.size,
                        },
                    },
                );
            }
        }
    }
    UniformLayoutChange {
        old_schema_hash: old_hash,
        new_schema_hash: new_hash,
        old_size: old_layout.map(|l| l.size),
        new_size: new_layout.map(|l| l.size),
        old_align: old_layout.map(|l| l.align),
        new_align: new_layout.map(|l| l.align),
        field_diffs,
    }
}

/// Computes the minimal, deterministically sorted [`ShaderDelta`] between `old` and `new` compiled
/// shader blob slices.
pub fn diff_shader_blobs<'id, A: Allocator>(
    old: &[CompiledShaderBlob<'id>],
    new: &[CompiledShaderBlob<'id>],
    alloc: &BrandedAlloc<'id, A>,
) -> ShaderDelta<'id> {
    diff_shader_and_const_blobs(old, new, &[], &[], alloc)
}

/// Computes the minimal, deterministically sorted [`ShaderDelta`] across both compiled GPU shaders
/// and `#[comptime]` constant lookup tables.
pub fn diff_shader_and_const_blobs<'id, A: Allocator>(
    old_shaders: &[CompiledShaderBlob<'id>],
    new_shaders: &[CompiledShaderBlob<'id>],
    old_consts: &[ComptimeConstBlob<'id>],
    new_consts: &[ComptimeConstBlob<'id>],
    alloc: &BrandedAlloc<'id, A>,
) -> ShaderDelta<'id> {
    // Plan all shader changes as plain non-linear index tuples, sort them deterministically by
    // `ShaderId` (Rule 25), and materialize linear `ShaderDeltaEntry` values directly in sorted
    // order (zero swaps or moves of linear values through non-linear generic `core` routines).
    let mut plan: UnmanagedVec<'_, (ShaderId, Option<usize>, Option<usize>)> = UnmanagedVec::new();
    let mut unchanged_shaders = 0u32;

    for (new_idx, nb) in new_shaders.iter().enumerate() {
        if let Some((old_idx, ob)) =
            old_shaders.iter().enumerate().find(|(_, o)| o.shader_id == nb.shader_id)
        {
            if ob.uniform_schema_hash != nb.uniform_schema_hash
                || ob.content_hash != nb.content_hash
            {
                plan.push(alloc, (nb.shader_id, Some(old_idx), Some(new_idx)));
            } else {
                unchanged_shaders = unchanged_shaders.saturating_add(1);
            }
        } else {
            plan.push(alloc, (nb.shader_id, None, Some(new_idx)));
        }
    }

    for (old_idx, ob) in old_shaders.iter().enumerate() {
        if !new_shaders.iter().any(|n| n.shader_id == ob.shader_id) {
            plan.push(alloc, (ob.shader_id, Some(old_idx), None));
        }
    }

    plan.as_mut_slice().sort_unstable_by_key(|e| e.0);

    let mut shader_changes = UnmanagedVec::new();
    for &(shader_id, old_idx, new_idx) in plan.as_slice() {
        match (old_idx, new_idx) {
            (Some(oi), Some(ni)) => {
                let ob = &old_shaders[oi];
                let nb = &new_shaders[ni];
                let kind = if ob.uniform_schema_hash != nb.uniform_schema_hash {
                    let layout_change = diff_uniform_snapshots(
                        ob.uniform_schema_hash,
                        nb.uniform_schema_hash,
                        ob.uniform_layout.as_ref(),
                        nb.uniform_layout.as_ref(),
                        alloc,
                    );
                    ShaderChangeKind::UniformSchemaMismatch(layout_change)
                } else {
                    ShaderChangeKind::HotSwapLive
                };
                shader_changes.push(
                    alloc,
                    ShaderDeltaEntry {
                        shader_id,
                        stage: nb.stage,
                        target: nb.target,
                        old_content_hash: Some(ob.content_hash),
                        new_content_hash: Some(nb.content_hash),
                        new_index: Some(ni),
                        kind,
                    },
                );
            }
            (None, Some(ni)) => {
                let nb = &new_shaders[ni];
                shader_changes.push(
                    alloc,
                    ShaderDeltaEntry {
                        shader_id,
                        stage: nb.stage,
                        target: nb.target,
                        old_content_hash: None,
                        new_content_hash: Some(nb.content_hash),
                        new_index: Some(ni),
                        kind: ShaderChangeKind::Added,
                    },
                );
            }
            (Some(oi), None) => {
                let ob = &old_shaders[oi];
                shader_changes.push(
                    alloc,
                    ShaderDeltaEntry {
                        shader_id,
                        stage: ob.stage,
                        target: ob.target,
                        old_content_hash: Some(ob.content_hash),
                        new_content_hash: None,
                        new_index: None,
                        kind: ShaderChangeKind::Removed,
                    },
                );
            }
            (None, None) => {}
        }
    }
    plan.free(alloc);

    let mut const_changes = UnmanagedVec::new();
    let mut unchanged_consts = 0u32;

    for (new_idx, nc) in new_consts.iter().enumerate() {
        if let Some(oc) = old_consts.iter().find(|o| o.const_id == nc.const_id) {
            if oc.content_hash == nc.content_hash && oc.schema_hash == nc.schema_hash {
                unchanged_consts = unchanged_consts.saturating_add(1);
            } else {
                const_changes.push(
                    alloc,
                    ConstTableDeltaEntry {
                        const_id: nc.const_id,
                        old_content_hash: Some(oc.content_hash),
                        new_content_hash: Some(nc.content_hash),
                        new_index: Some(new_idx),
                        schema_compatible: oc.schema_hash == nc.schema_hash,
                    },
                );
            }
        } else {
            const_changes.push(
                alloc,
                ConstTableDeltaEntry {
                    const_id: nc.const_id,
                    old_content_hash: None,
                    new_content_hash: Some(nc.content_hash),
                    new_index: Some(new_idx),
                    schema_compatible: true,
                },
            );
        }
    }

    for oc in old_consts {
        if !new_consts.iter().any(|n| n.const_id == oc.const_id) {
            const_changes.push(
                alloc,
                ConstTableDeltaEntry {
                    const_id: oc.const_id,
                    old_content_hash: Some(oc.content_hash),
                    new_content_hash: None,
                    new_index: None,
                    schema_compatible: false,
                },
            );
        }
    }

    const_changes.as_mut_slice().sort_unstable_by_key(|e| e.const_id);

    ShaderDelta { unchanged_shaders, unchanged_consts, shader_changes, const_changes }
}

#[cfg(test)]
mod tests {
    use core::alloc::Allocator;

    use crate::{GpuSafetyPolicy, PtxTarget, verify_module};
    use blaze_air::gpu::{
        AddrSpace, AirGpuModule, AirGpuTy, BinaryOp, EffectMask, NodeKind, NumericPolicy,
        RegionKind, ScalarTy, Uniformity,
    };
    use blaze_own::{
        BrandedAlloc,
        testing::{Counting, TestHeap},
        with_brand,
    };

    use super::{
        ComptimeConstBlob, ShaderBlobOpts, ShaderChangeKind, ShaderStage, ShaderTarget,
        UniformFieldDiffKind, UniformFieldSpec, UniformLayoutSpec, compile_shader_blob,
        diff_shader_and_const_blobs, diff_shader_blobs, hash_uniform_layout,
    };

    fn make_compute_shader<'id, A: Allocator>(
        add_const: i32,
        alloc: &BrandedAlloc<'id, A>,
    ) -> AirGpuModule<'id> {
        let mut m = AirGpuModule::new();
        let root = m.create_region(
            alloc,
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
            alloc,
            NodeKind::GpuThreadId { axis: 0 },
            EffectMask::PURE,
            Uniformity::Divergent,
            NumericPolicy::STRICT,
            &[(AirGpuTy::U32, Uniformity::Divergent, EffectMask::PURE)],
        );
        let idx0 = m.push_node(
            alloc,
            NodeKind::ConstU32(0),
            EffectMask::PURE,
            Uniformity::Uniform,
            NumericPolicy::STRICT,
            &[(AirGpuTy::U32, Uniformity::Uniform, EffectMask::PURE)],
        );
        let u_ld = m.push_node(
            alloc,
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
            alloc,
            NodeKind::ConstI32(add_const),
            EffectMask::PURE,
            Uniformity::Uniform,
            NumericPolicy::STRICT,
            &[(AirGpuTy::I32, Uniformity::Uniform, EffectMask::PURE)],
        );
        let sum = m.push_node(
            alloc,
            NodeKind::Binary { op: BinaryOp::Add, lhs: u_val, rhs: m.node_outputs(k)[0] },
            EffectMask::PURE,
            Uniformity::Uniform,
            NumericPolicy::STRICT,
            &[(AirGpuTy::I32, Uniformity::Uniform, EffectMask::PURE)],
        );
        let st = m.push_node(
            alloc,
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
        m.seal_region(alloc, root, &[gid, idx0, u_ld, k, sum, st], &[s2]);
        m.push_func(alloc, "compute_main", root, true, [64, 1, 1]);
        m
    }

    #[test]
    fn shader_edit_produces_minimal_deterministic_delta_and_checks_uniform_schema_zero_leak() {
        let counting = Counting::new(TestHeap);

        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);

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

            let m_unchanged = make_compute_shader(10, &alloc);
            let m_edited_v1 = make_compute_shader(20, &alloc);
            let m_edited_v2 = make_compute_shader(99, &alloc);

            let v_unchanged = verify_module(&m_unchanged, &alloc)
                .unwrap_or_else(|e| panic!("verify m_unchanged: {}", e.describe()));
            let v_edited_v1 = verify_module(&m_edited_v1, &alloc)
                .unwrap_or_else(|e| panic!("verify m_edited_v1: {}", e.describe()));
            let v_edited_v2 = verify_module(&m_edited_v2, &alloc)
                .unwrap_or_else(|e| panic!("verify m_edited_v2: {}", e.describe()));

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
                &alloc,
            )
            .unwrap();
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
                &alloc,
            )
            .unwrap();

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
                &alloc,
            )
            .unwrap();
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
                &alloc,
            )
            .unwrap();

            let lut_old =
                ComptimeConstBlob::from_bytes("scene::BRDF_LUT", 0xABCD, &[1, 2, 3, 4], &alloc);
            let lut_new =
                ComptimeConstBlob::from_bytes("scene::BRDF_LUT", 0xABCD, &[1, 2, 9, 4], &alloc);

            let mut old_blobs = blaze_own::UnmanagedVec::new();
            old_blobs.push(&alloc, b_wgsl_old);
            old_blobs.push(&alloc, b_msl_old);
            let mut new_compat_blobs = blaze_own::UnmanagedVec::new();
            new_compat_blobs.push(&alloc, b_msl_new_compat);
            new_compat_blobs.push(&alloc, b_wgsl_new); // reversed order tests determinism

            let delta = diff_shader_and_const_blobs(
                old_blobs.as_slice(),
                new_compat_blobs.as_slice(),
                core::slice::from_ref(&lut_old),
                core::slice::from_ref(&lut_new),
                &alloc,
            );
            assert_eq!(delta.unchanged_shaders, 1, "unchanged WGSL shader must not be re-uploaded");
            assert_eq!(delta.shader_changes.len(), 1, "only edited MSL shader should be in delta");
            assert!(delta.all_live_hot_swappable());
            let entry = &delta.shader_changes.as_slice()[0];
            assert_eq!(entry.stage, ShaderStage::Compute);
            assert_eq!(entry.target, ShaderTarget::Msl);
            assert!(matches!(entry.kind, ShaderChangeKind::HotSwapLive));
            assert_eq!(delta.const_changes.len(), 1);
            assert!(delta.const_changes.as_slice()[0].schema_compatible);
            delta.free(&alloc);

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
                &alloc,
            )
            .unwrap();

            let incompat_delta = diff_shader_blobs(
                &old_blobs.as_slice()[1..2],
                core::slice::from_ref(&b_msl_new_incompat),
                &alloc,
            );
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
            incompat_delta.free(&alloc);

            // Free all branded allocations cleanly.
            while let Some(b) = old_blobs.pop() {
                b.free(&alloc);
            }
            old_blobs.free(&alloc);
            while let Some(b) = new_compat_blobs.pop() {
                b.free(&alloc);
            }
            new_compat_blobs.free(&alloc);
            b_msl_new_incompat.free(&alloc);
            lut_old.free(&alloc);
            lut_new.free(&alloc);
            m_unchanged.free(&alloc);
            m_edited_v1.free(&alloc);
            m_edited_v2.free(&alloc);
        });

        counting.assert_empty();
    }
}
