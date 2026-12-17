//! Deterministic function ABI signature hashing (`FnSigHash`) for safe hot-reloading.
//!
//! Computes a machine-independent, span-independent, body-independent 128-bit BLAKE3 signature
//! fingerprint under [`HOT_SIG_DOMAIN`] (`"blaze hot fn sig 1"`) from either:
//!
//! 1. A verified lowered LIR function ([`fn_sig_hash_from_lir`] / [`fn_sig_hash_from_view`]) —
//!    hashing ONLY its pointer width, calling convention, ABI-relevant function attributes
//!    (`NORETURN`, `NOUNWIND`, `NAKED`, `GPU_CONVERGENT`), variadic flag, lowered parameters
//!    (including recursive compound member shapes and `byval`/`sret`/pointer ABI facts), and
//!    lowered returns; explicitly ignoring body instructions, blocks, stack slots, spans, data
//!    rows, and non-ABI optimization hints (`COLD`, `INLINE`, `OPT_SIZE`, `OPT_NONE`).
//! 2. A high-level typed ABI descriptor ([`fn_sig_hash_typed`] / [`fn_sig_hash_from_ptys`]) —
//!    hashing calling convention, explicit parameter types & layouts (`size`, `align`, `Pass`),
//!    return type & layout, effect/ABI flags (`is_unsafe`, `is_variadic`, `track_caller`,
//!    `nounwind`, `diverges`), and canonicalized `using` implicit context parameters (order
//!    invariant, matching `blaze-ty::context_ty::ContextClause`).
//!
//! # Key Hot-Reload Invariant
//!
//! - Editing a function's *body* (instructions, branches, locals, spans, file paths, or inline
//!   hints) keeps [`FnSigHash`] **bit-for-bit identical**, permitting `O(1)` hot-swap in the
//!   slot launcher (`old_sig_hash == new_sig_hash`).
//! - Changing any parameter type/layout, return type/layout, calling convention, ABI flag, or
//!   `using` context parameter changes [`FnSigHash`] deterministically, guaranteeing the
//!   hot-patcher refuses ABI-breaking swaps loudly (Rule 3).

#![blaze::sans_io]
#![forbid(unsafe_code)]

use core::fmt;

use blaze_ids::Hasher;
use blaze_lir::{
    Ty as LirTy, Verified, View,
    func::{Conv, Ext, FnAttrs, ParamFactsRec, ParamKind, ParamRec, SigId, SigRec},
    ty::Form,
};
use blaze_own::{Alloc, AllocFailure, cap::Vec};
use blaze_typeck::{Mutbl, PNode, PTy, PTys};

use crate::abi::Pass;
use crate::guarded::scratch;
use crate::schema_hash::{SchemaFacts, SchemaHashError, hash_type_schema, u64_len};

/// BLAKE3 derive-key domain for deterministic hot-reload function signature hashes
/// (single source of truth from `blaze_format_core::FN_SIG_DOMAIN`).
pub use blaze_format_core::FN_SIG_DOMAIN as HOT_SIG_DOMAIN;

/// BLAKE3 derive-key domain for ABI-level type hashing (covers references, raw pointers, and fn
/// pointers in addition to persistable types from `schema_hash`).
pub const HOT_ABI_TY_DOMAIN: &str = "blaze hot abi ty 1";

/// Maximum compound-type expansion steps allowed when hashing a LIR signature (Rule 18).
pub const MAX_SIG_WALK: usize = 2048;

/// Maximum number of `using` implicit context parameters permitted in one signature (Rule 18,
/// matching `blaze_ty::context_ty::MAX_CONTEXT_PARAMS`).
pub const MAX_USING_PARAMS: usize = 64;

/// ABI-significant bits of [`FnAttrs`] that affect the call boundary or unwind tables.
///
/// Optimization hints (`COLD`, `INLINE`, `OPT_SIZE`, `OPT_NONE`) are intentionally excluded so
/// tuning optimization attributes does not falsely reject a hot-swap.
pub const ABI_SIGNIFICANT_FN_ATTRS: u32 =
    FnAttrs::NORETURN | FnAttrs::NOUNWIND | FnAttrs::NAKED | FnAttrs::GPU_CONVERGENT;

/// Deterministic 128-bit ABI signature fingerprint of a compiled function.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
#[repr(transparent)]
pub struct FnSigHash(pub u128);

impl FnSigHash {
    /// Construct from a raw `u128`.
    #[inline]
    pub const fn from_u128(raw: u128) -> Self {
        Self(raw)
    }

    /// Return the underlying `u128`.
    #[inline]
    pub const fn as_u128(self) -> u128 {
        self.0
    }

    /// Encode as 16 little-endian bytes.
    #[inline]
    pub const fn to_le_bytes(self) -> [u8; 16] {
        self.0.to_le_bytes()
    }

    /// Decode from 16 little-endian bytes.
    #[inline]
    pub const fn from_le_bytes(bytes: [u8; 16]) -> Self {
        Self(u128::from_le_bytes(bytes))
    }

    /// Derive a 128-bit [`FnSigHash`] from the low 16 bytes of a 32-byte BLAKE3 digest.
    #[inline]
    pub const fn from_digest(digest: [u8; 32]) -> Self {
        Self(crate::hot_schema::digest_to_u128(digest))
    }
}

impl fmt::Debug for FnSigHash {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "FnSigHash({:#034x})", self.0)
    }
}

impl fmt::Display for FnSigHash {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:032x}", self.0)
    }
}

/// Calling convention component of a high-level function signature.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum CallingConv {
    Rust = 0,
    C = 1,
    SysV64 = 2,
    Win64 = 3,
    Aapcs = 4,
    PreserveMost = 5,
    BlazeResult = 6,
    GpuVertex = 7,
    GpuFragment = 8,
    GpuKernel = 9,
    GpuDevice = 10,
}

impl From<Conv> for CallingConv {
    #[inline]
    fn from(conv: Conv) -> Self {
        match conv {
            Conv::C => CallingConv::C,
            Conv::SysV64 => CallingConv::SysV64,
            Conv::Win64 => CallingConv::Win64,
            Conv::Aapcs => CallingConv::Aapcs,
            Conv::PreserveMost => CallingConv::PreserveMost,
            Conv::BlazeResult => CallingConv::BlazeResult,
            Conv::GpuVertex => CallingConv::GpuVertex,
            Conv::GpuFragment => CallingConv::GpuFragment,
            Conv::GpuKernel => CallingConv::GpuKernel,
            Conv::GpuDevice => CallingConv::GpuDevice,
        }
    }
}

/// ABI pass classification for a typed parameter or return value.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ParamAbiClass {
    Ignore,
    Scalar { ty: LirTy, ext: Ext, agg: bool },
    Wide { metadata: LirTy },
    Ref,
    Memory { size: u32, align: u8 },
    Words { size: u32 },
    Hfa { ty: LirTy, count: u8 },
}

impl From<Pass> for ParamAbiClass {
    #[inline]
    fn from(pass: Pass) -> Self {
        match pass {
            Pass::Ignore => ParamAbiClass::Ignore,
            Pass::Scalar { ty, ext, agg } => ParamAbiClass::Scalar { ty, ext, agg },
            Pass::Wide { metadata } => ParamAbiClass::Wide { metadata },
            Pass::Ref => ParamAbiClass::Ref,
            Pass::Memory { size, align } => ParamAbiClass::Memory { size, align },
            Pass::Words { size } => ParamAbiClass::Words { size },
            Pass::Hfa { ty, count } => ParamAbiClass::Hfa { ty, count },
        }
    }
}

/// Mutability of a `using` lexical context parameter.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum ContextAbiMut {
    Shared = 0,
    Exclusive = 1,
}

impl From<Mutbl> for ContextAbiMut {
    #[inline]
    fn from(m: Mutbl) -> Self {
        match m {
            Mutbl::Not => ContextAbiMut::Shared,
            Mutbl::Mut => ContextAbiMut::Exclusive,
        }
    }
}

/// ABI-significant function-level flags.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct FnAbiFlags {
    pub is_unsafe: bool,
    pub is_variadic: bool,
    pub track_caller: bool,
    pub nounwind: bool,
    pub diverges: bool,
    pub naked: bool,
    pub gpu_convergent: bool,
}

impl FnAbiFlags {
    /// Project the caller-location capability into the existing typed ABI hash flags.
    pub fn with_using_caps(mut self, caps: crate::UsingCapList) -> Self {
        self.track_caller = caps.tracks_caller();
        self
    }

    #[inline]
    fn to_bits(self) -> u8 {
        u8::from(self.is_unsafe)
            | (u8::from(self.is_variadic) << 1)
            | (u8::from(self.track_caller) << 2)
            | (u8::from(self.nounwind) << 3)
            | (u8::from(self.diverges) << 4)
            | (u8::from(self.naked) << 5)
            | (u8::from(self.gpu_convergent) << 6)
    }
}

/// One explicit parameter or return value in a high-level typed ABI descriptor.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct TypedParamAbi {
    /// Deterministic structural type digest (from [`hash_abi_type`] or [`hash_type_schema`]).
    pub type_hash: [u8; 32],
    /// Layout size in bytes.
    pub size: u64,
    /// Layout alignment in bytes.
    pub align: u64,
    /// Lowered ABI pass class.
    pub pass: ParamAbiClass,
}

/// One implicit `using` capability/context parameter in a function's ABI.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct UsingParamAbi {
    /// Deterministic structural type digest of the context capability type.
    pub type_hash: [u8; 32],
    /// Shared vs exclusive (`&mut`) context access.
    pub mutability: ContextAbiMut,
    /// Whether the context handle is lexically non-escaping.
    pub non_escaping: bool,
    /// Lowered layout size in bytes.
    pub size: u64,
    /// Lowered layout alignment in bytes.
    pub align: u64,
    /// Lowered ABI pass class (typically pointer/register).
    pub pass: ParamAbiClass,
}

/// Complete high-level typed function ABI descriptor for [`fn_sig_hash_typed`].
#[derive(Clone, Copy, Debug)]
pub struct FnSigDesc<'a> {
    pub ptr_bits: u32,
    pub conv: CallingConv,
    pub flags: FnAbiFlags,
    pub params: &'a [TypedParamAbi],
    pub ret: TypedParamAbi,
    /// Implicit `using` parameters (hashed in canonical sorted order so source ordering of
    /// `using` clauses never alters [`FnSigHash`]).
    pub using_params: &'a [UsingParamAbi],
}

/// Typed refusal returned by signature hashing when an input is malformed or exceeds bounds.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HotSigError {
    /// Lowered LIR function carried an unrecognized calling convention byte.
    UnknownConv { raw: u8 },
    /// Lowered LIR signature index was out of range for `view.sigs`.
    MissingSig { sig: u32 },
    /// Iterative compound-type or type-tree walk exceeded its step bound (Rule 18).
    WalkLimitExceeded { limit: usize },
    /// A `using` clause had more than [`MAX_USING_PARAMS`] entries (Rule 18).
    TooManyUsingParams { count: usize, limit: usize },
    /// A `using` clause contained two parameters with the same canonical `type_hash`.
    DuplicateUsingParam,
    /// Allocator refused a scratch buffer.
    Alloc(AllocFailure),
    /// Underlying structural type hashing failed.
    Schema(SchemaHashError),
    /// Caller-supplied layout lookup failed.
    LayoutFailed { what: &'static str },
}

impl fmt::Display for HotSigError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            HotSigError::UnknownConv { raw } => {
                write!(f, "hot fn sig hash: unrecognized LIR calling convention byte {raw}")
            }
            HotSigError::MissingSig { sig } => {
                write!(f, "hot fn sig hash: LIR signature row s{sig} out of range")
            }
            HotSigError::WalkLimitExceeded { limit } => {
                write!(f, "hot fn sig hash: signature walk exceeded limit of {limit} steps")
            }
            HotSigError::TooManyUsingParams { count, limit } => {
                write!(f, "hot fn sig hash: {count} `using` parameters exceeds limit of {limit}")
            }
            HotSigError::DuplicateUsingParam => {
                f.write_str("hot fn sig hash: duplicate `using` parameter type in signature")
            }
            HotSigError::Alloc(err) => write!(f, "hot fn sig hash: scratch allocation: {err}"),
            HotSigError::Schema(err) => write!(f, "hot fn sig hash: {err}"),
            HotSigError::LayoutFailed { what } => {
                write!(f, "hot fn sig hash: layout lookup failed ({what})")
            }
        }
    }
}

impl core::error::Error for HotSigError {}

impl From<SchemaHashError> for HotSigError {
    #[inline]
    fn from(err: SchemaHashError) -> Self {
        HotSigError::Schema(err)
    }
}

/// Result of an `O(1)` hot-swap ABI compatibility comparison.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HotSwapDecision {
    /// Old and new compiled bodies have identical ABI signatures; code slot may be swapped live.
    Compatible,
    /// ABI signature changed; hot-patcher MUST refuse live swap (Rule 3).
    AbiMismatch { old: FnSigHash, new: FnSigHash },
}

impl HotSwapDecision {
    /// Returns `true` iff the two signatures are ABI-compatible.
    #[inline]
    pub const fn is_compatible(self) -> bool {
        matches!(self, HotSwapDecision::Compatible)
    }
}

/// `O(1)` hot-swap compatibility check between an existing and newly compiled function's
/// [`FnSigHash`].
#[inline]
pub const fn check_hot_swap(old: FnSigHash, new: FnSigHash) -> HotSwapDecision {
    if old.0 == new.0 {
        HotSwapDecision::Compatible
    } else {
        HotSwapDecision::AbiMismatch { old, new }
    }
}

// Stable wire tags for signature streams.
const STREAM_LIR_SIG: &[u8] = b"lir_sig_v1";
const STREAM_TYPED_SIG: &[u8] = b"typed_sig_v1";

const LIR_TY_SCALAR: u8 = 0x01;
const LIR_TY_COMPOUND: u8 = 0x02;

const PASS_IGNORE: u8 = 0x00;
const PASS_SCALAR: u8 = 0x01;
const PASS_WIDE: u8 = 0x02;
const PASS_REF: u8 = 0x03;
const PASS_MEMORY: u8 = 0x04;
const PASS_WORDS: u8 = 0x05;
const PASS_HFA: u8 = 0x06;

const ABI_TY_SCHEMA: u8 = 0x01;
const ABI_TY_REF: u8 = 0x02;
const ABI_TY_OUT_REF: u8 = 0x03;
const ABI_TY_PTR: u8 = 0x04;
const ABI_TY_FN_PTR: u8 = 0x05;
const ABI_TY_TUPLE: u8 = 0x06;
const ABI_TY_ARRAY: u8 = 0x07;
const ABI_TY_SLICE: u8 = 0x08;
const ABI_TY_FN_DEF: u8 = 0x09;
const ABI_TY_FOREIGN: u8 = 0x0A;

/// Computes the deterministic [`FnSigHash`] of a verified LIR function.
///
/// Only the function's lowered ABI header, calling convention, ABI-significant attributes,
/// parameters (including recursive compound shapes and ABI facts), and return types are hashed.
/// Body instructions, CFG blocks, stack slots, data constants, spans, and optimization hints are
/// never touched, so editing a function's body preserves [`FnSigHash`] identically.
pub fn fn_sig_hash_from_lir(func: Verified<'_>) -> Result<FnSigHash, HotSigError> {
    fn_sig_hash_from_view(func.view())
}

/// Computes the deterministic [`FnSigHash`] directly from a LIR [`View`].
pub fn fn_sig_hash_from_view(view: View<'_>) -> Result<FnSigHash, HotSigError> {
    let sig_idx = usize::try_from(view.head.sig)
        .map_err(|_| HotSigError::MissingSig { sig: view.head.sig })?;
    let row = view.sigs.get(sig_idx).ok_or(HotSigError::MissingSig { sig: view.head.sig })?;
    Conv::from_byte(row.conv).ok_or(HotSigError::UnknownConv { raw: row.conv })?;
    let sig = view.try_sig(SigId(view.head.sig)).ok_or(HotSigError::LayoutFailed {
        what: "invalid LIR signature flags, padding or parameter span",
    })?;
    let abi_attrs = view.head.attrs & ABI_SIGNIFICANT_FN_ATTRS;
    let variadic = (sig.bits & SigRec::VARIADIC) != 0;

    let mut h = Hasher::new(HOT_SIG_DOMAIN);
    h.part(STREAM_LIR_SIG);
    h.update(&view.head.ptr_bits.to_le_bytes());
    h.update(&[row.conv, u8::from(variadic)]);
    h.update(&abi_attrs.to_le_bytes());

    let mut steps = 0usize;
    h.update(&u64_len(sig.params.len())?.to_le_bytes());
    for param in sig.params {
        hash_lir_param(&mut h, view, param, &mut steps)?;
    }

    h.update(&u64_len(sig.rets.len())?.to_le_bytes());
    for ret in sig.rets {
        hash_lir_param(&mut h, view, ret, &mut steps)?;
    }

    Ok(FnSigHash::from_digest(h.finish().0))
}

fn hash_lir_param(
    h: &mut Hasher,
    view: View<'_>,
    param: &ParamRec,
    steps: &mut usize,
) -> Result<(), HotSigError> {
    if Ext::from_byte(param.ext).is_none() || ParamKind::from_byte(param.kind).is_none() {
        return Err(HotSigError::LayoutFailed { what: "invalid LIR parameter extension or kind" });
    }
    hash_lir_ty_iterative(h, view, LirTy(param.ty), steps)?;
    h.update(&[param.ext, param.kind]);
    match view.facts(param) {
        None if param.facts != 0 => {
            return Err(HotSigError::LayoutFailed { what: "LIR parameter facts row out of range" });
        }
        None => {
            h.update(&[0]);
        }
        Some(facts) => {
            h.update(&[1]);
            // Hash ABI-relevant layout facts (`byval`/`sret` size/align, pointer ABI bits).
            let abi_fact_bits = facts.bits
                & (ParamFactsRec::NONNULL
                    | ParamFactsRec::NOALIAS
                    | ParamFactsRec::READONLY
                    | ParamFactsRec::NOUNDEF
                    | ParamFactsRec::WRITABLE);
            h.update(&facts.size.to_le_bytes());
            h.update(&[facts.align, abi_fact_bits]);
        }
    }
    Ok(())
}

/// Iteratively hashes a LIR [`LirTy`], expanding compound rows by structural member types (never
/// by table row index!) so two functions with different compound-table orderings produce the exact
/// same [`FnSigHash`].
fn hash_lir_ty_iterative(
    h: &mut Hasher,
    view: View<'_>,
    root: LirTy,
    steps: &mut usize,
) -> Result<(), HotSigError> {
    // Bounded fixed stack — avoids any heap allocation on the LIR hot path.
    let mut stack = [root; 64];
    let overflow = HotSigError::WalkLimitExceeded { limit: stack.len() };
    let mut sp = 1usize;

    while sp > 0 {
        sp -= 1;
        let ty = *stack.get(sp).ok_or(overflow)?;
        *steps = steps.saturating_add(1);
        if *steps > MAX_SIG_WALK {
            return Err(HotSigError::WalkLimitExceeded { limit: MAX_SIG_WALK });
        }
        if !ty.is_valid() {
            return Err(HotSigError::LayoutFailed { what: "invalid LIR type encoding" });
        }
        if ty.form() == Form::Compound {
            let members = view.try_members(ty).ok_or(HotSigError::LayoutFailed {
                what: "invalid LIR compound row or member span",
            })?;
            h.update(&[LIR_TY_COMPOUND]);
            h.update(&u64_len(members.len())?.to_le_bytes());
            let end = sp.checked_add(members.len()).ok_or(overflow)?;
            let slots = stack.get_mut(sp..end).ok_or(overflow)?;
            for (slot, &m) in slots.iter_mut().zip(members.iter().rev()) {
                *slot = LirTy(m);
            }
            sp = end;
        } else {
            // Non-compound LIR `Ty` is self-describing (scalar, vector lanes, address space).
            h.update(&[LIR_TY_SCALAR]);
            h.update(&ty.0.to_le_bytes());
        }
    }
    Ok(())
}

fn hash_pass(h: &mut Hasher, pass: ParamAbiClass) {
    match pass {
        ParamAbiClass::Ignore => {
            h.update(&[PASS_IGNORE]);
        }
        ParamAbiClass::Scalar { ty, ext, agg } => {
            h.update(&[PASS_SCALAR]);
            h.update(&ty.0.to_le_bytes());
            let extension = match ext {
                Ext::None => 0,
                Ext::Zext => 1,
                Ext::Sext => 2,
            };
            h.update(&[extension, u8::from(agg)]);
        }
        ParamAbiClass::Wide { metadata } => {
            h.update(&[PASS_WIDE]);
            h.update(&metadata.0.to_le_bytes());
        }
        ParamAbiClass::Ref => {
            h.update(&[PASS_REF]);
        }
        ParamAbiClass::Memory { size, align } => {
            h.update(&[PASS_MEMORY]);
            h.update(&size.to_le_bytes());
            h.update(&[align]);
        }
        ParamAbiClass::Words { size } => {
            h.update(&[PASS_WORDS]);
            h.update(&size.to_le_bytes());
        }
        ParamAbiClass::Hfa { ty, count } => {
            h.update(&[PASS_HFA]);
            h.update(&ty.0.to_le_bytes());
            h.update(&[count]);
        }
    }
}

/// Computes the deterministic [`FnSigHash`] from a high-level typed ABI descriptor (including
/// canonicalized `using` implicit context parameters).
///
/// `using_params` are sorted canonically by `(type_hash, mutability, non_escaping)` before hashing
/// so `using cx: &Cx, alloc: Alloc` and `using alloc: Alloc, cx: &Cx` produce bit-identical
/// hashes; duplicate `using` parameter types are refused loudly with
/// [`HotSigError::DuplicateUsingParam`].
pub fn fn_sig_hash_typed(
    desc: &FnSigDesc<'_>,
    alloc: Alloc<'_>,
) -> Result<FnSigHash, HotSigError> {
    if desc.using_params.len() > MAX_USING_PARAMS {
        return Err(HotSigError::TooManyUsingParams {
            count: desc.using_params.len(),
            limit: MAX_USING_PARAMS,
        });
    }

    let mut using_sorted = with alloc = alloc {
        scratch(Vec::try_from_slice(desc.using_params).map_err(HotSigError::Alloc)?, alloc)
    };
    using_sorted.as_mut_slice().sort_unstable_by(|a, b| {
        a.type_hash
            .cmp(&b.type_hash)
            .then_with(|| a.mutability.cmp(&b.mutability))
            .then_with(|| a.non_escaping.cmp(&b.non_escaping))
    });
    for pair in using_sorted.as_slice().windows(2) {
        if matches!(pair, [a, b] if a.type_hash == b.type_hash) {
            return Err(HotSigError::DuplicateUsingParam);
        }
    }

    let mut h = Hasher::new(HOT_SIG_DOMAIN);
    h.part(STREAM_TYPED_SIG);
    h.update(&desc.ptr_bits.to_le_bytes());
    // The typed stream reserves zero for Rust, unlike the LIR stream.
    let conv = match desc.conv {
        CallingConv::Rust => 0,
        CallingConv::C => 1,
        CallingConv::SysV64 => 2,
        CallingConv::Win64 => 3,
        CallingConv::Aapcs => 4,
        CallingConv::PreserveMost => 5,
        CallingConv::BlazeResult => 6,
        CallingConv::GpuVertex => 7,
        CallingConv::GpuFragment => 8,
        CallingConv::GpuKernel => 9,
        CallingConv::GpuDevice => 10,
    };
    h.update(&[conv, desc.flags.to_bits()]);

    h.update(&u64_len(desc.params.len())?.to_le_bytes());
    for p in desc.params {
        h.update(&p.type_hash);
        h.update(&p.size.to_le_bytes());
        h.update(&p.align.to_le_bytes());
        hash_pass(&mut h, p.pass);
    }

    h.update(&desc.ret.type_hash);
    h.update(&desc.ret.size.to_le_bytes());
    h.update(&desc.ret.align.to_le_bytes());
    hash_pass(&mut h, desc.ret.pass);

    h.update(&u64_len(using_sorted.len())?.to_le_bytes());
    for u in using_sorted.as_slice() {
        h.update(&u.type_hash);
        let mutability = match u.mutability {
            ContextAbiMut::Shared => 0,
            ContextAbiMut::Exclusive => 1,
        };
        h.update(&[mutability, u8::from(u.non_escaping)]);
        h.update(&u.size.to_le_bytes());
        h.update(&u.align.to_le_bytes());
        hash_pass(&mut h, u.pass);
    }

    Ok(FnSigHash::from_digest(h.finish().0))
}

/// Computes a deterministic 32-byte structural ABI hash for any ground [`PTy`], including ABI-only
/// reference/pointer/fn-pointer types (`&T`, `&mut T`, `*const T`, `*mut T`, `fn(..) -> R`) that
/// cannot appear in persisted data records, delegating all persistable types directly to
/// [`hash_type_schema`] (Rule 30: one canonical schema hash).
pub fn hash_abi_type<F: SchemaFacts>(
    facts: &F,
    tys: PTys<'_>,
    root: PTy,
    alloc: Alloc<'_>,
) -> Result<[u8; 32], HotSigError> {
    with alloc = alloc {
        hash_abi_type_inner(facts, tys, root)
    }
}

fn hash_abi_type_inner<F: SchemaFacts>(
    facts: &F,
    tys: PTys<'_>,
    root: PTy,
) -> Result<[u8; 32], HotSigError> using alloc: Alloc<'_> {
    let mut h = Hasher::new(HOT_ABI_TY_DOMAIN);
    let mut work = scratch(Vec::new(), alloc);
    work.try_push(root).map_err(|err| HotSigError::Alloc(err.why))?;
    let mut steps = 0usize;

    while let Some(ty) = work.pop() {
        steps = steps.saturating_add(1);
        if steps > MAX_SIG_WALK {
            return Err(HotSigError::WalkLimitExceeded { limit: MAX_SIG_WALK });
        }
        let node = tys.get(ty).copied().ok_or(SchemaHashError::FactsFailed {
            what: "type handle past type table",
        })?;
        let remaining = MAX_SIG_WALK.saturating_sub(steps + work.len());
        match node {
            PNode::Ref(mutbl, inner) => {
                h.update(&[ABI_TY_REF, mutbl_tag(mutbl)]);
                work.try_push(inner).map_err(|err| HotSigError::Alloc(err.why))?;
            }
            PNode::OutRef(inner) => {
                h.update(&[ABI_TY_OUT_REF]);
                work.try_push(inner).map_err(|err| HotSigError::Alloc(err.why))?;
            }
            PNode::Ptr(mutbl, inner) => {
                h.update(&[ABI_TY_PTR, mutbl_tag(mutbl)]);
                work.try_push(inner).map_err(|err| HotSigError::Alloc(err.why))?;
            }
            PNode::FnPtr(sig_list, header) => {
                let elems = tys.list(sig_list).map_err(|cause| SchemaHashError::TypeList {
                    cause,
                    what: "fn ptr signature list past type table",
                })?;
                h.update(&[ABI_TY_FN_PTR]);
                h.update(&header.bits().to_le_bytes());
                h.update(&u64_len(elems.len())?.to_le_bytes());
                if elems.len() > remaining {
                    return Err(HotSigError::WalkLimitExceeded { limit: MAX_SIG_WALK });
                }
                work.try_reserve(elems.len()).map_err(HotSigError::Alloc)?;
                for &e in elems.iter().rev() {
                    work.try_push(e).map_err(|err| HotSigError::Alloc(err.why))?;
                }
            }
            PNode::FnDef(item, args_list) => {
                let args = tys.list(args_list).map_err(|cause| SchemaHashError::TypeList {
                    cause,
                    what: "fn item generic argument list past type table",
                })?;
                h.update(&[ABI_TY_FN_DEF]);
                h.update(&item.0.to_le_bytes());
                h.update(&u64_len(args.len())?.to_le_bytes());
                if args.len() > remaining {
                    return Err(HotSigError::WalkLimitExceeded { limit: MAX_SIG_WALK });
                }
                work.try_reserve(args.len()).map_err(HotSigError::Alloc)?;
                for &a in args.iter().rev() {
                    work.try_push(a).map_err(|err| HotSigError::Alloc(err.why))?;
                }
            }
            PNode::Foreign(item) => {
                h.update(&[ABI_TY_FOREIGN]);
                h.update(&item.0.to_le_bytes());
            }
            PNode::Tuple(list) => {
                let elems = tys.list(list).map_err(|cause| SchemaHashError::TypeList {
                    cause,
                    what: "tuple element list past type table",
                })?;
                h.update(&[ABI_TY_TUPLE]);
                h.update(&u64_len(elems.len())?.to_le_bytes());
                if elems.len() > remaining {
                    return Err(HotSigError::WalkLimitExceeded { limit: MAX_SIG_WALK });
                }
                work.try_reserve(elems.len()).map_err(HotSigError::Alloc)?;
                for &e in elems.iter().rev() {
                    work.try_push(e).map_err(|err| HotSigError::Alloc(err.why))?;
                }
            }
            PNode::Array(elem, len) => {
                let n = facts.eval_const_len(len, tys)?;
                h.update(&[ABI_TY_ARRAY]);
                h.update(&n.to_le_bytes());
                work.try_push(elem).map_err(|err| HotSigError::Alloc(err.why))?;
            }
            PNode::Slice(elem) => {
                h.update(&[ABI_TY_SLICE]);
                work.try_push(elem).map_err(|err| HotSigError::Alloc(err.why))?;
            }
            // All persistable types (primitives, ADTs, records, unions, pattern types, const vals):
            // delegate straight to the one canonical structural schema hasher (Rule 30).
            PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..)
            | PNode::Str | PNode::Never | PNode::Record(..) | PNode::Union(..) | PNode::Pat(..)
            | PNode::Adt(..) | PNode::Future(..) | PNode::Coroutine { .. } | PNode::ExTrait(..)
            | PNode::ExProj { .. } | PNode::ExAuto(..) | PNode::Param(..) | PNode::Alias { .. }
            | PNode::Opaque(..) | PNode::Dynamic(..) | PNode::Closure { .. } | PNode::ConstValue { .. }
            | PNode::ConstParam(..) | PNode::Infer | PNode::Error => {
                let digest = hash_type_schema(facts, tys, ty, alloc)?;
                h.update(&[ABI_TY_SCHEMA]);
                h.update(&digest);
            }
        }
    }

    Ok(h.finish().0)
}

/// Computes [`FnSigHash`] directly from ground [`PTy`] parameters, return type, `using` context
/// parameters, and a layout/pass resolver.
#[expect(clippy::too_many_arguments, reason = "explicit sans-IO inputs without ambient state")]
pub fn fn_sig_hash_from_ptys<F: SchemaFacts>(
    facts: &F,
    tys: PTys<'_>,
    ptr_bits: u32,
    conv: CallingConv,
    flags: FnAbiFlags,
    params: &[PTy],
    ret: PTy,
    using_params: &[(PTy, ContextAbiMut, bool)],
    layout_of: &dyn Fn(PTy) -> Result<(u64, u64, ParamAbiClass), HotSigError>,
    alloc: Alloc<'_>,
) -> Result<FnSigHash, HotSigError> {
    let mut typed_params = with alloc = alloc {
        scratch(Vec::try_with_capacity(params.len()).map_err(HotSigError::Alloc)?, alloc)
    };
    for &p in params {
        let type_hash = hash_abi_type(facts, tys, p, alloc)?;
        let (size, align, pass) = layout_of(p)?;
        with alloc = alloc {
            typed_params
                .try_push(TypedParamAbi { type_hash, size, align, pass })
                .map_err(|err| HotSigError::Alloc(err.why))?;
        }
    }

    let ret_hash = hash_abi_type(facts, tys, ret, alloc)?;
    let (ret_size, ret_align, ret_pass) = layout_of(ret)?;
    let typed_ret = TypedParamAbi { type_hash: ret_hash, size: ret_size, align: ret_align, pass: ret_pass };

    let mut typed_using = with alloc = alloc {
        scratch(Vec::try_with_capacity(using_params.len()).map_err(HotSigError::Alloc)?, alloc)
    };
    for &(u_ty, mutability, non_escaping) in using_params {
        let type_hash = hash_abi_type(facts, tys, u_ty, alloc)?;
        let (size, align, pass) = layout_of(u_ty)?;
        with alloc = alloc {
            typed_using
                .try_push(UsingParamAbi { type_hash, mutability, non_escaping, size, align, pass })
                .map_err(|err| HotSigError::Alloc(err.why))?;
        }
    }

    let desc = FnSigDesc {
        ptr_bits,
        conv,
        flags,
        params: typed_params.as_slice(),
        ret: typed_ret,
        using_params: typed_using.as_slice(),
    };
    fn_sig_hash_typed(&desc, alloc)
}

#[inline]
const fn mutbl_tag(m: Mutbl) -> u8 {
    match m {
        Mutbl::Not => 0,
        Mutbl::Mut => 1,
    }
}

#[cfg(test)]
mod tests {
    use blaze_lir::{
        BlockKind, Builder, Flags, Func, Op, Ty as LirTy,
        builder::{Full, Param, Variadic},
        func::{Conv, Ext, FnAttrs, ParamKind, SlotKind},
        verify_in,
    };
    use blaze_own::testing::heap;
    use blaze_typeck::{AdtKind, CtorKind, IntTy, ItemKey, Mutbl, Name, PNode, PTy, PortableTys, UintTy};

    use super::{
        CallingConv, ContextAbiMut, FnAbiFlags, FnSigDesc, HotSigError, HotSwapDecision,
        ParamAbiClass, TypedParamAbi, UsingParamAbi, check_hot_swap, fn_sig_hash_from_lir,
        fn_sig_hash_from_ptys, fn_sig_hash_typed, hash_abi_type,
    };
    use crate::layout::ReprAttrs;
    use crate::schema_hash::{AdtSchemaInfo, FieldSchemaInfo, SchemaFacts, SchemaHashError, VariantSchemaInfo};

    struct EmptyFacts;
    impl SchemaFacts for EmptyFacts {
        fn adt_info(&self, _adt: ItemKey, _args: &[PTy]) -> Result<AdtSchemaInfo, SchemaHashError> {
            Ok(AdtSchemaInfo { kind: AdtKind::Struct, repr: ReprAttrs::RUST, variant_count: 1 })
        }
        fn item_path(&self, adt: ItemKey, out: &mut dyn FnMut(&str)) -> Result<(), SchemaHashError> {
            match adt.0 {
                0xA1 => out("app::Cx"),
                0xA2 => out("app::Alloc"),
                _ => out("app::Unknown"),
            }
            Ok(())
        }
        fn variant_info(&self, _adt: ItemKey, _args: &[PTy], _v: u32) -> Result<VariantSchemaInfo, SchemaHashError> {
            Ok(VariantSchemaInfo {
                name: Name(1),
                ctor: CtorKind::Braces,
                discriminant: None,
                field_count: 0,
            })
        }
        fn field_info(&self, _adt: ItemKey, _args: &[PTy], _v: u32, _f: u32) -> Result<FieldSchemaInfo, SchemaHashError> {
            Err(SchemaHashError::FactsFailed { what: "no fields" })
        }
    }

    fn build_fn_body_v1(alloc: blaze_own::Alloc<'_>, conv: Conv, attrs: FnAttrs) -> Func<blaze_own::Alloc<'_>> {
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(conv, Variadic::No, &[Param::of(LirTy::I32), Param::of(LirTy::I32)], &[Param::of(LirTy::I32)]);
        b.set_signature(sig);
        b.set_attrs(attrs);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let a = b.param(LirTy::I32);
        let c = b.param(LirTy::I32);
        let sum = b.binary(Op::Add, Flags::NONE, a, c);
        b.ret(&[sum]);
        match b.finish() {
            Ok(func) => func,
            Err(err) => panic!("finish v1: {err:?}"),
        }
    }

    fn build_fn_body_v2_edited(alloc: blaze_own::Alloc<'_>, conv: Conv, attrs: FnAttrs) -> Func<blaze_own::Alloc<'_>> {
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(conv, Variadic::No, &[Param::of(LirTy::I32), Param::of(LirTy::I32)], &[Param::of(LirTy::I32)]);
        b.set_signature(sig);
        b.set_attrs(attrs);
        let _slot = b.slot(16, 3, SlotKind::Named);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let a = b.param(LirTy::I32);
        let c = b.param(LirTy::I32);
        let k = b.iconst(LirTy::I32, 42);
        let prod = b.binary(Op::Mul, Flags::NONE, a, c);
        let out = b.binary(Op::Xor, Flags::NONE, prod, k);
        b.ret(&[out]);
        match b.finish() {
            Ok(func) => func,
            Err(err) => panic!("finish v2: {err:?}"),
        }
    }

    #[test]
    fn body_edits_and_opt_hints_preserve_fn_sig_hash_identically() {
        let h = heap();
        let a = h.alloc();

        let f1 = build_fn_body_v1(a, Conv::C, FnAttrs::default());
        let f2 = build_fn_body_v2_edited(
            a,
            Conv::C,
            FnAttrs(FnAttrs::COLD | FnAttrs::OPT_SIZE).with_inline(blaze_lir::func::Inline::Always),
        );

        let v1 = match verify_in(f1.view(), a) {
            Ok(value) => value,
            Err(err) => panic!("verify v1: {err:?}"),
        };
        let v2 = match verify_in(f2.view(), a) {
            Ok(value) => value,
            Err(err) => panic!("verify v2: {err:?}"),
        };

        let h1 = match fn_sig_hash_from_lir(v1) {
            Ok(value) => value,
            Err(err) => panic!("sig hash v1: {err:?}"),
        };
        let h2 = match fn_sig_hash_from_lir(v2) {
            Ok(value) => value,
            Err(err) => panic!("sig hash v2: {err:?}"),
        };
        assert_eq!(h1, h2, "editing body instructions, slots, and inline/cold hints must keep FnSigHash identical");
        assert_eq!(check_hot_swap(h1, h2), HotSwapDecision::Compatible);
    }

    #[test]
    fn param_return_conv_and_abi_attr_changes_mutate_fn_sig_hash() {
        let h = heap();
        let a = h.alloc();

        let sig_hash = |view: blaze_lir::View<'_>| {
            let verified = match verify_in(view, a) {
                Ok(verified) => verified,
                Err(err) => panic!("verify LIR: {err:?}"),
            };
            match fn_sig_hash_from_lir(verified) {
                Ok(hash) => hash,
                Err(err) => panic!("hash LIR signature: {err:?}"),
            }
        };
        let base = build_fn_body_v1(a, Conv::C, FnAttrs::default());
        let base_h = sig_hash(base.view());

        // 1. Different calling convention
        let sysv = build_fn_body_v1(a, Conv::SysV64, FnAttrs::default());
        let sysv_h = sig_hash(sysv.view());
        assert_ne!(base_h, sysv_h);
        assert!(matches!(check_hot_swap(base_h, sysv_h), HotSwapDecision::AbiMismatch { .. }));

        // 2. Different ABI-significant attribute (`NOUNWIND`)
        let nounwind = build_fn_body_v1(a, Conv::C, FnAttrs(FnAttrs::NOUNWIND));
        let nounwind_h = sig_hash(nounwind.view());
        assert_ne!(base_h, nounwind_h);

        // 3. Different parameter type (i32 -> i64)
        let mut b_param = Builder::<_, Full>::new_in(64, a);
        let sig = b_param.sig(Conv::C, Variadic::No, &[Param::of(LirTy::I64), Param::of(LirTy::I32)], &[Param::of(LirTy::I32)]);
        b_param.set_signature(sig);
        let entry = b_param.create_block(BlockKind::Normal);
        b_param.begin(entry);
        let _x = b_param.param(LirTy::I64);
        let y = b_param.param(LirTy::I32);
        b_param.ret(&[y]);
        let diff_param = match b_param.finish() {
            Ok(func) => func,
            Err(err) => panic!("finish diff_param fixture: {err:?}"),
        };
        let diff_param_h = sig_hash(diff_param.view());
        assert_ne!(base_h, diff_param_h);

        // 4. Different return type (i32 -> i64)
        let mut b_ret = Builder::<_, Full>::new_in(64, a);
        let sig = b_ret.sig(Conv::C, Variadic::No, &[Param::of(LirTy::I32), Param::of(LirTy::I32)], &[Param::of(LirTy::I64)]);
        b_ret.set_signature(sig);
        let entry = b_ret.create_block(BlockKind::Normal);
        b_ret.begin(entry);
        let _x = b_ret.param(LirTy::I32);
        let _y = b_ret.param(LirTy::I32);
        let zero = b_ret.iconst(LirTy::I64, 0);
        b_ret.ret(&[zero]);
        let diff_ret = match b_ret.finish() {
            Ok(func) => func,
            Err(err) => panic!("finish diff_ret fixture: {err:?}"),
        };
        let diff_ret_h = sig_hash(diff_ret.view());
        assert_ne!(base_h, diff_ret_h);

        // 5. Different extension mode (None -> Sext)
        let mut b_ext = Builder::<_, Full>::new_in(64, a);
        let p_sext = Param { ext: Ext::Sext, kind: ParamKind::Value, ..Param::of(LirTy::I32) };
        let sig = b_ext.sig(Conv::C, Variadic::No, &[p_sext, Param::of(LirTy::I32)], &[Param::of(LirTy::I32)]);
        b_ext.set_signature(sig);
        let entry = b_ext.create_block(BlockKind::Normal);
        b_ext.begin(entry);
        let x = b_ext.param(LirTy::I32);
        let _y = b_ext.param(LirTy::I32);
        b_ext.ret(&[x]);
        let diff_ext = match b_ext.finish() {
            Ok(func) => func,
            Err(err) => panic!("finish diff_ext fixture: {err:?}"),
        };
        let diff_ext_h = sig_hash(diff_ext.view());
        assert_ne!(base_h, diff_ext_h);
    }

    #[test]
    fn abi_tuple_reserves_budget_for_pending_siblings() {
        let h = heap();
        let a = h.alloc();
        let mut g = PortableTys::new_in(a);
        let Ok(ty) = g.intern(PNode::Bool) else {
            panic!("failed to intern ty");
        };
        let Ok(wide) = g.intern_list(&[ty; super::MAX_SIG_WALK - 1]) else {
            panic!("failed to intern wide");
        };
        let Ok(inner) = g.intern(PNode::Tuple(wide)) else {
            panic!("failed to intern inner");
        };
        assert!(hash_abi_type(&EmptyFacts, g.view(), inner, a).is_ok());
        // The sibling makes this branch too wide. Reject before visiting
        // even its first (deliberately unsupported) element.
        let Ok(error) = g.intern(PNode::Error) else {
            panic!("failed to intern error");
        };
        let Ok(oversized) = g.intern_list(&[error; super::MAX_SIG_WALK - 2]) else {
            panic!("failed to intern oversized");
        };
        let Ok(branch) = g.intern(PNode::Tuple(oversized)) else {
            panic!("failed to intern branch");
        };
        let Ok(pair) = g.intern_list(&[branch, ty]) else {
            panic!("failed to intern pair");
        };
        let Ok(outer) = g.intern(PNode::Tuple(pair)) else {
            panic!("failed to intern outer");
        };
        assert_eq!(
            hash_abi_type(&EmptyFacts, g.view(), outer, a),
            Err(HotSigError::WalkLimitExceeded { limit: super::MAX_SIG_WALK }),
        );
    }

    #[test]
    fn using_params_are_order_invariant_and_sensitive_to_type_or_mutability() {
        let h = heap();
        let a = h.alloc();
        let mut g = PortableTys::new_in(a);
        let Ok(u32_t) = g.intern(PNode::Uint(UintTy::U32)) else {
            panic!("failed to intern u32_t");
        };
        let Ok(i64_t) = g.intern(PNode::Int(IntTy::I64)) else {
            panic!("failed to intern i64_t");
        };
        let Ok(cx_adt) = g.intern(PNode::Adt(ItemKey(0xA1), blaze_typeck::List::EMPTY)) else {
            panic!("failed to intern cx_adt");
        };
        let Ok(alloc_adt) = g.intern(PNode::Adt(ItemKey(0xA2), blaze_typeck::List::EMPTY)) else {
            panic!("failed to intern alloc_adt");
        };
        let Ok(ref_cx) = g.intern(PNode::Ref(Mutbl::Not, cx_adt)) else {
            panic!("failed to intern ref_cx");
        };
        let Ok(ref_mut_cx) = g.intern(PNode::Ref(Mutbl::Mut, cx_adt)) else {
            panic!("failed to intern ref_mut_cx");
        };

        let layout = |ty: PTy| -> Result<(u64, u64, ParamAbiClass), HotSigError> {
            let sz = if ty == u32_t { 4 } else { 8 };
            let pass = if ty == u32_t {
                ParamAbiClass::Scalar { ty: LirTy::I32, ext: Ext::None, agg: false }
            } else {
                ParamAbiClass::Scalar { ty: LirTy::PTR, ext: Ext::None, agg: false }
            };
            Ok((sz, sz, pass))
        };

        let h_ab = match fn_sig_hash_from_ptys(
            &EmptyFacts,
            g.view(),
            64,
            CallingConv::Rust,
            FnAbiFlags::default(),
            &[u32_t],
            i64_t,
            &[(ref_cx, ContextAbiMut::Shared, true), (alloc_adt, ContextAbiMut::Shared, true)],
            &layout,
            a,
        ) {
            Ok(hash) => hash,
            Err(err) => panic!("hash signature h_ab: {err:?}"),
        };

        // Reversed `using` order must hash IDENTICALLY.
        let h_ba = match fn_sig_hash_from_ptys(
            &EmptyFacts,
            g.view(),
            64,
            CallingConv::Rust,
            FnAbiFlags::default(),
            &[u32_t],
            i64_t,
            &[(alloc_adt, ContextAbiMut::Shared, true), (ref_cx, ContextAbiMut::Shared, true)],
            &layout,
            a,
        ) {
            Ok(hash) => hash,
            Err(err) => panic!("hash signature h_ba: {err:?}"),
        };
        assert_eq!(h_ab, h_ba, "`using` clause order must be canonicalized");

        // Changing `&Cx` to `&mut Cx` (or mutability flag) MUST change FnSigHash.
        let h_mut = match fn_sig_hash_from_ptys(
            &EmptyFacts,
            g.view(),
            64,
            CallingConv::Rust,
            FnAbiFlags::default(),
            &[u32_t],
            i64_t,
            &[(ref_mut_cx, ContextAbiMut::Exclusive, true), (alloc_adt, ContextAbiMut::Shared, true)],
            &layout,
            a,
        ) {
            Ok(hash) => hash,
            Err(err) => panic!("hash signature h_mut: {err:?}"),
        };
        assert_ne!(h_ab, h_mut, "changing a `using` param from shared to &mut must change FnSigHash");

        // Dropping a `using` param MUST change FnSigHash.
        let h_none = match fn_sig_hash_from_ptys(
            &EmptyFacts,
            g.view(),
            64,
            CallingConv::Rust,
            FnAbiFlags::default(),
            &[u32_t],
            i64_t,
            &[],
            &layout,
            a,
        ) {
            Ok(hash) => hash,
            Err(err) => panic!("hash signature h_none: {err:?}"),
        };
        assert_ne!(h_ab, h_none, "removing a `using` param must change FnSigHash");

        // Duplicate `using` param type is refused loudly.
        let dup_hash = match hash_abi_type(&EmptyFacts, g.view(), alloc_adt, a) {
            Ok(hash) => hash,
            Err(err) => panic!("hash allocator type: {err:?}"),
        };
        let u = UsingParamAbi {
            type_hash: dup_hash,
            mutability: ContextAbiMut::Shared,
            non_escaping: true,
            size: 8,
            align: 8,
            pass: ParamAbiClass::Scalar { ty: LirTy::PTR, ext: Ext::None, agg: false },
        };
        let p = TypedParamAbi {
            type_hash: match hash_abi_type(&EmptyFacts, g.view(), u32_t, a) {
                Ok(hash) => hash,
                Err(err) => panic!("hash u32 type: {err:?}"),
            },
            size: 4,
            align: 4,
            pass: ParamAbiClass::Scalar { ty: LirTy::I32, ext: Ext::None, agg: false },
        };
        let result = fn_sig_hash_typed(
            &FnSigDesc {
                ptr_bits: 64,
                conv: CallingConv::Rust,
                flags: FnAbiFlags::default(),
                params: &[p],
                ret: p,
                using_params: &[u, u],
            },
            a,
        );
        assert_eq!(result, Err(HotSigError::DuplicateUsingParam));
        let _ = Op::Add; // keep lir import exercised
    }
}
