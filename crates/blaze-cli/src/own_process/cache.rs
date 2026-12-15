//! Optimized code and lowered IR cache.

use super::{
    Alloc, BUILT_LIR_CACHE_MAGIC, ByHash, CapVec, CasKey, Chosen, ContentId, Covariant, Driver, ExportLtoMachine,
    Frame, Front, Hasher, Isa, Lazy, Lent, LentError, LtoProducerId, Namespace, Needs, OptOverride, Os,
    ParentError, ReservedTag, Scratch, StoreAlloc, TierName, TierUpFront, VerifiedRecordBytes, export_machine,
    read_preverified, read_record, resolve_opt_values_in, run_parent, start_list,
};
use blaze_cas::plain::{ExtentError, ExtentFamily, ExtentSpec, SnapshotError};
use blaze_ids::extent::{ExtentRef, STORE_EXTENT_ALIGNMENT};

fn target_bytes(isa: Isa) -> [u8; 3] {
    let os = match isa.os {
        Os::MacOs => 1,
        Os::Linux => 2,
    };
    let arch = match isa.arch {
        blaze_emit::Arch::Arm64 => 1,
        blaze_emit::Arch::X86_64 => 2,
        blaze_emit::Arch::Nvptx64 => 3,
        blaze_emit::Arch::Amdgpu => 4,
    };
    [os, arch, u8::from(isa.lse)]
}

/// Secondary CAS pointer domain mapping `(symbol, base_code_key, producer, isa, features)` to a
/// persisted `BLZLIR03` record so warm `BZEX01` runs hit `BLZLIR03` in O(1) with zero front-end work.
const BLZLIR_BASE_PTR_DOMAIN: &str = "blaze-cli blzlir by base key 1";

/// Deterministic CAS pointer key from `(symbol, base_key, producer, isa, features)` to a
/// persisted `BLZLIR03` record (Rule 21: covers schema, producer, target ISA/features, symbol, and
/// full `-O0` base code key).
pub(super) fn blzlir_base_ptr_key(
    symbol: [u8; 32],
    base_key: [u8; 32],
    producer: LtoProducerId,
    isa: Isa,
    features: u64,
) -> CasKey {
    let os_byte = isa.os.tier().key_byte();
    let mut h = Hasher::new(BLZLIR_BASE_PTR_DOMAIN);
    h.part(&blaze_lir::persist::SCHEMA.0.0);
    h.part(&symbol);
    h.part(&base_key);
    h.part(producer.as_bytes());
    h.part(&target_bytes(isa));
    h.part(&features.to_le_bytes());
    CasKey(h.finish())
}

/// Looks up a persisted `BLZLIR03` payload in CAS via [`blzlir_base_ptr_key`] without touching
/// the front end or `BodyIds` (works on 100% warm `BZEX01` runs in O(1)).
pub(super) fn load_blzlir_by_base_key<'m, D: Driver>(
    lent: &'m Lent<D, StoreAlloc>,
    symbol: [u8; 32],
    base_key: [u8; 32],
    producer: LtoProducerId,
    isa: Isa,
    features: u64,
) -> Result<Option<(&'m [u8], CasKey, CasKey)>, LentError> {
    let ptr = blzlir_base_ptr_key(symbol, base_key, producer, isa, features);
    let Some(rec) = opt_target(lent, ptr)? else { return Ok(None) };
    Ok(cached_lir_bytes(lent, rec)?.map(|bytes| (bytes, ptr, rec)))
}

pub(super) fn cached_lir_bytes<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    record: CasKey,
) -> Result<Option<&[u8]>, LentError> {
    let Some(held) = lent.get(&record)? else { return Ok(None) };
    let tag = ReservedTag::Code.tag();
    if held.tag != tag {
        return Err(LentError::TargetTag { name: record, target: record, want: tag, found: held.tag });
    }
    Ok(Some(held.bytes))
}

#[derive(Clone, Copy)]
pub(super) enum LirProbe {
    Root([u8; 32]),
    Osr,
    Callee,
}

/// The record is always a root. A secondary lookup also needs its pointer retained.
pub(super) struct CachedLir<'m> {
    bytes: &'m [u8],
    record: CasKey,
    pointer: Option<CasKey>,
}

impl<'m> CachedLir<'m> {
    pub(super) fn probe<'r, 'a, F: Front, D: Driver>(
        lazy: &Lazy<'r, 'a, TierUpFront<'a, 'm, F, D>, Chosen<'r, 'a>>,
        lent: &'m Lent<D, StoreAlloc>,
        needs: &Needs<'a>,
        symbol: [u8; 32],
        source: LirProbe,
        isa: Isa,
        machine: ExportLtoMachine,
    ) -> Option<Self> {
        let front = lazy.image_sources().0;
        let lookup = || -> Result<Option<Self>, LentError> {
            if let Some(key) = front.blzlir_key(&symbol) {
                let record = CasKey(ContentId(key));
                if let Some(bytes) = cached_lir_bytes(lent, record)? {
                    return Ok(Some(Self { bytes, record, pointer: None }));
                }
            }
            let base = match source {
                LirProbe::Root(key) => key,
                LirProbe::Osr | LirProbe::Callee => {
                    let Some((_, key)) = needs.symbol_slot_key(&symbol) else { return Ok(None) };
                    key.0.0
                }
            };
            let producer = front.producer();
            if let Some((bytes, ptr, record)) =
                load_blzlir_by_base_key(lent, symbol, base, producer, isa, machine.features)?
            {
                return Ok(Some(Self { bytes, record, pointer: Some(ptr) }));
            }
            // Root and OSR can reuse an already-started walk without waking the front end.
            // Keep bounded callee scans independent of the walk.
            if matches!(source, LirProbe::Callee) {
                return Ok(None);
            }
            let Some(record) = lazy.cached_blzlir_key(symbol, base, producer, machine) else { return Ok(None) };
            Ok(cached_lir_bytes(lent, record)?.map(|bytes| Self { bytes, record, pointer: None }))
        };
        match lookup() {
            Ok(Some(hit)) if !hit.bytes.starts_with(BUILT_LIR_CACHE_MAGIC) => {
                front.opt_malformed.set(front.opt_malformed.get().saturating_add(1));
                None
            }
            Ok(hit) => hit,
            Err(why) => {
                front.defer_error(ParentError::OptStore(why));
                None
            }
        }
    }

    pub(super) fn retain(self, roots: &mut Covariant<'_, CapVec<CasKey>>) -> &'m [u8] {
        if let Some(pointer) = self.pointer {
            with alloc = roots.get().1 { roots.push(pointer); }
        }
        with alloc = roots.get().1 { roots.push(self.record); }
        self.bytes
    }
}

/// Documented `caches.md` code-record pointer domain (`=blaze-ladder code record key`), tagged
/// internally with [`OPT_CODE_TAG`] so opt tier-up records never collide with `-O0` entries.
const OPT_CODE_KEY_DOMAIN: &str = "blaze-ladder code record key 1";
/// Documented `caches.md` code-record payload domain (`=blaze-ladder code`), shared from `blaze-ladder`.
pub(super) const OPT_CODE_REC_DOMAIN: &str = blaze_ladder::place::CODE_DOMAIN;
/// Disambiguating tag inside [`opt_ptr_key`] so opt tier-up pointers stay disjoint from `-O0`
/// (wire/R2-CAS tag preserved for published std/bstd compatibility).
const OPT_CODE_TAG: &[u8] = b"sota-tier-up-v2";
/// Disambiguating tag inside [`opt_ptr_key_with_inlined`] for opt records that spliced one or
/// more cross-function `BLZLIR03` callees (wire/R2-CAS tag preserved for published std/bstd
/// compatibility; Rule 21: disjoint from non-inlined records and covers every inlined callee's
/// `(symbol, blzlir_digest)`).
const OPT_INLINED_CODE_TAG: &[u8] = b"sota-tier-up-v2-inlined";
/// CAS pointer domain mapping `(symbol, base_code_key, isa, features, producer)` to a tiny `BZSI` manifest
/// of `(callee_sym, callee_base_key, callee_blzlir_digest)` rows verified before serving an
/// inlined opt `CodeRecord` (wire/CAS domain preserved for published/cache compatibility; see
/// `docs/plan/design/caches.md`; Rule 21: guarantees zero stale inlined bodies after a callee edit).
const OPT_DEPS_PTR_DOMAIN: &str = "blaze-cli sota inlined deps ptr 1";
/// CAS payload domain for `BZSI` opt inline-dependency manifests (wire/CAS domain preserved for
/// published/cache compatibility; see `docs/plan/design/caches.md`).
pub(super) const OPT_DEPS_REC_DOMAIN: &str = "blaze-cli sota inlined deps rec 1";
/// Magic header for `BZSI` opt inline-dependency manifests.
pub(super) const OPT_INLINED_DEPS_MAGIC: [u8; 4] = *b"BZSI";
/// Explicit upper bound on inlined callee dependencies persisted per opt record (Rule 18).
const MAX_OPT_INLINED_DEPS: usize = 256;

/// Portable baseline [`ExportLtoMachine`] for `isa` (no M4-only extensions like SME/SME2/CSSC/SHA3)
/// so `TRUSTED_BUILDER` publishes `Namespace::PUBLIC` opt records usable on every machine of the
/// target OS/ISA without SIGILL, while developers still hit them via [`load_opt_cas_for_machine_with_deps`].
pub(crate) fn portable_opt_machine(isa: Isa) -> ExportLtoMachine {
    // This runs per symbol. Never query the host's optional CPU features here.
    let mut machine = blaze_emit::opt::portable_machine(isa);
    if isa.arch == blaze_emit::Arch::Arm64 {
        // The published ARM baseline predates SHA2 in the emitter's default set.
        machine.features &= !ExportLtoMachine::SHA2;
    }
    machine
}

pub(super) fn opt_machine(isa: Isa) -> ExportLtoMachine {
    if crate::store::TRUSTED_BUILDER { portable_opt_machine(isa) } else { export_machine(isa) }
}

/// A collected local target is a miss. A tag mismatch or storage failure is an error.
fn opt_target<D: Driver>(lent: &Lent<D, StoreAlloc>, ptr: CasKey) -> Result<Option<CasKey>, LentError> {
    match lent.pointed(ReservedTag::Code.tag(), &ptr) {
        Err(LentError::TargetGone { .. }) => Ok(None),
        result => result,
    }
}

enum OptPointer {
    Code,
    InlinedCode,
    Dependencies,
}

impl OptPointer {
    fn hasher(self, symbol: [u8; 32], base_code_key: [u8; 32], isa: Isa, features: u64, producer: LtoProducerId) -> Hasher {
        let (domain, tag) = match self {
            Self::Code => (OPT_CODE_KEY_DOMAIN, OPT_CODE_TAG),
            Self::InlinedCode => (OPT_CODE_KEY_DOMAIN, OPT_INLINED_CODE_TAG),
            Self::Dependencies => (OPT_DEPS_PTR_DOMAIN, OPT_INLINED_CODE_TAG),
        };
        let mut h = Hasher::new(domain);
        h.part(tag);
        h.part(producer.as_bytes());
        h.part(&symbol);
        h.part(&base_code_key);
        let os_byte = isa.os.tier().key_byte();
        // The manifest wire format omits both the tier and the optional x86_64 part.
        match self {
            Self::Dependencies => {
                h.part(&[os_byte, u8::from(isa.lse)]);
            }
            Self::Code | Self::InlinedCode => {
                let tier_byte: u8 = match TierName::Optimizer {
                    TierName::Reference => 0,
                    TierName::Fast => 1,
                    TierName::Optimizer => 2,
                };
                h.part(&[os_byte, u8::from(isa.lse), tier_byte]);
                if isa.arch == blaze_emit::Arch::X86_64 {
                    h.part(b"x86_64");
                }
            }
        }
        h.part(&features.to_le_bytes());
        h
    }
}

/// Deterministic, input-complete CAS key for an opt-tiered `CodeRecord` (Rule 21),
/// covering `symbol`, the baseline identity, optimizer producer (even for content-keyed
/// baselines), ISA, `features`, and `TierName::Optimizer`.
pub(crate) fn opt_ptr_key(
    symbol: [u8; 32],
    base_code_key: [u8; 32],
    isa: Isa,
    features: u64,
    producer: LtoProducerId,
) -> CasKey {
    CasKey(OptPointer::Code.hasher(symbol, base_code_key, isa, features, producer).finish())
}

/// Rule 21 input-complete CAS key for an opt-tiered `CodeRecord` that spliced cross-function
/// `inlined_callees` (`(callee_symbol, blzlir_digest)` pairs, sorted deterministically).
///
/// When `inlined_callees.is_empty()`, returns the exact [`opt_ptr_key`] (preserving compatibility
/// with non-inlined / R2-published `std` + `bstd` opt records). When non-empty, hashes
/// [`OPT_INLINED_CODE_TAG`] and every `(callee_symbol, blzlir_digest)` pair so any callee edit
/// produces a strictly distinct CAS key.
pub(crate) fn opt_ptr_key_with_inlined(
    symbol: [u8; 32],
    base_code_key: [u8; 32],
    isa: Isa,
    features: u64,
    producer: LtoProducerId,
    inlined_callees: &[([u8; 32], [u8; 32])],
) -> CasKey {
    if inlined_callees.is_empty() {
        return opt_ptr_key(symbol, base_code_key, isa, features, producer);
    }
    let mut h = OptPointer::InlinedCode.hasher(symbol, base_code_key, isa, features, producer);
    let count_u32 = u32::try_from(inlined_callees.len()).unwrap_or(u32::MAX);
    h.part(&count_u32.to_le_bytes());
    for &(callee_sym, callee_digest) in inlined_callees {
        h.part(&callee_sym);
        h.part(&callee_digest);
    }
    CasKey(h.finish())
}

/// CAS pointer key to the `BZSI` inline-dependency manifest for `(symbol, base_code_key, isa, features, producer)`.
pub(crate) fn opt_deps_ptr_key(
    symbol: [u8; 32],
    base_code_key: [u8; 32],
    isa: Isa,
    features: u64,
    producer: LtoProducerId,
) -> CasKey {
    CasKey(OptPointer::Dependencies.hasher(symbol, base_code_key, isa, features, producer).finish())
}

/// One verified cross-function callee dependency persisted in a `BZSI` opt inline-deps manifest.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) struct OptInlinedDep {
    pub(super) callee_sym: [u8; 32],
    pub(super) callee_base_key: [u8; 32],
    pub(super) callee_lir_digest: [u8; 32],
}

pub(super) fn encode_opt_inlined_deps_in<'a>(deps: &[OptInlinedDep], alloc: Alloc<'a>) -> Option<Scratch<'a, u8>> {
    if deps.is_empty() || deps.len() > MAX_OPT_INLINED_DEPS {
        return None;
    }
    let count = u32::try_from(deps.len()).ok()?;
    let total = 8usize.checked_add(deps.len().checked_mul(96)?)?;
    with alloc = alloc {
        let mut out = Scratch::with_capacity(total);
        out.extend_from_slice(&OPT_INLINED_DEPS_MAGIC);
        out.extend_from_slice(&count.to_le_bytes());
        for d in deps {
            out.extend_from_slice(&d.callee_sym);
            out.extend_from_slice(&d.callee_base_key);
            out.extend_from_slice(&d.callee_lir_digest);
        }
        Some(out)
    }
}

pub(super) fn decode_opt_inlined_deps_in<'a>(bytes: &[u8], alloc: Alloc<'a>) -> Option<Scratch<'a, OptInlinedDep>> {
    if bytes.len() < 8 || bytes[0..4] != OPT_INLINED_DEPS_MAGIC {
        return None;
    }
    let count = usize::try_from(u32::from_le_bytes([bytes[4], bytes[5], bytes[6], bytes[7]])).ok()?;
    if count == 0 || count > MAX_OPT_INLINED_DEPS {
        return None;
    }
    let expected = 8usize.checked_add(count.checked_mul(96)?)?;
    if bytes.len() != expected {
        return None;
    }
    with alloc = alloc {
        let mut out = Scratch::with_capacity(count);
        for row in bytes[8..].chunks_exact(96) {
            out.push(OptInlinedDep {
                callee_sym: row[..32].try_into().ok()?,
                callee_base_key: row[32..64].try_into().ok()?,
                callee_lir_digest: row[64..].try_into().ok()?,
            });
        }
        Some(out)
    }
}

/// Persists an opt `CodeRecord` into CAS, incorporating `inlined_callees` into the Rule 21 key
/// and writing a verified `BZSI` dep-manifest whenever cross-function callees were spliced.
/// Roots all pairs and reports whether the code or its dependency manifest changed.
#[expect(clippy::too_many_arguments, reason = "Rule 21 opt CAS save over lent, key inputs, inlined callees, base-key lookup, and root accumulator")]
pub(crate) fn save_opt_cas_with_inlined<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    symbol: [u8; 32],
    base_key: [u8; 32],
    isa: Isa,
    features: u64,
    producer: LtoProducerId,
    code_bytes: &[u8],
    inlined_callees: &[([u8; 32], [u8; 32])],
    mut base_key_of: impl FnMut(&[u8; 32]) -> Option<[u8; 32]>,
    opt_cas_keys: &mut Covariant<'_, CapVec<(CasKey, CasKey)>>,
    alloc: Alloc<'_>,
) -> Result<bool, LentError> {
    if inlined_callees.len() > MAX_OPT_INLINED_DEPS {
        return Ok(false);
    }
    let mut deps = with alloc = alloc { Scratch::with_capacity(inlined_callees.len()) };
    for &(callee_sym, callee_lir_digest) in inlined_callees {
        // Never publish inlined code unless every dependency can be checked.
        let Some(callee_base_key) = base_key_of(&callee_sym) else { return Ok(false) };
        with alloc = alloc { deps.push(OptInlinedDep { callee_sym, callee_base_key, callee_lir_digest }); }
    }
    let manifest = encode_opt_inlined_deps_in(&deps, alloc);
    if !deps.is_empty() && manifest.is_none() {
        return Ok(false);
    }
    let ptr = opt_ptr_key_with_inlined(symbol, base_key, isa, features, producer, inlined_callees);
    let (rec, code_changed) = save_opt_cas(lent, ptr, code_bytes)?;
    with alloc = opt_cas_keys.get().1 { opt_cas_keys.push((ptr, rec)); }
    let Some(manifest) = manifest else { return Ok(code_changed) };
    let ptr = opt_deps_ptr_key(symbol, base_key, isa, features, producer);
    let (rec, manifest_changed) = save_local_opt_record(lent, ptr, OptPointer::Dependencies, &manifest)?;
    with alloc = opt_cas_keys.get().1 { opt_cas_keys.push((ptr, rec)); }
    Ok(code_changed || manifest_changed)
}

/// A rejected dependency is a clean invalidation. Malformed records must not
/// authorize a warm checkpoint, and storage errors travel separately.
#[derive(Clone, Copy)]
pub(super) enum OptLookup<'m> {
    Hit((CasKey, CasKey, VerifiedRecordBytes<'m>)),
    Miss,
    RejectedDependency,
    Malformed,
}

/// Probe exact and portable records using the same manifest verification on
/// every path. A plain record binds no callees, so it remains usable even if
/// an older inline manifest has gone stale.
#[expect(clippy::too_many_arguments, reason = "opt lookup takes the store, target identity, callee lookup, roots and scratch allocator")]
pub(super) fn load_opt_cas_for_machine_with_deps<'m, D: Driver>(
    lent: &'m Lent<D, StoreAlloc>,
    symbol: [u8; 32],
    base_code_key: [u8; 32],
    isa: Isa,
    host_features: u64,
    producer: LtoProducerId,
    mut base_key_of: impl FnMut(&[u8; 32]) -> Option<[u8; 32]>,
    selected_deps: Option<&mut Covariant<'_, CapVec<([u8; 32], [u8; 32])>>>,
    opt_cas_keys: &mut Covariant<'_, CapVec<(CasKey, CasKey)>>,
    alloc: Alloc<'_>,
) -> Result<OptLookup<'m>, LentError> {
    let portable = portable_opt_machine(isa).features;
    let mut miss = OptLookup::Miss;
    let fallback = (portable != host_features && portable & !host_features == 0).then_some(portable);
    for features in [Some(host_features), fallback].into_iter().flatten() {
        let deps_ptr = opt_deps_ptr_key(symbol, base_code_key, isa, features, producer);
        let manifest = match opt_target(lent, deps_ptr)? {
            Some(rec) => lent.get(&rec)?.map(|held| (rec, held)),
            None => None,
        };
        if let Some((deps_rec, held)) = manifest {
            if held.tag != ReservedTag::Code.tag() || ContentId::of(OPT_DEPS_REC_DOMAIN, held.bytes) != deps_rec.0 {
                return Ok(OptLookup::Malformed);
            }
            let Some(deps) = decode_opt_inlined_deps_in(held.bytes, alloc) else {
                return Ok(OptLookup::Malformed);
            };
            if deps.iter().all(|d| base_key_of(&d.callee_sym) == Some(d.callee_base_key)) {
                let mut pairs = with alloc = alloc { Scratch::with_capacity(deps.len()) };
                for d in deps.iter() {
                    with alloc = alloc { pairs.push((d.callee_sym, d.callee_lir_digest)); }
                }
                let ptr = opt_ptr_key_with_inlined(symbol, base_code_key, isa, features, producer, pairs.as_slice());
                match load_opt_cas(lent, ptr, isa)? {
                    hit @ OptLookup::Hit(_) => {
                        if let Some(selected) = selected_deps {
                            with alloc = selected.get().1 {
                                selected.extend_from_iter(deps.iter().map(|d| (d.callee_sym, d.callee_base_key)));
                            }
                        }
                        with alloc = opt_cas_keys.get().1 { opt_cas_keys.push((deps_ptr, deps_rec)); }
                        return Ok(hit);
                    }
                    OptLookup::Miss => {}
                    rejected @ (OptLookup::Malformed | OptLookup::RejectedDependency) => return Ok(rejected),
                }
            } else {
                miss = OptLookup::RejectedDependency;
            }
        }
        let ptr = opt_ptr_key(symbol, base_code_key, isa, features, producer);
        match load_opt_cas(lent, ptr, isa)? {
            OptLookup::Miss => {}
            result @ (OptLookup::Hit(_) | OptLookup::Malformed | OptLookup::RejectedDependency) => return Ok(result),
        }
    }
    Ok(miss)
}

pub(super) fn opt_target_matches(isa: Isa, is_x86_64: bool) -> bool {
    match isa.arch {
        blaze_emit::Arch::Arm64 => !is_x86_64,
        blaze_emit::Arch::X86_64 => is_x86_64,
        blaze_emit::Arch::Nvptx64 | blaze_emit::Arch::Amdgpu => false,
    }
}

fn code_schema() -> ContentId {
    ContentId::of("blaze optimized code extent schema 1", &blaze_tier::record::MAGIC)
}

/// Only a committed local mapping can substitute its admission proof for
/// the inner digest. Public and fleet records use the raw wire reader.
fn local_code_extent<D: Driver>(
    lent: &Lent<D, StoreAlloc>, ptr: CasKey, target: CasKey,
) -> Result<Option<blaze_cas::plain::extent::CodeExtent<'_>>, LentError> {
    let blaze_cas::plain::CommittedLend::Found(record) = lent.get_committed(&target)? else {
        return Ok(None);
    };
    if record.namespace != Namespace::LOCAL {
        return Ok(None);
    }
    let Some(extent) = lent.get_extent(target).map_err(extent_failure)? else { return Ok(None) };
    let verified = extent.verified_bytes();
    let spec = verified.spec();
    if spec.family != ExtentFamily::CodeRecord || spec.logical != ptr.0 || spec.schema != code_schema()
        || spec.key().map_err(extent_failure)? != target
    {
        return Ok(None);
    }
    verified.code_record().map(Some).map_err(extent_failure)
}

fn extent_failure(error: ExtentError) -> LentError {
    let doing = "accessing an optimized code extent";
    let what = match error {
        ExtentError::Lent(why) => return why,
        ExtentError::Store(why) => return LentError::Store { doing, why },
        ExtentError::Snapshot(why) => {
            std::eprintln!("blaze: unexpected snapshot failure while {doing}: {why}");
            match why {
                SnapshotError::Lent { why, .. } => return why,
                SnapshotError::LazyMap { why, .. } => return LentError::Store { doing, why },
                SnapshotError::PointerTag { key } => return LentError::PointerTag { key },
                SnapshotError::NotWhole { .. } => "incomplete snapshot of optimized code",
                SnapshotError::TooManySegments { .. } => "too many snapshot segments for optimized code",
                SnapshotError::Alloc { .. } => "snapshot segment allocation failed for optimized code",
                SnapshotError::Unpublished { .. } => "unpublished optimized code in snapshot",
            }
        }
        ExtentError::Misaligned => "misaligned optimized code extent",
        ExtentError::InvalidSpec => "invalid optimized code extent specification",
        ExtentError::DigestMismatch => "optimized code extent digest mismatch",
        ExtentError::LengthOverflow => "oversized optimized code extent",
        ExtentError::CorruptEnvelope => "corrupt optimized code extent envelope",
        ExtentError::Conflict => "optimized code extent conflicts with an existing record",
    };
    LentError::Store { doing, why: blaze_keyed::store::StoreError::Unfinished { what } }
}

/// Public code is stored directly at the semantic key. A local pointer also
/// authenticates the payload digest. A collected target is an ordinary miss.
pub(super) fn load_opt_cas<'m, D: Driver>(
    lent: &'m Lent<D, StoreAlloc>,
    ptr: CasKey,
    isa: Isa,
) -> Result<OptLookup<'m>, LentError> {
    let (rec, held) = match lent.get(&ptr) {
        Ok(Some(held)) if held.namespace == Namespace::PUBLIC => (ptr, held),
        Ok(Some(_)) => return Ok(OptLookup::Malformed),
        Ok(None) => return Ok(OptLookup::Miss),
        Err(LentError::PointerTag { .. }) => {
            let rec = match opt_target(lent, ptr) {
                Ok(Some(rec)) => rec,
                Ok(None) => return Ok(OptLookup::Miss),
                // An extent has its own BLPS tag. Never interpret the envelope as
                // raw code or infer authentication from that tag alone.
                Err(LentError::TargetTag { target, .. }) => {
                    let Some(code) = local_code_extent(lent, ptr, target)? else {
                        return Ok(OptLookup::Malformed);
                    };
                    let Ok(proof) = blaze_cas::admit_code_extent!(code) else { return Ok(OptLookup::Malformed) };
                    let Ok(view) = read_preverified(proof) else { return Ok(OptLookup::Malformed) };
                    if !opt_target_matches(isa, view.is_x86_64()) {
                        return Ok(OptLookup::Malformed);
                    }
                    return Ok(OptLookup::Hit((ptr, target, proof)));
                }
                Err(why) => return Err(why),
            };
            let Some(held) = lent.get(&rec)? else { return Ok(OptLookup::Miss) };
            if ContentId::of(OPT_CODE_REC_DOMAIN, held.bytes) != rec.0 {
                return Ok(OptLookup::Malformed);
            }
            (rec, held)
        }
        Err(why) => return Err(why),
    };
    let Ok(view) = read_record(held.bytes) else { return Ok(OptLookup::Malformed) };
    if held.tag != ReservedTag::Code.tag() || !opt_target_matches(isa, view.is_x86_64()) {
        return Ok(OptLookup::Malformed);
    }
    Ok(OptLookup::Hit((ptr, rec, view.verified_bytes())))
}

/// Persists verified opt `CodeRecord` bytes directly at `ptr` in `Namespace::PUBLIC` under
/// `ReservedTag::Code` so `blaze store publish` bundles them for R2 fetch.
pub(crate) fn save_opt_cas_public<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    ptr: CasKey,
    code_bytes: &[u8],
) -> Result<(CasKey, bool), LentError> {
    use blaze_keyed::store::Put;

    // A tag alone cannot distinguish an equal save from conflicting code under the same key.
    let code_changed = match lent.put(&ptr, Namespace::PUBLIC, ReservedTag::Code.tag(), code_bytes)? {
        Put::Written => true,
        Put::Same => false,
        Put::Other => return Err(LentError::Store {
            doing: "saving a code record",
            why: blaze_keyed::store::StoreError::Unfinished { what: "record put reported a conflict without its details" },
        }),
    };
    Ok((ptr, code_changed))
}

/// Persists verified opt `CodeRecord` bytes into CAS under `ReservedTag::Code`: writes directly
/// into `Namespace::PUBLIC` when `TRUSTED_BUILDER` is set, and into `Namespace::LOCAL` otherwise.
/// Returns the record key for GC and whether this save changed the cache.
pub(crate) fn save_opt_cas<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    ptr: CasKey,
    code_bytes: &[u8],
) -> Result<(CasKey, bool), LentError> {
    if crate::store::TRUSTED_BUILDER {
        return save_opt_cas_public(lent, ptr, code_bytes);
    }
    save_local_opt_record(lent, ptr, OptPointer::Code, code_bytes)
}

fn save_local_opt_record<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    ptr: CasKey,
    kind: OptPointer,
    bytes: &[u8],
) -> Result<(CasKey, bool), LentError> {
    let domain = match kind {
        OptPointer::Dependencies => OPT_DEPS_REC_DOMAIN,
        OptPointer::Code | OptPointer::InlinedCode => OPT_CODE_REC_DOMAIN,
    };
    let tag = ReservedTag::Code.tag();
    let previous = match opt_target(lent, ptr) {
        Ok(previous) => previous,
        Err(LentError::TargetTag { name, target, want, found }) => {
            let mismatch = || LentError::TargetTag { name, target, want, found };
            if matches!(kind, OptPointer::Dependencies) {
                return Err(mismatch());
            }
            let held = local_code_extent(lent, ptr, target)?.ok_or_else(mismatch)?.bytes();
            if held != bytes {
                return Err(LentError::TwoValues {
                    namespace: Namespace::LOCAL, held_namespace: Namespace::LOCAL,
                    two: blaze_keyed::store::TwoValues {
                        key: ptr.0, tag, held_tag: tag, held: blaze_keyed::store::Holder::Committed,
                        len: Some(bstd::int::Cast::<usize, u64>::widen(bytes.len())), held_len: bstd::int::Cast::<usize, u64>::widen(held.len()),
                        differs_at: Some(bstd::int::Cast::<usize, u64>::widen(held.iter().zip(bytes).take_while(|(a, b)| a == b).count())),
                    },
                });
            }
            return Ok((target, false));
        }
        Err(why) => return Err(why),
    };
    // Keep small records packed. A dedicated mapping costs at least one
    // alignment unit. Never convert an existing binding behind a reader.
    if previous.is_none() && !matches!(kind, OptPointer::Dependencies)
        && bstd::int::Cast::<usize, u64>::widen(bytes.len()) >= STORE_EXTENT_ALIGNMENT
    {
        read_record(bytes).map_err(|_| LentError::Store {
            doing: "validating optimized code before extent admission",
            why: blaze_keyed::store::StoreError::Checksum { tag, key: ptr.0 },
        })?;
        let family = ExtentFamily::CodeRecord;
        let spec = ExtentSpec {
            family, logical: ptr.0, schema: code_schema(),
            extent: ExtentRef::new(family.kind(), STORE_EXTENT_ALIGNMENT, bytes),
        };
        if lent.staged_segments_len() != 0 {
            lent.flush_payloads_par(&blaze_cas::plain::Serial)?;
        }
        let target = lent.admit_extent(Namespace::LOCAL, spec, bytes).map_err(extent_failure)?.key();
        let extent_tag = lent.tag_of(&target)?.ok_or_else(|| LentError::PointsAtNothing { name: ptr, target })?;
        lent.point(extent_tag, &ptr, &target)?;
        return Ok((target, true));
    }
    let rec = CasKey(ContentId::of(domain, bytes));
    if let Some(previous) = previous {
        // Only BZSI is a mutable selector. A repeated code save must agree
        // byte-for-byte with the first, including when the pointer is local.
        if previous == rec || !matches!(kind, OptPointer::Dependencies) {
            lent.put(&previous, Namespace::LOCAL, tag, bytes)?;
            if previous == rec {
                return Ok((rec, false));
            }
            // Equal bytes under a miskeyed old target. Repair the address.
        }
    }
    lent.put(&rec, Namespace::LOCAL, tag, bytes)?;
    lent.point(tag, &ptr, &rec)?;
    Ok((rec, true))
}

pub(super) struct ImageOptScan<'s, 'f, 'a> {
    pub(super) frame: &'f Frame,
    pub(super) scratch: &'s mut Covariant<'a, CapVec<u8>>,
    pub(super) roots: &'s mut Covariant<'a, CapVec<(CasKey, CasKey)>>,
    pub(super) overrides: &'s mut ByHash<[u8; 32], OptOverride<'f>, Alloc<'a>>,
}

/// Start with actual first answers. Resolve the selected optimized records
/// before freezing the list so it also carries their baseline proofs.
pub(crate) fn scan_exit_image<'f, 'r, 'a, 'm: 'f, 's, F: Front, D: Driver>(
    lazy: &mut Lazy<'r, 'a, TierUpFront<'a, 'm, F, D>, Chosen<'r, 'a>>,
    needs: &mut Needs<'_>,
    frame: &'f Frame,
    roots: &mut Covariant<'s, CapVec<(CasKey, CasKey)>>,
    overrides: &mut ByHash<[u8; 32], OptOverride<'f>, Alloc<'s>>,
) -> Result<bool, ParentError> {
    let alloc = roots.get().1;
    let mut rows = ByHash::new_in(alloc);
    let mut probes = with alloc = alloc { Scratch::new() };
    for group in needs.first().groups() {
        with alloc = alloc { probes.push(group.code.symbol.0); }
        rows.insert(group.code.symbol.0, group.code);
    }
    resolve_image_opt_override(
        lazy, probes.iter().copied(), &mut rows, Some(needs),
        ImageOptScan { frame, scratch: &mut Covariant::new(CapVec::new(), alloc), roots, overrides },
    )
}

/// Malformed opt records prevent checkpointing the scan. Storage errors propagate.
/// Only resolved overrides contribute code roots.
pub(super) fn resolve_image_opt_override<'f, 'r, 'a, 'm: 'f, F: Front, D: Driver>(
    lazy: &mut Lazy<'r, 'a, TierUpFront<'a, 'm, F, D>, Chosen<'r, 'a>>,
    probes: impl Iterator<Item = [u8; 32]>,
    rows: &mut ByHash<[u8; 32], start_list::Row, Alloc<'_>>,
    mut live: Option<&mut Needs<'_>>,
    scan: ImageOptScan<'_, 'f, '_>,
) -> Result<bool, ParentError> {
    let ImageOptScan { frame, scratch, roots, overrides } = scan;
    let alloc = roots.get().1;
    let mut complete = true;
    let mut pending = with alloc = alloc { Scratch::new() };
    with alloc = alloc { pending.extend_from_iter(probes); }
    let mut selected = Covariant::new(CapVec::new(), alloc);
    let mut required = with alloc = alloc { Scratch::new() };
    let mut next = 0;
    while next < pending.len() {
        let symbol = pending[next];
        next += 1;
        let row = *rows.get(&symbol).ok_or_else(|| ParentError::BootGroups { what: "opt probe without baseline" })?;
        selected.clear();
        let front = lazy.image_sources().0;
        let (ptr, rec, code_bytes) = match load_opt_cas_for_machine_with_deps(
            front.lent, symbol, row.key.0.0, front.isa, front.machine.features, front.producer(),
            |s| rows.get(s).map(|r| r.key.0.0).or_else(|| live.as_ref()?.symbol_slot_key(s).map(|(_, k)| k.0.0)),
            Some(&mut selected), roots, alloc,
        ).map_err(ParentError::OptStore)? {
            OptLookup::Hit(hit) => hit,
            OptLookup::Miss => continue,
            OptLookup::RejectedDependency => {
                front.opt_rejected_dependency.set(front.opt_rejected_dependency.get().saturating_add(1));
                continue;
            }
            OptLookup::Malformed => {
                complete = false;
                front.opt_malformed.set(front.opt_malformed.get().saturating_add(1));
                continue;
            }
        };
        let view = read_preverified(code_bytes).map_err(|why| ParentError::Decode { symbol, why })?;
        let cold = if run_parent::opt_functions_known(&view, |target| rows.contains_key(&target.0)) {
            None
        } else {
            crate::run_bytes::admitted_functions(row, lazy.image_sources(), alloc)?
        };
        if let Some(needs) = live.as_deref_mut() {
            required.clear();
            with alloc = alloc { required.extend_from_iter(selected.iter().map(|pair| pair.0)); }
            // Only the selected manifest contributes inline dependencies.
            // Direct calls may also reference a speculative publication.
            for index in 0..view.targets() {
                let target = view.target(index);
                if target.space == blaze_code::record::Space::Func
                    && !rows.contains_key(&target.symbol.0)
                    && !cold.as_ref().map_or(false, |set| set.contains(&target.symbol.0))
                {
                    with alloc = alloc { required.push(target.symbol.0); }
                }
            }
            blaze_ladder::code_records::statics::each_code_static_named(&view, |datum| {
                if let Some(owner) = needs.image_datum_owner(&datum.0) {
                    with alloc = alloc { required.push(owner); }
                }
            });
            // Manifest and target order are canonical. Each newly retained
            // group enters this queue once, even across recursive cycles.
            for target in required.iter() {
                if rows.contains_key(target) {
                    continue;
                }
                if let Some(dep) = needs.image_dependency(target)? {
                    rows.insert(*target, dep);
                    with alloc = alloc { pending.push(*target); }
                }
            }
            // A full list cannot certify a dependency beyond its row cap.
            if !selected.iter().all(|(s, key)| rows.get(s).map_or(false, |r| r.key.0.0 == *key)) {
                front.opt_rejected_dependency.set(front.opt_rejected_dependency.get().saturating_add(1));
                continue;
            }
        }
        if run_parent::opt_functions_known(&view, |target| {
            rows.contains_key(&target.0) || cold.as_ref().map_or(false, |set| set.contains(&target.0))
        }) && resolve_opt_values_in(lazy, symbol, code_bytes, scratch)? {
            let values: &'f [u8] = if scratch.is_empty() { &[] } else { frame.alloc_slice_copy(scratch.as_slice()) };
            with alloc = roots.get().1 { roots.push((ptr, rec)); }
            let inlined: &'f [([u8; 32], [u8; 32])] = if selected.is_empty() {
                &[]
            } else {
                frame.alloc_slice_copy(selected.as_slice())
            };
            overrides.insert(symbol, OptOverride::new(row, inlined, code_bytes, values));
        } else {
            lazy.image_sources().0.opt_rejected_target();
        }
    }
    Ok(complete)
}
