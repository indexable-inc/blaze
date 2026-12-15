//! Optimized code and lowered IR cache.

use super::*;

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
    let os_byte: u8 = match isa.os {
        Os::MacOs => 1,
        Os::Linux => 2,
    };
    let mut h = Hasher::new(BLZLIR_BASE_PTR_DOMAIN);
    h.part(&blaze_lir::persist::SCHEMA.0.0);
    h.part(&symbol);
    h.part(&base_key);
    h.part(producer.as_bytes());
    h.part(&[os_byte, u8::from(isa.lse)]);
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
) -> Option<(&'m [u8], CasKey, CasKey)> {
    let ptr = blzlir_base_ptr_key(symbol, base_key, producer, isa, features);
    let rec = optional_cas(lent.pointed(ReservedTag::Code.tag(), &ptr))?;
    Some((cached_lir_bytes(lent, rec)?, ptr, rec))
}

fn cached_lir_bytes<D: Driver>(lent: &Lent<D, StoreAlloc>, record: CasKey) -> Option<&[u8]> {
    let held = optional_cas(lent.get(&record))?;
    (held.tag == ReservedTag::Code.tag() && held.bytes.starts_with(BUILT_LIR_CACHE_MAGIC))
        .then_some(held.bytes)
}

pub(super) fn optional_cas<T>(result: Result<Option<T>, LentError>) -> Option<T> {
    match result {
        Ok(value) => value,
        Err(why) => {
            bstd::error::ignored(why, Ignore::OptionalOptCas);
            None
        }
    }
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
        if let Some(key) = front.blzlir_key(&symbol) {
            let record = CasKey(ContentId(key));
            if let Some(bytes) = cached_lir_bytes(lent, record) {
                return Some(Self { bytes, record, pointer: None });
            }
        }
        let base = match source {
            LirProbe::Root(key) => key,
            LirProbe::Osr | LirProbe::Callee => needs.symbol_slot_key(&symbol)?.1.0.0,
        };
        let producer = front.producer();
        if let Some((bytes, ptr, record)) =
            load_blzlir_by_base_key(lent, symbol, base, producer, isa, machine.features)
        {
            return Some(Self { bytes, record, pointer: Some(ptr) });
        }
        // Root and OSR can reuse an already-started walk without waking the front end.
        // Keep bounded callee scans independent of the walk.
        if matches!(source, LirProbe::Callee) {
            return None;
        }
        let (bytes, record) = lazy.fetch_cached_blzlir(symbol, base, producer, machine, lent)?;
        Some(Self { bytes, record, pointer: None })
    }

    pub(super) fn retain(self, roots: &mut AVec<'_, CasKey>) -> &'m [u8] {
        if let Some(pointer) = self.pointer {
            roots.push(pointer);
        }
        roots.push(self.record);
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
/// CAS pointer domain mapping `(symbol, base_code_key, isa, features)` to a tiny `BZSI` manifest
/// of `(callee_sym, callee_base_key, callee_blzlir_digest)` rows verified before serving an
/// inlined opt `CodeRecord` (wire/CAS domain preserved for published/cache compatibility; see
/// `docs/plan/design/caches.md`; Rule 21: guarantees zero stale inlined bodies after a callee edit).
const OPT_DEPS_PTR_DOMAIN: &str = "blaze-cli sota inlined deps ptr 1";
/// CAS payload domain for `BZSI` opt inline-dependency manifests (wire/CAS domain preserved for
/// published/cache compatibility; see `docs/plan/design/caches.md`).
const OPT_DEPS_REC_DOMAIN: &str = "blaze-cli sota inlined deps rec 1";
/// Magic header for `BZSI` opt inline-dependency manifests.
const OPT_INLINED_DEPS_MAGIC: [u8; 4] = *b"BZSI";
/// Explicit upper bound on inlined callee dependencies persisted per opt record (Rule 18).
const MAX_OPT_INLINED_DEPS: usize = 256;

/// Portable baseline [`ExportLtoMachine`] for `isa` (no M4-only extensions like SME/SME2/CSSC/SHA3)
/// so `TRUSTED_BUILDER` publishes `Namespace::PUBLIC` opt records usable on every machine of the
/// target OS/ISA without SIGILL, while developer machines still hit them via [`load_opt_cas_for_machine`].
pub(crate) fn portable_opt_machine(isa: Isa) -> ExportLtoMachine {
    let mut machine = export_machine(isa);
    if isa.arch == blaze_emit::Arch::X86_64 {
        machine.features = ExportLtoMachine::X64_LEVEL;
        return machine;
    }
    machine.features = (if isa.lse { ExportLtoMachine::LSE } else { 0 })
        | (if isa.os == Os::MacOs { ExportLtoMachine::DOTPROD | ExportLtoMachine::CRC32 } else { 0 });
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
    fn hasher(self, symbol: [u8; 32], base_code_key: [u8; 32], isa: Isa, features: u64) -> Hasher {
        let (domain, tag) = match self {
            Self::Code => (OPT_CODE_KEY_DOMAIN, OPT_CODE_TAG),
            Self::InlinedCode => (OPT_CODE_KEY_DOMAIN, OPT_INLINED_CODE_TAG),
            Self::Dependencies => (OPT_DEPS_PTR_DOMAIN, OPT_INLINED_CODE_TAG),
        };
        let mut h = Hasher::new(domain);
        h.part(tag);
        h.part(&symbol);
        h.part(&base_code_key);
        let os_byte: u8 = match isa.os {
            Os::MacOs => 1,
            Os::Linux => 2,
        };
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
/// covering `symbol`, the full `-O0` `base_code_key` (body, reads, ground types, edition,
/// settings, toolchain, producer), target OS/LSE, `features`, and `TierName::Optimizer`.
pub(crate) fn opt_ptr_key(symbol: [u8; 32], base_code_key: [u8; 32], isa: Isa, features: u64) -> CasKey {
    CasKey(OptPointer::Code.hasher(symbol, base_code_key, isa, features).finish())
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
    inlined_callees: &[([u8; 32], [u8; 32])],
) -> CasKey {
    if inlined_callees.is_empty() {
        return opt_ptr_key(symbol, base_code_key, isa, features);
    }
    let mut h = OptPointer::InlinedCode.hasher(symbol, base_code_key, isa, features);
    let count_u32 = u32::try_from(inlined_callees.len()).unwrap_or(u32::MAX);
    h.part(&count_u32.to_le_bytes());
    for &(callee_sym, callee_digest) in inlined_callees {
        h.part(&callee_sym);
        h.part(&callee_digest);
    }
    CasKey(h.finish())
}

/// CAS pointer key to the `BZSI` inline-dependency manifest for `(symbol, base_code_key, isa, features)`.
pub(crate) fn opt_deps_ptr_key(
    symbol: [u8; 32],
    base_code_key: [u8; 32],
    isa: Isa,
    features: u64,
) -> CasKey {
    CasKey(OptPointer::Dependencies.hasher(symbol, base_code_key, isa, features).finish())
}

/// One verified cross-function callee dependency persisted in a `BZSI` opt inline-deps manifest.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) struct OptInlinedDep {
    pub(super) callee_sym: [u8; 32],
    pub(super) callee_base_key: [u8; 32],
    pub(super) callee_lir_digest: [u8; 32],
}

pub(super) fn encode_opt_inlined_deps_in<'a>(deps: &[OptInlinedDep], alloc: Alloc<'a>) -> Option<AVec<'a, u8>> {
    if deps.is_empty() || deps.len() > MAX_OPT_INLINED_DEPS {
        return None;
    }
    let count = u32::try_from(deps.len()).ok()?;
    let total = 8usize.checked_add(deps.len().checked_mul(96)?)?;
    let mut out: AVec<'a, u8> = Vec::with_capacity_in(total, alloc);
    out.extend_from_slice(&OPT_INLINED_DEPS_MAGIC);
    out.extend_from_slice(&count.to_le_bytes());
    for d in deps {
        out.extend_from_slice(&d.callee_sym);
        out.extend_from_slice(&d.callee_base_key);
        out.extend_from_slice(&d.callee_lir_digest);
    }
    Some(out)
}

pub(super) fn decode_opt_inlined_deps_in<'a>(bytes: &[u8], alloc: Alloc<'a>) -> Option<AVec<'a, OptInlinedDep>> {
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
    let mut out: AVec<'a, OptInlinedDep> = Vec::with_capacity_in(count, alloc);
    for row in bytes[8..].chunks_exact(96) {
        out.push(OptInlinedDep {
            callee_sym: row[..32].try_into().ok()?,
            callee_base_key: row[32..64].try_into().ok()?,
            callee_lir_digest: row[64..].try_into().ok()?,
        });
    }
    Some(out)
}

/// Persists an opt `CodeRecord` into CAS, incorporating `inlined_callees` into the Rule 21 key
/// and writing a verified `BZSI` dep-manifest whenever cross-function callees were spliced.
/// Roots all pairs and reports whether the code or its dependency manifest changed.
#[expect(clippy::too_many_arguments, reason = "Rule 21 opt CAS save over lent, key inputs, inlined callees, base-key lookup, and root accumulator")]
pub(super) fn save_opt_cas_with_inlined<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    symbol: [u8; 32],
    base_key: [u8; 32],
    isa: Isa,
    features: u64,
    code_bytes: &[u8],
    inlined_callees: &[([u8; 32], [u8; 32])],
    mut base_key_of: impl FnMut(&[u8; 32]) -> Option<[u8; 32]>,
    opt_cas_keys: &mut Vec<(CasKey, CasKey), Alloc<'_>>,
    alloc: Alloc<'_>,
) -> Result<bool, LentError> {
    if inlined_callees.len() > MAX_OPT_INLINED_DEPS {
        return Ok(false);
    }
    let mut deps = Vec::with_capacity_in(inlined_callees.len(), alloc);
    for &(callee_sym, callee_lir_digest) in inlined_callees {
        // Never publish inlined code unless every dependency can be checked.
        let Some(callee_base_key) = base_key_of(&callee_sym) else { return Ok(false) };
        deps.push(OptInlinedDep { callee_sym, callee_base_key, callee_lir_digest });
    }
    let manifest = encode_opt_inlined_deps_in(&deps, alloc);
    if !deps.is_empty() && manifest.is_none() {
        return Ok(false);
    }
    let ptr = opt_ptr_key_with_inlined(symbol, base_key, isa, features, inlined_callees);
    let (rec, code_changed) = save_opt_cas(lent, ptr, code_bytes)?;
    opt_cas_keys.push((ptr, rec));
    let Some(manifest) = manifest else { return Ok(code_changed) };
    let ptr = opt_deps_ptr_key(symbol, base_key, isa, features);
    let (rec, manifest_changed) = save_local_opt_record(lent, ptr, OPT_DEPS_REC_DOMAIN, &manifest)?;
    opt_cas_keys.push((ptr, rec));
    Ok(code_changed || manifest_changed)
}

/// Loads a cached opt `CodeRecord` for `(symbol, base_code_key, isa, host_features)`, verifying
/// any `BZSI` cross-function inline-dependency manifest against `base_key_of` first (Rule 21:
/// if ANY spliced callee's current `base_key` changed, returns `Ok(None)` so stale inlined machine
/// code is NEVER served!).
#[expect(clippy::too_many_arguments, reason = "opt lookup takes the store, target identity, callee lookup, roots and scratch allocator")]
pub(super) fn load_opt_cas_for_machine_with_deps<'m, D: Driver>(
    lent: &'m Lent<D, StoreAlloc>,
    symbol: [u8; 32],
    base_code_key: [u8; 32],
    isa: Isa,
    host_features: u64,
    mut base_key_of: impl FnMut(&[u8; 32]) -> Option<[u8; 32]>,
    opt_cas_keys: &mut Vec<(CasKey, CasKey), Alloc<'_>>,
    alloc: Alloc<'_>,
) -> Result<Option<(CasKey, CasKey, &'m [u8])>, LentError> {
    let deps_ptr = opt_deps_ptr_key(symbol, base_code_key, isa, host_features);
    if let Some(deps_rec) = opt_target(lent, deps_ptr)?
        && let Some(held) = lent.get(&deps_rec)?
    {
        if ContentId::of(OPT_DEPS_REC_DOMAIN, held.bytes) != deps_rec.0 {
            return Ok(None);
        }
        let Some(deps) = decode_opt_inlined_deps_in(held.bytes, alloc) else {
            return Ok(None);
        };
        let mut pairs = with alloc = alloc { Scratch::with_capacity(deps.len()) };
        for d in deps.iter() {
            if base_key_of(&d.callee_sym) != Some(d.callee_base_key) {
                // Rule 21 invalidation: at least one inlined callee changed since this opt record
                // was compiled -> refuse stale record and force fresh Tier-1 recompilation!
                return Ok(None);
            }
            with alloc = alloc {
                pairs.push((d.callee_sym, d.callee_lir_digest));
            }
        }
        let inlined_ptr =
            opt_ptr_key_with_inlined(symbol, base_code_key, isa, host_features, pairs.as_slice());
        if let Some(hit) = load_opt_cas(lent, inlined_ptr)? {
            opt_cas_keys.push((deps_ptr, deps_rec));
            return Ok(Some(hit));
        }
        return Ok(None);
    }
    load_opt_cas_for_machine(lent, symbol, base_code_key, isa, host_features)
}

/// Looks up a previously cached opt `CodeRecord` in CAS under `ReservedTag::Code` and verifies
/// its `CodeView` header before returning `(ptr_key, rec_key, bytes)`.
///
/// Supports BOTH direct `ReservedTag::Code` records stored at `ptr` (used for `Namespace::PUBLIC`
/// R2-published `std` + `bstd` opt records, since `Lent::point` is `LOCAL`-only) and legacy
/// `Namespace::LOCAL` pointer entries (`LentError::PointerTag`).
pub(crate) fn load_opt_cas<'m, D: Driver>(
    lent: &'m Lent<D, StoreAlloc>,
    ptr: CasKey,
) -> Result<Option<(CasKey, CasKey, &'m [u8])>, LentError> {
    let tag = ReservedTag::Code.tag();
    match lent.get(&ptr) {
        Ok(Some(held)) => {
            if held.tag == tag && read_record(held.bytes).is_ok() {
                return Ok(Some((ptr, ptr, held.bytes)));
            }
            return Ok(None);
        }
        Ok(None) => return Ok(None),
        Err(LentError::PointerTag { .. }) => {}
        Err(why) => return Err(why),
    }
    let Some(rec) = opt_target(lent, ptr)? else { return Ok(None) };
    let Some(held) = lent.get(&rec)? else { return Ok(None) };
    // Only local pointers address code by its payload digest. Direct public keys bind inputs.
    Ok((ContentId::of(OPT_CODE_REC_DOMAIN, held.bytes) == rec.0 && read_record(held.bytes).is_ok())
        .then_some((ptr, rec, held.bytes)))
}

/// Looks up an opt `CodeRecord` in CAS for `(symbol, base_code_key, isa)`: tries exact
/// `host_features` first, then falls back to [`portable_opt_machine`]`(isa).features` so
/// developer machines (e.g. Apple M4) hit portable R2-fetched `std` + `bstd` opt records.
pub(crate) fn load_opt_cas_for_machine<'m, D: Driver>(
    lent: &'m Lent<D, StoreAlloc>,
    symbol: [u8; 32],
    base_code_key: [u8; 32],
    isa: Isa,
    host_features: u64,
) -> Result<Option<(CasKey, CasKey, &'m [u8])>, LentError> {
    let host_ptr = opt_ptr_key(symbol, base_code_key, isa, host_features);
    if let Some(hit) = load_opt_cas(lent, host_ptr)? {
        return Ok(Some(hit));
    }
    let portable = portable_opt_machine(isa).features;
    if portable == host_features {
        return Ok(None);
    }
    load_opt_cas(lent, opt_ptr_key(symbol, base_code_key, isa, portable))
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
        Put::Other => unreachable!("Lent::put returns LentError::TwoValues on conflict"),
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
    save_local_opt_record(lent, ptr, OPT_CODE_REC_DOMAIN, code_bytes)
}

fn save_local_opt_record<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    ptr: CasKey,
    domain: &'static str,
    bytes: &[u8],
) -> Result<(CasKey, bool), LentError> {
    let rec = CasKey(ContentId::of(domain, bytes));
    let tag = ReservedTag::Code.tag();
    if opt_target(lent, ptr)? == Some(rec) {
        return Ok((rec, false));
    }
    lent.put(&rec, Namespace::LOCAL, tag, bytes)?;
    lent.point(tag, &ptr, &rec)?;
    Ok((rec, true))
}

pub(super) struct ImageOptScan<'s, 'f, 'a> {
    pub(super) frame: &'f Frame,
    pub(super) signature: Option<&'s mut Scratch<'a, ([u8; 32], [u8; 32])>>,
    pub(super) prefer_promoted: bool,
    pub(super) scratch: &'s mut AVec<'a, u8>,
    pub(super) roots: &'s mut AVec<'a, (CasKey, CasKey)>,
    pub(super) overrides: &'s mut ByHash<[u8; 32], OptOverride<'f>, Alloc<'a>>,
}

/// An optional CAS error leaves a usable partial image but prevents checkpointing the scan.
/// Only resolved overrides contribute code roots and signature entries.
pub(super) fn resolve_image_opt_override<'f, 'r, 'a, 'm: 'f, F: Front, D: Driver>(
    lazy: &mut Lazy<'r, 'a, TierUpFront<'a, 'm, F, D>, Chosen<'r, 'a>>,
    probes: impl Iterator<Item = ([u8; 32], [u8; 32])>,
    mut base_key_of: impl FnMut(&[u8; 32]) -> Option<[u8; 32]>,
    mut in_image: impl FnMut(CodeSymbol) -> bool,
    scan: ImageOptScan<'_, 'f, '_>,
) -> bool {
    let ImageOptScan { frame, scratch, roots, overrides, mut signature, prefer_promoted } = scan;
    let alloc = *roots.allocator();
    let mut complete = true;
    for (symbol, base_key) in probes {
        // Resolved live promotions take precedence over any cached version.
        if prefer_promoted && overrides.contains_key(&symbol) {
            continue;
        }
        let front = lazy.image_sources().0;
        let (ptr, rec, code_bytes) = match load_opt_cas_for_machine_with_deps(
            front.lent, symbol, base_key, front.isa, front.machine.features, &mut base_key_of, roots, alloc,
        ) {
            Ok(Some(hit)) => hit,
            Ok(None) => continue,
            Err(why) => {
                complete = false;
                bstd::error::ignored(why, Ignore::OptionalOptCas);
                continue;
            }
        };
        if let Some(values) = resolve_opt_values_slice(lazy, symbol, code_bytes, &mut in_image, frame, scratch) {
            let record_id = blaze_blake3::hash(code_bytes);
            roots.push((ptr, rec));
            if let Some(entries) = signature.as_mut() {
                with alloc = alloc { entries.push((symbol, record_id)); }
            }
            overrides.insert(symbol, OptOverride { record_id, code_bytes, values });
        }
    }
    complete
}
