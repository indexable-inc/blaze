//! Stencil-keyed zero-COW code-record deduplication (Cranelift `FunctionStencil` + Leyden JEP 544):
//! splits a sealed `bzcode10` [`RecordView`] into:
//! - a position- and symbol-name-independent [`FunctionStencil`] (`.text` bytes, `.relro` bytes,
//!   architecture flag, and relocation slots indexed densely by first-appearance local target ID),
//!   identified by its canonical BLAKE3 [`StencilDigest`]; and
//! - a dense [`RelocParams`] table holding the concrete external target bindings (`Target` and
//!   optional C symbol name) for each local slot.
//!
//! Identical generic monomorphizations (e.g. `Vec<*const A>::push` vs `Vec<*const B>::push`
//! emitting identical machine code that calls distinct target symbols) hash to the exact same
//! [`StencilDigest`] while keeping distinct [`RelocParams`], enabling one shared machine-code
//! stencil in the code cache and zero-COW `.text` hygiene verification ([`is_clean_zero_cow_text`]).

use core::fmt;

use blaze_code::record::{OWN_CODE, OWN_RELRO, PositionPart, Target};
use blaze_ids::Hasher;
use blaze_own::{Alloc, DropWith, LinearGuard, cap};

use super::form::{FormError, RecordView, kind_byte};
use super::{Reloc, RelocKind};

/// Domain separator for [`StencilDigest`] BLAKE3 hashing.
const STENCIL_DIGEST_DOMAIN: &str = "blaze-tier function stencil digest 1";

/// Sentinel [`RelocSlot::local_target_idx`] naming the record's own `.text` base ([`OWN_CODE`]).
pub const LOCAL_OWN_CODE: u16 = u16::MAX;
/// Sentinel [`RelocSlot::local_target_idx`] naming the record's own `.relro` base ([`OWN_RELRO`]).
pub const LOCAL_OWN_RELRO: u16 = u16::MAX - 1;

/// Canonical BLAKE3 digest of a [`FunctionStencil`]: covers `.text`, `.relro`, `is_x86_64`, and
/// normalized local-indexed relocation / relro-word slots while stripping concrete target symbol
/// identities, C symbol names, and source positions.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct StencilDigest(pub [u8; 32]);

impl fmt::Display for StencilDigest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for byte in self.0 {
            write!(f, "{byte:02x}")?;
        }
        Ok(())
    }
}

/// One normalized relocation slot inside a [`FunctionStencil`].
///
/// `local_target_idx` is either [`LOCAL_OWN_CODE`], [`LOCAL_OWN_RELRO`], or a dense 0-based
/// first-appearance index into [`RelocParams::targets`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct RelocSlot {
    pub offset: u32,
    pub kind: RelocKind,
    pub local_target_idx: u16,
    pub addend: i64,
}

/// Position- and symbol-independent machine-code template extracted from a `bzcode10` record.
#[derive(PartialEq, Eq, Debug)]
#[blaze::linear]
pub struct FunctionStencil {
    pub code: cap::Vec<u8>,
    pub relro: cap::Vec<u8>,
    pub relocs: cap::Vec<RelocSlot>,
    pub relro_words: cap::Vec<RelocSlot>,
    pub is_x86_64: bool,
}

impl<'a> DropWith<Alloc<'a>> for FunctionStencil {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.relro_words.drop_with(alloc);
        self.relocs.drop_with(alloc);
        self.relro.drop_with(alloc);
        self.code.drop_with(alloc);
    }
}

#[inline]
fn usize_to_u64(n: usize) -> u64 {
    let mut out = [0u8; 8];
    let src = n.to_le_bytes();
    let len = src.len().min(8);
    if let (Some(dst), Some(bytes)) = (out.get_mut(..len), src.get(..len)) {
        dst.copy_from_slice(bytes);
    }
    u64::from_le_bytes(out)
}

impl FunctionStencil {
    /// Computes the canonical [`StencilDigest`] of this stencil, guaranteed equal to
    /// [`stencil_digest`] on the originating [`RecordView`].
    pub fn digest(&self) -> StencilDigest {
        let mut h = Hasher::new(STENCIL_DIGEST_DOMAIN);
        hash_stencil_header(&mut h, self.is_x86_64, self.code.as_slice(), self.relro.as_slice());
        let relocs_len = usize_to_u64(self.relocs.len());
        h.update(&relocs_len.to_le_bytes());
        for slot in self.relocs.iter() {
            hash_reloc_slot(&mut h, slot.offset, slot.kind, &slot.local_target_idx.to_le_bytes(), slot.addend);
        }
        let words_len = usize_to_u64(self.relro_words.len());
        h.update(&words_len.to_le_bytes());
        for slot in self.relro_words.iter() {
            hash_word_slot(&mut h, slot.offset, &slot.local_target_idx.to_le_bytes(), slot.addend);
        }
        StencilDigest(h.finish().0)
    }
}

/// One concrete external target binding for a [`FunctionStencil`] local target slot.
#[derive(PartialEq, Eq, Debug)]
#[blaze::linear]
pub struct RelocParam {
    pub target: Target,
    /// C symbol name when `target.space` is `Space::Outside` or `Space::WeakOutside`.
    pub name: Option<cap::String>,
}

impl<'a> DropWith<Alloc<'a>> for RelocParam {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.name.drop_with(alloc);
    }
}

/// Dense table of concrete external target bindings indexed by [`RelocSlot::local_target_idx`].
#[derive(PartialEq, Eq, Debug)]
#[blaze::linear]
pub struct RelocParams {
    pub targets: cap::Vec<RelocParam>,
}

impl<'a> DropWith<Alloc<'a>> for RelocParams {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.targets.drop_with_alloc_elems(alloc);
    }
}

#[inline]
fn hash_stencil_header(h: &mut Hasher, is_x86_64: bool, code: &[u8], relro: &[u8]) {
    h.update(&[u8::from(is_x86_64)]);
    h.update(&usize_to_u64(code.len()).to_le_bytes());
    h.update(code);
    h.update(&usize_to_u64(relro.len()).to_le_bytes());
    h.update(relro);
}

#[inline]
fn hash_reloc_slot(h: &mut Hasher, offset: u32, kind: RelocKind, local: &[u8], addend: i64) {
    let (kind_tag, scale) = kind_byte(kind);
    h.update(&offset.to_le_bytes());
    h.update(&[kind_tag, scale]);
    h.update(local);
    h.update(&addend.to_le_bytes());
}

#[inline]
fn hash_word_slot(h: &mut Hasher, offset: u32, local: &[u8], addend: i64) {
    h.update(&offset.to_le_bytes());
    h.update(local);
    h.update(&addend.to_le_bytes());
}

/// A stencil or binding table with its own teardown capability. Only teardown takes the value.
pub struct StencilGuard<'a, T: DropWith<Alloc<'a>>> {
    inner: LinearGuard<(T, Alloc<'a>), for<'b> fn((T, Alloc<'b>))>,
}

impl<'a, T: for<'b> DropWith<Alloc<'b>>> StencilGuard<'a, T> {
    fn new(#[blaze::consumes] value: T, alloc: Alloc<'a>) -> Self {
        fn release<T: for<'b> DropWith<Alloc<'b>>>(#[blaze::consumes] (value, alloc): (T, Alloc<'_>)) {
            value.drop_with(alloc);
        }
        Self { inner: LinearGuard::new((value, alloc), release::<T>) }
    }
}

impl<'a, T: DropWith<Alloc<'a>>> StencilGuard<'a, T> {
    /// Borrow the extracted table while keeping its cleanup grant in the guard.
    pub fn get(&self) -> &T {
        &self.inner.0
    }
}

/// Extracts the canonical [`FunctionStencil`] and concrete [`RelocParams`] from `view` into `alloc`.
///
/// External target indices are renumbered densely (`0, 1, 2, ...`) in canonical first-appearance
/// order across `view.relocs()` followed by `view.words()`, stripping concrete symbol IDs, C names,
/// and source positions from the stencil. The two guards own their buffers independently.
pub fn extract_stencil<'a>(
    view: RecordView<'_>,
) -> Result<(StencilGuard<'a, FunctionStencil>, StencilGuard<'a, RelocParams>), FormError> using alloc: Alloc<'a> {
    let mut stencil_guard = StencilGuard::new(FunctionStencil {
        code: cap::Vec::new(),
        relro: cap::Vec::new(),
        relocs: cap::Vec::new(),
        relro_words: cap::Vec::new(),
        is_x86_64: view.is_x86_64(),
    }, alloc);
    let stencil = &mut stencil_guard.inner.0;
    stencil.code.reserve_exact(view.code().len());
    stencil.code.extend_from_slice(view.code());
    stencil.relro.reserve_exact(view.relro().len());
    stencil.relro.extend_from_slice(view.relro());
    let n_relocs = view.relocs();
    let n_words = view.words();
    stencil.relocs.reserve_exact(n_relocs);
    stencil.relro_words.reserve_exact(n_words);
    let mut remap = LinearGuard::new(cap::Vec::from_elem(LOCAL_OWN_CODE, view.targets()), move |v| v.drop_with(alloc));
    let mut params_guard = StencilGuard::new(RelocParams { targets: cap::Vec::new() }, alloc);
    let params = &mut params_guard.inner.0;

    let mut intern_target = |at: u32, raw_target: u32| -> Result<u16, FormError> {
        match raw_target {
            OWN_CODE => Ok(LOCAL_OWN_CODE),
            OWN_RELRO => Ok(LOCAL_OWN_RELRO),
            index => {
                let Ok(idx) = usize::try_from(index) else {
                    return Err(FormError::NoSuchTarget { at, target: index });
                };
                let slot = remap.get_mut(idx).ok_or(FormError::NoSuchTarget { at, target: index })?;
                if *slot != LOCAL_OWN_CODE {
                    return Ok(*slot);
                }
                let next = params.targets.len();
                if next >= usize::from(LOCAL_OWN_RELRO) {
                    return Err(FormError::TooLarge { what: "stencil local target table" });
                }
                let local_idx = u16::try_from(next)
                    .map_err(|_| FormError::TooLarge { what: "stencil local target table" })?;
                *slot = local_idx;
                let target = view.target(idx);
                // Grow before taking ownership of the name so a failed reserve cannot strand it.
                params.targets.reserve(1);
                let name = if target.space.is_outside() {
                    let text = view.name(target.symbol).ok_or(FormError::NameMissing { symbol: target.symbol })?;
                    Some(cap::String::from_str(text))
                } else {
                    None
                };
                params.targets.push(RelocParam { target, name });
                Ok(local_idx)
            }
        }
    };

    for i in 0..n_relocs {
        let r = view.reloc(i);
        let local_target_idx = intern_target(r.at, r.target)?;
        stencil.relocs.push(RelocSlot { offset: r.at, kind: r.kind, local_target_idx, addend: r.addend });
    }
    for i in 0..n_words {
        let w = view.word(i);
        let local_target_idx = intern_target(w.at, w.target)?;
        stencil.relro_words.push(RelocSlot {
            offset: w.at,
            kind: RelocKind::Abs64,
            local_target_idx,
            addend: w.addend,
        });
    }

    Ok((stencil_guard, params_guard))
}

#[inline]
fn normalize_stream_target<I: Copy + Eq + TryFrom<u32>>(
    remap: &mut [I], next: &mut u32, raw: u32, own_code: I, own_relro: I,
) -> Option<I> {
    match raw {
        OWN_CODE => Some(own_code),
        OWN_RELRO => Some(own_relro),
        target => {
            let Ok(index) = usize::try_from(target) else { return None };
            let slot = remap.get_mut(index)?;
            if *slot == own_code {
                let Ok(local) = I::try_from(*next) else {
                    return None;
                };
                if local == own_relro {
                    return None;
                }
                *next = (*next).checked_add(1)?;
                *slot = local;
            }
            Some(*slot)
        }
    }
}

/// The 2 KiB stack budget covers 1024 targets. Only records exceeding the number of
/// *referenced* targets expressible by RelocSlot need a second pass with 32-bit IDs.
pub fn stencil_digest(view: RecordView<'_>) -> StencilDigest using alloc: Alloc<'_> {
    let targets = view.targets();
    let narrow = |remap: &mut [u16]| {
        let mut next = 0u32;
        digest_with_remap(view, STENCIL_DIGEST_DOMAIN, |raw| {
            normalize_stream_target(remap, &mut next, raw, LOCAL_OWN_CODE, LOCAL_OWN_RELRO)
                .map(u16::to_le_bytes).ok_or(())
        })
    };
    if targets <= 1024 {
        let mut remap = [LOCAL_OWN_CODE; 1024];
        if let Ok(digest) = narrow(&mut remap) {
            return digest;
        }
    } else {
        let mut remap = LinearGuard::new(cap::Vec::from_elem(LOCAL_OWN_CODE, targets), move |v| v.drop_with(alloc));
        if let Ok(digest) = narrow(remap.as_mut_slice()) {
            return digest;
        }
    }
    // Extraction rejects this record as TooLarge. The infallible digest must still
    // distinguish sharing patterns, so use the full wire ID space in a separate domain.
    let mut remap = LinearGuard::new(cap::Vec::from_elem(OWN_CODE, targets), move |v| v.drop_with(alloc));
    let mut next = 0u32;
    if let Ok(digest) = digest_with_remap(view, "blaze-tier function stencil digest wide 1", |raw| {
        normalize_stream_target(remap.as_mut_slice(), &mut next, raw, OWN_CODE, OWN_RELRO)
            .map(u32::to_le_bytes).ok_or(())
    }) {
        return digest;
    }
    // A validated record has at most one ID per non-sentinel wire index.
    // If that invariant breaks, preserve sharing via raw IDs in a distinct domain.
    match digest_with_remap(view, "blaze-tier function stencil digest raw 1", |raw| {
        Ok::<_, core::convert::Infallible>(raw.to_le_bytes())
    }) {
        Ok(digest) => digest,
        Err(never) => match never {},
    }
}

fn digest_with_remap<const N: usize, E>(
    view: RecordView<'_>,
    domain: &'static str,
    mut local: impl FnMut(u32) -> Result<[u8; N], E>,
) -> Result<StencilDigest, E> {
    let mut h = Hasher::new(domain);
    hash_stencil_header(&mut h, view.is_x86_64(), view.code(), view.relro());

    let n_relocs = view.relocs();
    h.update(&usize_to_u64(n_relocs).to_le_bytes());
    for i in 0..n_relocs {
        let r = view.reloc(i);
        hash_reloc_slot(&mut h, r.at, r.kind, &local(r.target)?, r.addend);
    }

    let n_words = view.words();
    h.update(&usize_to_u64(n_words).to_le_bytes());
    for i in 0..n_words {
        let w = view.word(i);
        hash_word_slot(&mut h, w.at, &local(w.target)?, w.addend);
    }

    Ok(StencilDigest(h.finish().0))
}

/// Returns `true` iff `reloc` obeys Leyden zero-COW `.text` hygiene: code-section relocations must
/// be PC-relative or GOT/slot accesses, never direct absolute (`Abs64`) pointer writes into `.text`.
#[inline]
pub fn is_clean_zero_cow_reloc(reloc: Reloc) -> bool {
    if reloc.in_relro {
        return true;
    }
    match reloc.kind {
        RelocKind::Page21
        | RelocKind::PageOff12 { .. }
        | RelocKind::Branch26
        | RelocKind::GotPage21
        | RelocKind::GotPageOff12
        | RelocKind::Pc32
        | RelocKind::GotPc32 => true,
        RelocKind::Abs64 => false,
    }
}

/// Verifies Leyden zero-COW `.text` hygiene for `view`:
/// - every `.text` relocation is PC-relative or GOT/slot-indirect (zero direct absolute pointer
///   writes in `.text` pages), and
/// - zero unresolved [`PositionPart::Code`] source-position slots mutate `.text` pages.
pub fn is_clean_zero_cow_text(view: RecordView<'_>) -> bool {
    for i in 0..view.relocs() {
        if !is_clean_zero_cow_reloc(view.reloc(i)) {
            return false;
        }
    }
    for i in 0..view.position_slots() {
        if view.position_slot(i).part == PositionPart::Code {
            return false;
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use blaze_code::record::{
        PositionField, PositionPart, PositionRow, Space, Symbol, Target,
    };

    use blaze_own::Alloc;

    use super::{
        FormError, LOCAL_OWN_RELRO, Reloc, RelocKind, extract_stencil, is_clean_zero_cow_reloc,
        is_clean_zero_cow_text, stencil_digest,
    };
    use crate::tests::must_ok;
    use crate::record::{BasicDeclares, Emitted, Position, OUTERMOST, declare, encoded, read, seal};

    const ADRP_X16: u32 = 0x9000_0010;
    const LDR_X16: u32 = 0xF940_0210;
    const BLR_X16: u32 = 0xD63F_0200;
    const BL: u32 = 0x9400_0000;
    const MOV_W0_1: u32 = 0x5280_0020;
    const MOV_W0_2: u32 = 0x5280_0040;
    const RET: u32 = 0xD65F_03C0;

    fn build_record_calling<'a>(
        insts: &[u32],
        first_outside: &str,
        second_func: &str,
        span_hi: u32,
        alloc: Alloc<'a>,
    ) -> crate::record::RecordBytes<'a> {
        with alloc = alloc {
            let mut e = Emitted::new_in(alloc);
            for &w in insts {
                e.code.extend_from_slice(&w.to_le_bytes());
            }
            let t_out = e.outside(first_outside);
            let t_fn = e.target(Target { space: Space::Func, symbol: Symbol::of_name(second_func) });
            e.relocs.push(Reloc { at: 0, in_relro: false, kind: RelocKind::GotPage21, target: t_out, addend: 0 });
            e.relocs.push(Reloc { at: 4, in_relro: false, kind: RelocKind::GotPageOff12, target: t_out, addend: 0 });
            e.relocs.push(Reloc { at: 12, in_relro: false, kind: RelocKind::Branch26, target: t_fn, addend: 0 });
            // Different source positions must be stripped from StencilDigest.
            e.positions.push(Position { at: 0, frame: OUTERMOST, span_lo: 0, span_hi });
            must_ok(declare(&mut e, &BasicDeclares));
            let sealed = must_ok(seal(e));
            encoded(&sealed, alloc)
        }
    }

    #[test]
    fn stencil_buffers_and_owned_names_are_released() {
        let counting = blaze_own::testing::Counting::new(blaze_own::testing::heap().alloc());
        let erased = blaze_own::Erased::new(&counting);
        let alloc = erased.handle();
        let code = [ADRP_X16, LDR_X16, BLR_X16, BL, MOV_W0_1, RET];
        let record = build_record_calling(&code, "outside", "helper", 10, alloc);
        let view = must_ok(read(record.as_slice()));
        let (stencil, params) = with alloc = alloc { must_ok(extract_stencil(view)) };
        drop(record);
        assert_eq!(params.get().targets[0].name.as_deref(), Some("outside"));
        drop(params);
        drop(stencil);
        counting.assert_empty();
    }

    #[test]
    fn internal_target_does_not_inherit_an_outside_name_for_the_same_symbol() {
        let alloc = blaze_own::testing::heap().alloc();
        let code = [ADRP_X16, LDR_X16, BLR_X16, BL, RET];
        let bytes = build_record_calling(&code, "same", "same", 1, alloc);
        let view = must_ok(read(bytes.as_slice()));
        let (_stencil, params) = with alloc = alloc { must_ok(extract_stencil(view)) };
        assert_eq!(params.get().targets[0].name.as_deref(), Some("same"));
        assert!(params.get().targets[1].name.is_none());
    }

    #[test]
    fn first_unrepresentable_target_does_not_alias_last_local_slot() {
        let alloc = blaze_own::testing::heap().alloc();
        let digest = |reuse_last: bool| with alloc = alloc {
            let mut e = Emitted::new_in(alloc);
            let limit = u32::from(LOCAL_OWN_RELRO);
            for i in 0..=limit {
                let mut symbol = [0u8; 32];
                symbol[..4].copy_from_slice(&i.to_be_bytes());
                let target = e.target(Target { space: Space::Func, symbol: Symbol(symbol) });
                if i == limit {
                    e.relro.extend_from_slice(&[0u8; 8]);
                    e.words.push(blaze_code::record::Word {
                        at: 0, target: if reuse_last { target - 1 } else { target }, addend: 0,
                    });
                } else {
                    e.code.extend_from_slice(&BL.to_le_bytes());
                    e.relocs.push(Reloc { at: i * 4, in_relro: false, kind: RelocKind::Branch26, target, addend: 0 });
                }
            }
            must_ok(declare(&mut e, &BasicDeclares));
            let bytes = encoded(&must_ok(seal(e)), alloc);
            let view = must_ok(read(bytes.as_slice()));
            let digest = stencil_digest(view);
            if reuse_last {
                let (stencil, _params) = must_ok(extract_stencil(view));
                assert_eq!(digest, stencil.get().digest());
            } else {
                assert!(matches!(extract_stencil(view), Err(FormError::TooLarge { .. })));
            }
            digest
        };
        assert_ne!(digest(true), digest(false));
    }

    #[test]
    fn large_stencil_digest_reuses_first_indices_and_releases_scratch() {
        let counting = blaze_own::testing::Counting::new(blaze_own::testing::heap().alloc());
        let erased = blaze_own::Erased::new(&counting);
        let alloc = erased.handle();
        with alloc = alloc {
            let mut e = Emitted::new_in(alloc);
            for i in 0..1026u32 {
                let mut symbol = [0u8; 32];
                symbol[..4].copy_from_slice(&i.min(1024).to_le_bytes());
                let target = e.target(Target { space: Space::Func, symbol: Symbol(symbol) });
                e.code.extend_from_slice(&BL.to_le_bytes());
                e.relocs.push(Reloc { at: i * 4, in_relro: false, kind: RelocKind::Branch26, target, addend: 0 });
            }
            must_ok(declare(&mut e, &BasicDeclares));
            let bytes = encoded(&must_ok(seal(e)), alloc);
            let view = must_ok(read(bytes.as_slice()));
            assert_eq!(view.targets(), 1025);
            let (stencil, params) = must_ok(extract_stencil(view));
            assert_eq!(params.get().targets.len(), 1025);
            assert_eq!(stencil.get().relocs[1025].local_target_idx, 1024);
            assert_eq!(stencil_digest(view), stencil.get().digest());
        };
        counting.assert_empty();
    }

    #[test]
    fn identical_text_calling_different_external_symbols_shares_stencil_digest() {
        let alloc = blaze_own::testing::heap().alloc();
        let code_a = [ADRP_X16, LDR_X16, BLR_X16, BL, MOV_W0_1, RET];
        let code_b = [ADRP_X16, LDR_X16, BLR_X16, BL, MOV_W0_2, RET];

        let rec_a = build_record_calling(&code_a, "foo_a", "helper_a", 10, alloc);
        let rec_b = build_record_calling(&code_a, "foo_b", "helper_b", 99, alloc);
        let rec_diff = build_record_calling(&code_b, "foo_a", "helper_a", 10, alloc);

        let view_a = must_ok(read(rec_a.as_slice()));
        let view_b = must_ok(read(rec_b.as_slice()));
        let view_diff = must_ok(read(rec_diff.as_slice()));

        let digest_a = with alloc = alloc { stencil_digest(view_a) };
        let digest_b = with alloc = alloc { stencil_digest(view_b) };
        let digest_diff = with alloc = alloc { stencil_digest(view_diff) };

        assert_eq!(digest_a, digest_b, "identical code with distinct callees must share StencilDigest");
        assert_ne!(digest_a, digest_diff, "different machine code must produce distinct StencilDigest");

        let (stencil_a, params_a) = with alloc = alloc { must_ok(extract_stencil(view_a)) };
        let (stencil_b, params_b) = with alloc = alloc { must_ok(extract_stencil(view_b)) };

        assert_eq!(stencil_a.get(), stencil_b.get(), "extracted FunctionStencils must be byte-for-byte identical");
        assert_eq!(stencil_a.get().digest(), digest_a, "FunctionStencil::digest must match stencil_digest");
        assert_eq!(stencil_b.get().digest(), digest_b);
        assert_ne!(params_a.get(), params_b.get(), "RelocParams must keep distinct concrete bindings");

        assert_eq!(params_a.get().targets.len(), 2);
        assert_eq!(params_b.get().targets.len(), 2);
        assert_eq!(params_a.get().targets[0].name.as_deref(), Some("foo_a"));
        assert_eq!(params_b.get().targets[0].name.as_deref(), Some("foo_b"));
        assert_eq!(params_a.get().targets[1].target, Target { space: Space::Func, symbol: Symbol::of_name("helper_a") });
        assert_eq!(params_b.get().targets[1].target, Target { space: Space::Func, symbol: Symbol::of_name("helper_b") });
        // Normalized first-appearance local target indices: GOT pair -> 0, Branch26 -> 1.
        assert_eq!(stencil_a.get().relocs.len(), 3);
        assert_eq!(stencil_a.get().relocs[0].local_target_idx, 0);
        assert_eq!(stencil_a.get().relocs[1].local_target_idx, 0);
        assert_eq!(stencil_a.get().relocs[2].local_target_idx, 1);
    }

    #[test]
    fn zero_cow_text_hygiene_accepts_pc_rel_and_got_and_rejects_in_text_mutations() {
        let alloc = blaze_own::testing::heap().alloc();
        let code = [ADRP_X16, LDR_X16, BLR_X16, BL, MOV_W0_1, RET];
        let clean_bytes = build_record_calling(&code, "foo_a", "helper_a", 10, alloc);
        let clean_view = must_ok(read(clean_bytes.as_slice()));
        assert!(is_clean_zero_cow_text(clean_view));

        // Direct Abs64 relocation in `.text` violates zero-COW hygiene.
        assert!(!is_clean_zero_cow_reloc(Reloc {
            at: 0,
            in_relro: false,
            kind: RelocKind::Abs64,
            target: 0,
            addend: 0,
        }));
        // Abs64 inside `.relro` is permitted (mutates relro, not `.text`).
        assert!(is_clean_zero_cow_reloc(Reloc {
            at: 0,
            in_relro: true,
            kind: RelocKind::Abs64,
            target: 0,
            addend: 0,
        }));

        // Unresolved `PositionPart::Code` slot mutates `.text` bytes per instantiation -> rejected.
        let mut e = Emitted::new_in(alloc);
        with alloc = alloc {
            e.code.extend_from_slice(&RET.to_le_bytes());
            e.code.extend_from_slice(&[0u8; 4]);
            e.position_slots.push(PositionRow {
                part: PositionPart::Code,
                at: 4,
                item: 0x42,
                site: 1,
                field: PositionField::Line,
            });
        }
        let sealed = must_ok(seal(e));
        let pos_bytes = encoded(&sealed, alloc);
        let pos_view = must_ok(read(pos_bytes.as_slice()));
        assert!(!is_clean_zero_cow_text(pos_view));
    }
}
