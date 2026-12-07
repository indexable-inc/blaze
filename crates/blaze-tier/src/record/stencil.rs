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
use blaze_own::{AString, AVec, Alloc, String, Vec};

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
pub struct FunctionStencil<'a> {
    pub code: AVec<'a, u8>,
    pub relro: AVec<'a, u8>,
    pub relocs: AVec<'a, RelocSlot>,
    pub relro_words: AVec<'a, RelocSlot>,
    pub is_x86_64: bool,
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

#[inline]
fn usize_to_u16_capped(n: usize) -> u16 {
    let capped = n.min(usize::from(LOCAL_OWN_RELRO - 1));
    let bytes = capped.to_le_bytes();
    u16::from_le_bytes([bytes[0], bytes[1]])
}

impl FunctionStencil<'_> {
    /// Computes the canonical [`StencilDigest`] of this stencil, guaranteed equal to
    /// [`stencil_digest`] on the originating [`RecordView`].
    pub fn digest(&self) -> StencilDigest {
        let mut h = Hasher::new(STENCIL_DIGEST_DOMAIN);
        hash_stencil_header(&mut h, self.is_x86_64, self.code.as_slice(), self.relro.as_slice());
        let relocs_len = usize_to_u64(self.relocs.len());
        h.update(&relocs_len.to_le_bytes());
        for slot in self.relocs.iter() {
            hash_reloc_slot(&mut h, *slot);
        }
        let words_len = usize_to_u64(self.relro_words.len());
        h.update(&words_len.to_le_bytes());
        for slot in self.relro_words.iter() {
            hash_word_slot(&mut h, slot.offset, slot.local_target_idx, slot.addend);
        }
        StencilDigest(h.finish().0)
    }
}

/// One concrete external target binding for a [`FunctionStencil`] local target slot.
#[derive(PartialEq, Eq, Debug)]
pub struct RelocParam<'a> {
    pub target: Target,
    /// C symbol name when `target.space` is `Space::Outside` or `Space::WeakOutside`.
    pub name: Option<AString<'a>>,
}

/// Dense table of concrete external target bindings indexed by [`RelocSlot::local_target_idx`].
#[derive(PartialEq, Eq, Debug)]
pub struct RelocParams<'a> {
    pub targets: AVec<'a, RelocParam<'a>>,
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
fn hash_reloc_slot(h: &mut Hasher, slot: RelocSlot) {
    let (kind_tag, scale) = kind_byte(slot.kind);
    h.update(&slot.offset.to_le_bytes());
    h.update(&[kind_tag, scale]);
    h.update(&slot.local_target_idx.to_le_bytes());
    h.update(&slot.addend.to_le_bytes());
}

#[inline]
fn hash_word_slot(h: &mut Hasher, offset: u32, local_target_idx: u16, addend: i64) {
    h.update(&offset.to_le_bytes());
    h.update(&local_target_idx.to_le_bytes());
    h.update(&addend.to_le_bytes());
}

/// Extracts the canonical [`FunctionStencil`] and concrete [`RelocParams`] from `view` into `alloc`.
///
/// External target indices are renumbered densely (`0, 1, 2, ...`) in canonical first-appearance
/// order across `view.relocs()` followed by `view.words()`, stripping concrete symbol IDs, C names,
/// and source positions from the stencil.
pub fn extract_stencil<'a>(
    view: RecordView<'_>,
    alloc: Alloc<'a>,
) -> Result<(FunctionStencil<'a>, RelocParams<'a>), FormError> {
    let mut code: AVec<'a, u8> = Vec::with_capacity_in(view.code().len(), alloc);
    code.extend_from_slice(view.code());
    let mut relro: AVec<'a, u8> = Vec::with_capacity_in(view.relro().len(), alloc);
    relro.extend_from_slice(view.relro());

    let n_relocs = view.relocs();
    let n_words = view.words();
    let mut relocs: AVec<'a, RelocSlot> = Vec::with_capacity_in(n_relocs, alloc);
    let mut relro_words: AVec<'a, RelocSlot> = Vec::with_capacity_in(n_words, alloc);
    let mut remap: AVec<'_, u16> = Vec::from_elem_in(LOCAL_OWN_CODE, view.targets(), alloc);
    let mut targets: AVec<'a, RelocParam<'a>> = Vec::new_in(alloc);

    let mut intern_target = |at: u32, raw_target: u32| -> Result<u16, FormError> {
        match raw_target {
            OWN_CODE => Ok(LOCAL_OWN_CODE),
            OWN_RELRO => Ok(LOCAL_OWN_RELRO),
            index => {
                let Ok(idx) = usize::try_from(index) else {
                    return Err(FormError::NoSuchTarget { at, target: index });
                };
                let Some(&existing) = remap.get(idx) else {
                    return Err(FormError::NoSuchTarget { at, target: index });
                };
                if existing != LOCAL_OWN_CODE {
                    return Ok(existing);
                }
                let next = targets.len();
                if next >= usize::from(LOCAL_OWN_RELRO) {
                    return Err(FormError::TooLarge { what: "stencil local target table" });
                }
                let local_idx = u16::try_from(next)
                    .map_err(|_| FormError::TooLarge { what: "stencil local target table" })?;
                if let Some(slot) = remap.get_mut(idx) {
                    *slot = local_idx;
                }
                let target = view.target(idx);
                let name = view.name(target.symbol).map(|s| {
                    let mut owned = String::with_capacity_in(s.len(), alloc);
                    owned.push_str(s);
                    owned
                });
                targets.push(RelocParam { target, name });
                Ok(local_idx)
            }
        }
    };

    for i in 0..n_relocs {
        let r = view.reloc(i);
        let local_target_idx = intern_target(r.at, r.target)?;
        relocs.push(RelocSlot { offset: r.at, kind: r.kind, local_target_idx, addend: r.addend });
    }
    for i in 0..n_words {
        let w = view.word(i);
        let local_target_idx = intern_target(w.at, w.target)?;
        relro_words.push(RelocSlot {
            offset: w.at,
            kind: RelocKind::Abs64,
            local_target_idx,
            addend: w.addend,
        });
    }

    Ok((
        FunctionStencil { code, relro, relocs, relro_words, is_x86_64: view.is_x86_64() },
        RelocParams { targets },
    ))
}

#[inline]
fn stream_raw_target(view: &RecordView<'_>, pos: usize) -> u32 {
    let n_relocs = view.relocs();
    if pos < n_relocs {
        view.reloc(pos).target
    } else {
        view.word(pos - n_relocs).target
    }
}

fn normalize_stream_target(
    view: &RecordView<'_>,
    seen: &mut [u32; 512],
    seen_len: &mut usize,
    pos: usize,
    raw: u32,
) -> u16 {
    match raw {
        OWN_CODE => LOCAL_OWN_CODE,
        OWN_RELRO => LOCAL_OWN_RELRO,
        target => {
            if let Some(prefix) = seen.get(..*seen_len) {
                for (i, &prev) in prefix.iter().enumerate() {
                    if prev == target {
                        return usize_to_u16_capped(i);
                    }
                }
            }
            if *seen_len < seen.len() {
                let idx = *seen_len;
                if let Some(slot) = seen.get_mut(idx) {
                    *slot = target;
                    *seen_len = idx + 1;
                }
                return usize_to_u16_capped(idx);
            }
            // Rare fallback for functions calling > 512 distinct external targets: compute the
            // exact first-appearance ordinal without heap allocation.
            let mut first_pos = pos;
            for k in 0..pos {
                if stream_raw_target(view, k) == target {
                    first_pos = k;
                    break;
                }
            }
            let mut extra = 0usize;
            for k in 0..first_pos {
                let t = stream_raw_target(view, k);
                if t == OWN_CODE || t == OWN_RELRO || seen.contains(&t) {
                    continue;
                }
                let mut earlier = false;
                for m in 0..k {
                    if stream_raw_target(view, m) == t {
                        earlier = true;
                        break;
                    }
                }
                if !earlier {
                    extra = extra.saturating_add(1);
                }
            }
            let ordinal = seen.len().saturating_add(extra).min(usize::from(LOCAL_OWN_RELRO - 1));
            usize_to_u16_capped(ordinal)
        }
    }
}

/// Computes the canonical [`StencilDigest`] of `view` directly with zero heap allocation.
///
/// Hashes `.text`, `.relro`, `is_x86_64`, and first-appearance-normalized local relocation /
/// relro-word slots, stripping concrete external symbol IDs, C names, and source positions.
pub fn stencil_digest(view: RecordView<'_>) -> StencilDigest {
    let mut h = Hasher::new(STENCIL_DIGEST_DOMAIN);
    hash_stencil_header(&mut h, view.is_x86_64(), view.code(), view.relro());

    let mut seen = [0u32; 512];
    let mut seen_len = 0usize;

    let n_relocs = view.relocs();
    h.update(&usize_to_u64(n_relocs).to_le_bytes());
    for i in 0..n_relocs {
        let r = view.reloc(i);
        let local_target_idx = normalize_stream_target(&view, &mut seen, &mut seen_len, i, r.target);
        hash_reloc_slot(&mut h, RelocSlot { offset: r.at, kind: r.kind, local_target_idx, addend: r.addend });
    }

    let n_words = view.words();
    h.update(&usize_to_u64(n_words).to_le_bytes());
    for i in 0..n_words {
        let w = view.word(i);
        let local_target_idx =
            normalize_stream_target(&view, &mut seen, &mut seen_len, n_relocs + i, w.target);
        hash_word_slot(&mut h, w.at, local_target_idx, w.addend);
    }

    StencilDigest(h.finish().0)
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
    use blaze_own::{AVec, Alloc, Vec};

    use super::*;
    use crate::record::{BasicDeclares, Emitted, Position, OUTERMOST, declare, encode, read, seal};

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
    ) -> AVec<'a, u8> {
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
        declare(&mut e, &BasicDeclares).unwrap();
        let sealed = seal(e).unwrap();
        let mut out = Vec::new_in(alloc);
        encode(&sealed, &mut out);
        out
    }

    #[test]
    fn identical_text_calling_different_external_symbols_shares_stencil_digest() {
        let alloc = blaze_own::testing::heap().alloc();
        let code_a = [ADRP_X16, LDR_X16, BLR_X16, BL, MOV_W0_1, RET];
        let code_b = [ADRP_X16, LDR_X16, BLR_X16, BL, MOV_W0_2, RET];

        let rec_a = build_record_calling(&code_a, "foo_a", "helper_a", 10, alloc);
        let rec_b = build_record_calling(&code_a, "foo_b", "helper_b", 99, alloc);
        let rec_diff = build_record_calling(&code_b, "foo_a", "helper_a", 10, alloc);

        let view_a = read(&rec_a).unwrap();
        let view_b = read(&rec_b).unwrap();
        let view_diff = read(&rec_diff).unwrap();

        let digest_a = stencil_digest(view_a);
        let digest_b = stencil_digest(view_b);
        let digest_diff = stencil_digest(view_diff);

        assert_eq!(digest_a, digest_b, "identical code with distinct callees must share StencilDigest");
        assert_ne!(digest_a, digest_diff, "different machine code must produce distinct StencilDigest");

        let (stencil_a, params_a) = extract_stencil(view_a, alloc).unwrap();
        let (stencil_b, params_b) = extract_stencil(view_b, alloc).unwrap();

        assert_eq!(stencil_a, stencil_b, "extracted FunctionStencils must be byte-for-byte identical");
        assert_eq!(stencil_a.digest(), digest_a, "FunctionStencil::digest must match stencil_digest");
        assert_eq!(stencil_b.digest(), digest_b);
        assert_ne!(params_a, params_b, "RelocParams must keep distinct concrete bindings");

        assert_eq!(params_a.targets.len(), 2);
        assert_eq!(params_b.targets.len(), 2);
        assert_eq!(params_a.targets[0].name.as_deref(), Some("foo_a"));
        assert_eq!(params_b.targets[0].name.as_deref(), Some("foo_b"));
        assert_eq!(params_a.targets[1].target, Target { space: Space::Func, symbol: Symbol::of_name("helper_a") });
        assert_eq!(params_b.targets[1].target, Target { space: Space::Func, symbol: Symbol::of_name("helper_b") });
        // Normalized first-appearance local target indices: GOT pair -> 0, Branch26 -> 1.
        assert_eq!(stencil_a.relocs.len(), 3);
        assert_eq!(stencil_a.relocs[0].local_target_idx, 0);
        assert_eq!(stencil_a.relocs[1].local_target_idx, 0);
        assert_eq!(stencil_a.relocs[2].local_target_idx, 1);
    }

    #[test]
    fn zero_cow_text_hygiene_accepts_pc_rel_and_got_and_rejects_in_text_mutations() {
        let alloc = blaze_own::testing::heap().alloc();
        let code = [ADRP_X16, LDR_X16, BLR_X16, BL, MOV_W0_1, RET];
        let clean_bytes = build_record_calling(&code, "foo_a", "helper_a", 10, alloc);
        let clean_view = read(&clean_bytes).unwrap();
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
        e.code.extend_from_slice(&RET.to_le_bytes());
        e.code.extend_from_slice(&[0u8; 4]);
        e.position_slots.push(PositionRow {
            part: PositionPart::Code,
            at: 4,
            item: 0x42,
            site: 1,
            field: PositionField::Line,
        });
        let sealed = seal(e).unwrap();
        let mut pos_bytes = Vec::new_in(alloc);
        encode(&sealed, &mut pos_bytes);
        let pos_view = read(&pos_bytes).unwrap();
        assert!(!is_clean_zero_cow_text(pos_view));
    }
}
