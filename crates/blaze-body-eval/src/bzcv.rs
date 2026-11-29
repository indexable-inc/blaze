//! `BZCV01` — canonical self-contained constant value record (`ConstValueRecord`) with canonical
//! `Symbol` relocations (`Local | Static | FnInstance | Vtable`), deterministic little-endian
//! framing, strict bounds/overlap verification, and `DataRecord` bridge helpers.
//!
//! Layout (little-endian, `#![no_std]`, `#![forbid(unsafe_code)]`, 100% deterministic):
//! ```text
//! Header (28 bytes):
//!   magic:         [u8; 8]  = b"BZCV01\0\0"
//!   version:       u32      = 1
//!   flags:         u32      = 0
//!   alloc_count:   u32
//!   reloc_count:   u32
//!   str_bytes_len: u32
//! Alloc table (`alloc_count` * 16 bytes):
//!   bytes_off:   u32  (offset into payload bytes blob)
//!   bytes_len:   u32
//!   reloc_start: u32  (index into reloc table)
//!   reloc_len:   u32  (low 24 bits = reloc count, bits 24..30 = align log2, bit 31 = mutable)
//! Reloc table (`reloc_count` * 72 bytes):
//!   offset:    u32  (byte offset within owning allocation, must satisfy offset + 8 <= bytes_len)
//!   kind:      u8   (0 = Local, 1 = Static, 2 = FnInstance, 3 = Vtable)
//!   _pad0:     u8   (0)
//!   _pad1:     u16  (0)
//!   addend:    i64
//!   id_a:      [u8; 16] (Local: u32 LE + 12 zeros; Static: ItemKey LE; Fn/Vtable: ContentId low 16)
//!   id_b:      [u8; 16] (Fn/Vtable: ContentId high 16; Local/Static: zeros)
//!   aux_item:  [u8; 16] (FnInstance: ItemKey LE; others: zeros)
//!   sym_start: u32  (offset into str_bytes)
//!   sym_len:   u32
//! Payload bytes blob (concatenated alloc bytes)
//! Symbol UTF-8 strings blob (`str_bytes_len` bytes)
//! ```

use core::alloc::Allocator;

use blaze_build::vtable::VtableKey;
use blaze_build::InstanceKey;
use blaze_consteval::{DataAlloc, DataRecord, DataReloc, DataTarget};
use blaze_ids::ContentId;
use blaze_own::Vec;
use blaze_typeck::ItemKey;

/// Magic bytes of a `BZCV01` constant value record.
pub const BZCV_MAGIC: [u8; 8] = *b"BZCV01\0\0";

/// Current `BZCV01` format version.
pub const BZCV_VERSION: u32 = 1;

const HEADER_BYTES: usize = 28;
const ALLOC_ROW_BYTES: usize = 16;
const RELOC_ROW_BYTES: usize = 72;
const RELOC_COUNT_MASK: u32 = 0x00ff_ffff;
const ALIGN_SHIFT: u32 = 24;
const ALIGN_MASK: u32 = 0x3f;
const MUTABLE_BIT: u32 = 1u32 << 31;

/// Canonical relocation symbol in a `BZCV01` constant value record.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BzcvSymbol<'a> {
    /// Another allocation inside the same `BZCV01` record (by index `0..alloc_count`).
    Local(u32),
    /// A static item by its [`ItemKey`].
    Static(ItemKey),
    /// A monomorphized function instance with its canonical [`InstanceKey`], item key, and symbol name.
    FnInstance {
        key: InstanceKey,
        item: ItemKey,
        symbol: &'a str,
    },
    /// A vtable with its canonical [`VtableKey`] and descriptor string.
    Vtable {
        key: VtableKey,
        desc: &'a str,
    },
}

/// One relocation entry inside an allocation of a `BZCV01` record.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct BzcvReloc<'a> {
    pub offset: u32,
    pub addend: i64,
    pub symbol: BzcvSymbol<'a>,
}

/// One allocation input for [`encode`].
#[derive(Clone, Copy, Debug)]
pub struct BzcvAllocInput<'a> {
    pub bytes: &'a [u8],
    pub align: u8,
    pub mutable: bool,
    pub relocs: &'a [BzcvReloc<'a>],
}

/// Why a `BZCV01` buffer failed encoding or verification.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BzcvError {
    Truncated,
    BadMagic { found: [u8; 8] },
    BadVersion { found: u32, want: u32 },
    BadFlags { found: u32 },
    EmptyRecord,
    SizeOverflow,
    BadAllocRange { alloc: u32 },
    BadRelocKind { reloc: u32, kind: u8 },
    BadRelocPadding { reloc: u32 },
    RelocOutOfBounds { alloc: u32, reloc: u32, offset: u32, len: u32 },
    RelocUnsortedOrOverlapping { alloc: u32, reloc: u32 },
    LocalTargetOutOfBounds { alloc: u32, reloc: u32, target: u32, count: u32 },
    BadSymbolUtf8 { reloc: u32 },
    TrailingBytes { extra: usize },
}

/// Zero-copy verified view of an opened `BZCV01` buffer.
#[derive(Clone, Copy, Debug)]
pub struct VerifiedBzcv<'b> {
    bytes: &'b [u8],
    alloc_count: u32,
    reloc_count: u32,
    allocs_off: usize,
    relocs_off: usize,
    payload_off: usize,
    payload_len: usize,
    strings_off: usize,
    strings_len: usize,
}

impl<'b> VerifiedBzcv<'b> {
    /// Number of allocations (allocation 0 is the root value).
    #[inline]
    pub const fn alloc_count(&self) -> u32 {
        self.alloc_count
    }

    /// Total number of relocations across all allocations.
    #[inline]
    pub const fn reloc_count(&self) -> u32 {
        self.reloc_count
    }

    /// Canonical BLAKE3 content key of this verified `BZCV01` buffer.
    pub fn content_id(&self) -> ContentId {
        ContentId::of("blaze-body-eval.bzcv01.v1", self.bytes)
    }

    /// Raw bytes of allocation `index`.
    pub fn alloc_bytes(&self, index: u32) -> Option<&'b [u8]> {
        let (off, len, _, _, _, _) = self.alloc_header(index)?;
        let start = self.payload_off.checked_add(usize::try_from(off).ok()?)?;
        let end = start.checked_add(usize::try_from(len).ok()?)?;
        self.bytes.get(start..end)
    }

    /// Alignment (log2) and mutability of allocation `index`.
    pub fn alloc_meta(&self, index: u32) -> Option<(u8, bool)> {
        let (_, _, _, _, align, mutable) = self.alloc_header(index)?;
        Some((align, mutable))
    }

    /// Number of relocations on allocation `index`.
    pub fn alloc_reloc_count(&self, index: u32) -> Option<u32> {
        let (_, _, _, rlen, _, _) = self.alloc_header(index)?;
        Some(rlen)
    }

    /// Decodes relocation `reloc_in_alloc` (`0..alloc_reloc_count(index)`) of allocation `index`.
    pub fn alloc_reloc(&self, index: u32, reloc_in_alloc: u32) -> Option<BzcvReloc<'b>> {
        let (_, _, rstart, rlen, _, _) = self.alloc_header(index)?;
        if reloc_in_alloc >= rlen {
            return None;
        }
        self.decode_reloc(rstart.checked_add(reloc_in_alloc)?)
    }

    /// Converts this verified `BZCV01` record into `blaze_consteval::DataRecord` in `alloc`.
    pub fn to_data_record<A: Allocator + Copy>(&self, alloc: A) -> Result<DataRecord<A>, BzcvError> {
        let cap = usize::try_from(self.alloc_count).map_err(|_| BzcvError::SizeOverflow)?;
        let mut allocs = crate::data_vec::<DataAlloc<A>, _>(cap, alloc);
        for i in 0..self.alloc_count {
            let raw = self.alloc_bytes(i).ok_or(BzcvError::BadAllocRange { alloc: i })?;
            let (align, mutable) = self.alloc_meta(i).ok_or(BzcvError::BadAllocRange { alloc: i })?;
            let rcount = self.alloc_reloc_count(i).ok_or(BzcvError::BadAllocRange { alloc: i })?;
            let mut bytes = crate::data_vec::<u8, _>(raw.len(), alloc);
            bytes.extend_from_slice(raw);
            let mut relocs = crate::data_vec::<DataReloc, _>(usize::try_from(rcount).unwrap_or(0), alloc);
            for r in 0..rcount {
                let rel = self.alloc_reloc(i, r).ok_or(BzcvError::BadAllocRange { alloc: i })?;
                let target = match rel.symbol {
                    BzcvSymbol::Local(t) => DataTarget::Local(t),
                    BzcvSymbol::Static(k) => DataTarget::Static(k),
                    BzcvSymbol::FnInstance { key, .. } => DataTarget::Fn(key),
                    BzcvSymbol::Vtable { key, .. } => DataTarget::Vtable(key),
                };
                relocs.push(DataReloc { offset: rel.offset, target });
            }
            allocs.push(DataAlloc { bytes, align, mutable, relocs });
        }
        Ok(DataRecord { allocs })
    }

    fn alloc_header(&self, index: u32) -> Option<(u32, u32, u32, u32, u8, bool)> {
        if index >= self.alloc_count {
            return None;
        }
        let off = self.allocs_off.checked_add(usize::try_from(index).ok()?.checked_mul(ALLOC_ROW_BYTES)?)?;
        let bytes_off = read_u32(self.bytes, off)?;
        let bytes_len = read_u32(self.bytes, off + 4)?;
        let reloc_start = read_u32(self.bytes, off + 8)?;
        let packed = read_u32(self.bytes, off + 12)?;
        let reloc_len = packed & RELOC_COUNT_MASK;
        let align = u8::try_from((packed >> ALIGN_SHIFT) & ALIGN_MASK).ok()?;
        let mutable = (packed & MUTABLE_BIT) != 0;
        Some((bytes_off, bytes_len, reloc_start, reloc_len, align, mutable))
    }

    fn decode_reloc(&self, idx: u32) -> Option<BzcvReloc<'b>> {
        if idx >= self.reloc_count {
            return None;
        }
        let off = self.relocs_off.checked_add(usize::try_from(idx).ok()?.checked_mul(RELOC_ROW_BYTES)?)?;
        let offset = read_u32(self.bytes, off)?;
        let kind = *self.bytes.get(off + 4)?;
        let addend = read_i64(self.bytes, off + 8)?;
        let id_a = read_arr16(self.bytes, off + 16)?;
        let id_b = read_arr16(self.bytes, off + 32)?;
        let aux_item = read_arr16(self.bytes, off + 48)?;
        let sym_start = read_u32(self.bytes, off + 64)?;
        let sym_len = read_u32(self.bytes, off + 68)?;
        let s_start = self.strings_off.checked_add(usize::try_from(sym_start).ok()?)?;
        let s_end = s_start.checked_add(usize::try_from(sym_len).ok()?)?;
        if s_end > self.strings_off.checked_add(self.strings_len)? {
            return None;
        }
        let sym_str = core::str::from_utf8(self.bytes.get(s_start..s_end)?).ok()?;
        let symbol = match kind {
            0 => BzcvSymbol::Local(u32::from_le_bytes([id_a[0], id_a[1], id_a[2], id_a[3]])),
            1 => BzcvSymbol::Static(ItemKey(u128::from_le_bytes(id_a))),
            2 => {
                let mut cid = [0u8; 32];
                cid[..16].copy_from_slice(&id_a);
                cid[16..].copy_from_slice(&id_b);
                BzcvSymbol::FnInstance {
                    key: InstanceKey(ContentId(cid)),
                    item: ItemKey(u128::from_le_bytes(aux_item)),
                    symbol: sym_str,
                }
            }
            3 => {
                let mut cid = [0u8; 32];
                cid[..16].copy_from_slice(&id_a);
                cid[16..].copy_from_slice(&id_b);
                BzcvSymbol::Vtable {
                    key: VtableKey(ContentId(cid)),
                    desc: sym_str,
                }
            }
            _ => return None,
        };
        Some(BzcvReloc { offset, addend, symbol })
    }
}

/// Encodes `allocs` into one canonical, deterministic `BZCV01` byte buffer in `alloc`.
pub fn encode<A: Allocator + Copy>(
    allocs: &[BzcvAllocInput<'_>],
    alloc: A,
) -> Result<Vec<u8, A>, BzcvError> {
    if allocs.is_empty() {
        return Err(BzcvError::EmptyRecord);
    }
    let alloc_count = u32::try_from(allocs.len()).map_err(|_| BzcvError::SizeOverflow)?;
    let mut total_relocs: usize = 0;
    let mut total_payload: usize = 0;
    let mut total_strings: usize = 0;
    for (ai, a) in allocs.iter().enumerate() {
        let ai_u32 = u32::try_from(ai).map_err(|_| BzcvError::SizeOverflow)?;
        if a.relocs.len() > usize::try_from(RELOC_COUNT_MASK).unwrap_or(usize::MAX) || u32::from(a.align) > ALIGN_MASK {
            return Err(BzcvError::SizeOverflow);
        }
        let alen = u32::try_from(a.bytes.len()).map_err(|_| BzcvError::SizeOverflow)?;
        let mut prev_end: Option<u32> = None;
        for (ri, r) in a.relocs.iter().enumerate() {
            let ri_u32 = u32::try_from(ri).map_err(|_| BzcvError::SizeOverflow)?;
            let rend = r.offset.checked_add(8).ok_or(BzcvError::RelocOutOfBounds {
                alloc: ai_u32,
                reloc: ri_u32,
                offset: r.offset,
                len: alen,
            })?;
            if rend > alen {
                return Err(BzcvError::RelocOutOfBounds {
                    alloc: ai_u32,
                    reloc: ri_u32,
                    offset: r.offset,
                    len: alen,
                });
            }
            if let Some(pe) = prev_end
                && r.offset < pe
            {
                return Err(BzcvError::RelocUnsortedOrOverlapping { alloc: ai_u32, reloc: ri_u32 });
            }
            prev_end = Some(rend);
            match r.symbol {
                BzcvSymbol::Local(t) if t >= alloc_count => {
                    return Err(BzcvError::LocalTargetOutOfBounds {
                        alloc: ai_u32,
                        reloc: ri_u32,
                        target: t,
                        count: alloc_count,
                    });
                }
                BzcvSymbol::FnInstance { symbol, .. } => {
                    total_strings = total_strings.checked_add(symbol.len()).ok_or(BzcvError::SizeOverflow)?;
                }
                BzcvSymbol::Vtable { desc, .. } => {
                    total_strings = total_strings.checked_add(desc.len()).ok_or(BzcvError::SizeOverflow)?;
                }
                BzcvSymbol::Local(_) | BzcvSymbol::Static(_) => {}
            }
        }
        total_relocs = total_relocs.checked_add(a.relocs.len()).ok_or(BzcvError::SizeOverflow)?;
        total_payload = total_payload.checked_add(a.bytes.len()).ok_or(BzcvError::SizeOverflow)?;
    }

    let reloc_count = u32::try_from(total_relocs).map_err(|_| BzcvError::SizeOverflow)?;
    let str_bytes_len = u32::try_from(total_strings).map_err(|_| BzcvError::SizeOverflow)?;
    let total_size = HEADER_BYTES
        .checked_add(allocs.len().checked_mul(ALLOC_ROW_BYTES).ok_or(BzcvError::SizeOverflow)?)
        .and_then(|n| n.checked_add(total_relocs.checked_mul(RELOC_ROW_BYTES)?))
        .and_then(|n| n.checked_add(total_payload))
        .and_then(|n| n.checked_add(total_strings))
        .ok_or(BzcvError::SizeOverflow)?;

    let mut out: Vec<u8, A> = Vec::with_capacity_in(total_size, alloc);
    out.extend_from_slice(&BZCV_MAGIC);
    out.extend_from_slice(&BZCV_VERSION.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(&alloc_count.to_le_bytes());
    out.extend_from_slice(&reloc_count.to_le_bytes());
    out.extend_from_slice(&str_bytes_len.to_le_bytes());

    let mut cur_payload: u32 = 0;
    let mut cur_reloc: u32 = 0;
    for a in allocs {
        let len = u32::try_from(a.bytes.len()).map_err(|_| BzcvError::SizeOverflow)?;
        let rlen = u32::try_from(a.relocs.len()).map_err(|_| BzcvError::SizeOverflow)?;
        let packed = rlen | (u32::from(a.align) << ALIGN_SHIFT) | if a.mutable { MUTABLE_BIT } else { 0 };
        out.extend_from_slice(&cur_payload.to_le_bytes());
        out.extend_from_slice(&len.to_le_bytes());
        out.extend_from_slice(&cur_reloc.to_le_bytes());
        out.extend_from_slice(&packed.to_le_bytes());
        cur_payload = cur_payload.checked_add(len).ok_or(BzcvError::SizeOverflow)?;
        cur_reloc = cur_reloc.checked_add(rlen).ok_or(BzcvError::SizeOverflow)?;
    }

    let mut cur_str: u32 = 0;
    for a in allocs {
        for r in a.relocs {
            let (kind, id_a, id_b, aux_item, s_start, s_len) = match r.symbol {
                BzcvSymbol::Local(t) => {
                    let mut a16 = [0u8; 16];
                    a16[..4].copy_from_slice(&t.to_le_bytes());
                    (0u8, a16, [0u8; 16], [0u8; 16], 0u32, 0u32)
                }
                BzcvSymbol::Static(k) => (1u8, k.0.to_le_bytes(), [0u8; 16], [0u8; 16], 0u32, 0u32),
                BzcvSymbol::FnInstance { key, item, symbol } => {
                    let mut a16 = [0u8; 16];
                    let mut b16 = [0u8; 16];
                    a16.copy_from_slice(&key.0.0[..16]);
                    b16.copy_from_slice(&key.0.0[16..]);
                    let slen = u32::try_from(symbol.len()).map_err(|_| BzcvError::SizeOverflow)?;
                    let start = cur_str;
                    cur_str = cur_str.checked_add(slen).ok_or(BzcvError::SizeOverflow)?;
                    (2u8, a16, b16, item.0.to_le_bytes(), start, slen)
                }
                BzcvSymbol::Vtable { key, desc } => {
                    let mut a16 = [0u8; 16];
                    let mut b16 = [0u8; 16];
                    a16.copy_from_slice(&key.0.0[..16]);
                    b16.copy_from_slice(&key.0.0[16..]);
                    let slen = u32::try_from(desc.len()).map_err(|_| BzcvError::SizeOverflow)?;
                    let start = cur_str;
                    cur_str = cur_str.checked_add(slen).ok_or(BzcvError::SizeOverflow)?;
                    (3u8, a16, b16, [0u8; 16], start, slen)
                }
            };
            out.extend_from_slice(&r.offset.to_le_bytes());
            out.extend_from_slice(&[kind, 0, 0, 0]);
            out.extend_from_slice(&r.addend.to_le_bytes());
            out.extend_from_slice(&id_a);
            out.extend_from_slice(&id_b);
            out.extend_from_slice(&aux_item);
            out.extend_from_slice(&s_start.to_le_bytes());
            out.extend_from_slice(&s_len.to_le_bytes());
        }
    }

    for a in allocs {
        out.extend_from_slice(a.bytes);
    }
    for a in allocs {
        for r in a.relocs {
            match r.symbol {
                BzcvSymbol::FnInstance { symbol, .. } => out.extend_from_slice(symbol.as_bytes()),
                BzcvSymbol::Vtable { desc, .. } => out.extend_from_slice(desc.as_bytes()),
                BzcvSymbol::Local(_) | BzcvSymbol::Static(_) => {}
            }
        }
    }
    Ok(out)
}

/// Encodes a [`DataRecord`] into canonical `BZCV01` bytes in `alloc`.
pub fn encode_data_record<A: Allocator + Copy, DA: Allocator>(
    record: &DataRecord<DA>,
    alloc: A,
) -> Result<Vec<u8, A>, BzcvError> {
    let mut all_relocs: Vec<BzcvReloc<'static>, A> = Vec::new_in(alloc);
    let mut ranges: Vec<(usize, usize), A> = Vec::with_capacity_in(record.allocs.len(), alloc);
    for a in record.allocs.iter() {
        let start = all_relocs.len();
        for r in a.relocs.iter() {
            let off = usize::try_from(r.offset).map_err(|_| BzcvError::SizeOverflow)?;
            let addend = a
                .bytes
                .get(off..off + 8)
                .and_then(|s| s.try_into().ok())
                .map_or(0i64, i64::from_le_bytes);
            let symbol = match r.target {
                DataTarget::Local(t) => BzcvSymbol::Local(t),
                DataTarget::Static(k) => BzcvSymbol::Static(k),
                DataTarget::Fn(key) => BzcvSymbol::FnInstance { key, item: ItemKey(0), symbol: "" },
                DataTarget::Vtable(key) => BzcvSymbol::Vtable { key, desc: "" },
            };
            all_relocs.push(BzcvReloc { offset: r.offset, addend, symbol });
        }
        let end = all_relocs.len();
        if let Some(slice) = all_relocs.get_mut(start..end) {
            slice.sort_unstable_by_key(|r| r.offset);
        }
        ranges.push((start, end));
    }
    let mut inputs: Vec<BzcvAllocInput<'_>, A> = Vec::with_capacity_in(record.allocs.len(), alloc);
    for (a, &(s, e)) in record.allocs.iter().zip(ranges.iter()) {
        inputs.push(BzcvAllocInput {
            bytes: &a.bytes,
            align: a.align,
            mutable: a.mutable,
            relocs: all_relocs.get(s..e).unwrap_or(&[]),
        });
    }
    encode(&inputs, alloc)
}

/// Opens and strictly verifies a `BZCV01` buffer in place with zero heap allocations.
pub fn decode(bytes: &[u8]) -> Result<VerifiedBzcv<'_>, BzcvError> {
    if bytes.len() < HEADER_BYTES {
        return Err(BzcvError::Truncated);
    }
    let mut magic = [0u8; 8];
    magic.copy_from_slice(&bytes[..8]);
    if magic != BZCV_MAGIC {
        return Err(BzcvError::BadMagic { found: magic });
    }
    let version = read_u32(bytes, 8).ok_or(BzcvError::Truncated)?;
    if version != BZCV_VERSION {
        return Err(BzcvError::BadVersion { found: version, want: BZCV_VERSION });
    }
    let flags = read_u32(bytes, 12).ok_or(BzcvError::Truncated)?;
    if flags != 0 {
        return Err(BzcvError::BadFlags { found: flags });
    }
    let alloc_count = read_u32(bytes, 16).ok_or(BzcvError::Truncated)?;
    let reloc_count = read_u32(bytes, 20).ok_or(BzcvError::Truncated)?;
    let str_bytes_len = read_u32(bytes, 24).ok_or(BzcvError::Truncated)?;
    if alloc_count == 0 {
        return Err(BzcvError::EmptyRecord);
    }

    let allocs_off = HEADER_BYTES;
    let allocs_bytes = usize::try_from(alloc_count)
        .ok()
        .and_then(|n| n.checked_mul(ALLOC_ROW_BYTES))
        .ok_or(BzcvError::SizeOverflow)?;
    let relocs_off = allocs_off.checked_add(allocs_bytes).ok_or(BzcvError::SizeOverflow)?;
    let relocs_bytes = usize::try_from(reloc_count)
        .ok()
        .and_then(|n| n.checked_mul(RELOC_ROW_BYTES))
        .ok_or(BzcvError::SizeOverflow)?;
    let payload_off = relocs_off.checked_add(relocs_bytes).ok_or(BzcvError::SizeOverflow)?;
    let strings_len = usize::try_from(str_bytes_len).map_err(|_| BzcvError::SizeOverflow)?;
    if bytes.len() < payload_off.saturating_add(strings_len) {
        return Err(BzcvError::Truncated);
    }
    let strings_off = bytes.len() - strings_len;
    let payload_len = strings_off - payload_off;

    let view = VerifiedBzcv {
        bytes,
        alloc_count,
        reloc_count,
        allocs_off,
        relocs_off,
        payload_off,
        payload_len,
        strings_off,
        strings_len,
    };

    let mut expected_payload_end: usize = 0;
    let mut expected_relocs_end: u32 = 0;
    for i in 0..alloc_count {
        let (boff, blen, rstart, rlen, _, _) = view.alloc_header(i).ok_or(BzcvError::BadAllocRange { alloc: i })?;
        let bend = usize::try_from(boff)
            .ok()
            .and_then(|s| s.checked_add(usize::try_from(blen).ok()?))
            .ok_or(BzcvError::BadAllocRange { alloc: i })?;
        if bend > payload_len {
            return Err(BzcvError::BadAllocRange { alloc: i });
        }
        expected_payload_end = expected_payload_end.max(bend);
        let rend = rstart.checked_add(rlen).ok_or(BzcvError::BadAllocRange { alloc: i })?;
        if rend > reloc_count {
            return Err(BzcvError::BadAllocRange { alloc: i });
        }
        expected_relocs_end = expected_relocs_end.max(rend);

        let mut prev_end: Option<u32> = None;
        for r in 0..rlen {
            let ridx = rstart + r;
            let row_off = relocs_off + usize::try_from(ridx).unwrap_or(0) * RELOC_ROW_BYTES;
            let kind = *bytes.get(row_off + 4).ok_or(BzcvError::Truncated)?;
            if kind > 3 {
                return Err(BzcvError::BadRelocKind { reloc: ridx, kind });
            }
            if bytes.get(row_off + 5..row_off + 8) != Some(&[0, 0, 0]) {
                return Err(BzcvError::BadRelocPadding { reloc: ridx });
            }
            let rel = view.decode_reloc(ridx).ok_or(BzcvError::BadSymbolUtf8 { reloc: ridx })?;
            let rel_end = rel.offset.checked_add(8).ok_or(BzcvError::RelocOutOfBounds {
                alloc: i,
                reloc: ridx,
                offset: rel.offset,
                len: blen,
            })?;
            if rel_end > blen {
                return Err(BzcvError::RelocOutOfBounds {
                    alloc: i,
                    reloc: ridx,
                    offset: rel.offset,
                    len: blen,
                });
            }
            if let Some(pe) = prev_end
                && rel.offset < pe
            {
                return Err(BzcvError::RelocUnsortedOrOverlapping { alloc: i, reloc: ridx });
            }
            prev_end = Some(rel_end);
            if let BzcvSymbol::Local(target) = rel.symbol
                && target >= alloc_count
            {
                return Err(BzcvError::LocalTargetOutOfBounds {
                    alloc: i,
                    reloc: ridx,
                    target,
                    count: alloc_count,
                });
            }
        }
    }
    if expected_payload_end < payload_len {
        return Err(BzcvError::TrailingBytes { extra: payload_len - expected_payload_end });
    }
    let _ = expected_relocs_end;
    Ok(view)
}

fn read_u32(bytes: &[u8], off: usize) -> Option<u32> {
    let slice = bytes.get(off..off + 4)?;
    Some(u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]))
}

fn read_i64(bytes: &[u8], off: usize) -> Option<i64> {
    let slice = bytes.get(off..off + 8)?;
    let arr: [u8; 8] = slice.try_into().ok()?;
    Some(i64::from_le_bytes(arr))
}

fn read_arr16(bytes: &[u8], off: usize) -> Option<[u8; 16]> {
    let slice = bytes.get(off..off + 16)?;
    slice.try_into().ok()
}

#[cfg(test)]
mod tests {
    use std::alloc::Global;

    use blaze_build::vtable::VtableKey;
    use blaze_build::InstanceKey;
    use blaze_ids::ContentId;
    use blaze_typeck::ItemKey;

    use super::{BzcvAllocInput, BzcvError, BzcvReloc, BzcvSymbol, decode, encode};

    #[test]
    fn bzcv01_round_trip_all_reloc_symbols_and_rejects_corruption() {
        let fn_key = InstanceKey(ContentId::of("test.fn", b"foo"));
        let vt_key = VtableKey(ContentId::of("test.vt", b"Display"));
        let st_key = ItemKey(0xdead_beef_cafe_babe);
        let root_bytes = [0u8; 32];
        let root_relocs = [
            BzcvReloc { offset: 0, addend: 4, symbol: BzcvSymbol::Local(1) },
            BzcvReloc { offset: 8, addend: 0, symbol: BzcvSymbol::Static(st_key) },
            BzcvReloc {
                offset: 16,
                addend: 0,
                symbol: BzcvSymbol::FnInstance { key: fn_key, item: ItemKey(0x42), symbol: "demo::foo" },
            },
            BzcvReloc {
                offset: 24,
                addend: 0,
                symbol: BzcvSymbol::Vtable { key: vt_key, desc: "vtable<u32 as Display>" },
            },
        ];
        let allocs = [
            BzcvAllocInput { bytes: &root_bytes, align: 3, mutable: false, relocs: &root_relocs },
            BzcvAllocInput { bytes: b"hello\0", align: 0, mutable: false, relocs: &[] },
        ];
        let buf = encode(&allocs, Global).expect("encodes BZCV01");
        let v = decode(&buf).expect("decodes BZCV01");
        assert_eq!(v.alloc_count(), 2);
        assert_eq!(v.reloc_count(), 4);
        assert_eq!(v.alloc_bytes(1), Some(&b"hello\0"[..]));
        assert_eq!(v.alloc_reloc(0, 0), Some(root_relocs[0]));
        assert_eq!(v.alloc_reloc(0, 1), Some(root_relocs[1]));
        assert_eq!(v.alloc_reloc(0, 2), Some(root_relocs[2]));
        assert_eq!(v.alloc_reloc(0, 3), Some(root_relocs[3]));
        let dr = v.to_data_record(Global).expect("to DataRecord");
        assert_eq!(dr.allocs.len(), 2);
        assert_eq!(dr.allocs[0].relocs.len(), 4);

        // Planted bug: corrupted magic.
        let mut bad_magic = buf.clone();
        bad_magic[0] ^= 1;
        assert!(matches!(decode(&bad_magic), Err(BzcvError::BadMagic { .. })));

        // Planted bug: out-of-bounds local relocation target.
        let bad_local = [BzcvAllocInput {
            bytes: &[0u8; 8],
            align: 3,
            mutable: false,
            relocs: &[BzcvReloc { offset: 0, addend: 0, symbol: BzcvSymbol::Local(9) }],
        }];
        assert!(matches!(encode(&bad_local, Global), Err(BzcvError::LocalTargetOutOfBounds { .. })));
    }
}
