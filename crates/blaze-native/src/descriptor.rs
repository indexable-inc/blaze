//! The native library record's descriptor, BNL2 (port27/tempo-run/NATIVE.md 3.4 as ruled on
//! 2026-11-16): the one home of its form. The layout writes it (layout.rs), the launcher reads it
//! through `dlsym` (blaze-launch-rt native_lib.rs), and the parent reads it from the record's
//! bytes on a store hit ([`read`]): a record is its own index, so no link plan is rebuilt to learn
//! the word names.
//!
//! At the start of the image's `Data` region (`__DATA,__data`), exported as `__blaze_native_v1`,
//! 48 bytes, little-endian, every address image-relative (a number, never a pointer, so the
//! descriptor needs no fixup):
//!
//! | offset | field | |
//! |---|---|---|
//! | 0 | `magic: u32` | `BNL2` = 0x424e_4c32 |
//! | 4 | `words: u32` | Rust words: 8-byte cells at `word_at`; the launcher writes word i |
//! | 8 | `inits: u32` | initializers: 8-byte rebased cells at `init_at`, link order |
//! | 12 | `pointers: u32` | pointer rows at `pointer_at` |
//! | 16 | `word_at: u64` | |
//! | 24 | `init_at: u64` | |
//! | 32 | `pointer_at: u64` | rows `{at: u64, word: u32, pad: u32 = 0}`, sorted by `at`: the C data cell at `at` holds word `word`'s function; the launcher writes it, so a function has one address, its slot's thunk |
//! | 40 | `name_at: u64` | the names table |
//!
//! The names table, at `name_at`, right after the descriptor: `words` rows `{offset: u32, len:
//! u32}` (offset from `name_at`), then the name bytes. Row i names word i: the table is in WORD
//! ORDER, which is `Plan::words`' order (sorted by name, resolve.rs), so it is also sorted. Word
//! order is chosen over a separately sorted table because the one thing a reader does with it is
//! pair name i with word i (`Down::Native.words`, pair i fills word i): a sorted table in another
//! order would need a permutation beside it, and Plan::words is already sorted, so word order
//! costs nothing a sorted table would give. The names are the image's own symbol names (Mach-O's
//! leading `_` included), as `Image::words` holds them.
//!
//! BNL1 (32 bytes, no pointers, no names) is never read beside BNL2 (rule 24): its tag is a typed
//! refusal ([`DescriptorError::Old`]), and the record is rebuilt (rule 26).

use crate::Platform;

mod so;

/// "BNL2".
pub const MAGIC: u32 = 0x424e_4c32;
/// "BNL1", the form before the pointer rows and the names: refused by name.
pub const MAGIC_BNL1: u32 = 0x424e_4c31;
/// The descriptor's size.
pub const LEN: u64 = 48;
/// A pointer row's size.
pub const POINTER_ROW_LEN: u64 = 16;
/// A names-table row's size.
pub const NAME_ROW_LEN: u64 = 8;

const DESCRIPTOR_BYTES: usize = core::mem::size_of::<Descriptor>();
const NAME_ROW_BYTES: usize = core::mem::size_of::<[u32; 2]>();

#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Descriptor {
    pub magic: u32,
    pub words: u32,
    pub inits: u32,
    pub pointers: u32,
    pub word_at: u64,
    pub init_at: u64,
    pub pointer_at: u64,
    pub name_at: u64,
}

#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PointerRow {
    pub at: u64,
    pub word: u32,
    /// Zero.
    pub pad: u32,
}

impl Descriptor {
    /// The descriptor's bytes, little-endian.
    pub fn to_bytes(&self) -> [u8; DESCRIPTOR_BYTES] {
        let [m0, m1, m2, m3] = self.magic.to_le_bytes();
        let [w0, w1, w2, w3] = self.words.to_le_bytes();
        let [i0, i1, i2, i3] = self.inits.to_le_bytes();
        let [p0, p1, p2, p3] = self.pointers.to_le_bytes();
        let [a0, a1, a2, a3, a4, a5, a6, a7] = self.word_at.to_le_bytes();
        let [b0, b1, b2, b3, b4, b5, b6, b7] = self.init_at.to_le_bytes();
        let [c0, c1, c2, c3, c4, c5, c6, c7] = self.pointer_at.to_le_bytes();
        let [d0, d1, d2, d3, d4, d5, d6, d7] = self.name_at.to_le_bytes();
        [
            m0, m1, m2, m3, w0, w1, w2, w3, i0, i1, i2, i3, p0, p1, p2, p3,
            a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7,
            c0, c1, c2, c3, c4, c5, c6, c7, d0, d1, d2, d3, d4, d5, d6, d7,
        ]
    }

    /// Reads 48 little-endian bytes, any tag (the caller checks it: [`Descriptor::check`]).
    pub fn from_bytes(b: &[u8; DESCRIPTOR_BYTES]) -> Descriptor {
        let [
            m0, m1, m2, m3, w0, w1, w2, w3, i0, i1, i2, i3, p0, p1, p2, p3,
            a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7,
            c0, c1, c2, c3, c4, c5, c6, c7, d0, d1, d2, d3, d4, d5, d6, d7,
        ] = *b;
        Descriptor {
            magic: u32::from_le_bytes([m0, m1, m2, m3]),
            words: u32::from_le_bytes([w0, w1, w2, w3]),
            inits: u32::from_le_bytes([i0, i1, i2, i3]),
            pointers: u32::from_le_bytes([p0, p1, p2, p3]),
            word_at: u64::from_le_bytes([a0, a1, a2, a3, a4, a5, a6, a7]),
            init_at: u64::from_le_bytes([b0, b1, b2, b3, b4, b5, b6, b7]),
            pointer_at: u64::from_le_bytes([c0, c1, c2, c3, c4, c5, c6, c7]),
            name_at: u64::from_le_bytes([d0, d1, d2, d3, d4, d5, d6, d7]),
        }
    }

    /// The tag check every reader makes first: BNL2, or the refusal naming the tag.
    pub fn check(&self) -> Result<(), DescriptorError> {
        match self.magic {
            MAGIC => Ok(()),
            MAGIC_BNL1 => Err(DescriptorError::Old { tag: self.magic }),
            got => Err(DescriptorError::Magic { got }),
        }
    }
}

/// Why a record's bytes give no BNL2 descriptor, naming the thing.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DescriptorError {
    /// The bytes are not an arm64 Mach-O `MH_DYLIB` (W4's record form).
    NotDylib,
    /// The Linux record's ELF field `field` holds `got`, which the reader refuses (ELF64
    /// little-endian `ET_DYN` for `EM_AARCH64` or `EM_X86_64` only; descriptor/so.rs).
    ElfField { field: &'static str, got: u64 },
    /// The record has no `__DATA,__data` (Mach-O) or `.data` (ELF) section, where the descriptor
    /// starts.
    NoData,
    /// `what` at file offset `at` runs past the record's bytes.
    Truncated { what: &'static str, at: u64 },
    /// Image address `at` (of `what`) lies in no segment's file bytes.
    Unmapped { what: &'static str, at: u64 },
    /// The descriptor is BNL1: an old record, rebuilt (rule 26).
    Old { tag: u32 },
    /// The descriptor's tag is `got`: not a native library descriptor.
    Magic { got: u32 },
}

/// The names table, checked whole when read: [`Names::get`] answers for every `i < len`.
#[derive(Clone, Copy, Debug)]
pub struct Names<'r> {
    /// From `name_at` to the first pointer row, including alignment padding.
    table: &'r [u8],
    count: usize,
}

impl<'r> Names<'r> {
    pub fn len(&self) -> usize {
        self.count
    }

    pub fn is_empty(&self) -> bool {
        self.count == 0
    }

    /// Word `i`'s name.
    pub fn get(&self, i: usize) -> Option<&'r [u8]> {
        self.table.get(self.range(i)?)
    }

    fn range(&self, i: usize) -> Option<core::ops::Range<usize>> {
        if i >= self.len() {
            return None;
        }
        let row = self.table.get(i.checked_mul(NAME_ROW_BYTES)?..)?;
        let offset = usize::try_from(u32::from_le_bytes(row.get(..4)?.try_into().ok()?)).ok()?;
        let len = usize::try_from(u32::from_le_bytes(row.get(4..8)?.try_into().ok()?)).ok()?;
        Some(offset..offset.checked_add(len)?)
    }
}

const MH_MAGIC_64: u32 = 0xfeed_facf;
const MH_DYLIB: u32 = 6;
const LC_SEGMENT_64: u32 = 0x19;
const HEADER_LEN: usize = 32;
const SEGMENT_LEN: usize = 72;
const SECTION_LEN: usize = 80;

// File offsets fit u64 on all supported hosts. Saturate only diagnostic positions.
fn truncated(what: &'static str, at: usize) -> DescriptorError {
    DescriptorError::Truncated { what, at: u64::try_from(at).unwrap_or(u64::MAX) }
}

fn field<const N: usize>(file: &[u8], at: usize, what: &'static str) -> Result<[u8; N], DescriptorError> {
    let bytes = file.get(at..).and_then(|tail| tail.get(..N)).ok_or_else(|| truncated(what, at))?;
    let mut field = [0; N];
    field.copy_from_slice(bytes);
    Ok(field)
}

fn u32_at(b: &[u8], at: usize, what: &'static str) -> Result<u32, DescriptorError> {
    Ok(u32::from_le_bytes(field(b, at, what)?))
}

fn index_at(b: &[u8], at: usize, what: &'static str) -> Result<usize, DescriptorError> {
    let Ok(i) = usize::try_from(u32_at(b, at, what)?) else { return Err(truncated(what, at)) };
    Ok(i)
}

fn index(at: u64, what: &'static str) -> Result<usize, DescriptorError> {
    match usize::try_from(at) {
        Ok(i) => Ok(i),
        Err(_out_of_range) => Err(DescriptorError::Truncated { what, at }),
    }
}

fn u64_at(b: &[u8], at: usize, what: &'static str) -> Result<u64, DescriptorError> {
    Ok(u64::from_le_bytes(field(b, at, what)?))
}

fn name16(b: &[u8], at: usize, want: &[u8]) -> bool {
    match b.get(at..).and_then(|tail| tail.get(..16)) {
        Some(field) => {
            let end = field.iter().position(|&c| c == 0).unwrap_or(16);
            field.get(..end) == Some(want)
        }
        None => false,
    }
}

/// Both native writers put all the descriptor tables in one file-backed segment.
struct Data {
    address: u64,
    off: usize,
    size: u64,
    end: usize,
}

fn locate_macho(file: &[u8]) -> Result<Data, DescriptorError> {
    if u32_at(file, 0, "the Mach-O header")? != MH_MAGIC_64
        || u32_at(file, 4, "the Mach-O header")? != 0x0100_000c
        || u32_at(file, 12, "the Mach-O header")? != MH_DYLIB
    {
        return Err(DescriptorError::NotDylib);
    }
    let ncmds = u32_at(file, 16, "the Mach-O header")?;
    let size = index_at(file, 20, "the Mach-O header")?;
    let commands = HEADER_LEN.checked_add(size).and_then(|end| file.get(..end))
        .ok_or_else(|| truncated("the load commands", HEADER_LEN))?;
    let mut at = HEADER_LEN;
    let mut data = None;
    let mut vm_end = 0;
    let mut file_end = 0;
    for _ in 0..ncmds {
        let cmd = u32_at(commands, at, "a load command")?;
        let size = index_at(commands, at + 4, "a load command")?;
        if size < 8 || size % 8 != 0 || size > commands.len() - at {
            return Err(truncated("a load command", at));
        }
        let c = at;
        at += size;
        if cmd != LC_SEGMENT_64 {
            continue;
        }
        if size < SEGMENT_LEN {
            return Err(truncated("a segment command", c));
        }
        let nsects = index_at(file, c + 64, "a segment command")?;
        if (size - SEGMENT_LEN) % SECTION_LEN != 0 || nsects != (size - SEGMENT_LEN) / SECTION_LEN {
            return Err(truncated("a segment and its sections", c));
        }
        let vm = u64_at(file, c + 24, "a segment command")?;
        let mem = u64_at(file, c + 32, "a segment command")?;
        let base = u64_at(file, c + 40, "a segment command")?;
        let len = u64_at(file, c + 48, "a segment command")?;
        if len > mem || vm < vm_end || (len != 0 && base < file_end) {
            return Err(DescriptorError::NotDylib);
        }
        vm_end = vm.checked_add(mem).ok_or(DescriptorError::NotDylib)?;
        if len != 0 {
            file_end = base.checked_add(len).ok_or(DescriptorError::Truncated { what: "a Mach-O segment", at: base })?;
        }
        if name16(file, c + 8, b"__DATA") {
            for k in 0..nsects {
                let s = c + SEGMENT_LEN + k * SECTION_LEN;
                if name16(file, s, b"__data") && name16(file, s + 16, b"__DATA") {
                    let address = u64_at(file, s + 32, "a section")?;
                    let size = u64_at(file, s + 40, "a section")?;
                    let align = u32_at(file, s + 52, "a section")?;
                    if data.is_some() || address < vm || align >= 64 || address % (1u64 << align) != 0 {
                        return Err(DescriptorError::NotDylib);
                    }
                    let (off, end) = segment_range(file, base, len, address - vm, "the descriptor")?;
                    if off < commands.len() || off != index_at(file, s + 48, "a section")? {
                        return Err(DescriptorError::Unmapped { what: "the descriptor", at: address });
                    }
                    data = Some(Data { address, off, size, end });
                }
            }
        }
    }
    if at != commands.len() {
        return Err(DescriptorError::NotDylib);
    }
    let what = "the Mach-O segment extent";
    if index(file_end, what)? > file.len() {
        return Err(DescriptorError::Truncated { what, at: file_end });
    }
    data.ok_or(DescriptorError::NoData)
}

/// Translate a segment-relative byte offset for either format. The returned
/// pair bounds the remaining file-backed bytes, even on a narrower host.
fn segment_range(file: &[u8], base: u64, size: u64, delta: u64, what: &'static str) -> Result<(usize, usize), DescriptorError> {
    let err = DescriptorError::Truncated { what, at: base };
    let end = index(base.checked_add(size).ok_or(err)?, what)?;
    let off = index(base.checked_add(delta).ok_or(err)?, what)?;
    if off >= end || end > file.len() {
        return Err(truncated(what, off));
    }
    Ok((off, end))
}

/// Read the descriptor and its names from the native library record.
pub fn read(file: &[u8], platform: Platform) -> Result<(Descriptor, Names<'_>), DescriptorError> {
    let Data { address, off, size, end } = match platform {
        Platform::MacosArm64 => locate_macho(file)?,
        Platform::LinuxArm64 | Platform::LinuxX86_64 => so::locate(file)?,
    };
    let section_err = truncated("the descriptor section", off);
    let Ok(remaining) = u64::try_from(end.checked_sub(off).ok_or(section_err)?) else { return Err(section_err) };
    if size < LEN || size > remaining || address % 8 != 0 {
        return Err(section_err);
    }
    let d = Descriptor::from_bytes(&field(file, off, "the descriptor")?);
    d.check()?;
    // layout.rs emits names, pointer rows, words and initializers in this order.
    // Check the complete spans before walking a single row, even for zero words.
    let bad = DescriptorError::Unmapped { what: "the descriptor tables", at: address };
    let data_end = address.checked_add(size).ok_or(bad)?;
    let segment_end = address.checked_add(remaining).ok_or(bad)?;
    let pointer_end = d.pointer_at.checked_add(u64::from(d.pointers) * POINTER_ROW_LEN).ok_or(bad)?;
    let word_end = d.word_at.checked_add(u64::from(d.words) * 8).ok_or(bad)?;
    let init_end = d.init_at.checked_add(u64::from(d.inits) * 8).ok_or(bad)?;
    if d.name_at != address + LEN || d.pointer_at < d.name_at || pointer_end > data_end
        || d.word_at < pointer_end || d.init_at < word_end || init_end > segment_end
        || (d.pointer_at | d.word_at | d.init_at) % 8 != 0 || (d.words == 0 && d.pointers != 0)
    {
        return Err(bad);
    }
    let names_off = off.checked_add(DESCRIPTOR_BYTES).ok_or(bad)?;
    let Ok(names_span) = usize::try_from(d.pointer_at - address) else { return Err(bad) };
    let names_end = off.checked_add(names_span).ok_or(bad)?;
    let table = file.get(names_off..names_end).ok_or(bad)?;
    let rows_err = truncated("the names table rows", names_off);
    let count = match usize::try_from(d.words) {
        Ok(n) if n <= table.len() / NAME_ROW_BYTES => n,
        Ok(_) | Err(_) => return Err(rows_err),
    };
    let names = Names { table, count };
    // The writer packs the strings after the rows. Reject aliases that would
    // multiply the bytes hashed by consumers of the name list.
    let mut text = names.len() * NAME_ROW_BYTES;
    for i in 0..names.len() {
        let at = names_off + i * NAME_ROW_BYTES;
        let range = names.range(i).filter(|r| r.start == text && r.end <= table.len())
            .ok_or_else(|| truncated("a word's name", at))?;
        text = range.end;
    }
    // Only the padding to the next eight-byte boundary precedes the rows.
    if table.len() - text >= 8 {
        return Err(bad);
    }
    let mut previous = None;
    for i in 0..d.pointers {
        let row = names_end.checked_add(index(u64::from(i) * POINTER_ROW_LEN, "a pointer row")?).ok_or(bad)?;
        let cell = u64_at(file, row, "a pointer row's address")?;
        let word = u32_at(file, row + 8, "a pointer row's word")?;
        let pad = u32_at(file, row + 12, "a pointer row's padding")?;
        if word >= d.words || pad != 0 || previous.is_some_and(|last| cell <= last) {
            return Err(truncated("a pointer row", row));
        }
        previous = Some(cell);
    }
    Ok((d, names))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn segment_mapping_checks_both_ends() {
        let file = [0u8; 8];
        assert_eq!(segment_range(&file, 4, 4, 3, "cell"), Ok((7, 8)));
        assert_eq!(segment_range(&file, 4, 4, 4, "cell"), Err(DescriptorError::Truncated { what: "cell", at: 8 }));
        assert_eq!(segment_range(&file, u64::MAX, 1, 0, "cell"), Err(DescriptorError::Truncated { what: "cell", at: u64::MAX }));
    }

    /// The descriptor's bytes read back as written; BNL1 is refused by its tag, another tag by
    /// its value.
    #[test]
    fn descriptor_round_trips_and_bnl1_is_old() {
        let d = Descriptor {
            magic: MAGIC,
            words: 3,
            inits: 1,
            pointers: 2,
            word_at: 0xc100,
            init_at: 0xc118,
            pointer_at: 0xc120,
            name_at: 0xc030,
        };
        let bytes = d.to_bytes();
        assert_eq!(Descriptor::from_bytes(&bytes), d);
        assert_eq!(d.check(), Ok(()));
        assert_eq!(Descriptor { magic: MAGIC_BNL1, ..d }.check(), Err(DescriptorError::Old { tag: MAGIC_BNL1 }));
        assert_eq!(Descriptor { magic: 7, ..d }.check(), Err(DescriptorError::Magic { got: 7 }));
        assert_eq!(u64::try_from(core::mem::size_of::<Descriptor>()), Ok(LEN));
        assert_eq!(u64::try_from(core::mem::size_of::<PointerRow>()), Ok(POINTER_ROW_LEN));
    }

    /// The names table answers each word's name and nothing past the count.
    #[test]
    fn names_in_word_order() {
        // Two rows, then "_a", "_bc".
        let mut table = [0u8; 16 + 5];
        table[0..4].copy_from_slice(&16u32.to_le_bytes());
        table[4..8].copy_from_slice(&2u32.to_le_bytes());
        table[8..12].copy_from_slice(&18u32.to_le_bytes());
        table[12..16].copy_from_slice(&3u32.to_le_bytes());
        table[16..21].copy_from_slice(b"_a_bc");
        let names = Names { table: &table, count: 2 };
        assert_eq!(names.get(0), Some(&b"_a"[..]));
        assert_eq!(names.get(1), Some(&b"_bc"[..]));
        assert_eq!(names.get(2), None);
    }

    /// A minimal arm64 `MH_DYLIB`: one `__DATA` segment at address 0x4000, file offset 0x100,
    /// whose `__data` section starts with `d` and the names table `_a`, `_bc` after it.
    fn dylib(magic: u32) -> [u8; 0x200] {
        let mut f = [0u8; 0x200];
        let put32 = |f: &mut [u8; 0x200], at: usize, v: u32| f[at..at + 4].copy_from_slice(&v.to_le_bytes());
        let put64 = |f: &mut [u8; 0x200], at: usize, v: u64| f[at..at + 8].copy_from_slice(&v.to_le_bytes());
        put32(&mut f, 0, MH_MAGIC_64);
        put32(&mut f, 4, 0x0100_000c);
        put32(&mut f, 12, MH_DYLIB);
        put32(&mut f, 16, 1);
        let command_size = u32::try_from(SEGMENT_LEN + SECTION_LEN).expect("one Mach-O segment and section fit in cmdsize");
        put32(&mut f, 20, command_size);
        let c = HEADER_LEN;
        put32(&mut f, c, LC_SEGMENT_64);
        put32(&mut f, c + 4, command_size);
        f[c + 8..c + 14].copy_from_slice(b"__DATA");
        put64(&mut f, c + 24, 0x4000);
        put64(&mut f, c + 32, 0x1000);
        put64(&mut f, c + 40, 0x100);
        put64(&mut f, c + 48, 0x100);
        put32(&mut f, c + 64, 1);
        let s = c + SEGMENT_LEN;
        f[s..s + 6].copy_from_slice(b"__data");
        f[s + 16..s + 22].copy_from_slice(b"__DATA");
        put64(&mut f, s + 32, 0x4000);
        put64(&mut f, s + 40, 0x100);
        put32(&mut f, s + 48, 0x100);
        let d = Descriptor {
            magic,
            words: 2,
            inits: 0,
            pointers: 0,
            word_at: 0x4080,
            init_at: 0x4090,
            pointer_at: 0x4048,
            name_at: 0x4030,
        };
        f[0x100..0x130].copy_from_slice(&d.to_bytes());
        put32(&mut f, 0x130, 16);
        put32(&mut f, 0x134, 2);
        put32(&mut f, 0x138, 18);
        put32(&mut f, 0x13c, 3);
        f[0x140..0x145].copy_from_slice(b"_a_bc");
        f
    }

    #[test]
    fn descriptor_checks_pointer_row_contents_and_name_padding() {
        let mut file = dylib(MAGIC);
        file[0x10c..0x110].copy_from_slice(&2u32.to_le_bytes());
        file[0x148..0x150].copy_from_slice(&0x4068u64.to_le_bytes());
        file[0x158..0x160].copy_from_slice(&0x4070u64.to_le_bytes());
        file[0x160..0x164].copy_from_slice(&1u32.to_le_bytes());
        assert!(read(&file, Platform::MacosArm64).is_ok());
        for (offset, value) in [(0x150, 2u8), (0x154, 1), (0x158, 0x68), (0x158, 0x60)] {
            let mut damaged = file;
            damaged[offset] = value;
            assert!(read(&damaged, Platform::MacosArm64).is_err(), "field at {offset}");
        }
        let mut gap = dylib(MAGIC);
        gap[0x120] = 0x50;
        assert!(read(&gap, Platform::MacosArm64).is_err());
    }

    #[test]
    fn descriptor_checks_trailing_commands_and_table_extents() {
        for (offset, value) in [
            (16, 2u32), // nonexistent second command after the descriptor segment
            (20, 160), // unconsumed command bytes
            (HEADER_LEN + SEGMENT_LEN + 52, 64), // overflowing alignment shift
            (0x104, u32::MAX), // words
            (0x108, u32::MAX), // initializers
            (0x10c, u32::MAX), // pointer rows
            (0x120, 0x4040), // pointer rows alias the names
            (0x128, 0x4000), // names alias the descriptor
        ] {
            let mut file = dylib(MAGIC);
            file[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
            assert!(read(&file, Platform::MacosArm64).is_err(), "field at {offset}");
        }
    }

    /// The store-hit reader finds the descriptor at `__DATA,__data` through the load commands
    /// and the names through the segment's address-to-file map; BNL1 is refused by its tag; a
    /// dylib read as a Linux record is refused at its ELF magic, by name.
    #[test]
    fn read_finds_names_in_a_dylib() {
        let file = dylib(MAGIC);
        let (d, names) = read(&file, Platform::MacosArm64).expect("a BNL2 dylib reads");
        assert_eq!((d.words, names.len()), (2, 2));
        assert_eq!((names.get(0), names.get(1)), (Some(&b"_a"[..]), Some(&b"_bc"[..])));
        let old = dylib(MAGIC_BNL1);
        assert_eq!(read(&old, Platform::MacosArm64).map(|(d, _)| d), Err(DescriptorError::Old { tag: MAGIC_BNL1 }));
        assert_eq!(
            read(&file, Platform::LinuxArm64).map(|(d, _)| d),
            Err(DescriptorError::ElfField { field: "e_ident[EI_MAG0..=EI_MAG3]", got: 0xfeed_facf })
        );
        assert_eq!(read(&file[..0x110], Platform::MacosArm64).map(|(d, _)| d), Err(DescriptorError::Truncated { what: "the descriptor", at: 0x100 }));
    }
}
