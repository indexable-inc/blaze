//! The readers against objects built byte by byte here (tests/support/obj.rs). Each
//! expectation is what the format's own specification says the bytes mean.

#[path = "support/obj.rs"]
mod obj;

use blaze_native::Platform;
use blaze_native::ar::{self, ArError};
use blaze_native::object::{self, Bind, Def, Point, ReadError, Reloc, RelocKind, RelocTo, SectionKind, UnwindRow};
use blaze_own::{Alloc, DropWith, LinearGuard};
use obj::{Ar, ElfSection, ElfSymbol, MachSection, MachSymbol, elf, elf_group, elf_rela, elf_symtab, macho, reloc_word};

fn words(insns: &[u32]) -> obj::Bytes {
    let mut v = obj::bytes();
    for w in insns {
        v.extend_from_slice(&w.to_le_bytes());
    }
    v
}

/// ar(5): "If the file name is longer than 16 bytes [BSD] ... the file name is stored
/// immediately after the header, and the name field holds `#1/` followed by its length"; GNU:
/// "a name ending in `/`", and `/<n>` "refers to the long name at offset n of the `//`
/// member", each long name ended by "/\n"; members start on an even byte boundary ("a newline
/// is inserted between files if necessary"). Symbol indexes (`__.SYMDEF SORTED`, `/`) are not
/// members. Expected: the two object members of each archive, named and sliced as written.
#[test]
fn ar_bsd_and_gnu_members() {
    let mut bsd = Ar::start();
    bsd.member(b"#1/20", b"__.SYMDEF SORTED\0\0\0\0\x08\0\0\0\0\0\0\0");
    bsd.member(b"#1/12", b"long_name.o\0ABCD");
    bsd.member(b"short.o", b"xyz");
    let archive = with alloc = Alloc::global() { ar::read(&bsd.bytes).expect("the BSD archive reads") };
    let archive = LinearGuard::new(archive, |value| value.drop_with(Alloc::global()));
    assert_eq!(archive.members.len(), 2);
    assert_eq!(archive.members[0].name, &b"long_name.o"[..]);
    assert_eq!(archive.members[0].bytes, &b"ABCD"[..]);
    assert_eq!(archive.members[0].offset, bsd.offsets[1]);
    assert_eq!(archive.members[1].name, &b"short.o"[..]);
    assert_eq!(archive.members[1].bytes, &b"xyz"[..]);
    assert_eq!(archive.members[1].offset, bsd.offsets[2]);

    let mut gnu = Ar::start();
    gnu.member(b"/", b"\0\0\0\0\0\0\0\0");
    gnu.member(b"//", b"a_very_long_member_name.o/\n");
    gnu.member(b"/0", b"1234");
    gnu.member(b"b.o/", b"q");
    let archive = with alloc = Alloc::global() { ar::read(&gnu.bytes).expect("the GNU archive reads") };
    let archive = LinearGuard::new(archive, |value| value.drop_with(Alloc::global()));
    assert_eq!(archive.members.len(), 2);
    assert_eq!(archive.members[0].name, &b"a_very_long_member_name.o"[..]);
    assert_eq!(archive.members[0].bytes, &b"1234"[..]);
    assert_eq!(archive.members[0].offset, gnu.offsets[2]);
    assert_eq!(archive.members[1].name, &b"b.o"[..]);
    assert_eq!(archive.members[1].bytes, &b"q"[..]);
}

/// The four arm64 objects' forms clang writes, read as `<mach-o/arm64/reloc.h>` and ld64 define
/// them: ADRP+ADD (`ARM64_RELOC_PAGE21`, `ARM64_RELOC_PAGEOFF12`, the ADD's scale 0); an
/// `LDR x1, [x1]` PAGEOFF12 (scale 3, its size field); `ARM64_RELOC_ADDEND` ("must be followed
/// by PAGE21 or PAGEOFF12" or BRANCH26: its `r_symbolnum` is the next one's addend);
/// `ARM64_RELOC_SUBTRACTOR` ("must be followed by ARM64_RELOC_UNSIGNED": the pair is
/// `unsigned - subtractor + addend`, the addend the bytes at the place); a non-extern
/// `ARM64_RELOC_UNSIGNED` whose bytes hold the target address, here `__cstring`'s address 16
/// plus 1, so section 1 plus 1. A `compact_unwind_entry` (function, length, encoding,
/// personality, lsda) read through its relocations. `n_value` of an N_SECT symbol is an address,
/// so `_weak_hidden` at address 8 in `__text` is offset 8; `N_PEXT` is hidden; `N_WEAK_DEF` weak.
#[test]
fn macho_reads_sections_symbols_relocs() {
    let alloc = Alloc::global();
    // adrp x0, l_.str@PAGE; add x0, x0, l_.str@PAGEOFF; bl _callee+8; ldr x1, [x1, _data_sym@PAGEOFF]
    let text = words(&[0x9000_0000, 0x9100_0000, 0x9400_0000, 0xf940_0021]);
    let mut unwind = obj::bytes();
    unwind.extend_from_slice(&0u64.to_le_bytes()); // function (relocated)
    unwind.extend_from_slice(&16u32.to_le_bytes()); // length
    unwind.extend_from_slice(&0x0400_0000u32.to_le_bytes()); // encoding: UNWIND_ARM64_MODE_FRAME
    unwind.extend_from_slice(&0u64.to_le_bytes()); // personality (relocated)
    unwind.extend_from_slice(&0u64.to_le_bytes()); // lsda: none
    let mut data = obj::bytes();
    data.extend_from_slice(&4u64.to_le_bytes()); // the SUBTRACTOR pair's addend
    data.extend_from_slice(&17u64.to_le_bytes()); // __cstring's address (16) + 1
    let (unsigned, subtractor, branch26, page21, pageoff12, addend) = (0, 1, 2, 3, 4, 10);
    let text_relocs = [
        (12, reloc_word(1, false, 2, true, pageoff12)),
        (8, reloc_word(8, false, 2, false, addend)),
        (8, reloc_word(3, true, 2, true, branch26)),
        (4, reloc_word(0, false, 2, true, pageoff12)),
        (0, reloc_word(0, true, 2, true, page21)),
    ];
    let unwind_relocs = [(16, reloc_word(4, false, 3, true, unsigned)), (0, reloc_word(2, false, 3, true, unsigned))];
    let data_relocs = [
        (8, reloc_word(2, false, 3, false, unsigned)),
        (0, reloc_word(1, false, 3, true, subtractor)),
        (0, reloc_word(2, false, 3, true, unsigned)),
    ];
    let sections = [
        MachSection { segment: b"__TEXT", name: b"__text", flags: 0x8000_0400, align_log2: 2, bytes: &text, relocs: &text_relocs },
        MachSection { segment: b"__TEXT", name: b"__cstring", flags: 0x2, align_log2: 0, bytes: b"hi\0", relocs: &[] },
        MachSection { segment: b"__LD", name: b"__compact_unwind", flags: 0x0200_0000, align_log2: 3, bytes: &unwind, relocs: &unwind_relocs },
        MachSection { segment: b"__DATA", name: b"__data", flags: 0, align_log2: 3, bytes: &data, relocs: &data_relocs },
    ];
    let symbols = [
        MachSymbol { name: b"l_.str", n_type: 0x0e, n_sect: 2, n_desc: 0, value: 0 },
        MachSymbol { name: b"_data_sym", n_type: 0x0f, n_sect: 4, n_desc: 0, value: 0 },
        MachSymbol { name: b"_main", n_type: 0x0f, n_sect: 1, n_desc: 0, value: 0 },
        MachSymbol { name: b"_callee", n_type: 0x01, n_sect: 0, n_desc: 0, value: 0 },
        MachSymbol { name: b"___gxx_personality_v0", n_type: 0x01, n_sect: 0, n_desc: 0, value: 0 },
        MachSymbol { name: b"_weak_hidden", n_type: 0x1f, n_sect: 1, n_desc: 0x0080, value: 8 },
    ];
    assert_eq!(obj::macho_addresses(&sections)[1], 16, "the builder lays __cstring at 16");
    let file = macho(&sections, &symbols);
    let object = with alloc = alloc { object::read(Platform::MacosArm64, &file).expect("the Mach-O object reads") };
    let object = LinearGuard::new(object, |value| value.drop_with(alloc));

    let kinds: std::vec::Vec<SectionKind> = object.sections.iter().map(|s| s.kind).collect();
    assert_eq!(kinds, [SectionKind::Code, SectionKind::CStrings, SectionKind::CompactUnwind, SectionKind::Data]);
    assert_eq!(object.sections[0].name, &b"__text"[..]);
    assert_eq!(object.sections[0].segment, &b"__TEXT"[..]);
    assert_eq!(object.sections[2].align_log2, 3);
    let ranges: std::vec::Vec<_> = object.sections.iter().map(|s| s.relocs.clone()).collect();
    assert_eq!(ranges, [0..4, 4..4, 4..6, 6..8]);

    let r = |section, offset, kind, to, addend| Reloc { section, offset, kind, to, addend };
    let want = [
        r(0, 0, RelocKind::Page21, RelocTo::Symbol(0), 0),
        r(0, 4, RelocKind::PageOff12 { scale_log2: 0 }, RelocTo::Symbol(0), 0),
        r(0, 8, RelocKind::Branch26, RelocTo::Symbol(3), 8),
        r(0, 12, RelocKind::PageOff12 { scale_log2: 3 }, RelocTo::Symbol(1), 0),
        r(2, 0, RelocKind::Abs64, RelocTo::Symbol(2), 0),
        r(2, 16, RelocKind::Abs64, RelocTo::Symbol(4), 0),
        r(3, 0, RelocKind::Delta64 { minus: RelocTo::Symbol(1) }, RelocTo::Symbol(2), 4),
        r(3, 8, RelocKind::Abs64, RelocTo::Section(1), 1),
    ];
    assert_eq!(&object.relocs[..], &want[..]);

    assert_eq!(object.symbols.len(), 6);
    assert_eq!((object.symbols[0].def, object.symbols[0].bind), (Def::In { section: 1, offset: 0 }, Bind::Local));
    assert_eq!((object.symbols[1].def, object.symbols[1].bind), (Def::In { section: 3, offset: 0 }, Bind::Global));
    assert_eq!(object.symbols[2].name, &b"_main"[..]);
    assert_eq!((object.symbols[3].def, object.symbols[3].bind), (Def::Undefined, Bind::Global));
    let weak = &object.symbols[5];
    assert_eq!((weak.def, weak.bind, weak.hidden), (Def::In { section: 0, offset: 8 }, Bind::Weak, true));
    assert!(!object.symbols[2].hidden);

    assert_eq!(
        &object.unwind[..],
        &[UnwindRow { function: Point { section: 0, offset: 0 }, length: 16, encoding: 0x0400_0000, personality: Some(RelocTo::Symbol(4)), lsda: None }][..]
    );
    assert!(object.groups.is_empty());
}

/// gABI: an `SHT_GROUP` section's "sh_info ... the symbol table index of an entry ... the name
/// of that symbol table entry provides a signature for the section group", its contents a
/// `GRP_COMDAT` flag word then member indexes; "a relocatable file ... st_value holds a section
/// offset for a defined symbol"; `SHN_COMMON`'s "st_value holds alignment constraints".
/// AAELF64: `R_AARCH64_CALL26` (283), `ADR_PREL_PG_HI21` (275), `LDST64_ABS_LO12_NC` (286,
/// "Set the LD/ST immediate value to bits [11:3] of X"), `ADR_GOT_PAGE` (311), `PREL32` (261),
/// `ABS64` (257). A relocation against an `STT_SECTION` symbol is that section plus the addend.
/// Relocations come out sorted by (section, offset) whatever the file's order.
#[test]
fn elf_reads_rela_and_group() {
    let alloc = Alloc::global();
    let symbols = [
        ElfSymbol { name: b"", info: 0x03, other: 0, shndx: 1, value: 0, size: 0 },
        ElfSymbol { name: b"f", info: 0x22, other: 0, shndx: 4, value: 0, size: 4 },
        ElfSymbol { name: b"g", info: 0x12, other: 2, shndx: 1, value: 4, size: 4 },
        ElfSymbol { name: b"ext", info: 0x10, other: 0, shndx: 0, value: 0, size: 0 },
        ElfSymbol { name: b"wext", info: 0x20, other: 0, shndx: 0, value: 0, size: 0 },
        ElfSymbol { name: b"common", info: 0x11, other: 0, shndx: 0xfff2, value: 16, size: 8 },
    ];
    let (symtab, strtab) = elf_symtab(&symbols);
    let rela_text = elf_rela(&[(0, 4, 283, 0), (4, 1, 275, 8), (8, 1, 286, 8), (12, 5, 311, 0)]);
    let rela_data = elf_rela(&[(8, 3, 257, 0), (0, 2, 261, -4)]);
    let group = elf_group(1, &[4]);
    let sections = [
        ElfSection { name: b".text", kind: 1, flags: 0x6, align: 4, bytes: &[0u8; 16], link: 0, info: 0, entsize: 0 },
        ElfSection { name: b".rela.text", kind: 4, flags: 0x40, align: 8, bytes: &rela_text, link: 7, info: 1, entsize: 24 },
        ElfSection { name: b".group", kind: 17, flags: 0, align: 4, bytes: &group, link: 7, info: 2, entsize: 4 },
        ElfSection { name: b".text.f", kind: 1, flags: 0x206, align: 4, bytes: &[0u8; 4], link: 0, info: 0, entsize: 0 },
        ElfSection { name: b".data", kind: 1, flags: 0x3, align: 8, bytes: &[0u8; 16], link: 0, info: 0, entsize: 0 },
        ElfSection { name: b".rela.data", kind: 4, flags: 0x40, align: 8, bytes: &rela_data, link: 7, info: 5, entsize: 24 },
        ElfSection { name: b".symtab", kind: 2, flags: 0, align: 8, bytes: &symtab, link: 8, info: 2, entsize: 24 },
        ElfSection { name: b".strtab", kind: 3, flags: 0, align: 1, bytes: &strtab, link: 0, info: 0, entsize: 0 },
        ElfSection { name: b".note.GNU-stack", kind: 1, flags: 0, align: 1, bytes: &[], link: 0, info: 0, entsize: 0 },
    ];
    let file = elf(&sections);
    let object = with alloc = alloc { object::read(Platform::LinuxArm64, &file).expect("the ELF object reads") };
    let object = LinearGuard::new(object, |value| value.drop_with(alloc));

    let kinds: std::vec::Vec<SectionKind> = object.sections.iter().map(|s| s.kind).collect();
    use SectionKind::{Code, Data, Skip};
    assert_eq!(kinds, [Skip, Code, Skip, Skip, Code, Data, Skip, Skip, Skip, Skip, Skip]);
    assert_eq!(object.sections[4].name, &b".text.f"[..]);
    assert_eq!(object.sections[1].align_log2, 2);
    assert_eq!(object.sections[1].relocs, 0..4);
    assert_eq!(object.sections[4].relocs, 4..4);
    assert_eq!(object.sections[5].relocs, 4..6);

    let r = |section, offset, kind, to, addend| Reloc { section, offset, kind, to, addend };
    let want = [
        r(1, 0, RelocKind::Branch26, RelocTo::Symbol(4), 0),
        r(1, 4, RelocKind::Page21, RelocTo::Section(1), 8),
        r(1, 8, RelocKind::PageOff12 { scale_log2: 3 }, RelocTo::Section(1), 8),
        r(1, 12, RelocKind::GotPage21, RelocTo::Symbol(5), 0),
        r(5, 0, RelocKind::Rel32, RelocTo::Symbol(2), -4),
        r(5, 8, RelocKind::Abs64, RelocTo::Symbol(3), 0),
    ];
    assert_eq!(&object.relocs[..], &want[..]);

    assert_eq!(object.symbols.len(), 7);
    assert_eq!((object.symbols[2].def, object.symbols[2].bind), (Def::In { section: 4, offset: 0 }, Bind::Weak));
    let g = &object.symbols[3];
    assert_eq!((g.def, g.bind, g.hidden), (Def::In { section: 1, offset: 4 }, Bind::Global, true));
    assert_eq!((object.symbols[4].def, object.symbols[4].bind), (Def::Undefined, Bind::Global));
    assert_eq!((object.symbols[5].def, object.symbols[5].bind), (Def::Undefined, Bind::WeakUndefined));
    assert_eq!(object.symbols[6].def, Def::Common { size: 8, align_log2: 4 });

    assert_eq!(object.groups.len(), 1);
    assert_eq!(object.groups[0].signature, &b"f"[..]);
    assert_eq!(&object.groups[0].sections[..], &[4u32][..]);
    assert!(object.unwind.is_empty());
}

/// `<mach-o/arm64/reloc.h>` defines `r_type` 0 to 11 (`ARM64_RELOC_UNSIGNED` ..
/// `ARM64_RELOC_AUTHENTICATED_POINTER`); 15 is none of them. A form the reader does not know
/// is refused by name with its value, never guessed. Expected:
/// `Unsupported { what: "mach-o reloc", value: 15, .. }`.
#[test]
fn refuses_unknown_reloc() {
    let alloc = Alloc::global();
    let text = words(&[0xd503_201f]); // nop
    let relocs = [(0, reloc_word(0, false, 2, true, 15))];
    let sections = [MachSection { segment: b"__TEXT", name: b"__text", flags: 0x8000_0400, align_log2: 2, bytes: &text, relocs: &relocs }];
    let symbols = [MachSymbol { name: b"_x", n_type: 0x01, n_sect: 0, n_desc: 0, value: 0 }];
    let file = macho(&sections, &symbols);
    let refused = with alloc = alloc { object::read(Platform::MacosArm64, &file).err().expect("type 15 is refused") };
    println!("{refused:?}");
    assert!(matches!(refused, ReadError::Unsupported { what: "mach-o reloc", value: 15, .. }), "{refused:?}");
}

/// ar(5)'s thin form (`!<thin>\n`) keeps members in other files by path; a record must hold its
/// bytes, so it is refused by name. Expected: `Thin`.
#[test]
fn refuses_thin() {
    let refused = with alloc = Alloc::global() { ar::read(b"!<thin>\n").err().expect("a thin archive is refused") };
    assert_eq!(refused, ArError::Thin);
}

/// `<mach-o/loader.h>`: `S_LITERAL_POINTERS` (`0x5`, e.g. `__DATA,__objc_selrefs` and
/// `__DATA_CONST,__objc_selrefs` with `S_ATTR_NO_DEAD_STRIP`) holds pointer-sized references into
/// literal sections (`__TEXT,__objc_methname`, `S_CSTRING_LITERALS`) and must be classified as
/// writable `SectionKind::Data` so its `ARM64_RELOC_UNSIGNED` relocations (both extern and
/// non-extern) receive load-time rebase fixups. Sibling literal/data/TLS/init section types
/// (`S_4BYTE_LITERALS`, `S_8BYTE_LITERALS`, `S_16BYTE_LITERALS`, `S_COALESCED`, `S_ZEROFILL`,
/// `S_GB_ZEROFILL`, `S_THREAD_LOCAL_*`, `S_MOD_INIT_FUNC_POINTERS`, `S_MOD_TERM_FUNC_POINTERS`)
/// classify to their exact `SectionKind`.
#[test]
fn macho_reads_literal_pointers_and_sibling_literal_sections() {
    let alloc = Alloc::global();
    // adrp x8, L_OBJC_SELECTOR_REFERENCES_0@PAGE; ldr x1, [x8, L_OBJC_SELECTOR_REFERENCES_0@PAGEOFF]
    let text = words(&[0x9000_0008, 0xf940_0101]);
    let methname = b"notify:\0init\0";
    // Section 0 (__text, len 8, align 2) sits at 0..8, so section 1 (__objc_methname, align 0) sits at 8.
    let methname_addr = 8u64;
    let mut selrefs = obj::bytes();
    selrefs.extend_from_slice(&0u64.to_le_bytes()); // extern reloc to L_OBJC_METH_VAR_NAME_0 ("notify:")
    selrefs.extend_from_slice(&(methname_addr + 8).to_le_bytes()); // non-extern reloc to __objc_methname + 8 ("init")
    let (unsigned, page21, pageoff12) = (0, 3, 4);
    let text_relocs = [
        (0, reloc_word(1, true, 2, true, page21)),
        (4, reloc_word(1, false, 2, true, pageoff12)),
    ];
    let selref_relocs = [
        (0, reloc_word(0, false, 3, true, unsigned)),
        (8, reloc_word(2, false, 3, false, unsigned)),
    ];
    let const_selref_relocs = [(0, reloc_word(0, false, 3, true, unsigned))];
    let z4 = [0u8; 4];
    let z8 = [0u8; 8];
    let z16 = [0u8; 16];
    let z24 = [0u8; 24];
    let z32 = [0u8; 32];
    let sections = [
        MachSection { segment: b"__TEXT", name: b"__text", flags: 0x8000_0400, align_log2: 2, bytes: &text, relocs: &text_relocs },
        MachSection { segment: b"__TEXT", name: b"__objc_methname", flags: 0x2, align_log2: 0, bytes: methname, relocs: &[] },
        MachSection { segment: b"__DATA", name: b"__objc_selrefs", flags: 0x1000_0005, align_log2: 3, bytes: &selrefs, relocs: &selref_relocs },
        MachSection { segment: b"__DATA_CONST", name: b"__objc_selrefs", flags: 0x1000_0005, align_log2: 3, bytes: &z8, relocs: &const_selref_relocs },
        MachSection { segment: b"__TEXT", name: b"__literal4", flags: 0x3, align_log2: 2, bytes: &z4, relocs: &[] },
        MachSection { segment: b"__TEXT", name: b"__literal8", flags: 0x4, align_log2: 3, bytes: &z8, relocs: &[] },
        MachSection { segment: b"__TEXT", name: b"__literal16", flags: 0xe, align_log2: 4, bytes: &z16, relocs: &[] },
        MachSection { segment: b"__DATA", name: b"__literal8", flags: 0x4, align_log2: 3, bytes: &z8, relocs: &[] },
        MachSection { segment: b"__DATA", name: b"__objc_protolist", flags: 0x1000_000b, align_log2: 3, bytes: &z8, relocs: &[] },
        MachSection { segment: b"__DATA", name: b"__cfstring", flags: 0x0, align_log2: 3, bytes: &z32, relocs: &[] },
        MachSection { segment: b"__DATA", name: b"__bss", flags: 0x1, align_log2: 3, bytes: &z8, relocs: &[] },
        MachSection { segment: b"__DATA", name: b"__gb_bss", flags: 0xc, align_log2: 3, bytes: &z8, relocs: &[] },
        MachSection { segment: b"__DATA", name: b"__thread_data", flags: 0x11, align_log2: 2, bytes: &z4, relocs: &[] },
        MachSection { segment: b"__DATA", name: b"__thread_bss", flags: 0x12, align_log2: 2, bytes: &z4, relocs: &[] },
        MachSection { segment: b"__DATA", name: b"__thread_vars", flags: 0x13, align_log2: 3, bytes: &z24, relocs: &[] },
        MachSection { segment: b"__DATA", name: b"__mod_init_func", flags: 0x9, align_log2: 3, bytes: &z8, relocs: &[] },
        MachSection { segment: b"__DATA", name: b"__mod_term_func", flags: 0xa, align_log2: 3, bytes: &z8, relocs: &[] },
    ];
    let symbols = [
        MachSymbol { name: b"L_OBJC_METH_VAR_NAME_0", n_type: 0x0e, n_sect: 2, n_desc: 0, value: 0 },
        MachSymbol { name: b"L_OBJC_SELECTOR_REFERENCES_0", n_type: 0x0e, n_sect: 3, n_desc: 0, value: 0 },
    ];
    assert_eq!(obj::macho_addresses(&sections)[1], methname_addr);
    let file = macho(&sections, &symbols);
    let object = with alloc = alloc { object::read(Platform::MacosArm64, &file).expect("ObjC/literal Mach-O object reads") };
    let object = LinearGuard::new(object, |value| value.drop_with(alloc));

    let kinds: std::vec::Vec<SectionKind> = object.sections.iter().map(|s| s.kind).collect();
    assert_eq!(
        kinds,
        [
            SectionKind::Code,
            SectionKind::CStrings,
            SectionKind::Data,         // __DATA,__objc_selrefs (S_LITERAL_POINTERS)
            SectionKind::Data,         // __DATA_CONST,__objc_selrefs (S_LITERAL_POINTERS)
            SectionKind::ReadOnly,     // __TEXT,__literal4
            SectionKind::ReadOnly,     // __TEXT,__literal8
            SectionKind::ReadOnly,     // __TEXT,__literal16
            SectionKind::Data,         // __DATA,__literal8
            SectionKind::Data,         // __DATA,__objc_protolist (S_COALESCED)
            SectionKind::Data,         // __DATA,__cfstring
            SectionKind::ZeroFill,     // __DATA,__bss
            SectionKind::ZeroFill,     // __DATA,__gb_bss
            SectionKind::ThreadData,   // __DATA,__thread_data
            SectionKind::ThreadZero,   // __DATA,__thread_bss
            SectionKind::ThreadVars,   // __DATA,__thread_vars
            SectionKind::InitPointers, // __DATA,__mod_init_func
            SectionKind::TermPointers, // __DATA,__mod_term_func
        ]
    );
    assert_eq!(object.sections[2].align_log2, 3);
    assert_eq!(object.sections[2].size, 16);
    assert_eq!(object.sections[2].relocs, 2..4);
    assert_eq!(object.sections[3].relocs, 4..5);
    let want = [
        Reloc { section: 0, offset: 0, kind: RelocKind::Page21, to: RelocTo::Symbol(1), addend: 0 },
        Reloc { section: 0, offset: 4, kind: RelocKind::PageOff12 { scale_log2: 3 }, to: RelocTo::Symbol(1), addend: 0 },
        Reloc { section: 2, offset: 0, kind: RelocKind::Abs64, to: RelocTo::Symbol(0), addend: 0 },
        Reloc { section: 2, offset: 8, kind: RelocKind::Abs64, to: RelocTo::Section(1), addend: 8 },
        Reloc { section: 3, offset: 0, kind: RelocKind::Abs64, to: RelocTo::Symbol(0), addend: 0 },
    ];
    assert_eq!(&object.relocs[..], &want[..]);
}

/// Indirect-symbol-table, linker-output-only, and dyld-special Mach-O section types that cannot
/// be laid as plain data without extra linker semantics are refused explicitly with their section
/// type value (rule 3, `no-fallback`).
#[test]
fn refuses_unsupported_macho_section_types() {
    let alloc = Alloc::global();
    let z8 = [0u8; 8];
    for ty in [0x6u32, 0x7, 0x8, 0xd, 0xf, 0x10, 0x14, 0x15, 0x16, 0x7f] {
        let sections = [MachSection { segment: b"__DATA", name: b"__unsupported", flags: ty, align_log2: 3, bytes: &z8, relocs: &[] }];
        let file = macho(&sections, &[]);
        let refused = with alloc = alloc { object::read(Platform::MacosArm64, &file).err().expect("unsupported section type is refused") };
        assert!(
            matches!(refused, ReadError::Unsupported { what: "mach-o section type", value, .. } if value == ty),
            "type {ty:#x}: {refused:?}"
        );
    }
}

/// Issue #2987 (`mac-notification-sys` `libnotify.a`): end-to-end parse -> resolve -> lay on a
/// synthetic BSD static archive containing a Mach-O arm64 ObjC member with `__DATA,__objc_selrefs`
/// (`S_LITERAL_POINTERS = 0x5`, extern + non-extern pointers to `__TEXT,__objc_methname`),
/// sibling literal pools (`__literal4`/`__literal8`/`__literal16`), `__objc_ivar`,
/// `__objc_protolist` (`S_COALESCED`), and `__objc_imageinfo`.
#[test]
fn objc_archive_with_literal_pointers_resolves_and_lays_out() {
    use blaze_hash::FixedState;
    use blaze_native::image::{FixTo, Fixup, Import, Region};
    use blaze_native::layout::{Layout, lay};
    use blaze_native::resolve::{Input, InputKind, Origin, Wanted, plan};

    let alloc = Alloc::global();
    // adrp x8, L_OBJC_SELECTOR_REFERENCES_0@PAGE; ldr x1, [x8, ...@PAGEOFF]; bl _objc_msgSend
    let text = words(&[0x9000_0008, 0xf940_0101, 0x9400_0000]);
    let methname = b"deliverNotification:\0init\0";
    // Section 0 (__text, len 12, align 2) sits at 0..12, so section 1 (__objc_methname, align 0) sits at 12.
    let methname_addr = 12u64;
    let init_off = 21u64;
    assert_eq!(&methname[init_off as usize..], b"init\0");
    let mut selrefs = obj::bytes();
    selrefs.extend_from_slice(&0u64.to_le_bytes()); // extern reloc -> L_OBJC_METH_VAR_NAME_0
    selrefs.extend_from_slice(&(methname_addr + init_off).to_le_bytes()); // non-extern reloc -> __objc_methname + 21
    let (unsigned, branch26, page21, pageoff12) = (0, 2, 3, 4);
    let text_relocs = [
        (0, reloc_word(3, true, 2, true, page21)),
        (4, reloc_word(3, false, 2, true, pageoff12)),
        (8, reloc_word(1, true, 2, true, branch26)),
    ];
    let selref_relocs = [
        (0, reloc_word(2, false, 3, true, unsigned)),
        (8, reloc_word(2, false, 3, false, unsigned)),
    ];
    let proto_relocs = [(0, reloc_word(4, false, 3, true, unsigned))];
    let z4 = [0u8; 4];
    let z8 = [0u8; 8];
    let z16 = [0u8; 16];
    let sections = [
        MachSection { segment: b"__TEXT", name: b"__text", flags: 0x8000_0400, align_log2: 2, bytes: &text, relocs: &text_relocs },
        MachSection { segment: b"__TEXT", name: b"__objc_methname", flags: 0x2, align_log2: 0, bytes: methname, relocs: &[] },
        MachSection { segment: b"__TEXT", name: b"__literal4", flags: 0x3, align_log2: 2, bytes: &z4, relocs: &[] },
        MachSection { segment: b"__TEXT", name: b"__literal8", flags: 0x4, align_log2: 3, bytes: &z8, relocs: &[] },
        MachSection { segment: b"__TEXT", name: b"__literal16", flags: 0xe, align_log2: 4, bytes: &z16, relocs: &[] },
        MachSection { segment: b"__DATA", name: b"__objc_ivar", flags: 0x0, align_log2: 2, bytes: &z4, relocs: &[] },
        MachSection { segment: b"__DATA", name: b"__objc_selrefs", flags: 0x1000_0005, align_log2: 3, bytes: &selrefs, relocs: &selref_relocs },
        MachSection { segment: b"__DATA", name: b"__objc_protolist", flags: 0x1000_000b, align_log2: 3, bytes: &z8, relocs: &proto_relocs },
        MachSection { segment: b"__DATA", name: b"__data", flags: 0x0, align_log2: 3, bytes: &z8, relocs: &[] },
        MachSection { segment: b"__DATA", name: b"__objc_imageinfo", flags: 0x1000_0000, align_log2: 0, bytes: &z8, relocs: &[] },
    ];
    let symbols = [
        MachSymbol { name: b"_send_notification", n_type: 0x0f, n_sect: 1, n_desc: 0, value: 0 },
        MachSymbol { name: b"_objc_msgSend", n_type: 0x01, n_sect: 0, n_desc: 0, value: 0 },
        MachSymbol { name: b"L_OBJC_METH_VAR_NAME_0", n_type: 0x0e, n_sect: 2, n_desc: 0, value: 0 },
        MachSymbol { name: b"L_OBJC_SELECTOR_REFERENCES_0", n_type: 0x0e, n_sect: 7, n_desc: 0, value: 0 },
        MachSymbol { name: b"l__OBJC_PROTOCOL_0", n_type: 0x0e, n_sect: 9, n_desc: 0, value: 0 },
    ];
    assert_eq!(obj::macho_addresses(&sections)[1], methname_addr);
    let obj_bytes = macho(&sections, &symbols);

    let mut member_data = obj::bytes();
    member_data.extend_from_slice(b"54532c69c7c8f551-notify.o\0\0\0");
    member_data.extend_from_slice(&obj_bytes);
    let mut ar = Ar::start();
    ar.member(b"#1/28", &member_data);

    let notify_origin = Origin { package: "mac_notification_sys", file: "libnotify.a" };
    let inputs = [Input { from: notify_origin, bytes: &ar.bytes, kind: InputKind::Archive { whole: false } }];
    let roots = [b"_send_notification".as_slice()];
    let resolved = plan(
        Platform::MacosArm64,
        &inputs,
        Wanted { roots: &roots, rust: &[], libraries: &[] },
        FixedState,
        alloc,
    )
    .expect("ObjC archive resolves");
    let resolved = LinearGuard::new(resolved, |value| value.drop_with(alloc));
    assert_eq!(resolved.objects.len(), 1);
    assert_eq!(resolved.objects[0].name, b"54532c69c7c8f551-notify.o");

    let image = lay(&resolved, &inputs, Layout::MACOS_ARM64, alloc).expect("ObjC archive lays out cleanly");
    let image = LinearGuard::new(image, |value| value.drop_with(alloc));
    assert_eq!(image.imports.as_slice(), &[Import { name: b"_objc_msgSend", weak: false }]);

    let const_at = image.region(Region::Const).expect("Const region").at;
    let data_at = image.region(Region::Data).expect("Data region").at;
    // Descriptor (48 bytes) + __objc_ivar (4 bytes) -> padded to 8-byte alignment (+56) for __objc_selrefs.
    let selrefs_at = data_at + 56;
    assert_eq!(selrefs_at % 8, 0, "__objc_selrefs must remain 8-byte aligned");
    let read_u64 = |addr: u64| -> u64 {
        let i = (addr - image.file_start) as usize;
        u64::from_le_bytes(image.bytes[i..i + 8].try_into().expect("8 bytes"))
    };
    assert_eq!(&image.bytes[(const_at - image.file_start) as usize..(const_at - image.file_start) as usize + methname.len()], methname);
    assert_eq!(read_u64(selrefs_at), const_at, "extern selref points to deliverNotification:");
    assert_eq!(read_u64(selrefs_at + 8), const_at + init_off, "non-extern selref points to init");
    assert!(image.fixups.contains(&Fixup { at: selrefs_at, to: FixTo::rebase(const_at) }));
    assert!(image.fixups.contains(&Fixup { at: selrefs_at + 8, to: FixTo::rebase(const_at + init_off) }));
}
