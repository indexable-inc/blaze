//! W5 (NATIVE.md 3.1, 3.4, 3.5, 3.6): the native library record written as an ELF shared object
//! around a hand-laid `blaze_native::image::Image`, read back by a reader here (no dlopen: the host
//! test is macOS's; W11 loads it on Linux).
//!
//! Formats quoted from the System V gABI and glibc's `<elf.h>`: `Elf64_Ehdr` (e_ident
//! "\x7fELF", class 2, data 1; e_type at 16 `ET_DYN` 3, e_machine at 18 `EM_AARCH64` 183, e_phoff
//! at 32, e_phnum at 56), `Elf64_Phdr` (56 bytes: p_type, p_flags, p_offset, p_vaddr, p_paddr,
//! p_filesz, p_memsz, p_align; `PT_LOAD` 1, `PT_DYNAMIC` 2, `PT_TLS` 7), `Elf64_Dyn` (16 bytes:
//! d_tag, d_val; `DT_NEEDED` 1, `DT_STRTAB` 5, `DT_SYMTAB` 6, `DT_RELA` 7, `DT_RELASZ` 8,
//! `DT_SONAME` 14, `DT_FLAGS` 30, `DT_RELACOUNT` 0x6ffffff9, `DT_GNU_HASH` 0x6ffffef5;
//! `DF_BIND_NOW` 0x8, `DF_STATIC_TLS` 0x10), `Elf64_Sym` (24 bytes: st_name, st_info, st_other,
//! st_shndx, st_value, st_size; `STB_WEAK` 2), `Elf64_Rela` (24 bytes: r_offset, r_info = sym << 32
//! | type, r_addend); the AArch64 ELF ABI's `R_AARCH64_ABS64` 257, `GLOB_DAT` 1025, `RELATIVE`
//! 1027, `TLS_TPREL64` 1030, `TLSDESC` 1031; the GNU hash table as glibc's `_dl_setup_hash` and
//! `do_lookup_x` read it (nbuckets, symoffset, bloom_size, bloom_shift, bloom words, buckets,
//! chains; `dl_new_hash`).
//!
//! Without the piece: "unresolved import `blaze_export::native_so`".

mod common;

use common::{guard, guard_bytes};
use blaze_export::native_so::{SoError, write};
use blaze_native::Platform;
use blaze_native::image::{FixTo, Fixup, Image, Import, Placed, Region, TlsReloc};
use blaze_native::libraries::{Library, LibraryKind, Source, source};
use blaze_own::{Alloc, cap};

const SONAME: &str = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
const START: u64 = 0x1_0000;
const RET: u32 = 0xd65f_03c0;

const PT_LOAD: u32 = 1;
const PT_DYNAMIC: u32 = 2;
const PT_TLS: u32 = 7;
const DT_NEEDED: u64 = 1;
const DT_STRTAB: u64 = 5;
const DT_SYMTAB: u64 = 6;
const DT_RELA: u64 = 7;
const DT_RELASZ: u64 = 8;
const DT_SONAME: u64 = 14;
const DT_FLAGS: u64 = 30;
const DT_RELACOUNT: u64 = 0x6FFF_FFF9;
const DT_GNU_HASH: u64 = 0x6FFF_FEF5;
const DF_STATIC_TLS: u64 = 0x10;

fn alloc() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

fn put32(bytes: &mut [u8], at: u64, value: u32) {
    let i = (at - START) as usize;
    bytes[i..i + 4].copy_from_slice(&value.to_le_bytes());
}

fn put64(bytes: &mut [u8], at: u64, value: u64) {
    let i = (at - START) as usize;
    bytes[i..i + 8].copy_from_slice(&value.to_le_bytes());
}

/// Two C functions (`c_entry` at 0x10000, `c_entry2` at 0x10004); a Got of the cell bound to
/// `puts` (0x20000), an initial-exec TLS cell (0x20008, only when `tp_rel`) and a TLS descriptor
/// pair (0x20010); Data at 0x30000: the BNL2 descriptor (one word, one init, one pointer row), its
/// names table (`rust_six`), its pointer row, then a pointer to `c_entry` (0x30050), a pointer to
/// `weak_hook + 8` (0x30058) and C data holding Rust word 0 (0x30060, the launcher's); one word
/// cell (0x30068); one initializer (`c_entry2`, 0x30070); an 8-byte `.tdata` variable `c_tls`
/// (0x30080, value 7) and an 8-byte `.tbss` one (0x30088); 16 bytes of zero fill; libraries c, m,
/// pthread.
fn image(tp_rel: bool) -> common::TestGuard<Image<'static>> {
    with alloc = alloc() {
        let mut regions = cap::Vec::new();
        let rows: [(Region, u64, u64, u8); 12] = [
            (Region::Text, 0x1_0000, 8, 2),
            (Region::Const, 0x1_0008, 0, 0),
            (Region::EhFrame, 0x1_0008, 0, 3),
            (Region::UnwindInfo, 0x1_0008, 0, 2),
            (Region::Got, 0x2_0000, 0x20, 4),
            (Region::Data, 0x3_0000, 0x68, 3),
            (Region::Words, 0x3_0068, 8, 3),
            (Region::Inits, 0x3_0070, 8, 3),
            (Region::ThreadVars, 0x3_0078, 0, 3),
            (Region::ThreadData, 0x3_0080, 8, 3),
            (Region::ThreadZero, 0x3_0088, 8, 3),
            (Region::Zero, 0x3_0090, 16, 3),
        ];
        for (region, at, len, align_log2) in rows {
            regions.push(Placed { region, at, len, align_log2 });
        }
        let mut bytes = cap::Vec::new();
        bytes.resize((0x3_0088 - START) as usize, 0);
        put32(&mut bytes, 0x1_0000, RET);
        put32(&mut bytes, 0x1_0004, RET);
        // The descriptor (BNL2, blaze-native descriptor.rs): tag, words, inits, pointers, word_at,
        // init_at, pointer_at, name_at; the names table; one pointer row (cell 0x30060, word 0).
        put32(&mut bytes, 0x3_0000, 0x424e_4c32);
        put32(&mut bytes, 0x3_0004, 1);
        put32(&mut bytes, 0x3_0008, 1);
        put32(&mut bytes, 0x3_000C, 1);
        put64(&mut bytes, 0x3_0010, 0x3_0068);
        put64(&mut bytes, 0x3_0018, 0x3_0070);
        put64(&mut bytes, 0x3_0020, 0x3_0040);
        put64(&mut bytes, 0x3_0028, 0x3_0030);
        put32(&mut bytes, 0x3_0030, 8);
        put32(&mut bytes, 0x3_0034, 8);
        let i = (0x3_0038 - START) as usize;
        bytes[i..i + 8].copy_from_slice(b"rust_six");
        put64(&mut bytes, 0x3_0040, 0x3_0060);
        put64(&mut bytes, 0x3_0080, 7);
        // Planted values in the relocated cells: the writer must leave every one 0 (RELA).
        put64(&mut bytes, 0x3_0050, 0xDEAD);
        put64(&mut bytes, 0x3_0060, 0xBEEF);
        let mut fixups = cap::Vec::new();
        fixups.push(Fixup { at: 0x2_0000, to: FixTo::Import { index: 0, addend: 0 } });
        fixups.push(Fixup { at: 0x3_0050, to: FixTo::rebase(0x1_0000) });
        fixups.push(Fixup { at: 0x3_0058, to: FixTo::Import { index: 1, addend: 8 } });
        fixups.push(Fixup { at: 0x3_0060, to: FixTo::Word { index: 0 } });
        fixups.push(Fixup { at: 0x3_0070, to: FixTo::rebase(0x1_0004) });
        let mut tls = cap::Vec::new();
        if tp_rel {
            tls.push(TlsReloc::TpRel { got_at: 0x2_0008, offset: 0 });
        }
        tls.push(TlsReloc::Desc { got_at: 0x2_0010, offset: 8 });
        let mut imports = cap::Vec::new();
        imports.push(Import { name: b"puts", weak: false });
        imports.push(Import { name: b"weak_hook", weak: true });
        let mut exports = cap::Vec::new();
        exports.push((b"__blaze_native_v1".as_slice(), 0x3_0000));
        exports.push((b"c_entry".as_slice(), 0x1_0000));
        exports.push((b"c_entry2".as_slice(), 0x1_0004));
        exports.push((b"c_tls".as_slice(), 0x3_0080));
        let mut words = cap::Vec::new();
        words.push(b"rust_six".as_slice());
        let mut libraries = cap::Vec::new();
        for name in ["c", "m", "pthread"] {
            match source(Platform::LinuxArm64, Library { kind: LibraryKind::Dylib, name }) {
                Ok(Source::Linked(linked)) => libraries.push(linked),
                Ok(Source::Stub(_)) => panic!("unexpected SDK stub for Linux library `{name}`"),
                Err(error) => panic!("resolve Linux library `{name}`: {error:?}"),
            }
        }
        guard(Image {
            platform: Platform::LinuxArm64,
            regions,
            bytes,
            file_start: START,
            end: 0x3_00A0,
            fixups,
            tls,
            imports,
            exports,
            words,
            inits: 1,
            descriptor_at: 0x3_0000,
            libraries,
            unwind: cap::Vec::new(),
            frames: cap::Vec::new(),
            eh_pointers: cap::Vec::new(),
        })
    }
}

fn u16_at(b: &[u8], at: usize) -> u16 {
    u16::from_le_bytes([b[at], b[at + 1]])
}

fn u32_at(b: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(b[at..at + 4].try_into().expect("4 bytes"))
}

fn u64_at(b: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(b[at..at + 8].try_into().expect("8 bytes"))
}

fn cstr(b: &[u8], at: usize) -> &[u8] {
    let len = b[at..].iter().position(|&c| c == 0).expect("a NUL-terminated string");
    &b[at..at + len]
}

/// One program header: (type, flags, offset, vaddr, filesz, memsz).
type Phdr = (u32, u32, u64, u64, u64, u64);

fn phdrs(file: &[u8]) -> cap::Vec<Phdr> using alloc: Alloc<'_> {
    let phoff = u64_at(file, 32) as usize;
    let phnum = u16_at(file, 56) as usize;
    let mut out = cap::Vec::with_capacity(phnum);
    for k in 0..phnum {
        let p = phoff + 56 * k;
        out.push((u32_at(file, p), u32_at(file, p + 4), u64_at(file, p + 8), u64_at(file, p + 16), u64_at(file, p + 32), u64_at(file, p + 40)));
    }
    out
}

/// The file offset of address `v`, through the `PT_LOAD`s as a loader maps them.
fn offset_of(ph: &[Phdr], v: u64) -> usize {
    let p = ph.iter().find(|p| p.0 == PT_LOAD && v >= p.3 && v < p.3 + p.4).expect("an address in a load's file bytes");
    (p.2 + (v - p.3)) as usize
}

/// The dynamic section's entries.
fn dynamic(file: &[u8], ph: &[Phdr]) -> cap::Vec<(u64, u64)> using alloc: Alloc<'_> {
    let d = ph.iter().find(|p| p.0 == PT_DYNAMIC).expect("PT_DYNAMIC");
    let mut at = d.2 as usize;
    let mut out = cap::Vec::new();
    loop {
        let (tag, val) = (u64_at(file, at), u64_at(file, at + 8));
        if tag == 0 {
            return out;
        }
        out.push((tag, val));
        at += 16;
    }
}

fn tag(dynamic: &[(u64, u64)], t: u64) -> u64 {
    dynamic.iter().find(|d| d.0 == t).map(|d| d.1).expect("a dynamic tag")
}

fn written(image: &Image<'static>) -> common::TestBytes {
    let mut out = guard_bytes(cap::Vec::new());
    with alloc = alloc() { write(image, SONAME, &mut out) }.expect("the image is written as a shared object");
    out
}

/// glibc's `do_lookup_x` over `.gnu.hash`: the bloom filter, the bucket, the chain; the symbol's
/// value, or none.
fn gnu_lookup(file: &[u8], ph: &[Phdr], dynamic: &[(u64, u64)], name: &[u8]) -> Option<u64> {
    let h0 = offset_of(ph, tag(dynamic, DT_GNU_HASH));
    let strtab = offset_of(ph, tag(dynamic, DT_STRTAB));
    let symtab = offset_of(ph, tag(dynamic, DT_SYMTAB));
    let (nbuckets, symoffset, bloom_size, shift) = (u32_at(file, h0), u32_at(file, h0 + 4), u32_at(file, h0 + 8), u32_at(file, h0 + 12));
    let mut hash: u32 = 5381;
    for &c in name {
        hash = hash.wrapping_mul(33).wrapping_add(u32::from(c));
    }
    let bloom = h0 + 16;
    let word = u64_at(file, bloom + 8 * ((hash / 64) % bloom_size) as usize);
    if (word >> (hash % 64)) & (word >> ((hash >> shift) % 64)) & 1 == 0 {
        return None;
    }
    let buckets = bloom + 8 * bloom_size as usize;
    let chains = buckets + 4 * nbuckets as usize;
    let mut index = u32_at(file, buckets + 4 * (hash % nbuckets) as usize);
    if index == 0 {
        return None;
    }
    loop {
        let chain = u32_at(file, chains + 4 * (index - symoffset) as usize);
        let s = symtab + 24 * index as usize;
        if (chain | 1) == (hash | 1) && cstr(file, strtab + u32_at(file, s) as usize) == name {
            return Some(u64_at(file, s + 8));
        }
        if chain & 1 == 1 {
            return None;
        }
        index += 1;
    }
}

/// The written shared object read back: ELF64 AArch64 `ET_DYN`; `DT_NEEDED` libc.so.6 then
/// libm.so.6 (c and pthread are both libc.so.6: NATIVE.md 3.5); `DT_SONAME` the record id; a
/// `PT_TLS` of the 8-byte `.tdata` and 8-byte `.tbss` at 0x30080; the relocations: two
/// `R_AARCH64_RELATIVE` first (`DT_RELACOUNT` 2), `GLOB_DAT` of `puts` on the Got cell, the
/// TPREL64 and TLSDESC with symbol 0 and the template offset as the addend, `ABS64` of the weak
/// `weak_hook` + 8, and none at the launcher's cell 0x30060, whose file bytes (like every relocated
/// cell's) are 0; `__blaze_native_v1` and `c_tls` found through `.gnu.hash`.
/// Prints: `native_so: DT_NEEDED [libc.so.6, libm.so.6], PT_TLS 8+8 at 0x30080, 6 relocations (2 relative), __blaze_native_v1 at 0x30000 by DT_GNU_HASH`
#[test]
fn so_shape() {
    let alloc = alloc();
    let file = written(&image(true));
    assert_eq!(&file[..7], &[0x7F, b'E', b'L', b'F', 2, 1, 1], "ELF64 little-endian, version 1");
    assert_eq!((u16_at(&file, 16), u16_at(&file, 18)), (3, 183), "ET_DYN for EM_AARCH64");
    with alloc = alloc {
        let ph = phdrs(&file);
        let d = dynamic(&file, &ph);
        let strtab = offset_of(&ph, tag(&d, DT_STRTAB));
        let needed = d.iter().filter(|e| e.0 == DT_NEEDED).map(|e| cstr(&file, strtab + e.1 as usize));
        assert!(needed.eq([&b"libc.so.6"[..], &b"libm.so.6"[..]]));
        assert_eq!(cstr(&file, strtab + tag(&d, DT_SONAME) as usize), SONAME.as_bytes());
        let tls = ph.iter().find(|p| p.0 == PT_TLS).expect("PT_TLS when ThreadData is non-empty");
        assert_eq!((tls.3, tls.4, tls.5), (0x3_0080, 8, 16), "the template: .tdata then .tbss");
        assert_eq!(u64_at(&file, tls.2 as usize), 7, "the template's file bytes hold .tdata's value");

        let rela = offset_of(&ph, tag(&d, DT_RELA));
        let n = (tag(&d, DT_RELASZ) / 24) as usize;
        let rows = (0..n).map(|k| {
            let r = rela + 24 * k;
            let info = u64_at(&file, r + 8);
            (u64_at(&file, r), info >> 32, info & 0xFFFF_FFFF, u64_at(&file, r + 16) as i64)
        });
        let want: [(u64, u64, u64, i64); 6] = [
            (0x3_0050, 0, 1027, 0x1_0000),
            (0x3_0070, 0, 1027, 0x1_0004),
            (0x2_0000, 1, 1025, 0),
            (0x2_0008, 0, 1030, 0),
            (0x2_0010, 0, 1031, 8),
            (0x3_0058, 2, 257, 8),
        ];
        assert!(rows.eq(want));
        assert_eq!(tag(&d, DT_RELACOUNT), 2);
        for &(at, ..) in want.iter().chain([(0x3_0060, 0, 0, 0)].iter()) {
            assert_eq!(u64_at(&file, offset_of(&ph, at)), 0, "the cell at {at:#x} holds 0 in the file");
        }
        let symtab = offset_of(&ph, tag(&d, DT_SYMTAB));
        let weak = symtab + 24 * 2;
        assert_eq!(cstr(&file, strtab + u32_at(&file, weak) as usize), b"weak_hook");
        assert_eq!((file[weak + 4] >> 4, u16_at(&file, weak + 6)), (2, 0), "weak_hook: STB_WEAK, undefined");

        assert_eq!(gnu_lookup(&file, &ph, &d, b"__blaze_native_v1"), Some(0x3_0000));
        assert_eq!(gnu_lookup(&file, &ph, &d, b"c_entry2"), Some(0x1_0004));
        assert_eq!(gnu_lookup(&file, &ph, &d, b"c_tls"), Some(0), "a TLS export's value is its template offset");
        assert_eq!(gnu_lookup(&file, &ph, &d, b"puts"), None, "an import is not a definition");
        println!(
            "native_so: DT_NEEDED [libc.so.6, libm.so.6], PT_TLS {}+{} at {:#x}, {} relocations ({} relative), __blaze_native_v1 at 0x30000 by DT_GNU_HASH",
            tls.4,
            tls.5 - tls.4,
            tls.3,
            n,
            tag(&d, DT_RELACOUNT)
        );
        d.free();
        ph.free();
    }
}

/// `DF_STATIC_TLS` is set exactly when an initial-exec relocation (`TlsReloc::TpRel`) exists
/// (NATIVE.md 3.6): glibc then serves it from its static surplus or fails the load by name.
/// Prints: `native_so: DT_FLAGS 0x8 without a TpRel, 0x18 with one`
#[test]
fn static_tls_flag_follows_tp_rel() {
    let flags = |tp_rel: bool| {
        let file = written(&image(tp_rel));
        with alloc = alloc() {
            let ph = phdrs(&file);
            let entries = dynamic(&file, &ph);
            let flags = tag(&entries, DT_FLAGS);
            entries.free();
            ph.free();
            flags
        }
    };
    let (without, with) = (flags(false), flags(true));
    assert_eq!(without & DF_STATIC_TLS, 0);
    assert_eq!(with & DF_STATIC_TLS, DF_STATIC_TLS);
    println!("native_so: DT_FLAGS {without:#x} without a TpRel, {with:#x} with one");
}

/// The bytes are a function of the image and the soname (NATIVE.md 3.10).
/// Prints: `native_so: two writes, N equal bytes`
#[test]
fn same_bytes_twice() {
    let one = written(&image(true));
    let two = written(&image(true));
    assert_eq!(one[..], two[..]);
    println!("native_so: two writes, {} equal bytes", one.len());
}

/// A macOS image is W4's, refused by name; so is an empty soname.
/// Prints: `native_so: NotLinux, Soname { len: 0 }`
#[test]
fn mac_image_and_empty_soname_refused() {
    let mut mac = image(false);
    mac.platform = Platform::MacosArm64;
    let mut out = guard_bytes(cap::Vec::new());
    assert_eq!(with alloc = alloc() { write(&mac, SONAME, &mut out) }, Err(SoError::NotLinux));
    assert_eq!(with alloc = alloc() { write(&image(false), "", &mut out) }, Err(SoError::Soname { len: 0 }));
    println!("native_so: NotLinux, Soname {{ len: 0 }}");
}

/// Even when a Linux native image declares ZERO explicit libraries (no `-lm`), `native_so::write`
/// emits `DT_NEEDED [libc.so.6, libm.so.6]`, so `dlopen(..., RTLD_NOW | RTLD_LOCAL)` +
/// `dlsym(handle, ...)` resolves IEEE-754 math symbols (`log2`, `sin`, `cos`, `pow`, `exp`,
/// `fmod`, `cbrt`, `fma`, `hypot`, `atan2`, `log2f`) for Rust code in programs that link C.
#[test]
fn bare_linux_so_links_libm_for_rtld_local_dlsym() {
    let mut img = image(false);
    img.libraries.clear();
    let file = written(&img);
    with alloc = alloc() {
        let ph = phdrs(&file);
        let entries = dynamic(&file, &ph);
        let strtab = offset_of(&ph, tag(&entries, DT_STRTAB));
        let needed = entries.iter().filter(|e| e.0 == DT_NEEDED).map(|e| cstr(&file, strtab + usize::try_from(e.1).expect("DT_NEEDED offset")));
        assert!(needed.eq([&b"libc.so.6"[..], &b"libm.so.6"[..]]));
        entries.free();
        ph.free();
    }

    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    {
        use core::ffi::{CStr, c_char, c_int, c_void};
        use core::fmt::Write as _;

        const RTLD_NOW: c_int = 0x2;
        const RTLD_LOCAL: c_int = 0x0;
        // SAFETY: These declarations use the Linux dlfcn.h C ABI and pointer types.
        unsafe extern "C" {
            fn dlopen(filename: *const c_char, flags: c_int) -> *mut c_void;
            fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
            fn dlclose(handle: *mut c_void) -> c_int;
            fn dlerror() -> *const c_char;
        }

        let mut filename = blaze_own::FixedString::<64>::new();
        write!(&mut filename, "blaze-native-so-libm-{}.so", std::process::id()).unwrap();
        let path = std::env::temp_dir().join(filename.as_str());
        std::fs::write(&path, &file[..]).expect("write temp native .so");
        let cpath = std::ffi::CString::new(path.to_str().expect("utf8 path")).expect("cstr path");
        // SAFETY: `cpath` is a live NUL-terminated path to a valid ELF64 AArch64 shared object.
        let handle = unsafe { dlopen(cpath.as_ptr(), RTLD_NOW | RTLD_LOCAL) };
        let _ = std::fs::remove_file(&path);
        if handle.is_null() {
            // SAFETY: `dlerror` returns null or a NUL-terminated string after a failed `dlopen`.
            let err = unsafe { dlerror() };
            if err.is_null() {
                panic!("dlopen(RTLD_NOW | RTLD_LOCAL) failed: (null)");
            }
            // SAFETY: The non-null, NUL-terminated diagnostic stays live until the next
            // dlerror call on this thread. We read it immediately.
            let msg = unsafe { CStr::from_ptr(err) };
            panic!("dlopen(RTLD_NOW | RTLD_LOCAL) failed: {}", msg.to_string_lossy());
        }

        let lookup = |sym: &CStr| -> *mut c_void {
            // SAFETY: `handle` is live from `dlopen` and `sym` is a live NUL-terminated name.
            let ptr = unsafe { dlsym(handle, sym.as_ptr()) };
            assert!(!ptr.is_null(), "dlsym(handle, {:?}) returned null", sym);
            ptr
        };

        // SAFETY: dlsym returns non-null function addresses with the listed libm C
        // signatures on Linux AArch64. The handle stays open through the last call
        // and we close it exactly once.
        unsafe {
            let f_log2: extern "C" fn(f64) -> f64 = core::mem::transmute(lookup(c"log2"));
            let f_log2f: extern "C" fn(f32) -> f32 = core::mem::transmute(lookup(c"log2f"));
            let f_sin: extern "C" fn(f64) -> f64 = core::mem::transmute(lookup(c"sin"));
            let f_cos: extern "C" fn(f64) -> f64 = core::mem::transmute(lookup(c"cos"));
            let f_pow: extern "C" fn(f64, f64) -> f64 = core::mem::transmute(lookup(c"pow"));
            let f_exp: extern "C" fn(f64) -> f64 = core::mem::transmute(lookup(c"exp"));
            let f_fmod: extern "C" fn(f64, f64) -> f64 = core::mem::transmute(lookup(c"fmod"));
            let f_cbrt: extern "C" fn(f64) -> f64 = core::mem::transmute(lookup(c"cbrt"));
            let f_fma: extern "C" fn(f64, f64, f64) -> f64 = core::mem::transmute(lookup(c"fma"));
            let f_hypot: extern "C" fn(f64, f64) -> f64 = core::mem::transmute(lookup(c"hypot"));
            let f_atan2: extern "C" fn(f64, f64) -> f64 = core::mem::transmute(lookup(c"atan2"));

            assert_eq!(f_log2(8.0), 3.0);
            assert_eq!(f_log2f(8.0), 3.0);
            assert_eq!(f_sin(0.0), 0.0);
            assert_eq!(f_cos(0.0), 1.0);
            assert_eq!(f_pow(2.0, 10.0), 1024.0);
            assert_eq!(f_exp(0.0), 1.0);
            assert_eq!(f_fmod(7.5, 2.0), 1.5);
            assert_eq!(f_cbrt(8.0), 2.0);
            assert_eq!(f_fma(2.0, 3.0, 4.0), 10.0);
            assert_eq!(f_hypot(3.0, 4.0), 5.0);
            assert_eq!(f_atan2(0.0, 1.0), 0.0);

            assert_eq!(dlclose(handle), 0);
        }
    }
}
