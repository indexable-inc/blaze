use blaze_code::record::Symbol;
use blaze_mem::{Frame, Tag};
use blaze_own::{Alloc, cap::Vec};
use crate::tests::guard_bytes;
use blaze_tier::record::{Emitted, RecordBytes, encoded, read, seal, seal_x86_64};

use crate::dwarf::{DebugFunctionLines, DebugLineFile, DebugLineInfo, DebugLineRow, decode_debug_line};
use crate::bytes::{get16, get32, get64};
use crate::check;
use crate::{Entry, Panic, Platform, RecordFunction, RecordsProgramIn, Tier, export_records,
    export_records_par_with_debug_lines, export_records_with_debug_lines, SequentialExportRunner};

fn record<'a>(code: &[u8], platform: Platform, alloc: Alloc<'a>) -> RecordBytes<'a> {
    let mut emitted = Emitted::new_in(alloc);
    with alloc = alloc { emitted.code.extend_from_slice(code); }
    let sealed = if platform.is_x86_64() { seal_x86_64(emitted) } else { seal(emitted) }.unwrap();
    encoded(&sealed, alloc)
}

fn code_address(image: &[u8], code: &[u8], platform: Platform) -> u64 {
    let find = |start: u64, size: u64, va: u64| {
        let start = usize::try_from(start).expect("text offset");
        let size = usize::try_from(size).expect("text size");
        let text = &image[start..start + size];
        let mut matches = text.windows(code.len()).enumerate().filter(|(_, bytes)| *bytes == code);
        let (offset, _) = matches.next()?;
        assert!(matches.next().is_none(), "test function must have unique code");
        Some(va + crate::par::usize_to_u64(offset))
    };
    if platform == Platform::MacosArm64 {
        let (start, size) = check::macho(image).unwrap().text;
        return find(start, size, crate::macho::BASE + start).unwrap();
    }
    let phoff = usize::try_from(get64(image, 32)).expect("program header offset");
    let entsize = usize::from(get16(image, 54));
    for i in 0..usize::from(get16(image, 56)) {
        let at = phoff + entsize * i;
        if get32(image, at) == 1 && get32(image, at + 4) & 1 != 0 {
            if let Some(address) = find(get64(image, at + 8), get64(image, at + 32), get64(image, at + 16)) {
                return address;
            }
        }
    }
    panic!("test function was absent from executable ELF loads");
}

#[test]
fn records_export_embeds_resolvable_debug_lines_for_each_platform() {
    let frame = Frame::new(Tag::Other).unwrap();
    let alloc = blaze_own::testing::heap().alloc();
    for platform in [Platform::LinuxArm64, Platform::LinuxX86_64, Platform::MacosArm64] {
        let (main_code, helper_code): (&[u8], &[u8]) = if platform.is_x86_64() {
            (&[0xb8, 0x31, 0x42, 0, 0, 0xc3], &[0xb8, 0x59, 0x26, 0, 0, 0xc3])
        } else {
            (&[0x20, 0x46, 0x88, 0x52, 0xc0, 0x03, 0x5f, 0xd6],
             &[0x20, 0xcb, 0x84, 0x52, 0xc0, 0x03, 0x5f, 0xd6])
        };
        let main_record = record(main_code, platform, alloc);
        let helper_record = record(helper_code, platform, alloc);
        let main = Symbol::of_name("main");
        let helper = Symbol::of_name("helper");
        let helper_alias = Symbol::of_name("helper_alias");
        let functions = [
            RecordFunction { symbol: main, record: read(main_record.as_slice()).unwrap(), tier: Tier::Fast },
            RecordFunction { symbol: helper, record: read(helper_record.as_slice()).unwrap(), tier: Tier::Fast },
            RecordFunction { symbol: helper_alias, record: read(helper_record.as_slice()).unwrap(), tier: Tier::Fast },
        ];
        let program = RecordsProgramIn {
            name: "dwarf-export", functions: &functions, data: &[], entry: Entry::CMain { main },
            panic: Panic::Abort, personality: None, tls: None, profile: None, natives: None,
            exports: &[], inits: &[], bootstrap_init: None, symbol_names: &[], producer: None,
        };
        let row = DebugLineRow {
            address_offset: 0, file_idx: 1, line: 42, column: 7,
            is_stmt: true, prologue_end: true, epilogue_begin: false,
        };
        let debug = DebugLineInfo {
            directories: &["src"],
            files: &[DebugLineFile { name: "main.rs", dir_index: 1 },
                     DebugLineFile { name: "helper.rs", dir_index: 1 }],
            functions: &[
                DebugFunctionLines { symbol: helper, rows: &[DebugLineRow { line: 17, file_idx: 2, ..row }] },
                DebugFunctionLines { symbol: main, rows: &[row] },
            ],
        };
        let extract: fn(&[u8]) -> Result<Option<&[u8]>, check::CheckError> = match platform {
            Platform::MacosArm64 => check::macho_debug_line,
            Platform::LinuxArm64 | Platform::LinuxX86_64 | Platform::WindowsX86_64 | Platform::WindowsArm64 => check::elf_debug_line,
        };
        let mut image = guard_bytes(Vec::new());
        let exported = with alloc = alloc { export_records_with_debug_lines(&program, Some(&debug), platform, &mut image) }.unwrap();
        assert_eq!(exported.icf_merged_fns, 1);
        match platform {
            Platform::MacosArm64 => { check::macho(&image).unwrap(); }
            Platform::LinuxArm64 => { check::elf(&image).unwrap(); }
            Platform::LinuxX86_64 => { check::elf_x86_64(&image).unwrap(); }
            Platform::WindowsX86_64 | Platform::WindowsArm64 => { crate::pe::verify_pe32plus(&image).unwrap(); }
        }
        let line_bytes = extract(&image).unwrap().unwrap();
        assert_eq!(usize::try_from(get32(line_bytes, 0)).expect("line unit length"), line_bytes.len() - 4);
        assert_eq!(get16(line_bytes, 4), 4);
        let body = 10 + usize::try_from(get32(line_bytes, 6)).expect("line header length");
        assert_eq!(line_bytes[body - 1], 0);
        assert_eq!(&line_bytes[body..body + 3], &[0, 9, 2]);
        let table = decode_debug_line(line_bytes, frame.arena().bump()).unwrap();
        let mut final_end = 0;
        for (code, file, line) in [(main_code, "main.rs", 42), (helper_code, "helper.rs", 17)] {
            let address = code_address(&image, code, platform);
            let resolved = table.lookup_address(address).unwrap();
            assert_eq!((resolved.file, resolved.line, resolved.column), (file, line, 7));
            let end = address + crate::par::usize_to_u64(code.len());
            let last = table.lookup_address(end - 1).unwrap();
            assert_eq!((last.file, last.line), (file, line));
            final_end = final_end.max(end);
        }
        assert!(table.lookup_address(final_end).is_none());
        let mut parallel = guard_bytes(Vec::new());
        with alloc = alloc { export_records_par_with_debug_lines(&program, Some(&debug), platform, &mut parallel, &SequentialExportRunner) }.unwrap();
        assert_eq!(image.as_slice(), parallel.as_slice());

        if platform == Platform::MacosArm64 {
            let line_offset = image.iter().position(|byte| core::ptr::eq(byte, line_bytes.as_ptr()))
                .expect("line table belongs to the image");
            parallel[line_offset] ^= 1;
            assert!(matches!(check::macho(&parallel), Err(check::CheckError::PageHash { .. })));
        } else {
            assert_eq!(get64(&image, 40) % 8, 0);
            assert_eq!((get16(&image, 60), get16(&image, 62)), (4, 2));
            parallel[40] |= 1;
            assert!(check::elf_debug_line(&parallel).is_err());
        }

        let mut plain = guard_bytes(Vec::new());
        let mut empty = guard_bytes(Vec::new());
        with alloc = alloc { export_records(&program, platform, &mut plain) }.unwrap();
        let empty_info = DebugLineInfo { functions: &[], ..debug };
        with alloc = alloc { export_records_with_debug_lines(&program, Some(&empty_info), platform, &mut empty) }.unwrap();
        assert!(extract(&plain).unwrap().is_none());
        assert_eq!(plain.as_slice(), empty.as_slice());
    }
}
