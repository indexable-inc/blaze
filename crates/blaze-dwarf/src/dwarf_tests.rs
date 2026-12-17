use super::{
    DebugFunctionLines, DebugLineFile, DebugLineInfo, DebugLineProgram, DebugLineRow,
    DebugLineSequence, DropWith, DwarfError, Encoder, FunctionRange, LebError, LineHeader,
    LinearGuard, Reader, State, Symbol, Vec, decode_debug_line, encode_debug_line, encode_placed,
    must_ok, unit_length,
};
use blaze_mem::{Frame, Tag};

#[cfg(test)]
#[track_caller]
fn must_some<T>(value: Option<T>) -> T {
    match value {
        Some(value) => value,
        None => panic!("expected a DWARF line at this address"),
    }
}

const START: u64 = 0xf000_0000_0000_0000;
const DIRS: [&str; 1] = ["src"];
const FILES: [DebugLineFile<'static>; 2] = [
    DebugLineFile { name: "main.rs", dir_index: 1 },
    DebugLineFile { name: "other.rs", dir_index: 0 },
];

fn program_offset(bytes: &[u8]) -> usize {
    let len = u32::from_le_bytes(must_ok(bytes[6..10].try_into()));
    10 + must_ok(usize::try_from(len))
}

const fn row(address_offset: u64, line: u32) -> DebugLineRow {
    DebugLineRow {
        address_offset, file_idx: 1, line, column: 0, is_stmt: true,
        prologue_end: false, epilogue_begin: false,
    }
}

#[test]
fn rejects_conflicting_opcode_lengths_and_overflowing_operands() {
    let mut reader = Reader::new(&[1, 1, 1, 0, 14, 3, 0, 0]);
    assert!(matches!(LineHeader::read(&mut reader), Err(DwarfError::Invalid("invalid DWARF standard opcode length"))));
    let oversized = [0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 2];
    assert!(matches!(Reader::new(&oversized).uleb(), Err(DwarfError::Leb(LebError::Overflow))));
    assert!(matches!(Reader::new(&oversized).sleb(), Err(DwarfError::Leb(LebError::Overflow))));
    let mut state = State::new(true);
    assert!(state.advance_line(i64::MAX).is_err());
}

#[test]
fn rejects_untrusted_file_and_directory_indices() {
    let mut state = State::new(true);
    state.file = u64::MAX;
    assert!(state.emit(&DIRS, &FILES).is_err());
    state.file = 1;
    let files = [DebugLineFile { name: "bad.rs", dir_index: 2 }];
    assert!(matches!(
        state.emit(&DIRS, &files),
        Err(DwarfError::Invalid("DWARF directory index out of bounds"))
    ));
}

#[test]
fn line_program_round_trips_both_instruction_sizes() {
    let frame = must_ok(Frame::new(Tag::Other));
    let bump = frame.arena().bump();
    let alloc = bump.alloc();
    for min_inst_len in [1, 4] {
        let step = u64::from(min_inst_len);
        let large = START + 9000 * step;
        let first_end = large + 2 * step + 1;
        let second_start = first_end + 32;
        let rows = [
            DebugLineRow {
                file_idx: 2, column: 42, is_stmt: false, epilogue_begin: true,
                ..row(large, 1700)
            },
            DebugLineRow { prologue_end: true, ..row(START, 5) },
            row(START + step, 3),
            DebugLineRow { file_idx: 2, column: 1, is_stmt: false, ..row(large + step, 3) },
        ];
        let second_rows = [row(second_start, 1)];
        let sequences = [
            DebugLineSequence { start: START, end: first_end, rows: &rows },
            DebugLineSequence { start: first_end, end: second_start, rows: &[] },
            DebugLineSequence { start: second_start, end: second_start + 4, rows: &second_rows },
        ];
        let program = DebugLineProgram { directories: &DIRS, files: &FILES, sequences: &sequences };
        let bytes = with alloc = alloc { must_ok(encode_debug_line(&program, min_inst_len)) };
        let bytes = LinearGuard::new(bytes, move |v| v.drop_with(alloc));
        assert_eq!(bytes[10], min_inst_len);
        let start_of_code = program_offset(&bytes);
        // `set_address`, then `prologue_end` and two known special opcodes.
        assert_eq!(&bytes[start_of_code..start_of_code + 3], &[0, 9, 2]);
        assert_eq!(&bytes[start_of_code + 11..start_of_code + 14], &[10, 22, 30]);
        let table = must_ok(decode_debug_line(&bytes, bump));
        let first = must_some(table.lookup_address(START));
        assert_eq!((first.directory, first.file, first.line, first.column), (Some("src"), "main.rs", 5, 0));
        assert!(first.is_stmt && first.prologue_end);
        let second = must_some(table.lookup_address(large - 1));
        assert_eq!((second.address, second.line), (START + step, 3));
        assert!(!second.prologue_end);
        let third = must_some(table.lookup_address(large));
        assert_eq!((third.directory, third.file, third.line, third.column), (None, "other.rs", 1700, 42));
        assert!(!third.is_stmt && third.epilogue_begin);
        let last = must_some(table.lookup_address(first_end - 1));
        assert_eq!((last.address, last.file, last.line, last.column), (large + step, "other.rs", 3, 1));
        assert!(!last.is_stmt && !last.epilogue_begin);
        assert!(table.lookup_address(START - 1).is_none());
        assert!(table.lookup_address(first_end).is_none());
        assert!(table.lookup_address(second_start - 1).is_none());
        let next = must_some(table.lookup_address(second_start));
        assert_eq!((next.directory, next.file, next.line, next.column), (Some("src"), "main.rs", 1, 0));
        assert!(next.is_stmt);
        assert!(table.lookup_address(second_start + 4).is_none());
    }
}

#[test]
fn the_oracle_catches_corrupted_line_delta() -> Result<(), core::num::TryFromIntError> {
    let frame = must_ok(Frame::new(Tag::Other));
    let bump = frame.arena().bump();
    let alloc = bump.alloc();
    let rows = [row(START, 17)];
    let sequences = [DebugLineSequence { start: START, end: START + 4, rows: &rows }];
    let program = DebugLineProgram { directories: &DIRS, files: &FILES, sequences: &sequences };
    let bytes = with alloc = alloc { must_ok(encode_debug_line(&program, 4)) };
    let mut bytes = LinearGuard::new(bytes, move |v| v.drop_with(alloc));
    let delta_opcode = program_offset(&bytes) + 11;
    assert_eq!(&bytes[delta_opcode..delta_opcode + 2], &[3, 16]);
    assert_eq!(must_some(must_ok(decode_debug_line(&bytes, bump)).lookup_address(START)).line, 17);
    bytes[delta_opcode + 1] = 15;
    assert_eq!(must_some(must_ok(decode_debug_line(&bytes, bump)).lookup_address(START)).line, 16);
    assert_eq!(&bytes[bytes.len() - 3..], &[0, 1, 1]);
    let truncated = bytes.len() - 3;
    bytes.truncate(truncated);
    let unit_len = u32::try_from(bytes.len() - 4)?;
    bytes[..4].copy_from_slice(&unit_len.to_le_bytes());
    assert!(matches!(
        decode_debug_line(&bytes, bump),
        Err(DwarfError::Invalid("DWARF line sequence missing end_sequence"))
    ));
    Ok(())
}

#[test]
fn decoder_handles_extended_and_operation_index_state() {
    let frame = must_ok(Frame::new(Tag::Other));
    let bump = frame.arena().bump();
    let alloc = bump.alloc();
    let mut bytes = LinearGuard::new(Vec::new(), move |v| v.drop_with(alloc));
    with alloc = alloc {
        let encoder = must_ok(Encoder::new(&DIRS, &FILES[..1], 4, &mut bytes));
        let bytes = &mut *encoder.bytes;
        bytes[11] = 2; // Two operations per instruction.
        bytes.extend_from_slice(&[0, 9, 2]);
        bytes.extend_from_slice(&START.to_le_bytes());
        bytes.extend_from_slice(&[
            0, 10, 3, b'd', b'y', b'n', b'.', b'c', 0, 1, 0, 0, // define_file
            4, 2,    // set_file(dynamic)
            12, 3,   // set_isa(3)
            0, 2, 4, 7, // set_discriminator(7)
            7,       // set_basic_block
            2, 1,    // advance one operation, still at START
            1,       // copy
            2, 1,    // next operation advances one instruction
            19,      // special opcode: no address change, line delta +1
            8,       // const_add_pc: 17 operations, 8 instructions
            0, 1, 1, // end_sequence
        ]);
        must_ok(encoder.finish());
    }
    let table = must_ok(decode_debug_line(&bytes, bump));
    let first = must_some(table.lookup_address(START + 3));
    assert_eq!((first.address, first.directory, first.file, first.line), (START, Some("src"), "dyn.c", 1));
    assert_eq!((first.basic_block, first.isa, first.discriminator), (true, 3, 7));
    let next = must_some(table.lookup_address(START + 4));
    assert_eq!((next.address, next.line, next.basic_block, next.isa, next.discriminator), (START + 4, 2, false, 3, 0));
    assert!(table.lookup_address(START + 36).is_none());
}

#[test]
fn empty_debug_info_has_no_section_payload() {
    let frame = must_ok(Frame::new(Tag::Other));
    let bump = frame.arena().bump();
    let program = DebugLineProgram { directories: &[], files: &[], sequences: &[] };
    let bytes = with alloc = bump.alloc() { must_ok(encode_debug_line(&program, 4)) };
    assert!(bytes.is_empty());
    bytes.drop_with(bump.alloc());
    assert!(must_ok(decode_debug_line(&[], bump)).lookup_address(0).is_none());
}

#[test]
fn address_advance_can_span_the_full_operation_range() {
    let frame = must_ok(Frame::new(Tag::Other));
    let bump = frame.arena().bump();
    let rows = [row(0, 1), row(1 << 63, 2)];
    let sequences = [DebugLineSequence { start: 0, end: u64::MAX, rows: &rows }];
    let program = DebugLineProgram { directories: &DIRS, files: &FILES, sequences: &sequences };
    let bytes = with alloc = bump.alloc() { must_ok(encode_debug_line(&program, 1)) };
    let bytes = LinearGuard::new(bytes, move |v| v.drop_with(bump.alloc()));
    let table = must_ok(decode_debug_line(&bytes, bump));
    assert_eq!(must_some(table.lookup_address((1 << 63) - 1)).line, 1);
    assert_eq!(must_some(table.lookup_address(u64::MAX - 1)).line, 2);
    assert!(table.lookup_address(u64::MAX).is_none());
}

#[test]
fn folded_functions_use_the_canonical_lines_for_shared_addresses() {
    let frame = must_ok(Frame::new(Tag::Other));
    let bump = frame.arena().bump();
    let canonical = Symbol([2; 32]);
    let alias = Symbol([1; 32]);
    let placed = [
        FunctionRange { symbol: alias, at: 32, len: 8, folded: true },
        FunctionRange { symbol: canonical, at: 32, len: 8, folded: false },
    ];
    let functions = [
        DebugFunctionLines { symbol: alias, rows: &[row(0, 100)] },
        DebugFunctionLines { symbol: canonical, rows: &[row(0, 200)] },
    ];
    let info = DebugLineInfo { directories: &DIRS, files: &FILES, functions: &functions };
    let bytes = with alloc = bump.alloc() { must_ok(encode_placed(&info, placed.into_iter(), 4, START)) };
    let bytes = LinearGuard::new(bytes, move |v| v.drop_with(bump.alloc()));
    let table = must_ok(decode_debug_line(&bytes, bump));
    assert_eq!(must_some(table.lookup_address(START + 32)).line, 200);
    assert!(table.lookup_address(START + 40).is_none());

    let alias_only = DebugLineInfo { functions: &functions[..1], ..info };
    let bytes = with alloc = bump.alloc() { must_ok(encode_placed(&alias_only, placed.into_iter(), 4, START)) };
    let bytes = LinearGuard::new(bytes, move |v| v.drop_with(bump.alloc()));
    let table = must_ok(decode_debug_line(&bytes, bump));
    assert_eq!(must_some(table.lookup_address(START + 32)).line, 100);
    assert!(table.lookup_address(START + 40).is_none());

    let [alias, canonical] = placed;
    let mismatched = [FunctionRange { len: 12, ..alias }, canonical];
    let result = with alloc = bump.alloc() { encode_placed(&alias_only, mismatched.into_iter(), 4, START) };
    assert_eq!(result.map(|v| v.drop_with(bump.alloc())), Err(DwarfError::Invalid("inconsistent DWARF folded function range")));
}

#[test]
fn dwarf32_length_excludes_prefix_and_rejects_reserved_lengths() {
    assert!(unit_length(3).is_err());
    assert_eq!(unit_length(4), Ok(0));
    assert_eq!(unit_length(0xffff_fff3), Ok(0xffff_ffef));
    assert!(unit_length(0xffff_fff4).is_err());
    assert!(unit_length(usize::MAX).is_err());
}

#[test]
fn last_special_opcode_and_full_line_deltas_round_trip() {
    let frame = must_ok(Frame::new(Tag::Other));
    let bump = frame.arena().bump();
    let rows = [row(17, 0), row(34, 0), row(35, u32::MAX), row(36, 0)];
    let sequences = [DebugLineSequence { start: 0, end: 37, rows: &rows }];
    let program = DebugLineProgram { directories: &DIRS, files: &FILES, sequences: &sequences };
    let bytes = with alloc = bump.alloc() { must_ok(encode_debug_line(&program, 1)) };
    let bytes = LinearGuard::new(bytes, move |v| v.drop_with(bump.alloc()));
    // 17 operations with line delta -1 fit exactly. Delta 0 needs const_add_pc and copy.
    let first = program_offset(&bytes) + 11;
    assert_eq!(&bytes[first..first + 3], &[255, 8, 1]);
    let table = must_ok(decode_debug_line(&bytes, bump));
    for expected in rows {
        let found = must_some(table.lookup_address(expected.address_offset));
        assert_eq!((found.address, found.line), (expected.address_offset, expected.line));
    }
}

#[test]
fn rejects_ambiguous_placements_and_overflowing_ranges() {
    let frame = must_ok(Frame::new(Tag::Other));
    let bump = frame.arena().bump();
    let alloc = bump.alloc();
    let canonical = FunctionRange { symbol: Symbol([1; 32]), at: 4, len: 8, folded: false };
    let alias = FunctionRange { symbol: Symbol([2; 32]), folded: true, ..canonical };
    let functions = [
        DebugFunctionLines { symbol: canonical.symbol, rows: &[row(0, 10)] },
        DebugFunctionLines { symbol: alias.symbol, rows: &[row(0, 20)] },
    ];
    let info = DebugLineInfo { directories: &DIRS, files: &FILES, functions: &functions };
    for (placed, base, why) in [
        ([canonical, FunctionRange { at: 20, ..canonical }], 0, "ambiguous DWARF function placement"),
        ([canonical, FunctionRange { folded: false, ..alias }], 0, "inconsistent DWARF folded function range"),
        ([canonical, FunctionRange { len: u64::MAX, ..alias }], 0, "inconsistent DWARF folded function range"),
        ([canonical, alias], u64::MAX, "DWARF function address overflow"),
        ([canonical, alias], u64::MAX - 4, "DWARF function end overflow"),
    ] {
        let result = with alloc = alloc { encode_placed(&info, placed.into_iter(), 1, base) };
        assert_eq!(result.map(|v| v.drop_with(alloc)), Err(DwarfError::Invalid(why)));
    }
}
