//! Bytes-level tests of the Thrift encoder and the level encoding against vectors computed by
//! hand from the specs, and round trips of the writer through the reader and the merge.

use blaze_columns::{Batch, Column, Field, Scalar, Texts, Type, Values};
use blaze_int::Int;
use blaze_own::{CollectIn, DropWith, Erased, LinearGuard, String, Vec, cap, format_in, testing::TestHeap, vec_in};

use crate::{
    Compression, Concat, Encoding, File, Input, Options, ParquetError, delta, levels, lz4,
    thrift::{In, Struct, zigzag},
    write,
};

fn invalid(why: &'static str) -> ParquetError {
    ParquetError::NotParquet { why }
}

fn column_error(error: blaze_columns::ColumnError) -> ParquetError {
    ParquetError::Column { column: crate::column_name("fixture"), error }
}

fn size_error(_: core::num::TryFromIntError) -> ParquetError {
    ParquetError::TooLarge { column: crate::column_name("fixture"), what: "size or offset out of range" }
}

fn append_footer(out: &mut Vec<u8, TestHeap>, meta: &crate::meta::FileMeta<TestHeap>) -> Result<(), ParquetError> {
    let start = out.len();
    crate::meta::write_file_meta(out, meta)?;
    let size = u32::try_from(out.len() - start).map_err(size_error)?;
    out.extend_from_slice(&size.to_le_bytes());
    out.extend_from_slice(&crate::MAGIC);
    Ok(())
}

fn concat<'i, 'b>(
    inputs: &'i [Input<&'b [u8], TestHeap>],
    piece: usize,
    compression: Compression,
) -> Result<Concat<'i, &'b [u8], TestHeap>, ParquetError> {
    match Concat::new(inputs, "rows", piece, compression, TestHeap) {
        Ok(merge) => Ok(merge),
        Err(failure) => Err(failure.error),
    }
}

fn bytes(f: impl FnOnce(&mut Struct<'_, Vec<u8, TestHeap>>)) -> Result<Vec<u8, TestHeap>, ParquetError> {
    let mut out = Vec::new_in(TestHeap);
    let mut s = Struct::new(&mut out);
    f(&mut s);
    s.end()?;
    Ok(out)
}

#[test]
fn compact_sizes_and_skipped_values_are_checked() -> Result<(), ParquetError> {
    use crate::thrift::{I16, I32, LIST, MAP};
    let mut out = Vec::<u8, _>::new_in(TestHeap);
    let mut writer = Struct::new(&mut out);
    let mut visits = 0;
    writer.repeated(1, usize::MAX, |_| visits += 1);
    assert!(matches!(writer.end(), Err(ParquetError::TooLarge { .. })));
    assert_eq!(visits, 0);
    let oversized = [0x80, 0x80, 0x80, 0x80, 8];
    assert!(matches!(In::new(&oversized).binary(), Err(ParquetError::Thrift { .. })));
    assert!(In::new(&[0x80, 0x80, 4]).skip(I16).is_err());
    assert!(In::new(&[0x11, 0]).skip(LIST).is_err());
    assert!(In::new(&[1, 0x33, 0]).skip(MAP).is_err());
    assert!(In::new(&[0x03]).list(I32, "wrong type", |_| Ok(())).is_err());
    assert!(In::new(&[1, 0xff]).string().is_err());
    let encoded = bytes(|s| {
        s.bool(i16::MIN, true);
        s.bool(i16::MAX, false);
    })?;
    let mut input = In::new(&encoded);
    let mut last = 0;
    assert_eq!(input.field(&mut last)?, Some((i16::MIN, crate::thrift::TRUE)));
    assert_eq!(input.field(&mut last)?, Some((i16::MAX, crate::thrift::FALSE)));
    Ok(())
}

#[test]
fn page_headers_require_the_correct_nonnegative_fields() -> Result<(), ParquetError> {
    use crate::meta::{page, read_page_header};
    assert!(read_page_header(&[0], "x").is_err());
    for (kind, count, size) in [
        (page::DATA_PAGE, 1, 1),
        (page::DICTIONARY_PAGE, -1, 1),
        (page::DICTIONARY_PAGE, 1, -1),
    ] {
        let header = bytes(|s| {
            s.i32(1, kind);
            s.i32(2, size);
            s.i32(3, 1);
            s.strukt(7, |d| {
                d.i32(1, count);
                d.i32(2, 0);
            });
        })?;
        assert!(read_page_header(&header, "x").is_err());
    }
    for (nulls, length) in [(0, 0), (2, 0), (0, -1)] {
        let header = bytes(|s| {
            s.i32(1, page::DATA_PAGE_V2);
            s.i32(2, 1);
            s.i32(3, 1);
            s.strukt(8, |d| {
                d.i32(1, 1);
                d.i32(2, nulls);
                d.i32(3, 1);
                d.i32(4, 0);
                d.i32(5, length);
                d.i32(6, 0);
            });
        })?;
        assert_eq!(read_page_header(&header, "x").is_ok(), nulls == 0 && length == 0);
    }
    Ok(())
}

#[test]
fn page_crc32_covers_only_the_stored_body() -> Result<(), ParquetError> {
    use crate::meta::{page, read_page_header};
    let mut data = bytes(|s| {
        s.i32(1, page::DICTIONARY_PAGE);
        s.i32(2, 32);
        s.i32(3, 9);
        s.i32(4, i32::from_ne_bytes(0xcbf4_3926u32.to_ne_bytes()));
        s.strukt(7, |d| {
            d.i32(1, 8);
            d.i32(2, 0);
        });
    })?;
    let at = data.len();
    data.extend_from_slice(b"123456789next");
    assert_eq!(read_page_header(&data, "x")?.1, at);
    assert!(matches!(read_page_header(&data[..at + 8], "x"), Err(ParquetError::Truncated { .. })));
    data[at] ^= 1;
    assert!(matches!(read_page_header(&data, "x"), Err(ParquetError::Corrupt { what: "page CRC32 mismatch", .. })));
    Ok(())
}

#[test]
fn footer_sizes_offsets_and_row_totals_are_checked() -> Result<(), ParquetError> {
    for (children, offset, size, rows) in [
        (0, 0, 0, 0), (-1, 0, 0, 0), (0, -1, 0, 0), (0, 0, -1, 0), (0, 0, 0, 1), (0, 0, 0, i64::MAX),
    ] {
        let footer = bytes(|s| {
            s.i32(1, 1);
            s.repeated(2, 1, |root| {
                root.binary(4, b"root");
                root.i32(5, children);
            });
            s.i64(3, 0);
            s.repeated(4, 2, |group| {
                group.repeated(1, 0, |_| {});
                group.i64(2, size);
                group.i64(3, rows);
                group.i64(5, offset);
            });
        })?;
        let parsed = crate::meta::read_file_meta(&footer, TestHeap);
        assert_eq!(parsed.is_ok(), children == 0 && offset == 0 && size == 0 && rows == 0);
    }
    Ok(())
}

#[test]
fn negative_column_offsets_and_sizes_are_refused() -> Result<(), ParquetError> {
    for (chunk, size, index, dict) in [
        (0, 0, 0, 0), (-1, 0, 0, 0), (0, -1, 0, 0), (0, 0, -1, 0), (0, 0, 0, -1),
    ] {
        let footer = bytes(|s| {
            s.i32(1, 1);
            s.repeated(2, 1, |root| root.binary(4, b"root"));
            s.i64(3, 0);
            s.repeated(4, 1, |group| {
                group.repeated(1, 1, |column| {
                    column.i64(2, chunk);
                    column.strukt(3, |meta| {
                        meta.i32(1, 0);
                        meta.i32s(2, [0].into_iter());
                        meta.binaries(3, [b"x".as_slice()].into_iter());
                        meta.i32(4, 0);
                        meta.i64(5, 0);
                        meta.i64(6, size);
                        meta.i64(7, 0);
                        meta.i64(9, 4);
                        meta.i64(10, index);
                        meta.i64(11, dict);
                    });
                });
                group.i64(2, 0);
                group.i64(3, 0);
            });
        })?;
        let parsed = crate::meta::read_file_meta(&footer, TestHeap);
        assert_eq!(parsed.is_ok(), chunk == 0 && size == 0 && index == 0 && dict == 0);
    }
    Ok(())
}

#[test]
fn zigzag_is_the_specs() {
    assert_eq!([zigzag(0), zigzag(-1), zigzag(1), zigzag(-2), zigzag(i64::from(i32::MAX))], [0, 1, 2, 3, u64::from(u32::MAX) - 1]);
    assert_eq!(zigzag(i64::MIN), u64::MAX);
}

#[test]
fn a_field_header_holds_a_small_delta() -> Result<(), ParquetError> {
    // i32 field 1 = 1: header 0001_0101, zigzag(1) = 2, stop.
    assert_eq!(bytes(|s| s.i32(1, 1))?, [0x15, 0x02, 0x00]);
    Ok(())
}

#[test]
fn a_far_field_says_its_id() -> Result<(), ParquetError> {
    // i64 field 20 = -1: a delta past 15, so type 6 alone, then zigzag(20) = 40, then zigzag(-1) = 1.
    assert_eq!(bytes(|s| s.i64(20, -1))?, [0x06, 0x28, 0x01, 0x00]);
    Ok(())
}

#[test]
fn varints_bools_and_binaries() -> Result<(), ParquetError> {
    // 300 zigzags to 600: 0b100_1011000 -> 0xD8 0x04. A bool is its header's type (1 true), a
    // binary its length and bytes.
    let got = bytes(|s| {
        s.i32(1, 300);
        s.bool(2, true);
        s.bool(3, false);
        s.binary(4, b"ab");
    })?;
    assert_eq!(got, [0x15, 0xD8, 0x04, 0x11, 0x12, 0x18, 0x02, b'a', b'b', 0x00]);
    Ok(())
}

#[test]
fn lists_short_and_long() -> Result<(), ParquetError> {
    // Three i32s: list header 0011_0101.
    assert_eq!(bytes(|s| s.i32s(1, [1, 2, 3].into_iter()))?, [0x19, 0x35, 0x02, 0x04, 0x06, 0x00]);
    // Fifteen: the size no longer fits the nibble, so 1111_0101 and a varint 15.
    let mut want = vec_in![TestHeap; 0x19, 0xF5, 0x0F];
    want.extend([0; 15]);
    want.push(0x00);
    assert_eq!(bytes(|s| s.i32s(1, [0; 15].into_iter()))?, want);
    Ok(())
}

#[test]
fn nested_structs_restart_their_deltas() -> Result<(), ParquetError> {
    // Field 1 a struct of i32 field 1 = 0; field 2 an empty struct; the outer stop.
    let got = bytes(|s| {
        s.strukt(1, |s| s.i32(1, 0));
        s.empty(2);
    })?;
    assert_eq!(got, [0x1C, 0x15, 0x00, 0x00, 0x1C, 0x00, 0x00]);
    Ok(())
}

#[test]
fn the_decoder_reads_what_the_encoder_wrote_and_skips_the_rest() -> Result<(), ParquetError> {
    let got = bytes(|s| {
        s.i32(1, -7);
        s.binary(2, b"skip me");
        s.strukt(3, |s| s.i64(1, 1 << 40));
        s.i16(30, -3);
    })?;
    let mut input = In::new(&got);
    let (mut a, mut c, mut d) = (0, 0, 0);
    input
        .strukt(|input, id, _| {
            match id {
                1 => a = input.i32()?,
                3 => input.strukt(|input, _, _| {
                    c = input.i64()?;
                    Ok(true)
                })?,
                30 => d = input.i16()?,
                _ => return Ok(false),
            }
            Ok(true)
        })?;
    assert_eq!((a, c, d), (-7, 1 << 40, -3));
    assert_eq!(input.read(), got.len());
    Ok(())
}

#[test]
fn a_truncated_or_deep_footer_is_refused() -> Result<(), ParquetError> {
    let got = bytes(|s| s.binary(1, b"abcdef"))?;
    let cut = &got[..4];
    let mut input = In::new(cut);
    let err = input.strukt(|input, _, _| input.binary().map(|_| true));
    assert!(matches!(err, Err(ParquetError::Truncated { .. })), "{err:?}");
    // Forty nested structs, past the depth.
    let deep = [0x1Cu8; 40];
    let err = In::new(&deep).skip(crate::thrift::STRUCT);
    assert!(matches!(err, Err(ParquetError::Thrift { .. })), "{err:?}");
    Ok(())
}

fn encode(values: &[u8], width: u8) -> Result<Vec<u8, TestHeap>, levels::Refused> {
    let mut out = Vec::new_in(TestHeap);
    levels::try_encode(&mut out, values.len(), width, |i| values.get(i).copied().map(u32::from))?;
    Ok(out)
}

fn decode(bytes: &[u8], width: u8, count: usize) -> Vec<u8, TestHeap> {
    let mut out = Vec::new_in(TestHeap);
    let used = levels::decode(bytes, width, count, |it| {
        assert!(it <= u32::from(u8::MAX));
        out.push(it.truncate_to::<u8>());
    });
    assert_eq!(used, Ok(bytes.len()));
    out
}

#[test]
fn widths() {
    assert_eq!(levels::groups_of_eight(usize::MAX), usize::MAX / 8 + 1);
    assert_eq!([0, 1, 2, 3, 4, 7, 8].map(levels::bit_width), [0, 1, 2, 2, 3, 3, 4]);
}

#[test]
fn a_long_run_is_one_repeated_run() -> Result<(), levels::Refused> {
    // Ten 1s: header 10 << 1 = 20, the value in one byte.
    assert_eq!(encode(&[1; 10], 1)?, [0x14, 0x01]);
    assert_eq!(decode(&[0x14, 0x01], 1, 10), [1; 10]);
    Ok(())
}

#[test]
fn short_runs_are_bit_packed() -> Result<(), levels::Refused> {
    // One group: header 1 << 1 | 1 = 3; 1,0,1,0,1 and three 0s of filling, LSB first: 0b0001_0101.
    assert_eq!(encode(&[1, 0, 1, 0, 1], 1)?, [0x03, 0x15]);
    assert_eq!(decode(&[0x03, 0x15], 1, 5), [1, 0, 1, 0, 1]);
    // A run of eleven after one value does not fill a group and eight more: all packed, two
    // groups (0b1111_1110, 0b0000_1111).
    let values = [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1];
    assert_eq!(encode(&values, 1)?, [0x05, 0xFE, 0x0F]);
    assert_eq!(decode(&[0x05, 0xFE, 0x0F], 1, 12), values);
    Ok(())
}

#[test]
fn a_run_fills_the_packed_group_before_it_repeats() -> Result<(), levels::Refused> {
    // 2,2,2 then twenty 0s at width 2: the first five 0s fill the packed group
    // (2 | 2 << 2 | 2 << 4 = 0x2A, then 0x00), the other fifteen are one run (30, value 0).
    let mut values = vec_in![TestHeap; 2, 2, 2];
    values.extend([0; 20]);
    let got = encode(&values, 2)?;
    assert_eq!(got, [0x03, 0x2A, 0x00, 0x1E, 0x00]);
    assert_eq!(decode(&got, 2, values.len()), values);
    Ok(())
}

#[test]
fn levels_that_end_early_are_refused() {
    assert!(levels::decode(&[0x14], 1, 10, |_| {}).is_err());
    assert!(levels::decode(&[0x05, 0xFE], 1, 12, |_| {}).is_err());
}

fn fields() -> [Field<TestHeap>; 11] {
    [
        Field::new("flag", Type::One(Scalar::Bool), false),
        Field::new("small", Type::One(Scalar::I32), true),
        Field::new("t_ns", Type::One(Scalar::I64), false),
        Field::new("depth", Type::One(Scalar::U16), false),
        Field::new("pid", Type::One(Scalar::U32), true),
        Field::new("build_id", Type::One(Scalar::U64), true),
        Field::new("ratio", Type::One(Scalar::F64), true),
        Field::new("name", Type::One(Scalar::Text), true),
        Field::new("kind", Type::One(Scalar::Dict), false),
        Field::new("stack", Type::List(Scalar::Text), true),
        Field::new("pcs", Type::List(Scalar::U64), false),
    ]
}

fn texts(values: &[&str]) -> Texts<TestHeap> {
    let mut out = Texts::new_in(TestHeap);
    for value in values {
        out.push(value);
    }
    out
}

/// Three rows of every type, nulls and an empty list among them; `dict` keeps the kinds as a
/// dictionary column (as written) or as text (as read).
fn three(dict: bool) -> Result<Batch<TestHeap>, ParquetError> {
    let kind = if dict {
        Column::dict([Some(1), Some(0), Some(1)], texts(&["a", "bb"]), TestHeap).map_err(column_error)?
    } else {
        Column::texts(&["bb", "a", "bb"], TestHeap)
    };
    let stack_offsets = Vec::from_slice_in(&[0, 2, 2, 2], TestHeap);
    let stack = Column::list(
        stack_offsets,
        Some(Vec::from_slice_in(&[true, true, false], TestHeap)),
        blaze_columns::Values::Text(texts(&["main", "f"])),
    ).map_err(column_error)?;
    let pcs = Column::list(
        Vec::from_slice_in(&[0, 1, 1, 3], TestHeap),
        None,
        blaze_columns::Values::U64(Vec::from_slice_in(&[1, u64::MAX, 7], TestHeap)),
    ).map_err(column_error)?;
    let columns = [
        Column::values([true, false, true], TestHeap),
        Column::options([Some(-1), None, Some(i32::MAX)], TestHeap),
        Column::values([i64::MIN, 0, 5], TestHeap),
        Column::values([0u16, 7, u16::MAX], TestHeap),
        Column::options([Some(u32::MAX), None, Some(1)], TestHeap),
        Column::options([Some(u64::MAX), Some(1), None], TestHeap),
        Column::options([Some(1.5), Some(-0.0), None], TestHeap),
        Column::opt_texts(&[Some("x"), None, Some("")], TestHeap),
        kind,
        stack,
        pcs,
    ];
    let mut fields = fields();
    if !dict {
        fields[8] = Field::new("kind", Type::One(Scalar::Text), false);
    }
    Batch::try_new(Vec::from_iter_in(fields, TestHeap), Vec::from_iter_in(columns, TestHeap)).map_err(column_error)
}

#[test]
fn streaming_output_and_named_projection_match_the_whole_file() -> Result<(), ParquetError> {
    let options = Options { row_group_rows: 2, ..Options::DEFAULT };
    let expected = write(&fields(), &[three(true)?], &[], options, TestHeap)?;
    let mut writer = crate::Writer::new(&fields(), options, TestHeap)?;
    writer.write(&three(true)?)?;
    let bytes = writer.finish(&[])?;
    assert_eq!(bytes.as_slice(), expected.as_slice());
    let file = File::open(bytes.as_slice(), TestHeap)?;
    let storage = Erased::new(TestHeap);
    let projection = with alloc = storage.handle() { file.read_named(&["build_id"]) };
    let projection = match projection {
        Ok(batches) => LinearGuard::new(batches, |v| v.drop_with(storage.handle())),
        Err(error) => return Err(error),
    };

    assert_eq!(projection.len(), 2);
    assert!(projection.iter().all(|batch| batch.columns().len() == 1));

    let inputs = [Input::open(bytes.as_slice(), &TestHeap)?];
    let mut merge = concat(&inputs, 1, Compression::None)?;
    let mut pieces = Vec::<u8, _>::new_in(TestHeap);
    while let Some(piece) = merge.next().map_err(|failure| failure.error)? {
        pieces.extend_from_slice(piece);
    }
    let merged = match concat(&inputs, 1, Compression::None)?.all() {
        Ok(bytes) => bytes,
        Err(failure) => return Err(failure.error),
    };
    assert_eq!(pieces.as_slice(), merged.as_slice());
    Ok(())
}

#[test]
fn a_file_reads_back_as_it_was_written() -> Result<(), ParquetError> {
    let options = Options { row_group_rows: 2, page_rows: 1, ..Options::DEFAULT };
    let file = write(&fields(), &[three(true)?], &[("blaze.schema", "5")], options, TestHeap)?;
    assert_eq!(&file[..4], b"PAR1");
    assert_eq!(&file[file.len() - 4..], b"PAR1");
    let read = File::open(&file, TestHeap)?;
    assert_eq!(read.value("blaze.schema"), Some("5"));
    assert_eq!((read.num_rows(), read.row_groups()), (3, 2));
    let batches = read.read_all()?;
    let want = three(false)?;
    let mut row = 0;
    for batch in batches.iter() {
        for (at, column) in batch.columns().iter().enumerate() {
            for i in 0..batch.num_rows() {
                let want = want.column(at);
                assert_eq!(column.is_null(i), want.is_null(row + i), "{at} {i}");
                assert_eq!(column.int(i), want.int(row + i), "{at} {i}");
                assert_eq!(column.float(i).map(f64::to_bits), want.float(row + i).map(f64::to_bits));
                assert_eq!(column.text(i), want.text(row + i));
                if let (Some(got), Some(wanted)) = (column.lists(), want.lists()) {
                    assert_eq!(got.row(i).map(|it| it.len()), wanted.row(row + i).map(|it| it.len()));
                }
            }
        }
        row += batch.num_rows();
    }
    // Statistics, in each type's order: unsigned past i64 too.
    let build = read.column("build_id").ok_or(invalid("missing build_id"))?;
    let stats = read.int_stats(0, build).ok_or(invalid("missing statistics"))?;
    assert_eq!(stats.nulls, Some(0));
    assert_eq!(stats.range, Some((1, u64::MAX.into())));
    let stats = read.int_stats(1, build).ok_or(invalid("missing statistics"))?;
    assert_eq!((stats.nulls, stats.range), (Some(1), None));
    Ok(())
}

#[test]
fn absent_row_groups_and_columns_are_checked() -> Result<(), ParquetError> {
    let data = write(&fields(), &[three(true)?], &[], Options::DEFAULT, TestHeap)?;
    let file = File::open(&data, TestHeap)?;
    assert_eq!(file.group_rows(usize::MAX), 0);
    assert_eq!(file.int_stats(usize::MAX, 1), None);
    assert_eq!(file.int_stats(0, usize::MAX), None);
    assert!(file.read_group(usize::MAX, &[0]).is_err());
    assert!(file.read_group(0, &[usize::MAX]).is_err());
    Ok(())
}

#[test]
fn external_chunk_offsets_are_never_read_or_copied_locally() -> Result<(), ParquetError> {
    let data = write(&fields(), &[three(true)?], &[], Options::DEFAULT, TestHeap)?;
    let (mut footer, end) = crate::read::footer(&data, TestHeap)?;
    // Leave the local pages and offsets intact so only the path distinguishes the cases.
    for path in ["", "other.parquet"] {
        footer.row_groups[0].columns[0].file_path = Some(String::from_str_in(path, TestHeap));
        let mut file = Vec::from_slice_in(&data[..end], TestHeap);
        append_footer(&mut file, &footer)?;

        let read = File::open(&file, TestHeap)?.read_group(0, &[0]);
        let inputs = [Input::open(file.as_slice(), &TestHeap)?];
        let merged = concat(&inputs, 1, Compression::None)?.all();
        if path.is_empty() {
            assert!(read.is_ok());
            assert!(merged.is_ok());
        } else {
            assert!(matches!(read, Err(ParquetError::Unsupported { .. })));
            assert!(matches!(merged, Err(crate::Failed { error: ParquetError::Corrupt { .. }, .. })));
        }
    }
    Ok(())
}

#[test]
fn huge_row_counts_do_not_reserve_the_claimed_capacity() -> Result<(), ParquetError> {
    let data = write(&fields(), &[three(true)?], &[], Options::DEFAULT, TestHeap)?;
    let (mut footer, end) = crate::read::footer(&data, TestHeap)?;
    footer.num_rows = i64::MAX;
    footer.row_groups[0].num_rows = i64::MAX;
    footer.row_groups[0].columns[0].meta.as_mut().ok_or(invalid("missing metadata"))?.num_values = i64::MAX;
    let mut bad = Vec::from_slice_in(&data[..end], TestHeap);
    append_footer(&mut bad, &footer)?;

    assert!(File::open(&bad, TestHeap)?.read_group(0, &[0]).is_err());
    Ok(())
}

#[test]
fn dictionary_indices_must_name_entries() -> Result<(), ParquetError> {
    let options = Options { encoding: Encoding::Dictionary, compression: Compression::None, ..Options::DEFAULT };
    let data = write(&fields(), &[three(true)?], &[], options, TestHeap)?;
    let file = File::open(&data, TestHeap)?;
    let meta = file.meta().row_groups[0].columns[2].meta.as_ref().ok_or(invalid("missing metadata"))?;
    let at = usize::try_from(meta.data_page_offset).map_err(size_error)?;
    let (_, len, _) = crate::meta::read_page_header(&data[at..], "x")?;
    let mut bad = Vec::from_slice_in(data.as_slice(), TestHeap);
    // Three distinct timestamps, width two, one packed group. Index three is absent.
    assert_eq!(&bad[at + len..at + len + 2], &[2, 3]);
    bad[at + len + 2] |= 3;
    assert!(File::open(&bad, TestHeap)?.read_group(0, &[2]).is_err());
    Ok(())
}

#[test]
fn page_totals_and_index_offsets_must_match_real_page_boundaries() -> Result<(), ParquetError> {
    let options = Options { encoding: Encoding::Dictionary, compression: Compression::None, ..Options::DEFAULT };
    let data = write(&fields(), &[three(true)?], &[], options, TestHeap)?;
    for (delta, wrong_index) in [(-1, false), (1, false), (0, true)] {
        let (mut footer, end) = crate::read::footer(&data, TestHeap)?;
        let group = footer.row_groups.first_mut().ok_or(invalid("missing row group"))?;
        group.total_byte_size += delta;
        let chunk = group.columns.get_mut(2).ok_or(invalid("missing column"))?.meta.as_mut().ok_or(invalid("missing metadata"))?;
        chunk.total_uncompressed_size += delta;
        if wrong_index {
            chunk.index_page_offset = Some(chunk.data_page_offset + 1);
        }
        let mut file = Vec::from_slice_in(data.get(..end).ok_or(invalid("missing data prefix"))?, TestHeap);
        append_footer(&mut file, &footer)?;

        let read = File::open(&file, TestHeap)?;
        assert!(matches!(read.read_group(0, &[2]), Err(ParquetError::Corrupt { .. })));
    }
    Ok(())
}

#[test]
fn dictionary_size_is_validated_before_decompression() -> Result<(), ParquetError> {
    let options = Options { encoding: Encoding::Dictionary, compression: Compression::Lz4, ..Options::DEFAULT };
    let data = write(&fields(), &[three(true)?], &[], options, TestHeap)?;
    let file = File::open(&data, TestHeap)?;
    let group = file.meta().row_groups.first().ok_or(invalid("missing row group"))?;
    let chunk = group.columns.get(2).ok_or(invalid("missing column"))?.meta.as_ref().ok_or(invalid("missing metadata"))?;
    let at = usize::try_from(chunk.dictionary_page_offset.ok_or(invalid("missing dictionary offset"))?).map_err(size_error)?;
    let (mut page, len, _) = crate::meta::read_page_header(data.get(at..).ok_or(invalid("missing page"))?, "x")?;
    page.dictionary.as_mut().ok_or(invalid("missing metadata"))?.0 += 1;
    let mut bad = Vec::from_slice_in(data.get(..at).ok_or(invalid("missing page prefix"))?, TestHeap);
    crate::meta::write_page_header(&mut bad, &page)?;
    assert_eq!(bad.len(), at + len);
    bad.extend_from_slice(data.get(at + len..).ok_or(invalid("missing page body"))?);
    let read = File::open(&bad, TestHeap)?;
    assert!(matches!(read.read_group(0, &[2]), Err(ParquetError::Corrupt {
        what: "plain value count disagrees with page size", ..
    })));
    Ok(())
}

#[test]
fn only_index_pages_may_follow_the_last_chunk_value() -> Result<(), ParquetError> {
    use crate::meta::{encoding, page};
    let options = Options { encoding: Encoding::Plain, compression: Compression::None, ..Options::DEFAULT };
    let data = write(&fields(), &[three(true)?], &[], options, TestHeap)?;
    // Each zero-length page carries the required i32 fields of its Thrift subheader.
    for (kind, subheader, values) in [
        (page::INDEX_PAGE, 6, &[][..]),
        (page::DATA_PAGE, 5, &[0, encoding::PLAIN, encoding::RLE, encoding::RLE][..]),
        (page::DATA_PAGE_V2, 8, &[0, 0, 0, encoding::PLAIN, 0, 0][..]),
        (page::DICTIONARY_PAGE, 7, &[0, encoding::PLAIN][..]),
    ] {
        let extra = bytes(|s| {
            s.i32(1, kind);
            s.i32(2, 0);
            s.i32(3, 0);
            s.strukt(subheader, |d| {
                for (id, &value) in (1i16..).zip(values) {
                    d.i32(id, value);
                }
            });
        })?;
        let (mut footer, end) = crate::read::footer(&data, TestHeap)?;
        let column = footer.row_groups[0].columns.len() - 1;
        let chunk = footer.row_groups[0].columns[column].meta.as_mut().ok_or(invalid("missing metadata"))?;
        let extra_len = i64::try_from(extra.len()).map_err(size_error)?;
        chunk.total_compressed_size += extra_len;
        chunk.total_uncompressed_size += extra_len;
        let group = footer.row_groups.first_mut().ok_or(invalid("missing row group"))?;
        group.total_byte_size += extra_len;
        *group.total_compressed_size.as_mut().ok_or(invalid("missing metadata"))? += extra_len;
        let mut file = Vec::from_slice_in(&data[..end], TestHeap);
        file.extend_from_slice(&extra);

        append_footer(&mut file, &footer)?;

        let result = File::open(&file, TestHeap)?.read_group(0, &[column]);
        if kind == page::INDEX_PAGE {
            assert!(result.is_ok());
        } else {
            assert!(matches!(result, Err(ParquetError::Corrupt { .. })));
        }
    }
    Ok(())
}

#[test]
fn v2_levels_only_page_checks_rows_nulls_and_sizes() -> Result<(), ParquetError> {
    use crate::meta::{codec, encoding, page};
    let field = Field::new("x", Type::One(Scalar::I32), true);
    let column = Column::options([None::<i32>], TestHeap);
    let batch = Batch::try_new(Vec::from_iter_in([field], TestHeap), Vec::from_iter_in([column], TestHeap)).map_err(column_error)?;
    let options = Options { encoding: Encoding::Plain, compression: Compression::None, ..Options::DEFAULT };
    let data = write(batch.fields(), core::slice::from_ref(&batch), &[], options, TestHeap)?;
    for (rows, nulls, size) in [(1, 1, 2), (0, 1, 2), (1, 0, 2), (1, 1, 1), (1, 1, 3)] {
        let (mut footer, _) = crate::read::footer(&data, TestHeap)?;
        let chunk = footer.row_groups[0].columns[0].meta.as_mut().ok_or(invalid("missing metadata"))?;
        chunk.codec = codec::ZSTD;
        let at = usize::try_from(chunk.data_page_offset).map_err(size_error)?;
        let header = bytes(|s| {
            s.i32(1, page::DATA_PAGE_V2);
            s.i32(2, size);
            s.i32(3, 2);
            s.strukt(8, |d| {
                d.i32(1, 1);
                d.i32(2, nulls);
                d.i32(3, rows);
                d.i32(4, encoding::PLAIN);
                d.i32(5, 2);
                d.i32(6, 0);
            });
        })?;
        let mut file = Vec::from_slice_in(&data[..at], TestHeap);
        file.extend_from_slice(&header);
        file.extend_from_slice(&[2, 0]);
        let end = file.len();
        chunk.total_compressed_size = i64::try_from(end - at).map_err(size_error)?;
        chunk.total_uncompressed_size = i64::try_from(header.len()).map_err(size_error)? + i64::from(size);
        let (raw, stored) = (chunk.total_uncompressed_size, chunk.total_compressed_size);
        let group = footer.row_groups.first_mut().ok_or(invalid("missing row group"))?;
        group.total_byte_size = raw;
        group.total_compressed_size = Some(stored);
        append_footer(&mut file, &footer)?;

        let result = File::open(&file, TestHeap)?.read_group(0, &[0]);
        assert_eq!(result.is_ok(), (rows, nulls, size) == (1, 1, 2));
    }
    Ok(())
}

#[test]
fn decoded_chunk_accounts_for_previous_pages_offsets_and_expanded_text() -> Result<(), ParquetError> {
    use crate::{compress::MOST_PAGE, read::{decoded_room, text_room}};
    let rows = MOST_PAGE / 9;
    assert_eq!(decoded_room("v", Scalar::I64, rows, rows, false), Ok(MOST_PAGE % 9));
    assert!(decoded_room("v", Scalar::I64, rows + 1, rows + 1, false).is_err());
    assert!(decoded_room("v", Scalar::I64, usize::MAX, 0, false).is_err());
    let room = decoded_room("v", Scalar::Text, 3, 2, true)?;
    assert_eq!(room, MOST_PAGE - 16 - 2 - 12);
    let left = text_room(room, room - 2, "v")?;
    assert_eq!(text_room(left, 2, "v"), Ok(0));
    assert!(matches!(text_room(left, 3, "v"), Err(ParquetError::TooLarge { .. })));
    Ok(())
}

#[test]
fn tiny_runs_cannot_expand_into_oversized_levels_indices_or_values() -> Result<(), ParquetError> {
    let count = 16_777_217i32;
    for (nullable, boolean) in [(true, false), (false, false), (false, true)] {
        let scalar = if boolean { Scalar::Bool } else { Scalar::I32 };
        let field = Field::new("x", Type::One(scalar), nullable);
        let column = match (nullable, boolean) {
            (true, _) => Column::options([None, Some(1i32)], TestHeap),
            (false, true) => Column::values([true, false], TestHeap),
            (false, false) => Column::values([1i32, 2], TestHeap),
        };
        let batch = Batch::try_new(Vec::from_iter_in([field], TestHeap), Vec::from_iter_in([column], TestHeap)).map_err(column_error)?;
        let encoding = if nullable { Encoding::Plain } else { Encoding::Dictionary };
        let options = Options { encoding, compression: Compression::None, ..Options::DEFAULT };
        let data = write(batch.fields(), core::slice::from_ref(&batch), &[], options, TestHeap)?;
        let (mut footer, _) = crate::read::footer(&data, TestHeap)?;
        footer.num_rows = i64::from(count);
        footer.row_groups[0].num_rows = i64::from(count);
        let chunk = footer.row_groups[0].columns[0].meta.as_mut().ok_or(invalid("missing metadata"))?;
        chunk.num_values = i64::from(count);
        let at = usize::try_from(chunk.data_page_offset).map_err(size_error)?;
        let (mut page, _, _) = crate::meta::read_page_header(&data[at..], "x")?;
        page.data.as_mut().ok_or(invalid("missing metadata"))?.num_values = count;
        // Null levels or required false booleans (length prefix), or index zero (width prefix).
        let body = if nullable || boolean {
            &[5u8, 0, 0, 0, 0x82, 0x80, 0x80, 0x10, 0][..]
        } else {
            &[1u8, 0x82, 0x80, 0x80, 0x10, 0][..]
        };
        page.compressed_page_size = i32::try_from(body.len()).map_err(size_error)?;
        page.uncompressed_page_size = page.compressed_page_size;
        let mut file = Vec::from_slice_in(&data[..at], TestHeap);
        crate::meta::write_page_header(&mut file, &page)?;
        file.extend_from_slice(body);
        let end = file.len();
        chunk.total_compressed_size = i64::try_from(end).map_err(size_error)? - chunk.start();
        chunk.total_uncompressed_size = chunk.total_compressed_size;
        let stored = chunk.total_compressed_size;
        let group = footer.row_groups.first_mut().ok_or(invalid("missing row group"))?;
        group.total_byte_size = stored;
        group.total_compressed_size = Some(stored);
        append_footer(&mut file, &footer)?;

        let result = File::open(&file, TestHeap)?.read_group(0, &[0]);
        assert!(matches!(result, Err(ParquetError::TooLarge { .. })));
    }
    Ok(())
}

#[test]
fn hybrid_and_delta_sections_reject_trailing_runs() -> Result<(), ParquetError> {
    for (encoding, column, section_length) in [
        (Encoding::Dictionary, 0usize, true), // RLE booleans
        (Encoding::Plain, 0, false),          // packed booleans
        (Encoding::Plain, 7, false),          // plain text
        (Encoding::Plain, 1, true),          // definition levels
        (Encoding::Dictionary, 2, false),
        (Encoding::Delta, 2, false),
        (Encoding::Delta, 7, false),
        (Encoding::DeltaLength, 7, false),
    ] {
        let options = Options { encoding, compression: Compression::None, ..Options::DEFAULT };
        let data = write(&fields(), &[three(true)?], &[], options, TestHeap)?;
        let (mut footer, end) = crate::read::footer(&data, TestHeap)?;
        let chunk = footer.row_groups[0].columns[column].meta.as_mut().ok_or(invalid("missing metadata"))?;
        let at = usize::try_from(chunk.data_page_offset).map_err(size_error)?;
        let (mut page, len, _) = crate::meta::read_page_header(&data[at..], "x")?;
        let mut bad = Vec::from_slice_in(&data[..at], TestHeap);
        page.compressed_page_size += 2;
        page.uncompressed_page_size += 2;
        crate::meta::write_page_header(&mut bad, &page)?;
        assert_eq!(bad.len(), at + len);
        let body = at + len;
        let insert = if section_length {
            let size = u32::from_le_bytes(data[body..body + 4].try_into().map_err(|_| invalid("length prefix"))?);
            bad.extend_from_slice(&(size + 2).to_le_bytes());
            let insert = body + 4 + size.widen_to::<usize>();
            bad.extend_from_slice(&data[body + 4..insert]);
            insert
        } else {
            let insert = body + usize::try_from(page.compressed_page_size).map_err(size_error)? - 2;
            bad.extend_from_slice(&data[body..insert]);
            insert
        };
        bad.extend_from_slice(&[2, 0]);
        bad.extend_from_slice(&data[insert..end]);
        chunk.total_compressed_size += 2;
        chunk.total_uncompressed_size += 2;
        let group = footer.row_groups.first_mut().ok_or(invalid("missing row group"))?;
        group.total_byte_size += 2;
        *group.total_compressed_size.as_mut().ok_or(invalid("missing metadata"))? += 2;
        for later in footer.row_groups[0].columns.iter_mut().skip(column + 1) {
            let meta = later.meta.as_mut().ok_or(invalid("missing metadata"))?;
            meta.data_page_offset += 2;
            if let Some(offset) = &mut meta.dictionary_page_offset {
                *offset += 2;
            }
        }

        append_footer(&mut bad, &footer)?;

        let result = File::open(&bad, TestHeap)?.read_group(0, &[column]);
        assert!(matches!(result, Err(ParquetError::Corrupt { what, .. }) if what.starts_with("trailing bytes")));
    }
    Ok(())
}

#[test]
fn page_counts_sizes_and_list_continuations_are_checked() -> Result<(), ParquetError> {
    let options = Options { encoding: Encoding::Plain, compression: Compression::None, ..Options::DEFAULT };
    let data = write(&fields(), &[three(true)?], &[], options, TestHeap)?;
    let file = File::open(&data, TestHeap)?;
    let start = |column: usize| -> Result<usize, ParquetError> {
        let meta = file.meta().row_groups[0].columns[column].meta.as_ref().ok_or(invalid("missing column metadata"))?;
        usize::try_from(meta.data_page_offset).map_err(size_error)
    };
    // The first page has three BOOLEAN values in one byte. Both changes retain
    // the one-byte zigzag representation of the altered header field.
    let at = start(0)?;
    let (header, len, _) = crate::meta::read_page_header(&data[at..], "x")?;
    for change_count in [false, true] {
        let mut changed = header;
        if change_count {
            changed.data.as_mut().ok_or(invalid("missing metadata"))?.num_values += 1;
        } else {
            changed.uncompressed_page_size += 1;
        }
        let mut page = Vec::new_in(TestHeap);
        crate::meta::write_page_header(&mut page, &changed)?;
        assert_eq!(page.len(), len);
        let mut bad = Vec::from_slice_in(data.as_slice(), TestHeap);
        bad[at..at + len].copy_from_slice(&page);
        assert!(File::open(&bad, TestHeap)?.read_group(0, &[0]).is_err());
    }
    // First repetition level of the list, after the length and packed-run header.
    let at = start(9)?;
    let (_, len, _) = crate::meta::read_page_header(&data[at..], "x")?;
    let mut bad = Vec::from_slice_in(data.as_slice(), TestHeap);
    bad[at + len + 5] |= 1;
    assert!(File::open(&bad, TestHeap)?.read_group(0, &[9]).is_err());
    Ok(())
}

#[test]
fn the_same_batches_write_the_same_bytes() -> Result<(), ParquetError> {
    let a = write(&fields(), &[three(true)?], &[], Options::DEFAULT, TestHeap)?;
    let b = write(&fields(), &[three(true)?], &[], Options::DEFAULT, TestHeap)?;
    assert_eq!(a.as_slice(), b.as_slice());
    Ok(())
}

#[test]
fn an_empty_file_has_its_schema_and_no_row_group() -> Result<(), ParquetError> {
    let file = write(&fields(), &[], &[], Options::DEFAULT, TestHeap)?;
    let read = File::open(&file, TestHeap)?;
    assert_eq!((read.num_rows(), read.row_groups()), (0, 0));
    assert!(read.fields().iter().map(|it| it.name()).eq(fields().iter().map(|it| it.name())));
    assert_eq!(read.fields()[9].ty, Type::List(Scalar::Text));
    Ok(())
}

#[test]
fn a_merge_holds_every_input_row_and_counts_them() -> Result<(), ParquetError> {
    let options = Options { row_group_rows: 2, ..Options::DEFAULT };
    let a = write(&fields(), &[three(true)?], &[("blaze.schema", "5"), ("rows", "9")], options, TestHeap)?;
    let b = write(&fields(), &[three(true)?], &[("blaze.schema", "5")], options, TestHeap)?;
    let inputs = [Input::open(a.as_slice(), &TestHeap)?, Input::open(b.as_slice(), &TestHeap)?];
    let merged = match concat(&inputs, 1, Compression::None)?.all() {
        Ok(bytes) => bytes,
        Err(failure) => return Err(failure.error),
    };
    let read = File::open(&merged, TestHeap)?;
    assert_eq!((read.num_rows(), read.row_groups()), (6, 4));
    assert_eq!(read.value("rows"), Some("6"));
    assert_eq!(read.value("blaze.schema"), Some("5"));
    let all = read.read_all()?;
    let names = all.iter().flat_map(|batch| (0..batch.num_rows()).map(move |i| batch.column(7).text(i)));
    assert!(names.eq([Some("x"), None, Some(""), Some("x"), None, Some("")]));
    Ok(())
}

#[test]
fn a_merge_recompresses_chunks_of_another_codec() -> Result<(), ParquetError> {
    let want = rows(&[many(3000)?, many(3000)?])?;
    for from in CODECS {
        for to in CODECS {
            let options = Options { row_group_rows: 1000, page_rows: 300, compression: from, ..Options::DEFAULT };
            let a = write(&fields(), &[many(3000)?], &[], options, TestHeap)?;
            let b = write(&fields(), &[many(3000)?], &[], Options { compression: to, ..options }, TestHeap)?;
            let inputs = [Input::open(a.as_slice(), &TestHeap)?, Input::open(b.as_slice(), &TestHeap)?];
            let merged = match concat(&inputs, 1 << 16, to)?.all() {
                Ok(bytes) => bytes,
                Err(failure) => return Err(failure.error),
            };
            let read = File::open(&merged, TestHeap)?;
            for group in read.meta().row_groups.iter() {
                let mut sum = 0i64;
                for column in group.columns.iter() {
                    let meta = column.meta.as_ref().ok_or(invalid("missing column metadata"))?;
                    assert_eq!(meta.codec, to.codec());
                    sum += meta.total_compressed_size;
                }
                assert_eq!(group.total_compressed_size, Some(sum));
            }
            assert_eq!(rows(&read.read_all()?)?, want, "{from:?} to {to:?}");
        }
    }
    Ok(())
}

#[test]
fn a_merge_of_another_schema_is_refused() -> Result<(), ParquetError> {
    let a = write(&fields(), &[three(true)?], &[], Options::DEFAULT, TestHeap)?;
    let other = [Field::new("flag", Type::One(Scalar::Bool), true)];
    let b = write(&other, &[], &[], Options::DEFAULT, TestHeap)?;
    let inputs = [Input::open(a.as_slice(), &TestHeap)?, Input::open(b.as_slice(), &TestHeap)?];
    let mut merge = concat(&inputs, 1 << 20, Compression::None)?;
    let Err(err) = merge.next() else { return Err(invalid("unexpected merge success")) };
    assert!(matches!(merge.next(), Err(next) if next == err));
    assert!(matches!(merge.all(), Err(next) if next == err));
    assert_eq!((err.input, err.error), (Some(1), ParquetError::SchemaDiffers));
    Ok(())
}

#[test]
fn failed_writer_never_publishes_partial_output() -> Result<(), ParquetError> {
    let mut writer = crate::Writer::new(&[], Options::DEFAULT, TestHeap)?;
    let Err(err) = writer.write(&three(true)?) else { return Err(invalid("unexpected write success")) };
    assert_eq!(writer.write(&three(false)?), Err(err.clone()));
    assert!(matches!(writer.finish(&[]), Err(next) if next == err));
    Ok(())
}

#[test]
fn a_cut_file_is_refused_not_read() -> Result<(), ParquetError> {
    let file = write(&fields(), &[three(true)?], &[], Options::DEFAULT, TestHeap)?;
    for cut in [0, 7, 11, file.len() / 2, file.len() - 1] {
        assert!(File::open(&file[..cut], TestHeap).is_err(), "cut at {cut}");
    }
    // A footer that says its chunks lie elsewhere: the data before it cut out.
    let mut moved = Vec::from_slice_in(&file[..4], TestHeap);
    let footer_len =
        u32::from_le_bytes(file[file.len() - 8..file.len() - 4].try_into().map_err(|_| invalid("footer length"))?).widen_to::<usize>();
    moved.extend_from_slice(&file[file.len() - 8 - footer_len..]);
    let read = File::open(&moved, TestHeap)?;
    assert!(read.read_all().is_err());
    Ok(())
}

fn delta_bytes(values: &[i64], narrow: bool) -> Result<Vec<u8, TestHeap>, levels::Refused> {
    let mut out = Vec::new_in(TestHeap);
    delta::encode(&mut out, values.len(), narrow, |i| values.get(i).copied())?;
    Ok(out)
}

fn delta_values(bytes: &[u8], most: usize) -> Vec<i64, TestHeap> {
    let mut out = Vec::new_in(TestHeap);
    let result = delta::decode(bytes, most, |it| out.push(it));
    assert_eq!(result, Ok((out.len(), bytes.len())));
    out
}

#[test]
fn delta_binary_packed_is_the_specs() -> Result<(), levels::Refused> {
    // The spec's 1..=5: header (128, 4, 5, zigzag 1 = 2), then one block: least delta 1
    // (zigzag 2), four widths of 0 and no miniblock bytes.
    let got = delta_bytes(&[1, 2, 3, 4, 5], false)?;
    assert_eq!(got, [0x80, 0x01, 0x04, 0x05, 0x02, 0x02, 0, 0, 0, 0]);
    assert_eq!(delta_values(&got, 5), [1, 2, 3, 4, 5]);
    // 7, 5, 3, 1, 2, 3, 4, 5: deltas -2 -2 -2 1 1 1 1, least -2 (zigzag 3), the rest 0 0 0 3 3 3 3
    // at width 2 in a whole miniblock of 32 (8 bytes), its last bytes zero.
    let got = delta_bytes(&[7, 5, 3, 1, 2, 3, 4, 5], false)?;
    assert_eq!(got[..10], [0x80, 0x01, 0x04, 0x08, 0x0E, 0x03, 2, 0, 0, 0]);
    assert_eq!(got[10..], [0b1100_0000, 0b0011_1111, 0, 0, 0, 0, 0, 0]);
    assert_eq!(delta_values(&got, 8), [7, 5, 3, 1, 2, 3, 4, 5]);
    // None, and one.
    assert!(delta_values(&delta_bytes(&[], false)?, 0).is_empty());
    assert_eq!(delta_values(&delta_bytes(&[-9], false)?, 1), [-9]);
    Ok(())
}

#[test]
fn delta_round_trips_across_blocks_and_extremes() -> Result<(), levels::Refused> {
    let mut seed = 0x9E37_79B9_7F4A_7C15u64;
    let mut next = move || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    let wide: Vec<i64, TestHeap> = (0..1000)
        .map(|i| {
            if i % 97 == 0 {
                i64::MIN
            } else if i % 89 == 0 {
                i64::MAX
            } else {
                i64::from_ne_bytes(next().to_ne_bytes()) >> (i % 60)
            }
        })
        .collect_in(TestHeap);
    assert_eq!(delta_values(&delta_bytes(&wide, false)?, wide.len()), wide);
    let rising: Vec<i64, TestHeap> = (0..777).map(|i| 1_700_000_000_000_000_000 + i * 1_000 + (i % 13)).collect_in(TestHeap);
    let got = delta_bytes(&rising, false)?;
    assert!(got.len() < rising.len() * 2, "{} bytes for {} rising values", got.len(), rising.len());
    assert_eq!(delta_values(&got, rising.len()), rising);
    // INT32s wrap in 32 bits: the reader's 64-bit sums keep the right low half.
    let narrow: Vec<i64, TestHeap> = (0..300).map(|i| i64::from(if i % 2 == 0 { i32::MIN } else { i32::MAX }) + i).collect_in(TestHeap);
    let back = delta_values(&delta_bytes(&narrow, true)?, narrow.len());
    let low: Vec<i32, TestHeap> = back.iter().map(|it| it.truncate_to::<i32>()).collect_in(TestHeap);
    let want: Vec<i32, TestHeap> = narrow.iter().map(|it| it.truncate_to::<i32>()).collect_in(TestHeap);
    assert_eq!(low, want);
    // More values than the page holds, and bytes cut short, are refused.
    let five = delta_bytes(&[1, 2, 3, 4, 50], false)?;
    assert!(delta::decode(&five, 4, |_| {}).is_err());
    assert!(delta::decode(&five[..five.len() - 1], 5, |_| {}).is_err());
    Ok(())
}

#[test]
fn lz4_round_trips_and_refuses_what_lies() -> Result<(), blaze_own::AllocFailure> {
    assert!(lz4::decompress(&[0x10, b'a', 0], &mut [0; 1]).is_err());
    let sevens = Vec::from_elem_in(7u8, 100_000, TestHeap);
    let patterned = (0..70_000u32).flat_map(|i| (i % 251).to_le_bytes()).collect_in(TestHeap);
    let repeated = (0..500).flat_map(|_| b"crate::module::function_".iter().copied()).collect_in(TestHeap);
    let mut seed = 1u64;
    let random = (0..5000)
        .map(|_| {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            (seed >> 56).truncate_to::<u8>()
        })
        .collect_in(TestHeap);
    let storage = Erased::new(TestHeap);
    let cases: [&[u8]; 7] = [b"", b"a", b"abcdefghijkl", &sevens, &patterned, &repeated, &random];
    for case in cases {
        let mut packed = LinearGuard::new(cap::Vec::new(), |v| v.drop_with(storage.handle()));
        with alloc = storage.handle() { lz4::compress(case, &mut packed)?; }
        assert!(packed.len() <= lz4::bound(case.len()));
        let mut back = vec_in![TestHeap; 0; case.len()];
        assert_eq!(lz4::decompress(&packed, &mut back), Ok(()));
        assert_eq!(back.as_slice(), case);
        if case.len() > 1000 {
            let mut short = vec_in![TestHeap; 0; case.len() - 1];
            assert!(lz4::decompress(&packed, &mut short).is_err());
            assert!(lz4::decompress(&packed[..packed.len() / 2], &mut back).is_err());
        }
    }
    let mut repeat = LinearGuard::new(cap::Vec::new(), |v| v.drop_with(storage.handle()));
    with alloc = storage.handle() { lz4::compress(&sevens, &mut repeat)?; }
    assert!(repeat.len() < 500, "{} bytes for 100 000 sevens", repeat.len());
    // An offset before the start.
    assert!(lz4::decompress(&[0x10, b'a', 0x05, 0x00], &mut [0; 5]).is_err());
    Ok(())
}

/// Row `at` of `values` as text.
fn cell(values: &Values<TestHeap>, at: usize) -> String<TestHeap> {
    match values {
        Values::Bool(it) => format_in!(TestHeap, "{}", it[at]),
        Values::I32(it) => format_in!(TestHeap, "{}", it[at]),
        Values::U16(it) => format_in!(TestHeap, "{}", it[at]),
        Values::U32(it) => format_in!(TestHeap, "{}", it[at]),
        Values::I64(it) => format_in!(TestHeap, "{}", it[at]),
        Values::U64(it) => format_in!(TestHeap, "{}", it[at]),
        Values::F64(it) => format_in!(TestHeap, "{:x}", it[at].to_bits()),
        Values::Text(it) => format_in!(TestHeap, "{:?}", it.get(at)),
        Values::Dict { keys, values } => format_in!(TestHeap, "{:?}", values.get(keys[at].widen_to::<usize>())),
    }
}

/// Every row of `batches`, each column as text.
fn rows(batches: &[Batch<TestHeap>]) -> Result<Vec<String<TestHeap>, TestHeap>, ParquetError> {
    let mut out = Vec::new_in(TestHeap);
    for batch in batches {
        for row in 0..batch.num_rows() {
            let mut line = String::new_in(TestHeap);
            for column in batch.columns() {
                if column.is_null(row) {
                    line.push_str("NULL");
                } else if let Some(lists) = column.lists() {
                    let range = lists.row(row).ok_or(invalid("missing list row"))?;
                    let items = range.map(|at| cell(lists.elements(), at)).collect_in(TestHeap);
                    line.push_str(&format_in!(TestHeap, "{items:?}"));
                } else {
                    line.push_str(&cell(column.buffer(), row));
                }
                line.push('|');
            }
            out.push(line);
        }
    }
    Ok(out)
}

/// `n` rows of every type, as a profile's: rising times, a few names, paths that share
/// prefixes, nulls and empty lists.
fn many(n: u32) -> Result<Batch<TestHeap>, ParquetError> {
    let names = (0..n).map(|i| format_in!(TestHeap, "blaze_query::passes::item_{}", (i * 7) % 40)).collect_in(TestHeap);
    let optional_names = names.iter().enumerate().map(|(i, it)| (i % 13 != 0).then_some(it.as_str())).collect_in(TestHeap);
    let mut stack_texts = Texts::new_in(TestHeap);
    let mut stack_offsets = Vec::new_in(TestHeap);
    stack_offsets.push(0u32);
    let mut pcs = Vec::new_in(TestHeap);
    let mut pc_offsets = Vec::new_in(TestHeap);
    pc_offsets.push(0u32);
    for i in 0..n {
        for depth in 0..i % 4 {
            stack_texts.push(&format_in!(TestHeap, "crates/blaze-front/src/f{}.rs", (i + depth) % 9));
        }
        stack_offsets.push(u32::try_from(stack_texts.len()).map_err(size_error)?);
        for depth in 0..(i % 3) {
            pcs.push(0x1_0000_0000u64 + u64::from(i) * 16 + u64::from(depth));
        }
        pc_offsets.push(u32::try_from(pcs.len()).map_err(size_error)?);
    }
    let stack_valid = (0..n).map(|i| i % 11 != 3).collect_in(TestHeap);
    let mut kinds = Texts::new_in(TestHeap);
    for kind in ["span", "event", "counter"] {
        kinds.push(kind);
    }
    let columns = [
        Column::values((0..n).map(|i| i % 3 == 0 || i % 50 > 40), TestHeap),
        Column::options((0..n).map(|i| (i % 5 != 0).then(|| (i * 7919 % 1000).truncate_to::<i32>() - 500)), TestHeap),
        Column::values((0..n).map(|i| 1_700_000_000_000_000_000i64 + i64::from(i) * 1_000 + i64::from(i % 13)), TestHeap),
        Column::values((0..n).map(|i| (i % 7).truncate_to::<u16>()), TestHeap),
        Column::options((0..n).map(|i| (i % 9 != 0).then_some(4242u32)), TestHeap),
        Column::options((0..n).map(|i| (i % 17 != 0).then(|| u64::MAX - u64::from(i / 100))), TestHeap),
        Column::options((0..n).map(|i| (i % 6 != 0).then(|| f64::from(i % 300) / 8.0)), TestHeap),
        Column::opt_texts(&optional_names, TestHeap),
        Column::dict((0..n).map(|i| Some(i % 3)), kinds, TestHeap).map_err(column_error)?,
        Column::list(stack_offsets, Some(stack_valid), Values::Text(stack_texts)).map_err(column_error)?,
        Column::list(pc_offsets, None, Values::U64(pcs)).map_err(column_error)?,
    ];
    Batch::try_new(Vec::from_iter_in(fields(), TestHeap), Vec::from_iter_in(columns, TestHeap)).map_err(column_error)
}

const ENCODINGS: [Encoding; 5] = [Encoding::Auto, Encoding::Plain, Encoding::Dictionary, Encoding::Delta, Encoding::DeltaLength];
const CODECS: [Compression; 3] = [Compression::None, Compression::Lz4, Compression::Zstd { level: 3 }];

#[test]
fn every_encoding_and_codec_reads_back_as_written() -> Result<(), ParquetError> {
    let small = [three(true)?];
    let big = [many(5000)?];
    for encoding in ENCODINGS {
        for compression in CODECS {
            for (batches, page_rows) in [(&small[..], 1), (&big[..], 700)] {
                let options = Options { row_group_rows: 2000, page_rows, encoding, compression, ..Options::DEFAULT };
                let file = write(&fields(), batches, &[], options, TestHeap)?;
                let read = File::open(&file, TestHeap)?;
                let got = rows(&read.read_all()?)?;
                assert_eq!(got, rows(batches)?, "{encoding:?} {compression:?} pages of {page_rows}");
            }
        }
    }
    Ok(())
}

#[test]
fn page_entry_count_uses_the_full_i32_range() -> Result<(), ParquetError> {
    let max = usize::try_from(i32::MAX).map_err(size_error)?;
    assert_eq!(crate::write::page_entry_count((1 << 24) + 1)?, (1 << 24) + 1);
    assert_eq!(crate::write::page_entry_count(max)?, i32::MAX);
    assert!(crate::write::page_entry_count(max + 1).is_err());
    assert!(crate::write::page_entry_count(usize::MAX).is_err());
    Ok(())
}

#[test]
fn unsigned_delta_first_value_preserves_unsigned_statistics() -> Result<(), ParquetError> {
    let options = Options { encoding: Encoding::Delta, ..Options::DEFAULT };
    let bytes = write(&fields(), &[three(true)?], &[], options, TestHeap)?;
    let file = File::open(&bytes, TestHeap)?;
    let column = file.meta().row_groups[0].columns[4].meta.as_ref().ok_or(invalid("missing metadata"))?;
    let stats = column.statistics.as_ref().ok_or(invalid("missing metadata"))?;
    assert_eq!(stats.min_value.as_ref().ok_or(invalid("missing metadata"))?.as_slice(), &1u32.to_le_bytes());
    assert_eq!(stats.max_value.as_ref().ok_or(invalid("missing metadata"))?.as_slice(), &u32::MAX.to_le_bytes());
    assert_eq!(rows(&file.read_all()?)?, rows(&[three(false)?])?);
    Ok(())
}

#[test]
fn merge_piece_is_a_threshold_and_offsets_must_fit_the_chunk() -> Result<(), ParquetError> {
    let bytes = write(&fields(), &[three(true)?], &[], Options::DEFAULT, TestHeap)?;
    let inputs = [Input::open(bytes.as_slice(), &TestHeap)?];
    let merged = match concat(&inputs, usize::MAX, Compression::None)?.all() {
        Ok(bytes) => bytes,
        Err(failure) => return Err(failure.error),
    };
    assert_eq!(File::open(&merged, TestHeap)?.num_rows(), 3);

    let (mut meta, end) = crate::read::footer(bytes.as_slice(), TestHeap)?;
    meta.row_groups[0].columns[0].meta.as_mut().ok_or(invalid("missing metadata"))?.index_page_offset = Some(i64::MAX);
    let mut bad = Vec::from_slice_in(&bytes[..end], TestHeap);
    append_footer(&mut bad, &meta)?;

    let inputs = [Input::open(bad.as_slice(), &TestHeap)?];
    assert!(concat(&inputs, 1, Compression::None)?.all().is_err());
    Ok(())
}

#[test]
fn auto_picks_the_encoding_each_column_suits() -> Result<(), ParquetError> {
    let file = write(&fields(), &[many(5000)?], &[], Options { row_group_rows: 10_000, ..Options::DEFAULT }, TestHeap)?;
    let read = File::open(&file, TestHeap)?;
    let mut got = Vec::new_in(TestHeap);
    for chunk in read.meta().row_groups[0].columns.iter() {
        let meta = chunk.meta.as_ref().ok_or(invalid("missing metadata"))?;
        got.push((meta.path.last().ok_or(invalid("missing column path"))?.as_str(), meta.encodings.as_slice()));
    }
    let want: [(&str, &[i32]); 11] = [
        ("flag", &[3]),
        ("small", &[3, 5]),
        ("t_ns", &[3, 5]),
        ("depth", &[3, 0, 8]),
        ("pid", &[3, 0, 8]),
        // Slowly falling from u64::MAX: deltas of 0 and -1 pack smaller than a dictionary.
        ("build_id", &[3, 5]),
        ("ratio", &[3, 0, 8]),
        ("name", &[3, 0, 8]),
        ("kind", &[3, 0, 8]),
        ("element", &[3, 0, 8]),
        ("element", &[3, 5]),
    ];

    assert_eq!(got, want);
    // A dictionary past its bound gives way to the best encoding that is not one.
    let options = Options { row_group_rows: 10_000, page_rows: 500, dictionary_bytes: 16, ..Options::DEFAULT };
    let file = write(&fields(), &[many(5000)?], &[], options, TestHeap)?;
    let read = File::open(&file, TestHeap)?;
    let name = read.meta().row_groups[0].columns[7].meta.as_ref().ok_or(invalid("missing metadata"))?;
    assert!(!name.encodings.contains(&8), "{:?}", name.encodings.as_slice());
    assert_eq!(rows(&read.read_all()?)?, rows(&[many(5000)?])?);
    Ok(())
}

#[test]
fn hybrid_runs_fit_their_width_and_only_pad_one_group() {
    for bytes in [&[0, 1][..], &[1], &[4, 1], &[2, 2], &[5, 0, 0]] {
        assert_eq!(levels::decode(bytes, 1, 1, |_| {}), Err(levels::LevelError::Header));
    }
    assert_eq!(levels::decode(&[3, 1], 1, 1, |_| {}), Ok(2));
    assert_eq!(levels::decode(&[2, 0], 33, 1, |_| {}), Err(levels::LevelError::Width));
    let mut out = Vec::new_in(TestHeap);
    assert!(levels::encode(&mut out, 8, 33, |_| 0).is_err());
}

#[test]
fn delta_int32_checks_header_minimum_and_active_width() -> Result<(), levels::Refused> {
    let past = i64::from(i32::MAX) + 1;
    for values in [[past, past], [0, past]] {
        let mut out = Vec::new_in(TestHeap);
        delta::encode(&mut out, 2, false, |i| values.get(i).copied())?;
        assert!(delta::decode_i32(&out, 2, |_| {}).is_err());
        assert!(delta::decode(&out, 2, |_| {}).is_ok());
    }
    let mut wide = vec_in![TestHeap; 0x80, 1, 4, 2, 0, 0, 33, 0, 0, 0];
    wide.extend([0; 132]);
    assert!(delta::decode_i32(&wide, 2, |_| {}).is_err());
    assert!(delta::decode(&wide, 2, |_| {}).is_ok());
    wide[6] = 65;
    assert!(delta::decode(&wide, 2, |_| {}).is_err());
    Ok(())
}

#[test]
fn recoding_checks_uncompressed_size_and_zstd_excludes_the_levels_prefix() -> Result<(), ParquetError> {
    use crate::{compress::decompress, meta::codec};
    let mut out = Vec::from_slice_in(&[42u8], TestHeap);
    assert!(matches!(decompress("v", codec::UNCOMPRESSED, &[1], 2, &mut out), Err(ParquetError::Corrupt { .. })));
    let mut frame = Vec::new_in(TestHeap);
    Compression::COLD.compress(&[1, 2], &mut frame)?;
    for size in [1, 3] {
        assert!(matches!(decompress("v", codec::ZSTD, &frame, size, &mut out), Err(ParquetError::Corrupt { .. })));
        assert_eq!(out.as_slice(), &[42]);
    }
    assert!(decompress("v", codec::ZSTD, &frame, 2, &mut out)?);
    assert_eq!(out.as_slice(), &[42, 1, 2]);
    Ok(())
}

#[test]
fn corrupt_lz4_preserves_prefix_and_checks_size_before_reserving() {
    let mut out = Vec::new_in(TestHeap);
    out.push(42);
    let codec = crate::meta::codec::LZ4_RAW;
    let capacity = out.capacity();
    assert!(crate::compress::decompress("v", codec, &[0], 128 * 1024, &mut out).is_err());
    assert_eq!(out.capacity(), capacity);
    assert!(crate::compress::decompress("v", codec, &[0], 1, &mut out).is_err());
    assert_eq!(out.as_slice(), &[42]);
    assert!(lz4::decompress(&[0x10, 1, 1, 0, 0], &mut [0; 5]).is_err());
    assert!(lz4::decompress(&[0xf0, 255], &mut [0; 5]).is_err());
    assert_eq!(lz4::bound(usize::MAX), usize::MAX);
}
