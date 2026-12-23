use blaze_columns::{Batch, Column, Field, Scalar, Texts, Type, Values};
use blaze_own::{Inline, Vec};

use crate::{
    END, IpcError, Message, StreamReader, StreamWriter,
    fb::{Builder, Tab},
    file, messages, read_file, read_stream, stream,
};

type Arena = Inline<{ 256 * 1024 }>;

fn texts<'a>(alloc: &'a Arena, values: &[&str]) -> Texts<&'a Arena> {
    let mut out = Texts::new_in(alloc);
    for value in values {
        out.push(value);
    }
    out
}

fn fields<'a>() -> [Field<&'a Arena>; 11] {
    [
        Field::new("flag", Type::One(Scalar::Bool), true),
        Field::new("small", Type::One(Scalar::I32), true),
        Field::new("t_ns", Type::One(Scalar::I64), false),
        Field::new("depth", Type::One(Scalar::U16), false),
        Field::new("pid", Type::One(Scalar::U32), false),
        Field::new("id", Type::One(Scalar::U64), true),
        Field::new("ratio", Type::One(Scalar::F64), true),
        Field::new("text", Type::One(Scalar::Text), true),
        Field::new("kind", Type::One(Scalar::Dict), true),
        Field::new("stack", Type::List(Scalar::Dict), true),
        Field::new("pcs", Type::List(Scalar::U64), false),
    ]
}

/// Three rows naming `kinds` and `frames`, and a null of each nullable column.
fn batch<'a>(alloc: &'a Arena, kinds: [&str; 2], frames: [&str; 3]) -> Batch<&'a Arena> {
    let columns = [
        Column::options([Some(true), None, Some(false)], alloc),
        Column::options([Some(-1), None, Some(i32::MAX)], alloc),
        Column::values([i64::MIN, 0, 5], alloc),
        Column::values([0u16, 7, u16::MAX], alloc),
        Column::values([u32::MAX, 0, 1], alloc),
        Column::options([Some(u64::MAX), Some(1), None], alloc),
        Column::options([Some(1.5), Some(-0.25), None], alloc),
        Column::opt_texts(&[Some("x"), None, Some("")], alloc),
        Column::dict([Some(1), None, Some(0)], texts(alloc, &kinds), alloc).unwrap(),
        Column::list(
            Vec::from_slice_in(&[0, 2, 2, 3], alloc),
            Some(Vec::from_slice_in(&[true, false, true], alloc)),
            Values::Dict { keys: Vec::from_slice_in(&[0, 1, 2], alloc), values: texts(alloc, &frames) },
        )
        .unwrap(),
        Column::list(Vec::from_slice_in(&[0, 1, 1, 3], alloc), None, Values::U64(Vec::from_slice_in(&[1, u64::MAX, 7], alloc)))
            .unwrap(),
    ];
    Batch::try_new(Vec::from_iter_in(fields(), alloc), Vec::from_iter_in(columns, alloc)).unwrap()
}

/// Compare logical values so a stream may re-key a batch onto its own dictionary.
fn assert_rows<'a>(got: &Batch<&'a Arena>, want: &Batch<&'a Arena>) {
    assert_eq!(got.fields(), want.fields());
    assert_eq!(got.num_rows(), want.num_rows());
    for (left, right) in got.columns().iter().zip(want.columns()) {
        for row in 0..got.num_rows() {
            assert_eq!(left.is_null(row), right.is_null(row));
            match (left.lists(), right.lists()) {
                (Some(a), Some(b)) => match (a.texts(row), b.texts(row)) {
                    (Some(xs), Some(ys)) => assert!(xs.eq(ys)),
                    (None, None) => assert_eq!(a.slice::<u64>(row), b.slice::<u64>(row)),
                    (None, Some(_)) | (Some(_), None) => panic!("list types differ at row {row}"),
                },
                (None, None) => {
                    assert_eq!(left.text(row), right.text(row));
                    assert_eq!(left.int(row), right.int(row));
                    assert_eq!(left.float(row).map(f64::to_bits), right.float(row).map(f64::to_bits));
                    assert_eq!(left.bools().and_then(|v| v.get(row)), right.bools().and_then(|v| v.get(row)));
                }
                (None, Some(_)) | (Some(_), None) => panic!("column types differ at row {row}"),
            }
        }
    }
}

#[test]
fn a_table_of_one_field_is_these_bytes() {
    let alloc = &Arena::new();
    let mut b = Builder::new_in(alloc);
    let mut t = b.start();
    b.i32(&mut t, 0, 7);
    let root = b.end(t);
    let out = b.try_finish(root).unwrap();
    // The root offset, padding, the vtable (its size, the table's, field 0 at 4), the table
    // (back 6 to its vtable, then 7).
    assert_eq!(out, [16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 8, 0, 4, 0, 6, 0, 0, 0, 7, 0, 0, 0]);
    let tab = Tab::root(out).unwrap();
    assert_eq!((tab.i32(0, -1).unwrap(), tab.i32(1, -1).unwrap()), (7, -1));
}

#[test]
fn a_stream_reads_back_as_written() {
    let alloc = &Arena::new();
    let one = batch(alloc, ["a", "bb"], ["main", "f", "g"]);
    let two = batch(alloc, ["bb", "c"], ["main", "h", "f"]);
    let metadata = [("blaze.table", "spans"), ("blaze.schema", "5")];
    let bytes = stream(&fields(), &metadata, &[one.clone(), two.clone()], alloc).unwrap();
    assert!(bytes.as_slice().ends_with(&END));
    let read = read_stream(bytes.as_slice(), alloc).unwrap();
    assert_eq!(read.fields.as_slice(), fields().as_slice());
    assert_eq!(read.value("blaze.schema"), Some("5"));
    assert_eq!(read.batches.len(), 2);
    assert_rows(&read.batches[0], &one);
    assert_rows(&read.batches[1], &two);
    // Every message is 8-aligned.
    assert_eq!(bytes.len() % 8, 0);
}

#[test]
fn a_dictionary_crosses_once_and_then_as_deltas_of_new_values() {
    let alloc = &Arena::new();
    let mut writer = StreamWriter::new(&fields(), &[], alloc);
    let mut out = Vec::new_in(alloc);
    writer.write(&batch(alloc, ["a", "bb"], ["main", "f", "g"]), &mut out).unwrap();
    let first = out.len();
    writer.write(&batch(alloc, ["bb", "c"], ["main", "h", "f"]), &mut out).unwrap();
    let second = out.len();
    writer.write(&batch(alloc, ["c", "a"], ["g", "h", "main"]), &mut out).unwrap();
    // `kind`: bb, a, c; `stack`: main, f, g, h.
    assert_eq!(writer.dictionary_size(), (3 + 4, 4 + 7));
    let got = messages(out.as_slice(), alloc).unwrap();
    use Message::{Batch as B, Dictionary as D};
    assert_eq!(
        got.as_slice(),
        [
            Message::Schema,
            // `kind` names `bb` and `a` (row 1 is null), `stack` its three frames.
            D { id: 0, delta: false, rows: 2 },
            D { id: 1, delta: false, rows: 3 },
            B { rows: 3 },
            D { id: 0, delta: true, rows: 1 },
            D { id: 1, delta: true, rows: 1 },
            B { rows: 3 },
            B { rows: 3 },
        ]
    );
    // A client reads them a frame at a time.
    let mut reader = StreamReader::new(alloc);
    let mut batches = Vec::new_in(alloc);
    for frame in [&out.as_slice()[..first], &out.as_slice()[first..second], &out.as_slice()[second..]] {
        reader.read(frame, &mut batches).unwrap();
    }
    assert_rows(&batches[2], &batch(alloc, ["c", "a"], ["g", "h", "main"]));
}

#[test]
fn a_new_stream_begins_after_the_end() {
    let alloc = &Arena::new();
    let one = stream(&fields(), &[], &[batch(alloc, ["a", "b"], ["x", "y", "z"])], alloc).unwrap();
    let two = stream(&fields(), &[], &[batch(alloc, ["q", "r"], ["x", "w", "z"])], alloc).unwrap();
    let mut reader = StreamReader::new(alloc);
    let mut batches = Vec::new_in(alloc);
    reader.read(one.as_slice(), &mut batches).unwrap();
    reader.read(two.as_slice(), &mut batches).unwrap();
    assert_eq!((reader.streams(), batches.len()), (2, 2));
    assert_rows(&batches[1], &batch(alloc, ["q", "r"], ["x", "w", "z"]));
}

#[test]
fn a_file_reads_back_as_written() {
    let alloc = &Arena::new();
    let batches = [batch(alloc, ["a", "bb"], ["main", "f", "g"]), batch(alloc, ["bb", "c"], ["main", "h", "f"])];
    let bytes = file(&fields(), &[("ixprof.table", "spans")], &batches, alloc).unwrap();
    assert!(bytes.as_slice().starts_with(b"ARROW1\0\0") && bytes.as_slice().ends_with(b"ARROW1"));
    let read = read_file(bytes.as_slice(), alloc).unwrap();
    assert_eq!(read.value("ixprof.table"), Some("spans"));
    assert_eq!(read.batches.len(), 2);
    for (got, want) in read.batches.iter().zip(&batches) {
        assert_rows(got, want);
    }
    let empty = file(&fields(), &[], &[], alloc).unwrap();
    assert_eq!(read_file(empty.as_slice(), alloc).unwrap().batches.len(), 0);
}

#[test]
fn same_batches_give_the_same_bytes() {
    let alloc = &Arena::new();
    let batches = [batch(alloc, ["a", "bb"], ["main", "f", "g"])];
    assert_eq!(stream(&fields(), &[], &batches, alloc).unwrap(), stream(&fields(), &[], &batches, alloc).unwrap());
}

#[test]
fn a_cut_stream_and_another_batch_are_refused() {
    let alloc = &Arena::new();
    let bytes = stream(&fields(), &[], &[batch(alloc, ["a", "b"], ["x", "y", "z"])], alloc).unwrap();
    let cut = &bytes.as_slice()[..bytes.len() - 20];
    assert!(matches!(read_stream(cut, alloc), Err(IpcError::Truncated { .. })), "{:?}", read_stream(cut, alloc).err());
    let mut writer = StreamWriter::new(&fields()[..1], &[], alloc);
    let mut out = Vec::new_in(alloc);
    assert_eq!(writer.write(&batch(alloc, ["a", "b"], ["x", "y", "z"]), &mut out), Err(IpcError::FieldsDiffer));
    assert!(out.is_empty());
    assert_eq!(writer.write(&batch(alloc, ["a", "b"], ["x", "y", "z"]), &mut out), Err(IpcError::Failed));
    writer.finish(&mut out);
    assert_eq!(out, stream(&fields()[..1], &[], &[], alloc).unwrap());
}

#[test]
fn finish_restores_the_prefix_if_the_schema_does_not_fit() {
    let storage = blaze_own::Inline::<2048>::new();
    let output = blaze_own::Inline::<2048>::new();
    let prefix = [0x55u8; 2032];
    let mut out = Vec::with_capacity_in(2048, &output);
    out.extend_from_slice(&prefix);
    let writer = StreamWriter::new(&[], &[], &storage);
    writer.finish(&mut out);
    assert_eq!(out.as_slice(), prefix.as_slice());
}

#[test]
fn metadata_lengths_include_the_prefix_in_file_blocks() {
    let max = usize::try_from(i32::MAX).unwrap();
    assert_eq!(crate::write::metadata_lengths(max - 8), Ok((i32::MAX - 8, i32::MAX)));
    for bytes in [max - 7, max, usize::MAX] {
        assert!(matches!(crate::write::metadata_lengths(bytes), Err(IpcError::TooLarge { .. })));
    }
}

#[test]
fn flatbuffer_extents_and_signed_vtable_offsets() {
    // A shared vtable follows the table at byte 4.
    let bytes = [4, 0, 0, 0, 248, 255, 255, 255, 7, 0, 0, 0, 6, 0, 8, 0, 4, 0];
    let tab = Tab::root(&bytes).unwrap();
    assert_eq!(tab.i32(0, 0), Ok(7));
    assert_eq!(tab.i32(usize::MAX, 0), Ok(0));
    assert!(tab.i64(0, 0).is_err());
    for (index, value) in [(0, 0), (0, 16), (4, 0), (12, 5), (14, 9), (14, 255)] {
        let mut bad = bytes;
        bad[index] = value;
        assert!(Tab::root(&bad).is_err());
    }
    let mut bad = bytes;
    bad[16] = 2;
    assert!(Tab::root(&bad).unwrap().u8(0, 0).is_err());
}

#[test]
fn flatbuffer_strings_and_vector_bounds() {
    let mut bytes = [12, 0, 0, 0, 0, 0, 6, 0, 8, 0, 4, 0, 6, 0, 0, 0, 4, 0, 0, 0, 1, 0, 0, 0, b'a', 0];
    assert_eq!(Tab::root(&bytes).unwrap().string(0), Ok(Some("a")));
    assert!(Tab::root(&bytes[..25]).unwrap().string(0).is_err());
    bytes[24] = 255;
    assert!(Tab::root(&bytes).unwrap().string(0).is_err());
    bytes[20..24].copy_from_slice(&u32::MAX.to_le_bytes());
    assert!(Tab::root(&bytes).unwrap().tables(0).is_err());
    bytes[20..24].copy_from_slice(&0u32.to_le_bytes());
    let tables = Tab::root(&bytes).unwrap().tables(0).unwrap();
    assert!(tables.nth(usize::MAX).is_err());
    bytes[16] = 0;
    assert!(Tab::root(&bytes).unwrap().tables(0).is_err());
}

#[test]
fn flatbuffer_targets_must_follow_the_whole_object_or_vector() {
    let mut bytes = [
        12, 0, 0, 0, 0, 0, 6, 0, 8, 0, 4, 0, 6, 0, 0, 0, 4, 0, 0, 0,
        3, 0, 0, 0, 4, 0, 0, 0, 252, 255, 255, 255, 4, 0, 4, 0,
    ];
    // An otherwise valid empty table and vtable occupy the last two offset slots.
    let vector = Tab::root(&bytes).unwrap().tables(0).unwrap();
    assert!(vector.nth(0).is_err());
    bytes[8] = 12;
    assert!(Tab::root(&bytes).unwrap().tables(0).is_err());
}

#[test]
fn flatbuffer_struct_alignment_applies_to_the_data_after_the_count() {
    let mut bytes = [
        12, 0, 0, 0, 0, 0, 6, 0, 8, 0, 4, 0, 6, 0, 0, 0, 4, 0, 0, 0,
        1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    ];
    assert_eq!(Tab::root(&bytes).unwrap().structs(0, 16).unwrap().len(), 16);
    bytes[16] = 8;
    bytes[24] = 1;
    assert!(Tab::root(&bytes).unwrap().structs(0, 16).is_err());
}

#[test]
fn unsupported_text_layouts_and_unions_are_refused_at_the_schema() {
    let alloc = &Arena::new();
    // Arrow Type tags for LargeUtf8, Utf8View and Union.
    for tag in [20u8, 24, 14] {
        let mut b = Builder::new_in(alloc);
        let empty = b.start();
        let ty = b.end(empty);
        let mut field = b.start();
        b.u8(&mut field, 2, tag);
        b.offset(&mut field, 3, ty);
        let field = b.end(field);
        let fields = b.offsets(&[field]);
        let mut schema = b.start();
        b.offset(&mut schema, 1, fields);
        let schema = b.end(schema);
        let mut message = b.start();
        b.i16(&mut message, 0, crate::write::VERSION);
        b.u8(&mut message, 1, crate::write::header::SCHEMA);
        b.offset(&mut message, 2, schema);
        let root = b.end(message);
        let meta = b.try_finish(root).unwrap();
        let mut bytes = Vec::from_slice_in(&END[..4], alloc);
        bytes.extend_from_slice(&i32::try_from(meta.len()).unwrap().to_le_bytes());
        bytes.extend_from_slice(meta);
        let error = read_stream(bytes.as_slice(), alloc).err();
        assert_eq!(error, Some(IpcError::Unsupported { field: Some(0), what: "a type", code: i64::from(tag) }));
    }
}

#[test]
fn list_item_names_must_be_utf8() {
    let alloc = &Arena::new();
    let fields = [Field::new("list", Type::List(Scalar::U64), false)];
    let mut bytes = stream(&fields, &[], &[], alloc).unwrap();
    let metadata = bytes.as_mut_slice().get_mut(END.len()..).unwrap();
    let start = metadata.windows(5).position(|it| it == b"item\0").unwrap();
    *metadata.get_mut(start).unwrap() = 0xff;
    let error = read_stream(bytes.as_slice(), alloc).err();
    assert_eq!(error, Some(IpcError::Flatbuffer { what: "a string that is not UTF-8", at: start }));
}

#[test]
fn flatbuffer_depth_counts_vector_children_too() {
    let alloc = &Arena::new();
    let mut b = Builder::new_in(alloc);
    let empty = b.start();
    let mut root = b.end(empty);
    for _ in 0..8 {
        let children = b.offsets(&[root]);
        let mut t = b.start();
        b.offset(&mut t, 0, children);
        root = b.end(t);
    }
    let bytes = b.try_finish(root).unwrap();
    let mut tab = Tab::root(bytes).unwrap();
    for _ in 1..8 {
        tab = tab.tables(0).unwrap().nth(0).unwrap();
    }
    assert!(tab.tables(0).unwrap().nth(0).is_err());
}

#[test]
fn an_end_marker_is_only_recognized_between_messages() {
    let alloc = &Arena::new();
    let fields = [Field::new("x", Type::One(Scalar::U64), false)];
    let column = Column::values([u64::from_le_bytes(END)], alloc);
    let batch = Batch::try_new(Vec::from_iter_in(fields.iter().cloned(), alloc), Vec::from_iter_in([column], alloc)).unwrap();
    let bytes = stream(&fields, &[], &[batch], alloc).unwrap();
    let mut body = Vec::from_slice_in(&bytes.as_slice()[..bytes.len() - END.len()], alloc);
    assert_eq!(read_stream(body.as_slice(), alloc).unwrap().batches.len(), 1);
    body.extend_from_slice(&[0; 4]); // Legacy end marker.
    assert_eq!(read_stream(body.as_slice(), alloc).unwrap().batches.len(), 1);
    body.extend_from_slice(&END);
    assert!(matches!(read_stream(body.as_slice(), alloc), Err(IpcError::Order { .. })));
}

#[test]
fn continuation_requires_a_length_and_padded_metadata() {
    let alloc = &Arena::new();
    let bytes = stream(&fields(), &[], &[], alloc).unwrap();
    let mut schema = Vec::from_slice_in(&bytes[..bytes.len() - END.len()], alloc);
    let len = i32::try_from(schema.len() - 8).unwrap();
    assert!(read_stream(&schema[4..], alloc).is_ok()); // Legacy length prefix.
    assert!(matches!(read_stream(&schema[..4], alloc), Err(IpcError::Truncated { .. })));
    schema.push(0);
    schema[4..8].copy_from_slice(&(len + 1).to_le_bytes());
    assert!(matches!(read_stream(schema.as_slice(), alloc), Err(IpcError::Corrupt { .. })));
}

#[test]
fn record_extents_are_validated_before_reserving_rows() {
    let alloc = &Arena::new();
    let decode = |scalar, rows: i64, nulls: i64, buffers: &[i64], body: &[u8], variadic: Option<i64>| {
        let fields = [Field::new("x", Type::One(scalar), true)];
        let mut bytes = stream(&fields, &[], &[], alloc).unwrap();
        bytes.truncate(bytes.len() - END.len());
        let mut b = Builder::new_in(alloc);
        let mut node = [0; 16];
        node[..8].copy_from_slice(&rows.to_le_bytes());
        node[8..].copy_from_slice(&nulls.to_le_bytes());
        let nodes = b.structs(&node, 1);
        let raw = Vec::from_iter_in(buffers.iter().flat_map(|n| n.to_le_bytes()), alloc);
        let buffers = b.structs(raw.as_slice(), raw.len() / 16);
        let counts = variadic.map(|count| b.structs(&count.to_le_bytes(), 1));
        let mut record = b.start();
        b.i64(&mut record, 0, rows);
        b.offset(&mut record, 1, nodes);
        b.offset(&mut record, 2, buffers);
        if let Some(counts) = counts {
            b.offset(&mut record, 4, counts);
        }
        let record = b.end(record);
        let mut message = b.start();
        b.i16(&mut message, 0, crate::write::VERSION);
        b.u8(&mut message, 1, crate::write::header::RECORD);
        b.offset(&mut message, 2, record);
        b.i64(&mut message, 3, i64::try_from(body.len()).unwrap());
        let root = b.end(message);
        let meta = b.try_finish(root).unwrap();
        bytes.extend_from_slice(&END[..4]);
        bytes.extend_from_slice(&i32::try_from(meta.len()).unwrap().to_le_bytes());
        bytes.extend_from_slice(meta);
        bytes.extend_from_slice(body);
        read_stream(bytes.as_slice(), alloc)
    };
    let read = |scalar, rows, nulls, buffers: &[i64], body: &[u8]| decode(scalar, rows, nulls, buffers, body, None);
    let buffers = [0, 0, 0, 8];
    assert!(read(Scalar::I64, 1, 0, &buffers, &[0; 8]).is_ok());
    for count in [-1, 0, i64::MAX] {
        assert!(decode(Scalar::I64, 1, 0, &buffers, &[0; 8], Some(count)).is_err());
    }
    assert!(read(Scalar::I64, 1, 0, &buffers, &[0; 9]).is_err());
    assert!(read(Scalar::I64, 1, 0, &[0, 0, 1, 8], &[0; 16]).is_err());
    assert!(read(Scalar::I64, 1, 0, &[1, 0, 0, 8], &[0; 8]).is_err());
    assert!(read(Scalar::I64, 1, 0, &[0, 0, i64::MAX - 7, i64::MAX], &[0; 8]).is_err());
    assert!(read(Scalar::Bool, 9, 0, &[0, 1, 8, 2], &[0xff; 16]).is_err());
    assert!(read(Scalar::Bool, 9, 0, &[0, 2, 8, 2], &[0xff; 16]).is_ok());
    for scalar in [Scalar::I64, Scalar::Text] {
        for rows in [i64::MAX, -1] {
            assert!(read(scalar, rows, 0, &buffers, &[0; 8]).is_err());
        }
    }
    assert!(read(Scalar::I64, 1, 2, &buffers, &[0; 8]).is_err());
    assert!(read(Scalar::I64, 1, 1, &[0, 1, 8, 8], &[1; 16]).is_err());
    assert!(read(Scalar::I64, 1, 0, &[0, 1, 8, 8], &[0; 16]).is_err());
    assert!(read(Scalar::I64, 1, 0, &[0, 0, -1, 8], &[0; 8]).is_err());
    assert!(read(Scalar::I64, 1, 0, &[0, 0, 0, 8, 0, 0], &[0; 8]).is_err());
    let mut text = [0; 16];
    text[4] = 1;
    text[8] = 0xff;
    assert!(read(Scalar::Text, 1, 0, &[0, 0, 0, 8, 8, 1], &text).is_err());
    // Null text slots need not contain UTF-8. Adjacent live slots still must.
    let mut body = [0; 32];
    body[0] = 2;
    body[12] = 1;
    body[16] = 2;
    body[24] = 0xff;
    body[25] = b'a';
    let buffers = [0, 1, 8, 12, 24, 2];
    let got = read(Scalar::Text, 2, 1, &buffers, &body).unwrap();
    let column = got.batches[0].column(0);
    assert!(column.is_null(0));
    assert_eq!(column.text(1), Some("a"));
    body[25] = 0xff;
    assert!(read(Scalar::Text, 2, 1, &buffers, &body).is_err());
    // The full buffer is valid UTF-8, but a row cannot end inside a scalar.
    body[0] = 3;
    body[24..26].copy_from_slice("é".as_bytes());
    assert!(read(Scalar::Text, 2, 0, &buffers, &body).is_err());
    body[12] = 2;
    assert!(read(Scalar::Text, 2, 0, &buffers, &body).is_ok());
    body[16] = 1;
    assert!(read(Scalar::Text, 2, 0, &buffers, &body).is_err());
    body[16] = 3;
    assert!(read(Scalar::Text, 2, 0, &buffers, &body).is_err());
}

#[test]
fn footer_cannot_repeat_a_record_block() {
    let alloc = &Arena::new();
    let batches = [batch(alloc, ["a", "bb"], ["main", "f", "g"]), batch(alloc, ["bb", "c"], ["main", "h", "f"])];
    let bytes = file(&fields(), &[], &batches, alloc).unwrap();
    let len_at = bytes.len() - 10;
    let len = usize::try_from(crate::fb::i32_of(bytes.as_slice(), len_at).unwrap()).unwrap();
    let footer = &bytes[len_at - len..len_at];
    let records = Tab::root(footer).unwrap().structs(3, 24).unwrap();
    let at = len_at - len + footer.windows(48).position(|it| it == records).unwrap();
    let mut broken = bytes.clone();
    broken[at + 24..at + 48].copy_from_slice(&records[..24]);
    assert!(matches!(read_file(broken.as_slice(), alloc), Err(IpcError::NotArrow { .. })));
}

#[test]
fn footer_blocks_must_describe_the_actual_message() {
    let alloc = &Arena::new();
    let batches = [batch(alloc, ["a", "bb"], ["main", "f", "g"])];
    let bytes = file(&fields(), &[], &batches, alloc).unwrap();
    let len_at = bytes.len() - 10;
    let len = usize::try_from(crate::fb::i32_of(bytes.as_slice(), len_at).unwrap()).unwrap();
    let footer = &bytes[len_at - len..len_at];
    let records = Tab::root(footer).unwrap().structs(3, 24).unwrap();
    let at = len_at - len + footer.windows(24).position(|it| it == records).unwrap();
    for (slot, width) in [(0, 8), (8, 4), (16, 8)] {
        let mut broken = bytes.clone();
        broken[at + slot..at + slot + width].fill(0xff);
        assert!(read_file(broken.as_slice(), alloc).is_err());
    }
    let mut broken = bytes.clone();
    broken[at + 16..at + 24].fill(0);
    assert!(read_file(broken.as_slice(), alloc).is_err());

    // Shift only the record, leaving the footer and all relative offsets intact.
    let offset = crate::fb::i64_of(records, 0).unwrap();
    let start = usize::try_from(offset).unwrap();
    let mut shifted = Vec::from_slice_in(&bytes[..start], alloc);
    shifted.push(0);
    shifted.extend_from_slice(&bytes[start..len_at - len]);
    shifted.extend_from_slice(&[0; 7]);
    shifted.extend_from_slice(&bytes[len_at - len..]);
    shifted[at + 8..at + 16].copy_from_slice(&(offset + 1).to_le_bytes());
    assert!(matches!(read_file(shifted.as_slice(), alloc), Err(IpcError::NotArrow { .. })));
}

#[test]
fn null_dictionary_indices_ignore_negative_physical_values() {
    let alloc = &Arena::new();
    let fields = [Field::new("key", Type::One(Scalar::Dict), true)];
    let column = Column::dict([Some(0), None], texts(alloc, &["a"]), alloc).unwrap();
    let batch = Batch::try_new(Vec::from_iter_in(fields.iter().cloned(), alloc), Vec::from_iter_in([column], alloc)).unwrap();
    let mut bytes = stream(&fields, &[], &[batch], alloc).unwrap();
    // The writer's Int table contains the vtable distance, padding, is_signed and bit_width.
    let index = [8u8, 0, 12, 0, 8, 0, 7, 0, 8, 0, 0, 0, 0, 0, 0, 0, 32, 0, 0, 0];
    let at = bytes.as_slice().windows(index.len()).position(|it| it == &index[..]).unwrap();
    bytes[at + 15] = 1;
    let end = bytes.len() - END.len();
    bytes[end - 4..end].copy_from_slice(&(-1i32).to_le_bytes());
    let read = read_stream(bytes.as_slice(), alloc).unwrap();
    let column = read.batches[0].column(0);
    assert_eq!(column.text(0), Some("a"));
    assert!(column.is_null(1));
    let Values::Dict { keys, .. } = column.buffer() else { panic!("expected dictionary") };
    assert_eq!(keys.as_slice(), &[0, 0]);
    bytes[end - 8..end - 4].copy_from_slice(&(-1i32).to_le_bytes());
    assert!(matches!(read_stream(bytes.as_slice(), alloc), Err(IpcError::Corrupt { .. })));
}

#[test]
fn dictionary_rehash_preserves_existing_keys_and_skips_nulls() {
    let alloc = &Arena::new();
    let fields = [Field::new("key", Type::One(Scalar::Dict), true)];
    let values = texts(alloc, &["a", "b", "c", "d", "e", "f", "g", "h", "i"]);
    let keys = (0u32..9).map(Some).chain([None, Some(0)]);
    let column = Column::dict(keys, values, alloc).unwrap();
    let batch = Batch::try_new(Vec::from_iter_in(fields.iter().cloned(), alloc), Vec::from_iter_in([column], alloc)).unwrap();
    let bytes = stream(&fields, &[], core::slice::from_ref(&batch), alloc).unwrap();
    let read = read_stream(bytes.as_slice(), alloc).unwrap();
    assert_rows(&read.batches[0], &batch);
}

#[test]
fn dictionary_buffers_end_with_the_writer_and_reader() {
    let counting = blaze_own::testing::Counting::new(blaze_own::testing::TestHeap);
    let alloc = &counting;
    {
        let fields = [Field::new("name", Type::One(Scalar::Dict), false)];
        let mut values = Texts::new_in(alloc);
        values.push("one");
        let column = Column::dict([Some(0)], values, alloc).unwrap();
        let batch = Batch::try_new(Vec::from_iter_in(fields.iter().cloned(), alloc), Vec::from_iter_in([column], alloc)).unwrap();
        let bytes = stream(&fields, &[], &[batch], alloc).unwrap();
        let live = counting.live();
        {
            let mut reader = StreamReader::new(alloc);
            let mut batches = Vec::new_in(alloc);
            reader.read(bytes.as_slice(), &mut batches).unwrap();
            assert!(reader.fields().is_none());
            assert_eq!(batches.len(), 1);
        }
        assert_eq!(counting.live(), live);
    }
    counting.check().unwrap();
}
