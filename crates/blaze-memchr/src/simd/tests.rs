use alloc::{format, vec, vec::Vec};

use blaze_int::Int;
use blaze_sim::{Broke, Config, Tape};

use super::{ByteMask, StructuralMask, scalar_oracle as oracle, swar};
use crate::simd as native;

fn same<T: Copy + PartialEq>(operation: &str, got: T, expected: T) -> Result<(), Broke> {
    if got == expected {
        Ok(())
    } else {
        Err(Broke::Oracle(format!("{operation} differs from scalar oracle")))
    }
}

fn parity<T: Copy + PartialEq>(
    operation: &str,
    expected: T,
    native: T,
    swar: T,
) -> Result<(), Broke> {
    if native != expected {
        return Err(Broke::Oracle(format!("native {operation} differs from scalar oracle")));
    }
    if swar != expected {
        return Err(Broke::Oracle(format!("SWAR {operation} differs from scalar oracle")));
    }
    Ok(())
}

fn newlines(scan: impl FnOnce(&mut dyn FnMut(usize))) -> Vec<usize> {
    let mut positions = Vec::new();
    scan(&mut |offset| positions.push(offset));
    positions
}

fn structural(scan: impl FnOnce(&mut dyn FnMut(usize, u8))) -> Vec<(usize, u8)> {
    let mut positions = Vec::new();
    scan(&mut |offset, byte| positions.push((offset, byte)));
    positions
}

fn scan_parity(
    bytes: &[u8],
    other: &[u8],
    [a, b, c, d]: [u8; 4],
    limit: usize,
) -> Result<(), Broke> {
    parity(
        "find_byte",
        oracle::find_byte(bytes, a),
        native::find_byte(bytes, a),
        swar::find_byte(bytes, a),
    )?;
    parity(
        "find_byte2",
        oracle::find_byte2(bytes, a, b),
        native::find_byte2(bytes, a, b),
        swar::find_byte2(bytes, a, b),
    )?;
    parity(
        "find_byte3",
        oracle::find_byte3(bytes, a, b, c),
        native::find_byte3(bytes, a, b, c),
        swar::find_byte3(bytes, a, b, c),
    )?;
    parity(
        "find_byte4",
        oracle::find_byte4(bytes, a, b, c, d),
        native::find_byte4(bytes, a, b, c, d),
        swar::find_byte4(bytes, a, b, c, d),
    )?;
    parity(
        "rfind_byte",
        oracle::rfind_byte(bytes, a),
        native::rfind_byte(bytes, a),
        swar::rfind_byte(bytes, a),
    )?;
    parity(
        "rfind_byte2",
        oracle::rfind_byte2(bytes, a, b),
        native::rfind_byte2(bytes, a, b),
        swar::rfind_byte2(bytes, a, b),
    )?;
    parity(
        "rfind_byte3",
        oracle::rfind_byte3(bytes, a, b, c),
        native::rfind_byte3(bytes, a, b, c),
        swar::rfind_byte3(bytes, a, b, c),
    )?;
    parity(
        "skip_ascii_whitespace",
        oracle::skip_ascii_whitespace(bytes),
        native::skip_ascii_whitespace(bytes),
        swar::skip_ascii_whitespace(bytes),
    )?;
    parity(
        "skip_json_whitespace",
        oracle::skip_json_whitespace(bytes),
        native::skip_json_whitespace(bytes),
        swar::skip_json_whitespace(bytes),
    )?;
    parity(
        "scan_ascii_ident_continue",
        oracle::scan_ascii_ident_continue(bytes),
        native::scan_ascii_ident_continue(bytes),
        swar::scan_ascii_ident_continue(bytes),
    )?;
    parity(
        "scan_ascii_digits_or_underscore",
        oracle::scan_ascii_digits_or_underscore(bytes),
        native::scan_ascii_digits_or_underscore(bytes),
        swar::scan_ascii_digits_or_underscore(bytes),
    )?;
    parity(
        "count_leading_byte",
        oracle::count_leading_byte(bytes, a, limit),
        native::count_leading_byte(bytes, a, limit),
        swar::count_leading_byte(bytes, a, limit),
    )?;
    parity(
        "count_byte",
        oracle::count_byte(bytes, a),
        native::count_byte(bytes, a),
        swar::count_byte(bytes, a),
    )?;
    parity(
        "count_newlines",
        oracle::count_newlines(bytes),
        native::count_newlines(bytes),
        swar::count_newlines(bytes),
    )?;
    parity(
        "find_string_or_escape",
        oracle::find_string_or_escape(bytes, a),
        native::find_string_or_escape(bytes, a),
        swar::find_string_or_escape(bytes, a),
    )?;
    parity(
        "find_json_string_special",
        oracle::find_json_string_special(bytes),
        native::find_json_string_special(bytes),
        swar::find_json_string_special(bytes),
    )?;
    parity(
        "scan_structural_mask",
        oracle::scan_structural_mask(bytes),
        native::scan_structural_mask(bytes),
        swar::scan_structural_mask(bytes),
    )?;
    parity(
        "is_all_ascii",
        oracle::is_all_ascii(bytes),
        native::is_all_ascii(bytes),
        swar::is_all_ascii(bytes),
    )?;
    parity(
        "common_prefix_len",
        oracle::common_prefix_len(bytes, other),
        native::common_prefix_len(bytes, other),
        swar::common_prefix_len(bytes, other),
    )?;
    parity(
        "common_suffix_len",
        oracle::common_suffix_len(bytes, other),
        native::common_suffix_len(bytes, other),
        swar::common_suffix_len(bytes, other),
    )?;

    let width = native::simd_width();
    let scalar = oracle::count_newlines_with_stats(bytes);
    let counted = native::count_newlines_with_stats(bytes);
    same("native counted newlines", counted.count, scalar.count)?;
    same("SWAR counted newlines", swar::count_newlines_with_stats(bytes), scalar)?;
    if native::is_hardware_simd_active() {
        same("native vector chunks", counted.stats.vector_chunks, bytes.len() / width)?;
        same("native tail bytes", counted.stats.tail_bytes, bytes.len() % width)?;
    } else {
        same("SWAR native stats", counted.stats, scalar.stats)?;
    }

    let lines = newlines(|f| oracle::for_each_newline(bytes, f));
    same("native newline callback", &newlines(|f| native::for_each_newline(bytes, f)), &lines)?;
    same("SWAR newline callback", &newlines(|f| swar::for_each_newline(bytes, f)), &lines)?;

    let positions = structural(|f| oracle::for_each_structural(bytes, f));
    same(
        "native structural callback",
        &structural(|f| native::for_each_structural(bytes, f)),
        &positions,
    )?;
    same(
        "SWAR structural callback",
        &structural(|f| swar::for_each_structural(bytes, f)),
        &positions,
    )
}

#[test]
fn scanners_match_at_every_alignment_and_length() {
    #[repr(align(64))]
    struct Aligned([u8; 64 + 513]);

    let mut source = Aligned([b'a'; 64 + 513]);
    let mut other = Aligned([b'a'; 64 + 513]);
    let pattern = b" \t\r\n\x0b\x0c{}\"'/\\\0\xff09_";
    for (offset, byte) in source.0.iter_mut().enumerate() {
        if offset % 67 < pattern.len() {
            *byte = pattern[offset % 67];
        }
    }
    other.0.copy_from_slice(&source.0);
    other.0[257] ^= 0x80;

    for alignment in 0..64 {
        for len in 0..=513 {
            let bytes = &source.0[alignment..alignment + len];
            let comparison = &other.0[alignment..alignment + len];
            scan_parity(bytes, comparison, [b'\n', b'{', 0x80, b'\\'], len / 2).unwrap_or_else(
                |failure| panic!("{failure:?} at alignment {alignment}, length {len}"),
            );
        }
    }
}

#[test]
fn scanners_continue_across_complete_matching_chunks() {
    let mut bytes = [b' '; 258];
    bytes[256] = 0x0b;
    bytes[257] = 0xff;
    assert_eq!(native::skip_ascii_whitespace(&bytes), 257);
    assert_eq!(native::skip_json_whitespace(&bytes), 256);
    scan_parity(&bytes, &bytes, [b' ', b'\t', b'\n', b'\r'], 129).expect("whitespace parity");

    bytes.fill(b'9');
    bytes[256] = b'_';
    bytes[257] = 0xff;
    assert_eq!(native::scan_ascii_ident_continue(&bytes), 257);
    assert_eq!(native::scan_ascii_digits_or_underscore(&bytes), 257);
    scan_parity(&bytes, &bytes, [b'9', b'_', b'8', b'7'], 129).expect("identifier parity");
}

pub(super) fn mask_parity(bytes: &[u8], got: ByteMask, predicate: impl Fn(u8) -> bool) {
    let expected =
        bytes.iter().enumerate().fold(0u32, |bits, (i, &b)| bits | (u32::from(predicate(b)) << i));
    assert_eq!(got.to_compact_u32(bytes.len()), expected);
    assert_eq!(got.is_empty(), expected == 0);
    assert_eq!(got.any(), expected != 0);
    assert_eq!(got.first_set(), bytes.iter().position(|&b| predicate(b)));
    assert_eq!(got.last_set(bytes.len()), bytes.iter().rposition(|&b| predicate(b)));
    assert_eq!(got.first_unset(bytes.len()), bytes.iter().position(|&b| !predicate(b)));
    assert_eq!(got.count_ones(), bytes.iter().filter(|&&b| predicate(b)).count());
    assert_eq!(got.all(bytes.len()), bytes.iter().all(|&b| predicate(b)));
    assert!(got.all(0));
    assert_eq!(got.first_unset(0), None);
    assert_eq!(got.last_set(0), None);

    let mut indices = Vec::new();
    got.for_each_set(100, |offset| indices.push(offset));
    assert!(
        indices
            .into_iter()
            .eq((100..100 + bytes.len()).filter(|&offset| predicate(bytes[offset - 100])))
    );
}

#[test]
fn mask_callbacks_never_wrap_offsets() {
    for mask in [native::ByteChunk::splat(0xff).to_mask(), swar::ByteChunk::splat(0xff).to_mask()] {
        let base = usize::MAX - 1;
        let mut visited = Vec::new();
        mask.for_each_set(base, |at| visited.push(at));
        assert_eq!(visited, [base, usize::MAX]);

        visited.clear();
        let result = mask.try_for_each_set(base, |at| {
            visited.push(at);
            Ok::<(), ()>(())
        });
        assert_eq!(result, Ok(()));
        assert_eq!(visited, [base, usize::MAX]);
    }
}

#[test]
fn newline_errors_stop_in_the_vector_and_the_tail() {
    let width = native::simd_width();
    let bytes = vec![b'\n'; width + 3];
    for stop in [width - 1, width, width + 1] {
        let mut visited = Vec::new();
        let result = native::try_for_each_newline(&bytes, |at| {
            visited.push(at);
            if at == stop { Err(at) } else { Ok(()) }
        });
        assert_eq!(result, Err(stop));
        assert!(visited.into_iter().eq(0..=stop));
    }
}

#[test]
fn chunk_and_mask_operations_preserve_lane_order() {
    let bytes = core::array::from_fn::<_, 287, _>(|offset| offset.truncate_to::<u8>());
    for start in 0..256 {
        let rest = &bytes[start..];
        native::chunk_parity(rest);
        swar::chunk_parity(rest);
    }
}

fn drawn_bytes(tape: &Tape, label: &'static str) -> Vec<u8> {
    let fragments: &[&[u8]] = &[
        b"ascii_long_name0123",
        b" \t\r\n",
        b"\x0b\x0c",
        b"\0",
        b"\\\"\\\\\\u0041",
        b"// comment\n/* /* nested */ */",
        b"let r#name = r###\"hello\"###;\n",
        "élève_β_🙂".as_bytes(),
    ];
    let mut bytes = Vec::new();
    let items = tape.index(65, label);
    for _ in 0..items {
        let index = tape.index(fragments.len() + 1, "fragment kind");
        if let Some(fragment) = fragments.get(index) {
            bytes.extend_from_slice(fragment);
        } else {
            bytes.push(tape.index(256, "arbitrary byte").truncate_to::<u8>());
        }
    }
    bytes
}

#[test]
fn scanner_differential() {
    blaze_sim::check(Config::cases(350), |tape| {
        let bytes = drawn_bytes(tape, "haystack fragments");
        let other = drawn_bytes(tape, "comparison fragments");
        let start = tape.index(bytes.len() + 1, "start offset");
        let needles = core::array::from_fn(|_| tape.index(256, "needle").truncate_to::<u8>());
        let limit = tape.index(bytes.len() + 1, "leading run limit");
        scan_parity(&bytes[start..], &other, needles, limit)
    });
}

#[derive(Clone, Copy, Debug)]
enum Plant {
    Clean,
    DropTailBytes,
    CorruptUtf8IdentStop,
}

fn plant_case(tape: &Tape, plant: Plant) -> Result<(), Broke> {
    let width = native::simd_width();
    let len = width * (1 + tape.index(4, "complete chunks")) + 1;
    let mut input = vec![b'a'; len];
    input[len - 1] = b'\n';
    let counted = match plant {
        Plant::DropTailBytes => &input[..len - len % width],
        Plant::Clean | Plant::CorruptUtf8IdentStop => &input,
    };
    same("newline tail", native::count_newlines(counted), oracle::count_newlines(&input))?;

    input.truncate(width);
    input.extend_from_slice("éZ".as_bytes());
    let stop = match plant {
        Plant::CorruptUtf8IdentStop => {
            input.iter().take_while(|byte| byte.is_ascii_alphanumeric() || **byte >= 0x80).count()
        }
        Plant::Clean | Plant::DropTailBytes => native::scan_ascii_ident_continue(&input),
    };
    same("UTF-8 identifier stop", stop, oracle::scan_ascii_ident_continue(&input))
}

#[test]
fn oracle_catches_planted_bugs() {
    blaze_sim::control(
        Config::cases(32),
        Plant::Clean,
        Plant::DropTailBytes,
        "newline tail",
        plant_case,
    );
    blaze_sim::control(
        Config::cases(32),
        Plant::Clean,
        Plant::CorruptUtf8IdentStop,
        "UTF-8 identifier stop",
        plant_case,
    );
}

#[test]
fn selected_backend_consumes_complete_vector_chunks() {
    let (name, width, hardware) =
        if cfg!(all(target_arch = "aarch64", target_feature = "neon", target_endian = "little")) {
            ("neon-16", 16, true)
        } else if cfg!(all(target_arch = "x86_64", target_feature = "avx2")) {
            ("avx2-32", 32, true)
        } else if cfg!(all(target_arch = "x86_64", target_feature = "sse2")) {
            ("sse2-16", 16, true)
        } else {
            ("swar-8", 8, false)
        };
    assert_eq!(native::simd_backend_name(), name);
    assert_eq!(native::simd_width(), width);
    assert_eq!(native::is_hardware_simd_active(), hardware);

    // Cross the NEON vertical accumulator's 255-chunk limit with all lanes set.
    let bytes = [b'\n'; 255 * 32 + 35];
    let counted = native::count_newlines_with_stats(&bytes);
    assert_eq!(counted.count, bytes.len());
    if hardware {
        assert!(counted.stats.vector_chunks > 0);
        assert_eq!(counted.stats.tail_bytes, bytes.len() % width);
    } else {
        assert_eq!(counted.stats.vector_chunks, 0);
        assert_eq!(counted.stats.tail_bytes, bytes.len());
    }
}

#[test]
fn structural_events_stop_after_lane_63() {
    let mut bytes = [b'.'; 66];
    bytes[63] = b'\n';
    bytes[64] = b'}';
    bytes[65] = b'\'';
    let masks = StructuralMask {
        braces: 0,
        quotes: 0,
        slashes: 0,
        backslashes: 0,
        newlines: 1 << 63,
        any: 1 << 63,
    };
    assert!(native::scan_structural_mask(&bytes) == masks);
    assert_eq!(
        structural(|f| native::for_each_structural(&bytes, f)),
        [(63, b'\n'), (64, b'}'), (65, b'\'')]
    );
}
