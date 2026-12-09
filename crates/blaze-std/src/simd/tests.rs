use blaze_sim::{Broke, Config, Tape};

use crate::simd::{
    count_newlines_with_stats, find_byte4, find_json_string_special, for_each_newline,
    is_all_ascii, is_hardware_simd_active, scalar_oracle, scan_ascii_ident_continue,
    simd_backend_name, simd_width, skip_ascii_whitespace, skip_json_whitespace,
};

const TOKENS: &[&[u8]] = &[
    b"x_9",
    b" \t\r\n",
    b"\x0b\x0c",
    b"let ",
    b"r###\"",
    b"\\n",
    b"//",
    b"/* */",
    b"{}",
    "é中🦀".as_bytes(),
    b"\0",
];

#[derive(Clone, Copy, Debug)]
enum Plant {
    Clean,
    DropTailBytes,
    CorruptUtf8IdentStop,
}

fn scan_case(tape: &Tape, plant: Plant) -> Result<(), Broke> {
    let width = simd_width();
    let chunks = tape.int_in(1..=16usize, "complete chunks");
    let mut tail_case = vec![b'x'; chunks * width];
    tail_case.push(b'\n');
    let count_input = match plant {
        Plant::DropTailBytes => &tail_case[..chunks * width],
        _ => &tail_case[..],
    };
    if count_newlines_with_stats(count_input).count != scalar_oracle::count_newlines(&tail_case) {
        return Err(Broke::Oracle("newline count includes the tail".into()));
    }

    let mut ident_case = vec![b'x'; chunks * width];
    ident_case.extend_from_slice("é_1".as_bytes());
    let ident_len = match plant {
        Plant::CorruptUtf8IdentStop => {
            let mut corrupted = ident_case.clone();
            for byte in &mut corrupted {
                if *byte >= 0x80 {
                    *byte = b'x';
                }
            }
            scan_ascii_ident_continue(&corrupted)
        }
        _ => scan_ascii_ident_continue(&ident_case),
    };
    if ident_len != scalar_oracle::scan_ascii_ident_continue(&ident_case) {
        return Err(Broke::Oracle("ASCII identifier stops at UTF-8".into()));
    }

    let atoms = tape.vec(0..=96, "source fragments", |tape| {
        TOKENS[tape.index(TOKENS.len(), "source fragment")]
    });
    let offset = tape.index(64, "byte alignment");
    let mut input = vec![0; offset];
    for atom in atoms {
        input.extend_from_slice(atom);
    }
    let bytes = &input[offset..];
    let mut newlines = Vec::new();
    let mut reference = Vec::new();
    for_each_newline(bytes, |at| newlines.push(at));
    scalar_oracle::for_each_newline(bytes, |at| reference.push(at));
    if newlines != reference || count_newlines_with_stats(bytes).count != reference.len() {
        return Err(Broke::Oracle("newline offsets and count equal the scalar scan".into()));
    }
    if find_byte4(bytes, b'{', b'}', b'\n', b'\\')
        != scalar_oracle::find_byte4(bytes, b'{', b'}', b'\n', b'\\')
        || find_json_string_special(bytes) != scalar_oracle::find_json_string_special(bytes)
        || scan_ascii_ident_continue(bytes) != scalar_oracle::scan_ascii_ident_continue(bytes)
        || skip_ascii_whitespace(bytes) != scalar_oracle::skip_ascii_whitespace(bytes)
        || skip_json_whitespace(bytes) != scalar_oracle::skip_json_whitespace(bytes)
        || is_all_ascii(bytes) != scalar_oracle::is_all_ascii(bytes)
    {
        return Err(Broke::Oracle("byte scans equal the scalar oracle".into()));
    }
    Ok(())
}

#[test]
fn scanners_match_the_scalar_oracle_through_bstd() {
    blaze_sim::check(Config::cases(256), |tape| scan_case(tape, Plant::Clean));
}

#[test]
fn the_bstd_scan_oracle_catches_both_plants() {
    blaze_sim::control(
        Config::cases(128),
        Plant::Clean,
        Plant::DropTailBytes,
        "newline count includes the tail",
        scan_case,
    );
    blaze_sim::control(
        Config::cases(128),
        Plant::Clean,
        Plant::CorruptUtf8IdentStop,
        "ASCII identifier stops at UTF-8",
        scan_case,
    );
}

#[test]
fn newline_count_enters_the_target_backend_through_bstd() {
    let neon =
        cfg!(all(target_arch = "aarch64", target_feature = "neon", target_endian = "little"));
    let avx2 = cfg!(all(target_arch = "x86_64", target_feature = "avx2"));
    let sse2 = cfg!(all(target_arch = "x86_64", target_feature = "sse2"));
    let (backend, width) = if neon {
        ("neon-16", 16)
    } else if avx2 {
        ("avx2-32", 32)
    } else if sse2 {
        ("sse2-16", 16)
    } else {
        ("swar-8", 8)
    };
    assert_eq!(simd_backend_name(), backend);
    assert_eq!(simd_width(), width);
    assert_eq!(is_hardware_simd_active(), neon || avx2 || sse2);

    let bytes = vec![b'\n'; width * 3 + 1];
    let counted = count_newlines_with_stats(&bytes);
    assert_eq!(counted.count, bytes.len());
    if is_hardware_simd_active() {
        assert_eq!(counted.stats.vector_chunks, 3);
        assert_eq!(counted.stats.tail_bytes, 1);
    } else {
        assert_eq!(counted.stats.vector_chunks, 0);
        assert_eq!(counted.stats.tail_bytes, bytes.len());
    }
}
