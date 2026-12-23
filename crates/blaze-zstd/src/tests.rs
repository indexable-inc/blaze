use core::ops::Deref;

use blaze_own::{Alloc, DropWith, Int, LinearGuard, Vec as OwnVec, cap, testing::heap, text::format};
use blaze_sim::{Broke, Config, Tape, check, control};

use crate::decode::decompress_in_inner;
use crate::{
    CompressOpts, Level, ZstdDecoder, ZstdDict, ZstdEncoder, ZstdError, ZstdLimits, compress_in,
    compress_with_dict_in, decompress_in, decompress_with_dict_in, frame_content_size,
};

const EMPTY_L3_CHECK_HEX: &[u8] = b"28b52ffd240001000099e9d851";
const SHORT_L3_CHECK_HEX: &[u8] =
    b"28b52ffd045889000068656c6c6f207a73746420776f726c6421a51c0cb6";
const RLE_4K_L3_CHECK_HEX: &[u8] = b"28b52ffd04584d00001041410100fbf70116c3582b6d";
const REPEAT_L1_CHECK_HEX: &[u8] = b"28b52ffd044875020082c4101a80c7190380514411b2b818bf8b133130c1e54fe394988395e809c441b9c0582efd3e4d7da3d576822b93fb25c2607180e01bad16a9a55ac65320d77790c3c051b321010048bd163f4401a167287d";
const REPEAT_L3_CHECK_HEX: &[u8] = b"28b52ffd045855020022440f17903b6300846734815aed253488991e1691229af3dc0c024064fc38b7ed9da7c8e285fe9085e7721aa82bccb9822f5871d9b1be966d6722064157c9500200eab504bf84b10905a167287d";
const REPEAT_L19_CHECK_HEX: &[u8] = b"28b52ffd04683d020022840e11907d90821ca4c389f57f2280a0ba1e0725a0a7d7b5aa793fbcd9713f3a7f9dc21f5ab6f83ca41f9ee12bda5671fdf926d5fc600a19e7d97b1e0200eab504bf84b10905a167287d";
const HUFF_PROSE_L3_CHECK_HEX: &[u8] = b"28b52ffd04583d060062cd2d24f052ac0340db7ed165d8635db77800552134675539ab2ae63322e82e8e4e914d046ca634918a9a32be56aa11d4f4994e23237cae316c3d04e4c3a383a342d9d09864605c5854504c482422201e1c1a18bea09080706050403020f0455a95b9eaf6ad464d48e5e4f0734bbee4c6a79e3bd86ef380cad675a33bcc9aecaf3f511921ca0124789bd7be919ca7aeea7687e57bb4327f6a76eab9c3acc917d8ed54b5e65db4af0ef725e8b9cda77ea7b92bbbc3c81bddc54a031007c330947b54088f4064522cc1a7b9";

const REPEAT_JSON_LINE: &[u8] =
    br#"{"id":1234,"name":"blaze-std","ok":true,"tags":["zstd","lz4","snappy"]}"#;
const PROSE_LINE: &[u8] = b"The quick brown fox jumps over the lazy dog. Pack my box with five dozen liquor jugs! Sphinx of black quartz, judge my vow. How vexingly quick daft zebras jump. 0123456789 ABCDEFGHIJKLMNOPQRSTUVWXYZ abcdefghijklmnopqrstuvwxyz\n";

fn repeat_bytes<'a>(
    chunk: &[u8],
    suffix: &[u8],
    times: usize,
    storage: Alloc<'a>,
) -> impl Deref<Target = cap::Vec<u8>> + 'a {
    with alloc = storage {
        let mut out = LinearGuard::new(
            cap::Vec::with_capacity(chunk.len().strict_add(suffix.len()).strict_mul(times)),
            move |v| v.drop_with(storage),
        );
        for _ in 0..times {
            out.extend_from_slice(chunk);
            out.extend_from_slice(suffix);
        }
        out
    }
}

#[test]
fn c_zstd_1_5_7_interop_vectors() {
    let h = heap();
    let alloc = h.alloc();

    // 1. empty_l3_check
    let empty_vec = blaze_hex::decode_in(EMPTY_L3_CHECK_HEX, alloc).expect("hex");
    assert_eq!(frame_content_size(empty_vec.as_slice()), Ok(Some(0)));
    let empty_out = decompress_in(empty_vec.as_slice(), ZstdLimits::SHIPPED, alloc).expect("empty");
    assert!(empty_out.is_empty());

    // 2. short_l3_check
    let short_vec = blaze_hex::decode_in(SHORT_L3_CHECK_HEX, alloc).expect("hex");
    assert_eq!(frame_content_size(short_vec.as_slice()), Ok(None));
    let short_out = decompress_in(short_vec.as_slice(), ZstdLimits::SHIPPED, alloc).expect("short");
    assert_eq!(short_out.as_slice(), b"hello zstd world!");

    // 3. rle_4k_l3_check
    let rle_vec = blaze_hex::decode_in(RLE_4K_L3_CHECK_HEX, alloc).expect("hex");
    let rle_out = decompress_in(rle_vec.as_slice(), ZstdLimits::SHIPPED, alloc).expect("rle4k");
    let expected_rle = repeat_bytes(b"A", b"", 4_096, alloc);
    assert_eq!(rle_out.as_slice(), expected_rle.as_slice());

    // 4, 5, 6. repeat_l1_check, repeat_l3_check, repeat_l19_check
    let expected_json = repeat_bytes(REPEAT_JSON_LINE, b"\n", 40, alloc);
    for hex_vec in [REPEAT_L1_CHECK_HEX, REPEAT_L3_CHECK_HEX, REPEAT_L19_CHECK_HEX] {
        let compressed = blaze_hex::decode_in(hex_vec, alloc).expect("hex");
        let decoded =
            decompress_in(compressed.as_slice(), ZstdLimits::SHIPPED, alloc).expect("repeat");
        assert_eq!(decoded.as_slice(), expected_json.as_slice());
    }

    // 7. huff_prose_l3_check
    let expected_prose = repeat_bytes(PROSE_LINE, b"", 20, alloc);
    let prose_vec = blaze_hex::decode_in(HUFF_PROSE_L3_CHECK_HEX, alloc).expect("hex");
    let prose_out = decompress_in(prose_vec.as_slice(), ZstdLimits::SHIPPED, alloc).expect("prose");
    assert_eq!(prose_out.as_slice(), expected_prose.as_slice());
}

#[test]
fn skippable_and_concatenated_frames() {
    let h = heap();
    let alloc = h.alloc();

    let checked = CompressOpts { level: Level::Default, checksum: true };
    let f1 = compress_in(b"first frame payload ", checked, alloc).expect("c1");
    let f2 = compress_in(b"second frame payload!", CompressOpts::FAST, alloc).expect("c2");

    let mut stream = LinearGuard::new(cap::Vec::new(), move |v| v.drop_with(alloc));
    with alloc = alloc {
        // Leading skippable frame (0x184D2A50, 5 payload bytes)
        stream.extend_from_slice(&0x184D_2A50u32.to_le_bytes());
        stream.extend_from_slice(&5u32.to_le_bytes());
        stream.extend_from_slice(b"META1");
        stream.extend_from_slice(f1.as_slice());
        // Interleaved skippable frame (0x184D2A5F, 3 payload bytes)
        stream.extend_from_slice(&0x184D_2A5Fu32.to_le_bytes());
        stream.extend_from_slice(&3u32.to_le_bytes());
        stream.extend_from_slice(b"XYZ");
        stream.extend_from_slice(f2.as_slice());
    }

    assert_eq!(frame_content_size(stream.as_slice()), Ok(Some(20)));
    let decoded = decompress_in(stream.as_slice(), ZstdLimits::SHIPPED, alloc).expect("concat");
    assert_eq!(decoded.as_slice(), b"first frame payload second frame payload!");

    with alloc = alloc { stream.extend_from_slice(f1.as_slice()); }
    let end = stream.len();
    with alloc = alloc { stream.extend_from_slice(b"junk"); }
    assert_eq!(decompress_in(stream.as_slice(), ZstdLimits::SHIPPED, alloc), Err(ZstdError::BadMagic));
    stream.truncate(end);
    *stream.last_mut().expect("final frame checksum") ^= 1;
    assert!(matches!(
        decompress_in(stream.as_slice(), ZstdLimits::SHIPPED, alloc),
        Err(ZstdError::ChecksumMismatch { .. })
    ));
    stream.truncate(end.strict_sub(1));
    assert_eq!(decompress_in(stream.as_slice(), ZstdLimits::SHIPPED, alloc), Err(ZstdError::Truncated));

    // Skippable-only stream yields empty output and Ok(Some(0)) content size.
    let mut skip_only = LinearGuard::new(cap::Vec::new(), move |v| v.drop_with(alloc));
    with alloc = alloc {
        skip_only.extend_from_slice(&0x184D_2A53u32.to_le_bytes());
        skip_only.extend_from_slice(&2u32.to_le_bytes());
        skip_only.extend_from_slice(b"hi");
    }
    assert_eq!(frame_content_size(skip_only.as_slice()), Ok(Some(0)));
    let empty = decompress_in(skip_only.as_slice(), ZstdLimits::SHIPPED, alloc).expect("skip");
    assert!(empty.is_empty());

    // Enforce most_frames limit.
    let tight_frames = ZstdLimits { most_frames: 2, ..ZstdLimits::SHIPPED };
    assert_eq!(
        decompress_in(stream.as_slice(), tight_frames, alloc),
        Err(ZstdError::TooManyFrames { limit: 2 })
    );
}

#[test]
fn compression_ratio_and_multiblock_round_trip() {
    let h = heap();
    let alloc = h.alloc();

    // Repetitive JSON: must compress to < 20% of original size.
    let rep_json = repeat_bytes(REPEAT_JSON_LINE, b"\n", 100, alloc);
    for opts in [CompressOpts::DEFAULT, CompressOpts::FAST] {
        let compressed = compress_in(rep_json.as_slice(), opts, alloc).expect("compress");
        assert!(
            compressed.len() < rep_json.len() / 5,
            "expected >5x compression: {} vs {}",
            compressed.len(),
            rep_json.len()
        );
        assert_eq!(
            frame_content_size(compressed.as_slice()),
            Ok(Some(u64::try_from(rep_json.len()).unwrap_or(0)))
        );
        let decoded = decompress_in(compressed.as_slice(), ZstdLimits::SHIPPED, alloc).expect("dec");
        assert_eq!(decoded.as_slice(), rep_json.as_slice());
    }

    // Constant run uses RLE block (tiny output).
    let rle_in = repeat_bytes(b"Z", b"", 65_536, alloc);
    let rle_comp = compress_in(rle_in.as_slice(), CompressOpts::DEFAULT, alloc).expect("rle");
    assert!(rle_comp.len() < 32, "expected tiny RLE frame, got {} bytes", rle_comp.len());
    let rle_dec = decompress_in(rle_comp.as_slice(), ZstdLimits::SHIPPED, alloc).expect("rle dec");
    assert_eq!(rle_dec.as_slice(), rle_in.as_slice());

    // Multi-block input (> 128 KiB) exercises windowed frame header and cross-block offsets.
    let big = repeat_bytes(PROSE_LINE, b"", 700, alloc);
    assert!(big.len() > 131_072);
    let big_comp = compress_in(big.as_slice(), CompressOpts::DEFAULT, alloc).expect("big comp");
    assert!(big_comp.len() < big.len() / 5);
    assert_eq!(
        frame_content_size(big_comp.as_slice()),
        Ok(Some(u64::try_from(big.len()).unwrap_or(0)))
    );
    let big_dec = decompress_in(big_comp.as_slice(), ZstdLimits::SHIPPED, alloc).expect("big dec");
    assert_eq!(big_dec.as_slice(), big.as_slice());

    // UTF-8 prose with bytes > 128 exercises FSE-compressed Huffman weight descriptions.
    let utf8_line = "§4.2.1 — Huffman weights with UTF-8 symbols: αβγδ, ≤ ≥ ≠, café résumé naïve!\n".as_bytes();
    let utf8_payload = repeat_bytes(utf8_line, b"varied_token_0123456789 ", 64, alloc);
    for opts in [CompressOpts::DEFAULT, CompressOpts::FAST] {
        let comp = compress_in(utf8_payload.as_slice(), opts, alloc).expect("utf8 comp");
        assert!(comp.len() < utf8_payload.len() / 2);
        let dec = decompress_in(comp.as_slice(), ZstdLimits::SHIPPED, alloc).expect("utf8 dec");
        assert_eq!(dec.as_slice(), utf8_payload.as_slice());
    }

    // Reusable ZstdEncoder / ZstdDecoder across multiple frames & levels (Treeless + custom FSE).
    let mut enc = ZstdEncoder::try_new_in(alloc).expect("enc");
    let mut dec = ZstdDecoder::new_in(alloc);
    let mut comp_buf = OwnVec::new_in(alloc);
    let mut dec_buf = OwnVec::new_in(alloc);
    for (payload, opts) in [
        (big.as_slice(), CompressOpts::DEFAULT),
        (big.as_slice(), CompressOpts::FAST),
        (utf8_payload.as_slice(), CompressOpts::DEFAULT),
        (rep_json.as_slice(), CompressOpts::FAST),
    ] {
        comp_buf.clear();
        dec_buf.clear();
        enc.compress_into(payload, opts, &mut comp_buf).expect("reuse enc");
        dec.decompress_into(comp_buf.as_slice(), ZstdLimits::SHIPPED, &mut dec_buf)
            .expect("reuse dec");
        assert_eq!(dec_buf.as_slice(), payload);
    }
}

#[test]
fn window_descriptor_and_biased_size_boundaries() -> Result<(), ZstdError> {
    let alloc = heap().alloc();
    let limits = ZstdLimits { most_window_bytes: 1023, ..ZstdLimits::SHIPPED };
    for (wd, window_bytes) in [(0, 1024u64), (7, 1920), (8, 2048), (255, 15u64 << 38)] {
        let frame = [0x28, 0xb5, 0x2f, 0xfd, 0, wd, 1, 0, 0];
        assert_eq!(decompress_in(&frame, limits, alloc),
            Err(ZstdError::WindowTooLarge { window_bytes, limit: 1023 }));
    }
    for size in [255usize, 256, 65_791, 65_792] {
        let data = [0u8; 65_792];
        let input = data.get(..size).ok_or(ZstdError::Truncated)?;
        let frame = compress_in(input, CompressOpts::FAST, alloc)?;
        assert_eq!(frame_content_size(frame.as_slice()), Ok(Some(size.widen_to::<u64>())));
    }
    Ok(())
}

#[test]
fn bomb_limits_and_header_refusals() {
    let h = heap();
    let alloc = h.alloc();

    // Checksum mismatch refusal.
    let mut bad_cksum = blaze_hex::decode_in(SHORT_L3_CHECK_HEX, alloc).expect("hex");
    if let Some(last) = bad_cksum.as_mut_slice().last_mut() {
        *last ^= 0x01;
    }
    assert!(matches!(
        decompress_in(bad_cksum.as_slice(), ZstdLimits::SHIPPED, alloc),
        Err(ZstdError::ChecksumMismatch { .. })
    ));

    // Bomb limit: most_output_bytes on 4 KiB RLE vector.
    let rle_vec = blaze_hex::decode_in(RLE_4K_L3_CHECK_HEX, alloc).expect("hex");
    let small_out = ZstdLimits { most_output_bytes: 1_024, ..ZstdLimits::SHIPPED };
    assert_eq!(
        decompress_in(rle_vec.as_slice(), small_out, alloc),
        Err(ZstdError::OutputTooLarge { limit: 1_024 })
    );

    // Bomb limit: most_window_bytes (rle_vec declares a 2 MiB window).
    let small_win = ZstdLimits { most_window_bytes: 64 * 1024, ..ZstdLimits::SHIPPED };
    assert!(matches!(
        decompress_in(rle_vec.as_slice(), small_win, alloc),
        Err(ZstdError::WindowTooLarge { limit: 65_536, .. })
    ));

    // Bad magic & truncated.
    assert_eq!(
        decompress_in(b"not zstd", ZstdLimits::SHIPPED, alloc),
        Err(ZstdError::BadMagic)
    );
    assert_eq!(decompress_in(b"", ZstdLimits::SHIPPED, alloc), Err(ZstdError::Truncated));

    // Reserved bit set in FHD (bit 3 = 0x08).
    let reserved_frame = [0x28u8, 0xB5, 0x2F, 0xFD, 0x08, 0x00];
    assert_eq!(
        decompress_in(&reserved_frame, ZstdLimits::SHIPPED, alloc),
        Err(ZstdError::ReservedBitSet)
    );

    // Unsupported dictionary id (dict_id_flag = 1, dict_id = 42).
    let dict_frame = [0x28u8, 0xB5, 0x2F, 0xFD, 0x21, 42, 0x00];
    assert_eq!(
        decompress_in(&dict_frame, ZstdLimits::SHIPPED, alloc),
        Err(ZstdError::UnsupportedDictionary { dict_id: 42 })
    );
}

#[test]
fn four_huffman_streams_require_six_literals() {
    let mut table = crate::huffman::HuffTable::new_empty();
    assert_eq!(table.decode_description(&[128, 0x10]), Ok(2));
    // Two one-bit codes. Four individually valid streams can still be too short.
    assert_eq!(
        table.decode_4_streams_into_slice(&[1, 0, 1, 0, 1, 0, 2, 2, 2, 2], &mut [0u8; 4]),
        Err(ZstdError::CorruptHuffman)
    );
    // At six literals the fourth stream holds just its end marker.
    let mut dst = [1u8; 6];
    assert_eq!(table.decode_4_streams_into_slice(&[1, 0, 1, 0, 1, 0, 4, 4, 4, 1], &mut dst), Ok(()));
    assert_eq!(dst, [0; 6]);
}

#[test]
fn truncated_or_oversized_sequence_tables_are_refused() {
    let h = heap();
    let alloc = h.alloc();
    // A single raw literal followed by one sequence. Each table is RLE.
    for [ll, of, ml] in [[36, 0, 0], [1, 32, 0], [1, 0, 53]] {
        let frame = [
            0x28, 0xb5, 0x2f, 0xfd, 0, 0, 0x45, 0, 0, 8, b'x', 1, 0x54, ll, of, ml, 1,
        ];
        assert_eq!(decompress_in(&frame, ZstdLimits::SHIPPED, alloc), Err(ZstdError::CorruptFse));
    }
    // The LL distribution ends before the first probability is complete.
    let short = [0x28, 0xb5, 0x2f, 0xfd, 0, 0, 0x2d, 0, 0, 8, b'x', 1, 0x80, 0];
    assert_eq!(decompress_in(&short, ZstdLimits::SHIPPED, alloc), Err(ZstdError::CorruptFse));
}

#[test]
fn dictionary_frames_share_limits_and_verify_empty_checksum() {
    let h = heap();
    let alloc = h.alloc();
    let mut decoder = ZstdDecoder::new_in(alloc);
    let mut out = OwnVec::new_in(alloc);
    out.extend_from_slice(b"prefix");
    // No content size. With zero literals the first repeat code selects offset four.
    let frame = [0x28, 0xb5, 0x2f, 0xfd, 0, 0, 0x3d, 0, 0, 0, 1, 0x54, 0, 0, 0, 1];
    let empty = blaze_hex::decode_in(EMPTY_L3_CHECK_HEX, alloc).expect("hex");
    let mut stream = OwnVec::new_in(alloc);
    stream.extend_from_slice(&frame);
    stream.extend_from_slice(&frame);
    stream.extend_from_slice(empty.as_slice());
    let exact = ZstdLimits { most_output_bytes: 6, most_window_bytes: 1024, most_frames: 3 };
    let tight = ZstdLimits { most_output_bytes: 5, ..exact };
    assert_eq!(
        decoder.decompress_with_dict_into(stream.as_slice(), b"abcd", tight, &mut out),
        Err(ZstdError::OutputTooLarge { limit: 5 })
    );
    let small = ZstdLimits { most_window_bytes: 1023, ..exact };
    assert_eq!(
        decoder.decompress_with_dict_into(stream.as_slice(), b"abcd", small, &mut out),
        Err(ZstdError::WindowTooLarge { window_bytes: 1024, limit: 1023 })
    );
    assert_eq!(out.as_slice(), b"prefix");
    decoder.decompress_with_dict_into(stream.as_slice(), b"abcd", exact, &mut out).expect("exact");
    assert_eq!(out.as_slice(), b"prefixabcabc");
    *stream.as_mut_slice().last_mut().expect("checksum") ^= 1;
    assert_eq!(
        decoder.decompress_with_dict_into(stream.as_slice(), b"abcd", exact, &mut out),
        Err(ZstdError::ChecksumMismatch { expected: 0x50d8_e999, actual: 0x51d8_e999 })
    );
    stream.truncate(stream.len().strict_sub(1));
    assert_eq!(
        decoder.decompress_with_dict_into(stream.as_slice(), b"abcd", exact, &mut out),
        Err(ZstdError::Truncated)
    );
    assert_eq!(out.as_slice(), b"prefixabcabc");
}

#[test]
fn huffman_requires_weight_one_symbols() {
    let mut table = crate::huffman::HuffTable::new_empty();
    assert_eq!(table.decode_description(&[128, 0x20]), Err(ZstdError::CorruptHuffman));
}

#[test]
fn fse_compressed_mode_requires_multiple_symbols() {
    let mut table = crate::fse::FseDecTable::new_empty();
    // Accuracy log 5, symbol 0 occupies all 32 states.
    assert_eq!(table.decode_header_and_build(&[0xf0, 0x03], 35, 9), Err(ZstdError::CorruptFse));
}

#[test]
fn dictionary_offsets_expire_after_the_frame_window() {
    let h = heap();
    let alloc = h.alloc();
    let dict = [b'd'; 2048];
    // A 1024-byte RLE block fills the window. The last block uses RLE sequence
    // codes for a three-byte match at offset (1 << 11) + 3 - 3 = 2048.
    let exact = [
        0x28, 0xb5, 0x2f, 0xfd, 0, 0, 0x02, 0x20, 0, b'x',
        0x45, 0, 0, 0, 1, 0x54, 0, 11, 0, 3, 8,
    ];
    let out = decompress_with_dict_in(&exact, &dict, ZstdLimits::SHIPPED, alloc)
        .expect("dictionary at window boundary");
    assert_eq!(out.as_slice().get(1024..), Some(&b"ddd"[..]));

    // One literal before the match puts its start beyond the window.
    let beyond = [
        0x28, 0xb5, 0x2f, 0xfd, 0, 0, 0x02, 0x20, 0, b'x',
        0x4d, 0, 0, 8, b'y', 1, 0x54, 1, 11, 0, 3, 8,
    ];
    assert!(matches!(
        decompress_with_dict_in(&beyond, &dict, ZstdLimits::SHIPPED, alloc),
        Err(ZstdError::BadOffset { offset: 2048, .. })
    ));
}

#[test]
fn block_sizes_respect_the_frame_window() {
    let h = heap();
    let alloc = h.alloc();
    // No content size, 1024-byte window, final block of size 1025.
    for header in [0x09u8, 0x0b, 0x0d] {
        let frame = [0x28, 0xb5, 0x2f, 0xfd, 0, 0, header, 0x20, 0];
        assert_eq!(
            decompress_in(&frame, ZstdLimits::SHIPPED, alloc),
            Err(ZstdError::BlockTooLarge { size: 1025 })
        );
    }

    // Four compressed bytes: RLE literals and zero sequences.
    for (sizes, expected) in [(0x05u8, 1024usize), (0x15, 1025)] {
        let frame = [0x28, 0xb5, 0x2f, 0xfd, 0, 0, 0x25, 0, 0, sizes, 0x40, b'x', 0];
        let result = decompress_in(&frame, ZstdLimits::SHIPPED, alloc);
        if expected == 1024 {
            assert_eq!(result.expect("exact window").as_slice(), &[b'x'; 1024]);
        } else {
            assert!(result.is_err());
        }
    }
}

#[test]
fn frame_header_alone_does_not_reserve_output() {
    let h = heap();
    let alloc = h.alloc();
    let mut decoder = ZstdDecoder::new_in(alloc);
    let mut out = OwnVec::new_in(alloc);
    let before = out.capacity();
    // Single segment, 8 MiB content size, missing the first block header.
    let frame = [0x28, 0xb5, 0x2f, 0xfd, 0xa0, 0, 0, 0x80, 0];
    assert_eq!(
        decoder.decompress_into(&frame, ZstdLimits::SHIPPED, &mut out),
        Err(ZstdError::Truncated)
    );
    assert_eq!(out.capacity(), before);
}

#[test]
fn declared_size_limits_writes_even_with_a_larger_window() {
    let h = heap();
    let alloc = h.alloc();
    let mut decoder = ZstdDecoder::new_in(alloc);
    let mut out = OwnVec::new_in(alloc);
    out.extend_from_slice(b"prefix");
    // Window 1024, content size 256, RLE block of 257 bytes.
    let frame = [0x28, 0xb5, 0x2f, 0xfd, 0x40, 0, 0, 0, 0x0b, 8, 0, b'x'];
    assert!(decoder.decompress_into(&frame, ZstdLimits::SHIPPED, &mut out).is_err());
    assert_eq!(out.as_slice(), b"prefix");
}

#[test]
fn sequence_budget_includes_literals_and_minimum_match() {
    let h = heap();
    let alloc = h.alloc();
    // One literal, one sequence with RLE codes LL=1, OF=0 (repeat 1), ML=0 (length 3).
    let frame = [
        0x28, 0xb5, 0x2f, 0xfd, 0, 0, 0x45, 0, 0, 8, b'x', 1, 0x54, 1, 0, 0, 1,
    ];
    let tight = ZstdLimits { most_output_bytes: 3, ..ZstdLimits::SHIPPED };
    assert_eq!(decompress_in(&frame, tight, alloc), Err(ZstdError::OutputTooLarge { limit: 3 }));
    let exact = ZstdLimits { most_output_bytes: 4, ..tight };
    assert_eq!(decompress_in(&frame, exact, alloc).expect("exact budget").as_slice(), b"xxxx");

    // The RLE codes consume no bits. Only the end marker may remain.
    for last in [0, 3] {
        let mut invalid = frame;
        *invalid.last_mut().expect("sequence bitstream") = last;
        assert_eq!(decompress_in(&invalid, exact, alloc), Err(ZstdError::CorruptSequences));
    }
}

fn draw_payload<'a>(
    tape: &Tape,
    min_len: usize,
    max_len: usize,
    storage: Alloc<'a>,
) -> impl Deref<Target = cap::Vec<u8>> + 'a {
    let len = tape.int_in(min_len..=max_len, "len");
    let mode = tape.int_in(0u8..=4, "mode");
    let mut data = LinearGuard::new(
        with alloc = storage { cap::Vec::with_capacity(len) },
        move |v| v.drop_with(storage),
    );
    with alloc = storage {
        match mode {
            0 => {
                // Pure random bytes
                for _ in 0..len {
                    data.push(tape.int_in(0u8..=255, "b"));
                }
            }
            1 => {
                // Constant run (triggers RLE block)
                let fill = tape.int_in(0u8..=255, "fill");
                for _ in 0..len {
                    data.push(fill);
                }
            }
            2 => {
                // Short periodic pattern (triggers overlapping RLE matches)
                let period = tape.int_in(1usize..=12, "period");
                let mut pat = [0u8; 12];
                for slot in pat.iter_mut().take(period) {
                    *slot = tape.int_in(0u8..=255, "p");
                }
                for i in 0..len {
                    data.push(pat.get(i % period).copied().unwrap_or(0));
                }
            }
            3 => {
                // Structured repetitive chunks with small mutations (triggers repeat offsets + literals)
                let chunk_len = tape.int_in(8usize..=32, "chunk");
                let mut base = [0u8; 32];
                for slot in base.iter_mut().take(chunk_len) {
                    *slot = tape.int_in(b'a'..=b'z', "c");
                }
                for i in 0..len {
                    let b = if i % 29 == 0 {
                        tape.int_in(b'0'..=b'9', "mut")
                    } else {
                        base.get(i % chunk_len).copied().unwrap_or(b'x')
                    };
                    data.push(b);
                }
            }
            _ => {
                // Mixed incompressible + repetitive segments
                let mut pos = 0usize;
                while pos < len {
                    let seg = tape.int_in(1usize..=48, "seg").min(len - pos);
                    if tape.coin("rep_seg") {
                        let b = tape.int_in(0u8..=255, "rb");
                        for _ in 0..seg {
                            data.push(b);
                        }
                    } else {
                        for k in 0..seg {
                            let v = u8::try_from(pos.strict_add(k.strict_mul(37)) % 251).unwrap_or(0);
                            data.push(v);
                        }
                    }
                    pos = pos.strict_add(seg);
                }
            }
        }
    }
    data
}

/// The invariant: RFC 8878 Zstandard compression and decompression round-trip across arbitrary inputs and hostile bytes never panic.
#[test]
fn property_zstd_round_trip_and_hostile_bytes_never_panic() {
    let h = heap();
    check(Config::cases(160), |tape| {
        let alloc = h.alloc();
        let data = draw_payload(tape, 0, 2_048, alloc);
        let level = if tape.coin("fast") { Level::Fast } else { Level::Default };
        let checksum = tape.coin("checksum");
        let opts = CompressOpts { level, checksum };

        let compressed = compress_in(data.as_slice(), opts, alloc).map_err(|e| {
            Broke::oracle(format(alloc, format_args!("compress_in failed: {e}")))
        })?;
        let expected_fcs = u64::try_from(data.len()).unwrap_or(0);
        let actual = frame_content_size(compressed.as_slice());
        if actual != Ok(Some(expected_fcs)) {
            return Err(Broke::oracle(format(
                alloc,
                format_args!("frame_content_size mismatch: {actual:?}"),
            )));
        }
        let decoded =
            decompress_in(compressed.as_slice(), ZstdLimits::SHIPPED, alloc).map_err(|e| {
                Broke::oracle(format(alloc, format_args!("decompress_in failed: {e}")))
            })?;
        if decoded.as_slice() != data.as_slice() {
            return Err(Broke::Oracle("round-trip payload mismatch".into()));
        }

        // Hostile mutated bytes must never panic (only return Ok or typed Err).
        let mut hostile = LinearGuard::new(
            with alloc = alloc { cap::Vec::from_slice(compressed.as_slice()) },
            move |v| v.drop_with(alloc),
        );
        let muts = tape.int_in(1usize..=8usize, "mutations");
        for _ in 0..muts {
            if !hostile.is_empty() {
                let pos = tape.index(hostile.len(), "mut_pos");
                let xor = tape.int_in(1u8..=255u8, "mut_xor");
                if let Some(slot) = hostile.get_mut(pos) {
                    *slot ^= xor;
                }
            }
        }
        let tiny_limits = ZstdLimits {
            most_output_bytes: 8_192,
            most_window_bytes: 8_192,
            most_frames: 8,
        };
        let header = frame_content_size(hostile.as_slice());
        if let Ok(output) = decompress_in(hostile.as_slice(), tiny_limits, alloc) {
            let first = header.map_err(|e| {
                Broke::oracle(format(alloc, format_args!("decoded frame has invalid header: {e}")))
            })?;
            // Later concatenated frames can add output beyond the first declared size.
            if let Some(size) = first {
                if !matches!(usize::try_from(size), Ok(n) if n <= output.len()) {
                    return Err(Broke::Oracle("first frame exceeds decoded output".into()));
                }
            }
        }

        Ok(())
    });
}

#[test]
fn the_oracle_catches_skipped_checksum() {
    let h = heap();
    control(Config::cases(128), false, true, "", |tape, plant| {
        let alloc = h.alloc();
        let data = draw_payload(tape, 1, 512, alloc);
        let opts = CompressOpts { level: Level::Default, checksum: true };
        let mut corrupted = compress_in(data.as_slice(), opts, alloc).map_err(|e| {
            Broke::oracle(format(alloc, format_args!("compress_in failed: {e}")))
        })?;

        // Flip a bit in the trailing 4-byte XXH64 content checksum.
        let tail_offset = tape.int_in(1usize..=4usize, "cksum_byte");
        let xor = tape.int_in(1u8..=255u8, "cksum_xor");
        let idx = corrupted.len().saturating_sub(tail_offset);
        if let Some(slot) = corrupted.get_mut(idx) {
            *slot ^= xor;
        }

        match decompress_in_inner(corrupted.as_slice(), ZstdLimits::SHIPPED, alloc, plant) {
            Err(ZstdError::ChecksumMismatch { .. }) => Ok(()),
            Ok(_) => Err(Broke::Oracle(
                "corrupted content checksum was accepted without ChecksumMismatch".into(),
            )),
            Err(other) => Err(Broke::oracle(format(
                alloc,
                format_args!("expected ChecksumMismatch, got {other}"),
            ))),
        }
    });
}

#[test]
fn raw_content_dictionary_round_trips_and_improves_small_rust_files() {
    let h = heap();
    let alloc = h.alloc();
    let dict_bytes = concat!(
        "//! Standard library module.\n#![no_std]\nuse core::fmt;\nuse core::mem;\n",
        "use core::ptr;\nuse core::slice;\nuse core::marker::PhantomData;\n",
        "#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]\n",
        "#[inline]\n#[must_use]\npub const fn new() -> Self { Self }\n",
        "impl<T> Default for Option<T> { fn default() -> Self { None } }\n",
        "pub fn from_raw_parts<'a, T>(data: *const T, len: usize) -> &'a [T]\n",
        "Result<Self, Error>\nOk(Self)\nErr(Error)\n",
    )
    .as_bytes();
    let sample = concat!(
        "//! Standard library module.\n#![no_std]\nuse core::fmt;\nuse core::ptr;\n",
        "#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]\n",
        "pub struct Foo<T>(core::marker::PhantomData<T>);\n",
        "impl<T> Foo<T> { #[inline] #[must_use] pub const fn new() -> Self { Self(core::marker::PhantomData) } }\n",
    )
    .as_bytes();

    let dict = ZstdDict::try_new_in(dict_bytes, alloc).expect("dict builds");
    let other = ZstdDict::try_new_in(sample, alloc).expect("alternate dictionary");
    let mut enc = ZstdEncoder::try_new_in(alloc).expect("encoder builds");
    let mut dec = ZstdDecoder::new_in(alloc);

    for level in [Level::Fast, Level::Default] {
        let opts = CompressOpts { level, checksum: true };
        let plain = enc.compress(sample, opts).expect("plain compress");
        let plain_d = dec.decompress(plain.as_slice(), ZstdLimits::SHIPPED).expect("plain decode");
        assert_eq!(plain_d.as_slice(), sample);
        let with_dict = enc.compress_with_dict(sample, &dict, opts).expect("dict compress");
        enc.compress_with_dict(sample, &other, opts).expect("switch dictionary");
        let again = enc.compress_with_dict(sample, &dict, opts).expect("restore dictionary");
        assert_eq!(again.as_slice(), with_dict.as_slice());
        assert!(
            with_dict.len() < plain.len(),
            "{level:?}: dict compressed {} bytes should beat plain {} bytes",
            with_dict.len(),
            plain.len()
        );
        let decoded = dec
            .decompress_with_dict(with_dict.as_slice(), dict.bytes(), ZstdLimits::SHIPPED)
            .expect("dict decompress");
        assert_eq!(decoded.as_slice(), sample, "{level:?}: round-trip mismatch");

        // Reusing the same decoder across multiple frames with the same dict must stay exact.
        let sample2 = b"use core::slice;\n#[inline]\n#[must_use]\npub fn len(s: &[u8]) -> usize { s.len() }\n";
        let with_dict2 = compress_with_dict_in(sample2, &dict, opts, alloc).expect("dict compress 2");
        let mut out2 = OwnVec::new_in(alloc);
        out2.extend_from_slice(b"prefix");
        let prefix = out2.len();
        dec.decompress_with_dict_into(with_dict2.as_slice(), dict.bytes(), ZstdLimits::SHIPPED, &mut out2)
            .expect("dict decompress 2");
        assert_eq!(out2.as_slice().get(..prefix), Some(b"prefix".as_slice()));
        assert_eq!(
            out2.as_slice().get(prefix..),
            Some(sample2.as_slice()),
            "{level:?}: second frame round-trip mismatch",
        );

        // Wrong dictionary must fail checksum (or offset) verification!
        let wrong_dict = b"zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz";
        let bad = decompress_with_dict_in(with_dict.as_slice(), wrong_dict, ZstdLimits::SHIPPED, alloc);
        assert!(bad.is_err(), "{level:?}: wrong dictionary must not match checksum");
        let bad_append = dec.decompress_with_dict_into(
            with_dict.as_slice(),
            wrong_dict,
            ZstdLimits::SHIPPED,
            &mut out2,
        );
        assert!(bad_append.is_err());
        assert_eq!(out2.as_slice().get(..prefix), Some(b"prefix".as_slice()));
        assert_eq!(out2.as_slice().get(prefix..), Some(sample2.as_slice()));
    }

    // Empty input and multi-block (> 128 KiB) input with dictionary.
    let empty_c = enc.compress_with_dict(b"", &dict, CompressOpts::DEFAULT).expect("empty");
    assert_eq!(
        dec.decompress_with_dict(empty_c.as_slice(), dict.bytes(), ZstdLimits::SHIPPED)
            .expect("empty dec")
            .as_slice(),
        b""
    );
    let big = repeat_bytes(sample, b"\n", 600, alloc);
    assert!(big.len() > 150_000);
    let big_c = enc.compress_with_dict(big.as_slice(), &dict, CompressOpts::DEFAULT).expect("big");
    let big_d = dec
        .decompress_with_dict(big_c.as_slice(), dict.bytes(), ZstdLimits::SHIPPED)
        .expect("big dec");
    assert_eq!(big_d.as_slice(), big.as_slice());
}
