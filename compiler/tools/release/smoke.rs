use blaze_memchr::{memchr, memrchr};
use blaze_miniz::deflate::compress_to_vec;
use blaze_miniz::inflate::{decompress_to_vec_zlib, TINFLStatus};

fn main() {
    let mut data = vec![b'a'; 8195];
    data[65] = 255;
    data[8194] = 255;
    let unaligned = &data[1..];
    assert_eq!(memchr(255, unaligned), Some(64));
    assert_eq!(memrchr(255, unaligned), Some(8193));
    assert_eq!(memchr(0, unaligned), None);

    let compressed = compress_to_vec(&data, 6);
    assert!(compressed.len() < data.len());
    // Wrap raw DEFLATE in a zlib frame. The trailer is the independently
    // computed Adler-32 of data, so the encoder and decoder cannot agree on
    // an incorrect checksum.
    let mut frame = vec![0x78, 0x9c];
    frame.extend_from_slice(&compressed);
    frame.extend_from_slice(&0x8eea2314u32.to_be_bytes());
    assert_eq!(decompress_to_vec_zlib(&frame).unwrap(), data);
    *frame.last_mut().unwrap() ^= 1;
    assert_eq!(
        decompress_to_vec_zlib(&frame).unwrap_err().status,
        TINFLStatus::Adler32Mismatch
    );
    println!("memchr deflate adler32 ok");
}
