//! Unkeyed BLAKE3-256 for standalone finding identities.
const IV: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];
const START: u32 = 1;
const END: u32 = 2;
const PARENT: u32 = 4;
const ROOT: u32 = 8;

fn mix(v: &mut [u32; 16], [a, b, c, d]: [usize; 4], x: u32, y: u32) {
    v[a] = v[a].wrapping_add(v[b]).wrapping_add(x);
    v[d] = (v[d] ^ v[a]).rotate_right(16);
    v[c] = v[c].wrapping_add(v[d]);
    v[b] = (v[b] ^ v[c]).rotate_right(12);
    v[a] = v[a].wrapping_add(v[b]).wrapping_add(y);
    v[d] = (v[d] ^ v[a]).rotate_right(8);
    v[c] = v[c].wrapping_add(v[d]);
    v[b] = (v[b] ^ v[c]).rotate_right(7);
}

fn compress(cv: [u32; 8], mut m: [u32; 16], counter: u64, len: u32, flags: u32) -> [u32; 8] {
    let [a, b, c, d, e, f, g, h] = counter.to_le_bytes();
    let mut v = [0; 16];
    v[..8].copy_from_slice(&cv);
    v[8..12].copy_from_slice(&IV[..4]);
    v[12..].copy_from_slice(&[
        u32::from_le_bytes([a, b, c, d]),
        u32::from_le_bytes([e, f, g, h]),
        len,
        flags,
    ]);
    for _ in 0..7 {
        mix(&mut v, [0, 4, 8, 12], m[0], m[1]);
        mix(&mut v, [1, 5, 9, 13], m[2], m[3]);
        mix(&mut v, [2, 6, 10, 14], m[4], m[5]);
        mix(&mut v, [3, 7, 11, 15], m[6], m[7]);
        mix(&mut v, [0, 5, 10, 15], m[8], m[9]);
        mix(&mut v, [1, 6, 11, 12], m[10], m[11]);
        mix(&mut v, [2, 7, 8, 13], m[12], m[13]);
        mix(&mut v, [3, 4, 9, 14], m[14], m[15]);
        m = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8].map(|i| m[i]);
    }
    std::array::from_fn(|i| v[i] ^ v[i + 8])
}

fn tree(mut bytes: &[u8], chunk: u64, root: u32) -> Result<[u32; 8], String> {
    if bytes.len() > 1024 {
        // The left subtree is the largest complete tree strictly smaller than the input.
        let split = bytes.len().next_power_of_two() / 2;
        let (left, right) = bytes.split_at(split);
        let offset = u64::try_from(split / 1024).map_err(|e| e.to_string())?;
        let mut block = [0; 16];
        block[..8].copy_from_slice(&tree(left, chunk, 0)?);
        block[8..].copy_from_slice(&tree(right, chunk + offset, 0)?);
        return Ok(compress(IV, block, 0, 64, PARENT | root));
    }
    let mut cv = IV;
    let mut flags = START;
    loop {
        let (head, tail) = bytes.split_at(bytes.len().min(64));
        let mut padded = [0; 64];
        padded[..head.len()].copy_from_slice(head);
        let block = padded.as_chunks::<4>().0;
        let words = std::array::from_fn(|i| u32::from_le_bytes(block[i]));
        if tail.is_empty() {
            let len = u32::try_from(head.len()).map_err(|e| e.to_string())?;
            return Ok(compress(cv, words, chunk, len, flags | END | root));
        }
        cv = compress(cv, words, chunk, 64, flags);
        flags = 0;
        bytes = tail;
    }
}

pub(crate) fn digest(bytes: &[u8]) -> Result<String, String> {
    use std::fmt::Write;
    let mut hex = String::with_capacity(64);
    for word in tree(bytes, 0, ROOT)? {
        write!(hex, "{:08x}", word.swap_bytes()).map_err(|e| e.to_string())?;
    }
    Ok(hex)
}

pub(crate) fn rewrite(id: &str, rule: &str, target: &str) -> Result<String, String> {
    let mut key = b"blaze-2026.11\0".to_vec();
    for field in [id, rule, target] {
        let len = u64::try_from(field.len()).map_err(|e| e.to_string())?;
        key.extend_from_slice(&len.to_le_bytes());
        key.extend_from_slice(field.as_bytes());
    }
    digest(&key)
}

#[test]
fn blake3_vectors() -> Result<(), String> {
    assert_eq!(digest(b"")?, "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262");
    assert_eq!(digest(b"abc")?, "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85");
    let input: Vec<u8> = (0..=250).cycle().take(2049).collect();
    assert_eq!(
        digest(&input[..1024])?,
        "42214739f095a406f3fc83deb889744ac00df831c10daa55189b5d121c855af7"
    );
    assert_eq!(digest(&input)?, "5f4d72f40d7a5f82b15ca2b2e44b1de3c2ef86c426c95c1af0b6879522563030");
    Ok(())
}
