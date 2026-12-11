// End-to-end test for Lane F qualified `<Type>::assoc` lowering & primitive qualified paths.

use core::cmp::Ordering;

fn sum16(chunk: &[u8; 16]) -> u32 {
    let mut s: u32 = 0;
    let mut i: usize = 0;
    while i < 16 {
        s += chunk[i] as u32;
        i += 1;
    }
    s
}

fn read_u32_le(bytes: &[u8], at: usize) -> Option<u32> {
    bytes.get(at..).and_then(<[u8]>::first_chunk::<4>).map(|b| u32::from_le_bytes(*b))
}

fn main() {
    let data: [u8; 20] = [
        1, 2, 3, 4, 5, 6, 7, 8,
        9, 10, 11, 12, 13, 14, 15, 16,
        17, 18, 19, 20,
    ];

    // 1. Direct `<&[u8; 16]>::try_from(slice)` (blaze_lex / blaze_build_script pattern)
    let ok_slice: &[u8] = &data[0..16];
    let ok_arr: &[u8; 16] = <&[u8; 16]>::try_from(ok_slice).expect("exact 16");
    assert_eq!(sum16(ok_arr), 136u32);

    let short_slice: &[u8] = &data[0..8];
    assert!(<&[u8; 16]>::try_from(short_slice).is_err());

    // 2. `<&[u8; 16]>::try_from` passed as fn value
    let via_fn = Some(ok_slice).and_then(|s| <&[u8; 16]>::try_from(s).ok());
    assert!(via_fn.is_some());

    // 3. `<[u8]>::first_chunk::<N>` passed as fn value (blaze_lex / blaze_columns / parser pattern)
    let v = read_u32_le(&data, 0).expect("chunk4");
    assert_eq!(v, 0x04030201u32);
    assert!(read_u32_le(&data, 18).is_none());

    // 4. Direct call `<[u8]>::first_chunk::<16>(slice)`
    let direct16 = <[u8]>::first_chunk::<16>(&data[..]).expect("direct16");
    assert_eq!(sum16(direct16), 136u32);

    // 5. `<[u32]>::len` and `<[u32]>::first` passed as fn values (blaze_columns / blaze_mem pattern)
    let nums: [u32; 3] = [10, 20, 30];
    let opt_nums: Option<&[u32]> = Some(&nums[..]);
    let nlen: usize = opt_nums.map_or(0usize, <[u32]>::len);
    assert_eq!(nlen, 3usize);
    let first_n: Option<&u32> = opt_nums.and_then(<[u32]>::first);
    assert_eq!(*first_n.expect("first"), 10u32);

    // 6. `<[u8; 4]>::try_from(slice)` by-value array regression check
    let arr4: [u8; 4] = <[u8; 4]>::try_from(&data[0..4]).expect("arr4");
    assert_eq!(arr4[3], 4u8);

    // 7. Primitive qualified paths (`<f64>::from_bits`, `<char>::from_u32`, `<u8>::MAX`, `<u16>::from_le_bytes`)
    let one_bits: u64 = 0x3FF0_0000_0000_0000u64;
    let fval: f64 = <f64>::from_bits(one_bits);
    assert!(fval > 0.5 && fval < 1.5);
    let ch: char = <char>::from_u32(65u32).expect("A");
    assert_eq!(ch, 'A');
    assert_eq!(<u8>::MAX, 255u8);
    assert_eq!(<u16>::from_le_bytes([0x34, 0x12]), 0x1234u16);

    // 8. `<str as Ord>::cmp` regression check (blaze-semver pattern)
    let cmp_fn = <str as Ord>::cmp;
    assert_eq!(cmp_fn("abc", "abd"), Ordering::Less);
    assert_eq!(cmp_fn("abd", "abd"), Ordering::Equal);
}
