const CEIL: u128 = u128::MAX.div_ceil(2);
const ROUNDED: i32 = (-23i32).next_multiple_of(-8);
const CHECKED: Option<u8> = 255u8.checked_next_multiple_of(2);
const ZERO: bool = 0usize.is_multiple_of(0);
const BITS: usize = usize::MAX.cast_signed().cast_unsigned();
const SAMPLE: &[u8] = &[1u8, 2u8, 3u8];
const SPLIT: Option<(&[u8], &[u8])> = SAMPLE.split_at_checked(2);

fn integers(max: u128, min: i128) {
    assert_eq!(CEIL, 1u128 << 127);
    assert_eq!(max.div_ceil(2), CEIL);
    assert!(max.checked_next_multiple_of(2).is_none());
    assert!(max.is_multiple_of(3));
    assert_eq!(max.cast_signed(), -1i128);
    assert_eq!(min.cast_unsigned(), CEIL);
    assert_eq!(min.checked_next_multiple_of(-1).unwrap(), min);
    assert!(min.checked_next_multiple_of(-3).is_none());
    assert_eq!((-23i128).div_ceil(-8), 3i128);
    assert_eq!((-23i32).div_ceil(8), -2i32);
    assert_eq!(ROUNDED, -24i32);
    assert_eq!((-23i32).next_multiple_of(-8), ROUNDED);
    assert_eq!(23i16.next_multiple_of(-8), 16i16);
    assert_eq!((-23i8).checked_next_multiple_of(8).unwrap(), -16i8);
    assert!(127i8.checked_next_multiple_of(2).is_none());
    assert!(CHECKED.is_none());
    assert!(255u8.checked_next_multiple_of(2).is_none());
    assert_eq!(254u8.checked_next_multiple_of(3).unwrap(), 255u8);
    assert!(7u64.checked_next_multiple_of(0).is_none());
    assert!(ZERO);
    assert!(!1u16.is_multiple_of(0));
    assert_eq!(BITS, usize::MAX);
    assert_eq!(255u8.cast_signed(), -1i8);
    assert_eq!((-1i64).cast_unsigned(), u64::MAX);
}

fn even(x: u32) -> bool {
    x.is_multiple_of(2)
}

fn unexpected(x: u32) -> bool {
    assert!(false);
    x == 0
}

fn predicates(f: fn(u32) -> bool) {
    let absent: Option<u32> = None;
    assert!(absent.is_none_or(unexpected));
    assert!(!absent.is_some_and(|x| unexpected(x)));
    assert!(Some(4u32).is_some_and(even));
    assert!(Option::is_some_and(Some(4u32), even));
    assert!(!Some(3u32).is_none_or(f));
    let limit = 5u32;
    assert!(Some(4u32).is_some_and(|x| x < limit));
}

fn check_chunks<const N: usize>(data: &[u8]) {
    let first = data.first_chunk::<N>().unwrap();
    let (chunks, remainder) = data.as_chunks::<N>();
    assert_eq!(chunks[0][N - 1], first[N - 1]);
    assert_eq!(chunks.len() * N + remainder.len(), data.len());
}

fn split_index(calls: &mut usize) -> usize {
    *calls += 1;
    1
}

fn main() {
    integers(u128::MAX, i128::MIN);
    predicates(even);
    let (head, end) = SPLIT.unwrap();
    assert_eq!(head.len(), 2usize);
    assert_eq!(end[0], 3u8);
    check_chunks::<2>(SAMPLE);

    let mut words = [1u32, 2, 3, 4, 5];
    let p: *const u32 = words.as_ptr();
    let q: *mut u32 = words.as_mut_ptr();
    let same: *mut u32 = q.with_addr(p.addr());
    assert!(same.is_aligned());
    assert_eq!(same.addr(), q.addr());
    assert!(!p.with_addr(p.addr() + 1).is_aligned());

    let first: Option<&[u32; 2]> = words.first_chunk();
    assert_eq!(first.unwrap()[1], 2u32);
    assert!(words.first_chunk::<6>().is_none());
    let (chunks, tail) = words.as_chunks::<2>();
    assert_eq!(chunks.len(), 2usize);
    assert_eq!(chunks[1][0], 3u32);
    let mut calls = 0usize;
    let (front, back) = chunks.split_at_checked(split_index(&mut calls)).unwrap();
    assert_eq!(calls, 1usize);
    assert_eq!(front[0][1], 2u32);
    assert_eq!(back[0][1], 4u32);
    assert_eq!(tail[0], 5u32);
    assert!(tail.split_at_checked(2).is_none());
    let (_, empty) = tail.split_at_checked(1).unwrap();
    assert!(empty.first_chunk::<0>().is_some());

    let (left, right) = words.split_at_mut_checked(2).unwrap();
    let prefix: Option<&mut [u32; 2]> = left.first_chunk_mut();
    let pair = prefix.unwrap();
    pair[0] = 6;
    right[0] = 7;
    assert_eq!(words[0], 6u32);
    assert_eq!(words[2], 7u32);

    let mut bytes: Vec<u8> = Vec::new();
    bytes.push(1);
    bytes.push(2);
    bytes.push(3);
    let (pairs, rest) = bytes.as_chunks_mut::<2>();
    pairs[0][1] = 4;
    rest[0] = 5;
    assert_eq!(bytes.first_chunk::<2>().unwrap()[1], 4u8);
    let (_, suffix) = bytes.split_at_checked(2).unwrap();
    assert_eq!(suffix[0], 5u8);
}
