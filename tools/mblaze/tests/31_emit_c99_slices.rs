const PREFIX: &[u8; 2] = b"ab";
const SUFFIX: &[u8; 2] = b"yz";

unsafe extern "C" {
    fn free(ptr: *mut ());
}

#[derive(Clone, Copy)]
enum Lane {
    Narrow,
    Wide,
}

fn lanes(wide: bool) -> &'static [Lane] {
    match wide {
        true => &[Lane::Wide, Lane::Wide],
        false => &[Lane::Narrow, Lane::Narrow],
    }
}

#[derive(Clone, Copy)]
struct Flags(u8);

impl Flags {
    const NSW: Self = Self(1 << 0);
    const NUW: Self = Self(1 << 1);
}

const WIDE: Lane = Lane::Wide;
type Named = (Flags, &'static str, Lane);

fn wide_lane() -> &'static Lane {
    &WIDE
}

const MASKS: [Flags; 2] = [Flags::NSW, Flags::NUW];

fn mask_bit() -> &'static u8 {
    &MASKS[1].0
}

// Both match arms must outlive the call, as in blaze_lir::FlagClass::named.
const fn named(wide: bool) -> &'static [Named] {
    match wide {
        true => &[(Flags::NSW, "nsw", WIDE), (Flags::NUW, "nuw", WIDE)],
        false => &[(Flags::NUW, "nuw", Lane::Narrow), (Flags::NSW, "nsw", Lane::Narrow)],
    }
}

fn sizes() -> &'static [usize; 2] {
    &[8, 16]
}

fn counted(calls: &mut usize, value: usize) -> usize {
    *calls += 1;
    value
}

fn lane_total(input: Option<usize>, calls: &mut usize) -> usize {
    let widths: &[usize] = match input {
        Some(n) => {
            if n > 8 {
                &[counted(calls, n); 2]
            } else {
                &[n, counted(calls, 1)]
            }
        }
        None => &[4],
    };
    let mut total = 0usize;
    for &width in widths {
        total += width;
    }
    total
}

fn main() {
    let mut calls = 0usize;
    assert_eq!(lane_total(Some(12), &mut calls), 24usize);
    assert_eq!(calls, 1usize);
    assert_eq!(lane_total(Some(3), &mut calls), 4usize);
    assert_eq!(calls, 2usize);
    assert_eq!(lane_total(None, &mut calls), 4usize);
    assert_eq!(calls, 2usize);
    let first = lanes(true);
    let second = lanes(false);
    assert!(matches!(first[1], Lane::Wide));
    assert!(matches!(second[0], Lane::Narrow));
    let lane = wide_lane();
    let bit = mask_bit();
    let wide = named(true);
    let narrow = named(false);
    assert!(matches!(*lane, Lane::Wide));
    assert_eq!(*bit, 2u8);
    assert_eq!(wide[0].0.0 | wide[1].0.0, 3u8);
    assert_eq!(wide[1].1, "nuw");
    assert!(matches!(wide[0].2, Lane::Wide));
    assert_eq!(narrow[1].0.0, 1u8);
    assert!(matches!(narrow[1].2, Lane::Narrow));
    assert_eq!(sizes()[1], 16usize);
    // Mutable borrows retain a fresh array on every evaluation.
    for _ in 0..2 {
        let scratch: &mut [usize] = &mut [0, 1];
        assert_eq!(scratch[0], 0usize);
        scratch[0] += 1;
    }
    // Each slice element is a whole C array, including its last byte.
    let mut rows = [[1u8; 65], [2u8; 65], [3u8; 65]];
    let blocks: &mut [[u8; 65]] = &mut rows[..];
    blocks.swap(0, 2);
    blocks.swap(1, 1);
    assert_eq!(blocks[0][64], 3u8);
    assert_eq!(blocks[1][0], 2u8);
    assert_eq!(blocks[2][64], 1u8);
    blocks.reverse();
    assert_eq!(blocks[0][64], 1u8);
    blocks.rotate_left(1);
    assert_eq!(blocks[2][64], 1u8);
    blocks.fill([7u8; 65]);
    assert_eq!(blocks[0][0], 7u8);
    assert_eq!(blocks[2][64], 7u8);
    let mut pairs = [[0u8; 8], [1u8; 8]];
    pairs[..].swap(0, 1);
    assert_eq!(pairs[0][7], 1u8);
    pairs.fill([4u8; 8]);
    assert_eq!(pairs[1][7], 4u8);

    let bytes: &[u8] = b"abyz";
    let [.., y, z] = bytes else { panic!("missing suffix") };
    assert_eq!(*y, b'y');
    assert_eq!(*z, b'z');
    assert!(matches!(bytes, [b'a', .., b'z']));
    assert!(!matches!(bytes, [.., b'a']));
    let [first, .., last] = [1u8, 2u8, 3u8, 4u8];
    assert_eq!(first, 1u8);
    assert_eq!(last, 4u8);
    assert!(bytes.starts_with(PREFIX));
    assert!(bytes.ends_with(SUFFIX));
    assert!(!bytes.starts_with(SUFFIX));
    assert!(!bytes.ends_with(PREFIX));
    let remainder = bytes.strip_prefix(PREFIX).unwrap();
    assert_eq!(remainder.len(), 2usize);
    assert_eq!(remainder[0], b'y');
    let remainder = bytes.strip_suffix(SUFFIX).unwrap();
    assert_eq!(remainder.len(), 2usize);
    assert_eq!(remainder[0], b'a');
    let mut values: Vec<u8> = Vec::new();
    assert!(values.try_reserve_exact(usize::MAX).is_err());
    assert_eq!(values.capacity(), 0usize);
    assert!(values.try_reserve_exact(1usize).is_ok());
    assert!(values.capacity() >= 1usize);
    values.push(42u8);
    values.push(43u8);
    assert_eq!(values.pop().unwrap(), 43u8);
    let additional = values.capacity();
    assert!(values.try_reserve_exact(additional).is_ok());
    let grown = values.capacity();
    assert!(grown >= 1usize + additional);
    assert!(values.try_reserve_exact(usize::MAX).is_err());
    assert_eq!(values.capacity(), grown);
    values.reserve_exact(grown);
    assert!(values.capacity() > grown);
    let before = values.capacity();
    assert!(values.try_reserve(before).is_ok());
    assert!(values.capacity() > before);
    let next = values.capacity();
    values.reserve(next);
    assert!(values.capacity() > next);
    // A slice place binds a copied index, while a borrowed slice binds a reference.
    if let [only] = values[..] {
        assert_eq!(bytes[only as usize - 40], b'y');
    } else {
        panic!("expected one index");
    }
    if let [only] = &values[..] {
        assert_eq!(*only, 42u8);
    } else {
        panic!("expected one borrowed index");
    }
    let boxed = values.into_boxed_slice();
    let raw = Box::into_raw(boxed);
    assert_eq!(unsafe { (*raw).len() }, 1usize);
    assert_eq!(unsafe { (*raw)[0] }, 42u8);
    let slice: &[u8] = unsafe { &*raw };
    assert_eq!(slice[0], 42u8);
    let boxed = unsafe { Box::from_raw(raw) };
    let raw = Box::into_raw(boxed);
    unsafe { free((&mut *raw).as_mut_ptr() as *mut ()); }
}
