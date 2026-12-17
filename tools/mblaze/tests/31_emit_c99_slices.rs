use std::borrow::Cow;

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

fn destination<'a>(calls: &mut usize, block: &'a mut [u8; 32]) -> &'a mut [u8; 32] {
    *calls += 1;
    block
}

fn replace_array() {
    let mut block = [0u8; 32];
    let mut value = [0u8; 32];
    for i in 0..32usize {
        block[i] = i as u8;
        value[i] = 100u8 + i as u8;
    }
    let old = core::mem::replace(&mut block, value);
    for i in 0..32usize {
        assert_eq!(old[i], i as u8);
        assert_eq!(block[i], 100u8 + i as u8);
    }
    // Saving the old array and installing its replacement share one destination.
    let mut calls = 0usize;
    let previous = core::mem::replace(destination(&mut calls, &mut block), old);
    assert_eq!(calls, 1usize);
    for i in 0..32usize {
        assert_eq!(previous[i], 100u8 + i as u8);
        assert_eq!(block[i], i as u8);
    }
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

fn read_chunks(input: &[u8]) -> Result<(u16, u32), ()> {
    let (head, tail) = input.split_first_chunk().ok_or(())?;
    let head = u16::from_le_bytes(*head);
    let last = tail.last_chunk().ok_or(())?;
    Ok((head, u32::from_be_bytes(*last)))
}

fn word(closed: &mut Cow<'_, [u64]>, index: usize) -> u64 {
    match closed {
        Cow::Borrowed(bits) => bits[index],
        Cow::Owned(bits) => bits[index],
    }
}

fn cow_slices() {
    let source = [0u64, 42];
    let mut borrowed: Cow<'_, [u64]> = Cow::Borrowed(&source[..]);
    assert_eq!(word(&mut borrowed, 1), 42);
    let mut values: Vec<u64> = Vec::new();
    values.push(31);
    let mut owned: Cow<'_, [u64]> = Cow::Owned(values);
    assert_eq!(word(&mut owned, 0), 31);
}

struct Cursor {
    at: usize,
}

impl Cursor {
    fn read(&mut self) -> usize {
        let index = self.at;
        self.at += 1;
        index
    }
}

fn check_index_once(values: &mut [u32]) {
    let mut cursor = Cursor { at: 0 };
    assert_eq!(*values.get(cursor.read()).unwrap(), 10);
    assert_eq!(cursor.at, 1);
    *values.get_mut(cursor.read()).unwrap() = 42;
    assert_eq!(values[1], 42);
    assert!(values.get(cursor.read()).is_none());
    assert_eq!(cursor.at, 3);
}

struct Bytes([u8; 3]);

impl core::ops::Deref for Bytes {
    type Target = [u8];

    fn deref(&self) -> &[u8] {
        &self.0[..]
    }
}

fn borrowed_len(bytes: &Bytes) -> usize {
    bytes.len()
}

fn nested_arrays() {
    assert_eq!(borrowed_len(&Bytes([1u8, 2, 3])), 3usize);
    let mut blocks = [[PREFIX, SUFFIX], [SUFFIX, PREFIX]];
    for row in blocks.iter_mut() {
        for &block in row.iter() {
            assert!(block[0] == b'a' || block[0] == b'y');
        }
    }
}

#[repr(C)]
struct TaggedSlice {
    len: u32,
    of: core::marker::PhantomData<fn() -> u8>,
}

fn borrow_unit(_: &mut ()) {}

struct BorrowedNumbers {
    missing: &'static u32,
    count: &'static u32,
}

fn shared_elements(words: &[u32; 2]) -> [&u32; 2] {
    words.each_ref()
}

fn main() {
    const NONE: u32 = u32::MAX;
    const EMPTY: BorrowedNumbers = BorrowedNumbers { missing: &NONE, count: &0 };
    assert_eq!(*EMPTY.missing, u32::MAX);
    assert_eq!(*EMPTY.count, 0);
    let words = [42u32, 63];
    let refs = shared_elements(&words);
    assert_eq!(*refs[1], 63);
    borrow_unit(&mut ());
    #[cfg(mblaze)]
    {
        let id = core::any::TypeId::of::<TaggedSlice>();
        assert_eq!(id.fields(0), 2usize);
        assert_eq!(id.field(0, 1).offset(), 4usize);
    }
    let (low, high) = read_chunks(&[1u8, 2, 3, 4, 5, 6]).unwrap();
    assert_eq!(low, 0x0201u16);
    assert_eq!(high, 0x03040506u32);
    let mut bytes = [b'A', b':', b'B', b':'];
    bytes.make_ascii_lowercase();
    assert!(bytes[1..].is_ascii());
    assert_eq!(*bytes.first_mut().unwrap(), b'a');
    let (first, tail) = bytes.split_first_mut().unwrap();
    *first = b'c';
    assert_eq!(tail[1], b'b');
    bytes.rotate_left(1);
    let mut fields = bytes.splitn(2, |&b| b == b':');
    assert_eq!(fields.next().unwrap().len(), 0usize);
    assert_eq!(fields.next().unwrap(), b"b:c");
    assert!(fields.next().is_none());
    assert!(bytes.splitn(0, |&b| b == b':').next().is_none());
    let mut runs = 0usize;
    for field in bytes.splitn(1, |&b| b == b':') {
        runs += field.len();
    }
    assert_eq!(runs, 4usize);
    let empty: &[u8] = &[];
    assert_eq!(empty.splitn(2, |_| false).count(), 1usize);
    assert!(bytes.splitn(2, |&b| b == b':').any(|field| field.len() == 3));
    let borrowed = [&bytes, &bytes];
    for arr in borrowed.iter() {
        assert_eq!(arr.chunks_exact(2).len(), 2usize);
        assert_eq!(arr.windows(3).count(), 2usize);
    }
    let mut kept = Vec::new();
    kept.push(1u8);
    kept.push(2u8);
    kept.retain_mut(|item| {
        *item += 1;
        *item > 2
    });
    assert_eq!(kept.len(), 1usize);
    assert_eq!(kept.pop().unwrap(), 3u8);
    let stdout = [41u8, 42, 43];
    let first = &stdout[..2];
    let same = &stdout[..2];
    assert!(core::ptr::eq(first, same));
    assert!(!core::ptr::eq(first, &stdout[..1]));
    assert!(!core::ptr::eq(first, &stdout[1..]));
    let present = Some(stdout).unwrap_or_default();
    let missing: Option<[u8; 3]> = None;
    assert_eq!(present[2], 43u8);
    assert_eq!(missing.unwrap_or_default()[2], 0u8);
    let mut batches = [[PREFIX; 2]; 3];
    for batch in &mut batches {
        batch[1] = SUFFIX;
    }
    assert_eq!(batches[2][1][0], b'y');
    nested_arrays();
    replace_array();
    let mut words = [10u32, 20];
    check_index_once(&mut words);
    cow_slices();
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
    // A runtime tuple element must keep the table local to each iteration.
    for i in 0..2 {
        let current = Flags(i as u8);
        let rows: &[(Flags, &str, Lane)] = &[(current, "runtime", WIDE)];
        assert_eq!(rows[0].0.0, i as u8);
    }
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
    let refused: Result<(), alloc::collections::TryReserveError> = values.try_reserve_exact(usize::MAX);
    assert!(refused.is_err());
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
