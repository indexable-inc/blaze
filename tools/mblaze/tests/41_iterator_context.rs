struct Oid([u8; 20]);

enum DecodeError {
    Empty,
}

fn decode<const N: usize>(bytes: &[u8]) -> Result<[u8; N], DecodeError> {
    if bytes.is_empty() {
        Err(DecodeError::Empty)
    } else {
        Ok([bytes[0]; N])
    }
}

fn oid(bytes: &[u8]) -> Option<Oid> {
    decode(bytes).ok().map(Oid)
}

fn pick<const N: usize>(bytes: &[u8]) -> Result<[u8; N], DecodeError> {
    decode(bytes)
}

fn sum(words: &[u64]) -> u64 {
    let (a, b, offset, mut it) = match words {
        [] => (0, 0, 0, [].iter()),
        [only] => (*only, 0, 0, [].iter()),
        [first, middle @ .., last] => (*first, *last, (words.len() - 1) * 64, middle.iter()),
    };
    a + b + (offset as u64) + *it.next().unwrap_or(&0u64)
}

struct Bytes<'a> {
    data: &'a [u8],
}

fn count_bytes<T: ?Sized + AsRef<[u8]>>(bytes: &T) -> usize {
    bytes.as_ref().len()
}

struct Guard {
    value: core::mem::ManuallyDrop<u32>,
}

fn take_guard(guard: Guard) -> u32 {
    let mut wrapped = core::mem::ManuallyDrop::new(guard);
    unsafe { core::mem::ManuallyDrop::take(&mut wrapped.value) }
}

fn exact_len<T: ExactSizeIterator>(values: T) -> usize {
    values.len()
}

fn array_result() -> Oid {
    Oid([7; 20])
}

fn main() {
    assert_eq!(sum(&[]), 0);
    assert_eq!(sum(&[5]), 5);
    assert_eq!(sum(&[1, 2, 3]), 134);
    assert_eq!(oid(&[7]).unwrap().0[19], 7);
    assert!(oid(&[]).is_none());
    let picked: Result<[u8; 3], DecodeError> = pick(&[9]);
    assert_eq!(picked.unwrap()[2], 9);
    assert_eq!(count_bytes(Bytes { data: &[1, 2, 3] }.data), 3);
    assert_eq!(take_guard(Guard { value: core::mem::ManuallyDrop::new(42) }), 42);
    assert_eq!(exact_len(core::iter::empty::<u8>()), 0);
    let mut mapped = [1u8, 2, 3].iter().map(|n| *n);
    assert_eq!(mapped.len(), 3);
    assert_eq!(mapped.next().unwrap(), 1);
    assert_eq!((&mapped).len(), 2);
    let pairs = [1u8, 2, 3].iter().zip([4u8, 5].iter()).map(|pair| *pair.0 + *pair.1);
    assert_eq!(exact_len(pairs), 2);
    assert_eq!(count_bytes(&array_result().0[..3]), 3);
    assert!(core::panic::Location::caller().line() > 0);
}
