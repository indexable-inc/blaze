extern crate alloc;

mod that_module {
    pub type Message = alloc::borrow::Cow<'static, str>;
}

mod digest {
    pub fn digest(bytes: &[u8]) -> u8 {
        bytes[0]
    }
}

mod digest_context {
    use super::digest::{self, digest};

    pub fn check() {
        assert_eq!(digest::digest(&[7]), 7);
        assert_eq!(digest(&[9]), 9);
    }
}

struct Id([u8; 2]);

impl Id {
    fn parse(bytes: &[u8]) -> Result<Self, DecodeError> {
        decode(bytes).map(Id)
    }
}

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

struct Rows<T, A> {
    item: Option<T>,
    alloc: A,
}

struct Candidates<A> {
    places: Rows<u32, A>,
}

impl<T: Copy, A: Copy> Rows<T, A> {
    fn new(relation: impl ExactSizeIterator<Item = (usize, T)> + Clone, alloc: A) -> Result<Self, ()> {
        assert_eq!(relation.len(), 0);
        Ok(Self { item: None, alloc })
    }
}

fn candidates<A: Copy>(alloc: A, empty: bool) -> Result<Candidates<A>, ()> {
    if empty {
        let places = Rows::new(core::iter::empty(), alloc)?;
        return Ok(Candidates { places });
    }
    Err(())
}

struct Storage<T> {
    elements: [T; 2],
}

impl<'a, T> IntoIterator for &'a Storage<T> {
    type Item = &'a T;
    type IntoIter = core::slice::Iter<'a, T>;
    fn into_iter(self) -> core::slice::Iter<'a, T> {
        self.elements.iter()
    }
}

impl<'a, T> IntoIterator for &'a mut Storage<T> {
    type Item = &'a mut T;
    type IntoIter = core::slice::IterMut<'a, T>;
    fn into_iter(self) -> core::slice::IterMut<'a, T> {
        self.elements.iter_mut()
    }
}

fn option_count(items: impl ExactSizeIterator<Item = Option<u32>>) -> usize {
    items.len()
}

fn is_middle(value: u32) -> bool {
    match value {
        0..=0x7000_0000 | 0x7000_0003..=u32::MAX => false,
        0x7000_0001 => true,
        0x7000_0002 => true,
    }
}

fn borrowed_tail(bytes: &[u8]) -> Result<(usize, u8), u8> {
    let &[first, ref tail @ ..] = bytes else { return Err(1u8) };
    let mut data = [0; 4];
    let prefix = data.get_mut(..tail.len()).ok_or(2u8)?;
    prefix.copy_from_slice(tail);
    Ok((prefix.len(), first + *prefix.first().ok_or(3u8)?))
}

fn extract_byte(word: u32, shift: u32) -> u8 {
    (word >> shift) as u8
}

fn rebuild_word(word: u32) -> u32 {
    let mut lanes = [0; 4];
    for (slot, shift) in lanes.iter_mut().zip([0, 8, 16, 24]) {
        *slot = Some(word).map_or(0, |value| extract_byte(value, shift));
    }
    u32::from_le_bytes(lanes)
}

fn prefix_len(items: &[u32; 3], n: usize) -> usize {
    let [one @ .., _, _] = items;
    let [two @ .., _] = items;
    let prefix: &[u32] = match n {
        1 => one,
        2 => two,
        _ => items,
    };
    let (slice, count): (&[u32], _) = match n {
        0 => (&[], None),
        _ => (prefix, Some(n)),
    };
    assert_eq!(slice.len(), count.unwrap_or(0));
    slice.len()
}

struct Mapped {
    value: Option<(u32, u8)>,
}

fn mapped_value(source: Option<(u32, u16)>, input: Option<u8>) -> Mapped {
    // The output field constrains the unsuffixed integer inside the callback.
    let (tag, value) = match source {
        Some((key, _)) => {
            let saved = key;
            (saved, input.map(|byte| (0, byte)))
        }
        None => (1u32, None),
    };
    assert!(tag > 0);
    Mapped { value }
}

trait Length: Sized {
    fn from_usize(value: usize) -> Option<Self>;
}

impl Length for u16 {
    fn from_usize(value: usize) -> Option<Self> {
        match u16::try_from(value) {
            Ok(n) => Some(n),
            Err(_) => None,
        }
    }
}

impl Length for usize {
    fn from_usize(value: usize) -> Option<Self> {
        Some(value)
    }
}

fn next_len<I: Length>(len: usize) -> Option<I> {
    len.checked_add(1).and_then(I::from_usize)
}

fn main() {
    assert_eq!(next_len::<u16>(6), Some(7u16));
    assert_eq!(next_len::<u16>(65535), None);
    assert_eq!(next_len::<usize>(8), Some(9usize));
    assert_eq!(Some(5usize).map(u16::from_usize), Some(Some(5u16)));
    let bytes: Result<&[u8], DecodeError> = Ok(&[3u8]);
    assert!(matches!(bytes.and_then(Id::parse), Ok(Id([3, 3]))));

    // None is a variant, not a binding of the scrutinee's type. There is
    // no destination annotation to override an incorrect sibling-arm hint.
    let source = Some((2u32, 7u16));
    let (tag, mapped_byte) = match source {
        Some((key, _)) => {
            let saved = key;
            (saved, Some(9u8).map(|byte| (0u32, byte)))
        }
        None => (1u32, None),
    };
    assert!(tag == 2 && mapped_byte == Some((0u32, 9u8)));
    assert!(mapped_value(Some((2u32, 7u16)), Some(9u8)).value == Some((0u32, 9u8)));
    assert!(mapped_value(None, Some(9u8)).value.is_none());
    assert_eq!(rebuild_word(0x12345678), 0x12345678);
    for n in 0usize..=3 {
        assert_eq!(prefix_len(&[1, 2, 3], n), n);
    }
    assert_eq!(borrowed_tail(&[1u8, 3, 5]), Ok((2usize, 4u8)));
    assert_eq!(borrowed_tail(&[]), Err(1u8));
    assert_eq!(borrowed_tail(&[7u8]), Err(3u8));
    assert_eq!(borrowed_tail(&[0u8; 6]), Err(2u8));
    assert!(!is_middle(0));
    assert!(is_middle(0x7000_0001));
    assert!(!is_middle(0x7000_0003));
    assert!(!is_middle(u32::MAX));
    let xs = [8u8, 9];
    let rows = if xs.len() == 0 { 0..0 } else { 0..xs.len() };
    assert_eq!(rows.map(|i| xs[i]).next().unwrap(), 8);
    let mut primitive_assign = 20i32;
    primitive_assign += &3i32;
    assert_eq!(primitive_assign, 23);
    primitive_assign -= &3i32;
    assert_eq!(primitive_assign, 20);
    primitive_assign *= &3i32;
    assert_eq!(primitive_assign, 60);
    primitive_assign /= &3i32;
    assert_eq!(primitive_assign, 20);
    primitive_assign %= &3i32;
    assert_eq!(primitive_assign, 2);
    primitive_assign |= &1i32;
    assert_eq!(primitive_assign, 3);
    primitive_assign &= &2i32;
    assert_eq!(primitive_assign, 2);
    primitive_assign ^= &3i32;
    assert_eq!(primitive_assign, 1);
    primitive_assign <<= &3u8;
    assert_eq!(primitive_assign, 8);
    primitive_assign >>= &2u64;
    assert_eq!(primitive_assign, 2);
    let mut primitive_float_assign = 1.5f64;
    primitive_float_assign += &2.5f64;
    assert_eq!(primitive_float_assign, 4.0);
    let mut primitive_bool_assign = true;
    primitive_bool_assign &= &false;
    assert!(!primitive_bool_assign);
    for amount in [2i32, 3].iter() {
        primitive_assign += amount;
    }
    assert_eq!(primitive_assign, 7);
    let ids = [[1u8, 2], [3, 4]].map(Id);
    assert_eq!(ids[0].0, [1, 2]);
    assert_eq!(ids[1].0, [3, 4]);
    let slice: &[u8] = &[5, 6];
    let owned_nested_byte_array = [[7u8, 8], [9, 10]];
    let mut owned_pairs = slice.iter().zip(owned_nested_byte_array).map(|(key, value)| (*key, Id(value)));
    assert_eq!(owned_pairs.len(), 2);
    let first = owned_pairs.next().unwrap();
    assert_eq!(first.0, 5);
    assert_eq!(owned_pairs.len(), 1);
    assert_eq!([1u8, 2, 3].into_iter().zip([4u8, 5]).len(), 2);
    assert_eq!([1u8, 2].into_iter().zip([3u8, 4, 5]).len(), 2);
    assert_eq!("ab".min("abc"), "ab");
    assert_eq!("abc".min("ab"), "ab");
    assert_eq!("ab".min("ab"), "ab");
    let aligned_words = [0u32; 2];
    let aligned_bytes = aligned_words.as_ptr() as *const u8;
    assert_eq!(aligned_bytes.align_offset(4), 0);
    assert_eq!(unsafe { aligned_bytes.add(1) }.align_offset(4), 3);
    let converted_pair: [u8; 2] = slice.try_into().unwrap_or([0; 2]);
    assert_eq!(converted_pair, [5, 6]);
    let short_slice: &[u8] = &[5];
    let rejected_pair: [u8; 2] = short_slice.try_into().unwrap_or([0; 2]);
    assert_eq!(rejected_pair, [0; 2]);
    enum TupleItem {
        Value(u8),
    }
    let mut tuple_items = [7u8, 8].into_iter().map(TupleItem::Value);
    assert!(matches!(tuple_items.next(), Some(TupleItem::Value(7))));
    assert_eq!(first.1.0, [7, 8]);
    let second = owned_pairs.next().unwrap();
    assert_eq!(second.0, 6);
    assert_eq!(second.1.0, [9, 10]);
    assert!(owned_pairs.next().is_none());
    digest_context::check();
    let message = that_module::Message::Owned(String::from("ok"));
    assert_eq!(message.into_owned().as_str(), "ok");
    assert_eq!(option_count(core::iter::repeat_n(None, 3)), 3);
    assert_eq!(option_count(core::iter::once(None)), 1);
    assert_eq!(option_count([1u32, 2].iter().copied().map(|x| x).map(Some)), 2);
    let mut repeated = core::iter::repeat_n(7u8, 2);
    assert_eq!(repeated.next_back().unwrap(), 7);
    assert_eq!(repeated.len(), 1);
    assert_eq!(repeated.next().unwrap(), 7);
    assert!(repeated.next().is_none());
    let mut storage = Storage { elements: [0u32, 1u32] };
    for item in &mut storage {
        *item = 5;
    }
    assert_eq!(storage.elements[0], 5);
    assert_eq!(candidates(3usize, true).unwrap().places.alloc, 3);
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
