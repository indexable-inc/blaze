use core::borrow::Borrow;
use core::cmp::Ordering;

#[derive(Clone, Copy, PartialEq, Eq)]
struct Bytes([u8; 3]);

fn increment(n: &u8) -> u8 {
    *n + 1
}

fn expand<const N: usize>(n: u8) -> Result<[u8; N], u8> {
    Ok([n; N])
}

fn wrap(n: &u8) -> Bytes {
    let wrapped = expand(*n).ok().map(Bytes);
    wrapped.unwrap()
}

fn iterators() {
    let data = [1u8, 2, 3];
    let mut iter = data.iter();
    assert!(*iter.next_back().unwrap() == 3);
    assert!(*iter.next().unwrap() == 1);
    let mut chars = "aé".chars();
    assert!(chars.next_back().unwrap() == 'é');
    assert!(chars.next().unwrap() == 'a');
    assert!(chars.next_back().is_none());

    let options: [Option<u8>; 4] = [None, Some(4u8), None, Some(7u8)];
    let flat = options.into_iter().flatten();
    let mut pairs = core::iter::once(2u8)
        .chain(core::iter::empty::<u8>())
        .chain(core::iter::once(3u8))
        .zip(flat);
    let first = pairs.next().unwrap();
    let last = pairs.next().unwrap();
    assert!(first.0 == 2 && first.1 == 4);
    assert!(last.0 == 3 && last.1 == 7);
    assert!(pairs.next().is_none());

    let mut mapped = data.iter().map(increment);
    assert!(mapped.next().unwrap() == 2);
    let mut wrapped = data.iter().map(wrap);
    assert!(wrapped.next().unwrap().0[2] == 1);
    let arrays = [[4u8; 3]];
    let mut constructors = arrays.iter().copied().map(Bytes);
    assert!(constructors.next().unwrap().0[2] == 4);

    let chunks = data.chunks_exact(1);
    let sum = chunks.map(|chunk| chunk[0]).fold(0u8, |acc, byte| acc + byte);
    assert!(sum == 6);

    let lhs = [Bytes([1; 3]), Bytes([2; 3])];
    let equal = [Bytes([1; 3]), Bytes([2; 3])];
    let different = [Bytes([1; 3]), Bytes([3; 3])];
    let shorter = [Bytes([1; 3])];
    assert!(lhs.iter().copied().eq(equal.iter().copied()));
    assert!(!lhs.iter().copied().eq(different.iter().copied()));
    assert!(!lhs.iter().copied().eq(shorter.iter().copied()));

    let range = 1usize..4;
    assert!(range.len() == 3 && !range.is_empty());
    assert!(range.contains(&1) && !range.contains(&4));
}

fn strings() {
    let text: &str = "aé";
    let mut bytes = (&&text).bytes();
    assert!(bytes.next().unwrap() == b'a');
    assert!(bytes.next_back().unwrap() == 0xa9u8);
    assert!(bytes.next().unwrap() == 0xc3u8);
    assert!(bytes.next().is_none());
    assert!((*text).bytes().count() == 3);
    assert!("123".bytes().all(|b| b.is_ascii_digit()));
    let empty = String::new();
    assert!(empty.as_str() == "");
    let owned = "é".to_owned();
    assert!(owned.as_str() == "é");
    let from = String::from("blaze");
    assert!(from.as_str() == "blaze");
    let converted: String = "rust".into();
    assert!(converted.as_str() == "rust");
    let mut formatted = String::new();
    assert!(core::fmt::write(&mut formatted, format_args!("{}", 4u8)).is_ok());
    assert!(formatted.as_str() == "4");
    assert!('F'.to_digit(16).unwrap() == 15);
    assert!('F'.to_digit(10).is_none());
}

struct LocalValue<T>(T);

impl<T: Copy> LocalValue<T> {
    fn get(&self) -> T {
        self.0
    }

    fn read(value: &LocalValue<T>) -> T {
        value.0
    }
}

thread_local! {
    static COUNT: core::cell::Cell<u64> = core::cell::Cell::new(7u64);
    static VALUE: LocalValue<u64> = LocalValue(9u64);
}

fn options_and_traits() {
    let result: Result<u64, u64> = Err(5u64);
    assert!(result.err().unwrap() == 5);
    let mut value = 2u64;
    let mut opt = Some(&mut value);
    *opt.as_deref_mut().unwrap() = 3;
    assert!(*opt.as_deref().unwrap() == 3);
    let missing: Option<u64> = None;
    assert!(missing.unwrap_or_else(|| 6u64) == 6);

    let observed = COUNT.try_with(|cell| cell.get()).unwrap();
    let borrowed: &u64 = observed.borrow();
    assert!(borrowed.eq(&7u64) && borrowed.ne(&8u64));
    assert!(COUNT.with(::core::cell::Cell::take) == 7);
    assert!(COUNT.try_with(::core::cell::Cell::get).unwrap() == 0);
    assert!(VALUE.with(LocalValue::get) == 9);
    assert!(VALUE.try_with(LocalValue::read).unwrap() == 9);

    let mut wrapped = core::mem::ManuallyDrop::new(11u64);
    assert!(unsafe { core::mem::ManuallyDrop::take(&mut wrapped) } == 11);
    let mut disposable = core::mem::ManuallyDrop::new(String::from("drop"));
    unsafe { core::mem::ManuallyDrop::<String>::drop(&mut disposable) };
}

fn arrays_and_integers() {
    let bytes: &[u8] = &[1, 2, 3];
    let mut array: [u8; 3] = bytes.try_into().unwrap();
    let slice: &mut [u8] = &mut array[..];
    slice.reverse();
    assert!(array == [3u8, 2, 1]);
    assert!(array.cmp(&[3u8, 3, 0]) == Ordering::Less);
    assert!(20i128.clamp(-1i128, 9i128) == 9i128);
    assert!(i128::MIN.abs_diff(i128::MAX) == u128::MAX);
    assert!(i128::MIN.wrapping_div(-1i128) == i128::MIN);
    assert!(i128::MIN.wrapping_rem(-1i128) == 0i128);
    assert!((-20i128).wrapping_rem(3i128) == -2i128);
}

fn main() {
    iterators();
    strings();
    options_and_traits();
    arrays_and_integers();
}
