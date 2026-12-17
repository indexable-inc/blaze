use core::borrow::Borrow;
use core::cmp::Ordering;

#[derive(Clone, Copy, PartialEq, Eq)]
struct Bytes([u8; 3]);

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Rank(u32, u32);

impl From<u32> for Rank {
    fn from(value: u32) -> Self { Rank(1, value) }
}

impl From<i32> for Rank {
    fn from(value: i32) -> Self { Self::from(value.unsigned_abs()) }
}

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
    let reversed = data.iter().rev();
    assert!(reversed.len() == 3);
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
    assert!(" é \t\r\n".trim_end_matches(|c: char| c.is_ascii_whitespace()) == " é");
    assert!("\t \n".trim_end_matches(|c: char| c.is_ascii_whitespace()) == "");
    assert!("é\u{a0}".trim_end_matches(|c: char| c.is_ascii_whitespace()) == "é\u{a0}");
    let empty = String::new();
    assert!(empty.as_str() == "");
    let owned = "é".to_owned();
    assert!(owned.len() == 2);
    assert!(owned.as_str() == "é");
    let from = String::from("blaze");
    assert!(from.as_str() == "blaze");
    let multiline = String::from("first\nsecond");
    let mut lines = multiline.lines();
    assert!(lines.next() == Some("first"));
    assert!(lines.next() == Some("second"));
    assert!(lines.next().is_none());
    assert!((&multiline).starts_with("first"));
    assert!(String::from("  trimmed ").trim() == "trimmed");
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

type Shelf<T> = &'static std::thread::LocalKey<core::cell::Cell<T>>;

trait Slot: Sized + 'static {
    const SHELF: Shelf<Self>;
}

impl Slot for u64 {
    const SHELF: Shelf<Self> = &COUNT;
}

fn read_slot<T: Slot + Copy>() -> T {
    T::SHELF.try_with(|cell| cell.get()).unwrap()
}

fn options_and_traits() {
    assert!(Some([9u8; 3]).map(Bytes).unwrap().0[2] == 9);
    let no_bytes: Option<[u8; 3]> = None;
    assert!(no_bytes.map(Bytes).is_none());
    let result: Result<u64, u64> = Err(5u64);
    assert!(result.err().unwrap() == 5);
    let mut value = 2u64;
    let mut opt = Some(&mut value);
    *opt.as_deref_mut().unwrap() = 3;
    assert!(*opt.as_deref().unwrap() == 3);
    let missing: Option<u64> = None;
    assert!(missing.unwrap_or_else(|| 6u64) == 6);

    assert_eq!(read_slot::<u64>(), 7u64);
    let observed = COUNT.try_with(|cell| cell.get()).unwrap();
    let borrowed: &u64 = observed.borrow();
    assert!(borrowed.eq(&7u64) && borrowed.ne(&8u64));
    assert!(COUNT.with(::core::cell::Cell::take) == 7);
    assert_eq!(read_slot::<u64>(), 0u64);
    assert!(COUNT.try_with(::core::cell::Cell::get).unwrap() == 0);
    assert!(VALUE.with(LocalValue::get) == 9);
    assert!(VALUE.try_with(LocalValue::read).unwrap() == 9);

    let mut wrapped = core::mem::ManuallyDrop::new(11u64);
    assert!(unsafe { core::mem::ManuallyDrop::take(&mut wrapped) } == 11);
    let mut disposable = core::mem::ManuallyDrop::new(String::from("drop"));
    unsafe { core::mem::ManuallyDrop::<String>::drop(&mut disposable) };
}

fn arrays_and_integers() {
    let low = Rank(1, 7);
    let high = Rank(1, 9);
    assert!(high.min(low).1 == 7);
    assert!(low.max(high).1 == 9);
    let limit = 8u32;
    assert!(low.max(high).min(limit.into()).1 == 8);
    let signed = -9i32;
    assert!(Rank::from(signed).1 == 9);
    assert!(Rank(0, 10).clamp(low, high).1 == 7);
    assert!(Rank(2, 0).clamp(low, high).1 == 9);
    assert!(Rank(1, 8).clamp(low, high).1 == 8);
    assert!(9usize.ilog2() == 3u32);
    assert!(u128::MAX.ilog2() == 127u32);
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

fn checked_integer_methods() {
    assert!(20i64.checked_rem(3i64).unwrap() == 2i64);
    assert!((-20i64).checked_rem(3i64).unwrap() == -2i64);
    assert!(20i64.checked_rem(-3i64).unwrap() == 2i64);
    assert!((-20i64).checked_rem(-3i64).unwrap() == -2i64);
    assert!(0i64.checked_rem(3i64).unwrap() == 0i64);
    assert!(20i64.checked_rem(0i64).is_none());
    assert!(0i64.checked_rem(0i64).is_none());
    assert!(i64::MIN.checked_rem(-1i64).is_none());
    assert!(20u64.checked_rem(3u64).unwrap() == 2u64);
    assert!(u64::MAX.checked_rem(2u64).unwrap() == 1u64);
    assert!(0u64.checked_rem(3u64).unwrap() == 0u64);
    assert!(20u64.checked_rem(0u64).is_none());
    assert!(0u64.checked_rem(0u64).is_none());

    assert!(20i64.checked_div_euclid(3i64).unwrap() == 6i64);
    assert!((-20i64).checked_div_euclid(3i64).unwrap() == -7i64);
    assert!(20i64.checked_div_euclid(-3i64).unwrap() == -6i64);
    assert!((-20i64).checked_div_euclid(-3i64).unwrap() == 7i64);
    assert!((-21i64).checked_div_euclid(3i64).unwrap() == -7i64);
    assert!((-21i64).checked_div_euclid(-3i64).unwrap() == 7i64);
    assert!(0i64.checked_div_euclid(-3i64).unwrap() == 0i64);
    assert!(20i64.checked_div_euclid(0i64).is_none());
    assert!(i64::MIN.checked_div_euclid(-1i64).is_none());
    assert!((-20i128).checked_div_euclid(3i128).unwrap() == -7i128);
    assert!((-20i128).checked_div_euclid(-3i128).unwrap() == 7i128);
    assert!(20i128.checked_div_euclid(0i128).is_none());
    assert!(i128::MIN.checked_div_euclid(-1i128).is_none());
}

fn string_replace() {
    assert!("a_b".replace('_', "").as_str() == "ab");
    assert!(u32::from_str_radix(&"f_f".replace('_', ""), 16).unwrap() == 255u32);
    assert!("blaze blaze".replace("blaze", "rust").as_str() == "rust rust");
    assert!("aaaaa".replace("aa", "b").as_str() == "bba");
    assert!("blaze".replace("rust", "x").as_str() == "blaze");
    assert!("banana".replace("na", "").as_str() == "ba");
    assert!("aéé".replace("é", "界").as_str() == "a界界");
    assert!("aé".replace("", "-").as_str() == "-a-é-");
    assert!("aé".replace("", "").as_str() == "aé");
    assert!("".replace("", "-").as_str() == "-");
    assert!("".replace("a", "-").as_str() == "");
}

enum CfgArm {
    #[cfg(any())]
    Disabled,
    NoMacroToolchain,
}

fn cfg_disabled_match_arms() {
    let kept = match CfgArm::NoMacroToolchain {
        #[cfg(any())]
        CfgArm::Disabled => { { missing_disabled_block() } }
        CfgArm::NoMacroToolchain => 7u8,
    };
    assert!(kept == 7);

    let kept = match 1u8 {
        #[cfg(any())]
        0 => { missing_disabled_block() },
        1 => 9u8,
        _ => 0u8,
    };
    assert!(kept == 9);

    // The entire expression after the block must also be removed.
    let kept = match 1u8 {
        #[cfg(any())]
        0 => { missing_value() }.missing_method(),
        #[cfg(any())]
        0 => { missing_array() }[missing_index()],
        #[cfg(any())]
        0 => { missing_function() }(missing_argument()),
        #[cfg(any())]
        0 => { missing_result() }?,
        #[cfg(any())]
        0 => { missing_value() } + missing_rhs(),
        #[cfg(any())]
        0 => { missing_value() } < missing_rhs(),
        #[cfg(any())]
        0 => { missing_value() } as MissingType,
        1 => 11u8,
        _ => 0u8,
    };
    assert!(kept == 11);
}

fn finish_one(x: u32) -> u32 {
    fn finish(x: u32) -> u32 { x + 1 }
    finish(x)
}

fn finish_pair(x: u32, y: u32) -> u32 {
    fn finish(x: u32, y: u32) -> u32 { x + y }
    finish(x, y)
}

#[derive(Debug)]
struct View {
    x: u32,
}

struct ShowView(u32);

impl core::fmt::Display for ShowView {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Debug::fmt(&View { x: self.0 }, f)
    }
}

fn main() {
    assert!(finish_one(2) == 3);
    assert!(finish_pair(2, 5) == 7);
    assert!(ShowView(9).to_string().as_str() == "View { x: 9 }");
    iterators();
    strings();
    options_and_traits();
    arrays_and_integers();
    checked_integer_methods();
    string_replace();
    cfg_disabled_match_arms();
}
