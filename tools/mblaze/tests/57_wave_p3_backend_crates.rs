// A crate-root re-export must not capture Layout in Allocator's default methods.
mod op {
    pub struct Layout;
}
pub use op::Layout;
use core::alloc::Allocator;

unsafe impl Allocator for Layout {
    fn allocate(&self, _: core::alloc::Layout)
        -> Result<core::ptr::NonNull<[u8]>, core::alloc::AllocError>
    {
        Err(core::alloc::AllocError)
    }

    unsafe fn deallocate(&self, _: core::ptr::NonNull<u8>, _: core::alloc::Layout) {
        unreachable!()
    }
}

trait Element {
    type Shape: ShapeLayout<Self>;
}

trait ShapeLayout<T> {
    const VALUE: usize;
}

trait List {}

impl List for () {}
impl<R: List> List for (u8, R) {}

type Four<R> = (u8, (u8, (u8, (u8, R))));
type Deep = Four<Four<Four<Four<()>>>>;

struct LayoutPair<T>(T);
struct Token;

impl Element for Token {
    type Shape = LayoutPair<Deep>;
}

impl<T, U: List> ShapeLayout<T> for LayoutPair<U> {
    const VALUE: usize = 7;
}

impl Token {
    const LEN: usize = 2;
    const VALUES: [u8; Self::LEN + 1] = [1, 2, 3];
}

fn length<T: Element>() -> usize {
    <T::Shape as ShapeLayout<T>>::VALUE
}

fn check_assoc_const_bounds() {
    assert_eq!(length::<Token>(), 7);
    assert_eq!(Token::VALUES[2], 3);
}

struct Payload(u32);

impl Payload {
    fn read(self) -> u32 {
        self.0
    }
}

struct Guard<T, F: FnOnce(T) -> u32> {
    value: T,
    finish: F,
}

impl<T, F: FnOnce(T) -> u32> Guard<T, F> {
    fn new(value: T, finish: F) -> Self {
        Self { value, finish }
    }

    fn run(self) -> u32 {
        (self.finish)(self.value)
    }
}

fn classify(width: u32) -> u32 {
    match width {
        128.. => 2,
        0 => 0,
        1..=127 => 1,
    }
}

fn signed_wide(value: i128) -> u32 {
    match value {
        i128::MIN => 1,
        ..0 => 2,
        0.. => 3,
    }
}

fn signed_narrow(value: i64) -> u32 {
    match value {
        ..-128 => 1,
        -128..=-1 => 2,
        0.. => 3,
    }
}

fn unsigned_wide(value: u128) -> u32 {
    match value {
        u128::MAX => 1,
        0 | 1..=127 => 2,
        128..=u128::MAX => 3,
    }
}

fn exactly_one(value: Option<u32>, count: usize) -> u32 {
    match (value, count) {
        (Some(v), 1) => v,
        (_, 0) => 0,
        (None, 1) | (_, 2..) => 2,
    }
}

fn bool_pair(value: Option<bool>, flag: bool) -> bool {
    match (value, flag) {
        (Some(true), b) => b,
        (Some(false), b) => !b,
        (None, _) => false,
    }
}

fn choose_value(value: u32) -> u32 {
    for i in 0u32..2u32 {
        let selected = if value == 0 {
            None
        } else if i > 0 {
            Some(value)
        } else {
            continue;
        };
        return selected.unwrap_or(7u32);
    }
    0
}

fn check_integer_coverage_and_partial_annotations() {
    assert_eq!(classify(0), 0);
    assert_eq!(classify(127), 1);
    assert_eq!(classify(u32::MAX), 2);
    assert_eq!(signed_narrow(i64::MIN), 1);
    assert_eq!(signed_narrow(-128i64), 2);
    assert_eq!(signed_narrow(i64::MAX), 3);
    assert_eq!(signed_wide(i128::MIN), 1);
    assert_eq!(signed_wide(-1i128), 2);
    assert_eq!(signed_wide(i128::MAX), 3);
    assert_eq!(unsigned_wide(u128::MAX), 1);
    assert_eq!(unsigned_wide(0), 2);
    assert_eq!(unsigned_wide(1u128 << 64), 3);
    assert_eq!(exactly_one(Some(7), 1), 7);
    assert_eq!(exactly_one(None, 1), 2);
    assert_eq!(exactly_one(Some(7), usize::MAX), 2);
    assert!(bool_pair(Some(false), false));
    assert_eq!(choose_value(0), 7);
    assert_eq!(choose_value(31), 31);

    let guard: Guard<Option<Payload>, _> =
        Guard::new(None, |value| match value {
            Some(payload) => payload.read(),
            None => 19u32,
        });
    assert_eq!(guard.run(), 19u32);
}

fn convert(slice: &[u8]) -> Result<[u8; 3], u8> {
    slice.try_into().map_err(|_| 7)
}

mod array_conversion {
    struct ArrayTail {
        tail: [u8; 3],
    }

    impl ArrayTail {
        fn from_bytes(bytes: &[u8]) -> Result<Self, u8> {
            let tail = bytes[1..].try_into().expect("tail");
            Ok(Self { tail })
        }
    }

    pub fn check() {
        let bytes: &[u8] = &[1, 2, 3, 4];
        let value = ArrayTail::from_bytes(bytes).unwrap();
        assert_eq!(value.tail, [2, 3, 4]);
        let wrong_length: Option<[u8; 3]> = bytes[..2].try_into().ok();
        assert!(wrong_length.is_none());
    }
}

fn check_results(results: &[Option<Result<(), u8>>]) -> Result<(), u8> {
    for result in results.iter().copied().flatten() {
        result?;
    }
    Ok(())
}

struct Rows(Vec<Result<u8, u8>>);

impl core::ops::Deref for Rows {
    type Target = Vec<Result<u8, u8>>;

    fn deref(&self) -> &Self::Target { &self.0 }
}

impl core::ops::DerefMut for Rows {
    fn deref_mut(&mut self) -> &mut Self::Target { &mut self.0 }
}

fn check_slice_iterator_callbacks() {
    let values = [1u8, 1, 2, 2, 1];
    let slice: &[u8] = &values;
    let mut groups = slice.chunk_by(|a, b| *a == *b);
    assert_eq!(groups.next().unwrap().len(), 2);
    assert_eq!(groups.next().unwrap().len(), 2);
    assert_eq!(groups.next().unwrap().len(), 1);
    assert!(groups.next().is_none());
    let mut runs = slice.chunk_by(|a, b| *a <= *b);
    assert_eq!(runs.next_back().unwrap().len(), 1);
    assert_eq!(runs.next().unwrap().len(), 4);
    assert!(runs.next_back().is_none());
    assert!(slice[..4].is_sorted_by_key(|x| (*x, true)));
    assert!(!slice.is_sorted_by_key(|x| (*x, true)));
    assert_eq!(slice.iter().rev().take_while(|x| **x >= 1).find(|x| **x > 1).unwrap(), &2);
    assert!(slice.iter().rev().take_while(|x| **x > 1).find(|_| true).is_none());
    let best = slice.iter().enumerate().filter(|(_, x)| **x > 1)
        .max_by_key(|(_, x)| (**x, true)).unwrap();
    assert_eq!(best.0, 3);
    assert_eq!(convert(&slice[..3]).unwrap()[2], 2);
    assert!(convert(slice).is_err());
    assert!(check_results(&[None, Some(Ok(()))]).is_ok());
    assert_eq!(check_results(&[None, Some(Err(3))]).err().unwrap(), 3);
    let mut rows = Rows(Vec::new());
    rows.resize(2, Ok(9));
    rows.resize(3, Err(4));
    assert_eq!(rows[1].unwrap(), 9);
    assert_eq!(rows[2].err().unwrap(), 4);
}

fn trim(bytes: &[u8]) -> &[u8] {
    bytes.trim_ascii()
}

fn check_neg_and_trim() {
    let bytes: &[u8] = b"  foo ";
    assert_eq!(bytes.trim_ascii_start().len(), 4);
    assert_eq!(bytes.trim_ascii_end().len(), 5);
    let radix = 16u32;
    assert_eq!(u128::from_str_radix("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF", radix).unwrap(), u128::MAX);
    assert!(u128::from_str_radix("100000000000000000000000000000000", radix).is_err());
    assert_eq!(i128::from_str_radix("-80000000000000000000000000000000", radix).unwrap(), i128::MIN);
    assert_eq!(i8::from_str_radix("-80", radix).unwrap(), i8::MIN);
    assert!(u8::from_str_radix("100", radix).is_err());
    assert!(i32::MIN.checked_neg().is_none());
    assert_eq!(i32::MIN.saturating_neg(), i32::MAX);
    assert_eq!((-42i64).checked_neg().unwrap(), 42i64);
    assert_eq!(42i8.saturating_neg(), -42i8);
    assert!(1u16.checked_neg().is_none());
    assert_eq!(0u32.checked_neg().unwrap(), 0u32);
    assert!(i128::MIN.checked_neg().is_none());
    assert_eq!(i128::MIN.saturating_neg(), i128::MAX);
    assert!(u128::MAX.checked_neg().is_none());
    assert_eq!(trim(b"").len(), 0);
    assert_eq!(trim(b" \t\r\n\x0c").len(), 0);
    let middle = trim(b" \x0bA \t");
    assert_eq!(middle.len(), 2);
    assert_eq!(middle[0], 11u8);
    assert_eq!(middle[1], 65u8);
}

fn check_peekable_next_if() {
    let rows = [(1usize, 10u8), (2, 20)];
    let mut it = rows.iter().peekable();
    let idx = 1usize;
    assert!(it.next_if(|entry| entry.0 != idx).is_none());
    assert_eq!(it.peek().unwrap().0, idx);
    let accepted = it.next_if(|entry| entry.0 == idx).map(|entry| entry.1);
    assert_eq!(accepted.unwrap(), 10);
    assert!(it.next_if(|_| false).is_none());
    assert_eq!(it.next().unwrap().1, 20);
    let mut calls = 0usize;
    assert!(it.next_if(|_| { calls += 1; true }).is_none());
    assert_eq!(calls, 0);

    let scores = [(1u8, 7u8), (2, 3), (3, 3), (4, 7)];
    let low = scores.iter().copied().enumerate()
        .filter(|&(i, _)| i < 4)
        .filter_map(|(_, row)| Some(row))
        .min_by_key(|&(_, score)| (score, 0usize));
    assert_eq!(low.unwrap().0, 2);
    let nested = scores.iter().copied().min_by_key(|&(i, score)| ((score, Reverse(i)), i));
    assert_eq!(nested.unwrap().0, 3);
    let high = scores.iter().max_by_key(|row| row.1);
    assert_eq!(high.unwrap().0, 4);
    assert!(scores.iter().take(0).min_by_key(|row| row.1).is_none());
}

struct Slot<T, A> {
    stored: Option<T>,
    owner: A,
}

impl<T, A> Slot<T, A> {
    fn empty(owner: A) -> Self {
        Self { stored: None, owner }
    }
}

struct Pair<A> {
    first: Slot<u32, A>,
    second: Slot<u16, A>,
}

fn filled(owner: u8) -> Slot<u16, u8> {
    Slot { stored: Some(11u16), owner }
}

struct Slots<'a> {
    data: &'a mut [Slot<u16, u8>; 2],
}

fn consume<const FLAG: bool>(slot: &mut Slot<u16, u8>) {
    if FLAG {
        slot.stored = Some(31);
    }
}

fn values() -> Option<[u32; 2]> {
    Some([7, 9])
}

fn total() -> Option<u32> {
    let [x, y] = values()?;
    Some(x + y)
}

fn check_nested_constructor_inference() {
    let pair = Pair { first: Slot::empty(1u8), second: filled(2u8) };
    assert_eq!(pair.second.stored.unwrap(), 11u16);
    let mut data = [Slot::empty(1u8), Slot::empty(2u8)];
    let slots = Slots { data: &mut data };
    assert_eq!(slots.data[1].owner, 2u8);
    let (x, slot) = if true { (3u32, Slot::empty(4u8)) } else { (5u32, filled(6u8)) };
    assert_eq!(x, 3u32);
    assert_eq!(slot.owner, 4u8);
    let mut later = Slot::empty(7u8);
    consume::<true>(&mut later);
    assert_eq!(later.stored.unwrap(), 31u16);
    assert_eq!(total().unwrap(), 16u32);
}

fn sub<T>(s: &[T], start: usize) -> &[T] { &s[start..] }

fn count(rows: &[(u32, u32)], pos: Option<usize>) -> usize {
    let rest = match pos {
        None => &[],
        Some(start) => sub(rows, start),
    };
    rest.len()
}

fn combine<T: Copy>(x: T, y: T, f: impl Fn(T, T) -> T) -> T { f(x, y) }

fn check_iterator_inference() {
    assert_eq!(combine(u64::MAX, 2u64, u64::saturating_add), u64::MAX);
    let rows = [(1u32, 2u32), (3, 4)];
    assert_eq!(count(&rows, None), 0);
    assert_eq!(count(&rows, Some(1)), 1);
    let bits = [8u8, 9];
    let hint = rows.iter().zip(bits).find_map(|(&row, bit)| (row.0 > 1).then_some(bit));
    let owned: Option<u8> = hint;
    assert_eq!(owned.unwrap(), 9);
    let mut best = None;
    let mut i = 0usize;
    while i < rows.len() {
        let key = (rows[i].0 != 0, rows[i].1);
        if best.is_none_or(|(prev, _)| key > prev) {
            best = Some((key, i));
        }
        i += 1;
    }
    assert_eq!(best.unwrap().1, 1);
}

struct Row {
    key: u32,
}

struct Batch<A> {
    tag: A,
    values: [Option<u128>; 2],
}

fn put<T>(dst: &mut [T], value: T) {
    dst[0] = value;
}

fn pair<T: Copy>(value: T) -> [T; 2] {
    [value; 2]
}

fn check_iterator_inferred_layout() {
    let table = [(false, 3), (true, 7)];
    let got = table.iter().find(|x| x.0).map(|&(_, key)| Row { key });
    assert_eq!(got.unwrap().key, 7);
    let accept = |index: u32| index > 0;
    assert_eq!((0..4).filter(|&i| accept(i)).count(), 3);
    let mut slots = [None; 2];
    for (slot, value) in slots.iter_mut().zip([8u16, 9]) {
        *slot = Some(value);
    }
    assert_eq!(slots[1].unwrap(), 9);
    let mut masks = [0; 2];
    for (&value, mask) in [2u32, 4].iter().zip(masks.iter_mut()) {
        *mask = value;
    }
    assert_eq!(masks[1], 4);
    let mut direct = [None; 2];
    put(&mut direct, Some(11u32));
    assert_eq!(direct[0].unwrap(), 11);
    let mut values = pair(None);
    put(&mut values, Some(17u128));
    let batch = Batch { tag: 3u8, values };
    assert_eq!(batch.values[0].unwrap(), 17);
}

trait Bytes {
    fn same(&self, key: &[u8; 4]) -> bool;
    fn replace(&mut self, value: [u8; 4]);
}

impl Bytes for [u8; 4] {
    fn same(&self, key: &[u8; 4]) -> bool {
        self == key
    }
    fn replace(&mut self, value: [u8; 4]) {
        // SAFETY: self exclusively borrows storage for exactly one array.
        unsafe { core::ptr::write_unaligned(self as *mut [u8; 4], value); }
    }
}

fn replace_unit(stored: &mut (), combine: fn((), ()) -> (), value: ()) {
    *stored = combine(*stored, value);
}

fn combine_units(_: (), _: ()) {}

fn check_array_receiver() {
    let mut slot = ();
    replace_unit(&mut slot, combine_units, ());
    let mut bytes = [0u8; 4];
    let key = [1u8, 2u8, 3u8, 4u8];
    assert!(!bytes.same(&key));
    bytes.replace(key);
    assert!([1u8, 2u8, 3u8, 4u8].same(&key));
    let borrowed = &bytes;
    assert!(borrowed.same(&key));
}

enum Choice {
    Stop,
    Single,
    Pair(u32),
}

fn choice_score(choice: &&Choice) -> u32 {
    let (first, second) = match choice {
        Choice::Stop => return 0,
        Choice::Single => (1u32, None),
        Choice::Pair(n) => (2u32, Some(*n)),
    };
    first + second.unwrap_or(0)
}

fn read_token() -> u32 using token: u32 {
    token
}

fn shadowed(token: u32) -> u32 using token: u32 {
    let read = || token;
    read() + read_token()
}

fn check_cfg_arm_boundaries() {
    let value = 1u32;
    let literal = match value {
        #[cfg(feature = "__mblaze_disabled_p3__")]
        0 => { false }
        1 => true,
        _ => false,
    };
    let tuple = match (value, value) {
        #[cfg(feature = "__mblaze_disabled_p3__")]
        (0, _) => { false }
        (1, _) => true,
        _ => false,
    };
    let reference = match &value {
        #[cfg(feature = "__mblaze_disabled_p3__")]
        &0 => { false }
        &1 => true,
        _ => false,
    };
    assert!(literal && tuple && reference);
}

fn check_match_layout() {
    with token = 9u32 {
        assert_eq!(shadowed(3), 18);
    }
    let choices = [Choice::Stop, Choice::Single, Choice::Pair(7)];
    let simple = choices.iter().filter(|c| matches!(c, Choice::Stop | Choice::Single));
    assert_eq!(simple.count(), 2);
    assert_eq!(choice_score(&&Choice::Stop), 0);
    assert_eq!(choice_score(&&Choice::Single), 1);
    assert_eq!(choice_score(&&Choice::Pair(7)), 9);
}

enum Edge {
    Left,
    Right,
}

fn index(pair: Option<(u32, u32)>) -> u32 {
    match pair {
        Some((side, base)) => side + base,
        None => 0,
    }
}

fn choose_edge(enabled: bool, edge: Edge, base: u32) -> u32 {
    let pair = if enabled {
        match edge {
            Edge::Left => Some((0, base)),
            Edge::Right => Some((1, base)),
        }
    } else {
        None
    };
    index(pair)
}

fn check_enum_tuple_inference() {
    assert_eq!(choose_edge(true, Edge::Left, 20), 20);
    assert_eq!(choose_edge(true, Edge::Right, 20), 21);
    assert_eq!(choose_edge(false, Edge::Right, 20), 0);
}

struct Entry {
    value: i32,
}

const ENTRIES: [&Entry; 2] = [
    &Entry { value: 17 },
    &Entry { value: 25 },
];

fn check_const_pointer_array() {
    assert_eq!(ENTRIES[0].value, 17);
    assert_eq!(ENTRIES[1].value, 25);
}

type CapVec<T> = Slot<T, usize>;

impl<T> Slot<T, usize> {
    fn push(&mut self, value: T) { self.stored = Some(value); }
}

struct LinearGuard<V, F: FnOnce(V)> {
    value: V,
    release: F,
}

impl<V, F: FnOnce(V)> LinearGuard<V, F> {
    fn new(value: V, release: F) -> Self {
        Self { value, release }
    }

    fn finish(self) {
        let release = self.release;
        release(self.value);
    }
}

impl<V, F: FnOnce(V)> core::ops::Deref for LinearGuard<V, F> {
    type Target = V;
    fn deref(&self) -> &V { &self.value }
}

impl<V, F: FnOnce(V)> core::ops::DerefMut for LinearGuard<V, F> {
    fn deref_mut(&mut self) -> &mut V { &mut self.value }
}

fn linear_guard_deref() {
    let mut values = LinearGuard::new(CapVec::empty(0usize), |v| {
        assert_eq!(v.stored.unwrap(), 67u32);
    });
    values.push(67u32);
    assert_eq!((*values).stored.unwrap(), 67u32);
    values.finish();
}

trait Source {
    type Item;
    fn get(&self) -> Self::Item;
}

impl Source for Payload {
    type Item = u32;
    fn get(&self) -> u32 { self.0 }
}

fn read_source(source: &dyn Source<Item = u32>) -> u32 {
    source.get()
}

fn check_backend_adapters() {
    assert_eq!(read_source(&Payload(42)), 42);
    let empty: &[u8] = &[][..];
    assert!(empty.is_empty());

    let success: Option<Result<u32, u8>> = Some(Ok(7));
    let failure: Option<Result<u32, u8>> = Some(Err(3));
    let absent: Option<Result<u32, u8>> = None;
    assert_eq!(failure.transpose().err().unwrap(), 3);
    assert!(absent.transpose().unwrap().is_none());

    let offset = 2u32;
    let add = |x: u32| x + offset;
    let result: Result<u32, u8> = Ok(7);
    assert_eq!(result.map(add).unwrap(), 9);
    assert_eq!(success.transpose().unwrap().map(&add).unwrap(), 9);
}

fn main() {
    assert!(Layout.allocate_zeroed(core::alloc::Layout::new::<u8>()).is_err());
    linear_guard_deref();
    check_backend_adapters();
    check_assoc_const_bounds();
    check_integer_coverage_and_partial_annotations();
    array_conversion::check();
    check_slice_iterator_callbacks();
    check_neg_and_trim();
    check_peekable_next_if();
    check_nested_constructor_inference();
    check_iterator_inference();
    check_iterator_inferred_layout();
    check_array_receiver();
    check_match_layout();
    check_cfg_arm_boundaries();
    check_enum_tuple_inference();
    check_const_pointer_array();
}
