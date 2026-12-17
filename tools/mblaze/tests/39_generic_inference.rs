struct KestrelParcel<T> {
    payload: T,
}

impl<T: Copy> KestrelParcel<T> {
    fn first(items: &[T]) -> Self {
        Self { payload: items[0] }
    }

    fn pack(payload: T) -> Self {
        Self { payload }
    }

    fn read(&self) -> T {
        self.payload
    }

    fn relay<U>(&self, next: U) -> U {
        next
    }

    fn get_or_insert_with<F: FnOnce() -> T>(&self, slot: &mut Option<T>, make: F) -> T {
        match *slot {
            Some(value) => value,
            None => {
                let value = make();
                *slot = Some(value);
                value
            }
        }
    }

    fn with_parsed<U, F: FnOnce(T) -> U>(&self, parse: F) -> U {
        parse(self.payload)
    }
}

type TernAlias<T> = KestrelParcel<T>;

trait BasaltStamp {
    const MARK: u32 = 47u32;
}

impl<T> BasaltStamp for KestrelParcel<T> {}

struct GuardSlot<T> {
    payload: Option<T>,
}

impl<T> GuardSlot<T> {
    fn empty() -> Self {
        Self { payload: None }
    }

    fn finish(self) {}

    fn put(&mut self, value: T) {
        self.payload = Some(value);
    }

    fn occupied(&self) -> bool {
        self.payload.is_some()
    }

    fn push(&mut self, value: KestrelParcel<T>) {
        self.put(value.payload);
    }
}

fn vacant<T>() -> GuardSlot<T> {
    GuardSlot::empty()
}

fn try_vacant<T>() -> Result<GuardSlot<T>, u8> {
    Ok(GuardSlot::empty())
}

fn check_factory_inference() -> Result<(), u8> {
    let (mut left, mut right) = { (GuardSlot::empty(), GuardSlot::empty()) };
    left.put(1u32);
    right.put(true);
    assert!(left.payload == Some(1u32));
    assert!(right.payload == Some(true));
    let mut carried = {
        let inner = GuardSlot::empty();
        inner
    };
    carried.put(7u16);
    assert!(carried.payload == Some(7u16));
    let mut slot = vacant();
    let mut set = |n: u32| slot.put(n);
    set(3u32);
    assert!(slot.payload == Some(3u32));
    let mut next = try_vacant()?;
    next.put(());
    assert!(next.payload.is_some());
    Ok(())
}

struct CallbackGuard<T, F: FnOnce(T)> {
    value: T,
    release: F,
}

impl<T, F: FnOnce(T)> CallbackGuard<T, F> {
    fn new(value: T, release: F) -> Self {
        Self { value, release }
    }

    fn dismiss(guard: Self) -> T {
        guard.value
    }
}

fn release_pair(_: (GuardSlot<u64>, u8)) {}

struct Producer {}
impl Producer {
    fn produce<T, F: Fn(usize) -> T>(&self, f: F, dst: &mut GuardSlot<T>) {
        dst.put(f(5));
    }
}

enum Factory { Inline }
impl Factory {
    fn run<T>(f: impl Fn(usize) -> T) -> T { f(2) }
}

fn check_output_slot() {
    let mut slot = GuardSlot::empty();
    Producer {}.produce(|i| Factory::run(|j| {
        let item = GuardSlot { payload: Some(i + j) };
        CallbackGuard::new(item, GuardSlot::finish)
    }), &mut slot);
    let inner = CallbackGuard::dismiss(slot.payload.unwrap());
    assert!(inner.payload == Some(7usize));
}

fn check_guard_inference() {
    let val = GuardSlot { payload: Some(17u32) };
    let drop_guard = DropGuard::new(val, GuardSlot::finish);
    assert!(DropGuard::dismiss(drop_guard).payload.is_some());

    let val = GuardSlot { payload: Some(5u32) };
    let guard = CallbackGuard::new(val, GuardSlot::finish);
    assert!(CallbackGuard::dismiss(guard).payload.is_some());

    let guard = CallbackGuard::new(GuardSlot::empty(), |x: GuardSlot<u16>| x.finish());
    assert!(CallbackGuard::dismiss(guard).payload.is_none());

    let guard = CallbackGuard::new((GuardSlot::empty(), 0u8), release_pair as fn(_));
    assert!(CallbackGuard::dismiss(guard).0.payload.is_none());
}

struct Global {
    tag: u32,
}

struct MyVec<T, A = Global> {
    value: Option<T>,
    allocator: A,
    capacity: usize,
    length: usize,
}

type AliasVec<T> = MyVec<T>;

impl<T, A> MyVec<T, A> {
    fn new_in(allocator: A) -> Self {
        Self::with_capacity_in(0usize, allocator)
    }

    fn with_capacity_in(capacity: usize, allocator: A) -> Self {
        Self {
            value: None,
            allocator,
            capacity,
            length: 0usize,
        }
    }

    fn push(&mut self, value: T) {
        self.value = Some(value);
        self.length += 1usize;
    }

    fn resize(&mut self, length: usize, value: T) {
        self.value = Some(value);
        self.length = length;
    }
}

fn guard<T>(value: T, _: Global) -> T {
    value
}

impl Global {
    const EMPTY: Self = Self { tag: 0u32 };
}

fn fill_fixed<U>(values: &mut MyVec<u32>, _: U) {
    values.push(29u32);
}

fn check_vec_inference() {
    let mut from_const = MyVec::new_in(Global::EMPTY);
    from_const.resize(1usize, Global::EMPTY);
    assert!(from_const.value.unwrap().tag == 0u32);

    let mut from_param = MyVec::new_in(Global::EMPTY);
    fill_fixed(&mut from_param, true);
    assert!(from_param.value.unwrap() == 29u32);

    let mut direct = MyVec::new_in(Global { tag: 7u32 });
    direct.push(17u32);
    assert!(direct.value.unwrap() == 17u32);
    assert!(direct.capacity == 0usize);
    assert!(direct.length == 1usize);
    assert!(direct.allocator.tag == 7u32);

    let mut aliased = guard(
        AliasVec::with_capacity_in(5usize, Global { tag: 9u32 }),
        Global { tag: 9u32 },
    );
    aliased.resize(3usize, 23u16);
    assert!(aliased.value.unwrap() == 23u16);
    assert!(aliased.capacity == 5usize);
    assert!(aliased.length == 3usize);
    assert!(aliased.allocator.tag == 9u32);
}

unsafe impl core::alloc::Allocator for Global {
    fn allocate(&self, layout: core::alloc::Layout)
        -> Result<core::ptr::NonNull<[u8]>, core::alloc::AllocError>
    {
        alloc::alloc::Global.allocate(layout)
    }

    unsafe fn deallocate(&self, ptr: core::ptr::NonNull<u8>, layout: core::alloc::Layout) {
        unsafe { alloc::alloc::Global.deallocate(ptr, layout) }
    }
}

struct Refuse;

// SAFETY: this test allocator never hands out storage.
unsafe impl core::alloc::Allocator for Refuse {
    fn allocate(&self, _: core::alloc::Layout)
        -> Result<core::ptr::NonNull<[u8]>, core::alloc::AllocError>
    {
        Err(core::alloc::AllocError)
    }

    unsafe fn deallocate(&self, _: core::ptr::NonNull<u8>, _: core::alloc::Layout) {
        panic!("no block was allocated");
    }
}

fn check_prelude_vec_allocator() {
    let values: alloc::vec::Vec<u16, Global> = alloc::vec::Vec::new_in(Global { tag: 11u32 });
    assert!(values.is_empty());
    assert!(values.allocator().tag == 11u32);
    let mut values: alloc::vec::Vec<u16, Refuse> = alloc::vec::Vec::new_in(Refuse);
    assert!(values.try_reserve_exact(0usize).is_ok());
    assert!(values.try_reserve_exact(usize::MAX).is_err());
    assert!(values.try_reserve_exact(2usize).is_err());
    assert_eq!(values.capacity(), 0usize);
    assert!(values.is_empty());
}

fn check_closure_inference() {
    let parcel = KestrelParcel::pack(41u32);
    let mut slot = None;
    let inserted = parcel.get_or_insert_with(&mut slot, || parcel.read() + 1u32);
    assert!(inserted == 42u32);
    match slot {
        Some(value) => assert!(value == 42u32),
        None => assert!(false),
    }
    let existing = parcel.get_or_insert_with(&mut slot, || 99u32);
    assert!(existing == 42u32);
    match slot {
        Some(value) => assert!(value == 42u32),
        None => assert!(false),
    }
    let parsed = parcel.with_parsed::<u32, _>(|value| value + 2u32);
    assert!(parsed == 43u32);
}

fn array_identity<T, const N: usize>(value: [T; N]) -> [T; N] {
    value
}

fn check_const_inference() {
    let bytes: [u8; 4] = [0u8; size_of::<KestrelParcel<u32>>()];
    assert!(bytes.len() == 4);

    let values = array_identity::<_, 4>([3u16, 5u16, 7u16, 11u16]);
    assert!(values[0usize] == 3u16);
    assert!(values[1usize] == 5u16);
    assert!(values[2usize] == 7u16);
    assert!(values[3usize] == 11u16);
}

enum KestrelJoin<T> {
    Value(T),
    Empty { code: u32 },
}

impl<T> KestrelJoin<T> {
    fn join<F: FnOnce() -> T>(make: F) -> Self {
        Self::Value(make())
    }
}

fn inferred_empty_join() -> KestrelJoin<u16> {
    KestrelJoin::Empty { code: 47u32 }
}

fn check_enum_inference() {
    let joined = KestrelJoin::join(|| 53u32);
    match joined {
        KestrelJoin::Value(value) => assert!(value == 53u32),
        KestrelJoin::Empty { code } => assert!(false),
    }
    match inferred_empty_join() {
        KestrelJoin::Empty { code } => assert!(code == 47u32),
        KestrelJoin::Value(value) => assert!(false),
    }

    for pass in 0u32..3u32 {
        let (joined, expected) = if pass == 0u32 {
            (KestrelJoin::Empty { code: 47u32 }, 47u32)
        } else if pass == 1u32 {
            (KestrelJoin::Value(53u16), 53u32)
        } else {
            continue;
        };
        match joined {
            KestrelJoin::Empty { code } => assert!(code == expected),
            KestrelJoin::Value(value) => assert!((value as u32) == expected),
        }
    }
}

fn first_or<T: Copy>(values: &[T], fallback: T) -> T {
    if values.is_empty() { fallback } else { values[0] }
}

fn check_branch_integer_inference(flag: bool, words: &[u32]) {
    let word = if flag { 0 } else { first_or(words, 1) };
    assert!(word == 13u32);

    let pair = if flag { None } else { Some((0, word)) };
    let concrete: Option<(u32, u32)> = pair;
    assert!(concrete == Some((0u32, 13u32)));
}

struct One<T>([T; 1]);

impl<'a, T> IntoIterator for &'a One<T> {
    type Item = &'a T;
    type IntoIter = core::slice::Iter<'a, T>;

    fn into_iter(self) -> Self::IntoIter {
        self.0.iter()
    }
}

impl<'a, T> IntoIterator for &'a mut One<T> {
    type Item = &'a mut T;
    type IntoIter = core::slice::IterMut<'a, T>;

    fn into_iter(self) -> Self::IntoIter {
        self.0.iter_mut()
    }
}

fn check_mutable_iterator() {
    let mut one = One([13u32]);
    for x in &mut one {
        *x += 1u32;
    }
    for x in &one {
        assert!(*x == 14u32);
    }
}

trait FieldList {}
impl FieldList for () {}
impl<T: FieldList> FieldList for (u8, T) {}

struct Fields<L>(L);
trait Layout { const PLAIN: bool; }
impl<L: FieldList> Layout for Fields<L> { const PLAIN: bool = true; }

type Four<T> = (u8, (u8, (u8, (u8, T))));
type Sixteen = Four<Four<Four<Four<()>>>>;

fn repeated_byte<const N: usize>(byte: u8) -> Option<[u8; N]> {
    Some([byte; N])
}

fn packet<const N: usize>() -> Result<[u8; N], u8> {
    repeated_byte(3).ok_or_else(|| 1)
}

fn width_of<T, const N: usize>(value: T, encode: impl Fn(T) -> Result<[u8; N], u8>) -> usize {
    encode(value).expect("encode").len()
}

fn numbered_slot<T>() -> Result<(usize, GuardSlot<T>), u8> {
    Ok((1, vacant()))
}

type SlotAlias<T> = GuardSlot<T>;
use core::ops::{Deref, DerefMut};
impl<T, F: FnOnce(T)> Deref for CallbackGuard<T, F> {
    type Target = T;
    fn deref(&self) -> &T { &self.value }
}
impl<T, F: FnOnce(T)> DerefMut for CallbackGuard<T, F> {
    fn deref_mut(&mut self) -> &mut T { &mut self.value }
}
fn empty_alias<T>() -> CallbackGuard<SlotAlias<T>, impl FnOnce(SlotAlias<T>)> {
    CallbackGuard::new(GuardSlot::<T>::empty(), |_| {})
}

fn check_tuple_factory() -> Result<(), u8> {
    let mut state = vacant();
    let mut later = empty_alias();
    state.put(later.occupied());
    later.put(17u32);
    assert!(state.payload == Some(false));
    let (number, mut slot) = numbered_slot()?;
    slot.put(17u16);
    assert!(number == 1 && slot.payload == Some(17u16));
    let mut copy = vacant();
    (|| {
        if let Some(GuardSlot { payload: Some(value) }) = Some(slot) {
            copy.put(value);
        }
    })();
    assert!(copy.payload == Some(17u16));
    Ok(())
}

fn check_byte_width_inference() {
    assert!(width_of(1u8, |byte| Ok([byte, byte, byte])) == 3);
    assert!(check_tuple_factory().is_ok());
    let small = match repeated_byte(2) {
        Some(bytes) => u16::from_be_bytes(bytes),
        None => 0,
    };
    assert!(small == 0x0202);
    assert!(packet().map(u32::from_le_bytes).expect("packet") == 0x03030303);
    let wide: [u8; 8] = packet().expect("wide");
    assert!(wide.len() == 8);
}

trait Projected<B> {
    type Output;
}

impl<B> Projected<B> for u32 {
    type Output = B;
}

fn with_projection<T: Projected<B>, B>(_: T, value: T::Output, _: B) -> T::Output {
    value
}

fn forward_option(mut f: impl FnMut(u32) -> Option<u32>) -> Option<u32> {
    Some(41u32).and_then(&mut f)
}

fn borrow_option(f: &impl Fn(u32) -> Option<u32>) -> Option<u32> {
    Some(41u32).and_then(f)
}

fn reduce_pair<V>(a: V, b: V, f: impl FnOnce(V, V) -> V) -> V {
    f(a, b)
}

const LANES: usize = 2;
struct Lane;
impl Lane {
    fn first<T>(self, values: &mut [T; LANES]) -> &mut T { &mut values[0] }
    fn vacant<T>(self) -> Result<GuardSlot<T>, u8> { Ok(GuardSlot::empty()) }
}

fn build_with<T>(f: impl FnOnce() -> Result<T, u8>) -> Result<T, u8> { f() }
struct Slots { slot: GuardSlot<u32> }

struct SpanPair<T> { low: T, high: T }

mod nested_prelude {
    trait Width { const WIDTH: usize; }
    impl Width for u16 { const WIDTH: usize = 2; }
    impl<T: Width> Width for Option<T> { const WIDTH: usize = 1 + T::WIDTH; }

    pub fn check() {
        assert!(Option::<u16>::WIDTH == 3);
        assert!(Option::<Option<u16>>::WIDTH == 4);
        let mut slot = None;
        for i in 0u16..2u16 {
            let value = match &mut slot {
                Some(value) => value,
                None => slot.insert(i),
            };
            *value += 1u16;
        }
        assert!(slot.unwrap() == 2u16);
    }
}

struct Registry<K, V> {
    row: Option<(K, V)>,
}

struct PendingRow<K, V> {
    key: K,
    value: Option<V>,
}

impl<K, V> Registry<K, V> {
    fn empty() -> Self { Self { row: None } }
    fn entry(&self, key: K) -> PendingRow<K, V> {
        PendingRow { key, value: None }
    }
}

impl<K, V> PendingRow<K, V> {
    fn modify(self, edit: impl FnOnce(&mut V)) -> Self {
        let mut row = self;
        if let Some(v) = row.value.as_mut() { edit(v); }
        row
    }

    fn insert(self, value: V) -> (K, V) { (self.key, self.value.unwrap_or(value)) }
}

fn main() {
    let rows = Registry::empty();
    let row = rows.entry(1u8).modify(|value| *value = None).insert(Some(2u32));
    assert!(row.0 == 1u8 && row.1 == Some(2u32));
    nested_prelude::check();
    let mut wrapper = GuardSlot::empty();
    wrapper.push(KestrelParcel::pack(37u16));
    assert!(wrapper.payload == Some(37u16));
    // The only constraint on the outer slot comes from a loop-local constructor.
    let mut slot = GuardSlot::empty();
    for word in core::iter::once("xyz").chain(core::iter::once("abc")) {
        let byte = KestrelParcel::first(word.as_bytes());
        slot.push(byte);
    }
    assert!(slot.payload == Some(97u8));
    let pair = SpanPair { low: 0, high: u32::MAX };
    assert!(pair.low == 0u32 && pair.high == u32::MAX);
    let mut lanes = [1u16, 2u16];
    *Lane.first(&mut lanes) = 7u16;
    assert!(lanes[0] == 7u16);
    let slots = build_with(|| Ok(Slots { slot: Lane.vacant()? }));
    assert!(slots.unwrap().slot.payload.is_none());
    let vec = MyVec::<u8, _>::new_in(15u16);
    assert!(vec.allocator == 15u16);
    let sum = reduce_pair(Ok(3u32), Ok(5u32), |a, b| {
        let x = a?;
        if x == 0 { return Err("zero"); }
        Ok(x + b?)
    });
    assert!(sum == Ok(8u32));
    assert!(with_projection(1u32, 29u16, 2u16) == 29u16);
    assert!(forward_option(|value| Some(value + 1u32)) == Some(42u32));
    assert!(borrow_option(&|value| Some(value + 1u32)) == Some(42u32));
    assert!(check_factory_inference().is_ok());
    check_byte_width_inference();
    // Each recursive obligation has a shorter tail, even past twelve fields.
    assert!(<Fields<Sixteen> as Layout>::PLAIN);
    // Infer the omitted receiver type arguments from associated call arguments.
    let parcel = KestrelParcel::pack(17u32);
    assert!(KestrelParcel::read(&parcel) == 17u32);

    // Infer the method's explicit placeholder independently of the receiver.
    assert!(parcel.relay::<_>(23u64) == 23u64);

    // Expand a generic alias before inferring its associated receiver arguments.
    let aliased: TernAlias<u16> = TernAlias::pack(31u16);
    assert!(aliased.read() == 31u16);

    // Infer a generic method value from its later invocation.
    let inspect = KestrelParcel::read;
    assert!(inspect(&aliased) == 31u16);

    // Use the trait's associated constant default without an impl override.
    assert!(KestrelParcel::<u8>::MARK == 47u32);

    check_guard_inference();
    check_output_slot();
    check_vec_inference();
    check_prelude_vec_allocator();
    check_closure_inference();
    check_const_inference();
    check_enum_inference();
    check_branch_integer_inference(false, &[13u32]);
    check_mutable_iterator();
}
