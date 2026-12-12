struct KestrelParcel<T> {
    payload: T,
}

impl<T: Copy> KestrelParcel<T> {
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

fn check_prelude_vec_allocator() {
    let values: alloc::vec::Vec<u16, Global> = alloc::vec::Vec::new_in(Global { tag: 11u32 });
    assert!(values.is_empty());
    assert!(values.allocator().tag == 11u32);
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

fn main() {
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
    check_vec_inference();
    check_prelude_vec_allocator();
    check_closure_inference();
    check_const_inference();
    check_enum_inference();
    check_branch_integer_inference(false, &[13u32]);
    check_mutable_iterator();
}
