// Omitted associated-call owner arguments must survive wrappers and later uses.
use core::ops::{Deref, DerefMut, Index, IndexMut};
use cap::Vec as CapVec;

struct Slots<T, I> {
    value: Option<T>,
    index: core::marker::PhantomData<I>,
}

type Buffer<T> = Slots<T, usize>;

mod cap {
    use super::Slots;

    pub type Vec<T> = Slots<T, usize>;
}

impl<T> Slots<T, usize> {
    fn new() -> Self {
        Self { value: None, index: core::marker::PhantomData }
    }

    fn with_capacity(_capacity: usize) -> Self {
        Self::new()
    }

    fn try_new() -> Result<Self, u8> {
        Ok(Self::new())
    }

    fn optional() -> Option<Self> { Some(Self::new()) }

    fn push(&mut self, value: T) {
        self.value = Some(value);
    }

    fn first(&self) -> T where T: Copy {
        self.value.unwrap()
    }

    fn try_with_capacity(capacity: usize) -> Result<Self, u8> {
        Ok(Self::with_capacity(capacity))
    }

    fn try_push(&mut self, value: T) -> Result<(), u8> {
        self.push(value);
        Ok(())
    }

    fn extend_from_iter(&mut self, values: impl Iterator<Item = T>) {
        for value in values {
            self.push(value);
        }
    }

    fn from_iter_in(values: impl Iterator<Item = T>, _token: u8) -> Self {
        let mut out = Self::new();
        out.extend_from_iter(values);
        out
    }
}

impl<T, I> Index<usize> for Slots<T, I> {
    type Output = T;
    fn index(&self, index: usize) -> &T {
        assert_eq!(index, 0usize);
        self.value.as_ref().unwrap()
    }
}

impl<T, I> IndexMut<usize> for Slots<T, I> {
    fn index_mut(&mut self, index: usize) -> &mut T {
        assert_eq!(index, 0usize);
        self.value.as_mut().unwrap()
    }
}

struct Guarded<V>(V);

fn guard_vec<T>(value: Buffer<T>, _token: u8) -> Guarded<Buffer<T>> {
    Guarded(value)
}

fn guard<V>(value: V) -> Guarded<V> {
    Guarded(value)
}

struct Slot<T> {
    value: Option<T>,
}

impl<T: Copy> Slot<T> {
    fn new() -> Self {
        Self { value: None }
    }

    fn push(&mut self, value: T) {
        self.value = Some(value);
    }

    fn first(&self) -> T {
        self.value.unwrap()
    }
}

struct FixedState;

struct Map<K, V, S = FixedState> {
    value: Option<(K, V)>,
    state: core::marker::PhantomData<S>,
}

impl<K, V> Map<K, V, FixedState> {
    fn new() -> Self {
        Self { value: None, state: core::marker::PhantomData }
    }
}

impl<K, V, S> Map<K, V, S> {
    fn insert(&mut self, key: K, value: V) {
        self.value = Some((key, value));
    }
}

impl<K: Copy, V: Copy, S> Map<K, V, S> {
    fn read(&self) -> V {
        self.value.unwrap().1
    }
}

fn borrowed_alias() -> u32 {
    let alloc = 0u8;
    let mut storage = guard_vec(with alloc = alloc { Buffer::new() }, alloc);
    let values = &mut storage.0;
    values.push(17u32);
    values.first()
}

fn cast_elements() -> usize {
    let mut values = Buffer::with_capacity(2);
    for index in 0..2usize {
        values.push(index as u32);
    }
    values.first() as usize
}

fn returned_wrapper() -> Guarded<Buffer<u32>> {
    let mut values = guard_vec(Buffer::new(), 0);
    values.0.push(19u32);
    values
}

fn typed_consumer(values: &Buffer<u32>) -> u32 {
    values.first()
}

fn contextual_borrow() -> u32 {
    let mut values = Buffer::new();
    values.push(23u32);
    typed_consumer(&values)
}

fn alias_constructors() {
    let mut qualified = cap::Vec::new();
    qualified.push(29u32);
    assert_eq!(qualified.first(), 29u32);

    let mut a = Buffer::with_capacity(1usize);
    a.push(31u16);
    assert_eq!(a.first(), 31u16);

    let mut imported = CapVec::new();
    imported.push(37u8);
    assert_eq!(imported.first(), 37u8);
}

fn direct_constructor() {
    let mut values = Slot::new();
    values.push(41u32);
    assert_eq!(values.first(), 41u32);
}

fn defaulted_map() {
    let mut map = Map::new();
    map.insert(7u8, 43u32);
    assert_eq!(map.read(), 43u32);
    let map_ref: &Map<u8, u32> = &map;
    assert_eq!(map_ref.read(), 43u32);
}

fn typed_borrow_alias() {
    let mut storage = guard(Buffer::new());
    let values: &mut Buffer<u32> = &mut storage.0;
    values.push(47u32);
    assert_eq!(values.first(), 47u32);
}

fn expected_type_array() {
    let mut values: [Guarded<Buffer<u32>>; 2] = core::array::from_fn(|_| guard(Buffer::new()));
    values[0usize].0.push(53u32);
    values[1usize].0.push(59u32);
    assert_eq!(values[0usize].0.first(), 53u32);
    assert_eq!(values[1usize].0.first(), 59u32);
}

fn matched_constructor() {
    let mut values = match Buffer::try_new() {
        Ok(values) => values,
        Err(_) => panic!("Buffer::try_new failed"),
    };
    values.push(61u32);
    assert_eq!(values.first(), 61u32);
}

// Small value containers keep these tests about inference, rather than allocation.
struct Frame {
    at: usize,
    to: usize,
    close: Option<u8>,
}

fn projected_with_borrow(start: u32, len: u32) {
    let mut storage = with token = 0u8 { guard((Buffer::new(), 0u8)) };
    let stack = &mut storage.0.0;
    stack.push((start, 0, len));
    let frame: (u32, u32, u32) = stack.first();
    assert_eq!(frame, (start, 0u32, len));
    assert_eq!(storage.0.1, 0u8);
}

fn struct_and_binary_lookahead(from: usize, to: usize, left: u64, right: u64) {
    let mut storage = guard(Buffer::new());
    let stack = &mut storage.0;
    stack.push(Frame { at: from + 1, to, close: None });
    // Frame is intentionally not Copy: inspecting the stored value must borrow it.
    assert_eq!(stack[0usize].at, from + 1);
    assert_eq!(stack[0usize].to, to);
    assert!(stack[0usize].close.is_none());

    let mut tuples = with token = 0u8 { Buffer::with_capacity(2 + 1) };
    tuples.push((left, left + right));
    assert_eq!(tuples.first(), (left, left + right));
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

impl<V, F: FnOnce(V)> Deref for LinearGuard<V, F> {
    type Target = V;
    fn deref(&self) -> &V { &self.value }
}

impl<V, F: FnOnce(V)> DerefMut for LinearGuard<V, F> {
    fn deref_mut(&mut self) -> &mut V { &mut self.value }
}

fn push_guarded(buffer: &mut Buffer<u32>) {
    buffer.push(67u32);
}

fn guarded_buffer<T>() -> LinearGuard<Buffer<T>, impl FnOnce(Buffer<T>)> {
    LinearGuard::new(Buffer::new(), |v| assert!(v.value.is_some()))
}

fn linear_guard_deref() {
    let mut guarded = guarded_buffer::<u32>();
    guarded.push(3u32);
    guarded.finish();
    let mut nested = LinearGuard::new(
        LinearGuard::new(Buffer::<u32>::with_capacity(1), |v: Buffer<u32>| {
            assert_eq!(v.first(), 67u32);
        }),
        |inner| inner.finish(),
    );
    push_guarded(&mut nested);
    nested.finish();
    let mut values = LinearGuard::new(Buffer::with_capacity(1), |v| {
        assert_eq!(v.first(), 67u32);
    });
    values.push(67u32);
    assert_eq!((*values).first(), 67u32);
    values.finish();
}

struct Scratch<T>(Buffer<T>);

fn protect<U>(buffer: Buffer<U>, _token: u8) -> Scratch<U> { Scratch(buffer) }

impl<T> Scratch<T> {
    fn push(&mut self, value: T) { self.0.push(value); }
}

fn guarded_words() -> Result<(), u8> {
    let chunks = [[0u8, 0, 0, 53]];
    let buffer = with alloc = 0u8 { Buffer::try_with_capacity(chunks.len()) };
    let buffer = buffer.map_err(|_| 1u8)?;
    let mut out = protect(buffer, 0);
    for chunk in chunks {
        out.push(u32::from_be_bytes(chunk));
    }
    assert_eq!(out.0.first(), 53u32);
    Ok(())
}

fn fallible_scratch() {
    assert!(guarded_words().is_ok());

    // Destructuring a Result can also shadow the original binding.
    let buffer = with alloc = 0u8 { Buffer::try_with_capacity(1) };
    let Ok(buffer) = buffer else { panic!("allocation") };
    let mut words = protect(buffer, 0);
    words.push(u32::from_be_bytes([0, 0, 0, 37]));
    assert_eq!(words.0.first(), 37u32);

    // LIR summary destructures the same constructor directly.
    let Ok(buffer) = (with alloc = 0u8 { Buffer::try_with_capacity(1) }) else { panic!("allocation") };
    let mut buffer = protect(buffer, 0);
    buffer.push(41u64);
    assert_eq!(buffer.0.first(), 41u64);

    // Portable PGO supplies the element type only on its release callback.
    let Ok(out) = Buffer::try_with_capacity(1) else { panic!("allocation") };
    let out = LinearGuard::new(out, move |v: Buffer<u8>| assert!(v.value.is_none()));
    out.finish();

    let Some(mut values) = Buffer::optional() else { panic!("missing") };
    values.push(u16::from_le_bytes([43, 0]));
    assert_eq!(values.first(), 43u16);

    let Ok(mut floats) = Buffer::try_new() else { panic!("allocation") };
    floats.push(f32::from_be_bytes([0x3f, 0x80, 0, 0]));
    assert_eq!(floats.first(), 1.0f32);
    assert_eq!(f64::from_le_bytes([0, 0, 0, 0, 0, 0, 0xf0, 0x3f]), 1.0f64);
    assert_eq!(u32::from_ne_bytes(37u32.to_ne_bytes()), 37u32);
}

fn replacement_destination(destination: &mut Guarded<Buffer<u32>>) {
    // The replacement's type comes from the destination, with no later push to help.
    let empty = guard(with token = 0u8 { Buffer::new() });
    let old = core::mem::replace(destination, empty);
    assert_eq!(old.0.first(), 71u32);
    assert!(destination.0.value.is_none());
}

struct Param { ty: u16 }

fn iterator_extend_outputs() {
    let params = [Param { ty: 73u16 }, Param { ty: 79u16 }];
    let mut types = guard(Buffer::with_capacity(params.len()));
    types.0.extend_from_iter(params.iter().map(|param| param.ty));
    assert_eq!(types.0.first(), 79u16);
}

fn iterator_from_iter_outputs() {
    let params = [Param { ty: 73u16 }, Param { ty: 79u16 }];
    let types = Buffer::from_iter_in(params.iter().map(|param| param.ty), 0u8);
    assert_eq!(types.first(), 79u16);
}

fn iterator_match_outputs() {
    let params = [Param { ty: 73u16 }, Param { ty: 79u16 }];
    // Both arms must agree on the alias owner inferred from the mapped Item.
    for populated in [true, false] {
        let (values, count) = match populated {
            true => (Buffer::from_iter_in(params.iter().map(|p| (p.ty, p.ty + 1)), 0u8), 2usize),
            false => (Buffer::new(), 0usize),
        };
        if populated {
            assert_eq!(values.first(), (79u16, 80u16));
            assert_eq!(count, 2usize);
        } else {
            assert!(values.value.is_none());
            assert_eq!(count, 0usize);
        }
    }
}

fn chained_for() {
    let mut segments = guard(Buffer::new());
    for segment in "a/b".split('/').chain("c/d".split('/')) {
        segments.0.push(segment);
    }
    assert_eq!(segments.0.first(), "d");
}

#[derive(Clone, Copy)]
struct Range<T> { start: T, end: T }

impl<T> Range<T> {
    fn new(start: T, end: T) -> Self { Self { start, end } }
}

struct ChunkPlan { chunks: Buffer<Range<u32>> }

fn wrapped_result_range(end: u32) -> Result<ChunkPlan, u8> {
    let mut chunks = with token = 0u8 { Buffer::try_with_capacity(1) }
        .map_err(|_| 1u8)?;
    chunks.try_push(Range::new(0, end))?;
    Ok(ChunkPlan { chunks })
}

fn struct_field_expectation() -> ChunkPlan {
    ChunkPlan { chunks: with token = 0u8 { Buffer::new() } }
}

fn generic_map_split<K: Copy, V: Copy>(key: K, value: V) -> Map<K, V> {
    let mut split = guard(Map::new());
    split.0.insert(key, value);
    split.0
}

fn indexed_tuple_assignment() -> Buffer<(u64, u64)> {
    let mut values = Buffer::new();
    values.push((0, 0));
    values[0usize] = (83, 89);
    values
}

struct Node<K, V> { entry: Option<(K, V)> }

impl<K, V> Node<K, V> {
    fn write(&mut self, key: K, value: V) { self.entry = Some((key, value)); }
}

struct Spares<K, V, A> {
    leaf: Node<K, V>,
    alloc: A,
}

impl<K, V, A> Spares<K, V, A> {
    fn make(_leaf: bool, _internals: usize, alloc: A) -> Result<Self, u8> {
        Ok(Self { leaf: Node { entry: None }, alloc })
    }

    fn take_leaf(self) -> Node<K, V> { self.leaf }
}

fn spares_method_return() {
    let alloc = 97u8;
    let spares = match Spares::make(true, 0, &alloc) {
        Ok(spares) => spares,
        Err(_) => panic!("Spares::make failed"),
    };
    assert_eq!(*spares.alloc, 97u8);
    // K and V are constrained only after make -> Result -> match -> take_leaf.
    let mut leaf = spares.take_leaf();
    leaf.write(101u16, 103u32);
    assert_eq!(leaf.entry.unwrap(), (101u16, 103u32));
}

fn main() {
    assert_eq!(borrowed_alias(), 17);
    assert_eq!(cast_elements(), 1);
    assert_eq!(returned_wrapper().0.first(), 19);
    assert_eq!(contextual_borrow(), 23);
    alias_constructors();
    direct_constructor();
    defaulted_map();
    typed_borrow_alias();
    expected_type_array();
    matched_constructor();
    projected_with_borrow(3u32, 5u32);
    struct_and_binary_lookahead(2usize, 7usize, 11u64, 13u64);
    linear_guard_deref();
    fallible_scratch();
    let mut destination = returned_wrapper();
    destination.0.push(71u32);
    replacement_destination(&mut destination);
    iterator_extend_outputs();
    iterator_from_iter_outputs();
    iterator_match_outputs();
    chained_for();
    let plan = wrapped_result_range(107u32).unwrap();
    assert_eq!(plan.chunks.first().start, 0u32);
    assert_eq!(plan.chunks.first().end, 107u32);
    assert!(struct_field_expectation().chunks.value.is_none());
    let split = generic_map_split(109u8, 113u32);
    assert_eq!(split.read(), 113u32);
    assert_eq!(indexed_tuple_assignment().first(), (83u64, 89u64));
    spares_method_return();
}
