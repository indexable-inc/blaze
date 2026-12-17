use alloc::borrow::Cow;
use core::marker::PhantomData;
use core::ptr::NonNull;

struct OwnedValue {
    value: Box<u32>,
}

struct Node {
    children: Vec<Node>,
}

fn drop_param(mb_owned_drop_Node: u32, _mb_owned_drop_Node: u32) {
    assert_eq!(mb_owned_drop_Node, 1u32);
    assert_eq!(_mb_owned_drop_Node, 2u32);
    let mut children: Vec<Node> = Vec::new();
    children.push(Node { children: Vec::new() });
    let mut roots: Vec<Node> = Vec::new();
    roots.push(Node { children });
    drop(Node { children: roots });
}

impl ReadValue for OwnedValue {
    fn read_value(&self) -> u32 { *self.value }
}

fn bump(x: &mut i32) { *x += 1; }

#[derive(Clone, Copy)]
struct Z;
union U { z: () }
#[repr(C)]
struct S { n: u64, z: Z }
struct W { z: Z, unit: () }
static mut ZST_CLONES: u8 = 0;
static mut ZST_CLONE_ADDR: usize = 0;
impl Clone for W {
    fn clone(&self) -> Self {
        unsafe {
            ZST_CLONES += 1;
            ZST_CLONE_ADDR = self as *const W as usize;
        }
        W { z: self.z, unit: () }
    }
}
static mut ZST_EQ_BASE: usize = 0;
static mut ZST_EQ_CALLS: u8 = 0;
impl PartialEq for W {
    fn eq(&self, other: &Self) -> bool {
        unsafe {
            assert_eq!(self as *const W as usize, ZST_EQ_BASE);
            assert_eq!(other as *const W as usize, ZST_EQ_BASE);
            ZST_EQ_CALLS += 1;
        }
        true
    }
}
static mut ZST_DROPS: u8 = 0;
static mut ZST_DROP_ADDR: usize = 0;
struct DropZst;
struct PairDrop { a: DropZst, b: DropZst }
impl Drop for DropZst {
    fn drop(&mut self) {
        unsafe {
            ZST_DROPS += 1;
            ZST_DROP_ADDR = self as *const DropZst as usize;
        }
    }
}
impl ReadValue for DropZst {
    fn read_value(&self) -> u32 { 7 }
}

fn consumed_storage() {
    let s = S { n: 1, z: Z };
    assert_eq!((&s.z as *const Z as usize) - (&s as *const S as usize), 8usize);
    unsafe {
        let p = Box::into_raw(Box::new(Z));
        *p = Z;
        let _ = *p;
        assert_eq!(&*p as *const Z as usize, p as usize);
        let mut order = 0u32;
        *{ scalar_step(&mut order, 2); p } = { scalar_step(&mut order, 1); Z };
        let _unit = *{ scalar_step(&mut order, 3); p as *const () };
        assert_eq!(order, 123u32);
        assert_eq!(p.add(1) as usize, p as usize);
        assert_eq!(p.wrapping_sub({ scalar_step(&mut order, 4); 1usize }) as usize, p as usize);
        assert_eq!(order, 1234u32);
        p.write(Z);
        let _ = p.read();
        core::ptr::write(p, Z);
        core::ptr::copy(p, p, 1);
        core::ptr::copy_nonoverlapping(p, p, 1);
        let _ = core::ptr::read(p);
        let nn = NonNull::new_unchecked(p);
        nn.write(Z);
        let _ = nn.read();
        drop(Box::from_raw(p));
    }
    drop(Box::new(()));
    drop(unsafe { Box::from_raw(NonNull::<()>::dangling().as_ptr()) });
    drop(Box::new(U { z: () }));
    drop(unsafe { Box::from_raw(NonNull::<U>::dangling().as_ptr()) });
    drop(Box::new(DropZst));
    assert_eq!(unsafe { ZST_DROPS }, 1u8);
    let mut zsts: Vec<DropZst> = Vec::new();
    zsts.push(DropZst);
    zsts.push(DropZst);
    drop(zsts.into_boxed_slice());
    assert_eq!(unsafe { ZST_DROPS }, 3u8);

    let mut wrappers: Vec<W> = Vec::new();
    wrappers.push(W { z: Z, unit: () });
    let raw = Box::into_raw(wrappers.into_boxed_slice());
    unsafe {
        (*raw)[0].z = Z;
        assert!((*raw).iter().cloned().next().is_some());
        assert_eq!(ZST_CLONES, 1u8);
        let _ = (*raw)[0].z;
        let base = (*raw).as_ptr() as usize;
        assert_eq!(ZST_CLONE_ADDR, base);
        drop((*raw).to_vec().into_boxed_slice());
        assert_eq!(ZST_CLONES, 2u8);
        assert_eq!(ZST_CLONE_ADDR, base);
        ZST_EQ_BASE = base;
        assert!((*raw) == (*raw));
        assert_eq!(ZST_EQ_CALLS, 1u8);
        assert_eq!(&(*raw)[0].z as *const Z as usize, base);
        assert_eq!(&(*raw)[0].unit as *const () as usize, base);
        let mut order = 0u32;
        (*raw)[{ scalar_step(&mut order, 2); 0usize }].z = { scalar_step(&mut order, 1); Z };
        let _value = (*raw)[{ scalar_step(&mut order, 3); 0usize }].z;
        assert_eq!(order, 123u32);
        drop(Box::from_raw(raw));
    }

    let pairs: &[(W, W)] = &[(W { z: Z, unit: () }, W { z: Z, unit: () })];
    unsafe {
        ZST_EQ_BASE = pairs.as_ptr() as usize;
        ZST_EQ_CALLS = 0;
        assert!(pairs == pairs);
        assert_eq!(ZST_EQ_CALLS, 2u8);
    }

    let mut zsts: Vec<Z> = Vec::new();
    zsts.push(Z);
    zsts.push(Z);
    let raw = Box::into_raw(zsts.into_boxed_slice());
    unsafe {
        let _ = (*raw)[0];
        let _value = (*raw)[1];
        let _ = &(*raw)[0];
        (*raw)[0] = Z;
        let base = (*raw).as_ptr() as usize;
        assert_eq!(&(*raw)[1] as *const Z as usize, base);
        assert!((*raw).get(1).is_some());
        assert_eq!((*raw).get(1).unwrap() as *const Z as usize, base);
        assert!((*raw).get(2).is_none());
        assert_eq!((*raw).get_mut(1).unwrap() as *mut Z as usize, base);
        assert_eq!((*raw).get_unchecked(1) as *const Z as usize, base);
        let suffix = (*raw).get(1..).unwrap();
        assert_eq!(suffix.len(), 1usize);
        assert_eq!(suffix.as_ptr() as usize, base);
        assert_eq!((*raw).get_mut(1..).unwrap().as_ptr() as usize, base);
        assert_eq!((*raw).get_unchecked(1..).as_ptr() as usize, base);
        let (left, right) = (*raw).split_at(1);
        assert_eq!(left.len(), 1usize);
        assert_eq!(right.len(), 1usize);
        assert_eq!(left.as_ptr() as usize, base);
        assert_eq!(right.as_ptr() as usize, base);
        let (_, checked) = (*raw).split_at_checked(1).unwrap();
        assert_eq!(checked.as_ptr() as usize, base);
        assert_eq!((*raw).first().unwrap() as *const Z as usize, base);
        assert_eq!((*raw).last().unwrap() as *const Z as usize, base);
        let chunk = (*raw).first_chunk::<2>().unwrap();
        let mut count = 0usize;
        for x in chunk {
            assert_eq!(x as *const Z as usize, base);
            count += 1;
        }
        assert_eq!(count, 2usize);
        for &x in chunk {
            let _ = x;
            count += 1;
        }
        assert_eq!(count, 4usize);
        let refs = (*raw).first_chunk::<2>().unwrap().each_ref();
        assert_eq!(refs[0] as *const Z as usize, base);
        assert_eq!(refs[1] as *const Z as usize, base);
        let slots = (*raw).first_chunk_mut::<2>().unwrap().each_mut();
        assert_eq!(&mut *slots[0] as *mut Z as usize, base);
        assert_eq!(&mut *slots[1] as *mut Z as usize, base);
        let mapped = (*(*raw).first_chunk::<2>().unwrap()).map(|_| 1u8);
        assert_eq!(mapped[0], 1u8);
        assert_eq!(mapped[1], 1u8);
        for x in (*raw).first_chunk_mut::<2>().unwrap() {
            assert_eq!(x as *mut Z as usize, base);
        }
        assert_eq!((*raw).last_chunk::<1>().unwrap().as_ptr() as usize, base);
        let (_, rest) = (*raw).split_first_chunk::<1>().unwrap();
        assert_eq!(rest.as_ptr() as usize, base);
        let (_, last) = (*raw).split_last_chunk::<1>().unwrap();
        assert_eq!(last.as_ptr() as usize, base);
        let (_, rest) = (*raw).as_chunks::<2>();
        assert_eq!(rest.as_ptr() as usize, base);
        let mut order = 0u32;
        (*raw).swap({ scalar_step(&mut order, 1); 0usize }, { scalar_step(&mut order, 2); 1usize });
        (*raw).fill({ scalar_step(&mut order, 3); Z });
        (*raw).reverse();
        (*raw).rotate_left({ scalar_step(&mut order, 4); 1usize });
        (*raw).rotate_right(2);
        assert_eq!(order, 1234u32);
        let source: &[Z] = &[Z, Z];
        (*raw).copy_from_slice(source);
        (*raw).copy_within(0..1, 1);
        let tail = &(*raw)[1..];
        assert_eq!(tail.len(), 1usize);
        assert_eq!(tail.as_ptr() as usize, base);
        let mut iter = (*raw).iter();
        assert_eq!(iter.next().unwrap() as *const Z as usize, base);
        assert_eq!(iter.next().unwrap() as *const Z as usize, base);
        assert!(iter.next().is_none());
        let mut rev = (*raw).iter().rev();
        assert_eq!(rev.next().unwrap() as *const Z as usize, base);
        assert_eq!((*raw).iter().rev().take(1).next().unwrap() as *const Z as usize, base);
        assert_eq!((*raw).iter().nth(1).unwrap() as *const Z as usize, base);
        assert_eq!((*raw).chunks(1).rev().next().unwrap().as_ptr() as usize, base);
        assert_eq!((*raw).windows(1).rev().next().unwrap().as_ptr() as usize, base);
        let mut zipped = (*raw).iter().zip((*raw).iter());
        let (a, b) = zipped.nth(1).unwrap();
        assert_eq!(a as *const Z as usize, base);
        assert_eq!(b as *const Z as usize, base);
        assert_eq!((*raw).iter().copied().count(), 2usize);
        assert!((*raw).iter().copied().next().is_some());
        assert!((*raw).iter().cloned().next().is_some());
        assert!((*raw).iter().all(|p| p as *const Z as usize == base));
        assert_eq!((*raw).iter().copied().rposition(|_| true).unwrap(), 1usize);
        let mut skipped = (*raw).iter().skip(1);
        assert_eq!(skipped.next().unwrap() as *const Z as usize, base);
        assert!(skipped.next().is_none());
        let mut iter = (*raw).iter_mut();
        assert_eq!(iter.next().unwrap() as *mut Z as usize, base);
        assert_eq!(iter.next().unwrap() as *mut Z as usize, base);
        assert!(iter.next().is_none());
        drop(Box::from_raw(raw));
    }

    let raw = Box::into_raw(Box::new(DropZst));
    let erased: &mut dyn ReadValue = unsafe { &mut *raw };
    assert_eq!(erased.read_value(), 7u32);
    let owner: Box<dyn ReadValue> = unsafe { Box::from_raw(erased as *mut dyn ReadValue) };
    drop(owner);
    assert_eq!(unsafe { ZST_DROPS }, 4u8);
    assert_eq!(unsafe { ZST_DROP_ADDR }, raw as usize);

    let mut pairs: Vec<PairDrop> = Vec::new();
    pairs.push(PairDrop { a: DropZst, b: DropZst });
    pairs.push(PairDrop { a: DropZst, b: DropZst });
    let raw = Box::into_raw(pairs.into_boxed_slice());
    let base = unsafe { (*raw).as_ptr() as usize };
    drop(unsafe { Box::from_raw(raw) });
    assert_eq!(unsafe { ZST_DROPS }, 8u8);
    assert_eq!(unsafe { ZST_DROP_ADDR }, base);

    let empty: Vec<u8> = Vec::with_capacity(4);
    drop(empty.into_boxed_slice());
    let bytes: Vec<u8> = Vec::new();
    let raw = Box::into_raw(bytes.into_boxed_slice()) as *mut Wrapped<[u8]>;
    let boxed: Box<Wrapped<[u8]>> = unsafe { Box::from_raw(raw) };
    drop(boxed);

    let b = Box::new(String::from("once"));
    drop(b);
    drop(b);
    let h = OwnedValue { value: Box::new(1u32) };
    drop(h.value);
    drop(h.value);
    let nested = (OwnedValue { value: Box::new(2u32) }, Box::new(3u32));
    drop(nested.0.value);
    drop(nested.0.value);
    assert_eq!(*nested.1, 3u32);
    drop(nested.1);
    let t = (Box::new(1u32), 2u8);
    drop(t);
    drop(t);
    let a = [Cow::Borrowed("hi")];
    assert!(!a[0].is_empty());
    let a = [Box::new(3u32), Box::new(4u32)];
    let first = &a[0];
    assert_eq!(**first, 3u32);
    drop(a);
    drop(a);

    let mut log = 0u32;
    let mut indexed = [OwnedValue { value: Box::new(5u32) }, OwnedValue { value: Box::new(6u32) }];
    let second = &mut indexed[scalar_step(&mut log, 1) as usize];
    assert_eq!(second.read_value(), 6u32);
    assert_eq!(log, 1u32);
    indexed[0] = OwnedValue { value: Box::new(7u32) };
    assert_eq!(indexed[0].read_value(), 7u32);
    let field = &indexed[0].value;
    assert_eq!(**field, 7u32);
    drop(indexed);

    let mut rows: [Vec<u32>; 1] = [Vec::new()];
    rows[0].push(9u32);
    assert_eq!(rows[0].len(), 1usize);
    let copied: u32 = rows[0][0];
    assert_eq!(copied, 9u32);
    drop(rows);

    let mut n = 0i32;
    let mut refs = [&mut n];
    bump(refs[0]);
    bump(refs[0]);
    assert_eq!(n, 2i32);

    let raw = Box::into_raw(Box::new(OwnedValue { value: Box::new(5u32) }));
    let erased: &mut dyn ReadValue = unsafe { &mut *raw };
    assert_eq!(erased.read_value(), 5u32);
    let owner: Box<dyn ReadValue> = unsafe { Box::from_raw(erased as *mut dyn ReadValue) };
    drop(owner);
    drop(owner);

    let mut bytes: Vec<u8> = Vec::new();
    bytes.push(42u8);
    let raw = Box::into_raw(bytes.into_boxed_slice()) as *mut Wrapped<[u8]>;
    let boxed: Box<Wrapped<[u8]>> = unsafe { Box::from_raw(raw) };
    drop(boxed);

    let mut words: Vec<String> = Vec::new();
    words.push(String::from("first"));
    words.push(String::from("last"));
    let raw = Box::into_raw(words.into_boxed_slice()) as *mut Wrapped<[String]>;
    let wrapped: Box<Wrapped<[String]>> = unsafe { Box::from_raw(raw) };
    drop(wrapped);
}

#[repr(C)]
#[derive(Default)]
struct Column<T> {
    len: u32,
    marker: PhantomData<T>,
}

struct Limits {
    max: &'static u32,
    zero: &'static u64,
}

const MAX: u32 = u32::MAX;
static free: u32 = 1;
struct mbk_free(u32);
struct mbk_Point { x: u32 }
impl mbk_Point {
    const KEY: mbk_Point = mbk_Point { x: 7u32 };
}
const malloc: u32 = 2;
enum mbk_malloc {
    Value(u32),
}
static _mb_x: u32 = 7;
const _mb_c: u32 = 9;
const _mbk_x: &'static u32 = &_mb_x;
const _mbk_c: &'static u32 = &_mb_c;
const LIMITS: Limits = Limits { max: &MAX, zero: &0 };

fn counted<'a>(calls: &mut usize, bytes: &'a [u8]) -> &'a [u8] {
    *calls += 1;
    bytes
}

fn unit(_: &()) {}

fn null_param(NULL: u32) -> u32 { NULL }

fn pair(free: u8, mbk_free: u8) -> u8 {
    free * 10u8 + mbk_free
}

struct Sentinel {
    value: u32,
}

impl Default for Sentinel {
    fn default() -> Self {
        Sentinel { value: 73u32 }
    }
}

fn counted_slice(calls: &mut usize, bytes: &[u8]) -> NonNull<[u8]> {
    *calls += 1;
    let ptr = unsafe { NonNull::new_unchecked(bytes.as_ptr() as *mut u8) };
    NonNull::slice_from_raw_parts(ptr, bytes.len())
}

fn counted_mut(calls: &mut usize, ptr: *mut [u8]) -> *mut [u8] {
    *calls += 1;
    ptr
}

fn counted_const(calls: &mut usize, ptr: *const [u8]) -> *const [u8] {
    *calls += 1;
    ptr
}

fn id(_mb_value0: *mut [u8]) -> *const [u8] {
    _mb_value0.cast_const()
}

trait ReadValue {
    fn read_value(&self) -> u32;
}

impl ReadValue for Sentinel {
    fn read_value(&self) -> u32 { self.value }
}

fn trait_casts(value: &mut dyn ReadValue) {
    let ptr: *mut dyn ReadValue = value as *mut dyn ReadValue;
    let read: *const dyn ReadValue = ptr.cast_const();
    let write: *mut dyn ReadValue = read.cast_mut();
    assert!(core::ptr::eq(ptr, write));
    assert_eq!(unsafe { (&*write).read_value() }, 73u32);
}

#[repr(transparent)]
struct Wrapped<T: ?Sized> {
    data: T,
}

struct unsized_slice_u8(u8);
struct mb_unsized_slice_u8(u8);

fn slice_accessors(bytes: &[u8]) {
    let mut calls = 0usize;
    let ptr = counted_slice(&mut calls, bytes).as_ptr();
    assert_eq!(calls, 1usize);
    let view = unsafe { counted_slice(&mut calls, bytes).as_ref() };
    assert_eq!(calls, 2usize);
    assert!(core::ptr::eq(view, bytes));
    let read: *const [u8] = counted_mut(&mut calls, ptr).cast_const();
    assert!(core::ptr::eq(id(ptr), read));
    assert_eq!(calls, 3usize);
    assert_eq!(unsafe { (*read).len() }, bytes.len());
    assert_eq!(read as *const u8 as usize, bytes.as_ptr() as usize);
    let write: *mut [u8] = counted_const(&mut calls, read).cast_mut();
    assert_eq!(calls, 4usize);
    assert_eq!(unsafe { (*write).len() }, bytes.len());
    assert_eq!(write as *mut u8 as usize, bytes.as_ptr() as usize);
    let next = unsafe { counted_slice(&mut calls, bytes).byte_add(1) };
    assert_eq!(calls, 5usize);
    assert_eq!(next.len(), bytes.len());
    assert_eq!(next.as_ptr() as *mut u8 as usize, bytes.as_ptr() as usize + 1usize);
    assert!(core::ptr::eq(unsafe { next.byte_sub(1).as_ptr() }, ptr));
    assert!(core::ptr::eq(unsafe { next.byte_offset(-1).as_ptr() }, ptr));
    let wrapped = ptr as *mut Wrapped<[u8]>;
    let advanced = unsafe { wrapped.byte_add(1) };
    assert_eq!(advanced.addr(), bytes.as_ptr() as usize + 1usize);
    assert!(core::ptr::eq(unsafe { advanced.byte_sub(1) }, wrapped));
    assert!(core::ptr::eq(wrapped.wrapping_byte_add(1), advanced));
    assert!(core::ptr::eq(advanced.wrapping_byte_sub(1), wrapped));
    let wide = unsafe { NonNull::new_unchecked(wrapped) };
    let moved = unsafe { wide.byte_add(1) };
    assert_eq!(moved.as_ptr().addr(), bytes.as_ptr() as usize + 1usize);
    assert!(core::ptr::eq(unsafe { moved.byte_sub(1).as_ptr() }, wrapped));
    assert!(core::ptr::eq(unsafe { moved.byte_offset(-1).as_ptr() }, wrapped));
}

fn signed_step(log: &mut u32, step: u32, value: i128) -> i128 {
    *log = *log * 10u32 + step;
    value
}

fn unsigned_step(log: &mut u32, step: u32, value: u128) -> u128 {
    *log = *log * 10u32 + step;
    value
}

fn scalar_step(log: &mut u32, step: u32) -> u32 {
    *log = *log * 10u32 + step;
    step
}

struct RangeTo__Fake { end: u8 }

impl RangeTo__Fake {
    fn contains(&self, x: &u8) -> bool { *x == self.end }
}

fn direct_ranges(low: i128, high: u128) {
    let fake = RangeTo__Fake { end: 5u8 };
    assert!(fake.contains(&5u8));
    assert!(!fake.contains(&4u8));
    let a = 10u32;
    let b = 20u32;
    let x = 15u32;
    assert!((&a..=&b).contains(&&x));
    assert!((..&b).contains(&&x));
    let refs = &a..&b;
    assert!(refs.contains(&&x));
    assert!(!refs.contains(&&b));
    assert!((10..20).contains(&x));
    let mut ranges = [0usize..2usize];
    assert!(ranges[0].contains(&1usize));
    assert_eq!(ranges[0].next(), Some(0));
    assert_eq!(ranges[0].next(), Some(1));

    // Even a failed lower comparison must evaluate the upper bound before the item.
    let mut log = 0u32;
    assert!(!(signed_step(&mut log, 1, 0)..=signed_step(&mut log, 2, 1))
        .contains(&signed_step(&mut log, 3, low)));
    assert_eq!(log, 123u32);
    log = 0u32;
    assert!(!(unsigned_step(&mut log, 1, high)..unsigned_step(&mut log, 2, high + 1u128))
        .contains(&unsigned_step(&mut log, 3, 0)));
    assert_eq!(log, 123u32);
    log = 0u32;
    assert!(!(scalar_step(&mut log, 2)..scalar_step(&mut log, 3))
        .contains(&scalar_step(&mut log, 1)));
    assert_eq!(log, 231u32);
}

// These parameter names must leave the C array copy and zero-fill calls visible.
fn arrays(memcpy: u8, memset: u8, value: Option<[u8; 2]>) {
    let bytes = value.unwrap_or_default();
    assert_eq!(bytes[0], memcpy);
    assert_eq!(bytes[1], memset);
}

fn parse_errors() {
    let Err(integer) = "x".parse::<u32>() else { panic!("expected invalid digit") };
    let error = &integer;
    let message = format!(" ({error})");
    assert_eq!(message.as_str(), " (invalid digit found in string)");
    let Err(empty) = "".parse::<f32>() else { panic!("expected empty float") };
    let Err(invalid) = "x".parse::<f64>() else { panic!("expected invalid float") };
    let Err(boolean) = "x".parse::<bool>() else { panic!("expected invalid bool") };
    let errors = format!("{empty}, {invalid}, {boolean}");
    assert_eq!(errors.as_str(), "cannot parse float from empty string, invalid float literal, provided string was not `true` or `false`");
}

fn invoke<T>(f: impl FnOnce() -> T) -> T {
    let result = f();
    result
}

fn main() {
    invoke(|| loop { return; });
    let f = |x: u8| {
        if x == 0 { return 0; }
        if x == 1 { return 1u32; }
        2u32
    };
    assert_eq!(f(0), 0u32);
    assert_eq!(f(1), 1u32);
    assert_eq!(f(2), 2u32);
    let mut a = ["ab".char_indices()];
    assert_eq!(a[0].next(), Some((0, 'a')));
    assert_eq!(a[0].nth(0), Some((1, 'b')));
    drop_param(1, 2);
    consumed_storage();
    parse_errors();
    let mut depth = 0usize;
    let mut fields = Vec::new();
    let mut children = core::iter::from_fn(|| loop {
        depth += 1;
        if depth == 1 {
            fields.push(depth);
        } else {
            return fields.pop();
        }
    });
    assert_eq!(children.next(), Some(1usize));
    drop(fields);
    assert_eq!(_mb_x, 7u32);
    assert_eq!(_mb_c, 9u32);
    assert_eq!(*_mbk_x, _mb_x);
    assert_eq!(*_mbk_c, _mb_c);
    unit(&());
    assert_eq!(null_param(42), 42u32);
    assert_eq!(pair(3, 5), 35u8);
    let wrapped = mbk_free(free);
    assert_eq!(wrapped.0, 1u32);
    let point = mbk_Point { x: 7u32 };
    let matched = match point {
        mbk_Point::KEY => true,
        _ => false,
    };
    assert!(matched);
    let choice = mbk_malloc::Value(malloc);
    match choice {
        mbk_malloc::Value(value) => assert_eq!(value, 2u32),
    }
    let free = String::from("drop");
    assert_eq!(free.len(), 4usize);
    assert_eq!(*LIMITS.max, MAX);
    assert_eq!(*LIMITS.zero, 0u64);
    let id = core::any::TypeId::of::<Column<u8>>();
    assert_eq!(id.fields(0), 2usize);
    assert_eq!(id.field(0, 1).offset(), 4usize);

    let data = [7u8, 7u8];
    let bytes = &data[..];
    let a: *const [u8; 2] = &data as *const [u8; 2];
    let b: *const [u8] = bytes as *const [u8];
    assert!(core::ptr::eq::<[u8]>(a, b));
    assert!(!core::ptr::eq::<[u8]>(a, a as *const [u8; 1]));
    assert!(core::ptr::eq(b, a));
    assert!(!core::ptr::eq::<[u8]>(a, &data[..1]));
    assert!(core::ptr::addr_eq(a, &data[..1]));
    assert!(core::ptr::addr_eq(a, a as *const [u8; 1]));
    let word = 42u32;
    let word_ptr = &word as *const u32;
    assert!(core::ptr::addr_eq(word_ptr, word_ptr as *const u8));
    assert!(core::ptr::addr_eq::<u32, u8>(word_ptr, word_ptr as *const u8));
    slice_accessors(bytes);
    let mut sentinel = Sentinel { value: 73u32 };
    trait_casts(&mut sentinel);
    let mut calls = 0usize;
    assert!(core::ptr::eq(counted(&mut calls, bytes), bytes));
    assert_eq!(calls, 1usize);
    assert!(!core::ptr::eq(bytes, &data[..1]));
    assert!(core::ptr::addr_eq(bytes, &data[..1]));
    assert!(!core::ptr::eq(&data[..1], &data[1..]));
    let text = "aa";
    assert!(!core::ptr::eq(text, &text[..1]));

    let fat = NonNull::<[u8]>::dangling();
    assert_eq!(NonNull::<unsized_slice_u8>::dangling().as_ptr() as usize, 1usize);
    assert_eq!(NonNull::<mb_unsized_slice_u8>::dangling().as_ptr() as usize, 1usize);
    let zst = NonNull::<()>::dangling();
    assert!(core::ptr::eq(unsafe { zst.add(2).as_ptr() }, zst.as_ptr()));
    assert!(core::ptr::eq(unsafe { zst.sub(2).as_ptr() }, zst.as_ptr()));
    assert!(core::ptr::eq(unsafe { zst.offset(-2).as_ptr() }, zst.as_ptr()));
    let backed = unsafe { NonNull::<()>::new_unchecked(bytes.as_ptr() as *mut ()) };
    assert_eq!(unsafe { backed.byte_add(1).as_ptr() } as usize, bytes.as_ptr() as usize + 1usize);
    assert!(core::ptr::eq(unsafe { backed.byte_add(1).byte_offset(-1).as_ptr() }, backed.as_ptr()));
    let end = unsafe { NonNull::new_unchecked(bytes.as_ptr() as *mut u8).add(1) };
    assert!(core::ptr::eq(unsafe { end.byte_offset(-1).as_ptr() }, bytes.as_ptr()));
    let thin = fat.cast::<&[u8]>();
    let p: *mut &[u8] = thin.as_ptr();
    assert_eq!(p as usize, fat.as_ptr() as *mut u8 as usize);

    // Binding the ranges exercises the stored bounds path used by Stage 1.
    let low = -(1i128 << 80u32);
    let high = 1u128 << 100u32;
    direct_ranges(low, high);
    let signed = low..=0i128;
    assert!(signed.contains(&low));
    let empty = high..high;
    assert!(!empty.contains(&high));
    let unsigned = 0u128..=high;
    assert!(unsigned.contains(&high));
    let from = low..;
    assert!(from.contains(&low));
    let to = ..high;
    assert!(!to.contains(&high));
    let inclusive = ..=high;
    assert!(inclusive.contains(&high));

    arrays(3, 5, Some([3u8, 5u8]));
    arrays(0, 0, None);
    let marker: Option<PhantomData<u8>> = None;
    let _marker = marker.unwrap_or_default();
    let column: Option<Column<u8>> = None;
    assert_eq!(column.unwrap_or_default().len, 0u32);
    let absent: Option<Sentinel> = None;
    assert_eq!(absent.unwrap_or_default().value, 73u32);
    let absent_pair: Option<[Sentinel; 2]> = None;
    let defaults = absent_pair.unwrap_or_default();
    assert_eq!(defaults[0].value, 73u32);
    assert_eq!(defaults[1].value, 73u32);
    let absent_bytes: Option<[u8; 32]> = None;
    assert!(absent_bytes.unwrap_or_default() == [0u8; 32]);
    let absent_slice: Option<&[u8]> = None;
    let empty_slice = absent_slice.unwrap_or_default();
    assert_eq!(empty_slice.len(), 0usize);
    assert!(!empty_slice.as_ptr().is_null());
    let present = Some(Sentinel { value: 42u32 });
    assert_eq!(present.unwrap_or_default().value, 42u32);
    let owned: Result<u32, String> = Err(String::from("owned"));
    assert_eq!(owned.unwrap_or_default(), 0u32);
    let copy: Result<u32, u8> = Ok(17);
    assert_eq!((&copy).unwrap_or_default(), 17u32);
    let mut messages: Vec<String> = Vec::new();
    messages.push(String::from("first"));
    messages.push(String::from("second"));
    let errors: Result<u32, Vec<String>> = Err(messages);
    assert_eq!(errors.unwrap_or_default(), 0u32);
    let mut boxes: Vec<Box<u32>> = Vec::new();
    boxes.push(Box::new(3u32));
    boxes.push(Box::new(5u32));
    let boxed_errors: Result<u32, Vec<Box<u32>>> = Err(boxes);
    assert_eq!(boxed_errors.unwrap_or_default(), 0u32);
    let boxed_message: Result<u32, Box<String>> = Err(Box::new(String::from("nested")));
    assert_eq!(boxed_message.unwrap_or_default(), 0u32);
    let ok: Result<[u8; 2], u8> = Ok([3, 5]);
    let err: Result<[u8; 2], u8> = Err(1);
    assert!(ok.unwrap_or_default() == [3u8, 5u8]);
    assert!(err.unwrap_or_default() == [0u8, 0u8]);
    // Bootstrap accepts repeated moves. The second read must never free stale storage.
    let repeated: Result<u32, String> = Err(String::from("once"));
    repeated.unwrap_or_default();
    repeated.unwrap_or_default();
    assert_eq!(copy.unwrap_or_default(), 17u32);
    assert_eq!(copy.unwrap_or_default(), 17u32);
}
