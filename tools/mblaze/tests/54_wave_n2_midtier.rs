struct Counter<const N: usize> {
    value: usize,
}

trait ReadCounter {
    fn read(&self) -> usize;
    fn read_twice(&self) -> usize {
        <Self as ReadCounter>::read(self) * 2
    }
}

impl<const N: usize> ReadCounter for &Counter<N> {
    fn read(&self) -> usize {
        self.value + N
    }
}

trait ChangeCounter {
    fn bump(&mut self);
}

impl<const N: usize> ChangeCounter for Counter<N> {
    fn bump(&mut self) {
        self.value += 1;
    }
}

impl<const N: usize> ChangeCounter for &mut Counter<N> {
    fn bump(&mut self) {
        self.value += 100;
    }
}

fn receivers_and_patterns() {
    let mut counter = Counter::<3> { value: 1 };
    let writable = &mut counter;
    writable.bump();
    let shared = &counter;
    assert_eq!(shared.read_twice(), 10);
    assert_eq!((&shared).read_twice(), 10);

    assert_eq!("x.git.git".trim_end_matches(".git"), "x");
    assert_eq!("ééxé".trim_start_matches("é"), "xé");
    assert_eq!("ababXabab".trim_matches("ab"), "X");
    assert_eq!("abc".trim_matches(""), "abc");
    assert_eq!("aaa".trim_end_matches("aa"), "a");
    assert_eq!("aaa".trim_matches("aa"), "a");
    assert_eq!("aa".trim_matches("aaaa"), "aa");
    assert_eq!("..x..".trim_matches('.'), "x");
}

use core::cmp::Ordering;
use core::hash::{Hash, Hasher};
use core::num::NonZeroUsize;
use core::ptr::NonNull;
use core::simd::{Mask, Simd, Swizzle};
use core::slice::SliceIndex;

struct Callable(fn(u32) -> u32);

impl Callable {
    fn call(&self, x: u32) -> u32 {
        (self.0)(x)
    }
}

fn closures() {
    let plus_one = |x: u32| x + 1u32;
    let call: fn(u32) -> u32 = plus_one;
    let wrapper = Callable(call);
    let ok: Result<u32, u8> = (|| -> Result<_, _> { Ok::<u32, u8>(wrapper.call(41)) })();
    assert!(ok.is_ok_and(|value| value == 42));
    assert!(!Err::<u32, u8>(3).is_ok_and(|value| value == 42));
    assert_eq!(Some::<u32>(42).unwrap(), 42);
}

struct Back;

impl<const N: usize> Swizzle<N> for Back {
    const INDEX: [usize; N] = {
        let mut index = [0; N];
        let mut lane = 0;
        while lane < N {
            index[lane] = N - 1 + lane;
            lane += 1;
        }
        index
    };
}

fn vectors<const N: usize>(mask: Mask<i8, N>, mut prev: Simd<u8, N>) -> Simd<u8, N> {
    assert!(mask.all());
    let cur = Simd::from_array(core::array::from_fn(|lane| (N + lane) as u8));
    prev |= Simd::splat(1u8);
    <Back as Swizzle<N>>::concat_swizzle(prev, cur).saturating_sub(Simd::splat(2u8))
}

struct Fill(u8);

impl Fill {
    fn array<const N: usize>(&self) -> [u8; N] {
        [self.0; N]
    }
}

trait Flavor {
    const PLAIN: bool;
}

impl Flavor for Fill {
    const PLAIN: bool = true;
}

fn plain<F: Flavor>() -> bool {
    F::PLAIN
}

fn inference() {
    let array: [u8; 3] = Fill(7).array();
    assert_eq!(array[2], 7);
    assert!(plain::<Fill>());
    let mut moved = None;
    moved = Some(Ordering::Less);
    match moved {
        Some(Ordering::Less) => (),
        _ => panic!("expected Less"),
    }
    assert!(Ordering::Less.is_lt());
    assert!(Ordering::Less.is_le());
    assert!(Ordering::Greater.is_gt());
    assert!(Ordering::Greater.is_ge());
}

struct ByteSum(u64);

impl Hasher for ByteSum {
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, bytes: &[u8]) {
        for byte in bytes {
            self.0 += *byte as u64;
        }
    }

    fn write_u8(&mut self, byte: u8) {
        self.0 += byte as u64;
    }
}

type Byte = <usize as SliceIndex<[u8]>>::Output;

enum Tag {
    Number(u8),
    Empty,
}

fn library_methods() {
    let ptr = NonNull::<u8>::without_provenance(NonZeroUsize::new(8).unwrap());
    assert_eq!(ptr.as_ptr() as usize, 8);
    assert_eq!(u32::pow(3, 4), 81);
    assert!('a'.is_digit(16));
    assert!(!'a'.is_digit(10));

    let mut hash = ByteSum(0);
    let byte: Byte = 19;
    Hash::hash(&byte, &mut hash);
    assert_eq!(hash.finish(), 19);

    let mut data = [1u8, 2, 3, 4];
    let slice: &mut [u8] = &mut data[..];
    slice.rotate_right(1);
    assert!(slice == [4u8, 1, 2, 3]);
    slice.rotate_left(2);
    assert!(slice == [2u8, 3, 4, 1]);

    let text: &str = "file.git";
    assert!(text.as_str().trim_end_matches(".git") == "file");
    let number = core::mem::discriminant(&Tag::Number(1));
    assert!(number == core::mem::discriminant(&Tag::Number(2)));
    assert!(number != core::mem::discriminant(&Tag::Empty));
}

fn main() {
    let n = NonZeroUsize::MIN.saturating_add(5usize);
    assert_eq!(n.get(), 6);
    assert_eq!(n.saturating_add(usize::MAX).get(), usize::MAX);
    receivers_and_patterns();
    closures();
    let lanes = vectors(Simd::<u8, 4>::splat(1).simd_eq(Simd::splat(1)), Simd::from_array([0u8, 1, 2, 0]));
    let array = lanes.to_array();
    assert_eq!(array[0], 0);
    assert_eq!(array[1], 2);
    assert_eq!(array[3], 4);
    let middle = lanes.extract::<1, 2>().to_array();
    assert_eq!(middle[0], array[1]);
    assert_eq!(middle[1], array[2]);
    inference();
    library_methods();
}
