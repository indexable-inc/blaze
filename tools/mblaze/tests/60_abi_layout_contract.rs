// The global constants go through const_eval. The calls in main measure
// the actual types emitted into the C translation unit.
use core::mem::{size_of, align_of, offset_of, size_of_val, align_of_val};

#[repr(C)]
struct Unsigned { tag: u8, val: u128 }
#[repr(C)]
struct Signed { tag: u8, val: i128 }
#[repr(C)]
struct Nested {
    head: u8,
    code: u16,
    count: u32,
    inner: Unsigned,
    items: [u128; 2],
    tail: u64,
    end: u8,
}

enum Flag { Off, On }
static FLAGS: [Flag; 2] = [Flag::Off, Flag::On];
enum Tagged { Empty, Wide(u128), Small(u16) }

trait Measure { fn measure(&self) -> u8; }
impl Measure for Unsigned { fn measure(&self) -> u8 { self.tag } }
fn read_dyn(value: &dyn Measure) -> u8 { value.measure() }

const U_SIZE: usize = size_of::<u128>();
const U_ALIGN: usize = align_of::<u128>();
const I_SIZE: usize = size_of::<i128>();
const I_ALIGN: usize = align_of::<i128>();
const UW_SIZE: usize = size_of::<Unsigned>();
const UW_ALIGN: usize = align_of::<Unsigned>();
const IW_SIZE: usize = size_of::<Signed>();
const IW_ALIGN: usize = align_of::<Signed>();
const NEST_SIZE: usize = size_of::<Nested>();
const NEST_ALIGN: usize = align_of::<Nested>();
const PAIR_SIZE: usize = size_of::<[u128; 2]>();
const PAIR_ALIGN: usize = align_of::<[u128; 2]>();
const FLAG_SIZE: usize = size_of::<Flag>();
const FLAG_ALIGN: usize = align_of::<Flag>();
const TAG_SIZE: usize = size_of::<Tagged>();
const TAG_ALIGN: usize = align_of::<Tagged>();
const OPT_SIZE: usize = size_of::<Option<u128>>();
const OPT_ALIGN: usize = align_of::<Option<u128>>();
const SAMPLE: &[u8] = &[1u8, 2u8, 3u8];
const SAMPLE_SIZE: usize = size_of_val(SAMPLE);
const SAMPLE_ALIGN: usize = align_of_val(SAMPLE);
const TEXT_LEN: usize = size_of_val("Hello");
const BYTES_SIZE: usize = size_of::<&[u8]>();
const BYTES_ALIGN: usize = align_of::<&[u8]>();
const WORDS_SIZE: usize = size_of::<&[u128]>();
const WORDS_ALIGN: usize = align_of::<&[u128]>();
const TEXT_SIZE: usize = size_of::<&str>();
const TEXT_ALIGN: usize = align_of::<&str>();
const RAW_SIZE: usize = size_of::<*const [u8]>();
const RAW_ALIGN: usize = align_of::<*const [u8]>();
const DYN_SIZE: usize = size_of::<&dyn Measure>();
const DYN_ALIGN: usize = align_of::<&dyn Measure>();
const REF_SIZE: usize = size_of::<&&[u8]>();
const REF_ALIGN: usize = align_of::<&&[u8]>();

const U_OFFSET: usize = offset_of!(Unsigned, val);
const I_OFFSET: usize = offset_of!(Signed, val);
const INNER_OFFSET: usize = offset_of!(Nested, inner);
const VALUE_OFFSET: usize = offset_of!(Nested, inner.val);
const ITEMS_OFFSET: usize = offset_of!(Nested, items);
const TAIL_OFFSET: usize = offset_of!(Nested, tail);

macro_rules! layout {
    ($ty:ty, $size:ident, $align:ident, $bytes:literal, $alignment:literal) => {{
        assert_eq!($size, $bytes);
        assert_eq!($align, $alignment);
        assert_eq!(size_of::<$ty>(), $size);
        assert_eq!(align_of::<$ty>(), $align);
    }};
}

fn main() {
    layout!(u128, U_SIZE, U_ALIGN, 16usize, 8usize);
    layout!(i128, I_SIZE, I_ALIGN, 16usize, 8usize);
    layout!(Unsigned, UW_SIZE, UW_ALIGN, 24usize, 8usize);
    layout!(Signed, IW_SIZE, IW_ALIGN, 24usize, 8usize);
    layout!(Nested, NEST_SIZE, NEST_ALIGN, 80usize, 8usize);
    layout!([u128; 2], PAIR_SIZE, PAIR_ALIGN, 32usize, 8usize);
    layout!(Flag, FLAG_SIZE, FLAG_ALIGN, 4usize, 4usize);
    assert_eq!(FLAGS[1] as u32, 1u32);
    layout!(Tagged, TAG_SIZE, TAG_ALIGN, 24usize, 8usize);
    layout!(Option<u128>, OPT_SIZE, OPT_ALIGN, 24usize, 8usize);
    layout!(&[u8], BYTES_SIZE, BYTES_ALIGN, 16usize, 8usize);
    layout!(&[u128], WORDS_SIZE, WORDS_ALIGN, 16usize, 8usize);
    layout!(&str, TEXT_SIZE, TEXT_ALIGN, 16usize, 8usize);
    layout!(*const [u8], RAW_SIZE, RAW_ALIGN, 16usize, 8usize);
    layout!(&dyn Measure, DYN_SIZE, DYN_ALIGN, 16usize, 8usize);
    layout!(&&[u8], REF_SIZE, REF_ALIGN, 8usize, 8usize);

    let n = Nested {
        head: 1, code: 2, count: 3, inner: Unsigned { tag: 4, val: 5u128 },
        items: [6u128, 7u128], tail: 8, end: 9,
    };
    let s = Signed { tag: 1, val: -1i128 };
    let base = &n as *const Nested as usize;
    let inner = &n.inner as *const Unsigned as usize;
    assert_eq!(inner - base, INNER_OFFSET);
    assert_eq!((&n.inner.val as *const u128 as usize) - base, VALUE_OFFSET);
    assert_eq!(offset_of!(Nested, inner.val), VALUE_OFFSET);
    assert_eq!((&n.inner.val as *const u128 as usize) - inner, U_OFFSET);
    assert_eq!((&s.val as *const i128 as usize) - (&s as *const Signed as usize), I_OFFSET);
    assert_eq!((&n.items[0] as *const u128 as usize) - base, ITEMS_OFFSET);
    assert_eq!((&n.items[1] as *const u128 as usize) - base, ITEMS_OFFSET + U_SIZE);
    assert_eq!((&n.tail as *const u64 as usize) - base, TAIL_OFFSET);
    assert_eq!(read_dyn(&n.inner), 4u8);

    let bytes: &[u8] = b"xyz";
    let words: &[u128] = &n.items;
    assert_eq!(SAMPLE_SIZE, size_of_val(bytes));
    assert_eq!(SAMPLE_ALIGN, align_of_val(bytes));
    assert_eq!(TEXT_LEN, 5usize);
    assert_eq!(size_of_val(bytes), 3usize);
    assert_eq!(align_of_val(bytes), 1usize);
    assert_eq!(size_of_val(words), PAIR_SIZE);
    assert_eq!(align_of_val(words), U_ALIGN);

    let tagged = Tagged::Wide(10u128);
    if let Tagged::Wide(value) = &tagged {
        let addr = value as *const u128 as usize;
        assert_eq!(addr - (&tagged as *const Tagged as usize), TAG_SIZE - U_SIZE);
    } else {
        panic!("missing tagged payload");
    }
    let opt: Option<u128> = Some(11u128);
    if let Some(value) = &opt {
        let addr = value as *const u128 as usize;
        assert_eq!(addr - (&opt as *const Option<u128> as usize), OPT_SIZE - U_SIZE);
    } else {
        panic!("missing option payload");
    }

    // The closure type is anonymous. Its move captures have the same order
    // and types as Unsigned, so check both its size and actual capture gap.
    let tag = 1u8;
    let val = 2u128;
    let capture = move || {
        let start = &tag as *const u8 as usize;
        (&val as *const u128 as usize) - start
    };
    assert_eq!(size_of_val(&capture), UW_SIZE);
    assert_eq!(align_of_val(&capture), UW_ALIGN);
    assert_eq!(capture(), U_OFFSET);
}
