use core::cell::{RefCell, Ref, RefMut};
use core::cmp::Ordering;
use core::ops::{BitOrAssign, AddAssign};

// A normal build excludes both the testing module and its caller.
#[cfg(test)]
mod testing {
    pub fn heap() -> u32 { 42 }
}

#[test]
fn test_only_dependency() {
    assert_eq!(testing::heap(), 42);
}

struct Flags(u32);

// Local names must not capture the error types inside core::cell.
struct BorrowError(u32);
struct BorrowMutError(u32);

impl BitOrAssign for Flags {
    fn bitor_assign(&mut self, rhs: Self) { self.0 |= rhs.0; }
}

impl AddAssign for Flags {
    fn add_assign(&mut self, rhs: Self) { self.0 += rhs.0; }
}

struct Header { root: [u8; 32] }

impl Header {
    fn lane(&self, lanes: [u32; 4]) -> u32 { lanes[3] + self.root[0] as u32 }

    fn decode(h: &[u8]) -> Self {
        let root = h[24..].try_into().expect("32 root bytes");
        Self { root }
    }
}

struct Tagged<V, Tag> { value: V, tag: Tag }

fn tagged<T>(value: Option<T>) -> Tagged<Option<T>, u8> {
    Tagged { value, tag: 7u8 }
}

fn main() {
    let mut h = [0u8; 56];
    h[24] = 24;
    h[55] = 55;
    let header = Header::decode(&h);
    assert_eq!(header.root[0], 24);
    assert_eq!(header.root[31], 55);
    let lanes = core::array::from_fn(|i| i as u32);
    assert_eq!(header.lane(lanes), 27);
    let filled = (1u32, &lanes[..]);
    let vacant = (0u32, &[][..]);
    let (first, second) = if h[24] == 24 { (filled, vacant) } else { (vacant, filled) };
    assert_eq!(first.1.len(), 4);
    assert_eq!(second.1.len(), 0);
    let empty: Tagged<Option<u32>, _> = tagged(None);
    assert!(empty.value.is_none());
    assert_eq!(empty.tag, 7);
    let local = BorrowError(40);
    let other = BorrowMutError(2);
    assert_eq!(local.0 + other.0, 42);
    let cell = RefCell::new(40i32);
    {
        let first = cell.borrow();
        {
            let second = cell.try_borrow().unwrap();
            assert_eq!(*first, *second);
            assert!(cell.try_borrow_mut().is_err());
        }
        assert!(cell.try_borrow_mut().is_err());
    }
    {
        let mut value: RefMut<'_, i32> = cell.try_borrow_mut().unwrap();
        assert!(cell.try_borrow().map_err(|_: core::cell::BorrowError| 1u8).is_err());
        assert!(cell.try_borrow_mut().map_err(|_: core::cell::BorrowMutError| 2u8).is_err());
        *value += 1;
    }
    {
        let mut value: RefMut<'_, i32> = cell.borrow_mut();
        *value += 1;
    }
    let view: Ref<'_, i32> = cell.borrow();
    let answer = 'blk: { break 'blk 42; };
    assert_eq!(*view, answer);
    let slot = RefCell::new(Some(42u32));
    assert_eq!(slot.take(), Some(42u32));
    assert!(slot.take().is_none());
    let number = RefCell::new(7u32);
    assert_eq!(number.take(), 7u32);
    assert_eq!(number.into_inner(), 0u32);
    assert_eq!(Ord::min(9u32, 3u32), 3);
    assert_eq!(Ord::max(9u32, 3u32), 9);
    assert!((7u64, false).max((7u64, true)).1);
    let values = [2u8, 3u8];
    let mut rest = values.iter();
    let _ = rest.next();
    assert_eq!(rest.as_slice(), &[3u8]);
    assert_eq!(rest.copied().chain(core::iter::once(0x80)).last(), Some(128u8));
    let mut output = [0u8; 4];
    let mut slots = output.iter_mut();
    for _ in 0..2 {
        for (&byte, slot) in values.iter().zip(slots.by_ref()) {
            *slot = byte;
        }
    }
    assert_eq!(output, [2u8, 3u8, 2u8, 3u8]);
    let sparse = [None, Some(9u8), Some(2u8)];
    let minimum: Option<u8> = sparse.iter().flatten().copied().min_by_key(|x| *x);
    assert_eq!(minimum, Some(2u8));
    assert_eq!(7u32.strict_add(5).strict_sub(2).strict_mul(4), 40u32);
    assert_eq!(f64::MANTISSA_DIGITS, 53u32);
    let order = match 'a'.cmp(&'b') {
        Ordering::Equal => Ordering::Equal,
        order @ (Ordering::Less | Ordering::Greater) => order,
    };
    assert_eq!(order, Ordering::Less);

    let mut flags = Flags(3);
    flags |= Flags(5);
    assert_eq!(flags.0, 7);
    flags += Flags(2);
    assert_eq!(flags.0, 9);

    let text = "__a-b--".trim_start_matches(|c| c == '_').trim_end_matches(|c| c == '-');
    assert_eq!(text, "a-b");
    assert_eq!(text.replace("-", "+").as_str(), "a+b");

    assert_eq!((-17i32).checked_rem(5).unwrap(), -2);
    assert_eq!(17u32.checked_rem(5).unwrap(), 2);
    assert!(17u32.checked_rem(0).is_none());
    assert_eq!((-17i32).checked_div_euclid(5).unwrap(), -4);
    assert_eq!((-17i128).checked_div_euclid(5).unwrap(), -4);
    assert_eq!(31u32.ilog2(), 4);
    assert_eq!(3u32.pow(4), 81);
    assert_eq!(20u8.saturating_pow(2), 255);
    assert_eq!(128u8.checked_add_signed(i8::MIN).unwrap(), 0);
    assert!(127u8.checked_add_signed(i8::MIN).is_none());
    assert_eq!(0u32.saturating_add_signed(-1), 0);
    assert_eq!(u32::MAX.saturating_add_signed(1), u32::MAX);
    assert_eq!(u64::MAX.checked_add_signed(-1).unwrap(), u64::MAX - 1);
    assert!(u64::MAX.checked_add_signed(1).is_none());
    assert_eq!(u128::MAX.saturating_add_signed(1), u128::MAX);
    assert!(0u128.checked_add_signed(i128::MIN).is_none());

    let values = [1u32, 2, 3, 4, 5];
    let pairs = values.chunks_exact(2);
    assert_eq!(pairs.len(), 2);
    assert_eq!(pairs.remainder().len(), 1);
    let data = [4u32, 5, 6];
    let mut rev = data.iter().rev();
    assert_eq!(rev.len(), 3);
    assert_eq!(*rev.next().unwrap(), 6);
    assert_eq!(rev.len(), 2);
    let zip = data.iter().zip([1u32, 2]);
    assert_eq!(zip.len(), 2);
    let mut mapped = data.into_iter().map(Flags);
    assert_eq!(mapped.next().unwrap().0, 4);

    let mut out = String::new();
    assert!(core::fmt::write(&mut out, format_args!("{:04x} {:?}", 7u32, true)).is_ok());
    assert_eq!(out.as_str(), "0007 true");
    assert_eq!(format!("{v:04x} {v}", v = 42u32).as_str(), "002a 42");

    // find borrows each &mut T for the predicate and returns the original item.
    let mut bits = [false, true, true];
    if let Some(bit) = bits.iter_mut().find(|bit| **bit) {
        *bit = false;
    }
    assert!(!bits[1]);
    assert!(bits[2]);
}
