struct Ty(u32);

impl Ty {
    const INT0: u32 = 6;
    const UINT0: u32 = 12;
    const FLOAT0: u32 = 18;
}

const LOW: i32 = -7;
const HIGH: i32 = -3;
const LAST: char = 'f';

mod limits {
    pub const FIRST: u32 = 2;
    pub const END: u32 = 5;
}

const fn class(i: u32) -> u32 {
    match i {
        ..Ty::INT0 => 0,
        Ty::INT0..Ty::UINT0 => 1,
        Ty::UINT0..Ty::FLOAT0 => 2,
        Ty::FLOAT0..=u32::MAX => 3,
    }
}

const AFTER_INT: u32 = class(12);

fn signed(i: i32) -> u32 {
    match i {
        i32::MIN..LOW => 0,
        LOW..=HIGH => 1,
        -2..=0 => 2,
        1.. => 3,
    }
}

const fn wide(v: u128) -> bool {
    match v {
        0..=4 => false,
        5..=u128::MAX => true,
    }
}

const AT_MAX: bool = wide(u128::MAX);

fn main() {
    assert!((i128::MIN..=i128::MAX).contains(&i128::MIN));
    assert!(!(i128::MIN..i128::MAX).contains(&i128::MAX));
    assert!((0u128..=u128::MAX).contains(&u128::MAX));
    assert!((u128::MAX..0u128).is_empty());
    assert!(AT_MAX);
    assert!(!wide(4));
    assert!(wide(5));
    assert!(wide(u128::MAX));
    assert!(matches!(i128::MIN, i128::MIN..0));
    assert!(matches!(i128::MAX, 1..=i128::MAX));
    assert_eq!(class(5), 0);
    assert_eq!(class(6), 1);
    assert_eq!(class(11), 1);
    assert_eq!(class(12), 2);
    assert_eq!(AFTER_INT, 2);
    assert_eq!(class(17), 2);
    assert_eq!(class(18), 3);
    assert_eq!(class(u32::MAX), 3);
    assert_eq!(signed(-8), 0);
    assert_eq!(signed(-7), 1);
    assert_eq!(signed(-3), 1);
    assert_eq!(signed(-2), 2);
    assert_eq!(signed(1), 3);
    assert!(matches!(3u32, limits::FIRST..limits::END));
    assert!(!matches!(5u32, limits::FIRST..limits::END));
    assert!(matches!(2u32, limits::FIRST..=2));
    assert!(matches!(1u32, 0..limits::FIRST));
    assert!(matches!(-2i32, HIGH..));
    assert!(matches!('f', 'a'..=LAST));
    assert!(!matches!('g', 'a'..=LAST));
}
