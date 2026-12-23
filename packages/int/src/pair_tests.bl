//! Each call checks one conversion and returns its target for the coverage assertions.

use super::Cast;
use super::tests::{Primitive, check_narrow, check_truncate, check_widen, each_other_once};

impl Primitive for u8 {
    type Bytes = [u8; core::mem::size_of::<u8>()];
    const NAME: &'static str = "u8";
    const MIN: Self = u8::MIN;
    const MAX: Self = u8::MAX;
    const ZERO: Self = 0;
    const CASES: [Self; 9] = [
        Self::MIN, Self::MIN + 1, Self::MAX - 1, Self::MAX,
        0, 1, Self::wrapping_sub(0, 1), Self::MAX / 2, Self::MAX / 2 + 1,
    ];

    fn big_endian(self) -> Self::Bytes {
        self.to_be_bytes()
    }

    fn neighbors(self) -> [Self; 3] {
        [self, self.wrapping_add(1), self.wrapping_sub(1)]
    }
}

impl Primitive for u16 {
    type Bytes = [u8; core::mem::size_of::<u16>()];
    const NAME: &'static str = "u16";
    const MIN: Self = u16::MIN;
    const MAX: Self = u16::MAX;
    const ZERO: Self = 0;
    const CASES: [Self; 9] = [
        Self::MIN, Self::MIN + 1, Self::MAX - 1, Self::MAX,
        0, 1, Self::wrapping_sub(0, 1), Self::MAX / 2, Self::MAX / 2 + 1,
    ];

    fn big_endian(self) -> Self::Bytes {
        self.to_be_bytes()
    }

    fn neighbors(self) -> [Self; 3] {
        [self, self.wrapping_add(1), self.wrapping_sub(1)]
    }
}

impl Primitive for u32 {
    type Bytes = [u8; core::mem::size_of::<u32>()];
    const NAME: &'static str = "u32";
    const MIN: Self = u32::MIN;
    const MAX: Self = u32::MAX;
    const ZERO: Self = 0;
    const CASES: [Self; 9] = [
        Self::MIN, Self::MIN + 1, Self::MAX - 1, Self::MAX,
        0, 1, Self::wrapping_sub(0, 1), Self::MAX / 2, Self::MAX / 2 + 1,
    ];

    fn big_endian(self) -> Self::Bytes {
        self.to_be_bytes()
    }

    fn neighbors(self) -> [Self; 3] {
        [self, self.wrapping_add(1), self.wrapping_sub(1)]
    }
}

impl Primitive for u64 {
    type Bytes = [u8; core::mem::size_of::<u64>()];
    const NAME: &'static str = "u64";
    const MIN: Self = u64::MIN;
    const MAX: Self = u64::MAX;
    const ZERO: Self = 0;
    const CASES: [Self; 9] = [
        Self::MIN, Self::MIN + 1, Self::MAX - 1, Self::MAX,
        0, 1, Self::wrapping_sub(0, 1), Self::MAX / 2, Self::MAX / 2 + 1,
    ];

    fn big_endian(self) -> Self::Bytes {
        self.to_be_bytes()
    }

    fn neighbors(self) -> [Self; 3] {
        [self, self.wrapping_add(1), self.wrapping_sub(1)]
    }
}

impl Primitive for u128 {
    type Bytes = [u8; core::mem::size_of::<u128>()];
    const NAME: &'static str = "u128";
    const MIN: Self = u128::MIN;
    const MAX: Self = u128::MAX;
    const ZERO: Self = 0;
    const CASES: [Self; 9] = [
        Self::MIN, Self::MIN + 1, Self::MAX - 1, Self::MAX,
        0, 1, Self::wrapping_sub(0, 1), Self::MAX / 2, Self::MAX / 2 + 1,
    ];

    fn big_endian(self) -> Self::Bytes {
        self.to_be_bytes()
    }

    fn neighbors(self) -> [Self; 3] {
        [self, self.wrapping_add(1), self.wrapping_sub(1)]
    }
}

impl Primitive for usize {
    type Bytes = [u8; core::mem::size_of::<usize>()];
    const NAME: &'static str = "usize";
    const MIN: Self = usize::MIN;
    const MAX: Self = usize::MAX;
    const ZERO: Self = 0;
    const CASES: [Self; 9] = [
        Self::MIN, Self::MIN + 1, Self::MAX - 1, Self::MAX,
        0, 1, Self::wrapping_sub(0, 1), Self::MAX / 2, Self::MAX / 2 + 1,
    ];

    fn big_endian(self) -> Self::Bytes {
        self.to_be_bytes()
    }

    fn neighbors(self) -> [Self; 3] {
        [self, self.wrapping_add(1), self.wrapping_sub(1)]
    }
}

impl Primitive for i8 {
    type Bytes = [u8; core::mem::size_of::<i8>()];
    const NAME: &'static str = "i8";
    const MIN: Self = i8::MIN;
    const MAX: Self = i8::MAX;
    const ZERO: Self = 0;
    const CASES: [Self; 9] = [
        Self::MIN, Self::MIN + 1, Self::MAX - 1, Self::MAX,
        0, 1, Self::wrapping_sub(0, 1), Self::MAX / 2, Self::MAX / 2 + 1,
    ];

    fn big_endian(self) -> Self::Bytes {
        self.to_be_bytes()
    }

    fn neighbors(self) -> [Self; 3] {
        [self, self.wrapping_add(1), self.wrapping_sub(1)]
    }
}

impl Primitive for i16 {
    type Bytes = [u8; core::mem::size_of::<i16>()];
    const NAME: &'static str = "i16";
    const MIN: Self = i16::MIN;
    const MAX: Self = i16::MAX;
    const ZERO: Self = 0;
    const CASES: [Self; 9] = [
        Self::MIN, Self::MIN + 1, Self::MAX - 1, Self::MAX,
        0, 1, Self::wrapping_sub(0, 1), Self::MAX / 2, Self::MAX / 2 + 1,
    ];

    fn big_endian(self) -> Self::Bytes {
        self.to_be_bytes()
    }

    fn neighbors(self) -> [Self; 3] {
        [self, self.wrapping_add(1), self.wrapping_sub(1)]
    }
}

impl Primitive for i32 {
    type Bytes = [u8; core::mem::size_of::<i32>()];
    const NAME: &'static str = "i32";
    const MIN: Self = i32::MIN;
    const MAX: Self = i32::MAX;
    const ZERO: Self = 0;
    const CASES: [Self; 9] = [
        Self::MIN, Self::MIN + 1, Self::MAX - 1, Self::MAX,
        0, 1, Self::wrapping_sub(0, 1), Self::MAX / 2, Self::MAX / 2 + 1,
    ];

    fn big_endian(self) -> Self::Bytes {
        self.to_be_bytes()
    }

    fn neighbors(self) -> [Self; 3] {
        [self, self.wrapping_add(1), self.wrapping_sub(1)]
    }
}

impl Primitive for i64 {
    type Bytes = [u8; core::mem::size_of::<i64>()];
    const NAME: &'static str = "i64";
    const MIN: Self = i64::MIN;
    const MAX: Self = i64::MAX;
    const ZERO: Self = 0;
    const CASES: [Self; 9] = [
        Self::MIN, Self::MIN + 1, Self::MAX - 1, Self::MAX,
        0, 1, Self::wrapping_sub(0, 1), Self::MAX / 2, Self::MAX / 2 + 1,
    ];

    fn big_endian(self) -> Self::Bytes {
        self.to_be_bytes()
    }

    fn neighbors(self) -> [Self; 3] {
        [self, self.wrapping_add(1), self.wrapping_sub(1)]
    }
}

impl Primitive for i128 {
    type Bytes = [u8; core::mem::size_of::<i128>()];
    const NAME: &'static str = "i128";
    const MIN: Self = i128::MIN;
    const MAX: Self = i128::MAX;
    const ZERO: Self = 0;
    const CASES: [Self; 9] = [
        Self::MIN, Self::MIN + 1, Self::MAX - 1, Self::MAX,
        0, 1, Self::wrapping_sub(0, 1), Self::MAX / 2, Self::MAX / 2 + 1,
    ];

    fn big_endian(self) -> Self::Bytes {
        self.to_be_bytes()
    }

    fn neighbors(self) -> [Self; 3] {
        [self, self.wrapping_add(1), self.wrapping_sub(1)]
    }
}

impl Primitive for isize {
    type Bytes = [u8; core::mem::size_of::<isize>()];
    const NAME: &'static str = "isize";
    const MIN: Self = isize::MIN;
    const MAX: Self = isize::MAX;
    const ZERO: Self = 0;
    const CASES: [Self; 9] = [
        Self::MIN, Self::MIN + 1, Self::MAX - 1, Self::MAX,
        0, 1, Self::wrapping_sub(0, 1), Self::MAX / 2, Self::MAX / 2 + 1,
    ];

    fn big_endian(self) -> Self::Bytes {
        self.to_be_bytes()
    }

    fn neighbors(self) -> [Self; 3] {
        [self, self.wrapping_add(1), self.wrapping_sub(1)]
    }
}

#[test]
fn every_pair_at_its_edges() {
    let widened = [
        check_widen(Cast::<u8, u16>::widen),
        check_widen(Cast::<u8, u32>::widen),
        check_widen(Cast::<u8, u64>::widen),
        check_widen(Cast::<u8, u128>::widen),
        check_widen(Cast::<u8, usize>::widen),
        check_widen(Cast::<u8, i16>::widen),
        check_widen(Cast::<u8, i32>::widen),
        check_widen(Cast::<u8, i64>::widen),
        check_widen(Cast::<u8, i128>::widen),
        check_widen(Cast::<u8, isize>::widen),
    ];
    let narrowed = [
        check_narrow(Cast::<u8, i8>::narrow, Cast::<u8, i8>::saturate, Cast::<u8, i8>::narrow_or_stop),
    ];
    let truncated = [];
    each_other_once("u8", &widened, &narrowed, &truncated);

    let widened = [
        check_widen(Cast::<u16, u32>::widen),
        check_widen(Cast::<u16, u64>::widen),
        check_widen(Cast::<u16, u128>::widen),
        check_widen(Cast::<u16, usize>::widen),
        check_widen(Cast::<u16, i32>::widen),
        check_widen(Cast::<u16, i64>::widen),
        check_widen(Cast::<u16, i128>::widen),
        #[cfg(any(target_pointer_width = "32", target_pointer_width = "64"))]
        check_widen(Cast::<u16, isize>::widen),
        #[cfg(not(any(target_pointer_width = "32", target_pointer_width = "64")))]
        isize::NAME,
    ];
    let narrowed = [
        check_narrow(Cast::<u16, u8>::narrow, Cast::<u16, u8>::saturate, Cast::<u16, u8>::narrow_or_stop),
        check_narrow(Cast::<u16, i8>::narrow, Cast::<u16, i8>::saturate, Cast::<u16, i8>::narrow_or_stop),
        check_narrow(Cast::<u16, i16>::narrow, Cast::<u16, i16>::saturate, Cast::<u16, i16>::narrow_or_stop),
    ];
    let truncated = [
        check_truncate(Cast::<u16, u8>::truncate),
        check_truncate(Cast::<u16, i8>::truncate),
    ];
    each_other_once("u16", &widened, &narrowed, &truncated);

    let widened = [
        check_widen(Cast::<u32, u64>::widen),
        check_widen(Cast::<u32, u128>::widen),
        check_widen(Cast::<u32, i64>::widen),
        check_widen(Cast::<u32, i128>::widen),
        #[cfg(any(target_pointer_width = "32", target_pointer_width = "64"))]
        check_widen(Cast::<u32, usize>::widen),
        #[cfg(not(any(target_pointer_width = "32", target_pointer_width = "64")))]
        usize::NAME,
    ];
    let narrowed = [
        check_narrow(Cast::<u32, u8>::narrow, Cast::<u32, u8>::saturate, Cast::<u32, u8>::narrow_or_stop),
        check_narrow(Cast::<u32, u16>::narrow, Cast::<u32, u16>::saturate, Cast::<u32, u16>::narrow_or_stop),
        check_narrow(Cast::<u32, i8>::narrow, Cast::<u32, i8>::saturate, Cast::<u32, i8>::narrow_or_stop),
        check_narrow(Cast::<u32, i16>::narrow, Cast::<u32, i16>::saturate, Cast::<u32, i16>::narrow_or_stop),
        check_narrow(Cast::<u32, i32>::narrow, Cast::<u32, i32>::saturate, Cast::<u32, i32>::narrow_or_stop),
        check_narrow(Cast::<u32, isize>::narrow, Cast::<u32, isize>::saturate, Cast::<u32, isize>::narrow_or_stop),
    ];
    let truncated = [
        check_truncate(Cast::<u32, u8>::truncate),
        check_truncate(Cast::<u32, u16>::truncate),
        check_truncate(Cast::<u32, i8>::truncate),
        check_truncate(Cast::<u32, i16>::truncate),
    ];
    each_other_once("u32", &widened, &narrowed, &truncated);

    let widened = [
        check_widen(Cast::<u64, u128>::widen),
        check_widen(Cast::<u64, i128>::widen),
    ];
    let narrowed = [
        check_narrow(Cast::<u64, u8>::narrow, Cast::<u64, u8>::saturate, Cast::<u64, u8>::narrow_or_stop),
        check_narrow(Cast::<u64, u16>::narrow, Cast::<u64, u16>::saturate, Cast::<u64, u16>::narrow_or_stop),
        check_narrow(Cast::<u64, u32>::narrow, Cast::<u64, u32>::saturate, Cast::<u64, u32>::narrow_or_stop),
        check_narrow(Cast::<u64, usize>::narrow, Cast::<u64, usize>::saturate, Cast::<u64, usize>::narrow_or_stop),
        check_narrow(Cast::<u64, i8>::narrow, Cast::<u64, i8>::saturate, Cast::<u64, i8>::narrow_or_stop),
        check_narrow(Cast::<u64, i16>::narrow, Cast::<u64, i16>::saturate, Cast::<u64, i16>::narrow_or_stop),
        check_narrow(Cast::<u64, i32>::narrow, Cast::<u64, i32>::saturate, Cast::<u64, i32>::narrow_or_stop),
        check_narrow(Cast::<u64, i64>::narrow, Cast::<u64, i64>::saturate, Cast::<u64, i64>::narrow_or_stop),
        check_narrow(Cast::<u64, isize>::narrow, Cast::<u64, isize>::saturate, Cast::<u64, isize>::narrow_or_stop),
    ];
    let truncated = [
        check_truncate(Cast::<u64, u8>::truncate),
        check_truncate(Cast::<u64, u16>::truncate),
        check_truncate(Cast::<u64, u32>::truncate),
        check_truncate(Cast::<u64, usize>::truncate),
        check_truncate(Cast::<u64, i8>::truncate),
        check_truncate(Cast::<u64, i16>::truncate),
        check_truncate(Cast::<u64, i32>::truncate),
        check_truncate(Cast::<u64, isize>::truncate),
    ];
    each_other_once("u64", &widened, &narrowed, &truncated);

    let widened = [];
    let narrowed = [
        check_narrow(Cast::<u128, u8>::narrow, Cast::<u128, u8>::saturate, Cast::<u128, u8>::narrow_or_stop),
        check_narrow(Cast::<u128, u16>::narrow, Cast::<u128, u16>::saturate, Cast::<u128, u16>::narrow_or_stop),
        check_narrow(Cast::<u128, u32>::narrow, Cast::<u128, u32>::saturate, Cast::<u128, u32>::narrow_or_stop),
        check_narrow(Cast::<u128, u64>::narrow, Cast::<u128, u64>::saturate, Cast::<u128, u64>::narrow_or_stop),
        check_narrow(Cast::<u128, usize>::narrow, Cast::<u128, usize>::saturate, Cast::<u128, usize>::narrow_or_stop),
        check_narrow(Cast::<u128, i8>::narrow, Cast::<u128, i8>::saturate, Cast::<u128, i8>::narrow_or_stop),
        check_narrow(Cast::<u128, i16>::narrow, Cast::<u128, i16>::saturate, Cast::<u128, i16>::narrow_or_stop),
        check_narrow(Cast::<u128, i32>::narrow, Cast::<u128, i32>::saturate, Cast::<u128, i32>::narrow_or_stop),
        check_narrow(Cast::<u128, i64>::narrow, Cast::<u128, i64>::saturate, Cast::<u128, i64>::narrow_or_stop),
        check_narrow(Cast::<u128, i128>::narrow, Cast::<u128, i128>::saturate, Cast::<u128, i128>::narrow_or_stop),
        check_narrow(Cast::<u128, isize>::narrow, Cast::<u128, isize>::saturate, Cast::<u128, isize>::narrow_or_stop),
    ];
    let truncated = [
        check_truncate(Cast::<u128, u8>::truncate),
        check_truncate(Cast::<u128, u16>::truncate),
        check_truncate(Cast::<u128, u32>::truncate),
        check_truncate(Cast::<u128, u64>::truncate),
        check_truncate(Cast::<u128, usize>::truncate),
        check_truncate(Cast::<u128, i8>::truncate),
        check_truncate(Cast::<u128, i16>::truncate),
        check_truncate(Cast::<u128, i32>::truncate),
        check_truncate(Cast::<u128, i64>::truncate),
        check_truncate(Cast::<u128, isize>::truncate),
    ];
    each_other_once("u128", &widened, &narrowed, &truncated);

    let widened = [
        check_widen(Cast::<usize, u64>::widen),
        check_widen(Cast::<usize, u128>::widen),
        check_widen(Cast::<usize, i128>::widen),
    ];
    let narrowed = [
        check_narrow(Cast::<usize, u8>::narrow, Cast::<usize, u8>::saturate, Cast::<usize, u8>::narrow_or_stop),
        check_narrow(Cast::<usize, u16>::narrow, Cast::<usize, u16>::saturate, Cast::<usize, u16>::narrow_or_stop),
        check_narrow(Cast::<usize, u32>::narrow, Cast::<usize, u32>::saturate, Cast::<usize, u32>::narrow_or_stop),
        check_narrow(Cast::<usize, i8>::narrow, Cast::<usize, i8>::saturate, Cast::<usize, i8>::narrow_or_stop),
        check_narrow(Cast::<usize, i16>::narrow, Cast::<usize, i16>::saturate, Cast::<usize, i16>::narrow_or_stop),
        check_narrow(Cast::<usize, i32>::narrow, Cast::<usize, i32>::saturate, Cast::<usize, i32>::narrow_or_stop),
        check_narrow(Cast::<usize, i64>::narrow, Cast::<usize, i64>::saturate, Cast::<usize, i64>::narrow_or_stop),
        check_narrow(Cast::<usize, isize>::narrow, Cast::<usize, isize>::saturate, Cast::<usize, isize>::narrow_or_stop),
    ];
    let truncated = [
        check_truncate(Cast::<usize, u8>::truncate),
        check_truncate(Cast::<usize, u16>::truncate),
        check_truncate(Cast::<usize, u32>::truncate),
        check_truncate(Cast::<usize, i8>::truncate),
        check_truncate(Cast::<usize, i16>::truncate),
        check_truncate(Cast::<usize, i32>::truncate),
    ];
    each_other_once("usize", &widened, &narrowed, &truncated);

    let widened = [
        check_widen(Cast::<i8, i16>::widen),
        check_widen(Cast::<i8, i32>::widen),
        check_widen(Cast::<i8, i64>::widen),
        check_widen(Cast::<i8, i128>::widen),
        check_widen(Cast::<i8, isize>::widen),
    ];
    let narrowed = [
        check_narrow(Cast::<i8, u8>::narrow, Cast::<i8, u8>::saturate, Cast::<i8, u8>::narrow_or_stop),
        check_narrow(Cast::<i8, u16>::narrow, Cast::<i8, u16>::saturate, Cast::<i8, u16>::narrow_or_stop),
        check_narrow(Cast::<i8, u32>::narrow, Cast::<i8, u32>::saturate, Cast::<i8, u32>::narrow_or_stop),
        check_narrow(Cast::<i8, u64>::narrow, Cast::<i8, u64>::saturate, Cast::<i8, u64>::narrow_or_stop),
        check_narrow(Cast::<i8, u128>::narrow, Cast::<i8, u128>::saturate, Cast::<i8, u128>::narrow_or_stop),
        check_narrow(Cast::<i8, usize>::narrow, Cast::<i8, usize>::saturate, Cast::<i8, usize>::narrow_or_stop),
    ];
    let truncated = [];
    each_other_once("i8", &widened, &narrowed, &truncated);

    let widened = [
        check_widen(Cast::<i16, i32>::widen),
        check_widen(Cast::<i16, i64>::widen),
        check_widen(Cast::<i16, i128>::widen),
        check_widen(Cast::<i16, isize>::widen),
    ];
    let narrowed = [
        check_narrow(Cast::<i16, u8>::narrow, Cast::<i16, u8>::saturate, Cast::<i16, u8>::narrow_or_stop),
        check_narrow(Cast::<i16, u16>::narrow, Cast::<i16, u16>::saturate, Cast::<i16, u16>::narrow_or_stop),
        check_narrow(Cast::<i16, u32>::narrow, Cast::<i16, u32>::saturate, Cast::<i16, u32>::narrow_or_stop),
        check_narrow(Cast::<i16, u64>::narrow, Cast::<i16, u64>::saturate, Cast::<i16, u64>::narrow_or_stop),
        check_narrow(Cast::<i16, u128>::narrow, Cast::<i16, u128>::saturate, Cast::<i16, u128>::narrow_or_stop),
        check_narrow(Cast::<i16, usize>::narrow, Cast::<i16, usize>::saturate, Cast::<i16, usize>::narrow_or_stop),
        check_narrow(Cast::<i16, i8>::narrow, Cast::<i16, i8>::saturate, Cast::<i16, i8>::narrow_or_stop),
    ];
    let truncated = [
        check_truncate(Cast::<i16, u8>::truncate),
        check_truncate(Cast::<i16, i8>::truncate),
    ];
    each_other_once("i16", &widened, &narrowed, &truncated);

    let widened = [
        check_widen(Cast::<i32, i64>::widen),
        check_widen(Cast::<i32, i128>::widen),
        #[cfg(any(target_pointer_width = "32", target_pointer_width = "64"))]
        check_widen(Cast::<i32, isize>::widen),
        #[cfg(not(any(target_pointer_width = "32", target_pointer_width = "64")))]
        isize::NAME,
    ];
    let narrowed = [
        check_narrow(Cast::<i32, u8>::narrow, Cast::<i32, u8>::saturate, Cast::<i32, u8>::narrow_or_stop),
        check_narrow(Cast::<i32, u16>::narrow, Cast::<i32, u16>::saturate, Cast::<i32, u16>::narrow_or_stop),
        check_narrow(Cast::<i32, u32>::narrow, Cast::<i32, u32>::saturate, Cast::<i32, u32>::narrow_or_stop),
        check_narrow(Cast::<i32, u64>::narrow, Cast::<i32, u64>::saturate, Cast::<i32, u64>::narrow_or_stop),
        check_narrow(Cast::<i32, u128>::narrow, Cast::<i32, u128>::saturate, Cast::<i32, u128>::narrow_or_stop),
        check_narrow(Cast::<i32, usize>::narrow, Cast::<i32, usize>::saturate, Cast::<i32, usize>::narrow_or_stop),
        check_narrow(Cast::<i32, i8>::narrow, Cast::<i32, i8>::saturate, Cast::<i32, i8>::narrow_or_stop),
        check_narrow(Cast::<i32, i16>::narrow, Cast::<i32, i16>::saturate, Cast::<i32, i16>::narrow_or_stop),
    ];
    let truncated = [
        check_truncate(Cast::<i32, u8>::truncate),
        check_truncate(Cast::<i32, u16>::truncate),
        check_truncate(Cast::<i32, i8>::truncate),
        check_truncate(Cast::<i32, i16>::truncate),
    ];
    each_other_once("i32", &widened, &narrowed, &truncated);

    let widened = [
        check_widen(Cast::<i64, i128>::widen),
    ];
    let narrowed = [
        check_narrow(Cast::<i64, u8>::narrow, Cast::<i64, u8>::saturate, Cast::<i64, u8>::narrow_or_stop),
        check_narrow(Cast::<i64, u16>::narrow, Cast::<i64, u16>::saturate, Cast::<i64, u16>::narrow_or_stop),
        check_narrow(Cast::<i64, u32>::narrow, Cast::<i64, u32>::saturate, Cast::<i64, u32>::narrow_or_stop),
        check_narrow(Cast::<i64, u64>::narrow, Cast::<i64, u64>::saturate, Cast::<i64, u64>::narrow_or_stop),
        check_narrow(Cast::<i64, u128>::narrow, Cast::<i64, u128>::saturate, Cast::<i64, u128>::narrow_or_stop),
        check_narrow(Cast::<i64, usize>::narrow, Cast::<i64, usize>::saturate, Cast::<i64, usize>::narrow_or_stop),
        check_narrow(Cast::<i64, i8>::narrow, Cast::<i64, i8>::saturate, Cast::<i64, i8>::narrow_or_stop),
        check_narrow(Cast::<i64, i16>::narrow, Cast::<i64, i16>::saturate, Cast::<i64, i16>::narrow_or_stop),
        check_narrow(Cast::<i64, i32>::narrow, Cast::<i64, i32>::saturate, Cast::<i64, i32>::narrow_or_stop),
        check_narrow(Cast::<i64, isize>::narrow, Cast::<i64, isize>::saturate, Cast::<i64, isize>::narrow_or_stop),
    ];
    let truncated = [
        check_truncate(Cast::<i64, u8>::truncate),
        check_truncate(Cast::<i64, u16>::truncate),
        check_truncate(Cast::<i64, u32>::truncate),
        check_truncate(Cast::<i64, usize>::truncate),
        check_truncate(Cast::<i64, i8>::truncate),
        check_truncate(Cast::<i64, i16>::truncate),
        check_truncate(Cast::<i64, i32>::truncate),
        check_truncate(Cast::<i64, isize>::truncate),
    ];
    each_other_once("i64", &widened, &narrowed, &truncated);

    let widened = [];
    let narrowed = [
        check_narrow(Cast::<i128, u8>::narrow, Cast::<i128, u8>::saturate, Cast::<i128, u8>::narrow_or_stop),
        check_narrow(Cast::<i128, u16>::narrow, Cast::<i128, u16>::saturate, Cast::<i128, u16>::narrow_or_stop),
        check_narrow(Cast::<i128, u32>::narrow, Cast::<i128, u32>::saturate, Cast::<i128, u32>::narrow_or_stop),
        check_narrow(Cast::<i128, u64>::narrow, Cast::<i128, u64>::saturate, Cast::<i128, u64>::narrow_or_stop),
        check_narrow(Cast::<i128, u128>::narrow, Cast::<i128, u128>::saturate, Cast::<i128, u128>::narrow_or_stop),
        check_narrow(Cast::<i128, usize>::narrow, Cast::<i128, usize>::saturate, Cast::<i128, usize>::narrow_or_stop),
        check_narrow(Cast::<i128, i8>::narrow, Cast::<i128, i8>::saturate, Cast::<i128, i8>::narrow_or_stop),
        check_narrow(Cast::<i128, i16>::narrow, Cast::<i128, i16>::saturate, Cast::<i128, i16>::narrow_or_stop),
        check_narrow(Cast::<i128, i32>::narrow, Cast::<i128, i32>::saturate, Cast::<i128, i32>::narrow_or_stop),
        check_narrow(Cast::<i128, i64>::narrow, Cast::<i128, i64>::saturate, Cast::<i128, i64>::narrow_or_stop),
        check_narrow(Cast::<i128, isize>::narrow, Cast::<i128, isize>::saturate, Cast::<i128, isize>::narrow_or_stop),
    ];
    let truncated = [
        check_truncate(Cast::<i128, u8>::truncate),
        check_truncate(Cast::<i128, u16>::truncate),
        check_truncate(Cast::<i128, u32>::truncate),
        check_truncate(Cast::<i128, u64>::truncate),
        check_truncate(Cast::<i128, usize>::truncate),
        check_truncate(Cast::<i128, i8>::truncate),
        check_truncate(Cast::<i128, i16>::truncate),
        check_truncate(Cast::<i128, i32>::truncate),
        check_truncate(Cast::<i128, i64>::truncate),
        check_truncate(Cast::<i128, isize>::truncate),
    ];
    each_other_once("i128", &widened, &narrowed, &truncated);

    let widened = [
        check_widen(Cast::<isize, i64>::widen),
        check_widen(Cast::<isize, i128>::widen),
    ];
    let narrowed = [
        check_narrow(Cast::<isize, u8>::narrow, Cast::<isize, u8>::saturate, Cast::<isize, u8>::narrow_or_stop),
        check_narrow(Cast::<isize, u16>::narrow, Cast::<isize, u16>::saturate, Cast::<isize, u16>::narrow_or_stop),
        check_narrow(Cast::<isize, u32>::narrow, Cast::<isize, u32>::saturate, Cast::<isize, u32>::narrow_or_stop),
        check_narrow(Cast::<isize, u64>::narrow, Cast::<isize, u64>::saturate, Cast::<isize, u64>::narrow_or_stop),
        check_narrow(Cast::<isize, u128>::narrow, Cast::<isize, u128>::saturate, Cast::<isize, u128>::narrow_or_stop),
        check_narrow(Cast::<isize, usize>::narrow, Cast::<isize, usize>::saturate, Cast::<isize, usize>::narrow_or_stop),
        check_narrow(Cast::<isize, i8>::narrow, Cast::<isize, i8>::saturate, Cast::<isize, i8>::narrow_or_stop),
        check_narrow(Cast::<isize, i16>::narrow, Cast::<isize, i16>::saturate, Cast::<isize, i16>::narrow_or_stop),
        check_narrow(Cast::<isize, i32>::narrow, Cast::<isize, i32>::saturate, Cast::<isize, i32>::narrow_or_stop),
    ];
    let truncated = [
        check_truncate(Cast::<isize, u8>::truncate),
        check_truncate(Cast::<isize, u16>::truncate),
        check_truncate(Cast::<isize, u32>::truncate),
        check_truncate(Cast::<isize, i8>::truncate),
        check_truncate(Cast::<isize, i16>::truncate),
        check_truncate(Cast::<isize, i32>::truncate),
    ];
    each_other_once("isize", &widened, &narrowed, &truncated);
}
