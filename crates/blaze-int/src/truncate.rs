use super::{Cast, Truncate, resize_le};

impl Cast<u16, u8> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: u16) -> u8 {
        u8::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<u8> for u16 {
    #[inline(always)]
    fn truncated(self) -> u8 {
        Cast::<u16, u8>::truncate(self)
    }
}

impl Cast<u16, i8> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: u16) -> i8 {
        i8::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<i8> for u16 {
    #[inline(always)]
    fn truncated(self) -> i8 {
        Cast::<u16, i8>::truncate(self)
    }
}

impl Cast<u32, u8> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: u32) -> u8 {
        u8::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<u8> for u32 {
    #[inline(always)]
    fn truncated(self) -> u8 {
        Cast::<u32, u8>::truncate(self)
    }
}

impl Cast<u32, u16> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: u32) -> u16 {
        u16::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<u16> for u32 {
    #[inline(always)]
    fn truncated(self) -> u16 {
        Cast::<u32, u16>::truncate(self)
    }
}

impl Cast<u32, i8> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: u32) -> i8 {
        i8::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<i8> for u32 {
    #[inline(always)]
    fn truncated(self) -> i8 {
        Cast::<u32, i8>::truncate(self)
    }
}

impl Cast<u32, i16> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: u32) -> i16 {
        i16::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<i16> for u32 {
    #[inline(always)]
    fn truncated(self) -> i16 {
        Cast::<u32, i16>::truncate(self)
    }
}

impl Cast<u64, u8> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: u64) -> u8 {
        u8::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<u8> for u64 {
    #[inline(always)]
    fn truncated(self) -> u8 {
        Cast::<u64, u8>::truncate(self)
    }
}

impl Cast<u64, u16> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: u64) -> u16 {
        u16::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<u16> for u64 {
    #[inline(always)]
    fn truncated(self) -> u16 {
        Cast::<u64, u16>::truncate(self)
    }
}

impl Cast<u64, u32> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: u64) -> u32 {
        u32::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<u32> for u64 {
    #[inline(always)]
    fn truncated(self) -> u32 {
        Cast::<u64, u32>::truncate(self)
    }
}

impl Cast<u64, usize> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: u64) -> usize {
        usize::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<usize> for u64 {
    #[inline(always)]
    fn truncated(self) -> usize {
        Cast::<u64, usize>::truncate(self)
    }
}

impl Cast<u64, i8> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: u64) -> i8 {
        i8::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<i8> for u64 {
    #[inline(always)]
    fn truncated(self) -> i8 {
        Cast::<u64, i8>::truncate(self)
    }
}

impl Cast<u64, i16> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: u64) -> i16 {
        i16::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<i16> for u64 {
    #[inline(always)]
    fn truncated(self) -> i16 {
        Cast::<u64, i16>::truncate(self)
    }
}

impl Cast<u64, i32> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: u64) -> i32 {
        i32::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<i32> for u64 {
    #[inline(always)]
    fn truncated(self) -> i32 {
        Cast::<u64, i32>::truncate(self)
    }
}

impl Cast<u64, isize> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: u64) -> isize {
        isize::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<isize> for u64 {
    #[inline(always)]
    fn truncated(self) -> isize {
        Cast::<u64, isize>::truncate(self)
    }
}

impl Cast<u128, u8> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: u128) -> u8 {
        u8::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<u8> for u128 {
    #[inline(always)]
    fn truncated(self) -> u8 {
        Cast::<u128, u8>::truncate(self)
    }
}

impl Cast<u128, u16> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: u128) -> u16 {
        u16::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<u16> for u128 {
    #[inline(always)]
    fn truncated(self) -> u16 {
        Cast::<u128, u16>::truncate(self)
    }
}

impl Cast<u128, u32> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: u128) -> u32 {
        u32::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<u32> for u128 {
    #[inline(always)]
    fn truncated(self) -> u32 {
        Cast::<u128, u32>::truncate(self)
    }
}

impl Cast<u128, u64> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: u128) -> u64 {
        u64::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<u64> for u128 {
    #[inline(always)]
    fn truncated(self) -> u64 {
        Cast::<u128, u64>::truncate(self)
    }
}

impl Cast<u128, usize> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: u128) -> usize {
        usize::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<usize> for u128 {
    #[inline(always)]
    fn truncated(self) -> usize {
        Cast::<u128, usize>::truncate(self)
    }
}

impl Cast<u128, i8> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: u128) -> i8 {
        i8::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<i8> for u128 {
    #[inline(always)]
    fn truncated(self) -> i8 {
        Cast::<u128, i8>::truncate(self)
    }
}

impl Cast<u128, i16> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: u128) -> i16 {
        i16::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<i16> for u128 {
    #[inline(always)]
    fn truncated(self) -> i16 {
        Cast::<u128, i16>::truncate(self)
    }
}

impl Cast<u128, i32> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: u128) -> i32 {
        i32::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<i32> for u128 {
    #[inline(always)]
    fn truncated(self) -> i32 {
        Cast::<u128, i32>::truncate(self)
    }
}

impl Cast<u128, i64> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: u128) -> i64 {
        i64::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<i64> for u128 {
    #[inline(always)]
    fn truncated(self) -> i64 {
        Cast::<u128, i64>::truncate(self)
    }
}

impl Cast<u128, isize> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: u128) -> isize {
        isize::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<isize> for u128 {
    #[inline(always)]
    fn truncated(self) -> isize {
        Cast::<u128, isize>::truncate(self)
    }
}

impl Cast<usize, u8> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: usize) -> u8 {
        u8::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<u8> for usize {
    #[inline(always)]
    fn truncated(self) -> u8 {
        Cast::<usize, u8>::truncate(self)
    }
}

impl Cast<usize, u16> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: usize) -> u16 {
        u16::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<u16> for usize {
    #[inline(always)]
    fn truncated(self) -> u16 {
        Cast::<usize, u16>::truncate(self)
    }
}

impl Cast<usize, u32> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: usize) -> u32 {
        u32::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<u32> for usize {
    #[inline(always)]
    fn truncated(self) -> u32 {
        Cast::<usize, u32>::truncate(self)
    }
}

impl Cast<usize, i8> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: usize) -> i8 {
        i8::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<i8> for usize {
    #[inline(always)]
    fn truncated(self) -> i8 {
        Cast::<usize, i8>::truncate(self)
    }
}

impl Cast<usize, i16> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: usize) -> i16 {
        i16::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<i16> for usize {
    #[inline(always)]
    fn truncated(self) -> i16 {
        Cast::<usize, i16>::truncate(self)
    }
}

impl Cast<usize, i32> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: usize) -> i32 {
        i32::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<i32> for usize {
    #[inline(always)]
    fn truncated(self) -> i32 {
        Cast::<usize, i32>::truncate(self)
    }
}

impl Cast<i16, u8> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: i16) -> u8 {
        u8::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<u8> for i16 {
    #[inline(always)]
    fn truncated(self) -> u8 {
        Cast::<i16, u8>::truncate(self)
    }
}

impl Cast<i16, i8> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: i16) -> i8 {
        i8::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<i8> for i16 {
    #[inline(always)]
    fn truncated(self) -> i8 {
        Cast::<i16, i8>::truncate(self)
    }
}

impl Cast<i32, u8> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: i32) -> u8 {
        u8::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<u8> for i32 {
    #[inline(always)]
    fn truncated(self) -> u8 {
        Cast::<i32, u8>::truncate(self)
    }
}

impl Cast<i32, u16> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: i32) -> u16 {
        u16::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<u16> for i32 {
    #[inline(always)]
    fn truncated(self) -> u16 {
        Cast::<i32, u16>::truncate(self)
    }
}

impl Cast<i32, i8> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: i32) -> i8 {
        i8::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<i8> for i32 {
    #[inline(always)]
    fn truncated(self) -> i8 {
        Cast::<i32, i8>::truncate(self)
    }
}

impl Cast<i32, i16> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: i32) -> i16 {
        i16::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<i16> for i32 {
    #[inline(always)]
    fn truncated(self) -> i16 {
        Cast::<i32, i16>::truncate(self)
    }
}

impl Cast<i64, u8> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: i64) -> u8 {
        u8::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<u8> for i64 {
    #[inline(always)]
    fn truncated(self) -> u8 {
        Cast::<i64, u8>::truncate(self)
    }
}

impl Cast<i64, u16> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: i64) -> u16 {
        u16::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<u16> for i64 {
    #[inline(always)]
    fn truncated(self) -> u16 {
        Cast::<i64, u16>::truncate(self)
    }
}

impl Cast<i64, u32> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: i64) -> u32 {
        u32::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<u32> for i64 {
    #[inline(always)]
    fn truncated(self) -> u32 {
        Cast::<i64, u32>::truncate(self)
    }
}

impl Cast<i64, usize> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: i64) -> usize {
        usize::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<usize> for i64 {
    #[inline(always)]
    fn truncated(self) -> usize {
        Cast::<i64, usize>::truncate(self)
    }
}

impl Cast<i64, i8> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: i64) -> i8 {
        i8::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<i8> for i64 {
    #[inline(always)]
    fn truncated(self) -> i8 {
        Cast::<i64, i8>::truncate(self)
    }
}

impl Cast<i64, i16> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: i64) -> i16 {
        i16::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<i16> for i64 {
    #[inline(always)]
    fn truncated(self) -> i16 {
        Cast::<i64, i16>::truncate(self)
    }
}

impl Cast<i64, i32> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: i64) -> i32 {
        i32::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<i32> for i64 {
    #[inline(always)]
    fn truncated(self) -> i32 {
        Cast::<i64, i32>::truncate(self)
    }
}

impl Cast<i64, isize> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: i64) -> isize {
        isize::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<isize> for i64 {
    #[inline(always)]
    fn truncated(self) -> isize {
        Cast::<i64, isize>::truncate(self)
    }
}

impl Cast<i128, u8> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: i128) -> u8 {
        u8::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<u8> for i128 {
    #[inline(always)]
    fn truncated(self) -> u8 {
        Cast::<i128, u8>::truncate(self)
    }
}

impl Cast<i128, u16> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: i128) -> u16 {
        u16::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<u16> for i128 {
    #[inline(always)]
    fn truncated(self) -> u16 {
        Cast::<i128, u16>::truncate(self)
    }
}

impl Cast<i128, u32> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: i128) -> u32 {
        u32::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<u32> for i128 {
    #[inline(always)]
    fn truncated(self) -> u32 {
        Cast::<i128, u32>::truncate(self)
    }
}

impl Cast<i128, u64> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: i128) -> u64 {
        u64::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<u64> for i128 {
    #[inline(always)]
    fn truncated(self) -> u64 {
        Cast::<i128, u64>::truncate(self)
    }
}

impl Cast<i128, usize> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: i128) -> usize {
        usize::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<usize> for i128 {
    #[inline(always)]
    fn truncated(self) -> usize {
        Cast::<i128, usize>::truncate(self)
    }
}

impl Cast<i128, i8> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: i128) -> i8 {
        i8::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<i8> for i128 {
    #[inline(always)]
    fn truncated(self) -> i8 {
        Cast::<i128, i8>::truncate(self)
    }
}

impl Cast<i128, i16> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: i128) -> i16 {
        i16::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<i16> for i128 {
    #[inline(always)]
    fn truncated(self) -> i16 {
        Cast::<i128, i16>::truncate(self)
    }
}

impl Cast<i128, i32> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: i128) -> i32 {
        i32::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<i32> for i128 {
    #[inline(always)]
    fn truncated(self) -> i32 {
        Cast::<i128, i32>::truncate(self)
    }
}

impl Cast<i128, i64> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: i128) -> i64 {
        i64::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<i64> for i128 {
    #[inline(always)]
    fn truncated(self) -> i64 {
        Cast::<i128, i64>::truncate(self)
    }
}

impl Cast<i128, isize> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: i128) -> isize {
        isize::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<isize> for i128 {
    #[inline(always)]
    fn truncated(self) -> isize {
        Cast::<i128, isize>::truncate(self)
    }
}

impl Cast<isize, u8> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: isize) -> u8 {
        u8::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<u8> for isize {
    #[inline(always)]
    fn truncated(self) -> u8 {
        Cast::<isize, u8>::truncate(self)
    }
}

impl Cast<isize, u16> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: isize) -> u16 {
        u16::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<u16> for isize {
    #[inline(always)]
    fn truncated(self) -> u16 {
        Cast::<isize, u16>::truncate(self)
    }
}

impl Cast<isize, u32> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: isize) -> u32 {
        u32::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<u32> for isize {
    #[inline(always)]
    fn truncated(self) -> u32 {
        Cast::<isize, u32>::truncate(self)
    }
}

impl Cast<isize, i8> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: isize) -> i8 {
        i8::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<i8> for isize {
    #[inline(always)]
    fn truncated(self) -> i8 {
        Cast::<isize, i8>::truncate(self)
    }
}

impl Cast<isize, i16> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: isize) -> i16 {
        i16::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<i16> for isize {
    #[inline(always)]
    fn truncated(self) -> i16 {
        Cast::<isize, i16>::truncate(self)
    }
}

impl Cast<isize, i32> {
    /// The low bits of the source, on purpose.
    #[inline(always)]
    pub const fn truncate(x: isize) -> i32 {
        i32::from_le_bytes(resize_le(&x.to_le_bytes(), 0))
    }
}

impl Truncate<i32> for isize {
    #[inline(always)]
    fn truncated(self) -> i32 {
        Cast::<isize, i32>::truncate(self)
    }
}
