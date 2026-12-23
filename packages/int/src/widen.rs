//! Only pairs whose entire range fits on every supported target get a primitive cast.
//! Keeping that proof here gives const callers the same extension as runtime callers.
use super::{Cast, Widen};

impl Cast<u8, u16> {
    /// The same value: every value of the source fits.
    #[inline(always)]
    pub const fn widen(x: u8) -> u16 {
        x as u16
    }
}

impl Widen<u16> for u8 {
    #[inline(always)]
    fn widened(self) -> u16 {
        Cast::<u8, u16>::widen(self)
    }
}

impl Cast<u8, u32> {
    /// The same value: every value of the source fits.
    #[inline(always)]
    pub const fn widen(x: u8) -> u32 {
        x as u32
    }
}

impl Widen<u32> for u8 {
    #[inline(always)]
    fn widened(self) -> u32 {
        Cast::<u8, u32>::widen(self)
    }
}

impl Cast<u8, u64> {
    /// The same value: every value of the source fits.
    #[inline(always)]
    pub const fn widen(x: u8) -> u64 {
        x as u64
    }
}

impl Widen<u64> for u8 {
    #[inline(always)]
    fn widened(self) -> u64 {
        Cast::<u8, u64>::widen(self)
    }
}

impl Cast<u8, u128> {
    /// The same value: every value of the source fits.
    #[inline(always)]
    pub const fn widen(x: u8) -> u128 {
        x as u128
    }
}

impl Widen<u128> for u8 {
    #[inline(always)]
    fn widened(self) -> u128 {
        Cast::<u8, u128>::widen(self)
    }
}

impl Cast<u8, usize> {
    /// The same value: every value of the source fits.
    #[inline(always)]
    pub const fn widen(x: u8) -> usize {
        x as usize
    }
}

impl Widen<usize> for u8 {
    #[inline(always)]
    fn widened(self) -> usize {
        Cast::<u8, usize>::widen(self)
    }
}

impl Cast<u8, i16> {
    /// The same value: every value of the source fits.
    #[inline(always)]
    pub const fn widen(x: u8) -> i16 {
        x as i16
    }
}

impl Widen<i16> for u8 {
    #[inline(always)]
    fn widened(self) -> i16 {
        Cast::<u8, i16>::widen(self)
    }
}

impl Cast<u8, i32> {
    /// The same value: every value of the source fits.
    #[inline(always)]
    pub const fn widen(x: u8) -> i32 {
        x as i32
    }
}

impl Widen<i32> for u8 {
    #[inline(always)]
    fn widened(self) -> i32 {
        Cast::<u8, i32>::widen(self)
    }
}

impl Cast<u8, i64> {
    /// The same value: every value of the source fits.
    #[inline(always)]
    pub const fn widen(x: u8) -> i64 {
        x as i64
    }
}

impl Widen<i64> for u8 {
    #[inline(always)]
    fn widened(self) -> i64 {
        Cast::<u8, i64>::widen(self)
    }
}

impl Cast<u8, i128> {
    /// The same value: every value of the source fits.
    #[inline(always)]
    pub const fn widen(x: u8) -> i128 {
        x as i128
    }
}

impl Widen<i128> for u8 {
    #[inline(always)]
    fn widened(self) -> i128 {
        Cast::<u8, i128>::widen(self)
    }
}

impl Cast<u8, isize> {
    /// The same value: every value of the source fits.
    #[inline(always)]
    pub const fn widen(x: u8) -> isize {
        x as isize
    }
}

impl Widen<isize> for u8 {
    #[inline(always)]
    fn widened(self) -> isize {
        Cast::<u8, isize>::widen(self)
    }
}

impl Cast<u16, u32> {
    /// The same value: every value of the source fits.
    #[inline(always)]
    pub const fn widen(x: u16) -> u32 {
        x as u32
    }
}

impl Widen<u32> for u16 {
    #[inline(always)]
    fn widened(self) -> u32 {
        Cast::<u16, u32>::widen(self)
    }
}

impl Cast<u16, u64> {
    /// The same value: every value of the source fits.
    #[inline(always)]
    pub const fn widen(x: u16) -> u64 {
        x as u64
    }
}

impl Widen<u64> for u16 {
    #[inline(always)]
    fn widened(self) -> u64 {
        Cast::<u16, u64>::widen(self)
    }
}

impl Cast<u16, u128> {
    /// The same value: every value of the source fits.
    #[inline(always)]
    pub const fn widen(x: u16) -> u128 {
        x as u128
    }
}

impl Widen<u128> for u16 {
    #[inline(always)]
    fn widened(self) -> u128 {
        Cast::<u16, u128>::widen(self)
    }
}

impl Cast<u16, usize> {
    /// The same value: every value of the source fits.
    #[inline(always)]
    pub const fn widen(x: u16) -> usize {
        x as usize
    }
}

impl Widen<usize> for u16 {
    #[inline(always)]
    fn widened(self) -> usize {
        Cast::<u16, usize>::widen(self)
    }
}

impl Cast<u16, i32> {
    /// The same value: every value of the source fits.
    #[inline(always)]
    pub const fn widen(x: u16) -> i32 {
        x as i32
    }
}

impl Widen<i32> for u16 {
    #[inline(always)]
    fn widened(self) -> i32 {
        Cast::<u16, i32>::widen(self)
    }
}

impl Cast<u16, i64> {
    /// The same value: every value of the source fits.
    #[inline(always)]
    pub const fn widen(x: u16) -> i64 {
        x as i64
    }
}

impl Widen<i64> for u16 {
    #[inline(always)]
    fn widened(self) -> i64 {
        Cast::<u16, i64>::widen(self)
    }
}

impl Cast<u16, i128> {
    /// The same value: every value of the source fits.
    #[inline(always)]
    pub const fn widen(x: u16) -> i128 {
        x as i128
    }
}

impl Widen<i128> for u16 {
    #[inline(always)]
    fn widened(self) -> i128 {
        Cast::<u16, i128>::widen(self)
    }
}

#[cfg(any(target_pointer_width = "32", target_pointer_width = "64"))]
impl Cast<u16, isize> {
    /// The same value: every value of the source fits.
    #[inline(always)]
    pub const fn widen(x: u16) -> isize {
        x as isize
    }
}

#[cfg(any(target_pointer_width = "32", target_pointer_width = "64"))]
impl Widen<isize> for u16 {
    #[inline(always)]
    fn widened(self) -> isize {
        Cast::<u16, isize>::widen(self)
    }
}

impl Cast<u32, u64> {
    /// The same value: every value of the source fits.
    #[inline(always)]
    pub const fn widen(x: u32) -> u64 {
        x as u64
    }
}

impl Widen<u64> for u32 {
    #[inline(always)]
    fn widened(self) -> u64 {
        Cast::<u32, u64>::widen(self)
    }
}

impl Cast<u32, u128> {
    /// The same value: every value of the source fits.
    #[inline(always)]
    pub const fn widen(x: u32) -> u128 {
        x as u128
    }
}

impl Widen<u128> for u32 {
    #[inline(always)]
    fn widened(self) -> u128 {
        Cast::<u32, u128>::widen(self)
    }
}

impl Cast<u32, i64> {
    /// The same value: every value of the source fits.
    #[inline(always)]
    pub const fn widen(x: u32) -> i64 {
        x as i64
    }
}

impl Widen<i64> for u32 {
    #[inline(always)]
    fn widened(self) -> i64 {
        Cast::<u32, i64>::widen(self)
    }
}

impl Cast<u32, i128> {
    /// The same value: every value of the source fits.
    #[inline(always)]
    pub const fn widen(x: u32) -> i128 {
        x as i128
    }
}

impl Widen<i128> for u32 {
    #[inline(always)]
    fn widened(self) -> i128 {
        Cast::<u32, i128>::widen(self)
    }
}

#[cfg(any(target_pointer_width = "32", target_pointer_width = "64"))]
impl Cast<u32, usize> {
    /// The same value: every value of the source fits.
    #[inline(always)]
    pub const fn widen(x: u32) -> usize {
        x as usize
    }
}

#[cfg(any(target_pointer_width = "32", target_pointer_width = "64"))]
impl Widen<usize> for u32 {
    #[inline(always)]
    fn widened(self) -> usize {
        Cast::<u32, usize>::widen(self)
    }
}

impl Cast<u64, u128> {
    /// The same value: every value of the source fits.
    #[inline(always)]
    pub const fn widen(x: u64) -> u128 {
        x as u128
    }
}

impl Widen<u128> for u64 {
    #[inline(always)]
    fn widened(self) -> u128 {
        Cast::<u64, u128>::widen(self)
    }
}

impl Cast<u64, i128> {
    /// The same value: every value of the source fits.
    #[inline(always)]
    pub const fn widen(x: u64) -> i128 {
        x as i128
    }
}

impl Widen<i128> for u64 {
    #[inline(always)]
    fn widened(self) -> i128 {
        Cast::<u64, i128>::widen(self)
    }
}

impl Cast<usize, u64> {
    /// The same value: every value of the source fits.
    #[inline(always)]
    pub const fn widen(x: usize) -> u64 {
        x as u64
    }
}

impl Widen<u64> for usize {
    #[inline(always)]
    fn widened(self) -> u64 {
        Cast::<usize, u64>::widen(self)
    }
}

impl Cast<usize, u128> {
    /// The same value: every value of the source fits.
    #[inline(always)]
    pub const fn widen(x: usize) -> u128 {
        x as u128
    }
}

impl Widen<u128> for usize {
    #[inline(always)]
    fn widened(self) -> u128 {
        Cast::<usize, u128>::widen(self)
    }
}

impl Cast<usize, i128> {
    /// The same value: every value of the source fits.
    #[inline(always)]
    pub const fn widen(x: usize) -> i128 {
        x as i128
    }
}

impl Widen<i128> for usize {
    #[inline(always)]
    fn widened(self) -> i128 {
        Cast::<usize, i128>::widen(self)
    }
}

impl Cast<i8, i16> {
    /// The same value: every value of the source fits.
    #[inline(always)]
    pub const fn widen(x: i8) -> i16 {
        x as i16
    }
}

impl Widen<i16> for i8 {
    #[inline(always)]
    fn widened(self) -> i16 {
        Cast::<i8, i16>::widen(self)
    }
}

impl Cast<i8, i32> {
    /// The same value: every value of the source fits.
    #[inline(always)]
    pub const fn widen(x: i8) -> i32 {
        x as i32
    }
}

impl Widen<i32> for i8 {
    #[inline(always)]
    fn widened(self) -> i32 {
        Cast::<i8, i32>::widen(self)
    }
}

impl Cast<i8, i64> {
    /// The same value: every value of the source fits.
    #[inline(always)]
    pub const fn widen(x: i8) -> i64 {
        x as i64
    }
}

impl Widen<i64> for i8 {
    #[inline(always)]
    fn widened(self) -> i64 {
        Cast::<i8, i64>::widen(self)
    }
}

impl Cast<i8, i128> {
    /// The same value: every value of the source fits.
    #[inline(always)]
    pub const fn widen(x: i8) -> i128 {
        x as i128
    }
}

impl Widen<i128> for i8 {
    #[inline(always)]
    fn widened(self) -> i128 {
        Cast::<i8, i128>::widen(self)
    }
}

impl Cast<i8, isize> {
    /// The same value: every value of the source fits.
    #[inline(always)]
    pub const fn widen(x: i8) -> isize {
        x as isize
    }
}

impl Widen<isize> for i8 {
    #[inline(always)]
    fn widened(self) -> isize {
        Cast::<i8, isize>::widen(self)
    }
}

impl Cast<i16, i32> {
    /// The same value: every value of the source fits.
    #[inline(always)]
    pub const fn widen(x: i16) -> i32 {
        x as i32
    }
}

impl Widen<i32> for i16 {
    #[inline(always)]
    fn widened(self) -> i32 {
        Cast::<i16, i32>::widen(self)
    }
}

impl Cast<i16, i64> {
    /// The same value: every value of the source fits.
    #[inline(always)]
    pub const fn widen(x: i16) -> i64 {
        x as i64
    }
}

impl Widen<i64> for i16 {
    #[inline(always)]
    fn widened(self) -> i64 {
        Cast::<i16, i64>::widen(self)
    }
}

impl Cast<i16, i128> {
    /// The same value: every value of the source fits.
    #[inline(always)]
    pub const fn widen(x: i16) -> i128 {
        x as i128
    }
}

impl Widen<i128> for i16 {
    #[inline(always)]
    fn widened(self) -> i128 {
        Cast::<i16, i128>::widen(self)
    }
}

impl Cast<i16, isize> {
    /// The same value: every value of the source fits.
    #[inline(always)]
    pub const fn widen(x: i16) -> isize {
        x as isize
    }
}

impl Widen<isize> for i16 {
    #[inline(always)]
    fn widened(self) -> isize {
        Cast::<i16, isize>::widen(self)
    }
}

impl Cast<i32, i64> {
    /// The same value: every value of the source fits.
    #[inline(always)]
    pub const fn widen(x: i32) -> i64 {
        x as i64
    }
}

impl Widen<i64> for i32 {
    #[inline(always)]
    fn widened(self) -> i64 {
        Cast::<i32, i64>::widen(self)
    }
}

impl Cast<i32, i128> {
    /// The same value: every value of the source fits.
    #[inline(always)]
    pub const fn widen(x: i32) -> i128 {
        x as i128
    }
}

impl Widen<i128> for i32 {
    #[inline(always)]
    fn widened(self) -> i128 {
        Cast::<i32, i128>::widen(self)
    }
}

#[cfg(any(target_pointer_width = "32", target_pointer_width = "64"))]
impl Cast<i32, isize> {
    /// The same value: every value of the source fits.
    #[inline(always)]
    pub const fn widen(x: i32) -> isize {
        x as isize
    }
}

#[cfg(any(target_pointer_width = "32", target_pointer_width = "64"))]
impl Widen<isize> for i32 {
    #[inline(always)]
    fn widened(self) -> isize {
        Cast::<i32, isize>::widen(self)
    }
}

impl Cast<i64, i128> {
    /// The same value: every value of the source fits.
    #[inline(always)]
    pub const fn widen(x: i64) -> i128 {
        x as i128
    }
}

impl Widen<i128> for i64 {
    #[inline(always)]
    fn widened(self) -> i128 {
        Cast::<i64, i128>::widen(self)
    }
}

impl Cast<isize, i64> {
    /// The same value: every value of the source fits.
    #[inline(always)]
    pub const fn widen(x: isize) -> i64 {
        x as i64
    }
}

impl Widen<i64> for isize {
    #[inline(always)]
    fn widened(self) -> i64 {
        Cast::<isize, i64>::widen(self)
    }
}

impl Cast<isize, i128> {
    /// The same value: every value of the source fits.
    #[inline(always)]
    pub const fn widen(x: isize) -> i128 {
        x as i128
    }
}

impl Widen<i128> for isize {
    #[inline(always)]
    fn widened(self) -> i128 {
        Cast::<isize, i128>::widen(self)
    }
}
