//! [`Put`] for byte buffers lent with their allocation capability for one call.

use blaze_own::{Alloc, FrameBytes, cap};

use super::Put;

trait Bytes {
    fn extend_from_slice(&mut self, bytes: &[u8]);
    fn as_mut_slice(&mut self) -> &mut [u8];
    fn pad(&mut self, multiple: usize);
}

impl Bytes for FrameBytes<'_, '_> {
    #[inline]
    fn extend_from_slice(&mut self, bytes: &[u8]) {
        FrameBytes::extend_from_slice(self, bytes);
    }

    #[inline]
    fn as_mut_slice(&mut self) -> &mut [u8] {
        FrameBytes::as_mut_slice(self)
    }

    #[inline]
    fn pad(&mut self, multiple: usize) {
        self.resize(self.len().next_multiple_of(multiple), 0);
    }
}

impl Bytes for (&mut cap::Vec<u8>, Alloc<'_>) {
    #[inline]
    fn extend_from_slice(&mut self, bytes: &[u8]) {
        with alloc = self.1 { self.0.extend_from_slice(bytes) };
    }

    #[inline]
    fn as_mut_slice(&mut self) -> &mut [u8] {
        self.0.as_mut_slice()
    }

    #[inline]
    fn pad(&mut self, multiple: usize) {
        let len = self.0.len().next_multiple_of(multiple);
        with alloc = self.1 { self.0.resize(len, 0) };
    }
}

impl<B: Bytes> Put for B {
    #[inline]
    fn put_u8(&mut self, value: u8) {
        self.extend_from_slice(&[value]);
    }

    #[inline]
    fn put_u16(&mut self, value: u16) {
        self.extend_from_slice(&value.to_le_bytes());
    }

    #[inline]
    fn put_u32(&mut self, value: u32) {
        self.extend_from_slice(&value.to_le_bytes());
    }

    #[inline]
    fn put_u64(&mut self, value: u64) {
        self.extend_from_slice(&value.to_le_bytes());
    }

    #[inline]
    fn put_u128(&mut self, value: u128) {
        self.extend_from_slice(&value.to_le_bytes());
    }

    #[inline]
    fn put_i8(&mut self, value: i8) {
        self.extend_from_slice(&value.to_le_bytes());
    }

    #[inline]
    fn put_i16(&mut self, value: i16) {
        self.extend_from_slice(&value.to_le_bytes());
    }

    #[inline]
    fn put_i32(&mut self, value: i32) {
        self.extend_from_slice(&value.to_le_bytes());
    }

    #[inline]
    fn put_i64(&mut self, value: i64) {
        self.extend_from_slice(&value.to_le_bytes());
    }

    #[inline]
    fn put_uleb(&mut self, value: u64) {
        let (bytes, len) = blaze_leb128::encode_u64(value);
        self.extend_from_slice(&bytes[..len]);
    }

    #[inline]
    fn put_sleb(&mut self, value: i64) {
        let (bytes, len) = blaze_leb128::encode_i64(value);
        self.extend_from_slice(&bytes[..len]);
    }

    #[inline]
    fn put_bytes(&mut self, bytes: &[u8]) {
        self.extend_from_slice(bytes);
    }

    #[inline]
    fn put_bytes_u32(&mut self, bytes: &[u8]) {
        let len = u32::try_from(bytes.len()).expect("at most u32::MAX bytes behind a u32 length");
        self.put_u32(len);
        self.extend_from_slice(bytes);
    }

    #[inline]
    fn put_bytes_u64(&mut self, bytes: &[u8]) {
        self.put_u64(bytes.len() as u64);
        self.extend_from_slice(bytes);
    }

    #[inline]
    fn put_bytes_uleb(&mut self, bytes: &[u8]) {
        self.put_uleb(bytes.len() as u64);
        self.extend_from_slice(bytes);
    }

    #[inline]
    fn put_cstr(&mut self, bytes: &[u8]) {
        assert!(!bytes.contains(&0), "a C string holding a NUL");
        self.extend_from_slice(bytes);
        self.put_u8(0);
    }

    #[inline]
    fn pad_to(&mut self, multiple: usize) {
        self.pad(multiple);
    }

    #[inline]
    fn patch_u32(&mut self, at: usize, value: u32) {
        self.as_mut_slice()[at..at + 4].copy_from_slice(&value.to_le_bytes());
    }

    #[inline]
    fn patch_u64(&mut self, at: usize, value: u64) {
        self.as_mut_slice()[at..at + 8].copy_from_slice(&value.to_le_bytes());
    }
}
