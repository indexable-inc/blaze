//! [`Put`] for byte buffers lent with their allocation capability for one call.

use blaze_own::{Alloc, cap};

use super::{Put, usize_to_u64};

/// Both built-in sinks reserve the entire field before publishing any bytes.
/// Once reserved, neither byte copy can require allocation.
pub(super) trait FrameSink: Put {
    fn reserve_frame(&mut self, additional: usize);

    #[inline]
    fn append_frame(&mut self, first: &[u8], second: &[u8]) {
        let Some(additional) = first.len().checked_add(second.len()) else {
            panic!("cursor field exceeds address space");
        };
        self.reserve_frame(additional);
        self.put_bytes(first);
        self.put_bytes(second);
    }
}

impl FrameSink for (&mut cap::Vec<u8>, Alloc<'_>) {
    #[inline]
    fn reserve_frame(&mut self, additional: usize) {
        with alloc = self.1 { self.0.reserve(additional) };
    }
}

#[cfg(any(test, feature = "std"))]
impl FrameSink for std::vec::Vec<u8> {
    #[inline]
    fn reserve_frame(&mut self, additional: usize) {
        self.reserve(additional);
    }
}

#[inline]
pub(super) fn length_u32(bytes: &[u8]) -> u32 {
    let Ok(len) = u32::try_from(bytes.len()) else {
        panic!("at most u32::MAX bytes behind a u32 length");
    };
    len
}

#[inline]
pub(super) fn padded_len(len: usize, multiple: usize) -> usize {
    assert!(multiple != 0, "zero padding multiple");
    let remainder = len % multiple;
    if remainder == 0 {
        return len;
    }
    let Some(end) = len.checked_add(multiple - remainder) else {
        panic!("cursor padding exceeds address space");
    };
    end
}

#[inline]
pub(super) fn patch(bytes: &mut [u8], at: usize, value: &[u8]) {
    let Some(dest) = bytes.get_mut(at..).and_then(|tail| tail.get_mut(..value.len())) else {
        panic!("cursor patch past end");
    };
    dest.copy_from_slice(value);
}

impl Put for (&mut cap::Vec<u8>, Alloc<'_>) {
    #[inline]
    fn put_u8(&mut self, value: u8) {
        self.put_bytes(&[value]);
    }

    #[inline]
    fn put_u16(&mut self, value: u16) {
        self.put_bytes(&value.to_le_bytes());
    }

    #[inline]
    fn put_u32(&mut self, value: u32) {
        self.put_bytes(&value.to_le_bytes());
    }

    #[inline]
    fn put_u64(&mut self, value: u64) {
        self.put_bytes(&value.to_le_bytes());
    }

    #[inline]
    fn put_u128(&mut self, value: u128) {
        self.put_bytes(&value.to_le_bytes());
    }

    #[inline]
    fn put_i8(&mut self, value: i8) {
        self.put_bytes(&value.to_le_bytes());
    }

    #[inline]
    fn put_i16(&mut self, value: i16) {
        self.put_bytes(&value.to_le_bytes());
    }

    #[inline]
    fn put_i32(&mut self, value: i32) {
        self.put_bytes(&value.to_le_bytes());
    }

    #[inline]
    fn put_i64(&mut self, value: i64) {
        self.put_bytes(&value.to_le_bytes());
    }

    #[inline]
    fn put_uleb(&mut self, value: u64) {
        let (bytes, len) = blaze_leb128::encode_u64(value);
        self.put_bytes(&bytes[..len]);
    }

    #[inline]
    fn put_sleb(&mut self, value: i64) {
        let (bytes, len) = blaze_leb128::encode_i64(value);
        self.put_bytes(&bytes[..len]);
    }

    #[inline]
    fn put_bytes(&mut self, bytes: &[u8]) {
        with alloc = self.1 { self.0.extend_from_slice(bytes) };
    }

    #[inline]
    fn put_bytes_u32(&mut self, bytes: &[u8]) {
        self.append_frame(&length_u32(bytes).to_le_bytes(), bytes);
    }

    #[inline]
    fn put_bytes_u64(&mut self, bytes: &[u8]) {
        self.append_frame(&usize_to_u64(bytes.len()).to_le_bytes(), bytes);
    }

    #[inline]
    fn put_bytes_uleb(&mut self, bytes: &[u8]) {
        let (prefix, len) = blaze_leb128::encode_u64(usize_to_u64(bytes.len()));
        self.append_frame(&prefix[..len], bytes);
    }

    #[inline]
    fn put_cstr(&mut self, bytes: &[u8]) {
        assert!(!bytes.contains(&0), "a C string holding a NUL");
        self.append_frame(bytes, &[0]);
    }

    #[inline]
    fn pad_to(&mut self, multiple: usize) {
        let len = padded_len(self.0.len(), multiple);
        with alloc = self.1 { self.0.resize(len, 0) };
    }

    #[inline]
    fn patch_u32(&mut self, at: usize, value: u32) {
        patch(self.0.as_mut_slice(), at, &value.to_le_bytes());
    }

    #[inline]
    fn patch_u64(&mut self, at: usize, value: u64) {
        patch(self.0.as_mut_slice(), at, &value.to_le_bytes());
    }
}
