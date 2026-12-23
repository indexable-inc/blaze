//! Borrowed, bounds-checked reads from an untrusted byte stream.
#![forbid(unsafe_code)]

/// A cursor over the unread suffix. Failed reads leave the cursor unchanged.
#[derive(Debug)]
pub struct WireSlice<'a> {
    bytes: &'a [u8],
}

impl<'a> WireSlice<'a> {
    pub const fn new(bytes: &'a [u8]) -> Self {
        Self { bytes }
    }

    pub const fn as_slice(&self) -> &'a [u8] {
        self.bytes
    }

    pub const fn remaining(&self) -> usize {
        self.bytes.len()
    }

    pub const fn is_empty(&self) -> bool {
        self.bytes.is_empty()
    }

    /// Borrow the next `n` bytes for the lifetime of the original input.
    pub fn take_bytes(&mut self, n: usize) -> Option<&'a [u8]> {
        if n > self.remaining() {
            return None;
        }
        let (head, tail) = self.bytes.split_at(n);
        self.bytes = tail;
        Some(head)
    }

    /// Read exactly N bytes, leaving the cursor unchanged if fewer remain.
    pub fn take_array<const N: usize>(&mut self) -> Option<[u8; N]> {
        let mut array = [0; N];
        array.copy_from_slice(self.take_bytes(N)?);
        Some(array)
    }

    pub fn take_u8(&mut self) -> Option<u8> {
        let [byte] = self.take_array()?;
        Some(byte)
    }

    pub fn take_u16_le(&mut self) -> Option<u16> {
        Some(u16::from_le_bytes(self.take_array()?))
    }

    pub fn take_u32_le(&mut self) -> Option<u32> {
        Some(u32::from_le_bytes(self.take_array()?))
    }

    pub fn take_u64_le(&mut self) -> Option<u64> {
        Some(u64::from_le_bytes(self.take_array()?))
    }

    pub fn take_u16_be(&mut self) -> Option<u16> {
        Some(u16::from_be_bytes(self.take_array()?))
    }

    pub fn take_u32_be(&mut self) -> Option<u32> {
        Some(u32::from_be_bytes(self.take_array()?))
    }

    pub fn take_u64_be(&mut self) -> Option<u64> {
        Some(u64::from_be_bytes(self.take_array()?))
    }

    /// Return the element count only if the unread bytes cover its minimum wire size.
    /// A nonempty sequence needs a positive lower bound to justify a reservation.
    pub fn checked_reserve_count(&self, count: usize, min_elem_wire_bytes: usize) -> Option<usize> {
        if count == 0 {
            return Some(0);
        }
        if min_elem_wire_bytes == 0 {
            return None;
        }
        let needed = count.checked_mul(min_elem_wire_bytes)?;
        if needed <= self.remaining() {
            Some(count)
        } else {
            None
        }
    }
}

#[cfg(test)]
mod tests {
    use super::WireSlice;

    #[test]
    fn short_reads_keep_the_unread_suffix() {
        let mut wire = WireSlice::new(b"abc");
        assert_eq!(wire.take_bytes(0), Some(&b""[..]));
        let first = wire.take_bytes(1);
        assert_eq!(wire.remaining(), 2);
        assert_eq!(wire.take_bytes(usize::MAX), None);
        assert_eq!(wire.take_bytes(3), None);
        assert_eq!(wire.take_u32_le(), None);
        assert_eq!(wire.take_u64_be(), None);
        assert_eq!(wire.as_slice(), b"bc");
        assert_eq!(wire.take_bytes(2), Some(&b"bc"[..]));
        assert_eq!(first, Some(&b"a"[..]));
        assert!(wire.is_empty());
        assert_eq!(wire.take_u8(), None);
        assert_eq!(wire.take_bytes(0), Some(&b""[..]));
    }

    #[test]
    fn integers_consume_their_exact_width() {
        let bytes = [0xff, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14];
        let mut le = WireSlice::new(&bytes);
        assert_eq!(le.take_u8(), Some(0xff));
        assert_eq!(le.take_u16_le(), Some(0x0201));
        assert_eq!(le.take_u32_le(), Some(0x0605_0403));
        assert_eq!(le.take_u64_le(), Some(0x0e0d_0c0b_0a09_0807));
        assert!(le.is_empty());

        let mut be = WireSlice::new(&bytes[1..]);
        assert_eq!(be.take_u16_be(), Some(0x0102));
        assert_eq!(be.take_u32_be(), Some(0x0304_0506));
        assert_eq!(be.take_u64_be(), Some(0x0708_090a_0b0c_0d0e));
        assert!(be.is_empty());
    }

    #[test]
    fn reservation_depends_on_remaining_wire_bytes() {
        let mut wire = WireSlice::new(b"12345678");
        assert_eq!(wire.checked_reserve_count(2, 3), Some(2));
        assert_eq!(wire.checked_reserve_count(2, 4), Some(2));
        assert_eq!(wire.checked_reserve_count(1, 0), None);
        assert_eq!(wire.checked_reserve_count(usize::MAX, 1), None);
        assert_eq!(wire.checked_reserve_count(usize::MAX / 2 + 1, 2), None);
        assert_eq!(wire.take_u8(), Some(b'1'));
        assert_eq!(wire.checked_reserve_count(2, 4), None);
        assert_eq!(wire.take_bytes(7), Some(&b"2345678"[..]));
        assert_eq!(wire.checked_reserve_count(0, 0), Some(0));
        assert_eq!(wire.checked_reserve_count(0, usize::MAX), Some(0));
        assert_eq!(wire.checked_reserve_count(1, 1), None);
    }
}
