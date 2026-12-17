//! [`Blake3Hasher`] feeds a [`Blake3`] state using [`fixed_width_writes!`](crate::fixed_width_writes)
//! for scalar integers. It writes them little-endian, with `usize` and `isize` encoded as 64 bits.
//!
//! Raw byte writes pass through unchanged. [`core::hash::Hash::hash_slice`] for primitive
//! integers forwards native-endian bytes at native widths. For portable content IDs, hash
//! numeric slices element by element and feed address-bearing fields by content ID.

/// The integer methods of a `std::hash::Hasher`, each writing its argument's little-endian
/// bytes through `self.write`, `usize` as `u64` and `isize` as `i64`. Goes inside the
/// `impl std::hash::Hasher for ..` block, beside its own `write` and `finish`.
#[macro_export]
macro_rules! fixed_width_writes {
    () => {
        #[inline]
        fn write_u8(&mut self, it: u8) {
            self.write(&[it]);
        }

        #[inline]
        fn write_u16(&mut self, it: u16) {
            self.write(&it.to_le_bytes());
        }

        #[inline]
        fn write_u32(&mut self, it: u32) {
            self.write(&it.to_le_bytes());
        }

        #[inline]
        fn write_u64(&mut self, it: u64) {
            self.write(&it.to_le_bytes());
        }

        #[inline]
        fn write_u128(&mut self, it: u128) {
            self.write(&it.to_le_bytes());
        }

        #[inline]
        fn write_usize(&mut self, it: usize) {
            #[cfg(target_pointer_width = "64")]
            self.write(&it.to_le_bytes());
            #[cfg(target_pointer_width = "32")]
            self.write(&u64::from(u32::from_ne_bytes(it.to_ne_bytes())).to_le_bytes());
        }

        #[inline]
        fn write_i8(&mut self, it: i8) {
            self.write(&it.to_le_bytes());
        }

        #[inline]
        fn write_i16(&mut self, it: i16) {
            self.write(&it.to_le_bytes());
        }

        #[inline]
        fn write_i32(&mut self, it: i32) {
            self.write(&it.to_le_bytes());
        }

        #[inline]
        fn write_i64(&mut self, it: i64) {
            self.write(&it.to_le_bytes());
        }

        #[inline]
        fn write_i128(&mut self, it: i128) {
            self.write(&it.to_le_bytes());
        }

        #[inline]
        fn write_isize(&mut self, it: isize) {
            #[cfg(target_pointer_width = "64")]
            self.write(&it.to_le_bytes());
            #[cfg(target_pointer_width = "32")]
            self.write(&i64::from(i32::from_ne_bytes(it.to_ne_bytes())).to_le_bytes());
        }
    };
}

/// A BLAKE3 state a value's `Hash` can be fed to: `blaze_ids::Hasher` is the one, kept there
/// because a content ID's domain and output are blaze-ids'.
pub trait Blake3 {
    /// Feeds `bytes`.
    fn update(&mut self, bytes: &[u8]);

    /// The first 64 bits of the hash of what was fed so far, little-endian.
    fn first_word(&self) -> u64;
}

/// Feeds a [`Blake3`] state with fixed-width little-endian scalar integers.
/// Numeric slices hashed via `Hash::hash_slice` can pass native-endian bytes directly.
/// Hash each element separately to use the scalar encoding.
pub struct Blake3Hasher<'a, B: Blake3 + ?Sized>(pub &'a mut B);

impl<B: Blake3 + ?Sized> core::hash::Hasher for Blake3Hasher<'_, B> {
    /// The first 64 bits of what was fed so far: no `Hash` impl reads it, but the trait asks.
    fn finish(&self) -> u64 {
        self.0.first_word()
    }

    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        self.0.update(bytes);
    }

    // Unqualified: a `macro_export` macro is not reachable by `crate::` path inside its own
    // crate; it is in textual scope here, below its definition.
    fixed_width_writes!();
}
