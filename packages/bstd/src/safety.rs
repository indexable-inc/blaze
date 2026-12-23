//! Checked operations, paths, secrets and atomic publication.

pub use blaze_safety::*;
pub use crate::path::{RelPath, RelPathError};
pub use crate::sync::{MonotonicCounter, PublishedBool, PublishedU64, PublishedUsize};

/// Fixed-size secret bytes with redacted debug output and volatile erasure on drop.
/// Compare with [`Secret::ct_eq`] and borrow the bytes explicitly with [`Secret::expose`].
pub use crate::secret::SecretBytes as Secret;

#[cfg(test)]
mod tests {
    use super::Secret;

    #[test]
    fn secrets_redact_compare_and_wipe_in_place() {
        let mut key = crate::Secret::new([1, 2, 3, 4, 5]);
        assert_eq!(format!("{key:?}"), "[REDACTED]");
        assert_eq!(format!("{key:#?}"), "[REDACTED]");
        assert_eq!(key.expose(), &[1, 2, 3, 4, 5]);
        assert!(key.ct_eq(&Secret::new([1, 2, 3, 4, 5])));
        for bytes in [[0, 2, 3, 4, 5], [1, 2, 0, 4, 5], [1, 2, 3, 4, 0]] {
            assert!(!key.ct_eq(&Secret::new(bytes)));
        }
        assert!(Secret::<0>::new([]).ct_eq(&Secret::new([])));
        key.zeroize_now();
        assert_eq!(key.expose(), &[0; 5]);
    }
}
