//! Target layout facts shared by type-system clients.

/// Width of a thin pointer on the compilation target.
#[repr(u8)]
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum PtrBytes {
    B4 = 4,
    B8 = 8,
}

impl PtrBytes {
    pub const fn from_bytes(bytes: u8) -> Option<Self> {
        match bytes {
            4 => Some(Self::B4),
            8 => Some(Self::B8),
            _ => None,
        }
    }

    pub const fn bytes(self) -> u32 {
        match self {
            Self::B4 => 4,
            Self::B8 => 8,
        }
    }

    pub const fn bits(self) -> u32 {
        match self {
            Self::B4 => u32::BITS,
            Self::B8 => u64::BITS,
        }
    }

    /// Supported targets align thin pointers to their width in bytes.
    pub const fn align(self) -> u32 {
        self.bytes()
    }
}

/// Layout inputs selected explicitly by the caller for the compilation target.
#[repr(transparent)]
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct TargetLayout {
    pub ptr_bytes: PtrBytes,
}

impl TargetLayout {
    pub const fn new(ptr_bytes: PtrBytes) -> Self {
        Self { ptr_bytes }
    }
}

#[cfg(test)]
mod tests {
    use super::{PtrBytes, TargetLayout};

    #[test]
    fn target_pointer_width_is_explicit() {
        assert_eq!(core::mem::size_of::<TargetLayout>(), 1);
        for (width, bytes, bits) in [(PtrBytes::B4, 4, 32), (PtrBytes::B8, 8, 64)] {
            let target = TargetLayout::new(width);
            assert_eq!(PtrBytes::from_bytes(bytes), Some(target.ptr_bytes));
            assert_eq!(target.ptr_bytes.bytes(), u32::from(bytes));
            assert_eq!(target.ptr_bytes.align(), u32::from(bytes));
            assert_eq!(target.ptr_bytes.bits(), bits);
        }
        for bytes in [0, 1, 2, 3, 5, 16, 32, 64, u8::MAX] {
            assert_eq!(PtrBytes::from_bytes(bytes), None);
        }
    }
}
