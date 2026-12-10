// External helper crate for Rung-2 test 15 (`--extern ext_fmt_core=...`).
// Exercises cross-crate `#[macro_export]`, `pub use` re-exports, and isolated `crate::` resolution.

pub mod internal {
    pub const MAGIC: u64 = 0xBEEFu64;

    pub struct Header {
        pub magic: u64,
        pub version: u32,
        pub payload_len: usize,
    }

    impl Header {
        pub fn new(version: u32, payload_len: usize) -> Self {
            Header {
                magic: crate::internal::MAGIC,
                version,
                payload_len,
            }
        }
    }
}

pub use internal::Header;

#[macro_export]
macro_rules! define_record {
    ($name:ident, $ver:expr) => {
        struct $name {
            hdr: ext_fmt_core::Header,
            tag: u64,
        }
        impl $name {
            fn build(tag: u64, payload_len: usize) -> Self {
                $name {
                    hdr: ext_fmt_core::Header::new($ver, payload_len),
                    tag,
                }
            }
        }
    };
}
