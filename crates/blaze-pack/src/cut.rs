//! A bounded inline path snippet (up to 96 raw bytes) for zero-allocation error reporting.

#![blaze::sans_io]

use core::fmt;

use blaze_text::{Put, Show, Writes as _};

/// A path prefix kept inline for diagnostics without heap allocation.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Cut {
    bytes: [u8; 96],
    len: u8,
}

impl Cut {
    pub fn of(raw: &[u8]) -> Cut {
        let len = raw.len().min(96);
        let mut bytes = [0; 96];
        bytes[..len].copy_from_slice(&raw[..len]);
        Cut { bytes, len: len as u8 }
    }

    pub fn bytes(&self) -> &[u8] {
        &self.bytes[..usize::from(self.len)]
    }

    pub fn as_str_lossy_chunks(&self) -> core::str::Utf8Chunks<'_> {
        self.bytes().utf8_chunks()
    }
}

impl Show for Cut {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.byte(b'`');
        for chunk in self.bytes().utf8_chunks() {
            out.str(chunk.valid());
            if !chunk.invalid().is_empty() {
                out.str("\u{fffd}");
            }
        }
        out.byte(b'`');
    }
}

impl fmt::Display for Cut {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("`")?;
        for chunk in self.bytes().utf8_chunks() {
            f.write_str(chunk.valid())?;
            if !chunk.invalid().is_empty() {
                f.write_str("\u{fffd}")?;
            }
        }
        f.write_str("`")
    }
}
