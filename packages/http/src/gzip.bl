//! A gzip body decoded as it comes: blaze-deflate's streaming [`GzipDecoder`] fed each piece of
//! the body, giving the bytes that piece decodes to; the end checks the stream's CRC and length.
//!
//! Decoding stops at the smaller of the request limit and 256 MiB. The inflater also
//! checks cumulative expansion before writing each run, even across receive boundaries.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use blaze_deflate::{Error, Format, GzipDecoder, Limits, Why};
use blaze_own::{SharedAlloc, Vec};

use crate::client::Kind;

#[blaze::pure]
fn limits(most: u64) -> Limits {
    Limits {
        most_out: most.min(256 << 20),
        // DEFLATE adds RATIO_SLACK to this running budget for short streams.
        most_ratio: 256,
        // Optional header fields count against the wire budget.
        most_header: u32::try_from(most).unwrap_or(u32::MAX),
    }
}

pub(crate) struct Gunzip<'a> {
    decoder: GzipDecoder<SharedAlloc<'a>>,
    most: u64,
}

impl<'a> Gunzip<'a> {
    /// A decoder of a body that may be at most `most` bytes, as sent and once decoded, its
    /// window and output in `alloc` (the client's).
    pub(crate) fn new(most: u64, alloc: SharedAlloc<'a>) -> Gunzip<'a> {
        Gunzip { decoder: GzipDecoder::new_in(limits(most), alloc), most }
    }

    /// What `bytes`, the body's next piece, decode to. An error says why they are not gzip,
    /// that they go on past the end of the stream, or that the body decodes past its bound.
    pub(crate) fn feed(
        &mut self,
        bytes: &[u8],
        alloc: SharedAlloc<'a>,
    ) -> Result<Vec<u8, SharedAlloc<'a>>, Kind<'a>> {
        // The decoder writes directly into the caller's Event::Body buffer.
        let mut out = Vec::new_in(alloc);
        let fed = match self.decoder.feed(bytes, &mut out) {
            Ok(fed) => fed,
            // Preserve the decoder's actual bound and the decoded-size cause.
            Err(Error { why: Why::OutputOver { most }, .. }) => {
                return Err(Kind::TooBig { most, said: None, decoded: true });
            }
            Err(error) => return Err(Kind::Gzip(error)),
        };
        let too_big = || Kind::TooBig { most: self.most, said: None, decoded: false };
        let extra = bytes.len().checked_sub(fed.consumed)
            .and_then(|left| left.checked_add(self.decoder.over().len()))
            .ok_or_else(too_big)?;
        let Ok(extra) = u64::try_from(extra) else { return Err(too_big()) };
        if extra > 0 {
            let at = self.decoder.stream_len();
            return Err(Kind::Gzip(Error { format: Format::Gzip, at, why: Why::AfterEnd { extra } }));
        }
        Ok(out)
    }

    /// All output was delivered by feed. Only the end-of-stream check remains.
    pub(crate) fn finish(&self) -> Result<(), Kind<'a>> {
        self.decoder.finish().map_err(Kind::Gzip)
    }
}

#[cfg(test)]
mod tests {
    use super::{Error, Gunzip, Kind, Vec, Why, limits};

    #[test]
    fn decoded_ceiling_preserves_smaller_request_limits() {
        assert_eq!(limits(u64::MAX).most_out, 256 << 20);
        assert_eq!(limits(0).most_out, 0);
        assert_eq!(limits(123).most_out, 123);
        assert_eq!(limits(512 << 20).most_header, 512 << 20);
    }

    #[test]
    fn gzip_expansion_budget_spans_feeds() {
        let alloc = blaze_own::testing::heap().shared();
        let mut compressed = Vec::new_in(alloc);
        crate::must_ok(
            blaze_deflate::gzip(&[0; 65536], blaze_deflate::Level::Default, alloc, &mut compressed),
            "compress the test body",
        );
        for width in [1, compressed.len()] {
            let mut decoder = Gunzip::new(u64::MAX, alloc);
            let result = compressed.chunks(width).try_for_each(|piece| decoder.feed(piece, alloc).map(drop));
            assert!(matches!(result, Err(Kind::Gzip(Error {
                why: Why::RatioOver { most_ratio: 256, .. }, ..
            }))));
        }
    }
}
