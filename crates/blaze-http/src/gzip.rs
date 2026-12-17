//! A gzip body decoded as it comes: blaze-deflate's streaming [`GzipDecoder`] fed each piece of
//! the body, giving the bytes that piece decodes to; the end checks the stream's CRC and length.
//!
//! The decoder is held to the request's bound: its output may not pass `most` (a body past it
//! is [`Kind::TooBig`], as one sent plain is), its header may not be longer than the body may
//! be, and its ratio may not pass DEFLATE's own largest, so no valid stream is refused for it.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use blaze_deflate::{Error, Format, GzipDecoder, Limits, MAX_RATIO, Why};
use blaze_own::{SharedAlloc, Vec};

use crate::client::Kind;

pub(crate) struct Gunzip<'a> {
    decoder: GzipDecoder<SharedAlloc<'a>>,
    most: u64,
}

impl<'a> Gunzip<'a> {
    /// A decoder of a body that may be at most `most` bytes, as sent and once decoded, its
    /// window and output in `alloc` (the client's).
    pub(crate) fn new(most: u64, alloc: SharedAlloc<'a>) -> Gunzip<'a> {
        // Inflate adds the next run before comparing with most_out. Leave room for
        // the largest such addition, a stored block with a 16-bit length.
        let most = most.min(u64::MAX.saturating_sub(u64::from(u16::MAX)));
        let limits = Limits {
            most_out: most,
            most_ratio: MAX_RATIO,
            // The header is part of the body as sent, already held to `most`: saturated at the
            // most a `u32` says.
            most_header: u32::try_from(most).unwrap_or(u32::MAX),
        };
        Gunzip { decoder: GzipDecoder::new_in(limits, alloc), most }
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
