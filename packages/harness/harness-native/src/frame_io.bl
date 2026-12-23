//! Blocking driver for [`harness_proto::frame`] on the daemon link and world API threads.

use core::ops::Deref;
use std::io::{self, Read, Write};

use blaze_own::{DropWith, LinearGuard, cap};
use harness_proto::frame::{self, HEAD};

use crate::proto::{Bytes, H};

/// Write one frame of type `t`, then flush.
///
/// # Errors
/// The writer's, or an oversized payload (`InvalidInput`).
pub fn write<W: Write + ?Sized>(w: &mut W, t: u8, payload: &[u8], alloc: H) -> io::Result<()> {
    w.write_all(encode(t, payload, alloc)?.as_slice())?;
    w.flush()
}

/// Validate before allocating a frame, including when batching the hello with a request.
pub(crate) fn encode(t: u8, payload: &[u8], alloc: H) -> io::Result<Bytes> {
    frame::frame(t, payload, alloc).map_err(|e| {
        let kind = if matches!(e, frame::FrameError::Allocation(_)) { io::ErrorKind::OutOfMemory } else { io::ErrorKind::InvalidInput };
        io::Error::new(kind, e)
    })
}

/// Read one frame: its type and payload; `Ok(None)` on a clean end before its first byte.
///
/// # Errors
/// The reader's (a read timeout as `WouldBlock`/`TimedOut`), a stream that ends mid-frame (`UnexpectedEof`), or a
/// header `frame::check` refuses (`InvalidData`, with its reason).
pub fn read<R: Read + ?Sized>(r: &mut R, alloc: H) -> io::Result<Option<(u8, impl Deref<Target = cap::Vec<u8>> + use<R>)>> {
    let mut h = [0u8; HEAD];
    let n = bstd::safety::eintr_retry(usize::MAX, || r.read(&mut h), |e| e.kind() == io::ErrorKind::Interrupted)?;
    if n == 0 {
        return Ok(None);
    }
    let tail = h.get_mut(n..).ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "reader exceeded frame header"))?;
    r.read_exact(tail)?;
    let (t, len) = frame::check(&h).map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;
    // A peer can send a valid header and then stall. Grow only as the body arrives.
    let grant = alloc.local();
    let mut payload = LinearGuard::new(cap::Vec::new(), move |bytes: cap::Vec<u8>| bytes.drop_with(grant));
    while payload.len() < len {
        let start = payload.len();
        let remaining = len.checked_sub(start).ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "frame length underflow"))?;
        let chunk = remaining.min(64 * 1024);
        let next_len = start.checked_add(chunk).ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "frame length overflow"))?;
        with alloc = grant {
            payload.try_resize(next_len, 0).map_err(|e| io::Error::new(io::ErrorKind::OutOfMemory, e))?;
        }
        let tail = payload.get_mut(start..).ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "invalid frame body offset"))?;
        r.read_exact(tail)?;
    }
    Ok(Some((t, payload)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use harness_proto::frame::{MAX_FRAME, T_CBOR, T_DATA};

    struct FlakyReader<'a> {
        data: &'a [u8],
        interrupt_once: bool,
    }

    impl Read for FlakyReader<'_> {
        fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
            if self.interrupt_once {
                self.interrupt_once = false;
                return Err(io::Error::from(io::ErrorKind::Interrupted));
            }
            let take = self.data.len().min(buf.len()).min(3);
            if let (Some(dst), Some(head), Some(tail)) = (buf.get_mut(..take), self.data.get(..take), self.data.get(take..)) {
                dst.copy_from_slice(head);
                self.data = tail;
                Ok(take)
            } else {
                Ok(0)
            }
        }
    }

    #[test]
    fn read_handles_eof_truncation_oversized_and_eintr() -> io::Result<()> {
        let alloc = blaze_own::testing::heap().shared();

        let mut empty: &[u8] = &[];
        assert!(read(&mut empty, alloc)?.is_none());

        let mut short_hdr: &[u8] = &[T_CBOR, 0, 0];
        assert_eq!(read(&mut short_hdr, alloc).err().map(|e| e.kind()), Some(io::ErrorKind::UnexpectedEof));

        let over = frame::head(T_CBOR, MAX_FRAME + 1);
        let mut over_slice: &[u8] = &over;
        assert_eq!(read(&mut over_slice, alloc).err().map(|e| e.kind()), Some(io::ErrorKind::InvalidData));

        let mut legacy: &[u8] = &[3, 0, 0, 0, 0];
        assert_eq!(read(&mut legacy, alloc).err().map(|e| e.kind()), Some(io::ErrorKind::InvalidData));

        // Large valid header with truncated body fails cleanly without pre-allocating the full declared size.
        let mut truncated_large = Vec::from(frame::head(T_DATA, 16 << 20));
        truncated_large.extend_from_slice(b"tiny");
        let mut slice: &[u8] = truncated_large.as_slice();
        assert_eq!(read(&mut slice, alloc).err().map(|e| e.kind()), Some(io::ErrorKind::UnexpectedEof));

        // Multi-chunk round-trip through a buffered writer and an EINTR-producing reader.
        let body = vec![0xa5u8; 80 * 1024];
        let mut wire = io::BufWriter::new(Vec::new());
        write(&mut wire, T_DATA, body.as_slice(), alloc)?;
        let raw = wire.into_inner().map_err(io::IntoInnerError::into_error)?;
        let mut reader = FlakyReader { data: raw.as_slice(), interrupt_once: true };
        let got = read(&mut reader, alloc)?;
        assert!(matches!(&got, Some((T_DATA, payload)) if payload.as_slice() == body.as_slice()));
        Ok(())
    }
}
