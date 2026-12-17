//! Blocking driver for [`harness_proto::frame`] on the daemon link and world API threads.

use core::ops::Deref;
use std::io::{self, Read, Write};

use blaze_own::{DropWith, LinearGuard, cap};
use harness_proto::frame::{self, HEAD};

use crate::proto::{Bytes, H};

/// Write one frame of type `t`.
///
/// # Errors
/// The writer's, or an oversized payload (`InvalidInput`).
pub fn write<W: Write + ?Sized>(w: &mut W, t: u8, payload: &[u8], alloc: H) -> io::Result<()> {
    w.write_all(encode(t, payload, alloc)?.as_slice())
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
        let chunk = (len - start).min(64 * 1024);
        with alloc = grant {
            payload.try_resize(start + chunk, 0).map_err(|e| io::Error::new(io::ErrorKind::OutOfMemory, e))?;
        }
        let tail = payload.get_mut(start..).ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "invalid frame body offset"))?;
        r.read_exact(tail)?;
    }
    Ok(Some((t, payload)))
}
