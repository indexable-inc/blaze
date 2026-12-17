//! Tokio driver for [`harness_proto::frame`]. Each write flushes before returning.

use std::io;

use harness_proto::frame::{self, HEAD};
use tokio::io::{AsyncRead, AsyncReadExt, AsyncWrite, AsyncWriteExt};

use blaze_own::{DropWith, cap::Vec, replace_linear};
use crate::proto::H;

/// A frame can cross Tokio threads or be cancelled during a read. Keep the shared grant
/// for teardown and borrow its local form only while growing or freeing the bytes.
pub struct Payload {
    bytes: Vec<u8>,
    alloc: H,
}

impl core::ops::Deref for Payload {
    type Target = [u8];

    fn deref(&self) -> &[u8] {
        self.bytes.as_slice()
    }
}

impl Drop for Payload {
    fn drop(&mut self) {
        replace_linear(&mut self.bytes, Vec::new()).drop_with(self.alloc.local());
    }
}

/// Write one frame of type `t`, then flush.
///
/// # Errors
/// The writer's, or `InvalidInput` if the payload exceeds the frame limit.
pub async fn write<W: AsyncWrite + Unpin>(w: &mut W, t: u8, payload: &[u8], alloc: H) -> io::Result<()> {
    let bytes = frame::frame(t, payload, alloc).map_err(|e| {
        let kind = if matches!(e, frame::FrameError::Allocation(_)) { io::ErrorKind::OutOfMemory } else { io::ErrorKind::InvalidInput };
        io::Error::new(kind, e)
    })?;
    write_frames(w, &bytes).await
}

/// Write bytes that are already whole frames (a chat's history, its live events) as they are, then flush.
///
/// # Errors
/// The writer's.
pub async fn write_frames<W: AsyncWrite + Unpin>(w: &mut W, frames: &[u8]) -> io::Result<()> {
    w.write_all(frames).await?;
    w.flush().await
}

/// Read one frame: its type and payload; `Ok(None)` on a clean end before its first byte.
///
/// # Errors
/// The reader's, a stream that ends mid-frame (`UnexpectedEof`), or a header `frame::check` refuses (`InvalidData`,
/// with its reason).
pub async fn read<R: AsyncRead + Unpin>(r: &mut R, alloc: H) -> io::Result<Option<(u8, Payload)>> {
    let mut h = [0u8; HEAD];
    let n = r.read(&mut h).await?;
    if n == 0 {
        return Ok(None);
    }
    let rest = h.get_mut(n..).ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "invalid frame header read length"))?;
    r.read_exact(rest).await?;
    let (t, len) = frame::check(&h).map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;
    // A peer can send a valid header and then stall. Grow only as the body arrives.
    let mut payload = Payload { bytes: Vec::new(), alloc };
    while payload.len() < len {
        let start = payload.len();
        let chunk = (len - start).min(64 * 1024);
        with alloc = alloc.local() { payload.bytes.try_resize(start + chunk, 0) }
            .map_err(|e| io::Error::new(io::ErrorKind::OutOfMemory, e))?;
        let body = payload.bytes.as_mut_slice().get_mut(start..).ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "invalid frame payload offset"))?;
        r.read_exact(body).await?;
    }
    Ok(Some((t, payload)))
}
