//! A driver over tokio for harness-proto's sans-IO frames (`harness_proto::frame`): [`write`] sends one frame as one
//! write (its bytes made by `frame::frame`, so frames from two writers never interleave mid-frame); [`read`] takes one
//! frame off a stream (its header checked by `frame::check`, the half of `frame::split` that a stream read needs);
//! [`write_frames`] sends bytes that already are whole frames. Every buffer is in the `SharedAlloc` handed in, which
//! is `Send`, so a future holding one may move between tokio's threads.

use std::io;

use blaze_own::{SharedAlloc, Vec};
use harness_proto::frame::{self, HEAD};
use tokio::io::{AsyncRead, AsyncReadExt, AsyncWrite, AsyncWriteExt};

/// A frame's payload as read.
pub type Payload = Vec<u8, SharedAlloc<'static>>;

/// Write one frame of type `t`, header and payload in one write, then flush.
///
/// # Errors
/// The writer's, or `InvalidInput` if the payload exceeds the frame limit.
pub async fn write<W: AsyncWrite + Unpin>(w: &mut W, t: u8, payload: &[u8], alloc: SharedAlloc<'static>) -> io::Result<()> {
    if payload.len() > frame::MAX_FRAME {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, frame::FrameError::TooLong { len: payload.len() }));
    }
    let bytes = frame::frame(t, payload, alloc);
    w.write_all(&bytes).await?;
    w.flush().await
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
pub async fn read<R: AsyncRead + Unpin>(r: &mut R, alloc: SharedAlloc<'static>) -> io::Result<Option<(u8, Payload)>> {
    let mut h = [0u8; HEAD];
    let n = r.read(&mut h).await?;
    if n == 0 {
        return Ok(None);
    }
    r.read_exact(&mut h[n..]).await?;
    let (t, len) = frame::check(&h).map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;
    let mut payload = Vec::try_with_capacity_in(len, alloc)
        .map_err(|_| io::Error::new(io::ErrorKind::OutOfMemory, "harness: a frame's payload could not be held"))?;
    payload.resize(len, 0);
    r.read_exact(&mut payload).await?;
    Ok(Some((t, payload)))
}
