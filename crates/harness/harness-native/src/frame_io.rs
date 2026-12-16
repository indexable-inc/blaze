//! The one blocking driver over harness-proto's sans-IO frames (`harness_proto::frame`), for the app's plain threads
//! (the daemon link, the world api): [`write`] sends one frame as one write (its bytes made by `frame::frame`, so frames
//! from two writers never interleave mid-frame); [`read`] takes one frame off a stream (its header checked by
//! `frame::check`, the half of `frame::split` a stream read needs). Every buffer is in the [`crate::proto::H`] handed
//! in. crates/harness/harness/src/frame_io.rs is the daemon's (tokio) twin.

use std::io::{self, Read, Write};

use harness_proto::frame::{self, HEAD};

use crate::proto::{Bytes, H};

/// Write one frame of type `t`, header and payload in one write.
///
/// # Errors
/// The writer's, or an oversized payload (`InvalidInput`).
pub fn write<W: Write + ?Sized>(w: &mut W, t: u8, payload: &[u8], alloc: H) -> io::Result<()> {
    w.write_all(&encode(t, payload, alloc)?)
}

/// Validate before allocating a frame, including when batching the hello with a request.
pub(crate) fn encode(t: u8, payload: &[u8], alloc: H) -> io::Result<Bytes> {
    if payload.len() > frame::MAX_FRAME {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, frame::FrameError::TooLong { len: payload.len() }));
    }
    Ok(frame::frame(t, payload, alloc))
}

/// Read one frame: its type and payload; `Ok(None)` on a clean end before its first byte.
///
/// # Errors
/// The reader's (a read timeout as `WouldBlock`/`TimedOut`), a stream that ends mid-frame (`UnexpectedEof`), or a
/// header `frame::check` refuses (`InvalidData`, with its reason).
pub fn read<R: Read + ?Sized>(r: &mut R, alloc: H) -> io::Result<Option<(u8, Bytes)>> {
    let mut h = [0u8; HEAD];
    // The first byte alone tells a clean end from a cut frame.
    match r.read(&mut h[..1]) {
        Ok(0) => return Ok(None),
        Ok(_) => {}
        Err(e) => return Err(e),
    }
    r.read_exact(&mut h[1..])?;
    let (t, len) = frame::check(&h).map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;
    let mut payload = Bytes::try_with_capacity_in(len, alloc)
        .map_err(|_| io::Error::new(io::ErrorKind::OutOfMemory, "harness-native: a frame's payload could not be held"))?;
    payload.resize(len, 0);
    r.read_exact(&mut payload)?;
    Ok(Some((t, payload)))
}
