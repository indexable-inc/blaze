//! Async driver for [`harness_proto::frame`]. Each write flushes before returning.

use std::io;

use harness_proto::frame::{self, HEAD};
use blaze_tasks::io::{AsyncRead, AsyncReadExt, AsyncWrite, AsyncWriteExt};

use blaze_own::{DropWith, cap::Vec, replace_linear};
use crate::proto::H;

/// A frame can cross threads or be cancelled during a read. Keep the shared grant
/// for teardown and borrow its local form only while growing or freeing the bytes.
pub struct Payload {
    bytes: Vec<u8>,
    alloc: H,
}

impl Payload {
    pub fn as_slice(&self) -> &[u8] {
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
    write_frames(w, bytes.as_slice()).await
}

/// Write bytes that are already whole frames (a chat's history, its live events) as they are, then flush.
///
/// # Errors
/// The writer's.
pub async fn write_frames<W: AsyncWrite + Unpin>(w: &mut W, frames: &[u8]) -> io::Result<()> {
    w.write_all(frames).await?;
    w.flush().await
}

async fn read_exact_retry<R: AsyncRead + Unpin>(r: &mut R, mut buf: &mut [u8]) -> io::Result<()> {
    while !buf.is_empty() {
        match r.read(buf).await {
            Ok(0) => return Err(io::Error::new(io::ErrorKind::UnexpectedEof, "stream ended mid-frame")),
            Ok(n) => {
                buf = core::mem::take(&mut buf)
                    .get_mut(n..)
                    .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "reader exceeded frame buffer"))?;
            }
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e) => return Err(e),
        }
    }
    Ok(())
}

/// Read one frame: its type and payload; `Ok(None)` on a clean end before its first byte.
///
/// # Errors
/// The reader's, a stream that ends mid-frame (`UnexpectedEof`), or a header `frame::check` refuses (`InvalidData`,
/// with its reason).
pub async fn read<R: AsyncRead + Unpin>(r: &mut R, alloc: H) -> io::Result<Option<(u8, Payload)>> {
    let mut h = [0u8; HEAD];
    let n = loop {
        match r.read(&mut h).await {
            Ok(n) => break n,
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e) => return Err(e),
        }
    };
    if n == 0 {
        return Ok(None);
    }
    let rest = h.get_mut(n..).ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "invalid frame header read length"))?;
    read_exact_retry(r, rest).await?;
    let (t, len) = frame::check(&h).map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;
    // A peer can send a valid header and then stall. Grow only as the body arrives.
    let mut payload = Payload { bytes: Vec::new(), alloc };
    while payload.bytes.len() < len {
        let start = payload.bytes.len();
        let remaining = len.checked_sub(start).ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "frame length underflow"))?;
        let chunk = remaining.min(64 * 1024);
        let next_len = start.checked_add(chunk).ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "frame length overflow"))?;
        with alloc = alloc.local() { payload.bytes.try_resize(next_len, 0) }
            .map_err(|e| io::Error::new(io::ErrorKind::OutOfMemory, e))?;
        let body = payload.bytes.as_mut_slice().get_mut(start..).ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "invalid frame payload offset"))?;
        read_exact_retry(r, body).await?;
    }
    Ok(Some((t, payload)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::pin::Pin;
    use core::task::{Context, Poll};
    use harness_proto::frame::{MAX_FRAME, T_CBOR, T_DATA};
    use blaze_tasks::io::ReadBuf;
    use crate::proto::{Body, Bytes, Event};

    /// The peer accepts exactly a prefix of a batch of frames, then closes its socket.
    struct Disconnect {
        remaining: usize,
        received: Bytes,
        flushed: bool,
    }

    impl AsyncWrite for Disconnect {
        fn poll_write(mut self: Pin<&mut Self>, _: &mut Context<'_>, bytes: &[u8]) -> Poll<io::Result<usize>> {
            if self.remaining == 0 {
                return Poll::Ready(Err(io::ErrorKind::BrokenPipe.into()));
            }
            let n = self.remaining.min(bytes.len()).min(3);
            self.received.extend_from_slice(&bytes[..n]);
            self.remaining -= n;
            Poll::Ready(Ok(n))
        }

        fn poll_flush(mut self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<io::Result<()>> {
            self.flushed = true;
            Poll::Ready(Ok(()))
        }
    }

    #[test]
    fn disconnect_at_every_byte_of_a_replay() -> crate::err::Result<()> {
        blaze_tasks::runtime::Runtime::new()?.block_on(async {
            let a = blaze_own::testing::heap().shared();
            let mut history = frame::frame(T_DATA, b"before", a)?;
            let boundary = history.len();
            history.extend_from_slice(frame::frame(T_DATA, b"after", a)?.as_slice());
            for cut in 0..=history.len() {
                let mut peer = Disconnect { remaining: cut, received: Bytes::new_in(a), flushed: false };
                let result = write_frames(&mut peer, history.as_slice()).await;
                assert_eq!(result.err().map(|e| e.kind()), (cut < history.len()).then_some(io::ErrorKind::BrokenPipe));
                assert_eq!(peer.flushed, cut == history.len());
                assert_eq!(peer.received.as_slice(), &history.as_slice()[..cut]);
                let mut wire = peer.received.as_slice();
                if cut >= boundary {
                    assert!(matches!(read(&mut wire, a).await?, Some((T_DATA, p)) if p.as_slice() == b"before"));
                }
                if cut == history.len() {
                    assert!(matches!(read(&mut wire, a).await?, Some((T_DATA, p)) if p.as_slice() == b"after"));
                }
                if cut == 0 || cut == boundary || cut == history.len() {
                    assert!(read(&mut wire, a).await?.is_none());
                } else {
                    assert_eq!(read(&mut wire, a).await.err().map(|e| e.kind()), Some(io::ErrorKind::UnexpectedEof));
                }
            }
            Ok(())
        })
    }

    /// Stop the daemon at every byte of an append. Restart at the boundary Chat::open
    /// uses and verify that the next event survives a second restart.
    #[test]
    fn stop_at_every_byte_of_a_chat_append() -> crate::err::Result<()> {
        use harness_proto::log;
        let a = blaze_own::testing::heap().shared();
        let first = Event { ts: 1, body: Body::Busy { busy: true } }.frame(a)?;
        let pending = Event { ts: 2, body: crate::chat::note("writing", a) }.frame(a)?;
        let next = Event { ts: 3, body: Body::Busy { busy: false } }.frame(a)?;
        for cut in 0..=pending.len() {
            let mut disk = Bytes::new_in(a);
            disk.extend_from_slice(log::MAGIC);
            disk.extend_from_slice(first.as_slice());
            let boundary = disk.len();
            disk.extend_from_slice(&pending.as_slice()[..cut]);
            let recovered = log::read(disk.as_slice(), a)?;
            let whole = cut == pending.len();
            assert_eq!(recovered.torn, (cut > 0 && !whole).then_some((boundary, cut)));
            assert_eq!(recovered.end, if whole { disk.len() } else { boundary });
            let mut restarted = Bytes::new_in(a);
            restarted.extend_from_slice(&disk.as_slice()[..recovered.end]);
            restarted.extend_from_slice(next.as_slice());
            let again = log::read(restarted.as_slice(), a)?;
            assert_eq!(again.torn, None);
            assert_eq!(again.records.len(), if whole { 3 } else { 2 });
            assert!(again.records.iter().all(|r| r.event.is_ok()));
            assert_eq!(again.records.first().map(|r| r.frame), Some(first.as_slice()));
            if whole {
                assert_eq!(again.records.get(1).map(|r| r.frame), Some(pending.as_slice()));
            }
            assert_eq!(again.records.last().map(|r| r.frame), Some(next.as_slice()));
        }
        Ok(())
    }

    struct FlakyReader<'a> {
        data: &'a [u8],
        interrupt_once: bool,
    }

    impl AsyncRead for FlakyReader<'_> {
        fn poll_read(mut self: Pin<&mut Self>, _cx: &mut Context<'_>, buf: &mut ReadBuf<'_>) -> Poll<io::Result<()>> {
            if self.interrupt_once {
                self.interrupt_once = false;
                return Poll::Ready(Err(io::Error::from(io::ErrorKind::Interrupted)));
            }
            let take = self.data.len().min(buf.remaining()).min(3);
            if let (Some(head), Some(tail)) = (self.data.get(..take), self.data.get(take..)) {
                buf.put_slice(head);
                self.data = tail;
            }
            Poll::Ready(Ok(()))
        }
    }

    #[test]
    fn read_handles_eof_truncation_oversized_and_eintr() -> io::Result<()> {
        blaze_tasks::runtime::Runtime::new()?.block_on(check_frame_reads())
    }

    async fn check_frame_reads() -> io::Result<()> {
        let alloc = blaze_own::testing::heap().shared();

        // Clean EOF returns Ok(None).
        let mut empty: &[u8] = &[];
        assert!(read(&mut empty, alloc).await?.is_none());

        // Truncated header returns UnexpectedEof.
        let mut short_hdr: &[u8] = &[T_CBOR, 0, 0];
        assert_eq!(read(&mut short_hdr, alloc).await.err().map(|e| e.kind()), Some(io::ErrorKind::UnexpectedEof));

        // Oversized header and legacy JSON protocol type return InvalidData.
        let over = frame::head(T_CBOR, MAX_FRAME + 1);
        let mut over_slice: &[u8] = &over;
        assert_eq!(read(&mut over_slice, alloc).await.err().map(|e| e.kind()), Some(io::ErrorKind::InvalidData));
        let mut legacy: &[u8] = &[3, 0, 0, 0, 0];
        assert_eq!(read(&mut legacy, alloc).await.err().map(|e| e.kind()), Some(io::ErrorKind::InvalidData));

        // Large valid header with truncated body fails cleanly without pre-allocating the full declared size.
        let mut truncated_large = std::vec::Vec::from(frame::head(T_DATA, 16 << 20));
        truncated_large.extend_from_slice(b"tiny");
        let mut slice: &[u8] = truncated_large.as_slice();
        assert_eq!(read(&mut slice, alloc).await.err().map(|e| e.kind()), Some(io::ErrorKind::UnexpectedEof));

        // Multi-chunk write/read round-trip and EINTR retry.
        let body = std::vec![0x5au8; 80 * 1024];
        let mut wire = std::vec::Vec::new();
        write(&mut wire, T_DATA, body.as_slice(), alloc).await?;
        let mut reader = FlakyReader { data: wire.as_slice(), interrupt_once: true };
        let got = read(&mut reader, alloc).await?;
        assert!(matches!(&got, Some((T_DATA, payload)) if payload.as_slice() == body.as_slice()));
        Ok(())
    }
}
