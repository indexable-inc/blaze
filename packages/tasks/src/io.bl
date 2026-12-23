//! The caller owns buffers across suspension. Cancelling a pending read
//! consumes no bytes. Cancelling write_all can leave a prefix on the wire.

use core::future::poll_fn;
use core::pin::Pin;
use core::task::{Context, Poll, ready};
use std::io::{ErrorKind, Result};

pub struct ReadBuf<'a> {
    rest: &'a mut [u8],
    overflow: bool,
}

impl ReadBuf<'_> {
    pub fn remaining(&self) -> usize {
        self.rest.len()
    }

    pub fn put_slice(&mut self, bytes: &[u8]) {
        if let Some((head, tail)) = core::mem::take(&mut self.rest).split_at_mut_checked(bytes.len()) {
            head.copy_from_slice(bytes);
            self.rest = tail;
        } else {
            self.overflow = true;
        }
    }

    pub(crate) fn read_from(&mut self, mut reader: impl std::io::Read) -> Result<()> {
        let n = reader.read(self.rest)?;
        self.rest = core::mem::take(&mut self.rest).get_mut(n..).ok_or(ErrorKind::InvalidData)?;
        Ok(())
    }
}

pub trait AsyncRead {
    /// On Pending, leave buf unchanged and arrange a wakeup.
    fn poll_read(self: Pin<&mut Self>, cx: &mut Context<'_>, buf: &mut ReadBuf<'_>) -> Poll<Result<()>>;
}

impl AsyncRead for &[u8] {
    fn poll_read(self: Pin<&mut Self>, _: &mut Context<'_>, buf: &mut ReadBuf<'_>) -> Poll<Result<()>> {
        Poll::Ready(buf.read_from(self.get_mut()))
    }
}

pub trait AsyncReadExt: AsyncRead + Unpin {
    fn read<'a>(&'a mut self, storage: &'a mut [u8]) -> impl Future<Output = Result<usize>> + 'a {
        poll_fn(move |cx| {
            let len = storage.len();
            let mut buf = ReadBuf { rest: storage, overflow: false };
            ready!(Pin::new(&mut *self).poll_read(cx, &mut buf))?;
            if buf.overflow {
                return Poll::Ready(Err(ErrorKind::InvalidData.into()));
            }
            Poll::Ready(len.checked_sub(buf.remaining()).ok_or_else(|| ErrorKind::InvalidData.into()))
        })
    }
}
impl<R: AsyncRead + Unpin> AsyncReadExt for R {}

pub trait AsyncWrite {
    /// On Pending, consume no bytes and arrange a wakeup.
    fn poll_write(self: Pin<&mut Self>, cx: &mut Context<'_>, bytes: &[u8]) -> Poll<Result<usize>>;
    fn poll_flush(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Result<()>>;
}

impl AsyncWrite for std::vec::Vec<u8> {
    fn poll_write(self: Pin<&mut Self>, _: &mut Context<'_>, bytes: &[u8]) -> Poll<Result<usize>> {
        let dst = self.get_mut();
        dst.try_reserve(bytes.len()).map_err(|_| ErrorKind::OutOfMemory)?;
        dst.extend_from_slice(bytes);
        Poll::Ready(Ok(bytes.len()))
    }
    fn poll_flush(self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<Result<()>> {
        Poll::Ready(Ok(()))
    }
}

pub trait AsyncWriteExt: AsyncWrite + Unpin {
    fn write_all<'a>(&'a mut self, mut bytes: &'a [u8]) -> impl Future<Output = Result<()>> + 'a {
        poll_fn(move |cx| {
            while !bytes.is_empty() {
                match ready!(Pin::new(&mut *self).poll_write(cx, bytes)) {
                    Ok(0) => return Poll::Ready(Err(ErrorKind::WriteZero.into())),
                    Ok(n) => bytes = bytes.get(n..).ok_or(ErrorKind::InvalidData)?,
                    Err(e) if e.kind() == ErrorKind::Interrupted => continue,
                    Err(e) => return Poll::Ready(Err(e)),
                }
            }
            Poll::Ready(Ok(()))
        })
    }

    fn flush(&mut self) -> impl Future<Output = Result<()>> + '_ {
        poll_fn(move |cx| Pin::new(&mut *self).poll_flush(cx))
    }
}
impl<W: AsyncWrite + Unpin> AsyncWriteExt for W {}
