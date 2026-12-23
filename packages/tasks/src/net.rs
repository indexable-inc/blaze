//! Hosted Unix sockets. A split shares one descriptor. The write half
//! sends EOF when dropped and the read half can still receive a reply.

#[cfg(test)]
mod tests {
    use super::*;
    use crate::io::{AsyncReadExt, AsyncWriteExt};

    #[test]
    fn split_preserves_reply_after_eof() -> io::Result<()> {
        crate::runtime::Runtime::new()?.block_on(async {
            let (a, mut b) = UnixStream::pair()?;
            let (mut input, mut output) = a.into_split();
            let mut byte = [0];
            {
                let mut pending = core::pin::pin!(input.read(&mut byte));
                let mut cx = Context::from_waker(core::task::Waker::noop());
                assert!(pending.as_mut().poll(&mut cx).is_pending());
            }
            output.write_all(b"x").await?;
            drop(output);
            let mut request = [0];
            assert_eq!(b.read(&mut request).await?, 1);
            assert_eq!(&request, b"x");
            let mut cx = Context::from_waker(core::task::Waker::noop());
            let mut eof = core::pin::pin!(b.read(&mut request));
            assert!(matches!(eof.as_mut().poll(&mut cx), Poll::Ready(Ok(0))));
            b.write_all(b"y").await?;
            assert_eq!(input.read(&mut byte).await?, 1);
            assert_eq!(&byte, b"y");
            Ok(())
        })
    }
}

use crate::io::{AsyncRead, AsyncWrite, ReadBuf};
use crate::time::{Sleep, sleep};
use core::pin::Pin;
use core::task::{Context, Poll, ready};
use core::time::Duration;
use std::io::{self, ErrorKind, Write};
use std::os::fd::{AsFd, AsRawFd, BorrowedFd};
use std::os::unix::net as host;
use std::path::Path;
use std::sync::Arc;

// Retry only a stalled operation. A wake from another source (or cancellation
// and a fresh read) can make progress before the timer fires.
const RETRY: Duration = Duration::from_millis(4);

struct Endpoint {
    socket: Arc<host::UnixStream>,
    retry: Option<Sleep>,
}

impl Endpoint {
    fn poll<T>(&mut self, cx: &mut Context<'_>, mut transfer: impl FnMut(&host::UnixStream) -> io::Result<T>) -> Poll<io::Result<T>> {
        loop {
            match transfer(&self.socket) {
                Err(e) if e.kind() == ErrorKind::Interrupted => continue,
                Err(e) if e.kind() == ErrorKind::WouldBlock => {
                    let timer = self.retry.get_or_insert_with(|| sleep(RETRY));
                    ready!(Pin::new(timer).poll(cx));
                    self.retry = None;
                }
                result => {
                    self.retry = None;
                    return Poll::Ready(result);
                }
            }
        }
    }
}

pub struct UnixListener(host::UnixListener);

impl UnixListener {
    pub fn bind(path: impl AsRef<Path>) -> io::Result<Self> {
        let listener = host::UnixListener::bind(path)?;
        listener.set_nonblocking(true)?;
        Ok(Self(listener))
    }

    pub async fn accept(&self) -> io::Result<(UnixStream, host::SocketAddr)> {
        loop {
            match self.0.accept() {
                Err(e) if e.kind() == ErrorKind::Interrupted => continue,
                Err(e) if e.kind() == ErrorKind::WouldBlock => sleep(RETRY).await,
                Err(e) => return Err(e),
                Ok((socket, address)) => return Ok((UnixStream::from_std(socket)?, address)),
            }
        }
    }
}

pub struct UnixStream(Endpoint);

impl AsFd for UnixStream {
    fn as_fd(&self) -> BorrowedFd<'_> {
        self.0.socket.as_fd()
    }
}

impl UnixStream {
    fn from_std(socket: host::UnixStream) -> io::Result<Self> {
        socket.set_nonblocking(true)?;
        Ok(Self(Endpoint { socket: Arc::new(socket), retry: None }))
    }

    pub async fn connect(path: impl AsRef<Path>) -> io::Result<Self> {
        let path = path.as_ref().to_owned();
        let socket = crate::task::spawn_blocking(move || host::UnixStream::connect(path))
            .await.map_err(|e| io::Error::other(e.to_string()))??;
        Self::from_std(socket)
    }

    pub fn pair() -> io::Result<(Self, Self)> {
        let (a, b) = host::UnixStream::pair()?;
        Ok((Self::from_std(a)?, Self::from_std(b)?))
    }

    /// Reject a peer with no visible PID in the local namespace.
    pub fn peer_pid(&self) -> io::Result<i32> {
        let fd = blaze_sys::Fd::new(self.as_fd().as_raw_fd());
        let pid = blaze_sys::posix::net::peer_pid(fd).map_err(|e| io::Error::from_raw_os_error(i32::from(e.raw())))?;
        if pid <= 0 {
            return Err(io::Error::new(ErrorKind::NotFound, "peer PID unavailable"));
        }
        Ok(pid)
    }

    pub fn into_split(self) -> (unix::OwnedReadHalf, unix::OwnedWriteHalf) {
        let socket = self.0.socket;
        let read = Endpoint { socket: socket.clone(), retry: None };
        let write = Endpoint { socket, retry: None };
        (unix::OwnedReadHalf(read), unix::OwnedWriteHalf(write))
    }
}

pub mod unix {
    pub struct OwnedReadHalf(pub(super) super::Endpoint);
    pub struct OwnedWriteHalf(pub(super) super::Endpoint);

    impl Drop for OwnedWriteHalf {
        fn drop(&mut self) {
            // Drop cannot report an already disconnected peer.
            let _ = self.0.socket.shutdown(std::net::Shutdown::Write);
        }
    }
}

impl AsyncRead for UnixStream {
    fn poll_read(mut self: Pin<&mut Self>, cx: &mut Context<'_>, buf: &mut ReadBuf<'_>) -> Poll<io::Result<()>> {
        self.0.poll(cx, |socket| buf.read_from(socket))
    }
}

impl AsyncRead for unix::OwnedReadHalf {
    fn poll_read(mut self: Pin<&mut Self>, cx: &mut Context<'_>, buf: &mut ReadBuf<'_>) -> Poll<io::Result<()>> {
        self.0.poll(cx, |socket| buf.read_from(socket))
    }
}

impl AsyncWrite for UnixStream {
    fn poll_write(mut self: Pin<&mut Self>, cx: &mut Context<'_>, bytes: &[u8]) -> Poll<io::Result<usize>> {
        self.0.poll(cx, |mut socket| socket.write(bytes))
    }
    fn poll_flush(self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<io::Result<()>> {
        Poll::Ready(Ok(()))
    }
}

impl AsyncWrite for unix::OwnedWriteHalf {
    fn poll_write(mut self: Pin<&mut Self>, cx: &mut Context<'_>, bytes: &[u8]) -> Poll<io::Result<usize>> {
        self.0.poll(cx, |mut socket| socket.write(bytes))
    }
    fn poll_flush(self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<io::Result<()>> {
        Poll::Ready(Ok(()))
    }
}
