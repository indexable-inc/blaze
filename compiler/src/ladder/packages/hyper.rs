//! hyper = { version = "=1.6.0", default-features = false, features = ["client", "server", "http1", "http2"] }
//! http-body-util = "=0.1.3"
//! tokio = { version = "=1.47.1", default-features = false, features = ["rt", "io-util", "sync", "time"] }
//! bytes = "=1.12.2"
//! futures-util = { version = "=0.3.31", default-features = false, features = ["std"] }
use bytes::Bytes;
use futures_util::stream;
use http_body_util::{BodyExt, Full, StreamBody, combinators::BoxBody};
use hyper::{
    Method, Request, Response, StatusCode, Version,
    body::{Frame, Incoming},
    client, header,
    rt::{Executor, Read, ReadBufCursor, Write},
    server,
    service::service_fn,
};
use std::{
    convert::Infallible,
    io,
    pin::Pin,
    task::{Context, Poll, ready},
};
use tokio::io::{AsyncRead, AsyncWrite, DuplexStream, ReadBuf, duplex};

/// One end of an in-memory connection.
struct Io(DuplexStream);
impl Read for Io {
    fn poll_read(mut self: Pin<&mut Self>, cx: &mut Context<'_>, mut into: ReadBufCursor<'_>) -> Poll<io::Result<()>> {
        let mut space = [0u8; 64];
        let n = space.len().min(into.remaining());
        let mut buf = ReadBuf::new(&mut space[..n]);
        ready!(Pin::new(&mut self.0).poll_read(cx, &mut buf))?;
        into.put_slice(buf.filled());
        Poll::Ready(Ok(()))
    }
}
impl Write for Io {
    fn poll_write(mut self: Pin<&mut Self>, cx: &mut Context<'_>, b: &[u8]) -> Poll<io::Result<usize>> {
        Pin::new(&mut self.0).poll_write(cx, b)
    }
    fn poll_flush(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<io::Result<()>> {
        Pin::new(&mut self.0).poll_flush(cx)
    }
    fn poll_shutdown(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<io::Result<()>> {
        Pin::new(&mut self.0).poll_shutdown(cx)
    }
}
#[derive(Clone)]
struct Tasks;
impl<F: Future<Output: Send> + Send + 'static> Executor<F> for Tasks {
    fn execute(&self, f: F) {
        tokio::spawn(f);
    }
}

async fn answer(req: Request<Incoming>) -> Result<Response<BoxBody<Bytes, Infallible>>, hyper::Error> {
    let kind = req.headers().get(header::CONTENT_TYPE).map(|v| v.to_str().unwrap().to_owned());
    println!("server: {} {} {:?} {kind:?}", req.method(), req.uri().path(), req.version());
    let full = |s: String| Full::new(Bytes::from(s)).boxed();
    let mut res = match (req.method(), req.uri().path()) {
        (&Method::GET, "/") => Response::new(full("hello".into())),
        (&Method::POST, "/reverse") => {
            let body = req.into_body().collect().await?.to_bytes();
            Response::new(full(body.iter().rev().map(|&b| b as char).collect()))
        }
        (&Method::GET, "/count") => {
            let (tx, mut rx) = tokio::sync::mpsc::channel(1);
            tokio::spawn(async move {
                for i in 0..5 {
                    tx.send(Ok(Frame::data(Bytes::from(format!("{i};"))))).await.unwrap();
                }
            });
            Response::new(StreamBody::new(stream::poll_fn(move |cx| rx.poll_recv(cx))).boxed())
        }
        _ => {
            let mut r = Response::new(full(String::new()));
            *r.status_mut() = StatusCode::NOT_FOUND;
            r
        }
    };
    res.headers_mut().insert("x-kind", kind.as_deref().unwrap_or("none").parse().unwrap());
    Ok(res)
}

fn request(method: Method, path: &str, body: &'static str) -> Request<Full<Bytes>> {
    let uri = format!("http://test{path}");
    Request::builder().method(method).uri(uri).header(header::HOST, "test").header(header::CONTENT_TYPE, "text/plain").body(Full::new(Bytes::from(body))).unwrap()
}

/// What the answer says, whatever the connection is.
async fn show(res: Response<Incoming>) -> Result<(), hyper::Error> {
    let kind = &res.headers()["x-kind"];
    println!("client: {} {:?} {kind:?} length {:?}", res.status(), res.version(), res.headers().get(header::CONTENT_LENGTH));
    let body = res.into_body().collect().await?.to_bytes();
    println!("client: {:?}", String::from_utf8_lossy(&body));
    Ok(())
}
const ASKED: [(Method, &str, &str); 4] = [(Method::GET, "/", ""), (Method::POST, "/reverse", "a body longer than what one read of the connection can hold, so that it arrives in pieces"), (Method::GET, "/count", ""), (Method::PUT, "/nowhere", "x")];

async fn first() -> Result<(), hyper::Error> {
    let (near, far) = duplex(100);
    let served = tokio::spawn(server::conn::http1::Builder::new().auto_date_header(false).serve_connection(Io(far), service_fn(answer)));
    let (mut sender, conn) = client::conn::http1::handshake(Io(near)).await?;
    let conn = tokio::spawn(conn);
    for (method, path, body) in ASKED {
        sender.ready().await?;
        show(sender.send_request(request(method, path, body)).await?).await?;
    }
    drop(sender);
    println!("{:?} {:?}", conn.await.unwrap(), served.await.unwrap());
    Ok(())
}

async fn second() -> Result<(), hyper::Error> {
    let (near, far) = duplex(100);
    let served = tokio::spawn(server::conn::http2::Builder::new(Tasks).auto_date_header(false).serve_connection(Io(far), service_fn(answer)));
    let (mut sender, conn) = client::conn::http2::handshake(Tasks, Io(near)).await?;
    let conn = tokio::spawn(conn);
    for (method, path, body) in ASKED {
        let res = sender.send_request(request(method, path, body)).await?;
        assert_eq!(res.version(), Version::HTTP_2);
        show(res).await?;
    }
    drop(sender);
    println!("{:?} {:?}", conn.await.unwrap(), served.await.unwrap());
    Ok(())
}

/// The other side does not speak HTTP.
async fn broken() {
    let (near, mut far) = duplex(100);
    let (mut sender, conn) = client::conn::http1::handshake(Io(near)).await.unwrap();
    let conn = tokio::spawn(conn);
    let answer = tokio::spawn(async move { sender.send_request(request(Method::GET, "/", "")).await });
    tokio::io::AsyncWriteExt::write_all(&mut far, b"what?\r\n\r\n").await.unwrap();
    let e = answer.await.unwrap().unwrap_err();
    println!("{e} {} {}", e.is_parse(), e.is_closed());
    println!("{:?}", conn.await.unwrap().is_err());
}

fn main() {
    tokio::runtime::Builder::new_current_thread().enable_time().build().unwrap().block_on(async {
        first().await.unwrap();
        second().await.unwrap();
        broken().await;
    });
}
