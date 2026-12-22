//! tokio-util = { version = "=0.7.16", default-features = false, features = ["codec", "io", "time"] }
//! tokio = { version = "=1.47.1", default-features = false, features = ["rt", "io-util", "sync", "time"] }
//! futures-util = { version = "=0.3.31", default-features = false, features = ["std", "sink"] }
//! bytes = "=1.12.2"
use bytes::{Buf, BufMut, Bytes, BytesMut};
use futures_util::{SinkExt, StreamExt, TryStreamExt, stream};
use std::{io, time::Duration};
use tokio::io::{AsyncBufReadExt, AsyncReadExt, AsyncWriteExt, BufReader, duplex};
use tokio_util::{
    codec::{AnyDelimiterCodec, Decoder, Encoder, Framed, FramedRead, FramedWrite, LengthDelimitedCodec, LinesCodec},
    io::{ReaderStream, StreamReader},
    sync::{CancellationToken, PollSender},
    time::DelayQueue,
};

/// A tag, and a number of as many bytes as the tag says.
struct Numbers;
impl Decoder for Numbers {
    type Item = u64;
    type Error = io::Error;
    fn decode(&mut self, src: &mut BytesMut) -> io::Result<Option<u64>> {
        let Some(&n) = src.first() else { return Ok(None) };
        if n > 8 {
            return Err(io::Error::new(io::ErrorKind::InvalidData, format!("tag {n}")));
        }
        if src.len() <= n as usize {
            src.reserve(n as usize + 1 - src.len());
            return Ok(None);
        }
        src.advance(1);
        Ok(Some(src.split_to(n as usize).get_uint(n as usize)))
    }
}
impl Encoder<u64> for Numbers {
    type Error = io::Error;
    fn encode(&mut self, x: u64, dst: &mut BytesMut) -> io::Result<()> {
        let n = 8 - x.leading_zeros() as usize / 8;
        dst.put_u8(n as u8);
        dst.put_uint(x, n);
        Ok(())
    }
}

async fn work() -> io::Result<()> {
    // Three bytes at a time, so every frame arrives in pieces.
    let (a, b) = duplex(3);
    let sender = tokio::spawn(async move {
        let mut out = Framed::new(a, Numbers);
        for x in [0, 1, 300, u64::MAX, 1 << 40] {
            out.send(x).await.unwrap();
        }
        let mut raw = out.into_inner();
        raw.write_all(&[99]).await.unwrap();
    });
    let mut incoming = Framed::new(b, Numbers);
    while let Some(x) = incoming.next().await {
        println!("{x:?}");
    }
    sender.await?;

    let (a, b) = duplex(16);
    let (left, right) = tokio::io::split(a);
    let mut out = FramedWrite::new(right, LengthDelimitedCodec::builder().length_field_type::<u16>().new_codec());
    let echo = tokio::spawn(async move {
        let codec = LengthDelimitedCodec::builder().length_field_type::<u16>().max_frame_length(64).new_codec();
        let (mut sink, stream) = Framed::new(b, codec).split();
        let mut stream = stream.map_ok(|f| Bytes::from(f.iter().rev().copied().collect::<Vec<_>>()));
        sink.send_all(&mut stream).await
    });
    out.send_all(&mut stream::iter(["hello", "", "a longer frame than the pipe holds"]).map(|s| Ok(Bytes::from(s)))).await?;
    let mut back = FramedRead::new(left, LengthDelimitedCodec::builder().length_field_type::<u16>().new_codec());
    for _ in 0..3 {
        println!("{:?}", back.next().await);
    }
    drop((out, back));
    println!("{:?}", echo.await?);

    let text: &[u8] = b"one\r\ntwo\nthis one is long\nend";
    let lines: Vec<_> = FramedRead::new(text, LinesCodec::new_with_max_length(8)).map(|r| r.map_err(|e| e.to_string())).collect().await;
    println!("{lines:?}");
    let mut parts = FramedRead::new(&b"a,b;c"[..], AnyDelimiterCodec::new(b",;".to_vec(), b";".to_vec()));
    while let Some(p) = parts.next().await {
        println!("{:?}", p.unwrap());
    }

    let chunks = stream::iter([Ok(Bytes::from("ab\nc")), Ok(Bytes::new()), Ok(Bytes::from("d\n")), Err(io::Error::other("cut"))]);
    let mut lines = BufReader::new(StreamReader::new(chunks)).lines();
    println!("{:?} {:?} {:?}", lines.next_line().await, lines.next_line().await, lines.next_line().await);
    println!("{:?}", ReaderStream::with_capacity(&b"0123456789"[..], 4).try_collect::<Vec<_>>().await);
    let mut rest = String::new();
    StreamReader::new(stream::iter([Ok::<_, io::Error>(&b"x"[..]), Ok(b"yz")])).read_to_string(&mut rest).await?;
    println!("{rest}");

    let token = CancellationToken::new();
    let (tx, mut rx) = tokio::sync::mpsc::channel(1);
    for i in 0..3 {
        let child = token.child_token();
        let mut tx = PollSender::new(tx.clone());
        tokio::spawn(async move {
            child.cancelled().await;
            tx.send(i).await.unwrap();
        });
    }
    drop(tx);
    println!("{}", token.run_until_cancelled(async { 5 }).await.unwrap());
    token.cancel();
    let mut got = Vec::new();
    while let Some(i) = rx.recv().await {
        got.push(i);
    }
    got.sort();
    println!("{got:?} {:?}", token.run_until_cancelled(std::future::pending::<()>()).await);

    let mut queue = DelayQueue::new();
    let first = queue.insert("never", Duration::from_millis(1));
    queue.insert("last", Duration::from_millis(12));
    queue.insert("early", Duration::from_millis(3));
    println!("{}", queue.remove(&first).into_inner());
    while let Some(x) = queue.next().await {
        println!("{}", x.into_inner());
    }
    Ok(())
}

fn main() {
    tokio::runtime::Builder::new_current_thread().enable_all().build().unwrap().block_on(work()).unwrap();
}
