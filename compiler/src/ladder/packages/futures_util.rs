//! futures-util = { version = "=0.3.31", default-features = false, features = ["std", "sink", "io"] }
//! futures-channel = { version = "=0.3.31", default-features = false, features = ["std", "sink"] }
//! futures-executor = { version = "=0.3.31", default-features = false, features = ["std"] }
use futures_channel::{mpsc, oneshot};
use futures_executor::{LocalPool, block_on, block_on_stream};
use futures_util::{
    AsyncBufReadExt, AsyncReadExt, AsyncWriteExt, FutureExt, SinkExt, StreamExt, TryFutureExt, TryStreamExt,
    future::{self, AbortHandle, Abortable, Either},
    io::{BufReader, Cursor},
    stream::{self, FuturesOrdered, FuturesUnordered},
    task::LocalSpawnExt,
};
use std::{cell::RefCell, rc::Rc, task::Poll};

/// Is ready after `n` turns.
async fn later<T>(mut n: u32, x: T) -> T {
    future::poll_fn(|cx| {
        if n == 0 {
            return Poll::Ready(());
        }
        n -= 1;
        cx.waker().wake_by_ref();
        Poll::Pending
    })
    .await;
    x
}

fn main() {
    block_on(async {
        println!("{:?}", future::join(later(3, "a"), later(1, 2u8)).await);
        println!("{:?}", future::join_all((0..40).map(|i| later(40 - i, i * i))).await.iter().sum::<u32>());
        println!("{:?}", future::try_join_all([Ok(1), Err("two"), Ok(3)].map(future::ready)).await);
        match future::select(later(5, "slow").boxed(), later(2, "quick").boxed()).await {
            Either::Left((x, _)) => println!("left {x}"),
            Either::Right((x, rest)) => println!("right {x}, then {}", rest.await),
        }
        let shared = later(2, String::from("one")).shared();
        println!("{:?}", future::join(shared.clone(), shared).await);
        println!("{:?}", async { Err::<u8, _>(7) }.or_else(|e| async move { if e > 5 { Ok(e * 2) } else { Err(e) } }).await);
        println!("{}", std::panic::AssertUnwindSafe(async { panic::<u8>() }).catch_unwind().await.is_err());
        let (handle, registration) = AbortHandle::new_pair();
        handle.abort();
        println!("{:?}", Abortable::new(later(1, ()), registration).await);
    });
    block_on(async {
        let mut done: Vec<_> = stream::iter(1..=6).map(|i| later(10 - i, i)).buffer_unordered(3).collect().await;
        done.sort();
        println!("{done:?} {:?}", stream::iter(1..=6).map(|i| later(10 - i, i)).buffered(3).collect::<Vec<_>>().await);
        let words = stream::iter(["to", "be", "or", "not"]).enumerate().filter_map(|(i, w)| async move { (i != 2).then(|| w.len() + i) });
        println!("{}", words.fold(0, |a, x| async move { a * 10 + x }).await);
        println!("{:?}", stream::iter([Ok(1), Ok(2), Err("bad"), Ok(4)]).try_fold(0, |a, x| async move { Ok(a + x) }).await);
        println!("{:?}", stream::iter(0..10).chunks(4).zip(stream::repeat('x')).collect::<Vec<_>>().await);
        println!("{:?}", stream::unfold(1u32, |x| async move { (x < 200).then(|| (x, x * 3)) }).collect::<Vec<_>>().await);
        let mut many: FuturesUnordered<_> = (0..5u32).map(|i| later(i, i)).collect();
        let mut sum = 0;
        while let Some(x) = many.next().await {
            sum += x;
            if x == 1 {
                many.push(later(9, 100));
            }
        }
        let row: FuturesOrdered<_> = (0..5u32).map(|i| later(5 - i, i)).collect();
        println!("{sum} {:?}", row.collect::<Vec<_>>().await);
        let mut both = stream::select(stream::iter([1, 1, 1]), stream::iter([2, 2])).peekable();
        println!("{:?}", std::pin::Pin::new(&mut both).peek().await);
        println!("{:?}", both.collect::<Vec<_>>().await);
        println!("{:?}", stream::iter([vec![1, 2], vec![], vec![3]]).map(stream::iter).flatten().scan(0, |s, x| { *s += x; future::ready(Some(*s)) }).collect::<Vec<_>>().await);
    });
    let mut pool = LocalPool::new();
    let spawner = pool.spawner();
    let log = Rc::new(RefCell::new(Vec::new()));
    let (mut tx, mut rx) = mpsc::channel::<u32>(1);
    let (told, hears) = oneshot::channel();
    spawner
        .spawn_local({
            let log = log.clone();
            async move {
                while let Some(x) = rx.next().await {
                    log.borrow_mut().push(x);
                }
                told.send(log.borrow().len()).unwrap();
            }
        })
        .unwrap();
    pool.run_until(async move {
        tx.send_all(&mut stream::iter(0..5).map(Ok)).await.unwrap();
        tx.feed(9).await.unwrap();
        tx.close().await.unwrap();
        println!("{:?}", hears.await);
    });
    println!("{:?}", log.borrow());
    block_on(async {
        let mut out = Cursor::new(Vec::new());
        out.write_all(b"first\nsecond\n\nlast").await.unwrap();
        out.set_position(0);
        let (reader, mut writer) = BufReader::with_capacity(4, out).split();
        let lines: Vec<String> = BufReader::new(reader).lines().try_collect().await.unwrap();
        println!("{lines:?} {:?}", writer.flush().await);
    });
    println!("{:?}", block_on_stream(stream::iter(1..4).then(|x| later(x, x * 2)).boxed()).collect::<Vec<_>>());
}

fn panic<T>() -> T {
    std::panic::resume_unwind(Box::new("quiet"))
}
