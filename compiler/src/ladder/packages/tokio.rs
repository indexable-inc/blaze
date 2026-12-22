//! tokio = { version = "=1.47.1", default-features = false, features = ["rt", "rt-multi-thread", "sync", "time"] }
use std::{sync::Arc, time::Duration};
use tokio::{sync::{Mutex, Notify, broadcast, mpsc, oneshot}, task::JoinSet, time};

struct Loud(&'static str);
impl Drop for Loud {
    fn drop(&mut self) {
        println!("drop {}", self.0);
    }
}

async fn work() {
    let (tx, mut rx) = mpsc::channel::<u32>(2);
    let sender = tokio::spawn(async move {
        for i in 0..5 {
            tx.send(i).await.unwrap();
        }
        "sent"
    });
    let mut sum = 0;
    while let Some(x) = rx.recv().await {
        sum += x;
    }
    println!("{sum} {:?}", sender.await);

    let (reply, answer) = oneshot::channel();
    tokio::spawn(async move {
        time::sleep(Duration::from_millis(2)).await;
        let _ = reply.send(String::from("late"));
    });
    println!("{:?}", answer.await);
    let never = time::timeout(Duration::from_millis(2), async {
        let _g = Loud("timed out");
        std::future::pending::<()>().await
    });
    println!("{:?}", never.await);

    let total = Arc::new(Mutex::new(0));
    let mut set = JoinSet::new();
    for i in 1..=50 {
        let total = total.clone();
        set.spawn(async move {
            *total.lock().await += i;
            i % 5
        });
    }
    let mut rest = 0;
    while let Some(r) = set.join_next().await {
        rest += r.unwrap();
    }
    println!("{} {rest}", total.lock().await);

    let bell = Arc::new(Notify::new());
    let heard = tokio::spawn({
        let bell = bell.clone();
        async move { bell.notified().await }
    });
    bell.notify_one();
    println!("{:?}", heard.await);
    let (all, mut a) = broadcast::channel(4);
    let mut b = all.subscribe();
    all.send(9).unwrap();
    println!("{:?} {:?}", a.recv().await, b.recv().await);
    let gone = tokio::spawn(async {
        let _g = Loud("aborted");
        std::future::pending::<()>().await
    });
    tokio::task::yield_now().await;
    gone.abort();
    println!("{}", gone.await.unwrap_err().is_cancelled());
}

fn main() {
    tokio::runtime::Builder::new_current_thread().enable_time().build().unwrap().block_on(work());
    let many = tokio::runtime::Builder::new_multi_thread().worker_threads(3).enable_time().build().unwrap();
    println!("{}", many.block_on(async { tokio::spawn(async { tokio::task::spawn_blocking(|| 41).await.unwrap() + 1 }).await.unwrap() }));
}
