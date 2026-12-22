//! async-executor = "=1.13.3"
//! async-channel = "=2.5.0"
//! async-lock = "=3.4.1"
//! crossbeam-utils = "=0.8.23"
//! futures-lite = "=2.6.1"
use async_executor::{Executor, LocalExecutor, Task};
use futures_lite::{StreamExt, future, stream};
use std::{cell::RefCell, rc::Rc, sync::Arc};

struct Loud(&'static str);
impl Drop for Loud {
    fn drop(&mut self) {
        println!("drop {}", self.0);
    }
}

async fn squares(n: u32, out: async_channel::Sender<u32>) -> Result<u32, async_channel::SendError<u32>> {
    let _g = Loud("squares");
    for i in 0..n {
        out.send(i * i).await?;
        future::yield_now().await;
    }
    Ok(n)
}

fn main() {
    let ex = LocalExecutor::new();
    let (tx, rx) = async_channel::bounded(2);
    let sent = ex.spawn(squares(6, tx));
    let sum = future::block_on(ex.run(async {
        let mut rx = std::pin::pin!(rx);
        let mut sum = 0;
        while let Some(x) = rx.next().await {
            sum += x;
        }
        sum
    }));
    println!("{sum} {:?}", future::block_on(ex.run(sent)));

    let log = Rc::new(RefCell::new(Vec::new()));
    let tasks: Vec<Task<usize>> = (0..3)
        .map(|id| {
            let log = log.clone();
            ex.spawn(async move {
                for step in 0..2 {
                    log.borrow_mut().push((id, step));
                    future::yield_now().await;
                }
                id * 10
            })
        })
        .collect();
    let all = future::block_on(ex.run(async {
        let mut all = Vec::new();
        for t in tasks {
            all.push(t.await);
        }
        all
    }));
    println!("{all:?} {:?}", log.borrow());

    // A task that is canceled drops what it holds, and one that loses a race does too.
    let waits = ex.spawn(async {
        let _g = Loud("canceled");
        future::pending::<()>().await
    });
    ex.try_tick();
    println!("{:?}", future::block_on(ex.run(waits.cancel())));
    let first = future::block_on(future::or(
        async {
            let _g = Loud("loser");
            future::pending::<u8>().await
        },
        async {
            future::yield_now().await;
            7
        },
    ));
    println!("{first}");

    let shared = Arc::new(Executor::new());
    let total = Arc::new(async_lock::Mutex::new(0u64));
    let (stop, done) = async_channel::bounded::<()>(1);
    std::thread::scope(|s| {
        for _ in 0..3 {
            let (ex, done) = (shared.clone(), done.clone());
            s.spawn(move || future::block_on(ex.run(done.recv())).is_err());
        }
        future::block_on(async {
            let mut tasks = Vec::new();
            for i in 1..=100u64 {
                let total = total.clone();
                tasks.push(shared.spawn(async move {
                    let mut held = total.lock().await;
                    future::yield_now().await;
                    *held += i;
                }));
            }
            for t in tasks {
                t.await;
            }
            drop(stop);
        });
    });
    println!("{}", future::block_on(total.lock()));
    let words = stream::iter(["a", "bb", "ccc"]).filter(|w| w.len() != 2).map(str::len).collect::<Vec<_>>();
    println!("{:?}", future::block_on(words));
}
