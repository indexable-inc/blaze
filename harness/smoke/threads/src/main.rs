use std::sync::mpsc;
use std::thread;

fn join<T>(handle: thread::JoinHandle<T>) -> Result<T, String> {
    handle.join().map_err(|err| format!("thread panicked: {err:?}"))
}

fn sum_in_threads(n: u64, threads: u64) -> Result<u64, String> {
    let handles: Vec<_> = (0..threads)
        .map(|t| thread::spawn(move || (0..n).filter(|i| i % threads == t).sum::<u64>()))
        .collect();
    handles.into_iter().map(join).sum()
}

fn doubled(mut data: Vec<u32>) -> Vec<u32> {
    thread::scope(|s| {
        for x in data.iter_mut() {
            s.spawn(move || *x *= 2);
        }
    });
    data
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    println!("sum {}", sum_in_threads(10_000, 8)?);

    let named = thread::Builder::new()
        .name("worker".into())
        .spawn(|| thread::current().name().map(str::to_owned))?;
    println!("name {}", join(named)?.ok_or("worker has no name")?);

    let (tx, rx) = mpsc::channel();
    let mut senders = Vec::new();
    for i in 0..4u32 {
        let tx = tx.clone();
        senders.push(thread::spawn(move || tx.send(i * 10)));
    }
    drop(tx);
    let mut got: Vec<u32> = rx.iter().collect();
    for sender in senders {
        join(sender)??;
    }
    got.sort();
    println!("channel {got:?}");

    println!("scoped {:?}", doubled(vec![1, 2, 3, 4]));
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sums() -> Result<(), String> {
        assert_eq!(sum_in_threads(100, 3)?, 4950);
        Ok(())
    }

    #[test]
    fn scoped() {
        assert_eq!(doubled(vec![5, 6]), vec![10, 12]);
    }
}
