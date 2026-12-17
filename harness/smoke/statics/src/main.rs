use std::collections::BTreeMap;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::{LazyLock, Mutex, MutexGuard, OnceLock};
use std::thread;

static HITS: AtomicUsize = AtomicUsize::new(0);
static TOTAL: AtomicU64 = AtomicU64::new(0);
static EVENTS: Mutex<Vec<u32>> = Mutex::new(Vec::new());
static CONFIG: OnceLock<String> = OnceLock::new();
static TABLE: LazyLock<BTreeMap<u32, &'static str>> =
    LazyLock::new(|| BTreeMap::from([(1, "one"), (2, "two"), (3, "three")]));

fn events() -> Result<MutexGuard<'static, Vec<u32>>, String> {
    EVENTS.lock().map_err(|err| format!("events mutex poisoned: {err}"))
}

fn record(n: u32) -> Result<(), String> {
    HITS.fetch_add(1, Ordering::SeqCst);
    TOTAL.fetch_add(u64::from(n), Ordering::SeqCst);
    events()?.push(n);
    Ok(())
}

fn config() -> &'static str {
    CONFIG.get_or_init(|| format!("config-{}", TABLE.len()))
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let handles: Vec<_> = (1..=8)
        .map(|n| thread::spawn(move || record(n).map(|()| config().len())))
        .collect();
    let mut lens = Vec::new();
    for handle in handles {
        lens.push(handle.join().map_err(|err| format!("thread panicked: {err:?}"))??);
    }
    let mut events = events()?.clone();
    events.sort();
    println!("hits {}", HITS.load(Ordering::SeqCst));
    println!("total {}", TOTAL.load(Ordering::SeqCst));
    println!("events {events:?}");
    println!("config {} {lens:?}", config());
    println!("table {:?}", *TABLE);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn records() -> Result<(), String> {
        let before = HITS.load(Ordering::SeqCst);
        record(3)?;
        assert!(HITS.load(Ordering::SeqCst) > before);
        assert!(events()?.contains(&3));
        Ok(())
    }

    #[test]
    fn lazy() {
        assert_eq!(config(), "config-3");
        assert_eq!(TABLE.get(&2).copied(), Some("two"));
    }
}
