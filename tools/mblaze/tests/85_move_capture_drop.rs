// A returned iterator owns its closure captures. The defining function must
// neither drop them on return nor leave them behind when the iterator ends.
use core::cell::Cell;

struct Tracker<'a> {
    drops: &'a Cell<u32>,
    last: u32,
}

impl Drop for Tracker<'_> {
    fn drop(&mut self) {
        assert_eq!(self.drops.get(), 0u32);
        self.drops.set(self.drops.get() + 1);
    }
}

impl Tracker<'_> {
    fn changed(&mut self, value: u32) -> bool {
        assert_eq!(self.drops.get(), 0u32);
        let fresh = self.last != value;
        self.last = value;
        fresh
    }
}

fn distinct<'a>(items: &'a [u32], drops: &'a Cell<u32>) -> impl Iterator<Item = u32> + 'a {
    let mut seen = Some(Tracker { drops, last: 0 });
    items.iter().enumerate().filter_map(move |(_, &value)| {
        let fresh = match &mut seen {
            Some(state) => state.changed(value),
            None => false,
        };
        fresh.then_some(value)
    })
}

fn consume(stop_early: bool) {
    let drops = Cell::new(0u32);
    let items = [1u32, 1, 2, 2, 3];
    let mut total = 0u32;
    for value in distinct(&items, &drops) {
        assert_eq!(drops.get(), 0u32);
        total += value;
        if stop_early {
            break;
        }
    }
    assert_eq!(drops.get(), 1u32);
    assert_eq!(total, if stop_early { 1u32 } else { 6u32 });
}

// A continue keeps the iterator alive. A return must clean it up even
// though control never reaches the statement after the loop.
fn second(drops: &Cell<u32>) -> u32 {
    let items = [1u32, 2, 3];
    for value in distinct(&items, drops) {
        if value == 1 {
            continue;
        }
        return value;
    }
    0
}

fn temporaries() {
    let items = [1u32, 1, 2];
    let exhausted = Cell::new(0u32);
    assert_eq!(distinct(&items, &exhausted).count(), 2usize);
    assert_eq!(exhausted.get(), 1u32);

    let partial = Cell::new(0u32);
    assert_eq!(distinct(&items, &partial).next(), Some(1u32));
    assert_eq!(partial.get(), 1u32);

    // The same next() on a named iterator borrows its state.
    let borrowed = Cell::new(0u32);
    {
        let mut iter = distinct(&items, &borrowed);
        assert_eq!(iter.next(), Some(1u32));
        assert_eq!(borrowed.get(), 0u32);
        assert_eq!(iter.next(), Some(2u32));
    }
    assert_eq!(borrowed.get(), 1u32);
}

// A closure borrows the iterator through a const pointer. Both queries
// leave the captured state alive for a subsequent consuming walk.
fn shared_queries() {
    let items = [1u32, 2, 3];
    let drops = Cell::new(0u32);
    let mut state = Tracker { drops: &drops, last: 0 };
    let iter = items.iter().copied().map(move |value| {
        assert!(state.changed(value));
        value
    });
    let query = || iter.len() == 3 && iter.size_hint().0 == 3;
    assert!(query());
    assert!(query());
    assert_eq!(drops.get(), 0u32);
    assert_eq!(iter.count(), 3usize);
    assert_eq!(drops.get(), 1u32);
}

fn direct() {
    let drops = Cell::new(0u32);
    // The source's scope outlives the closure. Only the closure can drop
    // this tracker before the final assertion, even after repeated calls.
    let mut state = Some(Tracker { drops: &drops, last: 0 });
    {
        let mut changed = move |value: u32| match &mut state {
            Some(tracker) => tracker.changed(value),
            None => false,
        };
        assert!(changed(3));
        assert!(!changed(3));
        assert_eq!(drops.get(), 0u32);
    }
    assert_eq!(drops.get(), 1u32);
}

// The success type of an early Err is known only after resolving the
// closure inside the tuple returned by the successful path.
fn checked_callback(value: u32) -> Result<(impl FnOnce() -> u32, u32), u32> {
    if value == 0 {
        return Err(17u32);
    }
    Ok((move || value + 1, value))
}

fn opaque_result() {
    assert_eq!(checked_callback(0).err(), Some(17u32));
    let (callback, n) = checked_callback(41).unwrap();
    assert_eq!(n, 41u32);
    assert_eq!(callback(), 42u32);
}

fn report(callback: &mut Option<impl FnMut(usize) -> usize>) -> usize {
    let Some(callback) = callback.as_mut() else { return 0 };
    callback(41)
}

fn increment(n: usize) -> usize { n + 1 }

fn borrowed_callback() {
    let mut pointer: Option<fn(usize) -> usize> = Some(increment);
    assert_eq!(report(&mut pointer), 42usize);
    let mut total = 0usize;
    let mut closure = Some(|n: usize| { total += n; total });
    assert_eq!(report(&mut closure), 41usize);
    assert_eq!(report(&mut closure), 82usize);
}

fn once(take: bool) {
    let first = Cell::new(0u32);
    let second = Cell::new(0u32);
    let value = Tracker { drops: &first, last: 0 };
    let mut other = Tracker { drops: &second, last: 0 };
    let callback = move || {
        assert!(other.changed(1));
        if take {
            drop(value);
        }
    };
    callback();
    assert_eq!(first.get(), 1u32);
    assert_eq!(second.get(), 1u32);
}

fn transfer() {
    let drops = Cell::new(0u32);
    let value = Tracker { drops: &drops, last: 0 };
    let callback = move || value;
    let returned = callback();
    assert_eq!(drops.get(), 0u32);
    drop(returned);
    assert_eq!(drops.get(), 1u32);
}

fn nested() {
    let drops = Cell::new(0u32);
    {
        let value = Tracker { drops: &drops, last: 0 };
        let inner = move || drop(value);
        let outer = move || inner();
        outer();
    }
    assert_eq!(drops.get(), 1u32);
}

fn try_call(drops: &Cell<u32>, arg: Option<u32>) -> Option<u32> {
    let value = Tracker { drops, last: 0 };
    let callback = move |n: u32| {
        drop(value);
        n
    };
    Some(callback(arg?))
}

struct Batch<'a> {
    items: [Tracker<'a>; 1],
}

impl Drop for Batch<'_> {
    fn drop(&mut self) {
        assert_eq!(self.items[0].last, 42);
    }
}

fn borrowed_array_field() {
    let drops = Cell::new(0u32);
    {
        let mut batch = Batch { items: [Tracker { drops: &drops, last: 0 }] };
        for (item, value) in batch.items.iter_mut().zip([42u32]) {
            item.last = value;
        }
        assert_eq!(drops.get(), 0);
    }
    assert_eq!(drops.get(), 1);
}

fn main() {
    // Dropping a string emits a call to the C allocator in this scope.
    let free = String::from("owned");
    assert_eq!(free.len(), 5);
    borrowed_array_field();
    let skipped = Cell::new(0u32);
    assert_eq!(try_call(&skipped, None), None);
    assert_eq!(skipped.get(), 1u32);
    nested();
    once(true);
    once(false);
    transfer();
    borrowed_callback();
    opaque_result();
    consume(false);
    consume(true);
    let drops = Cell::new(0u32);
    assert_eq!(second(&drops), 2u32);
    assert_eq!(drops.get(), 1u32);
    temporaries();
    shared_queries();
    direct();
}
