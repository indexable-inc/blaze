use core::ops::{Deref, DerefMut};

struct Counter {
    value: i64,
}

impl Counter {
    fn get(&self) -> i64 {
        self.value
    }

    fn tick(&mut self) -> i64 {
        self.value += 1;
        self.value
    }
}

struct Guard {
    shared: Counter,
    mutable: Counter,
}

impl Deref for Guard {
    type Target = Counter;

    fn deref(&self) -> &Counter {
        &self.shared
    }
}

impl DerefMut for Guard {
    fn deref_mut(&mut self) -> &mut Counter {
        &mut self.mutable
    }
}

fn guard() -> Guard {
    Guard { shared: Counter { value: 10 }, mutable: Counter { value: 20 } }
}

struct Borrowed<T>(T);

impl<T> Deref for Borrowed<T> {
    type Target = T;

    fn deref(&self) -> &T {
        &self.0
    }
}

impl<T> DerefMut for Borrowed<T> {
    fn deref_mut(&mut self) -> &mut T {
        &mut self.0
    }
}

struct Factory {
    ready: bool,
}

impl Factory {
    fn lock(&self) -> Guard {
        if self.ready { guard() } else { Guard { shared: Counter { value: 30 }, mutable: Counter { value: 40 } } }
    }
}

fn main() {
    let mut counter = Counter { value: 0 };
    let mut wrapped = Borrowed(&mut counter);
    assert_eq!(wrapped.tick(), 1);
    let factory = Factory { ready: true };
    let mut named = guard();
    let first = named.tick();
    let borrowed = &mut named;
    let second = borrowed.tick();
    let shared = named.get();
    let chained = factory.lock().tick();
    let field = guard().mutable.tick();
    let block = { guard() }.tick();
    let indexed = [guard(), guard()][0].tick();
    println!("{} {} {} {} {} {} {}", first, second, shared, chained, field, block, indexed);
}
