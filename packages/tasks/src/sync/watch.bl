//! A versioned value. Each receiver remembers the last version it observed.
use super::{Arc, Publisher, Shared};

struct Version<T> {
    number: u64,
    value: T,
}

pub struct Sender<T>(Arc<Publisher<Version<T>>>);
pub struct Receiver<T> {
    shared: Arc<Shared<Version<T>>>,
    seen: u64,
}

pub fn channel<T>(value: T) -> (Sender<T>, Receiver<T>) {
    let shared = Shared::new(Version { number: 0, value });
    (Sender(Arc::new(Publisher(shared.clone()))), Receiver { shared, seen: 0 })
}

impl<T> Clone for Receiver<T> {
    fn clone(&self) -> Self {
        Self { shared: self.shared.clone(), seen: self.seen }
    }
}

impl<T> Sender<T> {
    pub fn subscribe(&self) -> Receiver<T> {
        let shared = self.0.0.clone();
        let seen = shared.lock().data.number;
        Receiver { shared, seen }
    }

    /// The callback holds the channel lock and must not reenter this channel.
    pub fn send_modify(&self, modify: impl FnOnce(&mut T)) {
        let mut state = self.0.0.lock();
        modify(&mut state.data.value);
        state.data.number = state.data.number.wrapping_add(1);
        self.0.0.notify(state);
    }

    pub fn send_replace(&self, mut value: T) -> T {
        self.send_modify(|current| core::mem::swap(current, &mut value));
        value
    }
}

#[derive(Debug)]
pub struct Closed;

impl core::fmt::Display for Closed {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("watch closed")
    }
}

impl core::error::Error for Closed {}

impl<T> Receiver<T> {
    pub async fn changed(&mut self) -> Result<(), Closed> {
        self.shared.wait(|version, closed| {
            if version.number != self.seen {
                self.seen = version.number;
                Some(Ok(()))
            } else {
                closed.then_some(Err(Closed))
            }
        }).await
    }

    pub fn borrow_and_update(&mut self) -> Arc<T> where T: Clone {
        let state = self.shared.lock();
        self.seen = state.data.number;
        Arc::new(state.data.value.clone())
    }

    pub async fn wait_for(&mut self, mut matches: impl FnMut(&T) -> bool) -> Result<Arc<T>, Closed>
    where T: Clone {
        loop {
            let value = self.borrow_and_update();
            if matches(&value) {
                return Ok(value);
            }
            self.changed().await?;
        }
    }
}
