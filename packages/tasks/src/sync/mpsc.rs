//! Bounded queue. Reserving space before a read bounds the combined queue
//! and in-flight payload count. Dropping a reservation returns capacity.
use super::{Arc, Publisher, Shared};
use std::collections::VecDeque;

pub mod error {
    #[derive(Debug, PartialEq, Eq)]
    pub enum TrySendError<T> {
        Full(T),
        Closed(T),
    }
}
use error::TrySendError;

struct Queue<T> {
    items: VecDeque<T>,
    free: usize,
    receiving: bool,
}

pub struct Sender<T>(Arc<Publisher<Queue<T>>>);
pub struct Receiver<T>(Arc<Shared<Queue<T>>>);
pub struct Permit<'a, T>(Option<&'a Sender<T>>);

#[derive(Debug)]
pub struct Closed;

/// A queue with no capacity starts closed.
pub fn channel<T>(capacity: usize) -> (Sender<T>, Receiver<T>) {
    let shared = Shared::new(Queue { items: VecDeque::new(), free: capacity, receiving: capacity != 0 });
    (Sender(Arc::new(Publisher(shared.clone()))), Receiver(shared))
}

impl<T> Clone for Sender<T> {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

impl<T> Sender<T> {
    pub fn try_send(&self, value: T) -> Result<(), TrySendError<T>> {
        let mut state = self.0.0.lock();
        if !state.data.receiving {
            return Err(TrySendError::Closed(value));
        }
        if state.data.free == 0 {
            return Err(TrySendError::Full(value));
        }
        state.data.free -= 1;
        state.data.items.push_back(value);
        self.0.0.notify(state);
        Ok(())
    }

    pub fn blocking_send(&self, value: T) -> Result<(), T> {
        let shared = &self.0.0;
        let mut state = shared.lock();
        while state.data.free == 0 && state.data.receiving {
            state = shared.ready.wait(state).unwrap_or_else(|e| e.into_inner());
        }
        if !state.data.receiving {
            return Err(value);
        }
        state.data.free -= 1;
        state.data.items.push_back(value);
        shared.notify(state);
        Ok(())
    }

    pub async fn reserve(&self) -> Result<Permit<'_, T>, Closed> {
        self.0.0.wait(|queue, _| {
            if !queue.receiving {
                return Some(Err(Closed));
            }
            queue.free = queue.free.checked_sub(1)?;
            Some(Ok(Permit(Some(self))))
        }).await
    }
}

impl<T> Permit<'_, T> {
    pub fn send(mut self, value: T) {
        if let Some(sender) = self.0.take() {
            let mut state = sender.0.0.lock();
            if state.data.receiving {
                state.data.items.push_back(value);
                sender.0.0.notify(state);
            }
        }
    }
}

impl<T> Drop for Permit<'_, T> {
    fn drop(&mut self) {
        if let Some(sender) = self.0.take() {
            let mut state = sender.0.0.lock();
            state.data.free += 1;
            sender.0.0.notify(state);
        }
    }
}

impl<T> Receiver<T> {
    pub async fn recv(&mut self) -> Option<T> {
        let item = self.0.wait(|queue, closed| {
            if let Some(item) = queue.items.pop_front() {
                queue.free += 1;
                Some(Some(item))
            } else {
                (closed || !queue.receiving).then_some(None)
            }
        }).await;
        if item.is_some() {
            self.0.notify(self.0.lock());
        }
        item
    }
}

impl<T> Drop for Receiver<T> {
    fn drop(&mut self) {
        let mut state = self.0.lock();
        state.data.receiving = false;
        let abandoned = core::mem::take(&mut state.data.items);
        self.0.notify(state);
        drop(abandoned);
    }
}
