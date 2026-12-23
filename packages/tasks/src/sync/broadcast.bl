//! One bounded history, one cursor per subscriber. A slow receiver learns the
//! exact skipped count before it resumes at the oldest retained entry.
use super::{Arc, Publisher, Shared};
use std::collections::VecDeque;

pub mod error {
    #[derive(Debug, PartialEq, Eq)]
    pub enum RecvError {
        Closed,
        Lagged(u64),
    }

    #[derive(Debug, PartialEq, Eq)]
    pub enum TryRecvError {
        Empty,
        Closed,
        Lagged(u64),
    }
}
use error::{RecvError, TryRecvError};

struct Entry<T> {
    value: Arc<T>,
    readers: usize,
}

struct History<T> {
    entries: VecDeque<Entry<T>>,
    limit: usize,
    readers: usize,
    tail: u64,
}

pub struct Sender<T>(Arc<Publisher<History<T>>>);
pub struct Receiver<T> {
    shared: Arc<Shared<History<T>>>,
    next: u64,
}

/// Zero capacity retains no entries and reports every send as lag.
pub fn channel<T>(limit: usize) -> (Sender<T>, Receiver<T>) {
    let shared = Shared::new(History { entries: VecDeque::new(), limit, readers: 1, tail: 0 });
    (Sender(Arc::new(Publisher(shared.clone()))), Receiver { shared, next: 0 })
}

impl<T> Clone for Sender<T> {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

impl<T> Sender<T> {
    pub fn subscribe(&self) -> Receiver<T> {
        let shared = self.0.0.clone();
        let mut state = shared.lock();
        state.data.readers += 1;
        let next = state.data.tail;
        drop(state);
        Receiver { shared, next }
    }

    pub fn send(&self, value: T) -> Result<usize, T> {
        let mut state = self.0.0.lock();
        let history = &mut state.data;
        let readers = history.readers;
        if readers == 0 {
            return Err(value);
        }
        history.tail = history.tail.wrapping_add(1);
        history.entries.push_back(Entry { value: Arc::new(value), readers });
        let evicted = if history.entries.len() > history.limit { history.entries.pop_front() } else { None };
        self.0.0.notify(state);
        drop(evicted);
        Ok(readers)
    }
}

impl<T> History<T> {
    fn read(&mut self, next: &mut u64, closed: bool) -> Option<Result<Arc<T>, RecvError>> {
        let unread = self.tail.wrapping_sub(*next);
        if unread == 0 {
            return closed.then_some(Err(RecvError::Closed));
        }
        let retained = self.entries.len() as u64;
        if unread > retained {
            *next = self.tail.wrapping_sub(retained);
            return Some(Err(RecvError::Lagged(unread - retained)));
        }
        let entry = self.entries.get_mut((retained - unread) as usize)?;
        let value = entry.value.clone();
        entry.readers -= 1;
        *next = next.wrapping_add(1);
        if entry.readers == 0 {
            self.entries.pop_front();
        }
        Some(Ok(value))
    }
}

impl<T: Clone> Receiver<T> {
    pub async fn recv(&mut self) -> Result<T, RecvError> {
        let result = self.shared.wait(|history, closed| history.read(&mut self.next, closed)).await;
        result.map(|value| (*value).clone())
    }

    pub fn try_recv(&mut self) -> Result<T, TryRecvError> {
        let mut state = self.shared.lock();
        let closed = state.closed;
        let result = state.data.read(&mut self.next, closed);
        drop(state);
        match result {
            None => Err(TryRecvError::Empty),
            Some(Err(RecvError::Closed)) => Err(TryRecvError::Closed),
            Some(Err(RecvError::Lagged(n))) => Err(TryRecvError::Lagged(n)),
            Some(Ok(value)) => Ok((*value).clone()),
        }
    }
}

impl<T> Drop for Receiver<T> {
    fn drop(&mut self) {
        let mut state = self.shared.lock();
        let history = &mut state.data;
        history.readers -= 1;
        let unread = history.tail.wrapping_sub(self.next).min(history.entries.len() as u64);
        for entry in history.entries.iter_mut().rev().take(unread as usize) {
            entry.readers -= 1;
        }
        let released = history.entries.iter().take_while(|entry| entry.readers == 0).count();
        let removed: Vec<_> = history.entries.drain(..released).collect();
        drop(state);
        drop(removed);
    }
}
