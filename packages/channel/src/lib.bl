//! A typed append-only log with one cursor per named reader. A crash between
//! handling a row and acknowledging it can deliver the same row again.
mod codec;
mod frame;
mod storage;

pub use codec::{Borrowed, Codec, Encode, Owned, RowType, row_type};
pub use storage::{Disk, Storage};
use frame::{invalid, parse, seal};
use std::io::{Error, ErrorKind, Result};
use std::marker::PhantomData;

pub struct Channel<T, S = Disk> {
    store: S,
    key: String,
    row: PhantomData<T>,
}

fn next(n: u64) -> Result<u64> {
    n.checked_add(1).ok_or_else(invalid)
}

fn schema_text(stored: &[u8]) -> Result<&str> {
    let (0, bytes) = parse(stored)?.ok_or_else(invalid)? else { return Err(invalid()) };
    let found = std::str::from_utf8(bytes).map_err(|_| invalid())?;
    Ok(found)
}

// Published keys form a permanent prefix. Probe exponentially then bisect.
fn last(store: &impl Storage, key: &str) -> Result<u64> {
    let mut low = 0;
    let mut high = 1u64;
    while store.exists(&row_key(key, high))? {
        low = high;
        if high == u64::MAX { return Ok(high); }
        high = high.saturating_mul(2);
    }
    while high - low > 1 {
        let mid = low + (high - low) / 2;
        if store.exists(&row_key(key, mid))? {
            low = mid;
        } else {
            high = mid;
        }
    }
    Ok(low)
}

fn row_key(key: &str, n: u64) -> String {
    format!("{key}-{n}")
}

impl<T: Codec, S: Storage> Channel<T, S> {
    pub fn open(store: S, name: &str) -> Result<Self> {
        let key = storage::name(name)?;
        let shape = T::shape();
        let schema = seal(0, shape.as_bytes())?;
        if store.get(&key)?.is_none() {
            store.publish(&key, None, &schema)?;
        }
        let stored = store.get(&key)?.ok_or_else(invalid)?;
        let found = schema_text(&stored)?;
        if shape != found {
            return Err(Error::new(ErrorKind::InvalidData, format!("{name} stores {found}, requested {shape}")));
        }
        Ok(Self { store, key, row: PhantomData })
    }

    fn key(&self, n: u64) -> String {
        row_key(&self.key, n)
    }

    pub fn last(&self) -> Result<u64> {
        last(&self.store, &self.key)
    }

    pub fn send<M, R: Encode<M, Row = T>>(&self, row: R) -> Result<u64> {
        let mut payload = Vec::new();
        row.write_row(&mut payload);
        let mut n = next(self.last()?)?;
        loop {
            if self.store.publish(&self.key(n), None, &seal(n, &payload)?)? {
                return Ok(n);
            }
            n = next(n)?;
        }
    }

    pub fn read(&self, number: u64) -> Result<Option<T>> {
        let Some(bytes) = self.store.get(&self.key(number))? else { return Ok(None) };
        let (n, mut payload) = parse(&bytes)?.ok_or_else(invalid)?;
        let row = T::decode(&mut payload).ok_or_else(invalid)?;
        if n != number || !payload.is_empty() {
            return Err(invalid());
        }
        Ok(Some(row))
    }

    pub fn reader(&self, name: &str) -> Result<Reader<'_, T, S>> {
        let key = format!("{}_{}", self.key, storage::name(name)?);
        Ok(Reader { channel: self, key })
    }
}

pub struct Reader<'a, T, S> {
    channel: &'a Channel<T, S>,
    key: String,
}

impl<T: Codec, S: Storage> Reader<'_, T, S> {
    /// Acknowledge exactly one delivery on callback success. Concurrent
    /// consumers may repeat it. A late completion cannot rewind the cursor.
    pub fn process(&self, handle: impl FnOnce(u64, T) -> Result<()>) -> Result<bool> {
        let store = &self.channel.store;
        let old = store.get(&self.key)?;
        let last = match &old {
            None => 0,
            Some(bytes) => {
                let (n, payload) = parse(bytes)?.ok_or_else(invalid)?;
                if !payload.is_empty() {
                    return Err(invalid());
                }
                n
            }
        };
        let n = next(last)?;
        let Some(row) = self.channel.read(n)? else { return Ok(false) };
        handle(n, row)?;
        store.publish(&self.key, old.as_deref(), &seal(n, &[])?)?;
        Ok(true)
    }
}

#[cfg(test)]
mod tests;

/// Read record zero without creating a missing channel.
pub fn channel_shape(store: &impl Storage, name: &str) -> Result<Option<String>> {
    shape_at(store, &storage::name(name)?)
}

fn shape_at(store: &impl Storage, key: &str) -> Result<Option<String>> {
    let Some(bytes) = store.get(key)? else { return Ok(None) };
    Ok(Some(schema_text(&bytes)?.to_string()))
}

pub struct ChannelInfo {
    pub name: String,
    pub shape: String,
    pub rows: u64,
}

impl Disk {
    pub fn channels(&self) -> Result<Vec<ChannelInfo>> {
        let mut entries = Vec::new();
        for (name, key) in self.schemas()? {
            let shape = shape_at(self, &key)?.ok_or_else(invalid)?;
            let rows = last(self, &key)?;
            entries.push(ChannelInfo { name, shape, rows });
        }
        Ok(entries)
    }
}
