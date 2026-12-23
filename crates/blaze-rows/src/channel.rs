//! Snapshot and follow the same ordered table. Only the REPL selects a root.
pub use blaze_channel::{Channel, Codec, Disk, Storage};
use crate::query::{Checks, Error, Query, Source};
use core::cell::Cell;
use std::time::Duration;

/// Open beneath the working directory's .blaze/channels.
pub fn channel<T: Codec>(name: &str) -> Result<Channel<T>, Error> {
    Channel::open(Disk::new(".blaze/channels".into(), false), name)
}

pub trait ChannelQuery<T, S> {
    fn rows(&self) -> Query<Stream<'_, T, S>>;
    fn watch(&self) -> Query<Stream<'_, T, S>>;
}

impl<T: Codec, S: Storage> ChannelQuery<T, S> for Channel<T, S> {
    fn rows(&self) -> Query<Stream<'_, T, S>> {
        Query::new(Stream { channel: self, follow: false })
    }
    fn watch(&self) -> Query<Stream<'_, T, S>> {
        Query::new(Stream { channel: self, follow: true })
    }
}

pub struct Stream<'a, T, S> {
    channel: &'a Channel<T, S>,
    follow: bool,
}

fn wait(ms: &mut u64) {
    std::thread::sleep(Duration::from_millis(*ms));
    *ms = (*ms * 2).min(250);
}

impl<T: Codec, S: Storage> Source for Stream<'_, T, S> {
    type Row = T;
    type Entry = ();
    type Size = ();
    fn size(_: &T) {}
    fn explain(&self) -> String {
        String::from(if self.follow { "watch channel" } else { "scan channel" })
    }
    fn scan(
        self,
        tests: &impl Checks<Self>,
        _: &Cell<Option<()>>,
        mut emit: impl FnMut(T) -> bool,
    ) -> Result<(), Error> {
        let end = if self.follow { u64::MAX } else { self.channel.last()? };
        for n in 1..=end {
            let mut ms = 1;
            let row = loop {
                if let Some(row) = self.channel.read(n)? {
                    break row;
                }
                if !self.follow {
                    return Err(std::io::ErrorKind::InvalidData.into());
                }
                wait(&mut ms);
            };
            if tests.row(&row) && !emit(row) {
                break;
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Build {
        target: String,
        failed: bool,
    }

    impl Codec for Build {
        fn shape() -> String {
            String::from("Build{target:String,failed:bool}")
        }
        fn encode(&self, out: &mut Vec<u8>) {
            self.target.encode(out);
            self.failed.encode(out);
        }
        fn decode(input: &mut &[u8]) -> Option<Self> {
            Some(Self { target: String::decode(input)?, failed: bool::decode(input)? })
        }
    }

    // Make the first poll miss even though a row is ready on the next poll.
    struct Delayed<'a>(Disk, &'a Cell<bool>);
    impl Storage for Delayed<'_> {
        fn get(&self, key: &str) -> Result<Option<Vec<u8>>, Error> {
            if self.1.replace(false) { return Ok(None); }
            self.0.get(key)
        }
        fn publish(&self, key: &str, old: Option<&[u8]>, bytes: &[u8]) -> Result<bool, Error> {
            self.0.publish(key, old, bytes)
        }
    }

    #[test]
    fn snapshot_stops_and_watch_follows() {
        let path = std::path::PathBuf::from(format!("target/watch-{}", std::process::id()));
        std::fs::create_dir(&path).unwrap();
        let c = Channel::open(Disk::new(path.clone(), false), "builds").unwrap();
        let send = |failed| {
            let row = Build { target: String::from("server"), failed };
            c.send(&row).unwrap();
            assert_eq!(row.target, "server");
        };
        send(false);
        send(true);
        let mut count = 0;
        c.rows().where(.failed).drive(|_| {
            count += 1;
            send(true);
            true
        }).unwrap();
        assert_eq!(count, 1);
        c.watch().where(.failed).take(3).drive(|row| {
            assert_eq!(row.target, "server");
            count += 1;
            if count == 3 {
                send(true);
            }
            true
        }).unwrap();
        assert_eq!(count, 4);
        assert_eq!(c.rows().where(.failed).take(1).run().unwrap().len(), 1);
        let miss = Cell::new(false);
        let delayed = Delayed(Disk::new(path.clone(), false), &miss);
        let d = Channel::<Build, _>::open(delayed, "builds").unwrap();
        miss.set(true);
        assert_eq!(d.watch().take(1).count().unwrap(), 1);
        std::fs::remove_dir_all(path).unwrap();
    }
}
