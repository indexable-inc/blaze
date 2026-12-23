//! Snapshot and follow the same ordered table. Only the REPL selects a root.
pub use blaze_channel::{Channel, ChannelInfo, Codec, Disk, Storage, row_type};
use crate::query::{Checks, Error, Query, Source};
use core::cell::Cell;
use std::time::Duration;

/// Open beneath the working directory's .blaze/channels.
pub fn channel<T: Codec>(name: &str) -> Result<Channel<T>, Error> {
    Channel::open(disk(), name)
}

fn disk() -> Disk {
    Disk::new(".blaze/channels".into(), false)
}

pub fn channel_shape(name: &str) -> Result<Option<String>, Error> {
    blaze_channel::channel_shape(&disk(), name)
}

pub fn channels() -> Query<Channels> {
    Query::new(Channels(disk()))
}

pub struct Channels(Disk);

impl crate::ListingRow for ChannelInfo {
    fn measure(&self) -> String {
        self.rows.to_string()
    }
    fn label(&self, out: &mut dyn std::io::Write) -> Result<(), Error> {
        write!(out, "{}  {}", self.name, self.shape)
    }
}

impl Source for Channels {
    type Row = ChannelInfo;
    type Entry = ();
    type Size = ();
    fn size(_: &ChannelInfo) {}
    fn explain(&self) -> String {
        String::from("list channels")
    }
    fn scan(
        self,
        tests: &impl Checks<Self>,
        _: &Cell<Option<()>>,
        mut emit: impl FnMut(ChannelInfo) -> bool,
    ) -> Result<(), Error> {
        for row in self.0.channels()? {
            if tests.row(&row) && !emit(row) { break; }
        }
        Ok(())
    }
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

    #[test]
    fn query_channel_metadata() {
        use crate::Render;
        let path = std::path::PathBuf::from(format!("target/list-{}", std::process::id()));
        let root = || Disk::new(path.clone(), false);
        let list = || Query::new(Channels(root()));
        assert_eq!(list().count().unwrap(), 0);
        assert!(blaze_channel::channel_shape(&root(), "unknown").unwrap().is_none());
        let c = Channel::open(root(), "a_B-1").unwrap();
        c.send("a").unwrap();
        let rows = c.rows().run().unwrap();
        c.send(&rows[0]).unwrap();
        assert_eq!(rows[0], "a");
        c.reader("me").unwrap().process(|_, _| Ok(())).unwrap();
        let empty = Channel::<Build>::open(root(), "empty").unwrap();
        assert_eq!(empty.rows().count().unwrap(), 0);
        let error = Channel::<u64>::open(root(), "a_B-1").err().unwrap().to_string();
        assert!(error.contains("String") && error.contains("u64"));
        let entries = list().sort(.rows).run().unwrap();
        assert_eq!(entries.len(), 2);
        assert_eq!(entries[0].rows, 0);
        assert_eq!(row_type(&entries[0].shape).unwrap().ty, "Build");
        assert_eq!(entries[1].name, "a_B-1");
        let mut out = Vec::new();
        list().where(.rows > 0).render(&mut out).unwrap();
        assert_eq!(out, b"2  a_B-1  String\n1 rows");
        std::fs::remove_dir_all(path).unwrap();
    }

    #[test]
    fn recover_nested_row_types() {
        let path = std::path::PathBuf::from(format!("target/nested-{}", std::process::id()));
        let root = || Disk::new(path.clone(), false);
        let c = Channel::open(root(), "items").unwrap();
        let row = vec![Some((4u64, String::from("a"))), None];
        c.send(&row).unwrap();
        let shape = blaze_channel::channel_shape(&root(), "items").unwrap().unwrap();
        assert_eq!(row_type(&shape).unwrap().ty, "Vec<Option<(u64,String,)>>");
        assert_eq!(c.rows().run().unwrap(), vec![row]);
        let ty = row_type("(Build{target:String,failed:bool},Option<Build{target:String,failed:bool}>,)").unwrap();
        assert_eq!(ty.ty, "(Build,Option<Build>,)");
        assert_eq!(ty.declarations, ["struct Build{target:String,failed:bool}"]);
        std::fs::remove_dir_all(path).unwrap();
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
