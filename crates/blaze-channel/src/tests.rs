use super::*;

#[test]
fn reopen_and_resume() {
    let path = std::path::PathBuf::from(format!("target/channel-{}", std::process::id()));
    std::fs::create_dir(&path).unwrap();
    let open = || Channel::<(String, bool)>::open(Disk::new(path.clone(), true), "builds").unwrap();
    let c = open();
    let n = c.send(("server".to_string(), true)).unwrap();
    assert_eq!(open().read(n).unwrap(), Some(("server".to_string(), true)));
    let reader = c.reader("me").unwrap();
    assert!(reader.process(|_, _| Err(invalid())).is_err());
    assert!(open().reader("me").unwrap().process(|i, _| {
        assert_eq!(i, 1);
        Ok(())
    }).unwrap());
    assert!(!reader.process(|_, _| panic!()).unwrap());
    assert!(c.reader("ME").unwrap().process(|_, _| Ok(())).unwrap());
    let error = Channel::<u32>::open(Disk::new(path.clone(), false), "builds").err().unwrap();
    assert!(error.to_string().contains("String") && error.to_string().contains("u32"));
    let disk = Disk::new(path.clone(), false);
    Channel::<u64>::open(Disk::new(path.clone(), false), "empty").unwrap();
    let entries = disk.channels().unwrap();
    assert_eq!(entries.len(), 2);
    assert_eq!(entries[0].name, "builds");
    assert_eq!(entries[0].rows, 1);
    assert_eq!(entries[1].shape, "u64");
    assert_eq!(entries[1].rows, 0);
    std::fs::remove_dir_all(path).unwrap();
}

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;

#[derive(Default)]
struct Sim {
    files: RefCell<BTreeMap<String, Vec<u8>>>,
    // Interrupt after writing this many bytes, or one step later after rename.
    crash: Cell<Option<usize>>,
    before_publish: Cell<Option<fn(&Sim)>>,
}

impl Storage for &Sim {
    fn get(&self, key: &str) -> Result<Option<Vec<u8>>> {
        Ok(self.files.borrow().get(key).cloned())
    }

    fn publish(&self, key: &str, old: Option<&[u8]>, bytes: &[u8]) -> Result<bool> {
        if let Some(step) = self.before_publish.take() {
            step(self);
        }
        if self.get(key)?.as_deref() != old {
            return Ok(false);
        }
        let cut = self.crash.take();
        if let Some(n) = cut {
            if n <= bytes.len() {
                assert_eq!(parse(&bytes[..n])?.is_none(), n < bytes.len());
                return Err(invalid());
            }
        }
        self.files.borrow_mut().insert(key.to_string(), bytes.to_vec());
        if cut.is_some() {
            return Err(invalid());
        }
        Ok(true)
    }
}

fn table(s: &Sim) -> Channel<u8, &Sim> {
    Channel::open(s, "events").unwrap()
}

#[test]
fn crash_at_each_write_boundary() {
    // 0 schema, 1 second send, 2 cursor. Reads and lock operations leave
    // publication unchanged. A crash after rename can lose the reply.
    for op in 0..3 {
        let len = [18, 17, 16][op];
        for cut in 0..=len+1 {
            let s = Sim::default();
            if op == 0 {
                s.crash.set(Some(cut));
                assert!(Channel::<u8, _>::open(&s, "events").is_err());
            }
            let c = table(&s);
            assert_eq!(c.send(11).unwrap(), 1);
            if op == 1 {
                s.crash.set(Some(cut));
                assert!(c.send(22).is_err());
                assert_eq!(table(&s).read(2).unwrap(), if cut > len { Some(22) } else { None });
            }
            if op == 2 {
                s.crash.set(Some(cut));
                assert!(c.reader("a").unwrap().process(|_, _| Ok(())).is_err());
                let replay = table(&s).reader("a").unwrap().process(|_, _| Ok(())).unwrap();
                assert_eq!(replay, cut <= len);
            }
            let reopened = table(&s);
            assert_eq!(reopened.read(1).unwrap(), Some(11));
            let n = reopened.send(33).unwrap();
            assert_eq!(n, if op == 1 && cut > len { 3 } else { 2 });
            assert_eq!(reopened.read(n).unwrap(), Some(33));
        }
    }
}

#[test]
fn stale_writers_retry_and_stale_readers_cannot_rewind() {
    let s = Sim::default();
    let c = table(&s);
    s.before_publish.set(Some(|s| {
        assert_eq!(table(s).send(10).unwrap(), 1);
    }));
    assert_eq!(c.send(20).unwrap(), 2);
    let r = c.reader("a").unwrap();
    r.process(|i, x| {
        assert_eq!((i, x), (1, 10));
        for n in 1..=2 {
            assert!(r.process(|j, y| {
                assert_eq!((j, y), (n, n as u8 * 10));
                Ok(())
            })?);
        }
        Ok(())
    }).unwrap();
    assert!(!r.process(|_, _| panic!()).unwrap());
}

#[test]
fn published_damage_is_an_error() {
    let bytes = seal(1, &[9]).unwrap();
    for i in 0..bytes.len() {
        let mut bad = bytes.clone();
        bad[i] ^= 1;
        assert!(!matches!(parse(&bad), Ok(Some(_))));
    }
}

#[test]
fn every_order_of_two_senders_and_two_subscribers() {
    fn schedule(order: &mut [u8], at: usize) {
        if at < order.len() {
            for i in at..order.len() {
                order.swap(i, at);
                schedule(order, at + 1);
                order.swap(i, at);
            }
            return;
        }
        let s = Sim::default();
        let c = table(&s);
        let mut sent = Vec::new();
        let mut seen = [0usize; 2];
        for &action in order.iter() {
            if action < 2 {
                sent.push(action);
                assert_eq!(c.send(action).unwrap(), sent.len() as u64);
            } else {
                let i = (action - 2) as usize;
                let reader = c.reader(["a", "b"][i]).unwrap();
                let available = seen[i] < sent.len();
                assert_eq!(reader.process(|n, x| {
                    assert_eq!(x, sent[seen[i]]);
                    seen[i] += 1;
                    assert_eq!(n, seen[i] as u64);
                    Ok(())
                }).unwrap(), available);
            }
        }
    }
    schedule(&mut [0, 1, 2, 3, 2, 3], 0);
}

#[test]
fn text_and_borrowed_rows_infer_the_owned_codec() {
    let s = Sim::default();
    let text = Channel::open(&s, "text").unwrap();
    text.send("é").unwrap();
    let owned = String::from("é");
    text.send(&owned).unwrap();
    assert_eq!(text.read(1).unwrap(), Some(owned));
    assert_eq!(text.read(2).unwrap(), text.read(1).unwrap());
    let pair = (String::from("a"), true);
    let pairs = Channel::open(&s, "pairs").unwrap();
    pairs.send(&pair).unwrap();
    assert_eq!(pairs.read(1).unwrap(), Some(pair));
}

#[test]
fn inspect_without_opening_or_creating() {
    let s = Sim::default();
    assert_eq!(channel_shape(&&s, "unknown").unwrap(), None);
    assert!(s.files.borrow().is_empty());
    let c = Channel::open(&s, "items").unwrap();
    let row = vec![Some((1u64, String::from("a"))), None];
    assert_eq!(c.last().unwrap(), 0);
    c.send(&row).unwrap();
    assert_eq!(c.read(1).unwrap(), Some(row));
    let shape = channel_shape(&&s, "items").unwrap().unwrap();
    assert_eq!(row_type(&shape).unwrap().ty, "Vec<Option<(u64,String,)>>");
    assert!(row_type("String;panic!()").is_none());
    assert!(row_type("Vec<").is_none());
    assert!(row_type(&"Vec<".repeat(100)).is_none());
    let ty = row_type("Build{target:String,failed:bool}").unwrap();
    assert_eq!(ty.ty, "Build");
    assert_eq!(ty.declarations, ["struct Build{target:String,failed:bool}"]);
}
