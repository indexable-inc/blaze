use core::cell::Cell;
use core::cmp::Ordering;
use core::net::Ipv4Addr;

#[derive(Clone, Copy)]
enum Address {
    V4(Ipv4Addr),
}

fn bits(addr: &Address) -> u32 {
    match *addr { Address::V4(ip) => ip.to_bits() }
}

fn cached() -> u32 {
    let mut cache = None;
    let slot = &mut cache;
    match *slot {
        Some(n) => n,
        None => {
            *slot = Some(7u32);
            7u32
        }
    }
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct Entry<'a> {
    drops: &'a Cell<u32>,
    value: usize,
}

impl<'a> Clone for Entry<'a> {
    fn clone(&self) -> Self {
        Entry { drops: self.drops, value: self.value + 1 }
    }
}

impl<'a> Drop for Entry<'a> {
    fn drop(&mut self) {
        self.drops.set(self.drops.get() + 1);
    }
}

#[blaze::drop_with]
trait DropWith<C>: Sized {
    #[blaze::consumes]
    fn drop_with(self, cx: C);
}

#[blaze::linear]
struct Envelope<'a> {
    tag: u32,
    entry: Entry<'a>,
}

impl<'a> DropWith<&'a Cell<u32>> for Envelope<'a> {
    #[blaze::consumes]
    fn drop_with(self, cx: &'a Cell<u32>) {
        cx.set(cx.get() + self.tag);
        drop(self.entry);
    }
}

fn unpack() using audit: &Cell<u32> {
    let env = Envelope { tag: 10u32, entry: Entry { drops: audit, value: 5usize } };
    let Envelope { entry, .. } = env;
    assert_eq!(entry.value, 5usize);
}

struct Owner<'a> {
    entries: [Option<Entry<'a>>; 2],
    drops: &'a Cell<u32>,
}

impl<'a> Drop for Owner<'a> {
    fn drop(&mut self) {
        assert_eq!(self.drops.get(), 0);
        self.drops.set(10);
    }
}

fn inspect(owner: &Owner<'_>) -> usize {
    if let Some(ref entry) = owner.entries[1] {
        let value = match entry.value { n => n };
        assert_eq!(value, 6usize);
    }
    assert_eq!(owner.entries[1].as_slice().len(), 1usize);
    owner.entries[0].iter().count()
}

fn entries<'a>(drops: &'a Cell<u32>) -> [Entry<'a>; 3] {
    [
        Entry { drops, value: 1 },
        Entry { drops, value: 2 },
        Entry { drops, value: 3 },
    ]
}

fn repeat_drops() {
    let drops = Cell::new(0u32);
    drop(core::iter::repeat_n(Entry { drops: &drops, value: 7 }, 0));
    assert_eq!(drops.get(), 1);
    {
        let mut it = core::iter::repeat_n(Entry { drops: &drops, value: 7 }, 2);
        let first = it.next();
        let last = it.next();
        assert_eq!(match &first { Some(e) => e.value, None => 0usize }, 8usize);
        assert_eq!(match &last { Some(e) => e.value, None => 0usize }, 7usize);
        assert!(it.next().is_none());
    }
    assert_eq!(drops.get(), 3);
    {
        let mut it = core::iter::repeat_n(Entry { drops: &drops, value: 7 }, 3);
        drop(it.next());
    }
    assert_eq!(drops.get(), 5);
}

fn iterator_drops() {
    let drops = Cell::new(0u32);
    let count = entries(&drops).into_iter().take_while(|e| e.value < 2).count();
    assert_eq!(count, 1usize);
    // The counted item, the rejected item and the unvisited tail.
    assert_eq!(drops.get(), 3);
    {
        let found = entries(&drops).into_iter().find(|e| e.value == 2);
        assert!(found.is_some());
        assert_eq!(drops.get(), 5);
    }
    assert_eq!(drops.get(), 6);
    {
        let last = entries(&drops).into_iter().last();
        assert!(last.is_some());
        assert_eq!(drops.get(), 8);
    }
    assert_eq!(drops.get(), 9);
    for _ in entries(&drops).into_iter() {
        break;
    }
    assert_eq!(drops.get(), 12);
    let paired = entries(&drops).into_iter().zip([0u8]).count();
    assert_eq!(paired, 1usize);
    // One pair, one unmatched left item and one unvisited item.
    assert_eq!(drops.get(), 15);
    {
        // Keys 1, 0, 1 replace the incumbent, then lose. Only the winner survives.
        let best = entries(&drops).into_iter().min_by_key(|e| Entry {
            drops: e.drops,
            value: e.value % 2,
        });
        assert_eq!(drops.get(), 20);
        assert_eq!(match &best { Some(e) => e.value, None => 0usize }, 2usize);
    }
    assert_eq!(drops.get(), 21);
    {
        let best = entries(&drops).into_iter().max_by(|a, b| (a.value % 2).cmp(&(b.value % 2)));
        assert_eq!(drops.get(), 23);
        assert_eq!(match &best { Some(e) => e.value, None => 0usize }, 3usize);
    }
    assert_eq!(drops.get(), 24);
    // Both matched pairs and the final unpaired item are consumed.
    let short = entries(&drops).into_iter().take(2);
    let order = short.cmp(entries(&drops).into_iter());
    assert!(order == Ordering::Less);
    assert_eq!(drops.get(), 30);
    let equal = entries(&drops).into_iter().eq(entries(&drops).into_iter());
    assert!(equal);
    assert_eq!(drops.get(), 36);
    // A mismatch drops the compared pair and leaves both tails to their iterators.
    let reversed = entries(&drops).into_iter().rev();
    let same = entries(&drops).into_iter().eq(reversed);
    assert!(!same);
    assert_eq!(drops.get(), 42);
}

trait Duplicate {
    fn duplicate(&self) -> Self;
}

impl<T: Copy> Duplicate for T {
    fn duplicate(&self) -> T { *self }
}

struct Owned<T>(T);

impl<T: Copy> Duplicate for Owned<T> {
    fn duplicate(&self) -> Self { Owned(self.0) }
}

fn main() {
    let owned = Owned(5usize);
    assert_eq!(owned.duplicate().0, 5usize);
    #[derive(Clone, Copy)]
    enum LocalKind { Ready }
    #[derive(Clone, Copy)]
    struct LocalFrame { kind: LocalKind, depth: usize }
    let frame = LocalFrame { kind: LocalKind::Ready, depth: 3usize };
    let borrowed = &frame;
    let copied = *borrowed;
    assert_eq!(copied.depth, 3usize);
    assert!(matches!(frame.kind, LocalKind::Ready));
    repeat_drops();
    iterator_drops();
    assert_eq!(bits(&Address::V4(Ipv4Addr::new(127, 0, 0, 1))), 0x7f000001u32);
    assert_eq!(cached(), 7u32);
    let audit = Cell::new(0u32);
    with audit = &audit { unpack() }
    assert_eq!(audit.get(), 1u32);
    let drops = Cell::new(0u32);
    {
        let mut owner = Owner { entries: [None, None], drops: &drops };
        let values = [3usize, 5usize];
        for (index, (slot, value)) in owner.entries.iter_mut().zip(values).enumerate() {
            *slot = Some(Entry { drops: &drops, value: value + index });
        }
        let mut total = 0usize;
        for slot in owner.entries.iter() {
            if let Some(entry) = slot {
                total += entry.value;
            }
        }
        assert_eq!(total, 9usize);
        assert_eq!(owner.entries[0].iter().count(), 1usize);
        assert_eq!(inspect(&owner), 1usize);
        assert_eq!(owner.entries.len(), 2usize);
        assert!(owner.entries.first().is_some());
        assert!(owner.entries.get_mut(1).is_some());
        assert_eq!(drops.get(), 0);
    }
    assert_eq!(drops.get(), 12);
}
