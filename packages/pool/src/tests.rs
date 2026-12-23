use super::*;
use blaze_own::testing::heap;

#[test]
fn a_leaf_reaches_its_parent_and_sibling() {
    struct Node {
        parent: Option<Id<Node>>,
        children: Option<[Id<Node>; 2]>,
    }

    let mut tree = Pool::new(heap().alloc()).unwrap();
    let root = tree.add(Node { parent: None, children: None }).unwrap();
    let leaf = || Node { parent: Some(root), children: None };
    let left = tree.add(leaf()).unwrap();
    let right = tree.add(leaf()).unwrap();
    tree[root].children = Some([left, right]);

    let removed = tree.keep([left], |node, link| {
        if let Some(parent) = node.parent {
            link(parent);
        }
        if let Some([a, b]) = node.children {
            link(a);
            link(b);
        }
    }).unwrap();
    assert_eq!(removed, 0);
    assert_eq!(tree[tree[left].parent.unwrap()].children, Some([left, right]));
    assert_eq!(tree[right].parent, Some(root));
}

#[test]
fn splice_a_doubly_linked_list() {
    struct Node {
        prev: Option<Id<Node>>,
        next: Option<Id<Node>>,
    }

    let mut list = Pool::new(heap().alloc()).unwrap();
    let head = list.add(Node { prev: None, next: None }).unwrap();
    let mid = list.add(Node { prev: Some(head), next: None }).unwrap();
    let tail = list.add(Node { prev: Some(mid), next: None }).unwrap();
    list[head].next = Some(mid);
    list[mid].next = Some(tail);

    let cut = list.remove(mid).unwrap();
    let (last, first) = list.two(cut.next.unwrap(), cut.prev.unwrap()).unwrap();
    last.prev = cut.prev;
    first.next = cut.next;
    assert_eq!(list[head].next, Some(tail));
    assert_eq!(list[tail].prev, Some(head));
    assert!(list.two(head, head).is_none());
    assert!(list.two(mid, tail).is_none());
}

#[test]
fn keep_frees_a_detached_cycle() {
    struct Node(Option<Id<Node>>);

    let mut graph = Pool::new(heap().alloc()).unwrap();
    let a = graph.add(Node(None)).unwrap();
    let b = graph.add(Node(Some(a))).unwrap();
    graph[a].0 = Some(b);
    let root = graph.add(Node(Some(a))).unwrap();
    let links = |node: &Node, link: &mut dyn FnMut(Id<Node>)| {
        if let Some(next) = node.0 {
            link(next);
        }
    };
    assert_eq!(graph.keep([root], links).unwrap(), 0);
    graph[root].0 = None;
    assert_eq!(graph.keep([root], links).unwrap(), 2);
    assert!(graph.get(a).is_none());
    assert!(graph.get(b).is_none());
    assert!(graph.get(root).is_some());
    assert_eq!(graph.len(), 1);
}

#[test]
fn random_edits_match_an_append_only_log() {
    const STEPS: usize = 512;
    let mut pool = Pool::new(heap().alloc()).unwrap();
    let mut ids = [None; STEPS];
    let mut values = [None; STEPS];
    let mut added = 0;
    let mut seed = 12345_u32;
    let mut draw = || {
        seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
        usize::from(u16::try_from(seed >> 16).unwrap())
    };
    for step in 0..STEPS {
        if added == 0 || draw() % 3 == 0 {
            ids[added] = Some(pool.add(step).unwrap());
            values[added] = Some(step);
            added += 1;
        } else {
            let i = draw() % added;
            let id = ids[i].unwrap();
            if draw() % 2 == 0 {
                assert_eq!(pool.remove(id), values[i].take());
            } else {
                let actual = pool.get_mut(id);
                assert_eq!(actual.is_some(), values[i].is_some());
                if let Some(value) = actual {
                    *value = step;
                    values[i] = Some(step);
                }
            }
        }

        let mut live = 0;
        let mut iter = pool.iter();
        for i in 0..added {
            let id = ids[i].unwrap();
            assert_eq!(pool.get(id), values[i].as_ref());
            if let Some(value) = values[i] {
                assert_eq!(iter.next(), Some((id, &value)));
                live += 1;
            }
        }
        assert!(iter.next().is_none());
        assert_eq!(pool.len(), live);
    }
}

#[test]
fn link_and_optional_link_are_one_word() {
    assert_eq!(core::mem::size_of::<Id<()>>(), 8);
    assert_eq!(core::mem::size_of::<Option<Id<()>>>(), 8);
    let bits = raw::pack(u32::MAX, 0x1234_5678);
    assert_eq!(bits, 0x1234_5678_ffff_ffff);
    assert_eq!(raw::stamp(bits), 0x1234_5678);
    assert_eq!(raw::slot(bits), u32::MAX);
    assert_eq!(raw::pack(0, 0), 0);
    assert_eq!(raw::next(u32::MAX - 1, u32::MAX), Some(u32::MAX));
    assert_eq!(raw::next(u32::MAX, u32::MAX), None);
}

#[test]
fn full_pool_can_only_add_in_a_freed_slot() {
    let mut pool = Pool::new(heap().alloc()).unwrap();
    let old = pool.insert(1, 2).unwrap();
    let other = pool.insert(2, 2).unwrap();
    assert_eq!(pool.insert(3, 2), Err(Error::SlotsFull));
    assert_eq!(pool.remove(old), Some(1));
    assert!(pool.get(old).is_none());
    let fresh = pool.insert(3, 2).unwrap();
    assert_eq!(fresh.slot(), old.slot());
    assert!(pool.get_mut(old).is_none());
    assert!(pool.two(old, other).is_none());
    assert!(pool.remove(old).is_none());
    assert_eq!(pool.iter().next(), Some((other, &2)));
    assert_eq!(pool[fresh], 3);
    assert_eq!(pool.keep([old], |_, _| {}).unwrap(), 2);
}

#[test]
fn retire_after_the_last_generation() {
    let mut pool = Pool::new(heap().alloc()).unwrap();
    let first = pool.add(0).unwrap();
    let mut current = first;
    for generation in 1..GENERATIONS {
        assert_eq!(pool.remove(current), Some(generation - 1));
        let next = pool.add(generation).unwrap();
        assert_eq!(next.slot(), first.slot());
        assert_eq!(next.stamp(), first.stamp() + generation);
        assert!(pool.get(first).is_none());
        assert!(pool.get(current).is_none());
        current = next;
    }
    assert_eq!(pool.remove(current), Some(GENERATIONS - 1));
    assert_eq!(pool.insert(7, 1), Err(Error::SlotsFull));
    let fresh = pool.add(8).unwrap();
    assert_ne!(fresh.slot(), first.slot());
    assert!(pool.get(first).is_none());
    assert!(pool.get(current).is_none());
}

#[test]
fn same_slot_and_generation_in_another_pool() {
    let mut a = Pool::new(heap().alloc()).unwrap();
    let foreign = a.add(1).unwrap();
    let mut b = Pool::new(heap().alloc()).unwrap();
    let local = b.add(2).unwrap();
    assert_eq!(foreign.slot(), local.slot());
    assert!(b.get(foreign).is_none());
    assert!(b.get_mut(foreign).is_none());
    assert!(b.remove(foreign).is_none());
    assert_eq!(b[local], 2);
    drop(a);
    let mut c = Pool::new(heap().alloc()).unwrap();
    let _local = c.add(3).unwrap();
    assert!(c.get(foreign).is_none());
}

#[test]
fn pool_numbers_never_wrap() {
    let counter = AtomicU32::new(LAST_POOL - 1);
    assert_eq!(issue(&counter), Ok(LAST_POOL));
    assert_eq!(issue(&counter), Err(Error::PoolsFull));
    assert_eq!(issue(&counter), Err(Error::PoolsFull));
    assert_eq!(counter.load(Ordering::Relaxed), LAST_POOL);
}
