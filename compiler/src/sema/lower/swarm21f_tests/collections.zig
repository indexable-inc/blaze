const run = @import("mod.zig").run;
const root = @import("../../lower.zig");
const std = root.std;

test "swarm21f map slots" {
    try run(
        \\use std::collections::BTreeMap;
        \\use std::collections::btree_map::Entry;
        \\#[test] fn check() {
        \\    let mut m: BTreeMap<u32, u32> = BTreeMap::new();
        \\    if let Entry::Vacant(slot) = m.entry(3u32) {
        \\        *slot.insert(5u32) += 1;
        \\    }
        \\    if let Entry::Occupied(mut slot) = m.entry(3u32) {
        \\        assert_eq!(*slot.key(), 3u32);
        \\        assert_eq!(*slot.get(), 6u32);
        \\        *slot.get_mut() += 1;
        \\        assert_eq!(slot.remove(), 7u32);
        \\    } else { panic!(); }
        \\    assert!(m.is_empty());
        \\}
    );
}

test "swarm21f BTreeMap equality compares entries directly and inside structs" {
    try run(
        \\use std::collections::BTreeMap;
        \\#[derive(PartialEq)]
        \\struct Table { entries: BTreeMap<u8, u16> }
        \\#[test] fn check() {
        \\    let mut a = BTreeMap::new();
        \\    let mut b = BTreeMap::new();
        \\    a.insert(1, 10);
        \\    a.insert(2, 20);
        \\    b.insert(2, 20);
        \\    assert!(a != b);
        \\    b.insert(1, 10);
        \\    assert!(a == b);
        \\    assert!(!(a != b));
        \\    let left = Table { entries: a };
        \\    let mut right = Table { entries: b };
        \\    assert!(left == right);
        \\    right.entries.insert(1, 11);
        \\    assert!(left.entries != right.entries);
        \\    assert!(left != right);
        \\}
    );
}

test "swarm21f BTreeSet equality ignores insertion order and checks membership" {
    try run(
        \\use std::collections::BTreeSet;
        \\#[test] fn check() {
        \\    let mut a = BTreeSet::new();
        \\    let mut b = BTreeSet::new();
        \\    a.insert(1u8);
        \\    a.insert(2u8);
        \\    b.insert(2u8);
        \\    assert!(a != b);
        \\    b.insert(1u8);
        \\    assert!(a == b);
        \\    assert!(!(a != b));
        \\    a.insert(3u8);
        \\    b.insert(4u8);
        \\    assert!(a != b);
        \\}
    );
}

test "swarm21f HashMap equality compares entries directly and inside structs" {
    try run(
        \\use std::collections::HashMap;
        \\#[derive(PartialEq)]
        \\struct Table { entries: HashMap<u8, u16> }
        \\#[test] fn check() {
        \\    let mut a = HashMap::new();
        \\    let mut b = HashMap::new();
        \\    a.insert(1, 10);
        \\    a.insert(2, 20);
        \\    b.insert(2, 20);
        \\    assert!(a != b);
        \\    b.insert(1, 10);
        \\    assert!(a == b);
        \\    assert!(!(a != b));
        \\    let left = Table { entries: a };
        \\    let mut right = Table { entries: b };
        \\    assert!(left == right);
        \\    right.entries.insert(1, 11);
        \\    assert!(left.entries != right.entries);
        \\    assert!(left != right);
        \\}
    );
}

test "swarm21f HashSet equality ignores insertion order and checks membership" {
    try run(
        \\use std::collections::HashSet;
        \\#[test] fn check() {
        \\    let mut a = HashSet::new();
        \\    let mut b = HashSet::new();
        \\    a.insert(1u8);
        \\    a.insert(2u8);
        \\    b.insert(2u8);
        \\    assert!(a != b);
        \\    b.insert(1u8);
        \\    assert!(a == b);
        \\    assert!(!(a != b));
        \\    a.insert(3u8);
        \\    b.insert(4u8);
        \\    assert!(a != b);
        \\}
    );
}

test "swarm21f entry field writes update the stored value" {
    try run(
        \\use std::collections::HashMap;
        \\struct Pair { first: u32, second: u32 }
        \\#[test] fn check() {
        \\    let mut map: HashMap<u32, Pair> = HashMap::new();
        \\    let pair = map.entry(1).or_insert(Pair { first: 3, second: 4 });
        \\    pair.second = 11;
        \\    pair.second -= pair.first;
        \\    let again = map.entry(1).or_insert(Pair { first: 0, second: 0 });
        \\    assert_eq!(again.second, 8);
        \\    assert_eq!(again.first, 3);
        \\}
    );
}

test "sk3 O(N log N) sort on 20000 elements and custom comparators" {
    const start_ts = std.Io.Clock.Timestamp.now(std.testing.io, .awake);
    try run(
        \\fn descending(v: &[i64]) {
        \\    assert_eq!(v.len(), 1000);
        \\    for i in 0..1000 {
        \\        assert_eq!(v[i], 1000 - i as i64);
        \\    }
        \\}
        \\#[test] fn check() {
        \\    let mut v: Vec<i64> = Vec::new();
        \\    for i in 0..20000 {
        \\        v.push(20000 - i as i64);
        \\    }
        \\    let t0 = std::time::Instant::now();
        \\    v.sort();
        \\    let sort_ms = t0.elapsed().as_millis();
        \\    assert!(sort_ms < 2000);
        \\    assert_eq!(v.len(), 20000);
        \\    assert_eq!(v[0], 1);
        \\    assert_eq!(v[19999], 20000);
        \\    let mut sum = v[0];
        \\    for i in 1..v.len() {
        \\        assert!(v[i - 1] <= v[i]);
        \\        assert_eq!(v[i], i as i64 + 1);
        \\        sum += v[i];
        \\    }
        \\    assert_eq!(sum, 200_010_000);
        \\    v.truncate(1000);
        \\    v.sort_by(|a, b| b.cmp(a));
        \\    descending(&v);
        \\    v.sort_unstable();
        \\    for i in 0..1000 {
        \\        assert_eq!(v[i], i as i64 + 1);
        \\    }
        \\    v.sort_by_key(|x| -x);
        \\    descending(&v);
        \\    v.reverse();
        \\    v.sort_unstable_by(|a, b| b.cmp(a));
        \\    descending(&v);
        \\    v.reverse();
        \\    v.sort_unstable_by_key(|x| -x);
        \\    descending(&v);
        \\    for n in [0usize, 1, 2, 15, 16, 17] {
        \\        let mut a = [0i64; 18];
        \\        for i in 0..n {
        \\            a[i] = (n - i) as i64;
        \\        }
        \\        a[..n].sort();
        \\        for i in 0..n {
        \\            assert_eq!(a[i], i as i64 + 1);
        \\        }
        \\        assert_eq!(a[n], 0);
        \\    }
        \\}
    );
    const elapsed_ns = start_ts.untilNow(std.testing.io).raw.nanoseconds;
    std.debug.print("\n[SK3 20k sort compile+JIT+run] {d:.2} ms\n", .{@as(f64, @floatFromInt(elapsed_ns)) / 1_000_000.0});
}

test "sk3 String::to_string distinct buffer and slice to_owned returns Vec" {
    try run(
        \\#[test] fn check() {
        \\    let mut s = String::from("hello");
        \\    let t = s.to_string();
        \\    assert!(s.as_ptr() != t.as_ptr());
        \\    s.push_str(" world");
        \\    assert_eq!(t, "hello");
        \\    assert_eq!(s, "hello world");
        \\    drop(s);
        \\    drop(t);
        \\    let nums: &[u32] = &[10, 20, 30];
        \\    let mut v: Vec<u32> = nums.to_owned();
        \\    v.push(40);
        \\    assert_eq!(v, vec![10, 20, 30, 40]);
        \\    let text: &str = "abc";
        \\    let owned: String = text.to_owned();
        \\    assert_eq!(owned, "abc");
        \\}
    );
}

test "sk3 VecDeque wrapped ring buffer respects head across all operations" {
    try run(
        \\use std::collections::VecDeque;
        \\#[test] fn check() {
        \\    let mut q: VecDeque<i32> = VecDeque::new();
        \\    for i in 1i32..6 { q.push_back(i); }
        \\    for i in 1i32..4 { assert_eq!(q.pop_front(), Some(i)); }
        \\    for i in 6i32..12 { q.push_back(i); }
        \\    q.push_front(99i32);
        \\    q.push_front(98i32);
        \\    let expected = [98i32, 99, 4, 5, 6, 7, 8, 9, 10, 11];
        \\    assert_eq!(q.len(), 10);
        \\    assert_eq!(q.front(), Some(&98));
        \\    assert_eq!(q.back(), Some(&11));
        \\    for i in 0..10 { assert_eq!(q.get(i), Some(&expected[i])); }
        \\    assert_eq!(q.get(10), None);
        \\    let mut count = 0;
        \\    for x in q.iter() {
        \\        assert_eq!(*x, expected[count]);
        \\        count += 1;
        \\    }
        \\    assert_eq!(count, 10);
        \\    assert!(q.contains(&7));
        \\    assert!(!q.contains(&3));
        \\    let (left, right) = q.as_slices();
        \\    assert_eq!(left, &expected[..left.len()]);
        \\    assert_eq!(right, &expected[left.len()..]);
        \\    q.swap(0, q.len() - 1);
        \\    let swapped = [11i32, 99, 4, 5, 6, 7, 8, 9, 10, 98];
        \\    for i in 0..10 { assert_eq!(q[i], swapped[i]); }
        \\    q.reserve(32);
        \\    assert!(q.capacity() >= 42);
        \\    for i in 0..10 { assert_eq!(q[i], swapped[i]); }
        \\    let cont: &[i32] = q.make_contiguous();
        \\    assert_eq!(cont, &swapped[..]);
        \\    q.truncate(3);
        \\    assert_eq!(q.len(), 3);
        \\    let cont2: &[i32] = q.make_contiguous();
        \\    assert_eq!(cont2, &[11i32, 99, 4]);
        \\    q.clear();
        \\    assert!(q.is_empty());
        \\    q.push_back(42);
        \\    q.push_front(41);
        \\    assert_eq!(q.pop_back(), Some(42));
        \\    assert_eq!(q.pop_front(), Some(41));
        \\    assert_eq!(q.pop_front(), None);
        \\}
    );
}

test "sk3 Vec clear and truncate drop removed elements" {
    try run(
        \\use std::cell::Cell;
        \\thread_local! {
        \\    static DROPS: Cell<u32> = const { Cell::new(0) };
        \\}
        \\struct Tracked(u32);
        \\impl Drop for Tracked {
        \\    fn drop(&mut self) {
        \\        DROPS.with(|c| c.set(c.get() + 1));
        \\    }
        \\}
        \\#[test] fn check() {
        \\    let mut v = Vec::new();
        \\    for i in 0..5 { v.push(Tracked(i)); }
        \\    v.truncate(2);
        \\    DROPS.with(|c| assert_eq!(c.get(), 3));
        \\    assert_eq!(v.len(), 2);
        \\    assert_eq!(v[1].0, 1);
        \\    v.clear();
        \\    DROPS.with(|c| assert_eq!(c.get(), 5));
        \\    assert!(v.is_empty());
        \\    drop(v);
        \\    DROPS.with(|c| assert_eq!(c.get(), 5));
        \\}
    );
}

test "sk3 str find contains split_once and moveBytes fast paths" {
    try run(
        \\fn shift(n: usize, at: usize) {
        \\    let mut v: Vec<u8> = Vec::with_capacity(n + 1);
        \\    for i in 0..n { v.push(i as u8); }
        \\    v.insert(at, 255);
        \\    assert_eq!(v.len(), n + 1);
        \\    assert_eq!(v[at], 255);
        \\    for i in 0..at { assert_eq!(v[i], i as u8); }
        \\    for i in at..n { assert_eq!(v[i + 1], i as u8); }
        \\    assert_eq!(v.remove(at), 255);
        \\    assert_eq!(v.len(), n);
        \\    for i in 0..n { assert_eq!(v[i], i as u8); }
        \\}
        \\#[test] fn check() {
        \\    let prefix = "a".repeat(2000);
        \\    let mut text = prefix.clone();
        \\    text.push_str("needletail");
        \\    let s = text.as_str();
        \\    assert_eq!(s.find("needle"), Some(2000));
        \\    assert!(s.contains("needle"));
        \\    assert_eq!(s.split_once("needle"), Some((prefix.as_str(), "tail")));
        \\    assert_eq!(s.find('n'), Some(2000));
        \\    assert!(s.contains('n'));
        \\    assert_eq!(s.split_once('n'), Some((prefix.as_str(), "eedletail")));
        \\    assert_eq!(s.find("needles"), None);
        \\    assert!(!s.contains("needles"));
        \\    assert_eq!(s.split_once("needles"), None);
        \\    assert_eq!(s.find(""), Some(0));
        \\    assert!(s.contains(""));
        \\    assert_eq!(s.split_once(""), Some(("", s)));
        \\    assert_eq!(s.find("aaa"), Some(0));
        \\    assert!(s.contains("aaa"));
        \\    assert_eq!(s.split_once("aaa"), Some(("", &s[3..])));
        \\    assert_eq!(s.find("tail"), Some(2006));
        \\    assert!(s.contains("tail"));
        \\    assert_eq!(s.split_once("tail"), Some((&s[..2006], "")));
        \\    for size in 1..26 {
        \\        shift(size, 0);
        \\        shift(size * 2, size);
        \\    }
        \\    shift(193, 0);
        \\    shift(193, 95);
        \\}
    );
}

test "sk3 Option copied and cloned preserve fat refs" {
    try run(
        \\#[test] fn check() {
        \\    let opt_str: Option<&str> = Some("hello world");
        \\    assert_eq!(opt_str.as_ref().copied(), Some("hello world"));
        \\    assert_eq!(opt_str.as_ref().cloned(), Some("hello world"));
        \\    assert_eq!(opt_str.as_ref().copied().unwrap().len(), 11);
        \\    let opt_bytes: Option<&[u8]> = Some(&[1u8, 2, 3, 4, 5]);
        \\    assert_eq!(opt_bytes.as_ref().copied().unwrap().len(), 5);
        \\    assert_eq!(opt_bytes.as_ref().cloned().unwrap()[4], 5);
        \\    let none_str: Option<&str> = None;
        \\    assert!(none_str.as_ref().copied().is_none());
        \\    let strs = ["alpha", "beta"];
        \\    assert_eq!(strs.first().copied(), Some("alpha"));
        \\    assert_eq!(strs.first().cloned(), Some("alpha"));
        \\    let direct: Option<&str> = Some("fat_ref");
        \\    assert_eq!(direct.copied(), Some("fat_ref"));
        \\    let direct_bytes: Option<&[u8]> = Some(&[1u8, 2, 3]);
        \\    assert_eq!(direct_bytes.copied().unwrap().len(), 3);
        \\}
    );
}

test "sk3 Clone deep-clones arrays and Cow::Owned without double-free" {
    try run(
        \\use std::borrow::Cow;
        \\#[test] fn check() {
        \\    let arr = [String::from("alpha"), String::from("beta"), String::from("gamma")];
        \\    let mut arr2 = arr.clone();
        \\    for i in 0..3 {
        \\        assert_eq!(arr[i], arr2[i]);
        \\        assert!(arr[i].as_ptr() != arr2[i].as_ptr());
        \\    }
        \\    arr2[0].push_str("!");
        \\    assert_eq!(arr[0], "alpha");
        \\    assert_eq!(arr2[0], "alpha!");
        \\    drop(arr2);
        \\    drop(arr);
        \\    let c1: Cow<str> = Cow::Owned(String::from("owned_cow"));
        \\    let mut c2 = c1.clone();
        \\    assert!(c1.as_ptr() != c2.as_ptr());
        \\    c2.to_mut().push_str("_mut");
        \\    assert_eq!(c1, "owned_cow");
        \\    assert_eq!(c2, "owned_cow_mut");
        \\    drop(c1);
        \\    drop(c2);
        \\}
    );
}

test "sk3 dropValue drops HashMap BTreeMap HashSet Vec::IntoIter Cow and cyclic POD structs" {
    try run(
        \\use std::borrow::Cow;
        \\use std::collections::{HashMap, BTreeMap, HashSet};
        \\use std::cell::Cell;
        \\thread_local! {
        \\    static DROPS: Cell<u32> = const { Cell::new(0) };
        \\}
        \\#[derive(Hash, PartialEq, Eq)]
        \\struct Tracked(u32);
        \\impl Drop for Tracked {
        \\    fn drop(&mut self) {
        \\        DROPS.with(|c| c.set(c.get() + 1));
        \\    }
        \\}
        \\struct Node { next: *const Node, val: u64 }
        \\#[test] fn check() {
        \\    let mut map = HashMap::new();
        \\    let mut tree = BTreeMap::new();
        \\    let mut set = HashSet::new();
        \\    for i in 0..3 {
        \\        map.insert(i, Tracked(i));
        \\        tree.insert(i, Tracked(i));
        \\        assert!(set.insert(Tracked(i)));
        \\    }
        \\    DROPS.with(|c| assert_eq!(c.get(), 0));
        \\    drop(map);
        \\    DROPS.with(|c| assert_eq!(c.get(), 3));
        \\    drop(tree);
        \\    DROPS.with(|c| assert_eq!(c.get(), 6));
        \\    drop(set);
        \\    DROPS.with(|c| assert_eq!(c.get(), 9));
        \\    let mut v = Vec::new();
        \\    for i in 0..4 { v.push(Tracked(i)); }
        \\    let mut iter = v.into_iter();
        \\    let first = iter.next().unwrap();
        \\    assert_eq!(first.0, 0);
        \\    drop(first);
        \\    DROPS.with(|c| assert_eq!(c.get(), 10));
        \\    drop(iter);
        \\    DROPS.with(|c| assert_eq!(c.get(), 13));
        \\    let owned: Cow<str> = Cow::Owned(String::from("owned"));
        \\    let borrowed: Cow<str> = Cow::Borrowed("borrowed");
        \\    drop(owned);
        \\    drop(borrowed);
        \\    let mut node = Node { next: std::ptr::null(), val: 42 };
        \\    node.next = &node;
        \\    assert_eq!(node.val, 42);
        \\    drop(node);
        \\}
    );
}

test "sk3 Box<dyn Trait> drops concrete value via vtable drop_in_place" {
    try run(
        \\use std::cell::Cell;
        \\thread_local! {
        \\    static DROPS: Cell<u32> = const { Cell::new(0) };
        \\}
        \\struct Loud(u32);
        \\impl Drop for Loud {
        \\    fn drop(&mut self) {
        \\        DROPS.with(|c| c.set(c.get() + 1));
        \\    }
        \\}
        \\trait Speak { fn code(&self) -> u32; }
        \\trait Marker {}
        \\impl Speak for Loud {
        \\    fn code(&self) -> u32 { self.0 }
        \\}
        \\impl Marker for Loud {}
        \\#[test] fn check() {
        \\    {
        \\        let b: Box<dyn Speak> = Box::new(Loud(7));
        \\        assert_eq!(b.code(), 7);
        \\        drop(b);
        \\    }
        \\    DROPS.with(|c| assert_eq!(c.get(), 1));
        \\    {
        \\        let m: Box<dyn Marker> = Box::new(Loud(9));
        \\        drop(m);
        \\    }
        \\    DROPS.with(|c| assert_eq!(c.get(), 2));
        \\}
    );
}

test "sk3 derive(Hash) hashes structs and enums deterministically" {
    try run(
        \\use std::collections::hash_map::RandomState;
        \\use std::collections::HashMap;
        \\use std::hash::{BuildHasher, Hash, Hasher};
        \\#[derive(Hash, PartialEq, Eq)]
        \\struct Key { id: u32, tag: &'static str }
        \\#[derive(Hash, PartialEq, Eq)]
        \\enum Kind { A, B(u64) }
        \\struct FnvHasher(u64);
        \\impl Hasher for FnvHasher {
        \\    fn write(&mut self, bytes: &[u8]) {
        \\        for &b in bytes {
        \\            self.0 = (self.0 ^ b as u64).wrapping_mul(0x100000001b3);
        \\        }
        \\    }
        \\    fn finish(&self) -> u64 { self.0 }
        \\}
        \\fn digest<T: Hash>(value: &T) -> u64 {
        \\    let mut h = FnvHasher(0xcbf29ce484222325);
        \\    value.hash(&mut h);
        \\    h.finish()
        \\}
        \\#[test] fn check() {
        \\    let key = Key { id: 7, tag: "one" };
        \\    let same = Key { id: 7, tag: "one" };
        \\    let other = Key { id: 7, tag: "two" };
        \\    assert_eq!(digest(&key), digest(&same));
        \\    assert_ne!(digest(&key), digest(&other));
        \\    assert_ne!(digest(&key), digest(&Key { id: 8, tag: "one" }));
        \\    let a = digest(&Kind::A);
        \\    let b = digest(&Kind::B(1));
        \\    let c = digest(&Kind::B(2));
        \\    assert_eq!(b, digest(&Kind::B(1)));
        \\    assert_ne!(a, b);
        \\    assert_ne!(a, c);
        \\    assert_ne!(b, c);
        \\    let mut dh = RandomState::new().build_hasher();
        \\    let before = dh.finish();
        \\    key.hash(&mut dh);
        \\    assert_ne!(dh.finish(), before);
        \\    let mut map = HashMap::new();
        \\    map.insert(key, 42);
        \\    assert_eq!(map.get(&same), Some(&42));
        \\    assert_eq!(map.get(&other), None);
        \\}
    );
}
