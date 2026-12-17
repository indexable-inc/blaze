use core::ops::{Deref, DerefMut, Index, IndexMut, Range};

#[derive(Clone, Copy)]
struct Pair {
    a: u32,
    b: u32,
}

impl Pair {
    fn sum(&self) -> u32 {
        self.a + self.b
    }

    fn bump(&mut self, delta: u32) {
        self.a += delta;
    }
}

struct Table {
    items: [Pair; 3],
    bytes: [u8; 6],
    text: &'static str,
}

#[derive(Clone, Copy)]
struct SlotKey(usize);

impl Index<usize> for Table {
    type Output = Pair;

    fn index(&self, idx: usize) -> &Pair {
        &self.items[idx]
    }
}

impl IndexMut<usize> for Table {
    fn index_mut(&mut self, idx: usize) -> &mut Pair {
        &mut self.items[idx]
    }
}

impl Index<SlotKey> for Table {
    type Output = Pair;

    fn index(&self, key: SlotKey) -> &Pair {
        &self.items[key.0]
    }
}

impl Index<Range<usize>> for Table {
    type Output = [u8];

    fn index(&self, r: Range<usize>) -> &[u8] {
        &self.bytes[r.start..r.end]
    }
}

struct TextBox {
    s: &'static str,
}

impl Index<Range<usize>> for TextBox {
    type Output = str;

    fn index(&self, r: Range<usize>) -> &str {
        &self.s[r.start..r.end]
    }
}

struct ReadOnlyArr {
    data: [u32; 4],
}

// A trait exposing an unrelated byte view must not redirect Index<usize>.
trait ByteView {
    fn as_slice(&self) -> &[u8];
}

impl ByteView for ReadOnlyArr {
    fn as_slice(&self) -> &[u8] { b"view" }
}

impl Index<usize> for ReadOnlyArr {
    type Output = u32;

    fn index(&self, idx: usize) -> &u32 {
        &self.data[idx]
    }
}

struct InnerBuf {
    data: [u32; 4],
}

impl Deref for InnerBuf {
    type Target = [u32];

    fn deref(&self) -> &[u32] {
        &self.data
    }
}

impl DerefMut for InnerBuf {
    fn deref_mut(&mut self) -> &mut [u32] {
        &mut self.data
    }
}

struct OuterBuf<T> {
    inner: T,
}

impl<T> Deref for OuterBuf<T> {
    type Target = T;

    fn deref(&self) -> &Self::Target {
        &self.inner
    }
}

impl<T> DerefMut for OuterBuf<T> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.inner
    }
}

struct StrWrap {
    raw: &'static str,
}

impl Deref for StrWrap {
    type Target = str;

    fn deref(&self) -> &str {
        self.raw
    }
}

const MAGIC8: [u8; 8] = *b"BLAZE001";
const MAGIC4: &[u8; 4] = b"HEAD";

struct Wrapper<T, const EDIT: bool = true>(T);

impl<T, const EDIT: bool> Deref for Wrapper<T, EDIT> {
    type Target = T;
    fn deref(&self) -> &T { &self.0 }
}

impl<T> DerefMut for Wrapper<T, true> {
    fn deref_mut(&mut self) -> &mut T { &mut self.0 }
}

impl<T> Wrapper<T, true> {
    fn freeze(self) -> Wrapper<T, false> { Wrapper(self.0) }
}

fn editable<T>(value: T) -> Wrapper<T> { Wrapper(value) }

fn main() {
    let mut wrapped = editable(Pair { a: 10, b: 30 });
    wrapped.bump(2);
    let frozen = wrapped.freeze();
    assert!(frozen.sum() == 42);
    // 1. Custom Index + IndexMut + multiple Index impls (usize, SlotKey, Range<usize>)
    let mut tbl = Table {
        items: [Pair { a: 1, b: 2 }, Pair { a: 10, b: 20 }, Pair { a: 100, b: 200 }],
        bytes: *b"abcdef",
        text: "hello blaze",
    };
    assert!(tbl[0].sum() == 3);
    assert!(tbl[SlotKey(2)].sum() == 300);
    tbl[1] = Pair { a: 7, b: 8 };
    tbl[1].bump(5);
    assert!(tbl[1].a == 12 && tbl[1].b == 8);
    let p_ref: &Pair = &tbl[1];
    assert!(p_ref.sum() == 20);
    let p_mut: &mut Pair = &mut tbl[0];
    p_mut.b += 40;
    assert!(tbl[0].b == 42);
    assert!(&tbl[1..4] == b"bcd");
    assert!(tbl[0..3] == [b'a', b'b', b'c']);

    // Custom Index returning &str
    let tb = TextBox { s: tbl.text };
    assert!(&tb[6..11] == "blaze");

    // Read-only Index on a mutable local
    let mut ro = ReadOnlyArr { data: [5, 10, 15, 20] };
    assert_eq!(ro.as_slice()[0], b'v');
    assert_eq!(ro[0usize], 5u32);
    assert!(ro[2] == 15);
    ro.data[2] = 99;
    assert!(ro[2] == 99);

    // 2. Two-hop Deref / DerefMut chain (OuterBuf -> InnerBuf -> [u32]) + all 6 range forms
    let mut outer = OuterBuf { inner: InnerBuf { data: [10, 20, 30, 40] } };
    let borrowed = &outer.inner;
    assert_eq!(borrowed.len(), 4);
    let slice = borrowed.deref();
    assert_eq!((&slice).len(), 4);
    assert!(outer[0] == 10 && outer[3] == 40);
    outer[1] = 25;
    outer[2] += 5;
    assert!(outer[1] == 25 && outer[2] == 35);
    assert!(&outer[1..3] == [25u32, 35u32]);
    let r_std = 1usize..3usize;
    let r_inc = 1usize..=2usize;
    let r_from = 2usize..;
    let r_to = ..2usize;
    let r_to_inc = ..=1usize;
    let r_full = ..;
    assert!(&outer[r_std] == [25u32, 35u32]);
    assert!(&outer[r_inc] == [25u32, 35u32]);
    assert!(&outer[r_from] == [35u32, 40u32]);
    assert!(&outer[r_to] == [10u32, 25u32]);
    assert!(&outer[r_to_inc] == [10u32, 25u32]);
    assert!(&outer[r_full] == [10u32, 25u32, 35u32, 40u32]);

    let words: Vec<u32> = Vec::new();
    let mut wrapped = OuterBuf { inner: OuterBuf { inner: words } };
    wrapped.extend([10u32, 20u32]);
    wrapped.extend_from_slice(&[30u32, 40u32]);
    wrapped.as_mut_slice()[0] = 5u32;
    assert!(wrapped.as_slice() == [5u32, 20u32, 30u32, 40u32]);
    let copied = wrapped.to_vec();
    assert!(copied.as_slice() == wrapped.as_slice());

    // Deref<Target = str> and String range slicing
    let sw = StrWrap { raw: "abcdef" };
    assert!(&sw[1..4] == "bcd");
    let sr = 2usize..5usize;
    assert!(&sw[sr] == "cde");
    let owned = String::from("hello world");
    assert!(&owned[0..5] == "hello");
    let sr2 = 6usize..11usize;
    assert!(&owned[sr2] == "world");

    // Character sets and predicates match Unicode scalars, stopping at the first hit.
    let text = "éλz";
    let choices = ['x', 'λ'];
    assert!(text.contains(choices));
    assert!(text.contains(&choices[..]));
    assert!(!text.contains(['x', 'y']));
    assert!(text.starts_with(['a', 'é']));
    assert!(!text.starts_with(choices));
    assert!("zλ".ends_with(choices));
    assert!("é".contains('é'));
    assert!(!"é".contains('Ã'));
    assert!(text.contains("λz") && text.contains(""));
    let mut calls = 0usize;
    let target = 'λ';
    assert!(text.contains(|ch| { calls += 1; ch == target }));
    assert_eq!(calls, 2usize);
    assert!(!"".contains(|_: char| true));
    assert!(!text.contains(|ch: char| ch.is_ascii_digit()));

    // 3. Nested ref indexing / range slicing (&&[u8], &&str, .windows(2), .iter())
    let parts: [&[u8]; 2] = [b"alpha", b"beta"];
    let mut total_tail = 0usize;
    for s in parts.iter() {
        let tail = &s[1..];
        total_tail += tail.len();
        assert!(s[0] == b'a' || s[0] == b'b');
    }
    assert!(total_tail == 7);
    let nums: [u32; 4] = [1, 2, 2, 3];
    let nums_slice: &[u32] = &nums[..];
    let diffs = nums_slice.windows(2).filter(|p| p[0] != p[1]).count();
    assert!(diffs == 2);
    let s1: &str = "blaze";
    let s2: &&str = &s1;
    assert!(&s2[1..4] == "laz");

    // 4. Slice-vs-array, cross-ref, and String/&str equality
    let packet: &[u8] = b"BLAZE001HEAD\0\0\0\0";
    assert!(packet[..8] == MAGIC8);
    assert!(!(packet[..8] != MAGIC8));
    assert!(MAGIC8 == packet[..8]);
    assert!(&packet[8..12] == MAGIC4);
    assert!(MAGIC4 == &packet[8..12]);
    assert!(packet[8..12] == b"HEAD");
    assert!(packet[12..16] == [0; 4]);
    assert!(packet[..4] != [0; 4]);
    let arr4: [u8; 4] = *b"HEAD";
    assert!(MAGIC4 == arr4);
    assert!(arr4 == MAGIC4);
    let mut mbytes: [u8; 4] = *b"HEAD";
    let mslice: &mut [u8] = &mut mbytes[..];
    assert!(mslice == &packet[8..12]);
    assert!(mslice == MAGIC4);
    assert!(mslice == arr4);

    // Cross-ref scalars & structs
    let x = 42u32;
    let rx = &x;
    let rrx = &rx;
    let mut mx = 42u32;
    let rmx = &mut mx;
    assert!(rx == x);
    assert!(x == rx);
    assert!(rrx == rx);
    assert!(rx == rrx);
    assert!(rmx == rx);
    assert!(rx == rmx);

    let p1 = Pair { a: 3, b: 4 };
    let mut p2 = Pair { a: 3, b: 4 };
    let p3 = Pair { a: 3, b: 5 };
    let rp1 = &p1;
    let rrp1 = &rp1;
    let rmp2 = &mut p2;
    assert!(rp1 == p1);
    assert!(p1 == rp1);
    assert!(rrp1 == rp1);
    assert!(rmp2 == rp1);
    assert!(rp1 != p3);

    // Nested array slice vs array-of-arrays (strict C99 const-pointer cast)
    let rows_arr: [[u32; 2]; 2] = [[1u32, 2u32], [3u32, 4u32]];
    let rows_slice: &[[u32; 2]] = &rows_arr[..];
    assert!(rows_slice == [[1u32, 2u32], [3u32, 4u32]]);
    assert!(rows_slice != [[1u32, 2u32], [3u32, 5u32]]);

    // String / &str / &String / &&str comparisons (equal AND unequal!)
    let other_same = String::from("hello world");
    let other_diff = String::from("hello blaze");
    assert!(owned == "hello world");
    assert!("hello world" == owned);
    assert!(&owned == "hello world");
    assert!("hello world" == &owned);
    assert!(owned == other_same);
    assert!(owned != other_diff);
    assert!(&owned != &other_diff);
    assert!(s2 == "blaze");
    assert!("blaze" == s2);
    let owned_bang = String::from("hello world!");
    assert!(owned_bang == "hello world!");
    assert!(owned_bang != other_same);
}
