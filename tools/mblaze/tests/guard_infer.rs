use core::ops::{Deref, DerefMut};

struct Rows<T> {
    first: Option<T>,
}

impl<T> Rows<T> {
    fn empty() -> Self {
        Self { first: None }
    }

    fn push(&mut self, value: T) {
        self.first = Some(value);
    }
}

struct Owner<V, F: FnOnce(V)> {
    value: V,
    cleanup: F,
}

impl<V, F: FnOnce(V)> Deref for Owner<V, F> {
    type Target = V;
    fn deref(&self) -> &V { &self.value }
}

impl<V, F: FnOnce(V)> DerefMut for Owner<V, F> {
    fn deref_mut(&mut self) -> &mut V { &mut self.value }
}

fn wrap<T>(value: Rows<T>, tag: u8) -> Owner<Rows<T>, impl FnOnce(Rows<T>)> {
    Owner { value, cleanup: move |_| { assert!(tag == 1); } }
}

fn empty_rows<T>() -> Owner<Rows<T>, impl FnOnce(Rows<T>)> {
    wrap(Rows::<T>::empty(), 1)
}

fn empty_vec<T>() -> Owner<Vec<T>, impl FnOnce(Vec<T>)> {
    Owner { value: Vec::<T>::new(), cleanup: |_| {} }
}

struct Reader;

impl Reader {
    fn accepts(&self, i: usize, value: Option<(u16, u8)>) -> bool {
        i == 0 && value.is_none()
    }

    fn check(&self) {
        let mut rows = empty_vec();
        rows.push(None);
        for (i, &value) in rows.iter().enumerate() {
            assert!(self.accepts(i, value));
        }
    }
}

struct Index<K, A> {
    key: Option<K>,
    alloc: A,
}

impl<K, A> Index<K, A> {
    fn create(alloc: A, _: bool) -> Self { Self { key: None, alloc } }
    fn explicit(alloc: A, _: bool) -> Index<K, A> { Index { key: None, alloc } }
}

struct Table<'a, A> {
    index: Index<usize, A>,
    rows: &'a mut Rows<(u16, bool)>,
}

struct Pair<'a, A>(Index<usize, A>, &'a mut Rows<u32>);

mod packets {
    fn filled<const N: usize>(value: u8) -> ([u8; N], u8) {
        ([value; N], value)
    }

    pub enum Packet {
        Small { bytes: [u8; 3], tag: u8 },
        Large { data: [u8; 7], tag: u8 },
    }

    impl Packet {
        pub fn small() -> Self {
            let (bytes, tag) = filled(4);
            Self::Small { bytes, tag }
        }

        pub fn large() -> Self {
            let (bytes, tag) = filled(9);
            Self::Large { data: bytes, tag }
        }
    }
}

use packets::Packet;

fn main() {
    Reader.check();
    assert!(constructor_uses() == Ok(7u8));
    assert!(match Packet::small() {
        Packet::Small { bytes, tag } => bytes.len() == 3 && bytes[2] == tag,
        Packet::Large { .. } => false,
    });
    assert!(match Packet::large() {
        Packet::Large { data, tag } => data.len() == 7 && data[6] == tag,
        Packet::Small { .. } => false,
    });

    accessor_uses();
    let mut batches = empty_rows();
    let unique = true;
    let start = 2usize;
    batches.push(unique.then_some(start..5));
    assert!(match &batches.first {
        Some(Some(range)) => range.start == 2 && range.end == 5,
        _ => false,
    });

    // The row type is known even while the index constructor needs context.
    let mut rows = wrap(Rows::empty(), 1);
    let table = Table { index: Index::create(9u8, true), rows: &mut rows };
    table.rows.first = Some((42, true));
    assert!(table.index.alloc == 9);
    assert!(rows.first == Some((42u16, true)));

    let mut numbers = wrap(Rows::empty(), 1);
    let pair = Pair(Index::create(10u16, false), &mut numbers);
    pair.1.first = Some(27);
    assert!(pair.0.alloc == 10);
    assert!(numbers.first == Some(27u32));

    let mut more = wrap(Rows::empty(), 1);
    let unsuffixed = Table { index: Index::create(9, true), rows: &mut more };
    assert!(unsuffixed.index.alloc == 9);
    let mut other = wrap(Rows::empty(), 1);
    let explicit = Pair(Index::explicit(12, false), &mut other);
    assert!(explicit.0.alloc == 12);
}

impl<T> Rows<T> {
    fn try_empty(size: usize) -> Result<Self, u8> {
        if size == 0 { return Err(1); }
        Ok(Self::empty())
    }

    fn push_slice(&mut self, values: &[T]) {
        assert!(values.is_empty());
    }
}

struct Elements<T>(Rows<T>, u8);
struct Held<V>(V, u8);
struct ListTable { slices: Held<Rows<u16>> }

fn hold<V>(value: V, tag: u8) -> Held<V> { Held(value, tag) }
fn push_byte(rows: &mut Rows<u8>) { rows.push(7); }

trait ByteOutput {
    fn write_byte(&mut self, byte: u8);
}

impl ByteOutput for Rows<u8> {
    fn write_byte(&mut self, byte: u8) { self.push(byte); }
}

fn push_output(rows: &mut impl ByteOutput) { rows.write_byte(7); }

fn push_pair(pair: &mut Held<(Rows<u32>, Rows<bool>)>) {
    (pair.0).0.push(42);
    (pair.0).1.push(true);
}

fn constructor_uses() -> Result<u8, u8> {
    let mut bytes = Rows::try_empty(1)?;
    push_output(&mut bytes);

    let mut elements = Elements(Rows::empty(), 1);
    push_byte(&mut elements.0);
    assert!(elements.0.first == bytes.first);

    let mut pair = hold((Rows::empty(), Rows::empty()), 2);
    push_pair(&mut pair);
    assert!((pair.0).0.first == Some(42u32));
    assert!((pair.0).1.first == Some(true));

    // Only the struct field constrains the element type of the empty slice.
    let mut slices = hold(Rows::empty(), 3);
    slices.0.push_slice(&[]);
    let table = ListTable { slices };
    assert!(table.slices.0.first.is_none());
    bytes.first.ok_or(2)
}

struct Panel<T, const ACTIVE: bool = true> {
    rows: Rows<T>,
}

type View<T, const ACTIVE: bool = true> = Panel<T, ACTIVE>;

impl<T, const ACTIVE: bool> Panel<T, ACTIVE> {
    fn values_mut(&mut self) -> &mut Rows<T> {
        &mut self.rows
    }
}

fn panel<T>(tag: u8) -> View<T> {
    assert!(tag == 1);
    Panel { rows: Rows::<T>::empty() }
}

fn accessor_uses() {
    let typed: View<bool> = panel(1);
    assert!(typed.rows.first.is_none());

    let mut inferred = panel(1);
    push_byte(inferred.values_mut());
    assert!(inferred.rows.first == Some(7u8));
}
