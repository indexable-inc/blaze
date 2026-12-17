mod kinds {
    pub enum Kind {
        Plain,
        Wrapped(Marker),
    }

    pub enum Marker {
        Named,
    }
}

mod tokens {
    pub enum Kind {
        First,
        Last,
    }

    pub enum Tree<'a> {
        Leaf,
        Pair { left: &'a Self, right: &'a Self },
        Child(&'a Self),
    }
}

mod indices {
    use crate::tokens::Kind;

    impl Kind {
        pub const fn index(self) -> usize {
            match self {
                Self::First => 0,
                Self::Last => 1,
            }
        }
    }
}

const TOKEN_COUNT: usize = tokens::Kind::Last.index() + 1;
const FLAGS: [bool; TOKEN_COUNT] = [true, false];

fn parsed(digits: &str) -> Option<u32> {
    Some(digits.parse::<u32>().unwrap_or(u32::MAX))
}

struct Row {
    name: &'static str,
    values: [u16; 2],
}

struct Metadata<T>(core::marker::PhantomData<T>);

impl<T: 'static> Metadata<T> {
    const COUNT: usize = core::any::TypeId::of::<T>().fields(0);

    const fn lengths<const N: usize>() -> usize {
        let mut lengths = [0usize; N];
        let mut remaining: &mut [usize] = &mut lengths;
        let mut i = 0;
        while let [slot, rest @ ..] = remaining {
            *slot = core::any::TypeId::of::<T>().field(0, i).name().len();
            remaining = rest;
            i += 1;
        }
        lengths[0] + lengths[1]
    }
}

struct SizedBy<const N: usize>([u8; N]);

const fn total<T: 'static, const N: usize>(extra: usize) -> usize {
    Metadata::<T>::lengths::<N>() + extra
}

impl Row {
    const WIDTH: usize = total::<Self, { Metadata::<Self>::COUNT }>(1);
}

#[repr(u16)]
enum Tag {
    Last = 9,
}

const fn tag() -> usize {
    unsafe { core::mem::transmute::<Tag, u16>(Tag::Last) as usize }
}

const fn make_row() -> Row {
    Row { values: [4, 9], name: "row" }
}

const ROW: Row = make_row();
const NAME: &str = ROW.name;
const VALUE: u16 = ROW.values[1];
const KIND: kinds::Kind = kinds::Kind::Wrapped(kinds::Marker::Named);

const fn grid() -> [[u32; 2]; 2] {
    let mut cells = [[0u32; 2]; 2];
    let mut rows: &mut [[u32; 2]] = &mut cells;
    let mut counter = 0u32;
    while let [row, tail @ ..] = rows {
        let mut slots: &mut [u32] = row;
        while let [slot, rest @ ..] = slots {
            counter += 1;
            *slot = counter;
            slots = rest;
        }
        rows = tail;
    }
    cells
}

const GRID: [[u32; 2]; 2] = grid();

fn main() -> i32 {
    if !FLAGS[0] || FLAGS[1] {
        return 4;
    }
    if parsed("27") != Some(27u32) || parsed("bad") != Some(u32::MAX) {
        return 5;
    }
    assert_eq!(GRID[0][1], 2u32);
    assert_eq!(GRID[1][0], 3u32);
    const TOTAL: usize = tag() + 1;
    let wider: SizedBy<{ Row::WIDTH }> = SizedBy([0; 11]);
    assert_eq!(wider.0.len(), 11);
    let row: SizedBy<{ Metadata::<Row>::lengths::<{ Metadata::<Row>::COUNT }>() }> =
        SizedBy([0; TOTAL]);
    if row.0.len() != 10 || core::any::TypeId::of::<Row>().field(0, 1).name() != "values" {
        return 3;
    }
    if NAME.len() != 3 || VALUE != 9 {
        return 1;
    }
    match KIND {
        kinds::Kind::Wrapped(kinds::Marker::Named) => 0,
        kinds::Kind::Plain => 2,
    }
}
