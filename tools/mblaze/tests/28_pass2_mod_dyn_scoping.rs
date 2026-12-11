//! End-to-end regression test for Lane A+C-fast (Pass 2a/2b module resolution,
//! generic `dyn Trait<Arg>` vtables/dispatch, and cross-module/prelude scoping):
//! 1. Cluster 2a: `pub mod X; pub use X::{TraitA, X};` self-named re-export without cycle.
//! 2. Cluster 2b: `#[cfg(test)] std::thread_local! { ... }` skipped cleanly before
//!    `#[cfg(not(test))] pub fn on(...)` + `use crate::plant::{self, Plant}; plant::on(...)`.
//! 3. Cluster 5:  Generic `dyn DagOutputs<T>` specialized to two distinct concrete types
//!    (`&dyn DagOutputs<i64>` and `&dyn DagOutputs<Pair>`) with live vtable dispatch.
//! 4. Cluster 4a: Module-scoped `own_vec::Vec<T, A>` (2-param struct) vs `own_cap::Vec<T>`
//!    (1-param alias) vs `alloc::vec::Vec<T>` (prelude).
//! 5. Cluster 4b: Local 0-param `enum Cell` shadowing prelude `core::cell::Cell<T>`, while
//!    explicit `core::cell::Cell<usize>` still resolves to prelude.
//! 6. Cluster 4c: Root `pub type Text = i64;` never shadowing `doc::Text` struct or `Text::EMPTY`.
//! 7. Cluster 4d: Method turbofish `Header::of::<Erased<DummyAlloc>>()` on a 0-generic struct.

// --- Cluster 4c: root type alias `Text` vs submodule struct `doc::Text` ---
pub type Text = i64;

pub mod doc {
    #[derive(Clone, Copy)]
    pub struct Text {
        pub at: usize,
        pub len: usize,
    }

    impl Text {
        pub const EMPTY: Text = Text { at: 0, len: 0 };

        pub fn span_len(&self) -> usize {
            self.at + self.len
        }
    }
}

// --- Cluster 2a: `pub mod relate; pub use relate::{Owner, relate};` ---
pub mod relate {
    pub trait Owner {
        fn weight(&self) -> i64;
    }

    pub fn relate(x: i64) -> i64 {
        x * 3
    }
}

pub use relate::{Owner, relate};

mod lower {
    use crate::relate::Owner;

    pub struct CallOwner {
        pub w: i64,
    }

    impl Owner for CallOwner {
        fn weight(&self) -> i64 {
            self.w + 1
        }
    }

    pub fn call_via_root_reexport() -> i64 {
        crate::relate(7)
    }
}

// --- Cluster 2b: `#[cfg(test)] std::thread_local! { ... }` + `use crate::plant::{self, Plant};` ---
mod plant {
    #[derive(Clone, Copy, PartialEq, Eq)]
    pub enum Plant {
        DropByte,
    }

    #[cfg(test)]
    std::thread_local! {
        static PLANTED: core::cell::Cell<u64> = const { core::cell::Cell::new(0) };
    }

    #[cfg(test)]
    pub fn on(_p: Plant) -> bool {
        true
    }

    #[cfg(not(test))]
    pub fn on(_p: Plant) -> bool {
        false
    }
}

mod codec {
    use crate::plant::{self, Plant};

    pub fn encode_len(n: usize) -> usize {
        if n == 10 && plant::on(Plant::DropByte) {
            n - 1
        } else {
            n
        }
    }
}

// --- Cluster 5: Generic `dyn DagOutputs<T>` specialized to two distinct concrete types ---
#[derive(Clone, Copy)]
pub struct Pair {
    pub a: i64,
    pub b: i64,
}

pub trait DagOutputs<T> {
    fn get(&self, idx: usize) -> Option<&T>;
}

struct SeqOutputs<'a, T> {
    slots: &'a [Option<T>],
}

impl<T> DagOutputs<T> for SeqOutputs<'_, T> {
    fn get(&self, idx: usize) -> Option<&T> {
        if idx < self.slots.len() {
            match &self.slots[idx] {
                Some(v) => Some(v),
                None => None,
            }
        } else {
            None
        }
    }
}

struct I64Reader<'a> {
    completed: &'a dyn DagOutputs<i64>,
}

impl I64Reader<'_> {
    fn read_sum(&self, a: usize, b: usize) -> i64 {
        let x = match self.completed.get(a) {
            Some(v) => *v,
            None => 0,
        };
        let y = match self.completed.get(b) {
            Some(v) => *v,
            None => 0,
        };
        x + y
    }
}

struct PairReader<'a> {
    completed: &'a dyn DagOutputs<Pair>,
}

impl PairReader<'_> {
    fn read_pair(&self, idx: usize) -> i64 {
        match self.completed.get(idx) {
            Some(p) => p.a * 10 + p.b,
            None => -1,
        }
    }
}

// --- Cluster 4b: local 0-param `enum Cell` shadowing prelude `Cell<T>` ---
mod layout {
    #[derive(Clone, Copy)]
    pub enum Cell {
        Plain(i64),
        Special(i64),
    }

    pub fn eval_cell(c: Cell) -> i64 {
        let counter: core::cell::Cell<usize> = core::cell::Cell::new(5usize);
        let base = counter.get() as i64;
        match c {
            Cell::Plain(v) => v + base,
            Cell::Special(v) => v * 2 + base,
        }
    }
}

// --- Cluster 4a: `own_vec::Vec<T, A>` vs `own_cap::Vec<T>` vs `alloc::vec::Vec<T>` ---
#[derive(Clone, Copy)]
pub struct DummyAlloc {
    pub tag: usize,
}

mod own_vec {
    pub struct Vec<T, A> {
        pub val: T,
        pub alloc: A,
    }
}

mod own_cap {
    pub struct VecIdx<T, I> {
        pub val: T,
        pub idx: I,
    }
    pub type Vec<T> = VecIdx<T, usize>;
}

mod vec_user {
    use crate::DummyAlloc;
    use crate::own_cap::Vec as CapVec;
    use crate::own_vec::Vec as OwnVec;

    pub fn check_vecs() -> i64 {
        let a: OwnVec<i64, DummyAlloc> = OwnVec { val: 11, alloc: DummyAlloc { tag: 2 } };
        let b: CapVec<i64> = CapVec { val: 22, idx: 3usize };
        let mut p: alloc::vec::Vec<i64> = alloc::vec::Vec::new();
        p.push(4);
        a.val + (a.alloc.tag as i64) + b.val + (b.idx as i64) + p.as_slice()[0]
    }
}

// --- Cluster 4d: Method turbofish `Header::of::<Erased<A>>()` on 0-generic struct ---
pub trait Headed {
    fn magic() -> usize;
}

pub struct Header {
    pub magic: usize,
}

impl Header {
    pub const fn of<T: Headed>() -> Header {
        Header { magic: T::magic() }
    }
}

pub struct Erased<A> {
    pub header: Header,
    pub inner: A,
}

impl<A> Headed for Erased<A> {
    fn magic() -> usize {
        77usize
    }
}

impl<A> Erased<A> {
    pub fn new(inner: A) -> Erased<A> {
        Erased { header: Header::of::<Erased<A>>(), inner }
    }
}

fn main() {
    // 1. Cluster 2a
    let co = lower::CallOwner { w: 12 };
    let r2a = co.weight() + lower::call_via_root_reexport() + relate(2);
    if r2a != 13 + 21 + 6 {
        panic!("cluster 2a mismatch");
    }

    // 2. Cluster 2b
    if codec::encode_len(10) != 10 {
        panic!("cluster 2b mismatch");
    }

    // 3. Cluster 5 (two distinct generic `dyn DagOutputs<T>` specializations)
    let nums: [Option<i64>; 3] = [Some(10), None, Some(32)];
    let seq_i64 = SeqOutputs { slots: &nums };
    let r_i64 = I64Reader { completed: &seq_i64 };
    if r_i64.read_sum(0, 2) != 42 || r_i64.read_sum(1, 5) != 0 {
        panic!("cluster 5 i64 dyn mismatch");
    }

    let pairs: [Option<Pair>; 2] = [Some(Pair { a: 4, b: 7 }), None];
    let seq_pair = SeqOutputs { slots: &pairs };
    let r_pair = PairReader { completed: &seq_pair };
    if r_pair.read_pair(0) != 47 || r_pair.read_pair(1) != -1 {
        panic!("cluster 5 pair dyn mismatch");
    }

    // 4. Cluster 4a (2-param OwnVec + 1-param CapVec alias + alloc::vec::Vec)
    let r4a = vec_user::check_vecs();
    if r4a != 42 {
        panic!("cluster 4a vec scoping mismatch");
    }

    // 5. Cluster 4b
    let c_plain = layout::eval_cell(layout::Cell::Plain(10));
    let c_spec = layout::eval_cell(layout::Cell::Special(4));
    if c_plain != 15 || c_spec != 13 {
        panic!("cluster 4b cell shadowing mismatch");
    }

    // 6. Cluster 4c
    let root_text: Text = 99;
    let doc_text = doc::Text::EMPTY;
    if root_text != 99 || doc_text.span_len() != 0 {
        panic!("cluster 4c text alias mismatch");
    }

    // 7. Cluster 4d
    let er = Erased::new(DummyAlloc { tag: 9 });
    if er.header.magic != 77 || er.inner.tag != 9 {
        panic!("cluster 4d turbofish mismatch");
    }

    println!(
        "mod2a={} plant={} dyn={}/{} vec={} cell={}/{} text={}/{} turbo={}",
        r2a,
        codec::encode_len(10),
        r_i64.read_sum(0, 2),
        r_pair.read_pair(0),
        r4a,
        c_plain,
        c_spec,
        root_text,
        doc_text.span_len(),
        er.header.magic,
    );
}
