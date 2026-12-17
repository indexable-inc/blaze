//! A program's imported symbols: every outside function an `extern "C"` block declares and the
//! program calls, named once ([`Imports::intern`]) and resolved once for the whole program
//! ([`Imports::resolve`]), before any code runs. A symbol the process lacks stops the run
//! with an error naming it ([`Absent`]); nothing is looked up lazily, retried, or bound to a
//! stand-in.
//!
//! The lookup is passed in (sans-IO): the launcher gives `dlsym(RTLD_DEFAULT, name)` (the
//! symbol as written, no leading underscore: `dlsym` adds Mach-O's), a test a table.

use core::alloc::Allocator;
use core::fmt;

use blaze_typeck::StableHasher;

use crate::instance::IndexSlots;

/// An imported symbol of the program: its row in [`Imports`], in the order first named.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct SymbolId(pub u32);

/// A name that cannot be a symbol.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BadName {
    Empty,
    /// A NUL byte: `dlsym` reads a C string.
    Nul,
    /// More than 4 GiB of names.
    TooMany,
}

impl fmt::Display for BadName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            BadName::Empty => "an imported symbol with an empty name",
            BadName::Nul => "an imported symbol whose name holds a NUL byte",
            BadName::TooMany => "the program's imported symbol names pass 4 GiB",
        })
    }
}

impl core::error::Error for BadName {}

/// Symbols the process does not have: the first by id, and how many others.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Absent<'i> {
    pub name: &'i str,
    pub others: u32,
}

impl fmt::Display for Absent<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "the program imports `{}`, which no loaded library defines", self.name)?;
        if self.others > 0 {
            write!(f, " ({} more imported symbols are absent)", self.others)?;
        }
        Ok(())
    }
}

impl core::error::Error for Absent<'_> {}

struct ImportRow {
    start: u32,
    end: u32,
    hash: u64,
}

impl ImportRow {
    fn bytes<'a>(&self, text: &'a [u8]) -> Option<&'a [u8]> {
        let (Ok(start), Ok(end)) = (usize::try_from(self.start), usize::try_from(self.end)) else {
            return None;
        };
        text.get(start..end)
    }

    fn name<'a>(&self, text: &'a [u8]) -> Option<&'a str> {
        let Ok(name) = core::str::from_utf8(self.bytes(text)?) else {
            return None;
        };
        Some(name)
    }
}

/// The names, each once.
pub struct Imports<A: Allocator> {
    text: Vec<u8, A>,
    /// Each symbol's name in `text`.
    rows: Vec<ImportRow, A>,
    /// Name lookup independent of insertion order. Rows never move to maintain sorting.
    index: IndexSlots<A>,
}

/// Every symbol's address, by id.
pub struct Resolved<A: Allocator> {
    addrs: Vec<u64, A>,
}

impl<A: Allocator> Resolved<A> {
    /// Returns zero for an unknown ID. Resolution rejects zero addresses.
    pub fn get(&self, id: SymbolId) -> u64 {
        self.addrs.get(blaze_own::blaze_int::idx(id.0)).copied().unwrap_or(0)
    }
}

impl<A: Allocator + Copy> Imports<A> {
    pub fn new_in(alloc: A) -> Imports<A> {
        Imports { text: Vec::new_in(alloc), rows: Vec::new_in(alloc), index: IndexSlots::new_in(alloc) }
    }

    pub fn len(&self) -> usize {
        self.rows.len()
    }

    pub fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    /// Returns the empty string for an invalid ID or malformed row.
    /// Interned names are always nonempty.
    pub fn name(&self, id: SymbolId) -> &str {
        let row = match usize::try_from(id.0) {
            Ok(i) => self.rows.get(i),
            Err(_) => None,
        };
        row.and_then(|r| r.name(&self.text)).unwrap_or("")
    }

    /// `name`'s id, the same for the same name.
    pub fn intern(&mut self, name: &str) -> Result<SymbolId, BadName> {
        if name.is_empty() {
            return Err(BadName::Empty);
        }
        if name.as_bytes().contains(&0) {
            return Err(BadName::Nul);
        }
        let hash = StableHasher::new("blaze-build import").bytes(name.as_bytes()).finish();
        if let Some(i) = self.index.find_by(&self.rows, hash, |row| {
            row.hash == hash && row.bytes(&self.text) == Some(name.as_bytes())
        }) {
            return u32::try_from(i).map(SymbolId).map_err(|_| BadName::TooMany);
        }
        let start = u32::try_from(self.text.len()).map_err(|_| BadName::TooMany)?;
        let len = u32::try_from(name.len()).map_err(|_| BadName::TooMany)?;
        let end = start.checked_add(len).ok_or(BadName::TooMany)?;
        let i = self.rows.len();
        let id = SymbolId(u32::try_from(i).map_err(|_| BadName::TooMany)?);
        self.text.extend_from_slice(name.as_bytes());
        self.rows.push(ImportRow { start, end, hash });
        self.index.record_push(&self.rows, i, hash, |row| row.hash);
        Ok(id)
    }

    /// Every symbol's address, `lookup` asked once per symbol in id order; the absent named.
    pub fn resolve<B: Allocator>(&self, mut lookup: impl FnMut(&str) -> Option<u64>, alloc: B) -> Result<Resolved<B>, Absent<'_>> {
        let mut addrs = Vec::with_capacity_in(self.rows.len(), alloc);
        let mut absent: Option<Absent<'_>> = None;
        for i in (0..=u32::MAX).take(self.rows.len()) {
            let name = self.name(SymbolId(i));
            let address = if name.is_empty() { None } else { lookup(name) };
            match address {
                None | Some(0) => match &mut absent {
                    Some(a) => a.others += 1,
                    None => absent = Some(Absent { name, others: 0 }),
                },
                Some(addr) => addrs.push(addr),
            }
        }
        match absent {
            Some(a) => Err(a),
            None => Ok(Resolved { addrs }),
        }
    }
}

#[cfg(test)]
mod tests {
    use core::cell::Cell;

    use blaze_own::testing::TestHeap;

    use super::{Absent, BadName, Imports, SymbolId};

    #[test]
    fn reverse_order_names_keep_their_ids_across_index_growth() {
        let mut i = Imports::new_in(TestHeap);
        let spelling = |n: u8| [b'a' + (n >> 4), b'a' + (n & 15)];
        for n in (0..=255u8).rev() {
            let bytes = spelling(n);
            assert_eq!(i.intern(core::str::from_utf8(&bytes).unwrap()), Ok(SymbolId(u32::from(255 - n))));
        }
        for n in 0..=255u8 {
            let bytes = spelling(n);
            let name = core::str::from_utf8(&bytes).unwrap();
            let id = SymbolId(u32::from(255 - n));
            assert_eq!(i.name(id), name);
            assert_eq!(i.intern(name), Ok(id));
        }
        assert_eq!(i.len(), 256);
        let Err(e) = i.resolve(|_| Some(0), TestHeap) else { panic!("resolved null") };
        assert_eq!(e, Absent { name: "pp", others: 255 });
    }

    #[test]
    fn each_name_is_one_symbol_resolved_once() {
        let mut i = Imports::new_in(TestHeap);
        let write = i.intern("write").unwrap();
        let exit = i.intern("exit").unwrap();
        assert_eq!(i.intern("write"), Ok(write), "a name named twice is one symbol");
        assert_eq!((write, exit, i.len()), (SymbolId(0), SymbolId(1), 2));
        let asked = Cell::new(0);
        let r = i
            .resolve(
                |n| {
                    asked.set(asked.get() + 1);
                    match n {
                        "write" => Some(0x1000),
                        "exit" => Some(0x2000),
                        _ => None,
                    }
                },
                TestHeap,
            )
            .unwrap();
        assert_eq!((r.get(write), r.get(exit), asked.get()), (0x1000, 0x2000, 2), "one lookup per symbol");
        assert_eq!(i.intern(""), Err(BadName::Empty));
        assert_eq!(i.intern("a\0b"), Err(BadName::Nul));
    }

    #[test]
    fn an_absent_symbol_is_refused_by_name() {
        let mut i = Imports::new_in(TestHeap);
        for n in ["write", "blaze_absent_one", "blaze_absent_two"] {
            i.intern(n).unwrap();
        }
        let Err(e) = i.resolve(|n| (n == "write").then_some(8), TestHeap) else { panic!("resolved") };
        assert_eq!(e, Absent { name: "blaze_absent_one", others: 1 });
        assert_eq!(e.to_string(), "the program imports `blaze_absent_one`, which no loaded library defines (1 more imported symbols are absent)");
    }
}
