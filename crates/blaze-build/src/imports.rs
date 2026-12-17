//! A program's imported symbols: every outside function an `extern "C"` block declares and the
//! program calls, named once ([`Imports::intern`]) and resolved once for the whole program
//! ([`Imports::resolve`]), before any code runs. A symbol the process lacks stops the run
//! with an error naming it ([`Absent`]); nothing is looked up lazily, retried, or bound to a
//! stand-in.
//!
//! The lookup is passed in (sans-IO): the launcher gives `dlsym(RTLD_DEFAULT, name)` (the
//! symbol as written, no leading underscore: `dlsym` adds Mach-O's), a test a table.

use core::fmt;

use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, AllocFailure};
use blaze_typeck::StableHasher;

use crate::guarded::{Guarded, guard};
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
    Memory(AllocFailure),
}

impl fmt::Display for BadName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            BadName::Memory(error) => return write!(f, "imported symbol: {error}"),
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

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ResolveError<'i> {
    Absent(Absent<'i>),
    Memory(AllocFailure),
}

impl fmt::Display for ResolveError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Absent(error) => fmt::Display::fmt(error, f),
            Self::Memory(error) => write!(f, "import addresses: {error}"),
        }
    }
}

impl core::error::Error for ResolveError<'_> {}

struct ImportRow {
    start: u32,
    end: u32,
    hash: u64,
}

impl ImportRow {
    fn name<'a>(&self, text: &'a str) -> Option<&'a str> {
        let (Ok(start), Ok(end)) = (usize::try_from(self.start), usize::try_from(self.end)) else {
            return None;
        };
        text.get(start..end)
    }
}

/// The names, each once.
pub struct Imports<'a> {
    text: Guarded<'a, String>,
    /// Each symbol's name in `text`.
    rows: Guarded<'a, Vec<ImportRow>>,
    /// Name lookup independent of insertion order. Rows never move to maintain sorting.
    index: IndexSlots<Alloc<'a>>,
}

/// Every symbol's address, by id.
pub struct Resolved<'a> {
    addrs: Guarded<'a, Vec<u64>>,
}

impl Resolved<'_> {
    /// Returns zero for an unknown ID. Resolution rejects zero addresses.
    pub fn get(&self, id: SymbolId) -> u64 {
        self.addrs.0.get(blaze_own::blaze_int::idx(id.0)).copied().unwrap_or(0)
    }
}

impl<'a> Imports<'a> {
    pub fn new_in(alloc: Alloc<'a>) -> Imports<'a> {
        Imports { text: guard(String::new(), alloc), rows: guard(Vec::new(), alloc), index: IndexSlots::new_in(alloc) }
    }

    pub fn len(&self) -> usize {
        self.rows.0.len()
    }

    pub fn is_empty(&self) -> bool {
        self.rows.0.is_empty()
    }

    /// Returns the empty string for an invalid ID or malformed row.
    /// Interned names are always nonempty.
    pub fn name(&self, id: SymbolId) -> &str {
        let row = match usize::try_from(id.0) {
            Ok(i) => self.rows.0.get(i),
            Err(_) => None,
        };
        row.and_then(|r| r.name(&self.text.0)).unwrap_or("")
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
        if let Some(i) = self.index.find_by(&self.rows.0, hash, |row| {
            row.hash == hash && row.name(&self.text.0) == Some(name)
        }) {
            return u32::try_from(i).map(SymbolId).map_err(|_| BadName::TooMany);
        }
        let start = u32::try_from(self.text.0.len()).map_err(|_| BadName::TooMany)?;
        let len = u32::try_from(name.len()).map_err(|_| BadName::TooMany)?;
        let end = start.checked_add(len).ok_or(BadName::TooMany)?;
        let i = self.rows.0.len();
        let id = SymbolId(u32::try_from(i).map_err(|_| BadName::TooMany)?);
        with alloc = self.text.1 {
            self.rows.0.try_reserve(1).map_err(BadName::Memory)?;
            self.text.0.try_push_str(name).map_err(BadName::Memory)?;
            self.rows.0.push(ImportRow { start, end, hash });
        }
        self.index.record_push(&self.rows.0, i, hash, |row| row.hash);
        Ok(id)
    }

    /// Every symbol's address, `lookup` asked once per symbol in id order; the absent named.
    pub fn resolve<'b>(&self, mut lookup: impl FnMut(&str) -> Option<u64>, alloc: Alloc<'b>) -> Result<Resolved<'b>, ResolveError<'_>> {
        let mut addrs = with alloc = alloc {
            guard(Vec::try_with_capacity(self.rows.0.len()).map_err(ResolveError::Memory)?, alloc)
        };
        let mut absent: Option<Absent<'_>> = None;
        for i in (0..=u32::MAX).take(self.rows.0.len()) {
            let name = self.name(SymbolId(i));
            let address = if name.is_empty() { None } else { lookup(name) };
            match address {
                None | Some(0) => match &mut absent {
                    Some(a) => a.others += 1,
                    None => absent = Some(Absent { name, others: 0 }),
                },
                Some(addr) => with alloc = alloc { addrs.0.push(addr) },
            }
        }
        match absent {
            Some(a) => Err(ResolveError::Absent(a)),
            None => Ok(Resolved { addrs }),
        }
    }
}

#[cfg(test)]
mod tests {
    use core::cell::Cell;

    use blaze_own::testing::heap;

    use super::{Absent, BadName, Imports, ResolveError, SymbolId};

    #[test]
    fn reverse_order_names_keep_their_ids_across_index_growth() {
        let h = heap();
        let mut i = Imports::new_in(h.alloc());
        let spelling = |n: u8| [b'a' + (n >> 4), b'a' + (n & 15)];
        for n in (0..=255u8).rev() {
            let bytes = spelling(n);
            let Ok(name) = core::str::from_utf8(&bytes) else { panic!("invalid spelling for {n}") };
            assert_eq!(i.intern(name), Ok(SymbolId(u32::from(255 - n))));
        }
        for n in 0..=255u8 {
            let bytes = spelling(n);
            let Ok(name) = core::str::from_utf8(&bytes) else { panic!("invalid spelling for {n}") };
            let id = SymbolId(u32::from(255 - n));
            assert_eq!(i.name(id), name);
            assert_eq!(i.intern(name), Ok(id));
        }
        assert_eq!(i.len(), 256);
        let Err(ResolveError::Absent(e)) = i.resolve(|_| Some(0), h.alloc()) else { panic!("resolved null") };
        assert_eq!(e, Absent { name: "pp", others: 255 });
    }

    #[test]
    fn each_name_is_one_symbol_resolved_once() {
        let h = heap();
        let mut i = Imports::new_in(h.alloc());
        let Ok(write) = i.intern("write") else { panic!("failed to intern write") };
        let Ok(exit) = i.intern("exit") else { panic!("failed to intern exit") };
        assert_eq!(i.intern("write"), Ok(write), "a name named twice is one symbol");
        assert_eq!((write, exit, i.len()), (SymbolId(0), SymbolId(1), 2));
        let asked = Cell::new(0);
        let r = match i
            .resolve(
                |n| {
                    asked.set(asked.get() + 1);
                    match n {
                        "write" => Some(0x1000),
                        "exit" => Some(0x2000),
                        _ => None,
                    }
                },
                h.alloc(),
            )
        {
            Ok(resolved) => resolved,
            Err(err) => panic!("symbol resolution failed: {err:?}"),
        };
        assert_eq!((r.get(write), r.get(exit), asked.get()), (0x1000, 0x2000, 2), "one lookup per symbol");
        let Ok(symbol) = i.intern("café") else { panic!("failed to intern café") };
        assert_eq!(i.name(symbol), "café");
        assert_eq!(i.intern("café"), Ok(symbol));
        assert_eq!(i.intern(""), Err(BadName::Empty));
        assert_eq!(i.intern("a\0b"), Err(BadName::Nul));
    }

    #[test]
    fn an_absent_symbol_is_refused_by_name() {
        let h = heap();
        let mut i = Imports::new_in(h.alloc());
        for n in ["write", "blaze_absent_one", "blaze_absent_two"] {
            if let Err(err) = i.intern(n) {
                panic!("failed to intern {n}: {err:?}");
            }
        }
        let Err(ResolveError::Absent(e)) = i.resolve(|n| (n == "write").then_some(8), h.alloc()) else { panic!("resolved") };
        assert_eq!(e, Absent { name: "blaze_absent_one", others: 1 });
        assert_eq!(e.to_string(), "the program imports `blaze_absent_one`, which no loaded library defines (1 more imported symbols are absent)");
    }
}
