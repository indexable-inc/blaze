//! A producer's identity (decision D105, docs/v2/plan/design/producer-id.md): the code that makes
//! a kind of value, as a digest the program's entry computes once and hands down. Never a
//! version string a person bumps: a result filed by a key holds the id of the code that made it
//! (rule 52), so other code is another key and an older record is never read as a fresh answer
//! (rule 21).
//!
//! - [`Row`]: one per producer, and [`Row::Whole`] for every value no row is split out for yet.
//! - [`ProducerId<P>`]: one producer's id, typed by its marker ([`Expander`], [`Lowering`],
//!   [`BodyChecker`], [`Names`], [`CodeBuilder`]): a key that asks for the expander's id does not
//!   take the lowering's (rule 76).
//! - [`Producers`]: the table, made once at the entry ([`Producers::of_build`]: every row from
//!   the binary's id while every producing function is in the entry crate) and passed down by
//!   reference; tests make theirs with [`Producers::for_tests`]. There is no default and
//!   no global (rule 75).

use core::{fmt, hash, marker::PhantomData};

use crate::{ContentId, Hasher};

/// One producer: a row of [`Producers`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum Row {
    /// blaze-expand: what a macro call expands to.
    Expander = 0,
    /// blaze-lower and the parser under it: a body's, a signature's and an anonymous
    /// constant's lowered record.
    Lowering = 1,
    /// The body checker (blaze-typeck, blaze-solve, front2) and the mapping of its verdict to
    /// findings: a body's check record.
    BodyChecker = 2,
    /// The names solver (blaze-scope, blaze-world): a crate's scope.
    Names = 3,
    /// The code builder: a code record.
    CodeBuilder = 4,
    /// The whole binary: every value whose producer has no row of its own yet.
    Whole = 5,
    /// The file outliner and surface/owners records (`FileItems`, `Surface`, `Owners`).
    FileItems = 6,
    /// Frozen signatures and impl buckets (`Signature`, `ImplBucket`).
    Heads = 7,
    /// Workspace layout, dependency graph, fetch, given facts, and test planning (`Units`,
    /// `UnitGraph`, `Fetch`, `Given`, `Test`).
    Units = 8,
    /// Proc-macro and build-script compilation and execution (`MacroModule`, `Script`).
    Scripts = 9,
    /// Item-grained lints (`Lint`).
    Lint = 10,
    /// Native link tables and native library images (`Links`, `Native`).
    Native = 11,
}

impl Row {
    /// How many rows there are.
    pub const COUNT: usize = 12;

    /// Every row, in table order.
    pub const ALL: [Row; Row::COUNT] = [
        Row::Expander,
        Row::Lowering,
        Row::BodyChecker,
        Row::Names,
        Row::CodeBuilder,
        Row::Whole,
        Row::FileItems,
        Row::Heads,
        Row::Units,
        Row::Scripts,
        Row::Lint,
        Row::Native,
    ];

    /// How many manifest-walked rows ([`Row::FROM_SOURCE`]) there are.
    pub const FROM_SOURCE_COUNT: usize = 5;

    /// The rows a crate's `[package.metadata.blaze] producer` list may name (blaze-producers):
    /// the 5 manifest-walked compiler-stage rows.
    pub const FROM_SOURCE: [Row; Row::FROM_SOURCE_COUNT] =
        [Row::Expander, Row::Lowering, Row::BodyChecker, Row::Names, Row::CodeBuilder];

    /// All 11 source-keyed rows (every row except [`Row::Whole`]).
    pub const SOURCE_KEYED: [Row; 11] = [
        Row::Expander,
        Row::Lowering,
        Row::BodyChecker,
        Row::Names,
        Row::CodeBuilder,
        Row::FileItems,
        Row::Heads,
        Row::Units,
        Row::Scripts,
        Row::Lint,
        Row::Native,
    ];

    /// The row's name: what a manifest's `[package.metadata.blaze] producer` list says.
    pub const fn name(self) -> &'static str {
        match self {
            Row::Expander => "expander",
            Row::Lowering => "lowering",
            Row::BodyChecker => "body-checker",
            Row::Names => "names",
            Row::CodeBuilder => "code-builder",
            Row::Whole => "whole",
            Row::FileItems => "file-items",
            Row::Heads => "heads",
            Row::Units => "units",
            Row::Scripts => "scripts",
            Row::Lint => "lint",
            Row::Native => "native",
        }
    }

    /// The row named `name`, if one is.
    pub fn named(name: &str) -> Option<Row> {
        Row::ALL.into_iter().find(|row| row.name() == name)
    }

    /// The row's place in the table.
    pub const fn index(self) -> usize {
        self as usize
    }
}

/// A producer's marker: names its [`Row`]. Sealed: the rows are this file's.
pub trait Producer: sealed::Sealed {
    const ROW: Row;
}

mod sealed {
    pub trait Sealed {}
}

macro_rules! markers {
    ($($(#[$doc:meta])* $name:ident => $row:ident;)*) => {$(
        $(#[$doc])*
        #[derive(Debug)]
        pub enum $name {}
        impl sealed::Sealed for $name {}
        impl Producer for $name {
            const ROW: Row = Row::$row;
        }
    )*};
}

markers! {
    /// The expander's marker ([`Row::Expander`]).
    Expander => Expander;
    /// The lowering's marker ([`Row::Lowering`]).
    Lowering => Lowering;
    /// The body checker's marker ([`Row::BodyChecker`]).
    BodyChecker => BodyChecker;
    /// The names solver's marker ([`Row::Names`]).
    Names => Names;
    /// The code builder's marker ([`Row::CodeBuilder`]).
    CodeBuilder => CodeBuilder;
    /// The whole binary's marker ([`Row::Whole`]).
    Whole => Whole;
    /// The file outliner's marker ([`Row::FileItems`]).
    FileItems => FileItems;
    /// The heads/impl-bucket stage's marker ([`Row::Heads`]).
    Heads => Heads;
    /// The units/graph/fetch stage's marker ([`Row::Units`]).
    Units => Units;
    /// The scripts/proc-macros stage's marker ([`Row::Scripts`]).
    Scripts => Scripts;
    /// The lint stage's marker ([`Row::Lint`]).
    Lint => Lint;
    /// The native linker stage's marker ([`Row::Native`]).
    Native => Native;
}

/// The id of producer `P`: the digest of its code, from [`Producers::get`] alone.
pub struct ProducerId<P> {
    id: ContentId,
    of: PhantomData<fn() -> P>,
}

impl<P> ProducerId<P> {
    /// The digest a key mixes in.
    pub fn id(&self) -> &ContentId {
        &self.id
    }
}

// By hand: a derive would ask `P` (an empty marker) for each trait.
impl<P> Clone for ProducerId<P> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<P> Copy for ProducerId<P> {}
impl<P> PartialEq for ProducerId<P> {
    fn eq(&self, other: &Self) -> bool {
        self.id == other.id
    }
}
impl<P> Eq for ProducerId<P> {}
impl<P> hash::Hash for ProducerId<P> {
    fn hash<H: hash::Hasher>(&self, state: &mut H) {
        self.id.hash(state);
    }
}
impl<P: Producer> fmt::Debug for ProducerId<P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "ProducerId({}: {:?})", P::ROW.name(), self.id)
    }
}

const BUILD_DOMAIN: &str = "blaze producer of the build";
const SOURCE_DOMAIN: &str = "blaze producer of sources 1";
const CODE_DOMAIN: &str = "blaze producer of code 1";
const TEST_DOMAIN: &str = "blaze producer for a test";
const TABLE_DOMAIN: &str = "blaze producer table";

/// Every producer's id, one per [`Row`]. Made once at the entry and passed down.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Producers {
    rows: [ContentId; Row::COUNT],
}

impl Producers {
    /// Every row from the running binary's build id (bstd's `Host::build_id`), each under its
    /// row's name. A rebuilt blaze has new ids for every producer, so nothing is stale and nothing
    /// is shared between builds.
    pub fn of_build(build_id: &[u8]) -> Producers {
        Producers { rows: Row::ALL.map(|row| row_digest(BUILD_DOMAIN, row, build_id)) }
    }

    /// Every row from `build_id`, except each `(row, source_digest)` override whose producing
    /// function lives inside a crate dependency closure covered by `source_digest` (D105,
    /// `docs/v2/plan/design/producer-id.md`). [`Row::Whole`] is never overridden and stays keyed
    /// by `build_id`.
    pub fn of_build_with_sources(build_id: &[u8], sources: &[(Row, [u8; 32])]) -> Producers {
        let mut rows = Row::ALL.map(|row| row_digest(BUILD_DOMAIN, row, build_id));
        for &(row, digest) in sources {
            if row != Row::Whole {
                rows[row.index()] = row_digest(SOURCE_DOMAIN, row, &digest);
            }
        }
        Producers { rows }
    }

    /// Every row from `build_id`, overridden for each `(row, code_id)` entry under
    /// [`CODE_DOMAIN`] (`"blaze producer of code 1"`), where `code_id` is a function's compile-time
    /// behaviour identity (`core::reflect::code_id_of`). [`Row::Whole`] stays keyed by `build_id`
    /// unless explicitly overridden in `entries`.
    pub fn of_code(build_id: &[u8], entries: &[(Row, [u8; 32])]) -> Producers {
        let mut rows = Row::ALL.map(|row| row_digest(BUILD_DOMAIN, row, build_id));
        for &(row, code_id) in entries {
            rows[row.index()] = row_digest(CODE_DOMAIN, row, &code_id);
        }
        Producers { rows }
    }

    /// A fixed table for a test: every row from `seed`. Two tests with one seed agree; nothing
    /// outside test code calls it (the producer ratchet counts a call outside test code).
    pub fn for_tests(seed: &[u8]) -> Producers {
        Producers { rows: Row::ALL.map(|row| row_digest(TEST_DOMAIN, row, seed)) }
    }

    /// This table with `row` alone made from `seed`: the causal test's one moved producer.
    pub fn planted_for_tests(self, row: Row, seed: &[u8]) -> Producers {
        let mut rows = self.rows;
        rows[row.index()] = row_digest(TEST_DOMAIN, row, seed);
        Producers { rows }
    }

    /// Producer `P`'s id.
    pub fn get<P: Producer>(&self) -> ProducerId<P> {
        ProducerId { id: self.rows[P::ROW.index()], of: PhantomData }
    }

    /// The id of `row`, untyped: for a table that maps another key space onto rows (the drive's
    /// kinds), never for a key of one producer (take [`Producers::get`] there).
    pub fn row(&self, row: Row) -> &ContentId {
        &self.rows[row.index()]
    }

    /// The whole table as one digest, rows in order: for a key that every producer's change
    /// must move (piece 1's drive tool).
    pub fn digest(&self) -> ContentId {
        let mut hasher = Hasher::new(TABLE_DOMAIN);
        for id in &self.rows {
            hasher.id(id);
        }
        hasher.finish()
    }
}

fn row_digest(domain: &'static str, row: Row, bytes: &[u8]) -> ContentId {
    let mut hasher = Hasher::new(domain);
    hasher.part(row.name().as_bytes()).part(bytes);
    hasher.finish()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The causal claim (rule 23): one producer's id moved moves exactly its row and the table's
    /// digest; every other row stays. Without the plant (the same seed) nothing moves.
    #[test]
    fn one_moved_producer_moves_its_row_alone() {
        let base = Producers::for_tests(b"test");
        for moved in Row::ALL {
            let planted = base.planted_for_tests(moved, b"older");
            for row in Row::ALL {
                assert_eq!(planted.row(row) == base.row(row), row != moved, "row {row:?} with {moved:?} moved");
            }
            assert_ne!(planted.digest(), base.digest());
        }
        assert_eq!(Producers::for_tests(b"test"), base);
        std::println!("producers: each of {} rows moves alone", Row::COUNT);
    }

    /// Typed ids read their own row; another build id moves every row (rule 21: the build's
    /// code made every record).
    #[test]
    fn typed_ids_and_every_row_of_the_build() {
        let table = Producers::for_tests(b"test");
        assert_eq!(table.get::<Expander>().id(), table.row(Row::Expander));
        assert_eq!(table.get::<BodyChecker>().id(), table.row(Row::BodyChecker));
        let (one, other) = (Producers::of_build(b"one"), Producers::of_build(b"other"));
        for row in Row::ALL {
            assert_ne!(one.row(row), other.row(row), "row {row:?} kept across builds");
            assert_eq!(Row::named(row.name()), Some(row));
        }
        assert_eq!(Producers::of_build(b"one"), one);
        std::println!("producers: typed ids hold; another build moves all {} rows", Row::COUNT);
    }

    /// Source-keyed rows stay identical across different binary build ids and move when their
    /// source digest moves; `Row::Whole` and non-overridden rows always follow `build_id`.
    #[test]
    fn source_override_decouples_row_from_build_id() {
        let src_a = [0x11u8; 32];
        let src_b = [0x22u8; 32];
        let one = Producers::of_build_with_sources(b"build-1", &[(Row::CodeBuilder, src_a), (Row::Whole, src_a)]);
        let two = Producers::of_build_with_sources(b"build-2", &[(Row::CodeBuilder, src_a), (Row::Whole, src_a)]);
        let moved = Producers::of_build_with_sources(b"build-1", &[(Row::CodeBuilder, src_b)]);

        assert_eq!(one.get::<CodeBuilder>(), two.get::<CodeBuilder>(), "same source keeps CodeBuilder across builds");
        assert_ne!(one.get::<CodeBuilder>(), moved.get::<CodeBuilder>(), "changed source moves CodeBuilder");
        assert_ne!(one.get::<Whole>(), two.get::<Whole>(), "Whole always follows build_id");
        assert_ne!(one.get::<Names>(), two.get::<Names>(), "non-overridden rows follow build_id");
        assert_ne!(one.get::<CodeBuilder>().id(), Producers::of_build(b"build-1").get::<CodeBuilder>().id());
    }

    /// Code-id rows (`Producers::of_code`) stay identical across different binary build ids under
    /// `"blaze producer of code 1"`, are domain-separated from source/build rows, and keep
    /// `Row::Whole` on `build_id` unless explicitly overridden.
    #[test]
    fn code_override_decouples_rows_and_allows_whole_override() {
        let code_a = [0x33u8; 32];
        let code_b = [0x44u8; 32];
        let one = Producers::of_code(b"build-1", &[(Row::CodeBuilder, code_a), (Row::Names, code_a)]);
        let two = Producers::of_code(b"build-2", &[(Row::CodeBuilder, code_a), (Row::Names, code_a)]);
        let moved = Producers::of_code(b"build-1", &[(Row::CodeBuilder, code_b), (Row::Names, code_a)]);
        let with_whole = Producers::of_code(b"build-1", &[(Row::Whole, code_a)]);
        let with_whole_two = Producers::of_code(b"build-2", &[(Row::Whole, code_a)]);

        assert_eq!(one.get::<CodeBuilder>(), two.get::<CodeBuilder>(), "same code id keeps CodeBuilder across builds");
        assert_eq!(one.get::<Names>(), two.get::<Names>(), "same code id keeps Names across builds");
        assert_ne!(one.get::<CodeBuilder>(), moved.get::<CodeBuilder>(), "changed code id moves CodeBuilder");
        assert_eq!(one.get::<Names>(), moved.get::<Names>(), "unchanged code id keeps Names");
        assert_ne!(one.get::<Whole>(), two.get::<Whole>(), "Whole stays on build_id when not overridden");
        assert_eq!(with_whole.get::<Whole>(), with_whole_two.get::<Whole>(), "Whole follows code_id when explicitly overridden");
        assert_ne!(
            one.get::<CodeBuilder>().id(),
            Producers::of_build_with_sources(b"build-1", &[(Row::CodeBuilder, code_a)]).get::<CodeBuilder>().id(),
            "CODE_DOMAIN is distinct from SOURCE_DOMAIN"
        );
        assert_ne!(one.get::<CodeBuilder>().id(), Producers::of_build(b"build-1").get::<CodeBuilder>().id());
    }

    /// All 11 source-keyed rows stay identical across two different `build_id`s when overridden
    /// via `Producers::of_build_with_sources`, while `Row::Whole` tracks `build_id` and moving
    /// one source digest moves only that row (Rule 21, Rule 23).
    #[test]
    fn all_eleven_source_keyed_rows_decouple_from_build_id() {
        let base_sources =
            Row::SOURCE_KEYED.map(|row| (row, [u8::try_from(row.index() + 1).unwrap_or(1); 32]));
        let a = Producers::of_build_with_sources(b"build-a", &base_sources);
        let b = Producers::of_build_with_sources(b"build-b", &base_sources);

        assert_eq!(a.get::<Expander>(), b.get::<Expander>());
        assert_eq!(a.get::<Lowering>(), b.get::<Lowering>());
        assert_eq!(a.get::<Names>(), b.get::<Names>());
        assert_eq!(a.get::<BodyChecker>(), b.get::<BodyChecker>());
        assert_eq!(a.get::<CodeBuilder>(), b.get::<CodeBuilder>());
        assert_eq!(a.get::<FileItems>(), b.get::<FileItems>());
        assert_eq!(a.get::<Heads>(), b.get::<Heads>());
        assert_eq!(a.get::<Units>(), b.get::<Units>());
        assert_eq!(a.get::<Scripts>(), b.get::<Scripts>());
        assert_eq!(a.get::<Lint>(), b.get::<Lint>());
        assert_eq!(a.get::<Native>(), b.get::<Native>());
        assert_ne!(a.get::<Whole>(), b.get::<Whole>(), "Whole must still follow build_id");

        for (i, &moved_row) in Row::SOURCE_KEYED.iter().enumerate() {
            let mut moved_sources = base_sources;
            moved_sources[i].1[0] ^= 0xff;
            let moved = Producers::of_build_with_sources(b"build-a", &moved_sources);
            for row in Row::SOURCE_KEYED {
                assert_eq!(
                    moved.row(row) == a.row(row),
                    row != moved_row,
                    "row {row:?} with {moved_row:?} moved"
                );
            }
        }
    }
}
