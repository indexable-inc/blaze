//! A producer's identity (decision D105, compiler/src/store/producer-id.md): the code that makes
//! a kind of value, as a digest the program's entry computes once and hands down. Never a
//! version string a person bumps: a result filed by a key holds the id of the code that made it
//! (rule 52), so other code is another key and an older record is never read as a fresh answer
//! (rule 21).
//!
//! - [`Row`]: one per producer, and [`Row::Whole`] for every value no row is split out for yet.
//! - [`ProducerId<P>`]: one producer's id, typed by its marker ([`Expander`], [`Lowering`],
//!   [`BodyChecker`], [`Names`], [`CodeBuilder`]): a key that asks for the expander's id does not
//!   take the lowering's (rule 76).
//! - [`Producers`]: the table, made once at the entry and passed down by reference.
//!   [`Producers::of_subsystems`] requires a complete set of behavior identities.
//!   Tests use [`Producers::for_tests`].

use core::{fmt, hash, marker::PhantomData};

use crate::{ContentId, Hasher};

/// One producer: a row of [`Producers`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum Row {
    /// blaze-expand: what a macro call expands to.
    Expander = 0,
    /// blaze-zir and the parser under it: a body's, a signature's and an anonymous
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
    pub const ALL: [Row; 12] = [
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

    /// Every row eligible for a subsystem identity, in table order.
    pub const SUBSYSTEMS: [Row; 11] = [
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

    /// Immediate upstream producers whose behavior can affect this row (Rule 21).
    pub const fn direct_deps(self) -> &'static [Row] {
        match self {
            Row::Units | Row::Lowering | Row::Whole => &[],
            Row::Expander | Row::FileItems => &[Row::Lowering],
            // Lints read units and outlines, independently of name and type checking.
            Row::Lint => &[Row::Units, Row::FileItems],
            Row::Names => &[Row::FileItems, Row::Expander],
            Row::Heads => &[Row::Names],
            Row::BodyChecker => &[Row::Heads],
            Row::CodeBuilder => &[Row::BodyChecker],
            // Build scripts and proc macros look up their compiled native
            // modules by the Scripts id before invoking the compiler.
            Row::Scripts => &[Row::Units, Row::Native],
            Row::Native => &[Row::Units, Row::CodeBuilder],
        }
    }

    /// This row and all its upstream producers, one bit per table index.
    pub const fn transitive_closure_mask(self) -> u16 {
        const EDGES: [u16; Row::COUNT] = {
            let mut edges = [0u16; Row::COUNT];
            let mut i = 0;
            // Stage-0 has no const get_mut. Both arrays have Row::COUNT elements.
            while i < Row::COUNT {
                let mut deps = Row::ALL[i].direct_deps();
                while let [dep, rest @ ..] = deps {
                    edges[i] |= 1u16 << dep.index();
                    deps = rest;
                }
                i += 1;
            }
            edges
        };
        reachable_rows(self, &EDGES)
    }

    /// Whether a change to `upstream` can affect this row, including itself.
    pub const fn depends_on(self, upstream: Row) -> bool {
        (self.transitive_closure_mask() & (1u16 << upstream.index())) != 0
    }

    /// The stable name mixed into producer digests.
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
        match self {
            Row::Expander => 0,
            Row::Lowering => 1,
            Row::BodyChecker => 2,
            Row::Names => 3,
            Row::CodeBuilder => 4,
            Row::Whole => 5,
            Row::FileItems => 6,
            Row::Heads => 7,
            Row::Units => 8,
            Row::Scripts => 9,
            Row::Lint => 10,
            Row::Native => 11,
        }
    }
}

/// Visit each reachable producer once, including when dependencies form a cycle.
const fn reachable_rows(root: Row, edges: &[u16; Row::COUNT]) -> u16 {
    let mut pending = 1u16 << root.index();
    let mut seen = 0u16;
    while pending != 0 {
        // Only Row bits enter the worklist, so the low bit is below Row::COUNT.
        // Stage-0 has no const slice::get.
        let i = blaze_int::idx(pending.trailing_zeros());
        seen |= 1u16 << i;
        pending = (pending | edges[i]) & !seen;
    }
    seen
}

/// A producer's marker: names its [`Row`]. Sealed: the rows are this file's.
pub trait Producer: sealed::Sealed {
    const ROW: Row;
}

mod sealed {
    pub trait Sealed {}
}

/// The expander's marker ([`Row::Expander`]).
#[derive(Debug)]
pub enum Expander {}
impl sealed::Sealed for Expander {}
impl Producer for Expander {
    const ROW: Row = Row::Expander;
}

/// The lowering's marker ([`Row::Lowering`]).
#[derive(Debug)]
pub enum Lowering {}
impl sealed::Sealed for Lowering {}
impl Producer for Lowering {
    const ROW: Row = Row::Lowering;
}

/// The body checker's marker ([`Row::BodyChecker`]).
#[derive(Debug)]
pub enum BodyChecker {}
impl sealed::Sealed for BodyChecker {}
impl Producer for BodyChecker {
    const ROW: Row = Row::BodyChecker;
}

/// The names solver's marker ([`Row::Names`]).
#[derive(Debug)]
pub enum Names {}
impl sealed::Sealed for Names {}
impl Producer for Names {
    const ROW: Row = Row::Names;
}

/// The code builder's marker ([`Row::CodeBuilder`]).
#[derive(Debug)]
pub enum CodeBuilder {}
impl sealed::Sealed for CodeBuilder {}
impl Producer for CodeBuilder {
    const ROW: Row = Row::CodeBuilder;
}

/// The whole binary's marker ([`Row::Whole`]).
#[derive(Debug)]
pub enum Whole {}
impl sealed::Sealed for Whole {}
impl Producer for Whole {
    const ROW: Row = Row::Whole;
}

/// The file outliner's marker ([`Row::FileItems`]).
#[derive(Debug)]
pub enum FileItems {}
impl sealed::Sealed for FileItems {}
impl Producer for FileItems {
    const ROW: Row = Row::FileItems;
}

/// The heads/impl-bucket stage's marker ([`Row::Heads`]).
#[derive(Debug)]
pub enum Heads {}
impl sealed::Sealed for Heads {}
impl Producer for Heads {
    const ROW: Row = Row::Heads;
}

/// The units/graph/fetch stage's marker ([`Row::Units`]).
#[derive(Debug)]
pub enum Units {}
impl sealed::Sealed for Units {}
impl Producer for Units {
    const ROW: Row = Row::Units;
}

/// The scripts/proc-macros stage's marker ([`Row::Scripts`]).
#[derive(Debug)]
pub enum Scripts {}
impl sealed::Sealed for Scripts {}
impl Producer for Scripts {
    const ROW: Row = Row::Scripts;
}

/// The lint stage's marker ([`Row::Lint`]).
#[derive(Debug)]
pub enum Lint {}
impl sealed::Sealed for Lint {}
impl Producer for Lint {
    const ROW: Row = Row::Lint;
}

/// The native linker stage's marker ([`Row::Native`]).
#[derive(Debug)]
pub enum Native {}
impl sealed::Sealed for Native {}
impl Producer for Native {
    const ROW: Row = Row::Native;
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
const SUBSYSTEM_CODE_DOMAIN: &str = "blaze producer of subsystem code 1";
const CODE_DOMAIN: &str = "blaze producer of code 1";
const TEST_DOMAIN: &str = "blaze producer for a test";
const TABLE_DOMAIN: &str = "blaze producer table";

/// Behavior identities for subsystem entry points. Each supplied identity must
/// cover the implementation and all transitive callees within that subsystem.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct SubsystemCodeIds {
    entries: [[u8; 32]; 12],
    present_mask: u16,
}

impl SubsystemCodeIds {
    /// No verified identities. This cannot be used to construct a table.
    pub const EMPTY: Self = Self { entries: [[0u8; 32]; 12], present_mask: 0 };

    /// Start with all subsystem identities absent.
    pub const fn new() -> Self {
        Self::EMPTY
    }

    /// Replace one identity. A zero digest clears any previous entry, and
    /// [`Row::Whole`] always belongs to the build.
    pub const fn with(mut self, row: Row, code_id: [u8; 32]) -> Self {
        let index = row.index();
        let bit = 1u16 << index;
        // Every Row discriminant fits this table. Stage-0 const functions
        // cannot use slice::get_mut.
        self.entries[index] = if index == Row::Whole.index() || is_zero_digest(&code_id) {
            self.present_mask &= !bit;
            [0u8; 32]
        } else {
            self.present_mask |= bit;
            code_id
        };
        self
    }

    /// The supplied identity for a single subsystem, independent of its dependencies.
    pub const fn get(&self, row: Row) -> Option<[u8; 32]> {
        if self.present_mask & (1u16 << row.index()) != 0 {
            Some(self.entries[row.index()])
        } else {
            None
        }
    }

    /// Validate the entire set before hashing anything, including in const contexts.
    pub const fn validate(&self) -> Result<(), MissingSubsystem> {
        let mut rows: &[Row] = &Row::SUBSYSTEMS;
        while let [row, rest @ ..] = rows {
            if self.present_mask & (1u16 << row.index()) == 0 {
                return Err(MissingSubsystem(*row));
            }
            rows = rest;
        }
        Ok(())
    }
}

/// The first subsystem in table order with an absent or all-zero code identity.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MissingSubsystem(pub Row);

const fn is_zero_digest(digest: &[u8; 32]) -> bool {
    let mut bytes: &[u8] = digest;
    while let [byte, rest @ ..] = bytes {
        if *byte != 0 {
            return false;
        }
        bytes = rest;
    }
    true
}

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

    /// Hash each complete closure in table order under the shared configuration.
    /// Only [`Row::Whole`] uses the build key. Never publish a partially keyed table.
    pub fn of_subsystems(
        build_id: &[u8],
        cfg_digest: &[u8],
        code_ids: &SubsystemCodeIds,
    ) -> Result<Producers, MissingSubsystem> {
        code_ids.validate()?;
        let rows = Row::ALL.map(|row| {
            if row == Row::Whole {
                return row_digest(BUILD_DOMAIN, row, build_id);
            }
            let mask = row.transitive_closure_mask();
            let mut hasher = Hasher::new(SUBSYSTEM_CODE_DOMAIN);
            hasher.part(row.name().as_bytes()).part(cfg_digest);
            for (dep, id) in Row::ALL.into_iter().zip(&code_ids.entries) {
                if mask & (1u16 << dep.index()) != 0 {
                    hasher.part(dep.name().as_bytes()).part(id);
                }
            }
            hasher.finish()
        });
        Ok(Producers { rows })
    }

    /// Every row from `build_id`, overridden for each `(row, code_id)` entry under
    /// `CODE_DOMAIN` (`"blaze producer of code 1"`). The caller must ensure each override
    /// covers the row's entire behavior, including transitive callees and configuration.
    /// [`Row::Whole`] stays keyed by `build_id` unless explicitly overridden in `entries`.
    pub fn of_code(build_id: &[u8], entries: &[(Row, [u8; 32])]) -> Producers {
        let mut producers = Producers { rows: Row::ALL.map(|row| row_digest(BUILD_DOMAIN, row, build_id)) };
        for &(row, code_id) in entries {
            *producers.row_mut(row) = row_digest(CODE_DOMAIN, row, &code_id);
        }
        producers
    }

    /// A fixed table for a test: every row from `seed`. Two tests with one seed agree; nothing
    /// outside test code calls it (the producer ratchet counts a call outside test code).
    pub fn for_tests(seed: &[u8]) -> Producers {
        Producers { rows: Row::ALL.map(|row| row_digest(TEST_DOMAIN, row, seed)) }
    }

    /// This table with `row` alone made from `seed`: the causal test's one moved producer.
    pub fn planted_for_tests(mut self, row: Row, seed: &[u8]) -> Producers {
        *self.row_mut(row) = row_digest(TEST_DOMAIN, row, seed);
        self
    }

    fn row_mut(&mut self, row: Row) -> &mut ContentId {
        let Some(id) = self.rows.get_mut(row.index()) else {
            panic!("missing producer row {row:?}");
        };
        id
    }

    /// Producer `P`'s id.
    pub fn get<P: Producer>(&self) -> ProducerId<P> {
        ProducerId { id: *self.row(P::ROW), of: PhantomData }
    }

    /// The id of `row`, untyped: for a table that maps another key space onto rows (the drive's
    /// kinds), never for a key of one producer (take [`Producers::get`] there).
    pub fn row(&self, row: Row) -> &ContentId {
        let Some(id) = self.rows.get(row.index()) else {
            panic!("missing producer row {row:?}");
        };
        id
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
    use super::{
        BUILD_DOMAIN, BodyChecker, CODE_DOMAIN, CodeBuilder, Expander, Names, Producers, Row,
        MissingSubsystem, SUBSYSTEM_CODE_DOMAIN, SubsystemCodeIds, Whole,
    };
    use crate::Hasher;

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
    }

    /// Code-id rows (`Producers::of_code`) stay identical across different binary build ids under
    /// `"blaze producer of code 1"`, are domain-separated from build rows, and keep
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
        assert_ne!(one.get::<CodeBuilder>().id(), Producers::of_build(b"build-1").get::<CodeBuilder>().id());
    }

    #[test]
    fn subsystem_dag_has_exact_edges_and_closures() {
        for (index, row) in Row::ALL.into_iter().enumerate() {
            assert_eq!(row.index(), index, "{row:?} is out of table order");
        }
        assert!(Row::SUBSYSTEMS.into_iter().eq(Row::ALL.into_iter().filter(|&row| row != Row::Whole)));

        // An independent topological ordering. Each parent must already have a closure.
        let graph: [(Row, &[Row]); 12] = [
            (Row::Units, &[]),
            (Row::Lowering, &[]),
            (Row::Expander, &[Row::Lowering]),
            (Row::FileItems, &[Row::Lowering]),
            (Row::Lint, &[Row::Units, Row::FileItems]),
            (Row::Names, &[Row::FileItems, Row::Expander]),
            (Row::Heads, &[Row::Names]),
            (Row::BodyChecker, &[Row::Heads]),
            (Row::CodeBuilder, &[Row::BodyChecker]),
            (Row::Native, &[Row::Units, Row::CodeBuilder]),
            (Row::Scripts, &[Row::Units, Row::Native]),
            (Row::Whole, &[]),
        ];
        let mut closures = [0u16; 12];
        for (row, parents) in graph {
            assert_eq!(row.direct_deps(), parents, "{row:?}");
            assert_eq!(closures[row.index()], 0, "duplicate {row:?}");
            let mut mask = 1u16 << row.index();
            for &parent in parents {
                assert_ne!(closures[parent.index()], 0, "{parent:?} must precede {row:?}");
                mask |= closures[parent.index()];
            }
            closures[row.index()] = mask;
            assert_eq!(row.transitive_closure_mask(), mask, "{row:?}");
            for upstream in Row::ALL {
                assert_eq!(
                    row.depends_on(upstream),
                    mask & (1u16 << upstream.index()) != 0,
                    "{row:?} depends on {upstream:?}"
                );
            }
        }
    }

    #[test]
    fn recursive_rows_include_the_cycle_and_its_outgoing_dependencies() {
        let mut edges = [0u16; Row::COUNT];
        let bit = |row: Row| 1u16 << row.index();
        edges[Row::BodyChecker.index()] = bit(Row::Heads);
        edges[Row::Heads.index()] = bit(Row::BodyChecker) | bit(Row::Names);
        edges[Row::Names.index()] = bit(Row::Lowering);
        let cycle = bit(Row::BodyChecker) | bit(Row::Heads);
        let upstream = bit(Row::Names) | bit(Row::Lowering);
        assert_eq!(super::reachable_rows(Row::BodyChecker, &edges), cycle | upstream);
        assert_eq!(super::reachable_rows(Row::Heads, &edges), cycle | upstream);
        assert_eq!(super::reachable_rows(Row::Names, &edges), upstream);
    }

    fn subsystem_ids_except(missing: Option<Row>) -> SubsystemCodeIds {
        let mut ids = SubsystemCodeIds::new();
        for row in Row::SUBSYSTEMS {
            if Some(row) != missing {
                ids = ids.with(row, [1; 32]);
            }
        }
        ids
    }

    #[test]
    fn lint_hashes_its_closure_in_table_order() {
        let ids = subsystem_ids_except(None)
            .with(Row::Lint, [1; 32])
            .with(Row::Units, [2; 32])
            .with(Row::FileItems, [3; 32])
            .with(Row::Lowering, [4; 32]);
        let mut expected = Hasher::new("blaze producer of subsystem code 1");
        expected.part(b"lint").part(b"cfg");
        expected.part(b"lowering").part(&[4; 32]);
        expected.part(b"file-items").part(&[3; 32]);
        expected.part(b"units").part(&[2; 32]);
        expected.part(b"lint").part(&[1; 32]);
        let table = Producers::of_subsystems(b"build", b"cfg", &ids).unwrap();
        assert_eq!(table.row(Row::Lint), &expected.finish());
    }

    #[test]
    fn moving_each_subsystem_moves_exactly_its_dependents() {
        let ids = subsystem_ids_except(None);
        let base = Producers::of_subsystems(b"build", b"cfg", &ids).unwrap();
        for moved in Row::SUBSYSTEMS {
            assert_eq!(ids.get(moved), Some([1; 32]));
            let changed = Producers::of_subsystems(b"build", b"cfg", &ids.with(moved, [2; 32])).unwrap();
            for row in Row::ALL {
                assert_eq!(
                    changed.row(row) != base.row(row),
                    row.depends_on(moved),
                    "{row:?} with {moved:?} moved"
                );
            }
        }
    }

    #[test]
    fn missing_or_zero_code_ids_refuse_the_entire_table() {
        assert_eq!(SubsystemCodeIds::default(), SubsystemCodeIds::EMPTY);
        let mut last_byte = [0u8; 32];
        last_byte[31] = 1;
        let single = SubsystemCodeIds::new().with(Row::Lowering, last_byte);
        assert_eq!(single.get(Row::Lowering), Some(last_byte));
        assert_eq!(single.with(Row::Lowering, [0; 32]), SubsystemCodeIds::EMPTY);

        let full = subsystem_ids_except(None);
        assert_eq!(full.validate(), Ok(()));
        assert_eq!(SubsystemCodeIds::EMPTY.validate(), Err(MissingSubsystem(Row::Expander)));
        for missing in Row::SUBSYSTEMS {
            let partial = subsystem_ids_except(Some(missing));
            let cleared = full.with(missing, [0; 32]);
            assert_eq!(cleared, partial, "zero must revoke {missing:?}");
            assert_eq!(cleared.get(missing), None);
            assert_eq!(Producers::of_subsystems(b"build", b"cfg", &partial), Err(MissingSubsystem(missing)));
            assert_eq!(Producers::of_subsystems(b"build", b"cfg", &cleared), Err(MissingSubsystem(missing)));
        }
    }

    #[test]
    fn subsystem_keys_have_their_own_domain_and_config_but_whole_always_tracks_build() {
        let ids = subsystem_ids_except(None).with(Row::Whole, [1; 32]);
        assert_eq!(ids.get(Row::Whole), None);
        assert_eq!(ids.validate(), Ok(()));
        assert_ne!(SUBSYSTEM_CODE_DOMAIN, BUILD_DOMAIN);
        assert_ne!(SUBSYSTEM_CODE_DOMAIN, CODE_DOMAIN);
        let build = Producers::of_build(b"build");
        let code = Producers::of_code(b"build", &Row::SUBSYSTEMS.map(|row| (row, [1; 32])));
        let base = Producers::of_subsystems(b"build", b"cfg", &ids).unwrap();
        let other = Producers::of_subsystems(b"build", b"other", &ids).unwrap();
        let rebuilt = Producers::of_subsystems(b"rebuilt", b"cfg", &ids).unwrap();
        for row in Row::SUBSYSTEMS {
            assert_ne!(base.row(row), build.row(row), "{row:?}");
            assert_ne!(base.row(row), code.row(row), "{row:?}");
            assert_ne!(base.row(row), other.row(row), "{row:?}");
            assert_eq!(base.row(row), rebuilt.row(row), "{row:?}");
        }
        assert_eq!(base.get::<Whole>(), build.get::<Whole>());
        assert_eq!(base.get::<Whole>(), other.get::<Whole>());
        assert_ne!(base.get::<Whole>(), rebuilt.get::<Whole>());
    }
}
