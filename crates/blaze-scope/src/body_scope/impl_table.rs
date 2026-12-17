//! D189 step 4's whole-crate differential (proof 3): a crate's impl table as rows of (the impl,
//! where it is written, where the bucket index files it: its trait and its self type's head,
//! resolved), made once under `BlockScopes::Modules` (every block a module of the crate solve)
//! and once under `Bodies` (the crate's module-level impls, then each body's impls from its
//! `BodyScope`, resolved through [`super::BodyWorld`], super::merged `body_rows`). The two are compared by impl key: block module
//! keys and every key under them are made by the one `make_blocks` from the one text under both
//! (crate::blocks), so a row is the same row under both, byte for byte.
//!
//! Every path is resolved through the crate's OWN names ([`OwnNames`], [`super::BodyWorld`]): a path
//! into another crate is filed `TraitNotRead`/`SelfNotRead` under both strategies alike, so the
//! differential needs no dependency's names and runs where the command resolves one crate
//! against its dependencies' records (crate_scope.rs `block_scopes_differential`).

#![blaze::sans_io]

use core::fmt;

use blaze_id::ItemKey;
use blaze_own::blaze_int::idx;
use blaze_own::{Alloc, Arena, Bump, Int};

use super::{BodyScope, BodyScopeRefusal};
use crate::guarded::GuardedVec;
use crate::items_record::buckets::{Filing, KEY, OwnNames};
use crate::items_record::{ItemsRecordError, impl_filing};
use crate::resolve::CrateNames;
use crate::task::ImplSrc;

/// One impl of a crate's table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ImplRow {
    pub key: ItemKey,
    /// The module it is written in (a block's module for an impl in a body).
    pub module: ItemKey,
    /// Its trait and self type's head as the bucket index files them.
    pub filing: Filing,
}

const _: () = assert!(core::mem::size_of::<ImplRow>() == 134);

/// Sort the solve's existing impl keys by reference. Only the final public slice needs
/// full keys and filings. Module ids index the chain directory, header ranges the shared text.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct CompactScopeImpl {
    source: u32,
    module: u32,
    header: HeaderRange,
}

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct HeaderRange {
    start: u32,
    end: u32,
}

/// The module key lives in its representative row. Its chain starts at the preceding end.
#[derive(Clone, Copy, Debug)]
struct ModuleChain {
    row: u32,
    end: u32,
}

const _: () = assert!(core::mem::size_of::<CompactScopeImpl>() == 16);
const _: () = assert!(core::mem::align_of::<CompactScopeImpl>() == 4);
const _: () = assert!(core::mem::size_of::<HeaderRange>() == 8);
const _: () = assert!(core::mem::size_of::<ModuleChain>() == 8);

fn filed_row(c: &CrateNames<'_>, i: &ImplSrc<'_>, scratch: Alloc<'_>) -> Result<ImplRow, ItemsRecordError> {
    Ok(ImplRow { key: i.key, module: i.module, filing: impl_filing(&OwnNames(c), c.key, c.edition, i, scratch)? })
}

/// The impl table of crate `c` as its solve wrote it (under `Modules`: every impl of every
/// block too), sorted by impl key.
pub fn modules_impl_table<'o>(c: &CrateNames<'_>, alloc: Alloc<'o>) -> Result<GuardedVec<'o, ImplRow>, ItemsRecordError> {
    let mut rows: GuardedVec<'o, ImplRow> = GuardedVec::with_capacity_in(c.tables.impls.len(), alloc);
    for i in c.tables.impls.iter() {
        rows.push(filed_row(c, i, alloc)?);
    }
    rows.sort_unstable_by_key(|r| r.key);
    Ok(rows)
}

/// What the differential reads of the `Modules` solve, copied out of that solve's frame
/// ([`ModulesSide::of`]), so the `Bodies` solve runs in a frame of its own after the first is
/// gone: on tempo `core` panicked with 4,411,162,624 bytes committed of its 4 GiB frame with
/// both whole solves (and every held body's) in the one frame. Its size is the crate's impl
/// count: each impl's row and header, and the chain of each module an impl is written in.
#[derive(Debug)]
pub struct ModulesSide<'o> {
    /// The impl table under `Modules` ([`modules_impl_table`]), sorted by impl key.
    pub rows: GuardedVec<'o, ImplRow>,
    /// Each module a row is written in, with its chain (itself first, the root last), sorted
    /// by module: what tells a row written under a refused body's block.
    chains: &'o [ModuleChain],
    ancestors: &'o [ItemKey],
    /// Aligned with `rows`. Equal headers share one range, even across modules.
    headers: &'o [HeaderRange],
    text: &'o str,
}

const _: () = assert!(core::mem::size_of::<ModulesSide<'static>>() == 12 * core::mem::size_of::<usize>());

impl<'o> ModulesSide<'o> {
    /// File directly into `out`. Only the sort indices and what filing reads use `scratch`.
    pub fn of(c: &CrateNames<'_>, scratch: Alloc<'_>, out: Bump<'o>) -> Result<ModulesSide<'o>, ItemsRecordError> {
        let arena = Arena::of(out);
        let source = &c.tables.impls;
        let count = u32::try_from(source.len()).map_err(|_| ItemsRecordError::TooBig { what: "impl count" })?;
        let mut order = GuardedVec::with_capacity_in(source.len(), scratch);
        for i in 0..count {
            order.push(CompactScopeImpl { source: i, module: 0, header: HeaderRange { start: 0, end: 0 } });
        }

        // Assign one dense chain id per module and size the flat copy before allocating.
        let item = |r: &CompactScopeImpl| source.get(idx(r.source))
            .ok_or(ItemsRecordError::Short { what: "impl source", at: idx(r.source) });
        let chain = |m: ItemKey| c.chains.get(&m).map_or(&[][..], |keys| keys.as_slice());
        order.sort_unstable_by_key(|r| source.get(idx(r.source)).map(|i| i.module));
        let mut modules = 0u32;
        let mut total = 0usize;
        let mut previous = None;
        for r in order.iter_mut() {
            let key = item(r)?.module;
            if previous != Some(key) {
                total = total.checked_add(chain(key).len())
                    .ok_or(ItemsRecordError::TooBig { what: "impl module chains" })?;
                previous = Some(key);
                modules += 1;
            }
            r.module = modules - 1;
        }
        u32::try_from(total).map_err(|_| ItemsRecordError::TooBig { what: "impl module chains" })?;
        let chains = arena.put_iter((0..modules).map(|_| ModuleChain { row: 0, end: 0 }));
        let ancestors = arena.put_iter((0..total).map(|_| ItemKey(c.key.0)));
        let mut at = 0usize;
        let mut previous_module = None;
        for r in order.iter() {
            if previous_module != Some(r.module) {
                previous_module = Some(r.module);
                let module = item(r)?.module;
                let keys = chain(module);
                let end = at.checked_add(keys.len()).ok_or(ItemsRecordError::TooBig { what: "impl module chains" })?;
                ancestors.get_mut(at..end).ok_or(ItemsRecordError::Short { what: "impl module chains", at })?
                    .copy_from_slice(keys);
                let entry = chains.get_mut(idx(r.module)).ok_or(ItemsRecordError::NotListed { module })?;
                entry.end = u32::try_from(end).map_err(|_| ItemsRecordError::TooBig { what: "impl module chains" })?;
                at = end;
            }
        }

        // Intern by exact bytes, with no hash table and no growth in the output bump.
        order.sort_unstable_by_key(|r| source.get(idx(r.source)).map(|i| i.header));
        let mut range = HeaderRange { start: 0, end: 0 };
        let mut previous = None;
        for r in order.iter_mut() {
            let value = item(r)?.header;
            if previous != Some(value) {
                let start = range.end;
                let len = u32::try_from(value.len()).map_err(|_| ItemsRecordError::TooBig { what: "impl headers" })?;
                let end = start.checked_add(len).ok_or(ItemsRecordError::TooBig { what: "impl headers" })?;
                range = HeaderRange { start, end };
                previous = Some(value);
            }
            r.header = range;
        }
        let text = arena.put_iter((0..idx(range.end)).map(|_| 0u8));
        let mut previous_header = None;
        for r in order.iter() {
            if previous_header != Some(r.header) {
                previous_header = Some(r.header);
                let start = idx(r.header.start);
                let header = item(r)?.header.as_bytes();
                let dst = text.get_mut(start..idx(r.header.end)).filter(|dst| dst.len() == header.len())
                    .ok_or(ItemsRecordError::Short { what: "impl headers", at: start })?;
                dst.copy_from_slice(header);
            }
        }
        let text = core::str::from_utf8(text)
            .map_err(|err| ItemsRecordError::Utf8 { what: "impl headers", at: err.valid_up_to() })?;

        order.sort_unstable_by_key(|r| (source.get(idx(r.source)).map(|i| i.key), r.source));
        let mut rows = GuardedVec::with_capacity_in(source.len(), out.alloc());
        for (row, r) in (0..count).zip(order.iter()) {
            let i = item(r)?;
            chains.get_mut(idx(r.module)).ok_or(ItemsRecordError::NotListed { module: i.module })?.row = row;
            rows.push(filed_row(c, i, scratch)?);
        }
        let headers = arena.put_iter(order.iter().map(|r| r.header));
        Ok(ModulesSide { rows, chains, ancestors, headers, text })
    }

    /// The chain of `module` (a module a row is written in), itself first.
    pub fn chain(&self, module: ItemKey) -> Option<&[ItemKey]> {
        // The caller owns the public row vector and can truncate it.
        if self.rows.len() != self.headers.len() {
            return None;
        }
        let i = self.chains.binary_search_by_key(&Some(module), |c| self.rows.get(idx(c.row)).map(|r| r.module)).ok()?;
        let start = if i == 0 { 0 } else { self.chains.get(i - 1)?.end };
        self.ancestors.get(idx(start)..idx(self.chains.get(i)?.end))
    }
}

/// The impl table of crate `c` solved under `Bodies`: its own impls (no block's), then the
/// impls of each body of `bodies`, each resolved through the body's blocks; sorted by impl key.
pub fn bodies_impl_table<'r, 'a, 'o>(c: &'r CrateNames<'a>, bodies: &'r [BodyScope<'a>], alloc: Alloc<'o>) -> Result<GuardedVec<'o, ImplRow>, ItemsRecordError> {
    let mut rows = modules_impl_table(c, alloc)?;
    for body in bodies {
        rows.extend_from_slice(&super::merged::body_rows(c, body, alloc)?);
    }
    rows.sort_unstable_by_key(|r| r.key);
    Ok(rows)
}

/// Two impl tables compared by impl key.
#[derive(Debug)]
pub struct ImplDiff<'o> {
    /// Rows equal under both.
    pub equal: usize,
    /// Rows only the `Modules` table holds.
    pub only_modules: GuardedVec<'o, ImplRow>,
    /// Rows only the `Bodies` table holds.
    pub only_bodies: GuardedVec<'o, ImplRow>,
    /// One impl filed or placed differently: (`Modules`'s row, `Bodies`'s row).
    pub differ: GuardedVec<'o, (ImplRow, ImplRow)>,
}

impl ImplDiff<'_> {
    /// No row differs.
    pub fn is_empty(&self) -> bool {
        self.only_modules.is_empty() && self.only_bodies.is_empty() && self.differ.is_empty()
    }
}

/// `modules` against `bodies`, each sorted by impl key.
pub fn impl_diff<'o>(modules: &[ImplRow], bodies: &[ImplRow], alloc: Alloc<'o>) -> ImplDiff<'o> {
    let mut out = ImplDiff { equal: 0, only_modules: GuardedVec::new_in(alloc), only_bodies: GuardedVec::new_in(alloc), differ: GuardedVec::new_in(alloc) };
    let (mut i, mut j) = (0usize, 0usize);
    while i < modules.len() || j < bodies.len() {
        match (modules.get(i), bodies.get(j)) {
            (Some(m), Some(b)) if m.key == b.key => {
                if m == b {
                    out.equal += 1;
                } else {
                    out.differ.push((*m, *b));
                }
                i += 1;
                j += 1;
            }
            (Some(m), Some(b)) if m.key < b.key => {
                out.only_modules.push(*m);
                i += 1;
            }
            (Some(_), Some(b)) => {
                out.only_bodies.push(*b);
                j += 1;
            }
            (Some(m), None) => {
                out.only_modules.push(*m);
                i += 1;
            }
            (None, Some(b)) => {
                out.only_bodies.push(*b);
                j += 1;
            }
            (None, None) => break,
        }
    }
    out
}

/// Whether `key` is an item of crate `c` (solved under `Modules`) declared under a block's
/// module: its module, or one around it, is a block's.
fn in_a_block(c: &CrateNames<'_>, key: ItemKey) -> bool {
    let Some((text, _)) = c.tables.texts.get(&key) else { return false };
    let Some(chain) = c.chains.get(&text.module) else { return false };
    chain.iter().any(|m| c.anonymous(*m))
}

/// Whether the impl `row` of crate `c` (solved under `Modules`) can be seen only inside the
/// body that writes it: it is filed (its paths resolved here) under a self head that is a type
/// declared in a block, and, for a trait impl, a trait declared in a block. Anything else
/// (a trait or type of the crate or of another crate, a head with no constructor, an impl not
/// filed) may be seen outside: a superset (rule 3).
pub fn inside_only(c: &CrateNames<'_>, row: &ImplRow) -> bool {
    let Filing::At(bucket) = row.filing else { return false };
    let Ok(bytes) = <&[u8; KEY]>::try_from(bucket.bytes()) else { return false };
    if bytes[33] != 0 {
        return false;
    }
    let mut head = [0u8; 32];
    head.copy_from_slice(&bytes[36..68]);
    if !in_a_block(c, ItemKey(blaze_id::ContentId(head))) {
        return false;
    }
    let mut trait_key = [0u8; 32];
    trait_key.copy_from_slice(&bytes[1..33]);
    bytes[0] == 0 || in_a_block(c, ItemKey(blaze_id::ContentId(trait_key)))
}

/// Whether the impl `row` of crate `c` (solved under `Modules`, the truth) is written inside a
/// body: the module it is written in, or one around it, is a block's. The rows a `Bodies` table
/// must take from `BodyScope` records, never from the crate's own solve.
pub fn written_in_a_body(c: &CrateNames<'_>, row: &ImplRow) -> bool {
    c.anonymous(row.module) || c.chains.get(&row.module).map_or(false, |chain| chain.iter().any(|m| c.anonymous(*m)))
}

/// Each impl's header text by impl key, sorted: what a verdict names an impl by (its trait and
/// self type as written, rule 19), never its key's bytes.
#[derive(Debug)]
pub struct ImplHeaders<'a> {
    rows: GuardedVec<'a, (ItemKey, &'a str)>,
}

impl<'a> ImplHeaders<'a> {
    /// The headers of the impls of `c` and of every body record of `bodies`.
    pub fn of(c: &CrateNames<'a>, bodies: &[BodyScope<'a>], alloc: Alloc<'a>) -> ImplHeaders<'a> {
        let mut rows = GuardedVec::with_capacity_in(c.tables.impls.len(), alloc);
        rows.extend(c.tables.impls.iter().map(|i| (i.key, i.header)));
        for b in bodies {
            rows.extend(b.impls.iter().map(|i| (i.key, i.header)));
        }
        rows.sort_unstable_by_key(|r| r.0);
        rows.dedup_by_key(|r| r.0);
        ImplHeaders { rows }
    }

    /// The headers of `more` added (another solve's impls of the same crate).
    pub fn add(&mut self, more: &CrateNames<'a>) {
        self.rows.extend(more.tables.impls.iter().map(|i| (i.key, i.header)));
        self.rows.sort_unstable_by_key(|r| r.0);
        self.rows.dedup_by_key(|r| r.0);
    }

    /// The headers of the `Modules` side added ([`ModulesSide`], copied out of its frame).
    pub fn add_side<'o: 'a>(&mut self, side: &ModulesSide<'o>) {
        let text: &'a str = side.text;
        // ModulesSide::of builds these offsets from whole UTF-8 headers.
        // A missing range stays absent for Named's missing-header diagnostic.
        self.rows.extend(side.rows.iter().zip(side.headers).filter_map(|(row, h)| {
            text.get(idx(h.start)..idx(h.end)).map(|header| (row.key, header))
        }));
        self.rows.sort_unstable_by_key(|r| r.0);
        self.rows.dedup_by_key(|r| r.0);
    }

    /// `key`'s header, written as one line (`impl<T> Tr for X<T>`).
    pub fn of_key(&self, key: ItemKey) -> Option<OneLine<'a>> {
        let index = self.rows.binary_search_by_key(&key, |r| r.0).ok()?;
        Some(OneLine(self.rows.get(index)?.1))
    }
}

/// A header's text with its runs of white space as one space.
#[derive(Clone, Copy, Debug)]
pub struct OneLine<'a>(pub &'a str);

impl fmt::Display for OneLine<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut first = true;
        for word in self.0.split_whitespace() {
            if !first {
                f.write_str(" ")?;
            }
            f.write_str(word)?;
            first = false;
        }
        Ok(())
    }
}

/// An impl named by its header (`impl Show for A`), or, with no header held, as not in either
/// table's texts.
struct Named<'h, 'a> {
    headers: &'h ImplHeaders<'a>,
    key: ItemKey,
}

impl fmt::Display for Named<'_, '_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.headers.of_key(self.key) {
            Some(h) => write!(f, "`{h}`"),
            None => f.write_str("an impl whose header neither table holds"),
        }
    }
}

/// Where an impl is filed, in words: under its trait and self head, or why not.
struct FilingWords(Filing);

impl fmt::Display for FilingWords {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.0 {
            Filing::At(_) => f.write_str("filed under its trait and self head"),
            Filing::Not(why) => write!(f, "not filed ({why:?})"),
        }
    }
}

/// Which part of two filings of one impl differ: the trait, the self head, or whether it is
/// filed at all.
fn filing_change(m: Filing, b: Filing) -> &'static str {
    match (m, b) {
        (Filing::At(m), Filing::At(b)) => {
            let (m, b) = (m.bytes(), b.bytes());
            let trait_differs = m.get(..33) != b.get(..33);
            let head_differs = m.get(33..) != b.get(33..);
            match (trait_differs, head_differs) {
                (true, true) => "its trait and its self head resolve otherwise",
                (true, false) => "its trait resolves otherwise",
                (false, true) => "its self head resolves otherwise",
                (false, false) => "same filing",
            }
        }
        (Filing::At(_), Filing::Not(_)) | (Filing::Not(_), Filing::At(_)) => "filed under one strategy only",
        (Filing::Not(m), Filing::Not(b)) => {
            if m == b { "same filing" } else { "not filed under either, for different reasons" }
        }
    }
}

/// What the differential of one crate found ([`crate::crate_scope::block_scopes_differential`]).
#[derive(Debug)]
pub struct BlockScopesVerdict<'a> {
    pub krate: &'a str,
    /// The bodies the `Bodies` solve held, and how many of them `body_scope` solved.
    pub held: usize,
    pub solved: usize,
    /// The crate's modules the solved bodies' solves made outside their own blocks, summed
    /// (resolve.rs `BodySolved::made_outside`): "modules made for body solves". Each body's
    /// share is its chain and what it reads, not its crate's modules.
    pub modules_made: usize,
    /// Each held body `body_scope` refused, named.
    pub refused: GuardedVec<'a, BodyScopeRefusal<'a>>,
    pub modules_rows: usize,
    pub bodies_rows: usize,
    pub diff: ImplDiff<'a>,
    /// Of `diff.only_modules`, the rows written inside a body `body_scope` refused: missing
    /// because of the refusal, not because the `Bodies` path lost a solved body's impl.
    pub only_modules_refused: usize,
    /// What the verdict names each impl by.
    pub headers: ImplHeaders<'a>,
}

impl BlockScopesVerdict<'_> {
    /// The two tables are equal and every held body was solved.
    pub fn agrees(&self) -> bool {
        self.diff.is_empty() && self.refused.is_empty()
    }
}

/// The most rows of each kind a verdict prints.
const LISTED: usize = 8;

impl fmt::Display for BlockScopesVerdict<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let d = &self.diff;
        let h = &self.headers;
        write!(
            f,
            "block scopes differential: crate `{}`: {}: impls modules {} bodies {} equal {} only-modules {} (of refused bodies {}) only-bodies {} differ {}; bodies held {} solved {} refused {}; modules made for body solves: {}; bodies: {}",
            self.krate,
            if self.agrees() { "AGREE" } else { "DIFFER" },
            self.modules_rows,
            self.bodies_rows,
            d.equal,
            d.only_modules.len(),
            self.only_modules_refused,
            d.only_bodies.len(),
            d.differ.len(),
            self.held,
            self.solved,
            self.refused.len(),
            self.modules_made,
            self.solved
        )?;
        for r in d.only_modules.iter().take(LISTED) {
            write!(f, "\n  only under modules: {}: {}", Named { headers: h, key: r.key }, FilingWords(r.filing))?;
        }
        for r in d.only_bodies.iter().take(LISTED) {
            write!(f, "\n  only under bodies: {}: {}", Named { headers: h, key: r.key }, FilingWords(r.filing))?;
        }
        for (m, b) in d.differ.iter().take(LISTED) {
            let place = if m.module == b.module { "" } else { "; written in another module" };
            write!(f, "\n  differ: {}: {} (modules: {}; bodies: {}){place}", Named { headers: h, key: m.key }, filing_change(m.filing, b.filing), FilingWords(m.filing), FilingWords(b.filing))?;
        }
        for r in self.refused.iter().take(LISTED) {
            write!(f, "\n  refused: {r}")?;
        }
        Ok(())
    }
}

/// The differential's sums over a run's crates: the one count line `--block-scopes=bodies`
/// prints whatever its verdicts' lines are capped at (blaze-cli engine_check.rs).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct BlocksTally {
    /// Crates compared, and of them those that differ.
    pub crates: u64,
    pub differ: u64,
    /// Crates whose differential did not run ([`DifferentialError`], or its frame refused).
    pub failed: u64,
    pub held: u64,
    pub solved: u64,
    pub refused: u64,
    pub modules_rows: u64,
    pub bodies_rows: u64,
    pub only_modules: u64,
    pub only_modules_refused: u64,
    pub only_bodies: u64,
    pub differ_rows: u64,
    /// "Modules made for body solves" ([`BlockScopesVerdict::modules_made`]), over `solved`
    /// bodies.
    pub modules_made: u64,
}

impl BlocksTally {
    /// One crate's verdict as a tally.
    pub fn of(v: &BlockScopesVerdict<'_>) -> BlocksTally {
        BlocksTally {
            crates: 1,
            differ: u64::from(!v.agrees()),
            failed: 0,
            held: v.held.widen_to::<u64>(),
            solved: v.solved.widen_to::<u64>(),
            refused: v.refused.len().widen_to::<u64>(),
            modules_rows: v.modules_rows.widen_to::<u64>(),
            bodies_rows: v.bodies_rows.widen_to::<u64>(),
            only_modules: v.diff.only_modules.len().widen_to::<u64>(),
            only_modules_refused: v.only_modules_refused.widen_to::<u64>(),
            only_bodies: v.diff.only_bodies.len().widen_to::<u64>(),
            differ_rows: v.diff.differ.len().widen_to::<u64>(),
            modules_made: v.modules_made.widen_to::<u64>(),
        }
    }

    /// One crate whose differential did not run.
    pub fn failed() -> BlocksTally {
        BlocksTally { failed: 1, ..BlocksTally::default() }
    }

    pub fn add(&mut self, o: BlocksTally) {
        self.crates = self.crates.saturating_add(o.crates);
        self.differ = self.differ.saturating_add(o.differ);
        self.failed = self.failed.saturating_add(o.failed);
        self.held = self.held.saturating_add(o.held);
        self.solved = self.solved.saturating_add(o.solved);
        self.refused = self.refused.saturating_add(o.refused);
        self.modules_rows = self.modules_rows.saturating_add(o.modules_rows);
        self.bodies_rows = self.bodies_rows.saturating_add(o.bodies_rows);
        self.only_modules = self.only_modules.saturating_add(o.only_modules);
        self.only_modules_refused = self.only_modules_refused.saturating_add(o.only_modules_refused);
        self.only_bodies = self.only_bodies.saturating_add(o.only_bodies);
        self.differ_rows = self.differ_rows.saturating_add(o.differ_rows);
        self.modules_made = self.modules_made.saturating_add(o.modules_made);
    }

    /// Whether every crate ran and agreed.
    pub fn agrees(&self) -> bool {
        self.differ == 0 && self.failed == 0
    }
}

impl fmt::Display for BlocksTally {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "block scopes differential: {} of {} crate(s) differ, {} did not run; bodies held {}, solved {}, refused {}; impls modules {} bodies {}, only-modules {} (of refused bodies {}), only-bodies {}, differ {}; modules made for body solves: {}; bodies: {}",
            self.differ,
            self.crates.saturating_add(self.failed),
            self.failed,
            self.held,
            self.solved,
            self.refused,
            self.modules_rows,
            self.bodies_rows,
            self.only_modules,
            self.only_modules_refused,
            self.only_bodies,
            self.differ_rows,
            self.modules_made,
            self.solved
        )
    }
}

/// Why a crate's differential did not run, naming the crate.
#[derive(Debug)]
pub enum DifferentialError<'a> {
    /// One of the two solves failed.
    Names(crate::crate_scope::CrateScopeError<'a>),
    /// An impl's row could not be made.
    Rows { krate: &'a str, error: ItemsRecordError },
}

impl fmt::Display for DifferentialError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DifferentialError::Names(e) => write!(f, "block scopes differential: a solve failed: {e:?}"),
            DifferentialError::Rows { krate, error } => write!(f, "block scopes differential: crate `{krate}`: an impl row: {error:?}"),
        }
    }
}

#[cfg(test)]
mod tests {
    use core::mem::size_of;

    use blaze_unit_graph::{Implicit, Prelude, StdIs};

    use super::*;
    use crate::graph::Sysroot;
    use crate::resolve::{CrateInput, SourceTexts, resolve_crates};
    use crate::task::Serial;
    use crate::tests::{SyncFrame, crate_key};

    #[test]
    fn different_modules_can_have_the_same_filing() {
        use crate::items_record::buckets::{BucketKey, Head, NotFiled};

        let filed = Filing::At(BucketKey::inherent(Head::Any));
        let unread = Filing::Not(NotFiled::HeaderUnread);
        assert_eq!(filing_change(filed, filed), "same filing");
        assert_eq!(filing_change(unread, unread), "same filing");
    }

    #[test]
    fn compact_layout() {
        assert_eq!(size_of::<ImplRow>(), 134);
        assert_eq!(size_of::<CompactScopeImpl>(), 16);
        assert_eq!(size_of::<ModuleChain>(), 8);
        assert_eq!(size_of::<HeaderRange>(), 8);
        #[cfg(target_pointer_width = "64")]
        {
            assert_eq!(size_of::<ModulesSide<'static>>(), 96);
            assert_eq!(size_of::<(ItemKey, &'static str)>(), 48);
            assert_eq!(size_of::<(ItemKey, GuardedVec<'static, ItemKey>)>(), 64);
        }
    }

    struct Source;

    impl<'a> SourceTexts<'a> for Source {
        fn read(&self, krate: usize, path: &str) -> Option<&'a str> {
            (krate == 0 && path == "/lib.rs").then_some(
                "#![no_core]\nstruct X; impl X {} trait T {} impl T for X {} mod inner { struct X; impl X {} }"
            )
        }
    }

    #[test]
    fn modules_side_preserves_rows_and_interns_chains_and_header_text() {
        let solve = SyncFrame::new();
        let out = SyncFrame::new();
        let input = CrateInput {
            name: "sample", key: crate_key(1), edition: crate::Edition::E2021,
            implicit: Implicit { std: StdIs::Rust, prelude: Prelude::Rust(edition::Edition::Edition2021), proc_macro: false, entry: false },
            root: "/lib.rs", shown_from: "/", features: &[], deps: &[], cfg: &[],
            #[cfg(feature = "build-script")]
            script: None,
        };
        let names = resolve_crates(&[input], Sysroot::default(), &Source, &Serial, solve.bump()).expect("solve sample");
        let c = names.crates()[0];
        let side = ModulesSide::of(c, solve.handle(), out.bump()).expect("capture Modules");
        let expected = modules_impl_table(c, solve.handle()).expect("full rows");
        assert_eq!(side.rows, expected);
        assert_eq!(side.rows.len(), 3);
        assert_eq!(side.chains.len(), 2);
        assert_eq!(side.chain(ItemKey(blaze_id::ContentId([0; 32]))), None);
        let mut headers = ImplHeaders { rows: GuardedVec::new_in(out.handle()) };
        headers.add_side(&side);
        let mut distinct = GuardedVec::new_in(out.handle());
        for item in c.tables.impls.iter() {
            let chain = c.chains.get(&item.module).map_or(&[][..], |keys| keys.as_slice());
            assert_eq!(side.chain(item.module), Some(chain));
            assert_eq!(headers.of_key(item.key).expect("impl header").0, item.header);
            if !distinct.contains(&item.header) {
                distinct.push(item.header);
            }
        }
        assert_eq!(distinct.len(), 2);
        assert_eq!(side.text.len(), distinct.iter().map(|text| text.len()).sum::<usize>());
    }
}
